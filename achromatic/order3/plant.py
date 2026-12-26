"""Positive controls: a random 7-regular graph on the 128 vertices with the symmetry g = (123)(456) and a hidden proper complete
29-colouring of the type that the search looks for. Only the edges differ from the 7-cube.

Usage: python3 plant.py SEED k e NAME [six]      writes NAME.graph (neighbours of each vertex), NAME.cfg (the fixed classes)
                                                 and NAME.col (the hidden colour classes)
       python3 plant.py compare NAME OUTPUT      is the hidden colouring among the SOL lines that search2 printed to the file OUTPUT?
With "six" the hidden colouring has one block of 6 orbits; otherwise the blocks that are not tight have 5.
"""
import sys,random
if sys.argv[1]=='compare':
    want={tuple(map(int,l.split())) for l in open(sys.argv[2]+'.col')}; hit=0; n=0
    for l in open(sys.argv[3]):
        if l.startswith('SOL'):
            col=list(map(int,l.split(':')[1].split())); n+=1
            hit+={tuple(v for v in range(128) if col[v]==c) for c in set(col)}==want
    print(sys.argv[2],'solutions',n,'hidden colouring found' if hit else 'HIDDEN COLOURING MISSED'); sys.exit(not hit)
seed,K,e,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; R=random.Random(seed)
def g(v):
    r=v&64
    for c in(0,1):
        t=v>>(3*c)&7; r|=(((t<<1)|(t>>2))&7)<<(3*c)
    return r
fx=[v for v in range(128) if g(v)==v]; orb=[]; seen=set(fx)
for v in range(128):
    if v not in seen: o=[v,g(v),g(g(v))]; orb.append(o); seen|=set(o)
m=(29-K)//3; x=40-e-4*m
while True:
    fr=list(range(40)); R.shuffle(fr); fv=fx[:]; R.shuffle(fv)
    # fixed classes: sizes f,o
    if K==2: f=[4,4]; o=[e//2,e-e//2]
    elif e==6: f=[2,2,2,2,0]; o=[1,1,1,1,2]
    else: f=[2,2,2,1,1]; o={6:[1,1,1,1,2],7:[1,1,1,2,2],8:[1,1,2,2,2]}[e]
    cls=[];p=q=0
    for i in range(K): cls.append(([('x',v) for v in fv[p:p+f[i]]],[('o',j) for j in fr[q:q+o[i]]])); p+=f[i]; q+=o[i]
    F=[a+b for a,b in cls]
    sizes=[5]*x+[4]*(m-x)
    if len(sys.argv)>5 and sys.argv[5]=='six': sizes=[6]+[4]*(m-1) # one block of six instead of two of five (x = 2)
    x1=sum(z>4 for z in sizes); blocks=[]
    for s in sizes: blocks.append([(('o',j),R.randrange(3)) for j in fr[q:q+s]]); q+=s  # node and shift of its member in the representative
    assert q==40
    slots={}
    for v in fx: slots[('x',v)]=2
    for j in range(40): slots[('o',j)]=7
    edges=set(); ok=True
    # fixed edges: a perfect matching between different fixed classes
    cid={v:i for i in range(K) for t,v in F[i] if t=='x'}
    for _ in range(200):
        w=fv[:]; R.shuffle(w); fe=[(w[2*i],w[2*i+1]) for i in range(4)]
        if all(cid[a]!=cid[b] for a,b in fe): break
    else: continue
    joined={frozenset((cid[a],cid[b])) for a,b in fe}
    def add(a,b,s): # edge orbit: rep of a joined to g^s(rep of b)
        if a==b and s==0: return False
        if a[0]=='x' and b[0]=='x': return False
        if a[0]=='x' or b[0]=='x': key=tuple(sorted((a,b)))+(0,)
        elif a==b: key=(a,b,min(s,3-s))
        else: key=(a,b,s) if a<b else (b,a,(-s)%3)
        if key in edges: return False
        need={a:1,b:1} if a!=b else {a:2}
        if any(slots[t]<k for t,k in need.items()): return False
        edges.add(key)
        for t,k in need.items(): slots[t]-=k
        return True
    def pick(l): # weighted by free slots
        c=[t for t in l for _ in range(slots[t[0] if isinstance(t[1],int) and isinstance(t[0],tuple) else t])]
        return R.choice(c) if c else None
    req=[]
    for i in range(m):
        req.append(('own',i))
        for j in range(i):
            for s in range(3): req.append(('bb',i,j,s))
        for k in range(K): req.append(('fb',k,i))
    for a in range(K):
        for b in range(a):
            if frozenset((a,b)) not in joined: req.append(('ff',a,b))
    def tightness(r): return -sum((r[0]=='bb' and t>=x) for t in r[1:3]) if r[0]=='bb' else 0
    R.shuffle(req)
    for r in req:
        done=False
        for _ in range(60):
            if r[0]=='bb': A=pick(blocks[r[1]]);C=pick(blocks[r[2]]);
            elif r[0]=='own': A=pick(blocks[r[1]]);C=pick(blocks[r[1]])
            elif r[0]=='fb': A=pick(F[r[1]]);C=pick(blocks[r[2]])
            else: A=pick(F[r[1]]);C=pick(F[r[2]])
            if A is None or C is None: break
            if r[0]=='bb': done=add(A[0],C[0],(C[1]-A[1]+r[3])%3)
            elif r[0]=='own': done=A[0]!=C[0] and add(A[0],C[0],(C[1]-A[1]+R.choice((1,2)))%3) or (A[0]==C[0] and slots[A[0]]>=2 and add(A[0],A[0],1))
            elif r[0]=='fb': done=add(A,C[0],R.randrange(3))
            else: done=add(A,C,R.randrange(3))
            if done: break
        if not done: ok=False; break
    if not ok: continue
    # surplus ends: match among fixed classes and big blocks, no inner edge
    owner={}
    for i in range(K):
        for t in F[i]: owner[t]=('F',i,0)
    for i in range(x1):
        for t,s in blocks[i]: owner[t]=('B',i,s)
    if any(slots[t]for i in range(x1,m) for t,_ in blocks[i]): continue
    for _ in range(4000):
        l=[t for t in slots for _ in range(slots[t])]
        if not l: break
        a,b=R.choice(l),R.choice(l); s=R.randrange(3); A,C=owner[a],owner[b]
        if A[:2]==C[:2] and (A[0]=='F' or (s+A[2]-C[2])%3==0): continue
        add(a,b,s)
    if any(slots.values()): continue
    break
adj={v:set() for v in range(128)}
def vs(t): return [t[1]]*3 if t[0]=='x' else orb[t[1]]
for a,b in fe: adj[a].add(b); adj[b].add(a)
for a,b,s in edges:
    for r in range(3): u,v=vs(a)[r],vs(b)[(r+s)%3]; adj[u].add(v); adj[v].add(u)
assert all(len(adj[v])==7 for v in adj) and all(g(u) in adj[g(v)] for v in adj for u in adj[v])
C=[set(sum(([t[1]] if t[0]=='x' else orb[t[1]] for t in Fi),[])) for Fi in F]
S=C+[{orb[t[1]][(s+r)%3] for t,s in b} for b in blocks for r in range(3)]
assert len(S)==29 and sum(map(len,S))==128 and all(any(adj[u]&S[j] for u in S[i]) for i in range(29) for j in range(i)) and not any(adj[u]&c for c in S for u in c)
open(out+'.graph','w').write('\n'.join(' '.join(map(str,sorted(adj[v]))) for v in range(128))+'\n')
open(out+'.cfg','w').write(f'{K} {e} '+' '.join('%032x'%sum(1<<v for v in c) for c in C)+'\n')
print('planted',out,'attempt ok; sizes',sorted(map(len,S)))
open(out+'.col','w').write('\n'.join(' '.join(map(str,sorted(c))) for c in S)+'\n')
