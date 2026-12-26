"""Complete 29-colourings of the 7-cube carried to themselves by the rotation of the 7 coordinates (order 7). See proof.md, section 8.
The rotation fixes 2 vertices and has 18 orbits of size 7. Exactly one class F is carried to itself; it holds both fixed vertices and 1 or 2
orbits. The other 28 classes are the 7 images of each of 4 representatives, which use at least 4 orbits each, one vertex from each orbit.
Usage: python3 order7.py        proper colourings: finds none (two minutes)
       python3 order7.py all    edges inside classes allowed (control): finds 12, each with 7 such edges (three minutes)
"""
import sys
from itertools import combinations, product
ALL = 127
g = lambda v: (v << 1 | v >> 6) & ALL
def rot(v, s):
    for _ in range(s): v = g(v)
    return v
nb = [sum(1 << (v ^ 1 << b) for b in range(7)) for v in range(128)]
def N(vs):
    r = 0
    for v in vs: r |= nb[v]
    return r
mask = lambda vs: sum(1 << v for v in vs)
orbs = []
for v in range(1, 127):
    o = [rot(v, s) for s in range(7)]
    if min(o) == v: orbs.append(o)
assert len(orbs) == 18
def images(vs): return [[rot(v, s) for v in vs] for s in range(7)]
def test(classes):
    """number of edges inside classes, or None when some two classes do not meet"""
    assert sorted(v for c in classes for v in c) == list(range(128)) and len(classes) == 29
    M = [mask(c) for c in classes]; Nb = [N(c) for c in classes]
    if any(not Nb[i] & M[j] for i in range(29) for j in range(i)): return None
    return sum(bin(nb[v] & M[i]).count('1') for i, c in enumerate(classes) for v in c) // 2
# a class of 4 vertices has 28 different neighbours, one in each other class
tight = []
def grow(vs, os, first):
    if len(vs) == 4:
        n = N(vs); im = images(vs)
        if all(bin(n & mask(im[s])).count('1') == 1 for s in range(1, 7)): tight.append((sum(1 << o for o in os), vs, mask(vs), n, [mask(i) for i in im]))
        return
    for o in range(first, 18):
        for v in (orbs[o] if vs else orbs[o][:1]):
            if all(bin(u ^ v).count('1') >= 3 for u in vs): grow(vs + [v], os + [o], o + 1)
grow([], [], 0)
print('tight representatives', len(tight))
proper = 'all' not in sys.argv; found = {}
for e in (1, 2):
    for O in combinations(range(18), e):
        F = [0, 127] + [v for o in O for v in orbs[o]]; mF, nF = mask(F), N(F)
        if proper and mF & nF: continue
        used = sum(1 << o for o in O)
        T = [t for t in tight if not t[0] & used and bin(t[3] & mF).count('1') == 1]
        ok = lambda a, b: not a[0] & b[0] and all(bin(a[3] & m).count('1') == 1 for m in b[4])
        def rec(ch, cand):
            if len(ch) == (3 if e == 1 else 4): # e = 1: sizes 4, 4, 4, 5; e = 2: 4, 4, 4, 4
                rest = [o for o in range(18) if not (used | sum(c[0] for c in ch)) >> o & 1]
                tails = [[]] if not rest else ([orbs[rest[0]][0]] + list(p) for p in product(*(orbs[o] for o in rest[1:])))
                for last in tails:
                    if proper and last and mask(last) & N(last): continue
                    r = test([F] + [i for c in ch for i in images(c[1])] + (images(last) if last else []))
                    if r is not None: found[r] = found.get(r, 0) + 1
                return
            for i, t in enumerate(cand): rec(ch + [t], [u for u in cand[i + 1:] if ok(t, u)])
        rec([], T)
print('colourings, by number of edges inside classes:', found or 'none')
