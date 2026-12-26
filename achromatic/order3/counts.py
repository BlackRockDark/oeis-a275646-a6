"""Checks the finite counts used in proof.md, sections 4 and 5, and recounts the k = 2 configurations for e = 1 and 2 by a second method.
Usage: python3 counts.py       (about a minute)"""
from itertools import combinations, permutations
def cyc(v, twice):
    b = [v >> i & 1 for i in range(7)]
    w = [b[2], b[0], b[1]] + ([b[5], b[3], b[4]] if twice else b[3:6]) + [b[6]]
    return sum(x << i for i, x in enumerate(w))
def setup(twice):
    g = lambda v: cyc(v, twice)
    return g, [v for v in range(128) if g(v) == v], sorted({tuple(sorted({v, g(v), g(g(v))})) for v in range(128) if g(v) != v})
nb = [[v ^ 1 << b for b in range(7)] for v in range(128)]
# possible (k, e): fixed vertices X, free orbits O, ends = edge orbits at the fixed vertices, fixed edges E0
for name, twice in (('(123)', False), ('(123)(456)', True)):
    g, fx, orb = setup(twice); X, O = len(fx), len(orb)
    E0 = sum(w in fx for v in fx for w in nb[v]) // 2; ends = sum(w not in fx for v in fx for w in nb[v]) // 3
    print(name, 'fixed vertices', X, 'free orbits', O, 'fixed edges', E0, 'edge orbits at fixed vertices', ends)
    for k in range(2, 30, 3):
        m = (29 - k) // 3
        for e in range(O + 1):
            if 4 * m > O - e or k > X + e: continue
            ok = [FF for FF in range(max(0, k * (k - 1) // 2 - E0), 1000) if (FB := ends + 7 * e - 2 * FF) >= k * m
                  and 7 * (O - e) - FB >= m * (3 * m - 1)]
            if ok: print('  k', k, 'e', e, 'FF from', ok[0], 'to', ok[-1])
# (123): each free orbit has exactly one fixed neighbour vertex; f fixed vertices needed by a class with o free orbits when k = 11
g, fx, orb = setup(False); assert all(sum(w in fx for w in nb[o[0]]) == 1 for o in orb)
need = {o: min(f for f in range(33) if f + 6 * o >= 6 and 5 * f + 7 * o >= 16) for o in range(9)}
def least(cl, e): return 0 if cl == 0 and e == 0 else 10**9 if cl == 0 else min(need[o] + least(cl - 1, e - o) for o in range(e + 1))
print('(123), k = 11: fixed vertices needed for e = 5..8:', [least(11, e) for e in range(5, 9)], 'of 32')
# (123)(456), k = 2: the largest FF for e free orbits; e = 3, FF = 6: ends that the best five other orbits send to the fixed classes
g, fx, orb = setup(True); idx = {v: i for i, o in enumerate(orb) for v in o}
E = [[sum(idx.get(w) == j for w in nb[o[0]]) for j in range(40)] for o in orb]; xf = [sum(w in fx for w in nb[o[0]]) for o in orb]
FF = lambda S: sum(xf[i] for i in S) + sum(E[i][i] for i in S) // 2 + sum(E[i][j] for i, j in combinations(S, 2))
for e in range(1, 5): print('e', e, 'largest FF', max(map(FF, combinations(range(40), e))), 'needed', 7 * e - 15)
print('e 3, FF 6: best five orbits send', max(sum(sorted((xf[j] + sum(E[j][i] for i in S) for j in range(40) if j not in S), reverse=True)[:5])
      for S in combinations(range(40), 3) if FF(S) == 6), 'ends, needed 9')
# recount of the k = 2 configurations (gen2.cpp): raw number and number up to the normaliser of <g>
G = []
for p in permutations(range(7)):
    for t in range(128):
        h = [sum(1 << p[i] for i in range(7) if v >> i & 1) ^ t for v in (0, 1, 2, 4, 8, 16, 32, 64)]
        full = lambda v: sum(1 << p[i] for i in range(7) if v >> i & 1) ^ t
        if all(full(g(v)) == g(x) for v, x in zip((0, 1, 2, 4, 8, 16, 32, 64), h)) or all(full(g(v)) == g(g(x)) for v, x in zip((0, 1, 2, 4, 8, 16, 32, 64), h)):
            G.append([full(v) for v in range(128)])
print('normaliser', len(G))
for e in (1, 2):
    raw = set()
    for S in combinations(orb, e):
        items = [(v,) for v in fx] + list(S); U = {v for i in items for v in i}
        for m in range(1, 1 << len(items) - 1):
            A = frozenset(v for i, it in enumerate(items) if m >> i & 1 for v in it); C = frozenset(U - A)
            if any(w in A for v in A for w in nb[v]) or any(w in C for v in C for w in nb[v]) or not any(w in C for v in A for w in nb[v]): continue
            if all(sum(w not in U for v in Z for w in nb[v]) >= 27 for Z in (A, C)): raw.add(frozenset((A, C)))
    left, n = set(raw), 0
    while left:
        P = next(iter(left)); n += 1
        for h in G: left.discard(frozenset(frozenset(h[v] for v in Z) for Z in P))
    print('k 2 e', e, 'raw', len(raw), 'configurations', n)
