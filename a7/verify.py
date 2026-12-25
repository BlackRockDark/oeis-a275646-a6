"""Check that partition.txt splits the vertices of the 7-cube into 29 sets with mutual Hamming distance 1.

Entry number v (v = 0..127) is the set that contains the vertex with binary value v. The script also rebuilds
the sets from the four base sets given in proof.md and compares. Needs Python 3 only.
"""
from itertools import combinations
from pathlib import Path

c = [int(x) for x in Path(__file__).with_name("partition.txt").read_text().split()]
assert len(c) == 128 and set(c) == set(range(29))
sets = [[v for v in range(128) if c[v] == k] for k in range(29)]
for a, b in combinations(sets, 2):
    assert min(bin(x ^ y).count("1") for x in a for y in b) == 1
print("OK: 29 sets of sizes", sorted(map(len, sets)), "and all 406 pairs are at distance 1")

# the same sets from proof.md: "245" is the vertex with ones in coordinates 2, 4, 5, that is bits 1, 3, 4
code = lambda s: sum(1 << (int(i) - 1) for i in s)
turn = lambda v, k: ((v << k) | (v >> (7 - k))) & 127
fixed = [""] + ["12", "23", "34", "45", "56", "67", "17"] + ["1234567"]
base = ["245 1246 2356 2347", "136 1237 23457 134567", "346 12356 27 3457", "2 123 23456 37 367"]
built = [{code(s) for s in fixed}]
built += [{turn(code(s), k) for s in b.split()} for b in base for k in range(7)]
assert {frozenset(s) for s in built} == {frozenset(s) for s in sets}
print("OK: these are the fixed set and the 7 rotations of each of the 4 base sets")
