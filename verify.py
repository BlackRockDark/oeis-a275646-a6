"""Check that partition.txt splits the vertices of the 6-cube into 19 sets with mutual Hamming distance 1.

Entry number v (v = 0..63) is the set that contains the vertex with binary value v. Needs Python 3 only.
"""
from itertools import combinations
from pathlib import Path

c = [int(x) for x in Path(__file__).with_name("partition.txt").read_text().split()]
assert len(c) == 64 and set(c) == set(range(19))
sets = [[v for v in range(64) if c[v] == k] for k in range(19)]
for a, b in combinations(sets, 2):
    assert min(bin(x ^ y).count("1") for x in a for y in b) == 1
print("OK: 19 sets of sizes", sorted(map(len, sets)), "and all 171 pairs are at distance 1")
