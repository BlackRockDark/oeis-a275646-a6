"""Check that partition.txt splits the vertices of the 8-cube into 42 sets with mutual Hamming distance 1.

Entry number v (v = 0..255) is the set that contains the vertex with binary value v. The script also rebuilds
the sets from the nine base sets given in proof.md and compares. Needs Python 3 only.
"""
from itertools import combinations
from pathlib import Path

c = [int(x) for x in Path(__file__).with_name("partition.txt").read_text().split()]
assert len(c) == 256 and set(c) == set(range(42))
sets = [[v for v in range(256) if c[v] == k] for k in range(42)]
for a, b in combinations(sets, 2):
    assert min(bin(x ^ y).count("1") for x in a for y in b) == 1
print("OK: 42 sets of sizes", sorted(map(len, sets)), "and all 861 pairs are at distance 1")

# the same sets from proof.md: "247" is the vertex with ones in coordinates 2, 4, 7, that is bits 1, 3, 6
code = lambda s: sum(1 << (int(i) - 1) for i in s)


def g(v):
    """Rotate coordinates 1 -> 2 -> ... -> 6 -> 1, keep coordinate 7, complement coordinate 8."""
    low = v & 63
    return ((low << 1) & 63) | (low >> 5) | (v & 64) | ((v & 128) ^ 128)


six = ["3 57 125 578 123567 234678", "12 368 2357 12345 12578 14567", "4 357 12347 45678 123458 234567",
       "247 1256 1347 2356 23578 34568", "248 1348 2456 3458 12467 23567", "138 156 257 1345 3478 4567"]
two = ["127 347 567 2468 13578 1234568", "7 16 23 45 124 256 346 24678", "8 136 145 235 246 1234567"]
built = []
for base, images in [(b, 6) for b in six] + [(b, 2) for b in two]:
    s = {code(x) for x in base.split()}
    for _ in range(images):
        built.append(frozenset(s))
        s = {g(v) for v in s}
    assert s == set(built[-images])
assert len(built) == 42 and set(built) == {frozenset(s) for s in sets}
print("OK: these are the 6 images of each of the first 6 base sets and the 2 images of each of the last 3")
