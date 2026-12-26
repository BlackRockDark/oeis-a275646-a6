"""Check the colourings of the 6-, 7- and 8-cube in this folder from the definition.

partition6.txt, partition7.txt and partition8.txt list the colour of each vertex v = 0, ..., 2^n - 1, where bit i-1 of v
is coordinate i. For each file the script checks that exactly M colours are used, that no edge of the cube joins two
vertices of one colour (proper), and that every two different colours meet on some edge (complete). For n = 8 it also
rebuilds the 42 classes from the six base classes given in proof.md. Needs Python 3 only.
"""
from pathlib import Path


def colours(n):
    return [int(x) for x in Path(__file__).with_name(f"partition{n}.txt").read_text().split()]


for n, M in ((6, 19), (7, 28), (8, 42)):
    c = colours(n)
    assert len(c) == 2**n and set(c) == set(range(M))
    edges = [(v, v ^ (1 << i)) for v in range(2**n) for i in range(n) if not v >> i & 1]
    assert len(edges) == n * 2 ** (n - 1)
    assert all(c[v] != c[w] for v, w in edges)
    met = {frozenset((c[v], c[w])) for v, w in edges}
    assert len(met) == M * (M - 1) // 2
    sizes = [c.count(k) for k in range(M)]
    print(f"OK: n = {n}, {M} colours, no edge inside a class, all {len(met)} pairs of colours meet; class sizes",
          ", ".join(f"{sizes.count(s)} of {s}" for s in sorted(set(sizes))))


# n = 8 again, from proof.md: "247" is the vertex with ones in coordinates 2, 4, 7, "0" the vertex with no ones
def code(s):
    return 0 if s == "0" else sum(1 << (int(i) - 1) for i in s)


def g(v):
    """Rotate coordinates 1 -> 2 -> ... -> 5 -> 1, then complement 1 to 5; keep 6; exchange 7 and 8."""
    low = v & 31
    low = (((low << 1) & 31) | (low >> 4)) ^ 31
    return low | (v & 32) | (v & 64) << 1 | (v & 128) >> 1


ten = ["1 12567 38 2578 123678 245678", "12 1456 47 1368 12468 123578", "13 237 148 123468 3478 1678",
       "16 2456 128 1348 23468 568"]
one = ["0 12345 67 1234567 68 1234568 78 1234578", "6 123456 7 123457 8 123458 678 12345678"]
assert g(code("1")) == code("1345")
built = []
for base, images in [(b, 10) for b in ten] + [(b, 1) for b in one]:
    s = {code(x) for x in base.split()}
    for _ in range(images):
        built.append(frozenset(s))
        s = {g(v) for v in s}
    assert s == set(built[-images])
c = colours(8)
assert len(built) == 42 and set(built) == {frozenset(v for v in range(256) if c[v] == k) for k in range(42)}
print("OK: for n = 8 these are the 10 images of each of the 4 base classes and the 2 classes that g fixes")
