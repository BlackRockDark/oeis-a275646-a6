# OEIS A275646: a(6) = 19, a(7) = 29, a(8) = 42 and a(9) = 64

Piyush Kumar, independent. December 2026.

## Result
A275646(n) is the largest M for which the 2^n vertices of the n-cube can be partitioned into M nonempty
sets such that the Hamming distance between any two of the sets (the least distance between their
members) is exactly 1. This repository proves

**a(6) = 19, a(7) = 29, a(8) = 42 and a(9) = 64.**

For a(6): the OEIS entry has given it as "either 18 or 19" since 2016. Both of those bounds are due to Robert
Israel (OEIS, Aug 10 2016): a partition into 18 sets, and the upper bound 19. The upper bound is also a
case of Proposition 2 of A. Blokhuis, K. Metsch, G. E. Moorhouse, R. Ahlswede and S. L. Bezrukov,
*Partitioning the n-cube into sets with mutual distance 1*, Applied Mathematics Letters 6(4) (1993),
17-19. The new part is a partition into 19 sets.

For a(7): the upper bound 29 is the same Proposition 2 for n = 7. The new part is a partition into 29 sets.
For a(8): the upper bound 42 is again Proposition 2, for n = 8. The new part is a partition into 42 sets.
For a(9): the upper bound 64 is Proposition 2 for n = 9. The new part is a partition into 64 sets.

The OEIS entry gave no value or bounds for a(7), a(8) or a(9) when this was written (December 25 2026). To the best
of our knowledge none of the three values has been reported before.

## a(6): the partition into 19 sets
Number the vertices 0 to 63 by their binary value. Vertex v is in set number c(v), where c(0), ..., c(63) is

```
8 0 12 6 6 18 5 14 8 8 7 15 9 3 17 1 18 17 1 2 11 12 10 10 5 11 16 14 1 7 6 13
10 10 18 4 7 9 7 12 16 17 4 4 0 13 14 8 12 3 0 5 2 16 0 15 13 15 11 9 4 18 3 2
```

Twelve sets have 3 vertices and seven have 4. `python3 verify.py` checks all 171 pairs of sets.

Why 20 is impossible: some set would have at most 3 vertices, so at most 18 neighbours, but it would have
to touch 19 other sets. `proof.md` has the full argument.

Some of the sets contain adjacent vertices. So in graph terms this is the pseudoachromatic number of the
6-cube; it does not settle the achromatic number, which asks for a proper colouring.

## a(7): the partition into 29 sets
Write a vertex of the 7-cube as the list of coordinates where it has a 1, so 245 has ones in coordinates 2, 4
and 5. The partition consists of one set of 9 vertices,

```
{} 12 23 34 45 56 67 17 1234567        ({} is the vertex with no ones)
```

and the 7 rotations (1 -> 2 -> ... -> 7 -> 1) of each of these four sets:

```
245 1246 2356 2347
136 1237 23457 134567
346 12356 27 3457
2 123 23456 37 367
```

That makes 1 + 4*7 = 29 sets: one of 9 vertices, 21 of 4 and seven of 5. `python3 a7/verify.py` checks all 406
pairs of sets, and that `a7/partition.txt` is this partition.

Why 30 is impossible: some set would have at most 4 vertices, so at most 28 neighbours, but it would have to
touch 29 other sets. `a7/proof.md` has the full argument, with an edge for each pair up to rotation.

How it was found: plain annealing, as used for n = 6, did not reach 29. The search was then restricted to
partitions that the rotation of the 7 coordinates carries to themselves, which leaves only 18 orbits of
vertices to place (`a7/symanneal.cpp`).

Again some sets contain adjacent vertices, so the pseudoachromatic number of the 7-cube is 29. The achromatic
number is therefore at most 29; this partition does not show that it equals 29.

## a(8): the partition into 42 sets
Write the vertices of the 8-cube in the same way. Let g be the symmetry that rotates the first six coordinates
(1 -> 2 -> ... -> 6 -> 1), keeps coordinate 7 and complements coordinate 8, so g takes 247 to 3578. The partition
consists of the 6 images (under g applied 0 to 5 times) of each of these six sets:

```
3 57 125 578 123567 234678
12 368 2357 12345 12578 14567
4 357 12347 45678 123458 234567
247 1256 1347 2356 23578 34568
248 1348 2456 3458 12467 23567
138 156 257 1345 3478 4567
```

and the 2 images (itself and its image under g) of each of these three sets, which g applied twice carries to
themselves:

```
127 347 567 2468 13578 1234568
7 16 23 45 124 256 346 24678
8 136 145 235 246 1234567
```

That makes 6 x 6 + 3 x 2 = 42 sets: 40 of 6 vertices and two of 8. `python3 a8/verify.py` checks all 861 pairs of
sets, and that `a8/partition.txt` is this partition.

Why 43 is impossible: some set would have at most 5 vertices, so at most 40 neighbours, but it would have to
touch 42 other sets. `a8/proof.md` has the full argument, with an edge for each pair up to the symmetry g.

How it was found: by the method used for a(7), with the symmetry g above in place of the rotation
(`a8/symanneal.cpp`).

Six edges of the cube lie inside sets, so again this is the pseudoachromatic number: it is 42 for the 8-cube. The
achromatic number is therefore at most 42; this partition does not show that it equals 42.

## a(9): the partition into 64 sets
Write the vertices of the 9-cube in the same way. Take two symmetries of the cube:

- a exchanges coordinates 7 and 8, then complements coordinates 1, 2, 7 and 9, so a takes 5 to 12579;
- b exchanges 1 with 4, 2 with 3, 5 with 8 and 6 with 7, then complements coordinates 1 and 3, so b takes 5 to 138.

Together they generate a group of 64 symmetries. The partition consists of the 64 images, under this group, of
the one set

```
5 36 128 1678 12459 23469 3489 5789
```

All 64 sets have 8 vertices. `python3 a9/verify.py` checks all 2016 pairs of sets, and that `a9/partition.txt` is
this partition.

Why 65 is impossible: some set would have at most 7 vertices, so at most 63 neighbours, but it would have to
touch 64 other sets. `a9/proof.md` has the full argument; because of the symmetry, 35 edges are enough to show
that every two sets touch.

How it was found: by annealing again, now restricted to partitions that a whole group of symmetries, not only the
powers of one, carries to themselves (`a9/groupanneal.cpp`).

Here no set contains two adjacent vertices, unlike in the partitions above. So this is also a proper colouring in
which every two colours meet, and for the 9-cube both the pseudoachromatic number and the achromatic number are 64.

## Formal statement
Both bounds are proved together, for each term, in Lean 4 with Mathlib (`lean/A275646.lean`):

```lean
abbrev Cube (n : ℕ) := Fin n → Bool

def DistOne {n : ℕ} (A B : Finset (Cube n)) : Prop :=
  IsLeast {d | ∃ x ∈ A, ∃ y ∈ B, hammingDist x y = d} 1

def HasPartition (n M : ℕ) : Prop :=
  ∃ P : Finpartition (Finset.univ : Finset (Cube n)),
    P.parts.card = M ∧ ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → DistOne A B

def IsTerm (n M : ℕ) : Prop := IsGreatest {M | HasPartition n M} M

theorem a6 : IsTerm 6 19
theorem a7 : IsTerm 7 29
theorem a8 : IsTerm 8 42
theorem a9 : IsTerm 9 64
```

Everything is checked by Lean's kernel. There is no `sorry` and no `native_decide`, and `#print axioms`
lists only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The file also proves the
known terms a(0) to a(5) = 1, 2, 3, 4, 8, 11. Theorem `proper9` checks that no edge lies inside one of the 64 sets
for a(9); the statement about the achromatic number itself is not formalised.

## Use of AI tools
AI tools were used throughout: the search program, the Lean formalisation and the write-ups were produced
with Claude (Anthropic), and an independent review of each result, including its own check of the partition,
was done with OpenAI GPT-6.3 Astra. The reviews covered the mathematics and, for a(6), a(7) and a(8), the formal
statements. They did not cover the Lean proof script, and for a(9) the reviewer did not see the Lean file at all.
The Lean kernel check does not depend on either.

## Building
Requires the toolchain in `lean/lean-toolchain` (Lean 4.38.0-rc2) and Mathlib as pinned in
`lean/lake-manifest.json`.

```
cd lean
lake exe cache get   # download Mathlib's build cache
lake build           # checks the proof (about a minute) and prints the axioms
```

## Files
- `partition.txt`, `verify.py`: the 19 sets for a(6) and a short independent check.
- `proof.md`: the proof of a(6) = 19 in mathematical form.
- `search/anneal.c`: the program that found the 19 sets. The proof does not rely on it.
- `a7/partition.txt`, `a7/verify.py`: the 29 sets for a(7) and a short independent check.
- `a7/proof.md`: the proof of a(7) = 29 in mathematical form.
- `a7/symanneal.cpp`: the program that found the 29 sets. The proof does not rely on it.
- `a8/partition.txt`, `a8/verify.py`: the 42 sets for a(8) and a short independent check.
- `a8/proof.md`: the proof of a(8) = 42 in mathematical form.
- `a8/symanneal.cpp`: the program that found the 42 sets. The proof does not rely on it.
- `a9/partition.txt`, `a9/verify.py`: the 64 sets for a(9) and a short independent check.
- `a9/proof.md`: the proof of a(9) = 64 in mathematical form.
- `a9/groupanneal.cpp`: the search program for a(9). The proof does not rely on it.
- `lean/`: the formal proof of all four terms.

## Licence
Apache License 2.0; see `LICENSE`.
