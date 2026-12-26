# OEIS A275646: a(6) = 19, a(7) = 29, a(8) = 42, a(9) = 64, bounds for a(10), and achromatic numbers of small cubes

Piyush Kumar, independent. December 2026.

## Result
A275646(n) is the largest M for which the 2^n vertices of the n-cube can be partitioned into M nonempty
sets such that the Hamming distance between any two of the sets (the least distance between their
members) is exactly 1. This repository proves

**a(6) = 19, a(7) = 29, a(8) = 42 and a(9) = 64.**

For the next term it proves only a range, and the exact value is open:

**97 <= a(10) <= 101.**

It also treats the achromatic number of the n-cube, where the sets must in addition contain no two adjacent vertices.
That number is **19 for n = 6, 42 for n = 8 and 64 for n = 9**. For n = 7 it is **28 or 29**, and which of the two is open.
See the section on proper colourings below.

For a(6): the OEIS entry has given it as "either 18 or 19" since 2016. Both of those bounds are due to Robert
Israel (OEIS, Aug 10 2016): a partition into 18 sets, and the upper bound 19. The upper bound is also a
case of Proposition 2 of A. Blokhuis, K. Metsch, G. E. Moorhouse, R. Ahlswede and S. L. Bezrukov,
*Partitioning the n-cube into sets with mutual distance 1*, Applied Mathematics Letters 6(4) (1993),
17-19. The new part is a partition into 19 sets.

For a(7): the upper bound 29 is the same Proposition 2 for n = 7. The new part is a partition into 29 sets.
For a(8): the upper bound 42 is again Proposition 2, for n = 8. The new part is a partition into 42 sets.
For a(9): the upper bound 64 is Proposition 2 for n = 9. The new part is a partition into 64 sets.
For a(10): the upper bound 101 is Proposition 2 for n = 10. The new part is a partition into 97 sets.

The OEIS entry gave no value or bounds for a(7), a(8), a(9) or a(10) when this was written (December 25 2026). To the
best of our knowledge none of the values a(7), a(8) and a(9), and no lower bound of 97 or more for a(10), has been
reported before. For a(10) that rests on a search on December 25 2026 of the OEIS entry, GitHub, the web, arXiv (through
alphaXiv), OpenAlex (including the papers it lists as citing the 1993 paper) and, by keyword, the titles and abstracts on
Hexagon.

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
6-cube. The achromatic number asks for a proper colouring, which this partition is not; another partition, in
`achromatic/`, shows that it is 19 too.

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
number is therefore at most 29; this partition does not show that it equals 29, and that is open (see `achromatic/`).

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
achromatic number is therefore at most 42; this partition does not show that it equals 42, but another one, in
`achromatic/`, does.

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

## a(10): a partition into 97 sets, and at most 101
Write the vertices of the 10-cube in the same way, with X for coordinate 10, so 25X has ones in coordinates 2, 5 and
10. Take two symmetries of the cube:

- a moves the entries of the coordinates in the cycles 2 -> 6 -> 7 -> 2 and 4 -> 8 -> 5 -> 4, then complements
  coordinates 6 and 7, so a takes 1 to 167;
- b moves them in the cycles 1 -> 4 -> 7 -> 8 -> 1 and 2 -> 5 -> 6 -> 3 -> 2, then complements coordinates 1, 5 and 10,
  so b takes 1 to 145X.

Together they generate a group of 48 symmetries. The partition consists of the images, under this group, of five sets:

```
467 1468 123469 23579 13456X 25678X 135678X 1679X 12389X 689X                                      48 images
23 37 2367 34568 69 169 34568X 1369X 2469X 5679X 89X 2345789X                                      16 images
136 124578 1369 1237X 349X 59X 23569X 4679X 2689X 36789X                                           16 images
245 1237 478 25678 279 345689 1234X 36X 123567X 1378X 279X                                         16 images
4 12345 256 237 14568 13478 678 1235678 136X 157X 12467X 34567X 128X 358X 23468X 24578X            1 image
```

That makes 48 + 3 x 16 + 1 = 97 sets: 64 of 10 vertices, 16 of 11, 16 of 12 and one of 16. `python3 a10/verify.py`
checks all 4656 pairs of sets, and that `a10/partition.txt` is this partition.

Why 102 is impossible: some set would have at most 10 vertices, so at most 100 neighbours, but it would have to touch
101 other sets. `a10/proof.md` has the full argument; because of the symmetry, 112 edges are enough to show that every
two sets touch.

**What is open:** whether 98, 99, 100 or 101 sets are possible. We searched for 98 sets and more and found none, but
the searches were not exhaustive, so this says nothing about whether such partitions exist.

How the 97 sets were found: by annealing among partitions that a group of symmetries carries to themselves, as for
a(9), now with sets that the group permutes in several orbits (`a10/groupanneal10.cpp`).

64 edges of the cube lie inside sets, so this is not a proper colouring. The range is one for the pseudoachromatic
number of the 10-cube. The achromatic number is at most 101 too, but this partition gives no lower bound for it.

## Proper colourings: the achromatic number of the n-cube
The achromatic number of a graph is the largest number of colours in a proper colouring (adjacent vertices get different
colours) in which every two colours meet on some edge. For the n-cube it is at most a(n), because the colour classes form
a partition of the kind counted by a(n). This repository proves:

| n | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| achromatic number | 1 | 2 | 2 | 4 | 8 | 11 | **19** | **28 or 29** | **42** | 64 |
| a(n) | 1 | 2 | 3 | 4 | 8 | 11 | 19 | 29 | 42 | 64 |

The upper bounds 19, 29 and 42 are the counting bounds above. The new part is a proper colouring with 19 colours for
n = 6, one with 28 colours for n = 7 and one with 42 colours for n = 8. `python3 achromatic/verify.py` checks all three,
and `achromatic/proof.md` lists the colour classes and has the full argument.

For n = 8 the colouring is short enough to write here. Let g rotate the first five coordinates (1 -> 2 -> ... -> 5 -> 1),
then complement coordinates 1 to 5, and exchange coordinates 7 and 8, so g takes 1 to 1345. The classes are the 10
images, under g applied 0 to 9 times, of each of the four sets

```
1 12567 38 2578 123678 245678
12 1456 47 1368 12468 123578
13 237 148 123468 3478 1678
16 2456 128 1348 23468 568
```

and two sets that g carries to themselves ({} is the vertex with no ones):

```
{} 12345 67 1234567 68 1234568 78 1234578
6 123456 7 123457 8 123458 678 12345678
```

**What is open:** whether the 7-cube has a proper colouring with 29 colours in which every two colours meet. We searched
for one and found none, but the searches were not exhaustive, so this says nothing about whether one exists. A
partial result, for colourings with a symmetry of order 3, is at the end of this section.

How they were found: for n = 7 and n = 8 by annealing with a group of symmetries, as for a(9), now also counting edges
inside classes (`achromatic/properanneal.cpp`). For n = 6 annealing did not reach 19; a search built on the classes with
exactly 3 vertices did (`achromatic/tight6.cpp`).

Earlier work: Y. Roichman, *On the achromatic number of hypercubes*, Journal of Combinatorial Theory, Series B 79 (2000),
177-182, finds the order of growth for large n and gives no values for small n. To the best of our knowledge the values
for n = 6 and n = 8 and the lower bound 28 for n = 7 have not been reported before. That rests on a search on December 25
and 26 2026 of the web, arXiv (through alphaXiv), OpenAlex (including the papers it lists as citing Roichman's), GitHub,
the OEIS entry A275646 and, by keyword, Hexagon. One gap remains: we could not use the OEIS search by keyword or by
terms, so we do not know whether the OEIS already has a sequence for these numbers, which would start 1, 2, 2, 4, 8, 11.

### A partial result for the 7-cube (computer search, not checked in Lean)
This result is separate from the ones above: it rests on a computer search and hand arguments, and there is no Lean
proof of it. It does not settle the 7-cube, whose achromatic number is still 28 or 29.

If the 7-cube has a proper colouring with 29 colours in which every two colours meet, then no symmetry of the 7-cube of
order 3 carries that colouring to itself. The search went through about 62 million cases, all of them finished, and
found no colouring. `achromatic/order3/proof.md` has the argument, the results, the checks of the programs and what they
do not cover, and `achromatic/order3/run_all.sh` repeats the search. We found no earlier work on this question on
December 26 2026, with the same gap as above: we could not use the OEIS search by keyword or by terms.

## Formal statement
For a(6) to a(9), both bounds are proved together, for each term, in Lean 4 with Mathlib (`lean/A275646.lean`). For
a(10) the file proves the range:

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

theorem lower10 : HasPartition 10 97
theorem upper10 : ∀ M, HasPartition 10 M → M ≤ 101
theorem a10_exists : ∃ t, IsTerm 10 t ∧ 97 ≤ t ∧ t ≤ 101
```

Everything is checked by Lean's kernel. There is no `sorry` and no `native_decide`, and `#print axioms`
lists only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The file also proves the
known terms a(0) to a(5) = 1, 2, 3, 4, 8, 11. Theorem `proper9` checks that no edge lies inside one of the 64 sets
for a(9).

The achromatic numbers are proved in a second file, `lean/Achromatic.lean`, under the same conditions and with the same
three axioms. It uses Mathlib's `SimpleGraph.Coloring`:

```lean
def cube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  -- proofs that this is symmetric and has no loops

def HasColouring (n M : ℕ) : Prop :=
  ∃ C : (cube n).Coloring (Fin M), Function.Surjective C ∧
    ∀ i j : Fin M, i ≠ j → ∃ x y, (cube n).Adj x y ∧ C x = i ∧ C y = j

def IsAchromatic (n M : ℕ) : Prop := IsGreatest {M | HasColouring n M} M

theorem achromatic6 : IsAchromatic 6 19
theorem bounds7 : ∃ t, IsAchromatic 7 t ∧ 28 ≤ t ∧ t ≤ 29
theorem achromatic8 : IsAchromatic 8 42
theorem achromatic9 : IsAchromatic 9 64
```

Theorems `achromatic0` to `achromatic5` give the smaller values 1, 2, 2, 4, 8, 11.

## Use of AI tools
AI tools were used throughout: the search program, the Lean formalisation and the write-ups were produced
with Claude (Anthropic), and an independent review of each result, including its own check of the partition,
was done with OpenAI GPT-6.3 Astra. The reviews covered the mathematics and, for a(6), a(7) and a(8), the formal
statements. They did not cover the Lean proof script. For a(9) the reviewer did not see the Lean file at all. For
a(10) it saw the definitions and the statements of the two bounds, but not `a10_exists`, which was added on its advice.
For the achromatic numbers it reviewed the proof and the Lean definitions and theorem statements. The Lean kernel check does not depend on either.

The partial result for the 7-cube in `achromatic/order3` was also produced with Claude and reviewed with GPT-6.3 Astra.
The review found one of the hand arguments and two slips in the programs; both slips were corrected and the search was
run again in full. No Lean check stands behind that result.

## Building
Requires the toolchain in `lean/lean-toolchain` (Lean 4.38.0-rc2) and Mathlib as pinned in
`lean/lake-manifest.json`.

```
cd lean
lake exe cache get   # download Mathlib's build cache
lake build           # checks both files (a minute or two) and prints the axioms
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
- `a10/partition.txt`, `a10/verify.py`: the 97 sets for the lower bound on a(10) and a short independent check.
- `a10/proof.md`: the proof of 97 <= a(10) <= 101 in mathematical form.
- `a10/groupanneal10.cpp`: a search program that finds such partitions. The proof does not rely on it.
- `achromatic/partition6.txt`, `partition7.txt`, `partition8.txt`, `achromatic/verify.py`: the proper colourings with 19, 28
  and 42 colours and a short independent check of all three.
- `achromatic/proof.md`: the proof for the achromatic numbers in mathematical form.
- `achromatic/properanneal.cpp`, `achromatic/tight6.cpp`: the search programs. The proof does not rely on them.
- `achromatic/order3/proof.md`: the partial result for the 7-cube with 29 colours (computer search, not checked in Lean).
- `achromatic/order3/gen2.cpp`, `gen5.cpp`, `search2.cpp`, `search5.cpp`, `run_all.sh`: the programs of that search.
- `achromatic/order3/plant.py`, `counts.py`, `order7.py`: its controls, the counts used in the argument, and a small
  separate search for symmetries of order 7.
- `lean/A275646.lean`: the formal proof of the four terms and of the range for a(10).
- `lean/Achromatic.lean`: the formal proof for the achromatic numbers.

## Licence
Apache License 2.0; see `LICENSE`.
