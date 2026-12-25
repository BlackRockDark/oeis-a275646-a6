# OEIS A275646: a(6) = 19 and a(7) = 29

Piyush Kumar, independent. December 2026.

## Result
A275646(n) is the largest M for which the 2^n vertices of the n-cube can be partitioned into M nonempty
sets such that the Hamming distance between any two of the sets (the least distance between their
members) is exactly 1. This repository proves

**a(6) = 19 and a(7) = 29.**

For a(6): the OEIS entry has given it as "either 18 or 19" since 2016. Both of those bounds are due to Robert
Israel (OEIS, Aug 10 2016): a partition into 18 sets, and the upper bound 19. The upper bound is also a
case of Proposition 2 of A. Blokhuis, K. Metsch, G. E. Moorhouse, R. Ahlswede and S. L. Bezrukov,
*Partitioning the n-cube into sets with mutual distance 1*, Applied Mathematics Letters 6(4) (1993),
17-19. The new part is a partition into 19 sets.

For a(7): the upper bound 29 is the same Proposition 2 for n = 7. The new part is a partition into 29 sets.
The OEIS entry gave no value or bounds for a(7) when this was written (December 25 2026).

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
```

Everything is checked by Lean's kernel. There is no `sorry` and no `native_decide`, and `#print axioms`
lists only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The file also proves the
known terms a(0) to a(5) = 1, 2, 3, 4, 8, 11.

## Use of AI tools
AI tools were used throughout: the search program, the Lean formalisation and the write-ups were produced
with Claude (Anthropic), and an independent review of each result, including its own check of the partition,
was done with OpenAI GPT-6.3 Astra. The reviews covered the mathematics and the formal statements, not the Lean
proof script. The Lean kernel check does not depend on either.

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
- `lean/`: the formal proof of both terms.

## Licence
Apache License 2.0; see `LICENSE`.
