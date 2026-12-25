# OEIS A275646: a(6) = 19

Piyush Kumar, independent. December 2026.

## Result
A275646(n) is the largest M for which the 2^n vertices of the n-cube can be partitioned into M nonempty
sets such that the Hamming distance between any two of the sets (the least distance between their
members) is exactly 1. This repository proves

**a(6) = 19.**

The OEIS entry has given a(6) as "either 18 or 19" since 2016. Both of those bounds are due to Robert
Israel (OEIS, Aug 10 2016): a partition into 18 sets, and the upper bound 19. The upper bound is also a
case of Proposition 2 of A. Blokhuis, K. Metsch, G. E. Moorhouse, R. Ahlswede and S. L. Bezrukov,
*Partitioning the n-cube into sets with mutual distance 1*, Applied Mathematics Letters 6(4) (1993),
17-19. The new part is a partition into 19 sets.

## The partition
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

## Formal statement
Both bounds are proved together in Lean 4 with Mathlib (`lean/A275646.lean`):

```lean
abbrev Cube (n : ℕ) := Fin n → Bool

def DistOne {n : ℕ} (A B : Finset (Cube n)) : Prop :=
  IsLeast {d | ∃ x ∈ A, ∃ y ∈ B, hammingDist x y = d} 1

def HasPartition (n M : ℕ) : Prop :=
  ∃ P : Finpartition (Finset.univ : Finset (Cube n)),
    P.parts.card = M ∧ ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → DistOne A B

def IsTerm (n M : ℕ) : Prop := IsGreatest {M | HasPartition n M} M

theorem a6 : IsTerm 6 19
```

Everything is checked by Lean's kernel. There is no `sorry` and no `native_decide`, and `#print axioms`
lists only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The file also proves the
known terms a(0) to a(5) = 1, 2, 3, 4, 8, 11.

## Use of AI tools
AI tools were used throughout: the search program, the Lean formalisation and the write-ups were produced
with Claude (Anthropic), and an independent review, including its own check of the partition, was done with
OpenAI GPT-6.3 Astra. The review covered the mathematics and the formal statement, not the Lean proof
script. The Lean kernel check does not depend on either.

## Building
Requires the toolchain in `lean/lean-toolchain` (Lean 4.38.0-rc2) and Mathlib as pinned in
`lean/lake-manifest.json`.

```
cd lean
lake exe cache get   # download Mathlib's build cache
lake build           # checks the proof (about a minute) and prints the axioms
```

## Files
- `partition.txt`, `verify.py`: the 19 sets and a short independent check.
- `proof.md`: the proof in mathematical form.
- `lean/`: the formal proof.
- `search/anneal.c`: the program that found the partition. The proof does not rely on it.

## Licence
Apache License 2.0; see `LICENSE`.
