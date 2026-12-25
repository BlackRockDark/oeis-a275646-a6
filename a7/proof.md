# a(7) = 29: the 7-cube splits into at most 29 sets with mutual distance 1

**Setup.** Q = {0,1}^7 with Hamming distance d. For nonempty A, B ⊆ Q put d(A,B) = min{d(x,y) : x ∈ A, y ∈ B}. A *good partition* of Q into M parts is a partition into M nonempty sets with d(A,B) = 1 for every two different parts. a(7) is the largest M for which one exists (OEIS A275646). Different parts are disjoint, so d(A,B) ≥ 1 always, and d(A,B) = 1 iff some edge of the 7-cube joins A and B.

**Theorem.** a(7) = 29.

**Upper bound (a(7) ≤ 29).** Suppose a good partition has M ≥ 30 parts. The 128 vertices are shared among M parts, so some part A has |A| ≤ ⌊128/30⌋ = 4. Every other part contains a vertex adjacent to a vertex of A. The vertices of A have at most 7·|A| ≤ 28 neighbours in total, and the parts are disjoint, so at most 28 other parts exist and M ≤ 29. Contradiction. This is Proposition 2 of A. Blokhuis, K. Metsch, G. E. Moorhouse, R. Ahlswede and S. L. Bezrukov, *Partitioning the n-cube into sets with mutual distance 1*, Appl. Math. Lett. 6(4) (1993), 17-19, for n = 7.

**Lower bound (a(7) ≥ 29).** Write a vertex as the subset of {1,…,7} where it has a 1, e.g. 245 = {2,4,5}. Let r be the rotation i ↦ i+1 (7 ↦ 1) of the coordinates; it preserves distance. Take
- F = {∅, 12, 23, 34, 45, 56, 67, 17, 1234567} (9 vertices),
- A = {245, 1246, 2356, 2347}, B = {136, 1237, 23457, 134567}, C = {346, 12356, 27, 3457}, D = {2, 123, 23456, 37, 367},

and the parts F, r^i A, r^i B, r^i C, r^i D for i = 0,…,6: 1 + 4·7 = 29 parts, of sizes 9, 4 (21 times), 5 (7 times), total 9 + 84 + 35 = 128.

*They partition Q.* Since 7 is prime, every rotation other than the identity generates the whole rotation group, so a vertex fixed by one of them has all coordinates equal. Hence Q has two fixed vertices (∅ and 1234567) and (128−2)/7 = 18 orbits of size 7. The 17 vertices in A ∪ B ∪ C ∪ D lie in 17 different orbits of size 7, none of them the orbit of 12 (listing all their rotations together with F gives 128 distinct vertices, which `verify.py` checks). So F and the rotated blocks cover each vertex exactly once.

*Every two parts are joined by an edge.* By rotation it is enough to give an edge from F to each of A, B, C, D, from X to r^k X for k = 1, 2, 3, and from X to r^k Y for X before Y and k = 0,…,6:

- F to X: A: 45–245, B: 1234567–134567, C: 34–346, D: ∅–2
- A to r^k A: k=1: 2356–356, k=2: 245–2456, k=3: 245–2457
- B to r^k B: k=1: 134567–13456, k=2: 23457–2345, k=3: 134567–13567
- C to r^k C: k=1: 3457–457, k=2: 3457–13457, k=3: 27–267
- D to r^k D: k=1: 37–3, k=2: 2–25, k=3: 367–36
- A to r^k B: k=0: 2347–23457, k=1: 2347–247, k=2: 245–2345, k=3: 1246–246, k=4: 1246–12467, k=5: 1246–146, k=6: 1246–12346
- A to r^k C: k=0: 2356–12356, k=1: 2347–23467, k=2: 245–24, k=3: 1246–12456, k=4: 2356–23567, k=5: 1246–124, k=6: 2356–235
- A to r^k D: k=0: 2356–23456, k=1: 2347–234, k=2: 245–25, k=3: 2356–236, k=4: 2347–347, k=5: 2347–12347, k=6: 2356–256
- B to r^k C: k=0: 23457–3457, k=1: 136–13, k=2: 134567–13457, k=3: 136–1367, k=4: 1237–137, k=5: 134567–13467, k=6: 136–16
- B to r^k D: k=0: 1237–123, k=1: 134567–34567, k=2: 134567–14567, k=3: 136–36, k=4: 1237–12367, k=5: 1237–12347, k=6: 1237–127
- C to r^k D: k=0: 27–2, k=1: 3457–34567, k=2: 3457–345, k=3: 346–36, k=4: 3457–347, k=5: 27–7, k=6: 27–127

That is 4 + 4·3 + 6·7 = 58 checks. ∎

**Checks.** The colour list in `partition.txt` was tested from the definition in Python (`verify.py`) and in Wolfram: all 406 pairs of sets have least distance 1. The whole theorem is proved in Lean 4 with Mathlib (`../lean/A275646.lean`, theorem `a7`), with no `sorry` and no `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.

**Remarks.** (1) In a good partition into 29 parts every part has at least 4 vertices (a part with s vertices sees at most 7s others), so at least 17 parts have exactly 4, because 29·4 + 12 = 128. A part of size 4 has 28 incident edge ends and must reach 28 other parts, so each other part receives exactly one of them. An edge inside the part would use two ends, and two vertices at distance 2 have two common neighbours, so some part would receive two ends. Hence its vertices are pairwise at distance at least 3. (2) Block D contains the edge 37–367, so the parts are not all independent sets. The partition shows that the pseudoachromatic number of the 7-cube is 29; the achromatic number is therefore at most 29, but this partition does not show that it equals 29. (3) Edge count: 399 pairs of parts are joined by exactly one edge, the 7 pairs {F, r^i D} by six each, and each r^i D contains one edge: 399 + 42 + 7 = 448, all edges of Q.
