# a(8) = 42: the 8-cube splits into at most 42 sets with mutual distance 1

**Setup.** Q = {0,1}^8 with Hamming distance d. For nonempty A, B ⊆ Q put d(A,B) = min{d(x,y) : x ∈ A, y ∈ B}. A *good partition* of Q into M parts is a partition into M nonempty sets with d(A,B) = 1 for every two different parts. a(8) is the largest M for which one exists (OEIS A275646). Different parts are disjoint, so d(A,B) ≥ 1 always, and d(A,B) = 1 iff some edge of the 8-cube joins A and B.

**Theorem.** a(8) = 42.

**Upper bound (a(8) ≤ 42).** Suppose a good partition has M ≥ 43 parts. The 256 vertices are shared among M parts, so some part A has |A| ≤ ⌊256/43⌋ = 5. Every other part contains a vertex adjacent to a vertex of A. The vertices of A have at most 8·|A| ≤ 40 neighbours in total, and the parts are disjoint, so there are at most 40 other parts and M ≤ 41. Contradiction. This is Proposition 2 of A. Blokhuis, K. Metsch, G. E. Moorhouse, R. Ahlswede and S. L. Bezrukov, *Partitioning the n-cube into sets with mutual distance 1*, Appl. Math. Lett. 6(4) (1993), 17-19, for n = 8.

**Lower bound (a(8) ≥ 42).** Write a vertex as the subset of {1,…,8} where it has a 1, e.g. 247 = {2,4,7}. Let g be the map that rotates the coordinates 1→2→3→4→5→6→1, fixes coordinate 7 and complements coordinate 8 (g(247) = 3578). It preserves distance and has order 6. Take the blocks

- A = {3, 57, 125, 578, 123567, 234678}
- B = {12, 368, 2357, 12345, 12578, 14567}
- C = {4, 357, 12347, 45678, 123458, 234567}
- D = {247, 1256, 1347, 2356, 23578, 34568}
- E = {248, 1348, 2456, 3458, 12467, 23567}
- F = {138, 156, 257, 1345, 3478, 4567}
- U = {127, 347, 567, 2468, 13578, 1234568}
- V = {7, 16, 23, 45, 124, 256, 346, 24678}
- W = {8, 136, 145, 235, 246, 1234567}

and the parts g^k X for X ∈ {A,B,C,D,E,F}, k = 0,…,5, and X, gX for X ∈ {U,V,W}: 6·6 + 3·2 = 42 parts, 40 of size 6 and 2 of size 8, total 240 + 16 = 256. The blocks U, V, W are carried to themselves by g² (which rotates coordinates 1–6 by two places and fixes 7 and 8).

*They partition Q.* The 42 sets are pairwise disjoint (checked by listing them, `verify.py`); since their sizes add up to 256, they cover Q.

*Every two parts are joined by an edge.* g permutes the parts and preserves adjacency, so one edge for each orbit of unordered pairs of parts is enough. There are 153 orbits (861 pairs: 138 orbits of size 6, 6 of size 3, 6 of size 2 and 3 of size 1; Burnside check: g^0,…,g^5 fix 861, 3, 15, 21, 15, 3 unordered pairs, and their sum 918 divided by 6 is 153):

- A to g^k A: k=1: 234678–1234678, k=2: 57–5, k=3: 123567–13567
- A to g^k B: k=0: 125–12, k=1: 234678–34678, k=2: 3–34, k=3: 3–36, k=4: 123567–12356, k=5: 125–25
- A to g^k C: k=0: 57–357, k=1: 578–58, k=2: 57–157, k=3: 123567–1235678, k=4: 123567–12567, k=5: 3–38
- A to g^k D: k=0: 125–1256, k=1: 578–3578, k=2: 125–1245, k=3: 578–1578, k=4: 125–1257, k=5: 234678–23678
- A to g^k E: k=0: 123567–23567, k=1: 3–35, k=2: 234678–23467, k=3: 125–15, k=4: 125–1258, k=5: 3–13
- A to g^k F: k=0: 57–257, k=1: 57–457, k=2: 578–5678, k=3: 578–2578, k=4: 125–1235, k=5: 234678–23468
- A to g^k U: k=0: 57–567, k=1: 578–4578
- A to g^k V: k=0: 3–23, k=1: 578–78
- A to g^k W: k=0: 123567–1234567, k=1: 3–∅
- B to g^k B: k=1: 12578–125678, k=2: 14567–1457, k=3: 368–36
- B to g^k C: k=0: 12345–123458, k=1: 14567–1567, k=2: 14567–124567, k=3: 14567–145678, k=4: 12–2, k=5: 368–38
- B to g^k D: k=0: 2357–23578, k=1: 14567–1456, k=2: 12345–1234, k=3: 12578–1578, k=4: 12578–1257, k=5: 12345–2345
- B to g^k E: k=0: 2357–23567, k=1: 12578–123578, k=2: 368–3568, k=3: 12–126, k=4: 12578–1258, k=5: 12578–124578
- B to g^k F: k=0: 12345–1345, k=1: 368–3678, k=2: 12–123, k=3: 12578–2578, k=4: 12345–1235, k=5: 2357–237
- B to g^k U: k=0: 12–127, k=1: 12345–123456
- B to g^k V: k=0: 12–124, k=1: 12–128
- B to g^k W: k=0: 2357–235, k=1: 368–3468
- C to g^k C: k=1: 234567–23456, k=2: 234567–34567, k=3: 12347–1237
- C to g^k D: k=0: 12347–1347, k=1: 357–3578, k=2: 12347–1234, k=3: 123458–23458, k=4: 123458–12348, k=5: 12347–1247
- C to g^k E: k=0: 234567–23567, k=1: 357–35, k=2: 234567–23467, k=3: 123458–12358, k=4: 234567–24567, k=5: 123458–13458
- C to g^k F: k=0: 45678–4567, k=1: 4–24, k=2: 45678–5678, k=3: 4–46, k=4: 12347–2347, k=5: 45678–4568
- C to g^k U: k=0: 123458–1234568, k=1: 45678–4578
- C to g^k V: k=0: 4–45, k=1: 357–1357
- C to g^k W: k=0: 234567–1234567, k=1: 4–∅
- D to g^k D: k=1: 23578–3578, k=2: 1256–12568, k=3: 2356–23568
- D to g^k E: k=0: 2356–23567, k=1: 23578–123578, k=2: 34568–3568, k=3: 1256–126, k=4: 1347–13467, k=5: 2356–236
- D to g^k F: k=0: 1256–156, k=1: 247–24, k=2: 1347–147, k=3: 23578–2578, k=4: 247–2347, k=5: 34568–4568
- D to g^k U: k=0: 1347–347, k=1: 247–2467
- D to g^k V: k=0: 1256–256, k=1: 23578–2358
- D to g^k W: k=0: 2356–235, k=1: 34568–3468
- E to g^k E: k=1: 2456–245, k=2: 12467–1246, k=3: 23567–235678
- E to g^k F: k=0: 1348–138, k=1: 2456–24568, k=2: 12467–1267, k=3: 248–2348, k=4: 3458–345, k=5: 3458–34578
- E to g^k U: k=0: 248–2468, k=1: 12467–2467
- E to g^k V: k=0: 2456–256, k=1: 1348–348
- E to g^k W: k=0: 2456–246, k=1: 248–1248
- F to g^k F: k=1: 4567–457, k=2: 156–1356, k=3: 257–2578
- F to g^k U: k=0: 4567–567, k=1: 1345–135
- F to g^k V: k=0: 156–16, k=1: 138–1368
- F to g^k W: k=0: 1345–145, k=1: 138–1358
- U to g^k U: k=1: 1234568–123456
- U to g^k V: k=0: 2468–24678, k=1: 13578–1357
- U to g^k W: k=0: 2468–246, k=1: 1234568–12345678
- V to g^k V: k=1: 7–78
- V to g^k W: k=0: 23–235, k=1: 124–1248
- W to g^k W: k=1: 1234567–12345678 ∎

**Checks.** The colour list in `partition.txt` was tested from the definition in Python (`verify.py`) and in Wolfram: all 861 pairs of sets have least distance 1. The whole theorem is proved in Lean 4 with Mathlib (`../lean/A275646.lean`, theorem `a8`), with no `sorry` and no `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.

**Remarks.** (1) In a good partition into 42 parts every part has at least 6 vertices (a part with s vertices sees at most 8s others), so at least 38 parts have exactly 6, because 42·6 + 4 = 256. (2) Six edges of the cube lie inside parts, so the parts are not all independent sets. The partition shows that the pseudoachromatic number of the 8-cube is 42; hence its achromatic number is at most 42, but this partition does not show that it equals 42. (3) Edge count: 722 pairs of parts are joined by exactly one edge, 123 by two, 14 by three, 2 by four; 722 + 246 + 42 + 8 + 6 = 1024, all edges of Q. (4) To the best of our knowledge the value a(8) = 42 has not been reported before; the upper bound is the 1993 one. For large n, see Y. Roichman, *On the achromatic number of hypercubes*, J. Combin. Theory Ser. B (2000).
