# The achromatic number of the n-cube for n = 6, 7, 8

**Idea.** The upper bounds come from counting: with too many colours, some colour is used on too few vertices to meet all the others. The lower bounds are explicit colourings that anyone can check edge by edge. The colourings for n = 6 and n = 8 meet the counting bound, so those values are exact. For n = 7 there is a gap of one.

**Setup.** Q_n is the graph of the n-cube: vertices {0,1}^n, two vertices adjacent when they differ in exactly one coordinate. A *proper* colouring gives different colours to adjacent vertices. It is *complete* when, for every two different colours, some edge has one end of each colour. The achromatic number ψ(Q_n) is the largest M for which Q_n has a proper complete colouring using exactly M colours. (If "proper" is dropped, the largest M is the pseudoachromatic number, OEIS A275646.) A vertex is written as the set of coordinates where it has a 1, e.g. 245 = {2,4,5}, and ∅ is the zero vertex.

**Theorem.** ψ(Q_6) = 19, 28 ≤ ψ(Q_7) ≤ 29, ψ(Q_8) = 42.

**Upper bounds.** Let a complete colouring use M colours, and let A be a smallest colour class. Then |A| ≤ ⌊2^n/M⌋. Each of the other M − 1 colours occurs on some vertex adjacent to A. Let N(A) be the set of vertices adjacent to at least one vertex of A; a vertex counted from several members of A is counted once, so |N(A)| ≤ n·|A|, and M − 1 ≤ |N(A)| ≤ n·⌊2^n/M⌋. (This argument does not use properness. For partitions it is Proposition 2 of Blokhuis, Metsch, Moorhouse, Ahlswede and Bezrukov, 1993.)

- n = 6: if M ≥ 20 then |A| ≤ ⌊64/20⌋ = 3, so M ≤ 6·3 + 1 = 19, a contradiction. Hence M ≤ 19.
- n = 7: if M ≥ 30 then |A| ≤ ⌊128/30⌋ = 4, so M ≤ 7·4 + 1 = 29, a contradiction. Hence M ≤ 29.
- n = 8: if M ≥ 43 then |A| ≤ ⌊256/43⌋ = 5, so M ≤ 8·5 + 1 = 41, a contradiction. Hence M ≤ 42.

**Lower bound for n = 6.** The 19 colour classes are

1. {∅, 123, 456}
2. {1, 24, 235}
3. {245, 26, 1456}
4. {125, 2345, 56}
5. {45, 12345, 2356}
6. {234, 145, 1236}
7. {124, 6, 12356}
8. {13, 1245, 346}
9. {1234, 25, 135}
10. {12, 134, 236}
11. {14, 256, 3456}
12. {34, 1235, 146}
13. {2, 136, 1246, 356}
14. {3, 1345, 246, 1256}
15. {23, 345, 1356, 12456}
16. {4, 36, 12346, 156}
17. {5, 16, 2346, 13456}
18. {35, 126, 46, 23456}
19. {15, 1346, 2456, 123456}

They partition the 64 vertices (12 classes of 3 and 7 of 4). No class contains two vertices at distance 1, and each of the 171 pairs of classes is joined by an edge: see Checks below.

**Lower bound for n = 7.** The 28 colour classes are

1. {1234, 25, 36, 24567}
2. {45, 137, 1467, 234567}
3. {23, 1346, 256, 1357}
4. {2345, 1256, 147, 4567}
5. {13, 236, 1247, 134567}
6. {1235, 2456, 457, 2367}
7. {136, 1347, 57, 124567}
8. {245, 16, 2356, 1237}
9. {24, 1457, 13467, 2567}
10. {235, 1236, 17, 3467}
11. {35, 26, 2457, 14567}
12. {123, 1456, 47, 1367}
13. {2, 46, 12456, 127, 37}
14. {34, 56, 12347, 267, 467}
15. {3, 14, 3456, 7, 23567}
16. {1345, 6, 2346, 456, 157}
17. {4, 134, 126, 123456, 3457}
18. {346, 1356, 23456, 247, 123457}
19. {1245, 345, 13457, 367, 123567}
20. {5, 12356, 13456, 1257, 123467}
21. {12345, 146, 2357, 12457, 1267}
22. {234, 27, 12367, 1567, 1234567}
23. {12, 257, 12357, 67, 34567}
24. {∅, 135, 167, 2467, 12567}
25. {124, 15, 237, 347, 23457}
26. {1246, 356, 23467, 567, 13567}
27. {1, 125, 145, 2347, 357}
28. {246, 12346, 156, 12467, 3567}

They partition the 128 vertices, no class contains an edge, and all 378 pairs of classes are joined.

**Lower bound for n = 8.** Let g be the symmetry of Q_8 that moves the entry at coordinate i to coordinate i+1 for i = 1, …, 4 and the entry at 5 to 1, then complements coordinates 1 to 5, keeps coordinate 6, and exchanges coordinates 7 and 8. Example: g(1) = 1345. It has order 10. The colour classes are the images under the powers of g of

- F1 = {∅, 12345, 67, 1234567, 68, 1234568, 78, 1234578}: 1 image,
- F2 = {6, 123456, 7, 123457, 8, 123458, 678, 12345678}: 1 image,
- B1 = {1, 12567, 38, 2578, 123678, 245678}: 10 images,
- B2 = {12, 1456, 47, 1368, 12468, 123578}: 10 images,
- B3 = {13, 237, 148, 123468, 3478, 1678}: 10 images,
- B4 = {16, 2456, 128, 1348, 23468, 568}: 10 images.

These are 42 classes with 2·8 + 40·6 = 256 vertices, and they partition Q_8. No class contains an edge, and all 861 pairs of classes are joined. As g permutes the classes and preserves edges, one pair from each of the 89 orbits of g on pairs is enough (1 orbit of size 1, 4 of size 5, 84 of size 10; 1 + 20 + 840 = 861). The full list of colours is in `partition8.txt`.

**Other dimensions.** ψ(Q_n) = 1, 2, 2, 4, 8, 11 for n = 0, …, 5. The counting bound gives these values except for n = 2, where it gives 3: a proper colouring of the 4-cycle with 3 colours repeats a colour on two opposite vertices, and then the other two colours sit on opposite vertices and do not meet. For n = 5 the colouring v ↦ v mod 11 of the vertices v = 0, …, 31 works. ψ(Q_9) = 64: the partition into 64 sets for a(9) of A275646 (`../a9/proof.md`) has no edge inside a set. The Lean file proves all of these values.

**Checks.** The colour lists in `partition6.txt`, `partition7.txt` and `partition8.txt` were tested from the definition in Python (`verify.py`); those for n = 6 and n = 8 were also tested in Wolfram. The statements for n = 0 to 9 are proved in Lean 4 with Mathlib (`../lean/Achromatic.lean`, theorems `achromatic0` to `achromatic6`, `bounds7`, `achromatic8` and `achromatic9`), with no `sorry` and no `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.

**Earlier work.** Y. Roichman, *On the achromatic number of hypercubes*, J. Combin. Theory Ser. B 79 (2000), 177–182, studies ψ(Q_n) for large n and finds its order of growth; it gives no values for small n. A. Blokhuis, K. Metsch, G. E. Moorhouse, R. Ahlswede and S. L. Bezrukov, *Partitioning the n-cube into sets with mutual distance 1*, Appl. Math. Lett. 6(4) (1993), 17–19, has the counting bound for partitions. To the best of our knowledge the values for n = 6 and n = 8 and the lower bound 28 for n = 7 have not been reported before. That rests on a search on December 25 and 26 2026, described in the main `README.md`. The search did not include the OEIS search by keyword or by terms, which we could not use, so a sequence 1, 2, 2, 4, 8, 11, ... for these numbers may exist there without our knowing.

**What is open.** Whether ψ(Q_7) is 28 or 29. We searched for 29 colours and found none, but the searches were not exhaustive, so this says nothing about whether such a colouring exists. A separate computer search, which is not checked in Lean, shows that such a colouring would have no symmetry of order 3: see `order3/proof.md`.
