# The 7-cube with 29 colours: no symmetry of order 3

> **Status.** This is a computer search, supported by hand arguments. It is **not checked in Lean**, unlike the results in `../proof.md`. It is a partial result: the achromatic number of the 7-cube is still **28 or 29**.

**Result (computer-assisted).** Suppose the 7-cube has a proper complete colouring with 29 colours. Then no symmetry of the 7-cube of order 3 carries the colouring to itself.

**Idea.** A colouring with 29 colours is so tight that most colours are used on exactly 4 vertices, whose 28 neighbours lie one in each other class. If the colouring also has a symmetry of order 3, a small part of it determines the rest, and counting edges leaves few shapes for that part. A program then goes through all of them.

## 1. Setup

The 7-cube has the vertex set V = {0,1}^7, and two vertices are adjacent when they differ in exactly one coordinate. The achromatic number, "proper" and "complete" are defined in `../proof.md`: no edge has both ends in one colour class, and every two classes are joined by an edge. A *symmetry* is a map x → p(x) + t, where p permutes the coordinates and t is added mod 2; these are all the automorphisms of the graph. A symmetry *carries the colouring to itself* when it takes each colour class to a colour class, not necessarily the same one. From here on we assume a proper complete colouring with 29 colours and a symmetry g of order 3 that carries it to itself, and we look for a contradiction.

## 2. Two symmetries are enough

The orbits of g have size 1 or 3, so the number of fixed vertices is congruent to 128, that is to 2, modulo 3. Hence g fixes some vertex. Move that vertex to 0 by a translation; then g is a permutation of the coordinates of order 3. After renaming coordinates, g = (123) or g = (123)(456).

## 3. Tight classes, fixed classes and blocks

Each class meets 28 others and each vertex has 7 neighbours, so each class has at least 4 vertices. A class with exactly 4 vertices is called *tight*. It has 28 different neighbours, exactly one in each other class.

Let k be the number of classes that g carries to themselves, the *fixed classes*. They are unions of orbits. The other 29 - k classes form m = (29 - k)/3 triples C, g(C), g²(C), so k is 2, 5, 8, and so on. Choose one representative C from each triple and call it a *block*. As C is disjoint from g(C) and g²(C), it has at most one vertex in each orbit and none that g fixes. So all the fixed vertices of g lie in fixed classes. An orbit of size 3 is called *free*. Each free orbit lies in the fixed classes or belongs to exactly one block, and a block has at least 4 free orbits. Let e be the number of free orbits in the fixed classes.

## 4. Counting edges

No edge joins two vertices of one free orbit, because vertices of an orbit have the same number of ones and so are an even distance apart. An edge with an end that g does not fix lies in an edge orbit of size 3. Count these edge orbits: BB between classes of the triples, FB between a fixed class and a class of a triple, FF inside the union of the fixed classes. The colouring is complete, so

- BB ≥ m(3m - 1)/2, as the 3m(3m - 1)/2 pairs of classes from the triples form orbits of size 3,
- FB ≥ km, one for each fixed class and each block.

Let O be the number of free orbits and X the number of edge orbits with an end at a fixed vertex. Counting ends of edges at one vertex of each free orbit, and the X ends at fixed vertices, gives

- 7(O - e) = 2·BB + FB,
- X + 7e = FB + 2·FF.

If there are E0 edges between two fixed vertices, they join at most E0 of the pairs of fixed classes. The other pairs need edge orbits, so FF ≥ k(k - 1)/2 - E0. Also 4m ≤ O - e.

**g = (123).** Here g fixes 32 vertices, O = 32, E0 = 64 and X = 32. The conditions leave only k = 8 with e = 4, and k = 11 with e = 5, 6, 7 or 8. Every free orbit here has exactly one edge orbit to a fixed vertex, since its vertices have one or two ones among coordinates 1, 2, 3.

- k = 8, e = 4: these edges give FF ≥ 4, so FB ≤ 32 + 28 - 8 = 52. But FB ≥ 8·7 = 56, a contradiction.
- k = 11: here m = 6. Consider a fixed class with f fixed vertices and o free orbits. A fixed vertex has 4 edges to fixed vertices and one edge orbit to a free orbit. A free orbit sends at most 6 edge orbits to blocks, because one goes to a fixed vertex. The class meets 6 blocks, so f + 6o ≥ 6. It also meets 10 fixed classes, so 5f + 7o ≥ 16. These two inequalities imply f ≥ 6 - 4o: for o = 0 the first gives f ≥ 6, for o = 1 the second gives f ≥ 2, and for o ≥ 2 the right side is negative. Adding over the 11 classes, the number of fixed vertices is at least 66 - 4e ≥ 34. There are only 32, a contradiction.

So g = (123) is impossible, without any search.

**g = (123)(456).** Here g fixes 8 vertices, O = 40, E0 = 4 and X = 16. The conditions leave

| k | m | e | FF |
|---|---|---|---|
| 2 | 9 | 1, 2, 3, 4 | at least 7e - 15 |
| 5 | 8 | 6 | 6 to 9 |
| 5 | 8 | 7 | 9 to 12 |
| 5 | 8 | 8 | 16 |

For k = 2 only e = 2 really needs a search. Over all choices of e free orbits the largest possible FF is 1, 4, 6, 10 for e = 1, 2, 3, 4.

- e = 4 needs FF ≥ 13, which is impossible.
- e = 3 needs FF ≥ 6, so FF = 6 and FB = 16 + 21 - 12 = 25. The 9 blocks have 37 orbits, so 8 of them are tight and one has 5 orbits. A tight block has exactly one neighbour in each fixed class, so the tight blocks use 16 of the 25 edge orbits and the last block needs 9. For every choice of the three orbits with FF = 6, the five other orbits with the most edge orbits to the fixed classes have only 8 in total.
- e = 1: no pair of fixed classes satisfies the conditions in section 5.

The search below covers e = 3 and e = 4 as well, so there these arguments are a second check. `counts.py` recomputes all the numbers in this section.

## 5. The search for g = (123)(456)

**Configurations.** First list all possible fixed classes. They have no edge inside a class, every two of them are joined, every class has at least 4 vertices (for k = 2 this follows), and enough edge orbits leave each class to meet all m blocks. Two choices that differ by a symmetry h of the cube with hgh⁻¹ = g or g² are equivalent, and one of each kind is kept; there are 288 such h. For k = 5 only the sets of e free orbits are reduced in this way, and all labellings of each set are kept. `gen2.cpp` does this for k = 2 and `gen5.cpp` for k = 5.

**Blocks.** Fix a configuration and put x = 40 - e - 4m. The blocks have 4m + x orbits in total, so at most x blocks are not tight, and these use at most 5x orbits. Call those orbits *big*. The program takes an undecided free orbit and tries every possibility: the orbit belongs to one of the tight blocks that are still possible, or it is big. A tight block is still possible when its orbits are undecided and it has exactly one neighbour in each fixed class, in each of its own two other images, and in each of the three classes of every tight block chosen before.

**Cuts.** Two counts stop a branch early.

- A tight class has exactly one neighbour in each class, so at most 3x of its neighbours are in big orbits, and exactly 3x when there are 5x big orbits.
- If s edge orbits leave a fixed class for the blocks, then at least m - x of them go to tight blocks, so at most s - (m - x) go to big orbits. Equality holds when there are 5x big orbits.

**Leaves.** When every free orbit is decided, the program splits the big orbits into blocks in all ways and tests the whole colouring from the definition. `search2.cpp` and `search5.cpp` contain this search.

## 6. Results

| k | e | configurations | search nodes | leaves | colourings found |
|---|---|---|---|---|---|
| 2 | 1 | 0 | | | 0 |
| 2 | 2 | 212 | 13,182,141,677 | 3,378 | 0 |
| 2 | 3 | 3,168 | 132,546,716 | 0 | 0 |
| 2 | 4 | 34,820 | 0 | 0 | 0 |
| 5 | 6 | 535,662 | 3,936,000,997 | 15,710 | 0 |
| 5 | 7 | 61,606,767 | 10,782,896,682 | 0 | 0 |
| 5 | 8 | 107,564 | 3,577,234 | 0 | 0 |

A count of 0 nodes means that the cuts reject every configuration at the start. The full search takes about 6 hours on one processor core.

## 7. How far to trust this

The result depends on these programs being right. What was done to check them:

- **Controls.** `plant.py` makes a random graph with 7 edges at each vertex and the symmetry g, with a hidden colouring of the kind searched for. In ten such graphs, covering k = 2 with e = 2, 3, 4 and k = 5 with e = 6, 7, 8, and including blocks of 6 orbits, the search found the hidden colouring each time.
- **Counts.** Separate programs recounted the configurations for k = 2 with e = 1, 2, 3 (`counts.py` repeats e = 1 and 2), and the labellings of four orbit sets for k = 5. For k = 5 the program compares the number of configurations listed with the number searched.
- **Review.** An independent review with OpenAI GPT-6.3 Astra recounted all configurations for k = 2 and those for k = 5 with e = 6 and 8, and repeated the search for k = 5 with e = 8. It found the argument for e = 3 and e = 4 in section 4. It also found two slips in the programs, a table used without being initialised properly and output that was written without a check. Both were corrected and the whole search was run again, with the same outcome.

There is no formal proof, and nobody outside this project has checked it yet.

## 8. A remark on order 7

There is also no such colouring with a symmetry of order 7. The number of fixed vertices is congruent to 128, that is to 2, modulo 7, so there is a fixed vertex, and after a translation and a renaming of coordinates the symmetry is the rotation of the 7 coordinates. It fixes 2 vertices and has 18 free orbits. If k classes are carried to themselves, then 29 - k = 7m, and the m blocks use at least 4m of the 18 orbits.

- If k ≥ 8, the fixed classes have at most 18 - 4m free orbits. That is 6, 10, 14, 18 for k = 8, 15, 22, 29. A fixed class without a free orbit has at most 2 vertices, which is too small, so k ≤ 18 - 4m. This fails each time.
- So k = 1 and m = 4, and the fixed class holds both fixed vertices and at most 2 free orbits. With no free orbit it would have only 2 vertices.

`order7.py` goes through all these cases in a few minutes and finds no proper colouring. As a control, when edges inside classes are allowed it does find colourings, each with 7 such edges.

## 9. What stays open

A proper complete colouring of the 7-cube with 29 colours may still exist. If it does, the order of each of its symmetries is not divisible by 3 or 7, because a suitable power would have order 3 or 7. Symmetries of order 2 and 5 were not searched exhaustively, and neither were colourings without any symmetry.

## 10. Earlier work

We found no earlier work on this question. The search on December 26 2026 covered the web, arXiv (through alphaXiv), OpenAlex (including the 14 papers it lists as citing Y. Roichman, *On the achromatic number of hypercubes*, J. Combin. Theory Ser. B 79 (2000), 177-182), GitHub, the OEIS entry A275646 and Hexagon. We could not use the OEIS search by keyword or by terms, so something there may have been missed.

## 11. Running the programs

`./run_all.sh controls` runs the ten controls, `./run_all.sh quick` runs two of the cases in full, and `./run_all.sh full` runs everything. They need a C++17 compiler, Python 3.8 or later and an x86-64 processor with AVX-512 (BW, VL and VPOPCNTDQ) and BMI2. `python3 counts.py` and `python3 order7.py` need only Python.
