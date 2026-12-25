# $a(6)=19$ for OEIS A275646: the 6-cube splits into 19 sets with mutual distance 1, and not into 20

## Intuition
Every corner of the 6-cube has 6 neighbours, so a group of 3 corners can touch at most 18 other groups. With 20 or more groups on 64 corners, some group has at most 3 corners, which is too few. So 19 is the ceiling, and an explicit list shows that it is reached.

## Definitions and setup
- $Q_n$ is the graph on $\{0,1\}^n$ in which two vertices are adjacent when they differ in exactly one coordinate. Each vertex has $n$ neighbours.
- For nonempty $A,B\subseteq\{0,1\}^n$ let $d(A,B)=\min\{d_H(x,y):x\in A,\ y\in B\}$, with $d_H$ the Hamming distance.
- $a(n)$ is the largest $M$ for which $\{0,1\}^n$ has a partition into $M$ nonempty sets with $d(A,B)=1$ for every two different sets.
- Different sets of a partition are disjoint, so $d(A,B)\ge 1$. Hence $d(A,B)=1$ holds exactly when an edge of $Q_n$ joins $A$ to $B$.

## Theorem. $a(6)=19$.

**Step 1, upper bound.** This is a case of Proposition 2 of Blokhuis, Metsch, Moorhouse, Ahlswede and Bezrukov, *Partitioning the n-cube into sets with mutual distance 1*, Appl. Math. Lett. 6(4) (1993), 17-19; Robert Israel gave it for $n=6$ in the OEIS entry on Aug 10 2016, together with a partition into 18 sets.
Suppose a partition has $M\ge 20$ sets. The sizes add up to $64$, so by the pigeonhole principle some set $A$ has $|A|\le\lfloor 64/20\rfloor=3$. At most $6|A|\le 18$ vertices are adjacent to a member of $A$. Each of the other $M-1\ge 19$ sets contains at least one of these vertices, and these sets are pairwise disjoint, so $19\le M-1\le 18$, a contradiction. Hence $a(6)\le 19$.

**Step 2, lower bound.** Number the vertices $0,\dots,63$ by their binary value, so the neighbours of $v$ are $v\oplus 2^b$, $b=0,\dots,5$. Put $v$ into set number $c(v)$, where $c(0),\dots,c(63)$ is

`8 0 12 6 6 18 5 14 8 8 7 15 9 3 17 1 18 17 1 2 11 12 10 10 5 11 16 14 1 7 6 13 10 10 18 4 7 9 7 12 16 17 4 4 0 13 14 8 12 3 0 5 2 16 0 15 13 15 11 9 4 18 3 2`

All 19 labels $0,\dots,18$ occur: twelve sets have 3 vertices and seven have 4, and $12\cdot3+7\cdot4=64$. For each of the $\binom{19}{2}=171$ pairs of labels there are $v,b$ such that $c(v)$ and $c(v\oplus 2^b)$ are the two labels. This is a finite check, done in Python, in Wolfram and in Lean. Hence $a(6)\ge 19$. $\blacksquare$

## Edge cases and caveats
1. Some sets contain adjacent vertices (set 8 contains $000000$ and $001000$). So this gives the pseudoachromatic number $\psi(Q_6)=19$. It does not decide whether a proper colouring reaches 19 (the achromatic number).
2. The argument of Step 1 gives $M\le n\lfloor 2^n/M\rfloor+1$ for every $n$ (this is the general form of Proposition 2).

## Formal check
`lean/A275646.lean` (Lean 4, Mathlib) states the definition with `Finpartition`, `hammingDist` and `IsLeast`, and proves `IsGreatest {M | HasPartition 6 M} 19`. It uses no `sorry` and no `native_decide`; the axioms are `propext`, `Classical.choice`, `Quot.sound`.
