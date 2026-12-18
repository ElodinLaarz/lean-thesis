# infra-tree: Metric geometry of trees and counting in a regular tree

## Statement

Start with two vertices $x$ and $y$ of a tree. Suppose we want to count the vertices $v$ at distances $w_1$ from $x$ and $w_2$ from $y$. The paths from $v$ to $x$ and $y$ follow one another until they reach the path $[x,y]$ at a vertex $c$. If their common part has length $h$, then
$$
  w_1=h+d(c,x),\qquad w_2=h+d(c,y).
$$
Subtracting determines where $c$ lies on the path. Adding gives $2h=w_1+w_2-d(x,y)$. This explains why a negative or odd value on the right rules out every vertex.

[Theorem B](q-3-0-1.md) asks the same question for two sets of vertices. We will replace the path by a convex set containing both sets and call the first point of entry the gate.

> **Setting.** Let $T$ be a tree (a connected acyclic graph on a possibly infinite vertex
> set $V$). Write $x \sim y$ for adjacent vertices, $d(x, y)$ for the graph distance, and
> $d(v, A) := \min_{a \in A} d(v, a)$ for a nonempty set $A \subseteq V$.
>
> **(1) The neighbor toward a vertex.** For distinct vertices $v \neq u$, there exists a
> unique neighbor $w$ of $v$ satisfying $d(w, u) + 1 = d(v, u)$, called *the neighbor of
> $v$ toward $u$*.
>
> **(2) Separation.** Let $c \sim u$ be an edge. If $d(v, c) = d(v, u) + 1$ and
> $d(t, u) = d(t, c) + 1$, then $d(v, t) = d(v, u) + 1 + d(c, t)$.
>
> **Definition (convex set).** A set $S \subseteq V$ is *convex* if for every $c \neq t$ in
> $S$, the neighbor of $c$ toward $t$ belongs to $S$.
>
> **(3) Gate.** Let $S \subseteq V$ be convex and nonempty. For every vertex $v \in V$,
> there is a unique $c \in S$, called *the gate of $v$ in $S$*, satisfying
> $$d(v, s) = d(v, c) + d(c, s) \qquad \text{for all } s \in S.$$
> In particular $d(v, S) = d(v, c)$, and $d(v, A) = d(v, c) + d(c, A)$ for every nonempty
> $A \subseteq S$.
>
> **(4) Betweenness.** Any convex set containing $x$ and $t$ also contains every $y$ with
> $d(x, y) + d(y, t) = d(x, t)$.
>
> **(5) Union.** If $S_1$ and $S_2$ are convex and intersect, then $S_1 \cup S_2$ is convex.
>
> **(6) Examples.** Singletons $\{a\}$ and edges $\{a, b\}$ ($a \sim b$) are convex. For
> any $a, b \in V$, the segment $[a, b] := \{x : d(a, x) + d(x, b) = d(a, b)\}$ is finite,
> convex, and contains $a$ and $b$.
>
> **Regular trees.** From statement (7) onward, assume that every vertex of $T$ has exactly
> $p + 1$ neighbors, where $p \ge 0$ is an integer.
>
> **(7) Branches.** For an edge $c \sim u$ and any $k \ge 0$, the branch
> $\{v : d(v, u) = k,\ d(v, c) = k + 1\}$ is finite of cardinality $p^k$.
>
> **(8) Fibers of the gate map.** Let $S$ be convex, let $c \in S$, and let $k$ be the
> number of neighbors of $c$ inside $S$. For each $h \ge 0$, the set of vertices having
> gate $c$ in $S$ and distance $h$ to $c$ is finite of cardinality
> $$\sigma_k(h) := \begin{cases} 1, & h = 0,\\ (p + 1 - k)\,p^{h - 1}, & h \ge 1. \end{cases}$$
>
> **(9) The counting formula.** Let $S$ be convex, let $A_1, A_2 \subseteq S$ be nonempty,
> and let $w_1, w_2 \ge 0$. For $c \in S$, put $a_i(c) := d(c, A_i)$ and let $k(c)$ be the
> number of neighbors of $c$ in $S$. Call $c \in S$ *contributing* if $a_1(c) \le w_1$,
> $a_2(c) \le w_2$, and $w_1 - a_1(c) = w_2 - a_2(c)$. If a finite subset $C \subseteq S$
> contains every contributing point, then $\{v : d(v, A_1) = w_1,\ d(v, A_2) = w_2\}$ is
> finite and
> $$\#\{v : d(v, A_1) = w_1,\ d(v, A_2) = w_2\}
>   = \sum_{c \in C,\ c \text{ contributing}} \sigma_{k(c)}\bigl(w_1 - a_1(c)\bigr).$$

## Role in the development

Once the gate $c$ is known, both distance conditions must give the same height $h$ above it. For $h>0$ we can leave $c$ along any edge outside the convex set. Every subsequent step has $p$ choices, since just one edge goes back. This gives the factor $\sigma_{k(c)}(h)$ in (9). The [two-locus count](thm-tree-count.md) uses this formula by finding the possible gates and their degrees.

## Proof

Beyond the triangle inequality, all metric arguments rely on one parity observation:

**(M)** If $x \sim y$, then for every vertex $z$, either $d(z, x) = d(z, y) + 1$ or
$d(z, y) = d(z, x) + 1$.

The triangle inequality bounds the difference in distances by $1$ in absolute value. The distances cannot be equal. If they were, the paths from $z$ to $x$ and $y$ would separate at a last common vertex. The two remaining paths, together with the edge $x\sim y$, would form an odd cycle.

**(1).** *Existence* holds in any connected graph: along a shortest walk
$v = x_0, x_1, \dots, x_n = u$ ($n = d(v, u) \ge 1$), the vertex $w := x_1$ has
$d(w, u) \le n - 1$, while $d(v, u) \le 1 + d(w, u)$ by the triangle inequality, forcing
$d(w, u) + 1 = d(v, u)$.

For *uniqueness*, suppose $w$ and $w'$ are two such neighbors and pick shortest paths $Q$
from $w$ to $u$ and $Q'$ from $w'$ to $u$. Both $vwQ$ and $vw'Q'$ are walks of length
$d(v, u)$ and hence cannot repeat vertices, making them paths from $v$ to $u$. Since a tree
has only one path between any two vertices, $w = w'$.

**(2).** Call $x$ *on the $u$-side* if $d(x, c) = d(x, u) + 1$ and *on the $c$-side* if
$d(x, u) = d(x, c) + 1$. We induct on $k = d(v, u)$ to prove $d(v, t) = k + 1 + d(c, t)$
for every $v$ on the $u$-side and every $t$ on the $c$-side; for $k = 0$ ($v = u$), this
is the hypothesis on $t$.

Suppose $d(v, u) = k + 1$, and let $v'$ be the neighbor of $v$ toward $u$ so that
$d(v', u) = k$. By (M), $d(v', c)$ is either $k + 3$ or $k + 1$, and the triangle inequality
gives $d(v', c) \le d(v', u) + 1 = k + 1$, so $d(v', c) = k + 1$ and $v'$ lies on the
$u$-side. By the outer induction hypothesis,
$$d(v', t') = k + 1 + d(c, t') \qquad \text{for every } t' \text{ on the } c\text{-side.} \tag{$*$}$$
We now induct on $j = d(c, t)$ to show $d(v, t) = k + 2 + j$ for all $t$ on the $c$-side.
For $j = 0$, $t = c$ and $d(v, c) = k + 2$ because $v$ is on the $u$-side. For
$d(c, t) = j + 1$, let $t'$ be the neighbor of $t$ toward $c$ ($d(t', c) = j$). As
for $v'$, $t'$ lies on the $c$-side, so the inner induction hypothesis gives
$d(v, t') = k + 2 + j$. By (M), $d(v, t)$ must be $k + j + 3$ or $k + j + 1$. Were
$d(v, t) = k + j + 1$, let $q$ be the neighbor of $v$ toward $t$ ($d(q, t) = k + j$).
Applying (M) to $t \sim t'$ forces $d(q, t') \in \{k + j + 1, k + j - 1\}$, while applying
(M) to $q \sim v$ forces $d(q, t') \in \{k + j + 3, k + j + 1\}$. Thus
$d(q, t') = k + j + 1 = d(v, t') - 1$, making $q$ a neighbor of $v$ toward $t'$. Since
$v'$ is also a neighbor of $v$ toward $t'$ by $(*)$, uniqueness in (1) gives $q = v'$,
contradicting $d(q, t) = k + j$ versus $d(v', t) = k + j + 2$ from $(*)$.

**Side lemma.** *If $S$ is convex, $c \in S$, $u \notin S$, and $c \sim u$, then
$d(s, u) = d(s, c) + 1$ for every $s \in S$.* Otherwise (M) gives $d(s, c) = d(s, u) + 1$,
forcing $u$ to be the neighbor of $c$ toward $s \in S$, hence $u \in S$ by convexity.

**(3).** Pick $c \in S$ minimizing $d(v, c)$. If $v = c$, the gate equation holds because
$d(c, c) = 0$. If $v \neq c$, let $u$ be the neighbor of $c$ toward $v$; since
$d(v, u) < d(v, c)$, minimality puts $u \notin S$. Thus $v$ lies on the $u$-side of
$c \sim u$ while every $s \in S$ lies on the $c$-side by the side lemma, so (2) yields
$d(v, s) = d(v, u) + 1 + d(c, s) = d(v, c) + d(c, s)$. If $c$ and $c'$ both satisfy the
gate equation, evaluating at $s = c'$ and $s = c$ and adding gives $d(c, c') = 0$, proving
uniqueness. Minimizing $d(v, a) = d(v, c) + d(c, a)$ over $a \in A \subseteq S$ gives
$d(v, A) = d(v, c) + d(c, A)$, and $A = S$ gives $d(v, S) = d(v, c)$.

**(4).** Observe first (valid in any connected graph) that if $d(x, y) + d(y, t) = d(x, t)$
and $w \sim x$ satisfies $d(w, y) + 1 = d(x, y)$, then $d(w, t) + 1 = d(x, t)$, since
$d(w, t) \le d(w, y) + d(y, t) = d(x, t) - 1$ while $d(x, t) \le 1 + d(w, t)$.

Now let $S$ be convex with $x, t \in S$ and $d(x, y) + d(y, t) = d(x, t)$. We show $y \in S$
by induction on $d(x, y)$. For $y = x$, $x \in S$ by hypothesis; for $x \neq y$ (so $x \neq t$),
the neighbor $w$ of $x$ toward $y$ is also the neighbor of $x$ toward $t$ by the paragraph
above, so $w \in S$ by convexity, and the induction hypothesis applies to $w, t$ since
$d(w, y) + d(y, t) = d(w, t)$ and $d(w, y) < d(x, y)$.

**(5).** Pick $x_0 \in S_1 \cap S_2$ and distinct $c, t \in S_1 \cup S_2$. If both belong
to one $S_i$, convexity of $S_i$ handles the neighbor of $c$ toward $t$. Otherwise assume
without loss of generality $c \in S_1$ and $t \in S_2$, and let $g$ be the gate of $t$ in
$S_1$. If $c \neq g$, the neighbor $c'$ of $c$ toward $g$ lies in $S_1$, and since
$d(c, g) + d(g, t) = d(c, t)$ it also serves as the neighbor of $c$ toward $t$ by the
first paragraph of (4). If $c = g$, the gate equation at $x_0 \in S_1$ gives
$d(t, x_0) = d(t, g) + d(g, x_0)$, putting $g \in S_2$ by (4), so convexity of $S_2$ puts
the neighbor of $c$ toward $t$ in $S_2$.

**(6).** A singleton contains no distinct pair of vertices, and in an edge $\{a, b\}$ the
neighbor of $a$ toward $b$ is $b$, so both are convex. For the segment $[a, b]$,
induct on $d(a, b)$ with $[a, a] = \{a\}$. When $a \neq b$, let $a'$ be the neighbor of
$a$ toward $b$. Any $x \in [a', b]$ satisfies
$d(a, x) + d(x, b) \le 1 + d(a', x) + d(x, b) = d(a, b)$, hence $x \in [a, b]$. Conversely,
for $x \in [a, b] \setminus \{a\}$, the neighbor $w$ of $a$ toward $x$ equals $a'$ by
the first paragraph of (4) and (1), yielding $d(a', x) + d(x, b) = d(a', b)$. Thus
$[a, b] = \{a, a'\} \cup [a', b]$, which is finite by induction and convex by (5) since
$\{a, a'\}$ and $[a', b]$ share $a'$.

**(7).** For any $v \neq c$, (M) gives $d(w, c) = d(v, c) \pm 1$ for every neighbor $w$
of $v$, and by (1) only one neighbor takes the minus sign, leaving $p$ neighbors with
$d(w, c) = d(v, c) + 1$.

Setting $B_k := \{v : d(v, u) = k,\ d(v, c) = k + 1\}$, we have $B_0 = \{u\}$. Each
$B_{k+1}$ decomposes over $v' \in B_k$ as the union of
$N^+(v') := \{v \sim v' : d(v, c) = d(v', c) + 1\}$, each of size $p$ (as $v' \neq c$).
Every $v \in N^+(v')$ has $d(v, c) = k + 2$, forcing $d(v, u) = k + 1$ by the
triangle inequality; conversely, for $v \in B_{k+1}$ its neighbor $v'$ toward $u$ lies in
$B_k$ (as in the proof of (2)) with $v \in N^+(v')$. The sets $N^+(v')$ are pairwise
disjoint because $v'$ is recovered from $v \in N^+(v')$ as the neighbor toward $c$, so
$\#B_{k+1} = p \cdot \#B_k = p^{k+1}$.

**(8).** Call $F_h$ the fiber above $c$ at distance $h$. Then $F_0 = \{c\}$. For
$h \ge 1$, $F_h$ is the disjoint union over the $p + 1 - k$ neighbors $u \notin S$ of
$c$ of $B^u_{h-1} := \{v : d(v, u) = h - 1,\ d(v, c) = h\}$. Indeed, if $v \in F_h$, its
neighbor $u$ from $c$ toward $v$ cannot lie in $S$ (since $d(v, u) = h - 1$ violates the
gate equation $d(v, s) = h + d(c, s)$), putting $v \in B^u_{h-1}$. Conversely, if
$u \notin S$ ($u \sim c$) and $v \in B^u_{h-1}$, then $v$ lies on the $u$-side while all
$s \in S$ lie on the $c$-side by the side lemma, so (2) gives $d(v, s) = h + d(c, s)$ and
$v \in F_h$. Disjointness holds because $u$ is uniquely the neighbor of $c$ toward $v$,
and (7) counts each $B^u_{h-1}$ as $p^{h-1}$.

**(9).** By (3), if $v$ has gate $c$ in $S$, then $d(v,A_i)=d(v,c)+a_i(c)$. Solving both equations for the same unknown $d(v,c)$ gives
$$d(v,c)=w_1-a_1(c)=w_2-a_2(c)\ge 0.$$
This is exactly the test for $c$ to contribute, and it fixes the height above $c$. Each vertex has a unique gate, so we can add the counts from (8) over the contributing vertices in $C$. $\square$

## Remarks

**Remark 1 ($p = 0$).** Statements (7)-(9) hold for $p = 0$ as well (a single-edge tree),
with $0^0 = 1$.

**Remark 2 (the finite superset $C$).** Any finite subset $C \subseteq S$ containing all
contributing points works in (9), since non-contributing points are excluded from the sum;
omitting $C \subseteq S$, however, would break the proof's restriction to $S$.

**Remark 3 (connected graphs).** Existence in (1), the first paragraph of (4), the
consequences of the gate equation in (3), and convexity of singletons and edges in (6)
hold in arbitrary connected graphs.

**Remark 4 (paths in a segment).** Three further properties of $[a, b]$ are used in
the [count on a regular tree](thm-tree-count.md): $[a, b]$ has $d(a, b) + 1$ points, contains a unique point at
distance $k$ from $a$ for each $0 \le k \le d(a, b)$, and satisfies
$d(a, x) + d(x, y) = d(a, y)$ whenever $x, y \in [a, b]$ have $d(a, x) \le d(a, y)$. All
three follow by induction from $[a, b] = \{a\} \cup [a', b]$ in the proof of (6), since
$a \notin [a', b]$ and $d(a, x) = d(a', x) + 1$ on $[a', b]$.

## Appendix: Lean correspondence

Declarations under `ForMathlib/` lie in namespace `SimpleGraph`; those under
`QuadraticOrder/Extensions/Tree/` lie in namespace `QuadraticOrder`. Paths are relative
to `singular_moduli/`. "The neighbor of $v$ toward $u$" is phrased relationally in Lean
via `G.Adj v w` and `G.dist w u + 1 = G.dist v u`, and (1) is split into existence and
uniqueness lemmas. Distance to a set $d(v, A)$ is `G.distTo A v` (an infimum in `ℕ`,
returning `0` when $A$ is empty, so statements assume $A$ nonempty). Cardinalities use
`Set.ncard`, which returns `0` on infinite sets, explaining the separate finiteness
assertions in (7)-(9). The results listed in Remark 3 are formalized in the generality of
`SimpleGraph.Connected`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| (1) existence | `SimpleGraph.Connected.exists_adj_dist_add_one_eq` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Metric.lean` | proved |
| (1) uniqueness | `SimpleGraph.IsTree.eq_of_adj_of_dist_add_one_eq` | same | proved |
| fact (M), moving vertex first | `SimpleGraph.IsTree.dist_eq_add_one_or_of_adj` | same | proved |
| (4), first paragraph | `SimpleGraph.Connected.dist_add_one_eq_of_dist_add_dist_eq` | same | proved |
| (2) separation | `SimpleGraph.IsTree.dist_eq_of_adj_of_sides` | same | proved |
| convex set, $d(v, A)$ | `SimpleGraph.IsConvex`, `SimpleGraph.distTo` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Convex.lean` | defined |
| convexity with (1) | `SimpleGraph.IsTree.mem_of_isConvex_of_adj` | same | proved |
| side lemma | `SimpleGraph.IsTree.dist_eq_dist_add_one_of_isConvex` | same | proved |
| (3) gate | `SimpleGraph.IsTree.existsUnique_gate`, `SimpleGraph.IsTree.exists_gate`, `SimpleGraph.Connected.eq_of_gate` | same | proved |
| (3) consequences | `SimpleGraph.distTo_eq_dist_of_gate`, `SimpleGraph.distTo_eq_dist_add_distTo_of_gate` | same | proved |
| (4) betweenness | `SimpleGraph.IsTree.mem_of_isConvex_of_dist_add_dist_eq` | same | proved |
| (5) union | `SimpleGraph.IsTree.isConvex_union` | same | proved |
| (6) vertex, edge | `SimpleGraph.isConvex_singleton`, `SimpleGraph.isConvex_pair` | same | proved |
| (6) segment and Remark 4 | `SimpleGraph.segment`, `SimpleGraph.IsTree.isConvex_segment`, `SimpleGraph.IsTree.finite_segment`, `SimpleGraph.left_mem_segment`, `SimpleGraph.right_mem_segment`, `SimpleGraph.IsTree.segment_eq_insert`, `SimpleGraph.IsTree.ncard_segment`, `SimpleGraph.IsTree.segment_subset_of_isConvex`, `SimpleGraph.IsTree.existsUnique_mem_segment_dist_eq`, `SimpleGraph.IsTree.dist_add_dist_eq_of_mem_segment` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Segment.lean` | proved |
| (7) count of neighbors | `SimpleGraph.IsTree.ncard_setOf_adj_dist_eq_add_one` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Regular.lean` | proved |
| (7) branches | `SimpleGraph.IsTree.finite_branch`, `SimpleGraph.IsTree.ncard_branch` | same | proved |
| (8) fibers, $h = 0$ and $h \ge 1$ | `SimpleGraph.Connected.gateFibre_zero`, `SimpleGraph.IsTree.finite_gateFibre`, `SimpleGraph.IsTree.ncard_gateFibre_succ` | same | proved |
| (8) fibers with $\sigma_k(h)$ | `QuadraticOrder.ncard_gateFibre` | `QuadraticOrder/Extensions/Tree/GateCount.lean` | proved |
| (9) counting formula and finiteness | `QuadraticOrder.ncard_setOf_distTo_eq_sum`, `QuadraticOrder.finite_setOf_distTo_eq` | same | proved |

Mathlib provides (M) as `SimpleGraph.IsTree.dist_eq_dist_add_one_of_adj`, path uniqueness
as `SimpleGraph.IsAcyclic.path_unique`, and shortest walks being paths as
`SimpleGraph.Walk.isPath_of_length_eq_dist`. The function $\sigma_k(h)$ is
`QuadraticOrder.sphere p k h` in `QuadraticOrder/Extensions/LocalFactor.lean`.

## References

- J.-P. Serre, *Trees*, Springer 1980: Chapter I, §2 (trees, geodesics); Chapter II, §1
  (the $(p+1)$-regular tree of $\mathrm{SL}_2(\mathbb{Q}_p)$).
- `proofs/q-3-0-1.md` (this repository), Definition 1 and Theorem B, which this note supports.
