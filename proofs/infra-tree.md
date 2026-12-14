# infra-tree — Metric geometry of trees and counting in a regular tree

**Result class:** infrastructure for the answer to Question 3.0.1 (`proofs/q-3-0-1.md`,
Theorem B). Not a statement of the thesis. Pure graph theory: no number theory enters.

## Statement

> **Setting.** $T$ is a tree: a connected graph without cycles, on a vertex set $V$ that
> may be infinite. We write $x \sim y$ for adjacent vertices and $d(x, y)$ for the graph
> distance, the least number of edges of a walk from $x$ to $y$. For a nonempty set
> $A \subseteq V$ we put $d(v, A) := \min_{a \in A} d(v, a)$.
>
> **(1) The neighbour towards a vertex.** For vertices $v \ne u$ there is exactly one
> neighbour $w$ of $v$ with $d(w, u) + 1 = d(v, u)$. We call it *the neighbour of $v$
> towards $u$*.
>
> **(2) Separation.** Let $c \sim u$ be an edge. If $d(v, c) = d(v, u) + 1$ and
> $d(t, u) = d(t, c) + 1$, then $d(v, t) = d(v, u) + 1 + d(c, t)$.
>
> **Definition (convex set).** A set $S \subseteq V$ is *convex* if for all $c \ne t$ in
> $S$ the neighbour of $c$ towards $t$ lies in $S$.
>
> **(3) Gate.** Let $S$ be convex and nonempty. For every vertex $v$ there is exactly one
> $c \in S$, *the gate of $v$ in $S$*, with
> $$d(v, s) = d(v, c) + d(c, s) \qquad \text{for all } s \in S.$$
> Then $d(v, S) = d(v, c)$, and $d(v, A) = d(v, c) + d(c, A)$ for every nonempty
> $A \subseteq S$.
>
> **(4) Betweenness.** A convex set that contains $x$ and $t$ contains every $y$ with
> $d(x, y) + d(y, t) = d(x, t)$.
>
> **(5) Union.** If $S_1$ and $S_2$ are convex and have a common point, then
> $S_1 \cup S_2$ is convex.
>
> **(6) Examples.** A single vertex is convex. The two ends of an edge form a convex set.
> For any $a, b$ the segment $[a, b] := \{x : d(a, x) + d(x, b) = d(a, b)\}$ is convex,
> finite, and contains $a$ and $b$.
>
> **Regular trees.** Assume from now on that every vertex of $T$ has exactly $p + 1$
> neighbours, $p \ge 0$ an integer.
>
> **(7) Branches.** For an edge $c \sim u$ and every $k \ge 0$, the set
> $\{v : d(v, u) = k,\ d(v, c) = k + 1\}$ is finite and has $p^k$ elements.
>
> **(8) Fibres of the gate map.** Let $S$ be convex, $c \in S$, and let $k$ be the number
> of neighbours of $c$ that lie in $S$. For every $h \ge 0$ the set of vertices with gate
> $c$ in $S$ and at distance $h$ from $c$ is finite and has
> $$\sigma_k(h) := \begin{cases} 1, & h = 0,\\ (p + 1 - k)\,p^{h - 1}, & h \ge 1 \end{cases}$$
> elements.
>
> **(9) The counting formula.** Let $S$ be convex, let $A_1, A_2 \subseteq S$ be
> nonempty, and let $w_1, w_2 \ge 0$. For $c \in S$ write $a_i(c) := d(c, A_i)$ and let
> $k(c)$ be the number of neighbours of $c$ in $S$. Call $c \in S$ *contributing* if
> $a_1(c) \le w_1$, $a_2(c) \le w_2$ and $w_1 - a_1(c) = w_2 - a_2(c)$. If $C$ is a
> finite subset of $S$ that contains every contributing point, then the set
> $\{v : d(v, A_1) = w_1,\ d(v, A_2) = w_2\}$ is finite and
> $$\#\{v : d(v, A_1) = w_1,\ d(v, A_2) = w_2\}
>   = \sum_{c \in C,\ c \text{ contributing}} \sigma_{k(c)}\bigl(w_1 - a_1(c)\bigr).$$

## Role in the development

Theorem B of `proofs/q-3-0-1.md` counts the vertices of the $(p+1)$-regular tree at
prescribed distances from two loci (a vertex, an edge or a line each). Statement (9)
reduces that count to a finite sum over the points of a convex set containing both loci:
what remains for Theorem B is to describe that set, the degrees $k(c)$ and the distances
$a_i(c)$ in each relative position. Statements (1)–(6) are the geometry behind (9) and
are also what the description of the loci uses; (7) and (8) are the two counts.

## Proof

Throughout we use one fact about trees beyond the triangle inequality:

**(M)** If $x \sim y$ then, for every vertex $z$, $d(z, x) = d(z, y) + 1$ or
$d(z, y) = d(z, x) + 1$.

Indeed $|d(z, x) - d(z, y)| \le 1$ in any connected graph, and equality $d(z, x) = d(z, y)$
would close a cycle of odd length from two shortest paths and the edge; a tree has no
cycle.

**(1).** *Existence* (this holds in any connected graph). Take a walk
$v = x_0, x_1, \dots, x_n = u$ with $n = d(v, u) \ge 1$ and put $w := x_1$. The rest of
the walk shows $d(w, u) \le n - 1$, and $d(v, u) \le 1 + d(w, u)$ by the triangle
inequality; so $d(w, u) + 1 = d(v, u)$.

*Uniqueness.* Let $w, w'$ be two such neighbours. Choose shortest paths $Q$ from $w$ to
$u$ and $Q'$ from $w'$ to $u$. The walk that starts with the edge $v\,w$ and continues
along $Q$ has length $d(w, u) + 1 = d(v, u)$; a walk whose length is the distance of its
ends repeats no vertex, so it is a path from $v$ to $u$. The same holds for $v\,w'$
followed by $Q'$. A tree has only one path between two vertices, so the two paths
coincide, and their second vertices $w$ and $w'$ are equal.

**(2).** Say that $x$ is *on the $u$-side* if $d(x, c) = d(x, u) + 1$ and *on the
$c$-side* if $d(x, u) = d(x, c) + 1$. We prove, by induction on $k$, that every $v$ on
the $u$-side with $d(v, u) = k$ satisfies $d(v, t) = k + 1 + d(c, t)$ for every $t$ on
the $c$-side.

For $k = 0$ we have $v = u$, and the claim is the hypothesis on $t$.

Let $d(v, u) = k + 1$ and let $v'$ be the neighbour of $v$ towards $u$, so
$d(v', u) = k$. By (M), $d(v', c)$ is $k + 3$ or $k + 1$, and it is at most
$d(v', u) + 1 = k + 1$; hence $d(v', c) = k + 1$, the vertex $v'$ is on the $u$-side, and
the induction hypothesis gives

$$d(v', t') = k + 1 + d(c, t') \quad\text{for every } t' \text{ on the } c\text{-side.} \tag{$*$}$$

We now show $d(v, t) = k + 2 + j$ for every $t$ on the $c$-side with $d(c, t) = j$, by
induction on $j$. For $j = 0$, $t = c$ and $d(v, c) = k + 2$ because $v$ is on the
$u$-side. Let $d(c, t) = j + 1$, so $d(t, u) = j + 2$, and let $t'$ be the neighbour of
$t$ towards $c$: $d(t', c) = j$. By (M), $d(t', u)$ is $j + 3$ or $j + 1$, and it is at
most $d(t', c) + 1$; so $d(t', u) = j + 1$, $t'$ is on the $c$-side, and the inner
hypothesis gives $d(v, t') = k + 2 + j$. By (M), $d(v, t)$ is $k + j + 3$, as claimed, or
$k + j + 1$. Suppose the latter. From $(*)$, $d(v', t') = k + 1 + j$ and
$d(v', t) = k + j + 2$. In particular $v'$ is the neighbour of $v$ towards $t'$. Let $q$
be the neighbour of $v$ towards $t$, so $d(q, t) = k + j$. By (M) for the edge
$t \sim t'$, $d(q, t') \in \{k + j + 1,\ k + j - 1\}$; by (M) for the edge $q \sim v$,
$d(q, t') \in \{k + j + 3,\ k + j + 1\}$. So $d(q, t') = k + j + 1 = d(v, t') - 1$: also
$q$ is the neighbour of $v$ towards $t'$. By the uniqueness in (1), $q = v'$. But
$d(q, t) = k + j$ and $d(v', t) = k + j + 2$, a contradiction.

**Side lemma.** *Let $S$ be convex, $c \in S$, $u \notin S$, $c \sim u$. Then
$d(s, u) = d(s, c) + 1$ for every $s \in S$.* By (M) the alternative is
$d(s, c) = d(s, u) + 1$. Then $c \ne s$ and $u$ is the neighbour of $c$ towards $s$, which
lies in $S$ by convexity; this contradicts $u \notin S$.

**(3).** *Existence.* Choose $c \in S$ with $d(v, c)$ least. If $d(v, c) = 0$ then
$v = c$ and the equation reduces to $d(c, s) = 0 + d(c, s)$. Otherwise let $u$ be the
neighbour of $c$ towards
$v$. Since $d(v, u) < d(v, c)$, the choice of $c$ gives $u \notin S$. So $v$ is on the
$u$-side of the edge $c \sim u$, and by the side lemma every $s \in S$ is on the
$c$-side. The separation statement (2) gives
$d(v, s) = d(v, u) + 1 + d(c, s) = d(v, c) + d(c, s)$.

*Uniqueness.* If $c$ and $c'$ both have the property, then
$d(v, c') = d(v, c) + d(c, c')$ and $d(v, c) = d(v, c') + d(c', c)$, so $d(c, c') = 0$.

*Consequences.* For $A \subseteq S$ nonempty, the numbers $d(v, a) = d(v, c) + d(c, a)$,
$a \in A$, have minimum $d(v, c) + d(c, A)$. For $A = S$, $d(c, S) = 0$.

**(4).** First, in any connected graph: if $d(x, y) + d(y, t) = d(x, t)$ and $w \sim x$
has $d(w, y) + 1 = d(x, y)$, then $d(w, t) + 1 = d(x, t)$. Indeed
$d(w, t) \le d(w, y) + d(y, t) = d(x, t) - 1$ and $d(x, t) \le 1 + d(w, t)$.

Now let $S$ be convex, $x, t \in S$ and $d(x, y) + d(y, t) = d(x, t)$. We show $y \in S$
by induction on $d(x, y)$. If it is $0$, $y = x$. Otherwise $x \ne y$ and $x \ne t$. Let
$w$ be the neighbour of $x$ towards $y$. By the first paragraph it is the neighbour of
$x$ towards $t$, so $w \in S$ by convexity. Moreover
$d(w, y) + d(y, t) = d(x, t) - 1 = d(w, t)$ and $d(w, y) < d(x, y)$, so the induction
hypothesis applies to $w, t$.

**(5).** Let $x_0 \in S_1 \cap S_2$ and let $c \ne t$ be points of $S_1 \cup S_2$. If
both lie in the same $S_i$, convexity of $S_i$ gives the neighbour. Otherwise we may
assume $c \in S_1$ and $t \in S_2$. Let $g$ be the gate of $t$ in $S_1$.

If $c \ne g$: the neighbour $c'$ of $c$ towards $g$ lies in $S_1$. The gate equation
$d(t, c) = d(t, g) + d(g, c)$ says that $g$ is between $c$ and $t$, so by the first
paragraph of (4) $c'$ is the neighbour of $c$ towards $t$.

If $c = g$: the gate equation for $x_0 \in S_1$ reads $d(t, x_0) = d(t, g) + d(g, x_0)$,
so $g$ is between the points $x_0, t$ of $S_2$ and $g \in S_2$ by (4). Convexity of $S_2$
puts the neighbour of $c = g$ towards $t$ in $S_2$.

**(6).** For a single vertex there is nothing to check. For an edge $a \sim b$: the
neighbour of $a$ towards $b$ is $b$, and conversely.

The segment: induction on $d(a, b)$. If $d(a, b) = 0$ then $[a, a] = \{a\}$. Otherwise
let $a'$ be the neighbour of $a$ towards $b$. We claim $[a, b] = \{a\} \cup [a', b]$. If
$x \in [a', b]$ then
$d(a, x) + d(x, b) \le 1 + d(a', x) + d(x, b) = 1 + d(a', b) = d(a, b)$, and the reverse
inequality is the triangle inequality. Conversely let $x \in [a, b]$, $x \ne a$, and let
$w$ be the neighbour of $a$ towards $x$. By the first paragraph of (4) it is the
neighbour of $a$ towards $b$, so $w = a'$ by (1), and
$d(a', x) + d(x, b) = d(a, x) - 1 + d(x, b) = d(a', b)$. By induction $[a', b]$ is finite
and convex. So $[a, b] = \{a, a'\} \cup [a', b]$ is finite, and it is convex by (5): the
two sets are convex and share $a'$. Both $a$ and $b$ lie in $[a, b]$, since
$d(a, a) = d(b, b) = 0$.

**(7).** First a count of neighbours. *For $v \ne c$, exactly $p$ neighbours $w$ of $v$
satisfy $d(w, c) = d(v, c) + 1$.* By (M) every neighbour $w$ has
$d(w, c) = d(v, c) \pm 1$, and by (1) exactly one has the minus sign.

Write $B_k := \{v : d(v, u) = k,\ d(v, c) = k + 1\}$. Then $B_0 = \{u\}$. We claim that
$B_{k+1}$ is the disjoint union, over $v' \in B_k$, of the sets
$N^+(v') := \{v \sim v' : d(v, c) = d(v', c) + 1\}$, each of which has $p$ elements by the
count above ($v' \ne c$ since $d(v', c) = k + 1$). This gives
$\# B_{k+1} = p \cdot \# B_k$ and finiteness.

If $v' \in B_k$ and $v \in N^+(v')$ then $d(v, c) = k + 2$, so
$d(v, u) \ge k + 1$, and $d(v, u) \le d(v', u) + 1 = k + 1$. So $v \in B_{k+1}$.
Conversely let $v \in B_{k+1}$ and let $v'$ be the neighbour of $v$ towards $u$. As in
the proof of (2), $d(v', u) = k$ and $d(v', c) = k + 1$; so $v' \in B_k$ and
$v \in N^+(v')$. The union is disjoint: if $v \in N^+(v') \cap N^+(v'')$ then $v'$ and
$v''$ are both the neighbour of $v$ towards $c$.

**(8).** Let $F_h$ be the set in question. $F_0 = \{c\}$. Let $h \ge 1$. We claim that
$F_h$ is the disjoint union, over the neighbours $u \notin S$ of $c$, of the sets
$B^u_{h-1} := \{v : d(v, u) = h - 1,\ d(v, c) = h\}$. There are $p + 1 - k$ such $u$, and
each $B^u_{h-1}$ has $p^{h-1}$ elements by (7).

Let $v \in F_h$ and let $u$ be the neighbour of $c$ towards $v$; then $v \in B^u_{h-1}$.
If $u$ were in $S$, the gate equation would give $d(v, u) = d(v, c) + 1$. Conversely let
$u \notin S$, $u \sim c$ and $v \in B^u_{h-1}$. By the side lemma every $s \in S$ is on
the $c$-side of the edge, and $v$ is on the $u$-side; by (2),
$d(v, s) = d(v, u) + 1 + d(c, s) = d(v, c) + d(c, s)$. So $v \in F_h$. The union is
disjoint because $v \in B^u_{h-1}$ makes $u$ the neighbour of $c$ towards $v$.

**(9).** Every vertex $v$ has a gate $c \in S$, and by (3)
$d(v, A_i) = d(v, c) + a_i(c)$. So $v$ belongs to the set on the left if and only if
$d(v, c) + a_1(c) = w_1$ and $d(v, c) + a_2(c) = w_2$, that is, if and only if its gate
$c$ is contributing and $d(v, c) = w_1 - a_1(c)$. Hence the set on the left is the union,
over the contributing $c$, of the fibre of the gate map over $c$ at height
$w_1 - a_1(c)$. The union is disjoint because the gate is unique, every contributing $c$
lies in $C$, and (8) says that each fibre is finite and counts it.

## Remarks

**Remark 1 (conventions of the Lean statements).** "The neighbour of $v$ towards $u$" is
never a function in Lean: it appears as a vertex `w` with `G.Adj v w` and
`G.dist w u + 1 = G.dist v u`, and (1) is the pair of lemmas "exists" and "unique".
Convexity is stated in the same shape. $d(v, A)$ is `G.distTo A v`, an infimum in `ℕ`; it
is `0` for empty `A`, and the statements that use it assume `A` nonempty. Cardinalities
are `Set.ncard`; statements (7), (8) and (9) come with separate finiteness lemmas
because `ncard` of an infinite set is `0`, while $p^k = 0$ is possible for $p = 0$ and
the sum in (9) can be `0`.

**Remark 2 ($p = 0$).** Nothing in (7)–(9) needs $p \ge 1$. For $p = 0$ the tree is a
single edge and the formulas hold with $0^0 = 1$.

**Remark 3 (the finite set $C$).** In (9) the set of contributing points need not be
described exactly: any finite subset of $S$ containing it will do, because the summand
is `0` at a point that is not contributing. Without the condition $C \subseteq S$ the
formula would be false.

**Remark 4 (what is general).** Existence in (1), the first paragraph of (4), the
consequences of the gate equation in (3) and the examples "vertex" and "edge" of (6) hold
in every connected graph, and are stated so.

**Remark 5 (a segment is a path).** The Lean file on segments proves three facts that
the statement above does not list, for later use. The segment $[a, b]$ has
$d(a, b) + 1$ points. For every $k \le d(a, b)$ it has exactly one point $x$ with
$d(a, x) = k$. If $x, y \in [a, b]$ and $d(a, x) \le d(a, y)$, then
$d(a, x) + d(x, y) = d(a, y)$. All three follow from the decomposition
$[a, b] = \{a\} \cup [a', b]$ in the proof of (6): the first because $a \notin [a', b]$;
the second by induction on $k$, since $d(a, x) = d(a', x) + 1$ on $[a', b]$; the third
because the point of $[a, y]$ at distance $d(a, x)$ from $a$ lies in $[a, b]$ by (4),
hence is $x$.

## Lean correspondence

Names of the files under `ForMathlib/` are in the namespace `SimpleGraph`; those of
`QuadraticOrder/Extensions/Tree/` in `QuadraticOrder`. Paths are relative to
`singular_moduli/`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| (1) existence | `SimpleGraph.Connected.exists_adj_dist_add_one_eq` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Metric.lean` | proved |
| (1) uniqueness | `SimpleGraph.IsTree.eq_of_adj_of_dist_add_one_eq` | same | proved |
| fact (M), moving vertex first | `SimpleGraph.IsTree.dist_eq_add_one_or_of_adj` | same | proved |
| (4), first paragraph | `SimpleGraph.Connected.dist_add_one_eq_of_dist_add_dist_eq` | same | proved |
| (2) separation | `SimpleGraph.IsTree.dist_eq_of_adj_of_sides` | same | proved |
| convex set, $d(v, A)$ | `SimpleGraph.IsConvex`, `SimpleGraph.distTo` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Convex.lean` | defined |
| convexity with (1): every neighbour of $c \in S$ one step nearer to some $t \in S$ is in $S$ | `SimpleGraph.IsTree.mem_of_isConvex_of_adj` | same | proved |
| side lemma | `SimpleGraph.IsTree.dist_eq_dist_add_one_of_isConvex` | same | proved |
| (3) gate | `SimpleGraph.IsTree.existsUnique_gate`; separately `SimpleGraph.IsTree.exists_gate`, `SimpleGraph.Connected.eq_of_gate` | same | proved |
| (3) consequences | `SimpleGraph.distTo_eq_dist_of_gate`, `SimpleGraph.distTo_eq_dist_add_distTo_of_gate` | same | proved |
| (4) betweenness | `SimpleGraph.IsTree.mem_of_isConvex_of_dist_add_dist_eq` | same | proved |
| (5) union | `SimpleGraph.IsTree.isConvex_union` | same | proved |
| (6) vertex, edge | `SimpleGraph.isConvex_singleton`, `SimpleGraph.isConvex_pair` | same | proved |
| (6) segment | `SimpleGraph.segment`, `SimpleGraph.IsTree.isConvex_segment`, `SimpleGraph.IsTree.finite_segment`, `SimpleGraph.left_mem_segment`, `SimpleGraph.right_mem_segment`; also `SimpleGraph.IsTree.segment_eq_insert`, `SimpleGraph.IsTree.ncard_segment` ($d(a, b) + 1$ points), `SimpleGraph.IsTree.segment_subset_of_isConvex`, `SimpleGraph.IsTree.existsUnique_mem_segment_dist_eq`, `SimpleGraph.IsTree.dist_add_dist_eq_of_mem_segment` (Remark 5) | `ForMathlib/Combinatorics/SimpleGraph/Tree/Segment.lean` | proved |
| (7) count of neighbours | `SimpleGraph.IsTree.ncard_setOf_adj_dist_eq_add_one` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Regular.lean` | proved |
| (7) branches | `SimpleGraph.IsTree.finite_branch`, `SimpleGraph.IsTree.ncard_branch` | same | proved |
| (8) fibres, $h = 0$ and $h \ge 1$ | `SimpleGraph.Connected.gateFibre_zero`, `SimpleGraph.IsTree.finite_gateFibre`, `SimpleGraph.IsTree.ncard_gateFibre_succ` | same | proved |
| (8) fibres, with $\sigma_k(h)$ | `QuadraticOrder.ncard_gateFibre` | `QuadraticOrder/Extensions/Tree/GateCount.lean` | proved |
| (9) counting formula; finiteness of the set counted | `QuadraticOrder.ncard_setOf_distTo_eq_sum`, `QuadraticOrder.finite_setOf_distTo_eq` | same | proved |

Mathlib supplies (M) as `SimpleGraph.IsTree.dist_eq_dist_add_one_of_adj`, the uniqueness
of paths as `SimpleGraph.IsAcyclic.path_unique`, and "a walk of length the distance is a
path" as `SimpleGraph.Walk.isPath_of_length_eq_dist`. $\sigma_k(h)$ is
`QuadraticOrder.sphere p k h` of `QuadraticOrder/Extensions/LocalFactor.lean`.

## References

* J.-P. Serre, *Trees*, Springer 1980: Chapter I, §2 (trees, geodesics); Chapter II, §1
  (the tree of $\mathrm{SL}_2$ over a local field, which is $(p+1)$-regular for
  $\mathbb{Q}_p$).
* `proofs/q-3-0-1.md` (this repository), Definition 1 and Theorem B — the count this
  document prepares.
