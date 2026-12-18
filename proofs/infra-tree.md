# Metric geometry of trees and the gate counting formula

## Statement

Let $T$ be a tree (possibly infinite), with adjacency $x \sim y$, graph distance $d(x, y)$, and set distance $d(v, A) := \min_{a \in A} d(v, a)$ for nonempty $A$. Across every edge $x \sim y$ and for every vertex $z$, the triangle inequality and absence of odd cycles force
$$d(z, x) = d(z, y) + 1 \qquad\text{or}\qquad d(z, y) = d(z, x) + 1.$$
Call a vertex set $S$ *convex* if for every distinct pair $c, t \in S$, the unique neighbor of $c$ on the geodesic to $t$ also lies in $S$.

> **Lemma 1 (Geodesics, convexity, and gates).** In any tree $T$:
> * **(a)** *Unique neighbor toward a target:* for $v \neq u$, there is a unique neighbor $w \sim v$ with $d(w, u) + 1 = d(v, u)$. If $d(x, y) + d(y, t) = d(x, t)$ with $x \neq y$, the neighbor of $x$ toward $y$ equals that toward $t$, and every convex set containing $x$ and $t$ contains $y$.
> * **(b)** *Separation:* for an edge $c \sim u$, if $d(v, c) = d(v, u) + 1$ and $d(t, u) = d(t, c) + 1$, then $d(v, t) = d(v, u) + 1 + d(c, t)$.
> * **(c)** *Gates:* let $S$ be convex. If $c \in S$, $u \notin S$, and $c \sim u$, then $d(s, u) = d(s, c) + 1$ for all $s \in S$. When $S \neq \emptyset$, every vertex $v$ has a unique *gate* $c \in S$ such that $d(v, s) = d(v, c) + d(c, s)$ for all $s \in S$; consequently, $d(v, S) = d(v, c)$ and $d(v, A) = d(v, c) + d(c, A)$ for every nonempty $A \subseteq S$.
> * **(d)** *Segments and convex unions:* if $S_1, S_2$ are convex with $S_1 \cap S_2 \neq \emptyset$, then $S_1 \cup S_2$ is convex. Singletons, edges, and segments $[a, b] := \{x : d(a, x) + d(x, b) = d(a, b)\}$ are convex. Moreover, $[a, b]$ has size $d(a, b) + 1$ with a unique vertex at each distance $0 \le k \le d(a, b)$ from $a$, satisfies $d(a, x) + d(x, y) = d(a, y)$ for $x, y \in [a, b]$ with $d(a, x) \le d(a, y)$, and lies in every convex set containing $a$ and $b$.

> **Lemma 2 (Branches and gate fibers).** In a $(p + 1)$-regular tree ($p \ge 0$), let $S$ be convex, $c \in S$, and $k := \deg_S(c)$ the number of neighbors of $c$ in $S$. For every $h \ge 0$, the fiber $\{v : \operatorname{gate}_S(v) = c,\ d(v, c) = h\}$ is finite of cardinality $\sigma_k(h)$ (where $\sigma_k(0) = 1$ and $\sigma_k(h) = (p + 1 - k)p^{h-1}$ for $h \ge 1$).

> **Theorem 3 (The gate counting formula).** In a $(p + 1)$-regular tree, let $S$ be convex, let $A_1, A_2 \subseteq S$ be nonempty, and let $w_1, w_2 \ge 0$. For $c \in S$, set $a_i(c) := d(c, A_i)$ and $k(c) := \deg_S(c)$, and call $c$ *contributing* if $a_1(c) \le w_1$, $a_2(c) \le w_2$, and $w_1 - a_1(c) = w_2 - a_2(c)$. Whenever a finite set $C \subseteq S$ contains all contributing vertices,
> $$\#\{v : d(v, A_1) = w_1,\ d(v, A_2) = w_2\} = \sum_{c \in C \text{ contributing}} \sigma_{k(c)}\bigl(w_1 - a_1(c)\bigr).$$

## Role in the development

Theorem 3 reduces the two-distance counting problem defining $N_p$ in [q-3-0-1.md](q-3-0-1.md) to a finite sum over the convex hull $S$ of $A_1 \cup A_2$. [thm-tree-count.md](thm-tree-count.md) evaluates this sum on every pair of loci to match $N^{\mathrm{cl}}_p$.

## Proof

### Proof of Lemma 1

For (a), the first step $w$ on a shortest path from $v$ to $u$ satisfies $d(w, u) + 1 = d(v, u)$, and uniqueness of simple paths in a tree makes $w$ unique. When $d(x, y) + d(y, t) = d(x, t)$ ($x \neq y$), the neighbor $w$ of $x$ toward $y$ satisfies $d(w, t) \le d(w, y) + d(y, t) = d(x, t) - 1$, making $w$ the neighbor toward $t$; inducting on $d(x, y)$ places $y$ in any convex set containing $x, t$.

For (b), induct on $d(v, u)$ and then on $d(c, t)$. The base cases $v = u$ and $t = c$ hold by hypothesis. Stepping from $v$ to its neighbor $v'$ toward $u$ preserves $d(v', c) = d(v', u) + 1$ by the parity relation, and stepping from $t$ to its neighbor $t'$ toward $c$ gives $d(v, t') = d(v, u) + 1 + d(c, t')$ by induction. If $d(v, t)$ dropped to $d(v, t') - 1$, then the neighbor $q$ of $v$ toward $t$ would satisfy $d(q, t') = d(v, t') - 1$, forcing $q = v'$ by (a), contradicting $d(v', t) = d(v, t') = d(q, t) + 2$.

For (c), if $d(s, u) \neq d(s, c) + 1$ for some $s \in S$, then parity makes $u$ the neighbor of $c$ toward $s$, contradicting $u \notin S$. Choosing $c \in S$ to minimize $d(v, c)$ puts the neighbor $u$ of $c$ toward $v$ (when $v \neq c$) outside $S$, so separation across $c \sim u$ gives $d(v, s) = d(v, c) + d(c, s)$ for all $s \in S$. Evaluating two gates at each other gives $d(c, c') = 0$, and minimizing over $a \in A$ yields $d(v, A) = d(v, c) + d(c, A)$.

For (d), if $c \in S_1$ and $t \in S_2$ are distinct and $x_0 \in S_1 \cap S_2$, let $g$ be the gate of $t$ in $S_1$: if $c \neq g$, the neighbor of $c$ toward $g$ lies in $S_1$ and equals the neighbor toward $t$ by (a); if $c = g$, then $d(x_0, g) + d(g, t) = d(x_0, t)$ puts $g \in S_2$ by (a), keeping the neighbor in $S_2$. Singletons and edges are convex directly; writing $[a, b] = \{a, a'\} \cup [a', b]$ (where $a'$ is the neighbor of $a$ toward $b$) proves all properties of $[a, b]$ by induction on $d(a, b)$. $\blacksquare$

### Proof of Lemma 2

For any $v \neq c$, parity and Lemma 1(a) leave exactly $p$ neighbors $w \sim v$ with $d(w, c) = d(v, c) + 1$. Inducting on $j \ge 0$, for any edge $c \sim u$ the branch $B_j(u) := \{v : d(v, u) = j,\ d(v, c) = j + 1\}$ therefore has size $p^j$. At $h = 0$ the fiber is $\{c\}$ of size $1 = \sigma_k(0)$. For $h \ge 1$, the fiber partitions disjointly over the $p + 1 - k$ neighbors $u \notin S$ of $c$ into the branches $B_{h-1}(u)$ (by Lemma 1(b)-(c)), giving size $(p + 1 - k)p^{h-1} = \sigma_k(h)$. $\blacksquare$

### Proof of Theorem 3

If $v$ has gate $c \in S$, then $d(v, A_i) = d(v, c) + a_i(c)$ by Lemma 1(c), so $d(v, A_i) = w_i$ holds for both $i$ if and only if $c$ contributes and $d(v, c) = w_1 - a_1(c)$. Summing the fiber sizes from Lemma 2 over contributing $c \in C$ gives the formula. $\blacksquare$

## Appendix: Lean correspondence

Declarations under `ForMathlib/` lie in namespace `SimpleGraph`; those under `QuadraticOrder/Extensions/Tree/` lie in namespace `QuadraticOrder`. Paths are relative to `singular_moduli/`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Lemma 1(a)-(b): neighbor, betweenness, separation | `SimpleGraph.Connected.exists_adj_dist_add_one_eq`, `SimpleGraph.IsTree.eq_of_adj_of_dist_add_one_eq`, `SimpleGraph.IsTree.dist_eq_add_one_or_of_adj`, `SimpleGraph.Connected.dist_add_one_eq_of_dist_add_dist_eq`, `SimpleGraph.IsTree.dist_eq_of_adj_of_sides` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Metric.lean` | proved |
| Lemma 1(c)-(d): convexity, gates, unions | `SimpleGraph.IsConvex`, `SimpleGraph.distTo`, `SimpleGraph.IsTree.mem_of_isConvex_of_adj`, `SimpleGraph.IsTree.dist_eq_dist_add_one_of_isConvex`, `SimpleGraph.IsTree.existsUnique_gate`, `SimpleGraph.IsTree.exists_gate`, `SimpleGraph.Connected.eq_of_gate`, `SimpleGraph.distTo_eq_dist_of_gate`, `SimpleGraph.distTo_eq_dist_add_distTo_of_gate`, `SimpleGraph.IsTree.mem_of_isConvex_of_dist_add_dist_eq`, `SimpleGraph.IsTree.isConvex_union`, `SimpleGraph.isConvex_singleton`, `SimpleGraph.isConvex_pair` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Convex.lean` | proved |
| Lemma 1(d): segments | `SimpleGraph.segment`, `SimpleGraph.IsTree.isConvex_segment`, `SimpleGraph.IsTree.finite_segment`, `SimpleGraph.left_mem_segment`, `SimpleGraph.right_mem_segment`, `SimpleGraph.IsTree.segment_eq_insert`, `SimpleGraph.IsTree.ncard_segment`, `SimpleGraph.IsTree.segment_subset_of_isConvex`, `SimpleGraph.IsTree.existsUnique_mem_segment_dist_eq`, `SimpleGraph.IsTree.dist_add_dist_eq_of_mem_segment` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Segment.lean` | proved |
| Lemma 2: branches and gate fibers | `SimpleGraph.IsTree.ncard_setOf_adj_dist_eq_add_one`, `SimpleGraph.IsTree.finite_branch`, `SimpleGraph.IsTree.ncard_branch`, `SimpleGraph.Connected.gateFibre_zero`, `SimpleGraph.IsTree.finite_gateFibre`, `SimpleGraph.IsTree.ncard_gateFibre_succ`, `QuadraticOrder.ncard_gateFibre` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Regular.lean`, `QuadraticOrder/Extensions/Tree/GateCount.lean` | proved |
| Theorem 3: gate counting formula | `QuadraticOrder.ncard_setOf_distTo_eq_sum`, `QuadraticOrder.finite_setOf_distTo_eq` | `QuadraticOrder/Extensions/Tree/GateCount.lean` | proved |

## References

- J.-P. Serre, *Trees*, Springer 1980: Chapter I, §2 (trees, geodesics); Chapter II, §1 (the $(p+1)$-regular tree of $\mathrm{SL}_2(\mathbb{Q}_p)$).
- [q-3-0-1.md](q-3-0-1.md), Definition 1.
