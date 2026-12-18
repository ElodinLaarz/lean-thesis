# thm-tree-count: Theorem B in an abstract regular tree

## Statement

We now replace each endpoint of a path by a vertex, an edge or a whole line. Where can the gate of a solution lie? If the two sets are disjoint, their convex hull consists of the two sets and the shortest path joining them. A gate can lie on either set or in the interior of that path. If the sets meet, their union is already convex, and the difference $w_2-w_1$ tells us how far the gate lies from the intersection.

This proves [Theorem B](q-3-0-1.md) in any $(p+1)$-regular tree for loci in the prescribed position. We need no arithmetic assumptions on $p$.

> **Setting.** Let $T$ be a tree on a vertex set $V$ whose every vertex has exactly $p + 1$
> neighbors ($p \ge 0$ an integer). Notation follows the [lemmas on trees](infra-tree.md): $x \sim y$,
> $d(x, y)$, $d(v, A)$, convex sets, gates, segments $[a, b]$, and
> $\sigma_k(h) = 1$ for $h = 0$, $\sigma_k(h) = (p + 1 - k)\,p^{h-1}$ for $h \ge 1$.
>
> **Loci.** A *locus of type* $\mathsf{V}$ is a singleton $\{a\}$; of type $\mathsf{E}$, an
> edge $\{a, b\}$ with $a \sim b$; and of type $\mathsf{L}$ (a *line*), the image of an
> injective sequence $\gamma : \mathbb{Z} \to V$ with $\gamma(i) \sim \gamma(i + 1)$ for
> all $i$. Set $a(\mathsf{V}) = 0$, $a(\mathsf{E}) = 1$, $a(\mathsf{L}) = 2$, and define the
> *profile* ($k \ge 1$) by $\pi_{\mathsf V}(k) = 0$, $\pi_{\mathsf E}(k) = [k = 1]$, and
> $\pi_{\mathsf L}(k) = 2$.
>
> **Position.** Let $A_1, A_2$ be loci of types $t_1, t_2$, let $w_1, w_2, \mu \ge 0$, and
> set $n = \mu - 2(w_1 + w_2)$. We say $A_1, A_2$ are *in the position prescribed by $\mu$* if:
>
> - for $n < 0$: $\mu$ is even, $A_1 \cap A_2 = \emptyset$, and
>   $\min\{d(b_1, b_2) : b_i \in A_i\} = -n/2$;
> - for $n = 0$: $A_1 \cap A_2$ is a single vertex;
> - for $n > 0$: $A_1 = A_2$ when types are $\mathsf{V}/\mathsf{V}$, or $\mathsf{E}/\mathsf{E}$
>   with $n \ge 2$; the edge lies inside the line for $\mathsf{E}/\mathsf{L}$ and
>   $\mathsf{L}/\mathsf{E}$; $A_1 \cap A_2$ has $n + 1$ points for $\mathsf{L}/\mathsf{L}$;
>   and no configuration is defined otherwise.
>
> Write $a_i = a(t_i)$ and $N(A_1, w_1; A_2, w_2) := \#\{v : d(v, A_1) = w_1,\ d(v, A_2) = w_2\}$. For disjoint loci, $u_i$ denotes the endpoint of the shortest joining path in $A_i$.
>
> **Theorem 1 (loci apart).** Suppose $u_1 \in A_1$ and $u_2 \in A_2$ satisfy
> $D := d(u_1, u_2) \ge 1$ and $D \le d(b_1, b_2)$ for all $b_i \in A_i$. Then
> $$N(A_1, w_1; A_2, w_2) = \begin{cases}
> \sigma_{a_1 + 1}(w_1) & w_2 = w_1 + D,\\
> \pi_{t_1}(w_2 - w_1 - D)\,\sigma_{a_1}(w_1) & w_2 > w_1 + D,\\
> \sigma_{a_2 + 1}(w_2) & w_1 = w_2 + D,\\
> \pi_{t_2}(w_1 - w_2 - D)\,\sigma_{a_2}(w_2) & w_1 > w_2 + D,\\
> \sigma_2\bigl(\tfrac12(w_1 + w_2 - D)\bigr) & |w_1 - w_2| < D \le w_1 + w_2,\ w_1 + w_2 - D \text{ even},\\
> 0 & \text{otherwise.}\end{cases}$$
>
> **Theorem 2 (loci meeting).** Suppose $I := A_1 \cap A_2$ is finite with $m + 1 \ge 1$
> points. Put $\pi^{(m)}_t := \pi_t$ when $m = 0$ or $t = \mathsf{L}$, and
> $\pi^{(m)}_t := 0$ otherwise. Then
> $$N(A_1, w_1; A_2, w_2) = \begin{cases}
> \sigma_{a_1 + a_2}(w_1) & w_1 = w_2,\ m = 0,\\
> 2\,\sigma_{a_1 + a_2 - 1}(w_1) + (m - 1)\,\sigma_{a_1 + a_2 - 2}(w_1) & w_1 = w_2,\ m \ge 1,\\
> \pi^{(m)}_{t_1}(w_2 - w_1)\,\sigma_{a_1}(w_1) & w_1 < w_2,\\
> \pi^{(m)}_{t_2}(w_1 - w_2)\,\sigma_{a_2}(w_2) & w_2 < w_1.\end{cases}$$
>
> **Theorem 3 (Theorem B of [Question 3.0.1](q-3-0-1.md) in an abstract tree).** Whenever $A_1, A_2$
> stand in the position prescribed by $\mu$,
> $$N(A_1, w_1; A_2, w_2) = N_p(t_1, w_1;\, t_2, w_2;\, \mu),$$
> where the right-hand side is the closed form of [Question 3.0.1](q-3-0-1.md), Theorem B.

## Role in the development

The [gate formula](infra-tree.md) counts vertices once we know how many edges at each gate stay inside the convex hull. Theorems 1 and 2 compute those degrees for disjoint and intersecting loci. Theorem 3 expresses the result in terms of $\mu$, the parameter that the [matrix calculation](thm-tree-dictionary.md) will supply.

## Proof

Statements (1)-(9) and fact (M) are cited from the [lemmas on trees](infra-tree.md). For a convex set
$S$ and $c \in S$, write $\deg_S(c)$ for the number of neighbors of $c$ inside $S$.

### Part 0. Distances and degrees in unions of convex sets

**(10) Intersection.** *The intersection of two convex sets $X, Y$ is convex.* For
$c \neq t$ in $X \cap Y$, the neighbor of $c$ toward $t$ belongs to both $X$ and $Y$.

**(11) The gate in an intersection.** *Let $X, Y$ be convex with $x_0 \in X \cap Y$, and
let $c \in X$. Then the gate $g$ of $c$ in $Y$ lies in $X \cap Y$, and
$d(c, Y) = d(c, X \cap Y)$.* Because $d(c, x_0) = d(c, g) + d(g, x_0)$, betweenness (4)
puts $g \in X$. Hence $g$ satisfies the gate equation of $c$ inside $X \cap Y$ as well, so
both distances equal $d(c, g)$ by (3).

**(12) Neighbors in a union.** *Let $X, Y$ be intersecting convex sets. Every neighbor
of $c \in X \setminus Y$ belonging to $Y$ also belongs to $X$, so $\deg_{X \cup Y}(c) = \deg_X(c)$.
For any vertex $c$ of finite degree, $\deg_{X \cup Y}(c) + \deg_{X \cap Y}(c) = \deg_X(c) + \deg_Y(c)$.*
If $c' \in Y$ is adjacent to $c \in X \setminus Y$ and $g$ is the gate of $c$ in $Y$, then
$1 = d(c, c') = d(c, g) + d(g, c')$ with $d(c, g) \ge 1$ forces $c' = g \in X$ by (11); the
second identity is inclusion-exclusion on the neighbor set of $c$.

**(13) The bridge.** *Let $X_1, X_2$ be convex, with $a_i \in X_i$ minimizing distance at
$D := d(a_1, a_2) \ge 1$ ($D \le d(b_1, b_2)$ for all $b_i \in X_i$). Then*
$$d(b_1, b_2) = d(b_1, a_1) + D + d(a_2, b_2) \qquad (b_1 \in X_1,\ b_2 \in X_2).$$
Let $u$ be the neighbor of $a_1$ toward $a_2$. Since $d(u, a_2) = D - 1 < D$, we have
$u \notin X_1$, so the side lemma gives $d(b_1, u) = d(b_1, a_1) + 1$ for all $b_1 \in X_1$.
Next, let $g$ be the gate of $a_1$ in $X_2$; from $D = d(a_1, g) + d(g, a_2)$ and
$d(a_1, g) \ge D$ we get $g = a_2$, so $d(a_1, b_2) = D + d(a_2, b_2)$ for $b_2 \in X_2$.
Then $d(u, b_2) \le d(u, a_2) + d(a_2, b_2) = d(a_1, b_2) - 1$, forcing
$d(b_2, a_1) = d(b_2, u) + 1$ by (M), and separation (2) across $a_1 \sim u$ yields
$d(b_2, b_1) = d(b_2, u) + 1 + d(a_1, b_1) = d(b_2, a_1) + d(a_1, b_1)$.

**(14) Neighbors in a segment.** *Vertices $c, x \in [a, b]$ are adjacent if and only if
$d(a, x) = d(a, c) \pm 1$; hence $\deg_{[a, b]}(c) = [c \neq a] + [c \neq b]$ for
$c \in [a, b]$.* Adjacent vertices have distances differing by $1$ by (M). Conversely, of
two points in $[a, b]$, the closer one to $a$ lies between $a$ and the other (`infra-tree`,
Remark 4), giving $d(c, x) = |d(a, c) - d(a, x)|$. Since $[a, b]$ contains a unique vertex
at each distance $0, \dots, d(a, b)$ from $a$, $c$ has one neighbor in $[a, b]$ at distance
$d(a, c) - 1$ when $c \neq a$, and one at distance $d(a, c) + 1$ when $c \neq b$.

### Part 1: loci

Let $A$ be a locus of type $t$.

**(L1) A line is a geodesic:** $d(\gamma(i), \gamma(j)) = |i - j|$. Induct on $k \ge 0$
to prove $d(\gamma(i), \gamma(i + k)) = k$ for all $i$. The cases $k = 0, 1$ follow from
$\gamma(i) \sim \gamma(i + 1)$; assuming the identity for $k - 1$ and $k$ ($k \ge 1$), (M) gives
$d(\gamma(i), \gamma(i + k + 1)) \in \{k + 1, k - 1\}$, and $k - 1$ would make
$\gamma(i + k + 1)$ and $\gamma(i + k - 1)$ both equal to the neighbor of $\gamma(i + k)$
toward $\gamma(i)$, contradicting injectivity and (1).

**(L2) $A$ is nonempty and convex.** Singletons and edges are covered by (6); on a line,
when $i \neq j$, the neighbor $\gamma(i \pm 1)$ stepping toward $j$ is closer to $\gamma(j)$
by (L1).

**(L3) $\deg_A(c) = a(t)$ for every $c \in A$.** A vertex has $0$ neighbors in itself and
each endpoint of an edge has $1$; on a line, (L1) gives $\gamma(j) \sim \gamma(i)$ if and
only if $j = i \pm 1$.

**(L4) Any nonempty finite convex subset $I \subseteq A$ is a segment.** Every nonempty
subset of a vertex or an edge is a singleton or the edge itself, both of which are segments.
On a line, let $i_0 \le i_1$ be the minimum and maximum indices in $I$;
every $\gamma(j)$ with $i_0 \le j \le i_1$ lies between $\gamma(i_0)$ and $\gamma(i_1)$
by (L1), hence in $I$ by (4), so $I = \gamma([i_0, i_1]) = [\gamma(i_0), \gamma(i_1)]$.

**(L5) The side profile.** *Let $I \subseteq A$ be nonempty, finite, and convex with
$m + 1$ points, and let $k \ge 1$. Then $\#\{c \in A : d(c, I) = k\}$ equals $\pi_t(k)$
when $m = 0$ or $t = \mathsf{L}$, and $0$ otherwise.* For a vertex or a full edge $I = A$,
no such $c$ exists; for $I = \{a\}$ on an edge $\{a, b\}$, the unique point is $b$ at
distance $1$. On a line, $I = \gamma([i_0, i_1])$ by (L4); by (L1), $\gamma(i_0)$ is the
gate of $\gamma(j)$ for $j < i_0$ ($d(\gamma(j), I) = i_0 - j$) and $\gamma(i_1)$ is the
gate for $j > i_1$ ($d(\gamma(j), I) = j - i_1$), giving the two distinct points
$\gamma(i_0 - k)$ and $\gamma(i_1 + k)$. Setting $I = \{a\}$ gives
$\#\{c \in A : d(c, a) = k\} = \pi_t(k)$.

### Part 2: proof of Theorem 1

Put $B = [u_1, u_2]$ and $S = A_1 \cup B \cup A_2$. By (13),
$$d(b_1, b_2) = d(b_1, u_1) + D + d(u_2, b_2) \qquad (b_1 \in A_1,\ b_2 \in A_2). \tag{B}$$

*The skeleton.* For $c \in A_1 \cap B$, (B) gives $d(c, u_2) = d(c, u_1) + D$ while
$d(u_1, c) + d(c, u_2) = D$, forcing $c = u_1$; meanwhile $A_1 \cap A_2 = \emptyset$ since
$D \ge 1$. Thus $A_1 \cap (B \cup A_2) = \{u_1\}$ and symmetrically
$(A_1 \cup B) \cap A_2 = \{u_2\}$, so $S$ is convex by applying (5) twice.

*Distances.* On $A_1$, (B) shows $d(c, A_1) = 0$ and $d(c, A_2) = d(c, u_1) + D$. On $B$,
for any $b_1 \in A_1$ the triangle inequality gives
$d(b_1, u_1) + D = d(b_1, u_2) \le d(b_1, c) + d(c, u_2)$, so
$d(b_1, c) \ge d(b_1, u_1) + d(u_1, c)$, and the triangle inequality gives the reverse bound. Thus $u_1$ is the
gate of $c$ in $A_1$; hence $d(c, A_1) = d(u_1, c)$ and symmetrically
$d(c, A_2) = d(c, u_2) = D - d(u_1, c)$. Points on $A_2$ behave symmetrically.

*Degrees.* The path adds just one edge at $u_i$ and none elsewhere on $A_i$. Thus (12) and (L3) give $\deg_S(c)=a_i$ for $c\in A_i\setminus\{u_i\}$ and $\deg_S(u_i)=a_i+1$. Each interior vertex of $B$ has degree $2$ in $S$ by (14).

*Contributing points.* Apply the counting formula (9). When $w_1 + D \le w_2$, write
$k = w_2 - w_1 - D \ge 0$. A point $c \in A_1$ contributes if and only if
$d(c, u_1) = k$ (at height $w_1$), whereas no interior point of $B$ (which would need
$2j = D + w_1 - w_2 \le 0$) and no point of $A_2$ contributes. Hence $u_1$ (degree
$a_1 + 1$) contributes when $k = 0$, and $\pi_{t_1}(k)$ points of degree $a_1$ contribute
when $k \ge 1$ by (L5). Exchanging indices handles $w_2 + D \le w_1$.

When $|w_1-w_2|<D$, the gate must lie inside $B$. Write $j$ for its distance from $u_1$ and $h$ for the height above it. Solving $w_1=h+j$ and $w_2=h+D-j$ gives
$$j=\frac{w_1+D-w_2}{2},\qquad h=\frac{w_1+w_2-D}{2}.$$
The strict inequality gives $0<j<D$. Both $j$ and $h$ are integers with $h\ge 0$ precisely when $w_1+w_2-D$ is even and nonnegative. The unique gate then has degree $2$ and contributes $\sigma_2(h)$. $\square$

### Part 3: proof of Theorem 2

The union $S = A_1 \cup A_2$ is convex by (5), and $I = A_1 \cap A_2$ is convex by (10).
By (11), $d(c, A_1) = 0$ and $d(c, A_2) = d(c, I)$ for $c \in A_1$, and symmetrically on
$A_2$; thus $c \in A_1$ contributes iff $w_1 + d(c, I) = w_2$, and $c \in A_2$ contributes
iff $w_2 + d(c, I) = w_1$.

If $w_1 < w_2$, the contributing points are those $c \in A_1$ at distance $w_2 - w_1 \ge 1$
from $I$. They lie outside $A_2$, so $\deg_S(c) = a_1$ by (12) and (L3), sit at height
$w_1$, and number $\pi^{(m)}_{t_1}(w_2 - w_1)$ by (L5); the case $w_2 < w_1$ is symmetric.

If $w_1 = w_2 = w$, the contributing points form $I$, each at height $w$ and with
$\deg_S(c) = a_1 + a_2 - \deg_I(c)$ by (12) and (L3). By (L4), $I$ is a segment $[x, y]$
of length $d(x, y) = m$; thus $\deg_I = 0$ when $m = 0$, while for $m \ge 1$, (14) gives
$\deg_I = 1$ at the $2$ endpoints and $\deg_I = 2$ at the $m - 1$ interior vertices. $\square$

### Part 4: proof of Theorem 3

For $n < 0$, write $\mu = 2\xi$; then $A_1, A_2$ are disjoint at minimal distance
$D = w_1 + w_2 - \xi \ge 1$, and substituting into Theorem 1 reproduces case (I) of
Theorem B in [Question 3.0.1](q-3-0-1.md): $w_2 = w_1 + D$ corresponds to $\xi = 2w_1$
($B = \sigma_{1 + a_1}(w_1)$, $S_1 = S_2 = 0$), $w_2 > w_1 + D$ corresponds to $\xi > 2w_1$
($B = 0$, $S_2 = 0$, $S_1 = \pi_{t_1}(\xi - 2w_1)\sigma_{a_1}(w_1)$ using
$\sigma_1(w) = p^w$), and $|w_1 - w_2| < D$ corresponds to $\xi < 2\min(w_1, w_2)$
($B = [2 \mid \xi]\,\sigma_2(\xi/2)$).

For $n = 0$, Theorem 2 with $m = 0$ matches case (II). When both types are $\mathsf{L}$,
their single common vertex has degree $4$ in $S$ by (12), forcing $p + 1 \ge 4$, so the
$p = 2$ exception does not occur in the tree.

For $n > 0$, Theorem 2 with $m = 0$ ($\mathsf{V}/\mathsf{V}$), $m = 1$
($\mathsf{E}/\mathsf{E}$ and $\mathsf{E}/\mathsf{L}$), and $m = n$ ($\mathsf{L}/\mathsf{L}$)
produces each row of table (III) in Theorem B. $\square$

## Remarks

**Remark 1 (organization).** Unlike [Question 3.0.1](q-3-0-1.md), Part 2, which separates cases (II)
and (III), every position with $n \ge 0$ is unified here under Theorem 2, parametrized solely
by the edge length $m$ of $A_1 \cap A_2$ ($m = 0, 1, 1, n$).

**Remark 2 (arbitrary degree $p + 1$).** Theorems 1-3 hold for all integers $p \ge 0$.
In valid tree configurations, the truncated subtraction $p + 1 - k$ inside $\sigma_k$
never sees $k > p + 1$, because $k$ counts neighbors of a vertex inside a subset; two
crossing lines cannot occur unless $p \ge 3$.

## Appendix: Lean correspondence

Paths are relative to `singular_moduli/`. Declarations under `ForMathlib/` live in
namespace `SimpleGraph`, and all others in `QuadraticOrder`. For $n < 0$, the Lean
predicate `InPosition` requires minimal-distance points $a_i \in A_i$ with
$d(a_1, a_2) = w_1 + w_2 - \mu/2$, together with disjointness (which follows from
$d(a_1, a_2) \ge 1$). For $\mathsf{L}/\mathsf{L}$ with $n > 0$, the condition
`(A₁ ∩ A₂).ncard = n + 1` excludes infinite intersections because `Set.ncard` returns `0`
on infinite sets. Every defined position agrees with `localFactor` without discrepancy.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| (10) intersection | `SimpleGraph.IsTree.isConvex_inter` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Glue.lean` | proved |
| (11) gate in an intersection | `SimpleGraph.IsTree.exists_gate_mem_inter`, `SimpleGraph.IsTree.distTo_eq_distTo_inter` | same | proved |
| (12) neighbors in a union | `SimpleGraph.IsTree.mem_of_adj_of_notMem`, `SimpleGraph.IsTree.neighborSet_inter_union_of_notMem`, `SimpleGraph.ncard_neighborSet_inter_union` | same | proved |
| (13) the bridge | `SimpleGraph.IsTree.dist_eq_of_isConvex_of_forall_le` | same | proved |
| (14) neighbors in a segment | `SimpleGraph.IsTree.adj_iff_of_mem_segment`, `SimpleGraph.IsTree.ncard_neighborSet_inter_segment`, `SimpleGraph.IsTree.exists_setOf_mem_segment_dist_eq`, `SimpleGraph.IsTree.segment_eq_pair` | same | proved |
| loci, profile, position | `QuadraticOrder.IsLocus`, `QuadraticOrder.LocusType.profile`, `QuadraticOrder.InPosition` | `QuadraticOrder/Extensions/Tree/Locus.lean` | defined |
| (L1) line is a geodesic | `QuadraticOrder.dist_line`, `QuadraticOrder.adj_line_iff` | same | proved |
| (L2) nonempty, convex | `QuadraticOrder.IsLocus.nonempty`, `QuadraticOrder.IsLocus.isConvex`, `QuadraticOrder.isConvex_range_line` | same | proved |
| (L3) degrees | `QuadraticOrder.IsLocus.ncard_neighborSet_inter`, `QuadraticOrder.neighborSet_inter_range_line` | same | proved |
| (L4) finite convex subsets are segments | `QuadraticOrder.IsLocus.exists_segment_eq`, `QuadraticOrder.exists_eq_image_Icc_of_subset_range_line`, `QuadraticOrder.segment_line` | `QuadraticOrder/Extensions/Tree/LocusProfile.lean` | proved |
| (L5) side profile | `QuadraticOrder.sideProfile`, `QuadraticOrder.IsLocus.setOf_distTo_eq`, `QuadraticOrder.IsLocus.setOf_dist_eq`, `QuadraticOrder.distTo_image_Icc_line`, `QuadraticOrder.setOf_distTo_image_Icc_line` | same | proved |
| (9) over contributing points (Part 3) | `QuadraticOrder.ncard_setOf_distTo_eq_sum_toFinset`, `QuadraticOrder.ncard_setOf_distTo_eq_ncard_mul`, `QuadraticOrder.mem_union_and_contributing_iff` | `QuadraticOrder/Extensions/Tree/Skeleton.lean` | proved |
| Part 2: bridge skeleton and degrees | `QuadraticOrder.IsBridge`, `IsBridge.of_forall_le`, `IsBridge.symm`, `IsBridge.skeleton_comm`, `IsBridge.isConvex_left_union`, `IsBridge.isConvex_skeleton`, `IsBridge.dist_eq_of_mem_left`, `IsBridge.distTo_right_of_mem_left`, `IsBridge.distTo_left_of_mem_segment`, `IsBridge.eq_of_mem_left_of_mem_segment`, `IsBridge.notMem_right_of_mem_left`, `IsBridge.neighborSet_inter_skeleton_of_mem_left`, `IsBridge.ncard_neighborSet_inter_skeleton_left`, `IsBridge.ncard_neighborSet_inter_skeleton_of_mem_segment` | `QuadraticOrder/Extensions/Tree/Bridge.lean` | proved |
| Theorem 1 (loci apart) | `QuadraticOrder.apartCount`, `QuadraticOrder.ncard_setOf_distTo_of_forall_dist_le` | `QuadraticOrder/Extensions/Tree/Apart.lean` | proved |
| Theorem 2 (loci meeting) | `QuadraticOrder.meetCount`, `QuadraticOrder.ncard_setOf_distTo_of_inter_finite` | `QuadraticOrder/Extensions/Tree/Meet.lean` | proved |
| Part 4 arithmetic | `QuadraticOrder.sphere_one`, `QuadraticOrder.sideCount_eq`, `QuadraticOrder.localFactor_of_lt`, `QuadraticOrder.apartCount_eq_localFactor`, `QuadraticOrder.meetCount_zero`, `QuadraticOrder.localFactor_two_mul_add`, `QuadraticOrder.meetCount_zero_eq_localFactor`, `QuadraticOrder.meetCount_vertex_vertex`, `QuadraticOrder.meetCount_edge_edge`, `QuadraticOrder.meetCount_edge_line`, `QuadraticOrder.meetCount_line_edge`, `QuadraticOrder.meetCount_line_line` | `QuadraticOrder/Extensions/Tree/CountArith.lean` | proved |
| Theorem 3, case by case | `QuadraticOrder.ncard_setOf_distTo_eq_localFactor_of_apart`, `QuadraticOrder.ncard_setOf_distTo_eq_localFactor_of_inter_eq_singleton`, `QuadraticOrder.IsLocus.deg_add_deg_le`, `QuadraticOrder.ncard_setOf_distTo_eq_localFactor_of_eq_vertex`, `…_of_eq_edge`, `…_of_edge_subset_line`, `…_of_line_supset_edge`, `…_of_line_line` | `QuadraticOrder/Extensions/Tree/TreeCount.lean` | proved |
| **Theorem 3** (Theorem B of `q-3-0-1`) | `QuadraticOrder.ncard_setOf_distTo_eq_localFactor` | same | proved |

The closed form $N_p(t_1, w_1; t_2, w_2; \mu)$ is `QuadraticOrder.localFactor`, $\sigma_k(h)$
is `QuadraticOrder.sphere p k h`, and $a(t)$ is `QuadraticOrder.LocusType.deg` in
`QuadraticOrder/Extensions/LocalFactor.lean`. Regularity is stated as
`∀ v, (G.neighborSet v).ncard = p + 1`, and all declarations are checked in
`QuadraticOrder/Harness/AxiomAudit.lean`.

## References

- `proofs/q-3-0-1.md` (this repository): Definition 1, Theorem B, Part 2.
- `proofs/infra-tree.md` (this repository): statements (1)-(9).
- J.-P. Serre, *Trees*, Springer 1980, Chapter I, §2.
