# Closed-form vertex count in an abstract regular tree

## Statement

Write $N(A_1, w_1; A_2, w_2) := \#\{v : d(v, A_1) = w_1,\ d(v, A_2) = w_2\}$ for loci $A_1, A_2$ of types $t_1, t_2$ in a $(p + 1)$-regular tree ([q-3-0-1.md](q-3-0-1.md), Definition 1), with $a_i := a(t_i)$ and profile $\pi_{\mathsf{V}}(k) := 0$, $\pi_{\mathsf{E}}(k) := [k = 1]$, $\pi_{\mathsf{L}}(k) := 2$ ($k \ge 1$).

> **Lemma 1 (Convexity, degrees, and profiles of loci).** Let $X, Y$ be convex sets in a tree $T$.
> * **(a)** $X \cap Y$ is convex. If $X \cap Y \neq \emptyset$ and $c \in X$, the gate of $c$ in $Y$ lies in $X \cap Y$, so $d(c, Y) = d(c, X \cap Y)$; if in addition $c \notin Y$, then $\deg_{X \cup Y}(c) = \deg_X(c)$. For every $c$ of finite degree, $\deg_{X \cup Y}(c) + \deg_{X \cap Y}(c) = \deg_X(c) + \deg_Y(c)$.
> * **(b)** If $u_1 \in X$ and $u_2 \in Y$ realize the minimum distance $D := d(u_1, u_2) \ge 1$ between $X$ and $Y$, then $d(b_1, b_2) = d(b_1, u_1) + D + d(u_2, b_2)$ for all $b_1 \in X$, $b_2 \in Y$. On any segment $[a, b]$, $\deg_{[a, b]}(c) = [c \neq a] + [c \neq b]$.
> * **(c)** Every locus $A$ of type $t$ is nonempty and convex with constant internal degree $\deg_A(c) = a(t)$ (every line $\gamma$ satisfies $d(\gamma(i), \gamma(j)) = |i - j|$). Every nonempty finite convex subset $I \subseteq A$ is a segment of size $m + 1$, and for each $k \ge 1$ we have $\#\{c \in A : d(c, I) = k\} = \pi^{(m)}_t(k)$, where $\pi^{(m)}_t := \pi_t$ when $m = 0$ or $t = \mathsf{L}$, and $\pi^{(m)}_t := 0$ otherwise.

> **Proposition 2 (Disjoint loci).** In a $(p + 1)$-regular tree, let $A_1, A_2$ be disjoint loci of types $t_1, t_2$ at minimum distance $D := d(u_1, u_2) \ge 1$ ($u_i \in A_i$). Then $N(A_1, w_1; A_2, w_2)$ equals
> $$\begin{cases} \sigma_{a_1 + 1}(w_1) & w_2 = w_1 + D,\\ \pi_{t_1}(w_2 - w_1 - D)\,\sigma_{a_1}(w_1) & w_2 > w_1 + D,\\ \sigma_{a_2 + 1}(w_2) & w_1 = w_2 + D,\\ \pi_{t_2}(w_1 - w_2 - D)\,\sigma_{a_2}(w_2) & w_1 > w_2 + D,\\ \sigma_2\bigl(\tfrac{1}{2}(w_1 + w_2 - D)\bigr) & |w_1 - w_2| < D \le w_1 + w_2,\ w_1 + w_2 - D \text{ even},\\ 0 & \text{otherwise.} \end{cases}$$

> **Proposition 3 (Intersecting loci).** In a $(p + 1)$-regular tree, let $A_1, A_2$ be loci of types $t_1, t_2$ whose intersection $I := A_1 \cap A_2$ is finite of size $m + 1 \ge 1$. Then $N(A_1, w_1; A_2, w_2)$ equals
> $$\begin{cases} \sigma_{a_1 + a_2}(w_1) & w_1 = w_2,\ m = 0,\\ 2\,\sigma_{a_1 + a_2 - 1}(w_1) + (m - 1)\,\sigma_{a_1 + a_2 - 2}(w_1) & w_1 = w_2,\ m \ge 1,\\ \pi^{(m)}_{t_1}(w_2 - w_1)\,\sigma_{a_1}(w_1) & w_1 < w_2,\\ \pi^{(m)}_{t_2}(w_1 - w_2)\,\sigma_{a_2}(w_2) & w_2 < w_1. \end{cases}$$

> **Theorem 4 (The closed form holds in every regular tree).** In any $(p + 1)$-regular tree ($p \ge 0$), if loci $A_1, A_2$ of types $t_1, t_2$ stand in the position prescribed by $\mu$ ([q-3-0-1.md](q-3-0-1.md), Definition 1), then
> $$\#\{v : d(v, A_1) = w_1,\ d(v, A_2) = w_2\} = N^{\mathrm{cl}}_p(t_1, w_1;\, t_2, w_2;\, \mu).$$

## Role in the development

Theorem 4 discharges the first component of the valuation formula in [q-3-0-1.md](q-3-0-1.md): once [thm-tree-dictionary.md](thm-tree-dictionary.md) shows that optimal embeddings of two matrices in $M_2(\mathbb{Z}_p)$ cut out loci $A_1, A_2$ in the lattice tree $T_p$ standing in the position prescribed by $v_p(\det(\tau_1\tau_2 - \tau_2\tau_1))$, Theorem 4 immediately evaluates their common count as $N^{\mathrm{cl}}_p$.

## Proof

### Proof of Lemma 1

For (a), convexity of $X \cap Y$ is immediate. For $x_0 \in X \cap Y$ and $c \in X$, the gate $g$ of $c$ in $Y$ satisfies $d(c, x_0) = d(c, g) + d(g, x_0)$, placing $g \in X$ by [infra-tree.md](infra-tree.md) (Lemma 1(a)); if $c \notin Y$ and $c' \in Y$ is adjacent to $c$, then $1 = d(c, g) + d(g, c')$ with $d(c, g) \ge 1$ forces $c' = g \in X$. Inclusion-exclusion on neighbors of $c$ gives the degree identity.

For (b), let $u$ be the neighbor of $u_1$ toward $u_2$; minimality of $D$ forces $u \notin X$ and makes $u_2$ the gate of $u_1$ in $Y$, so [infra-tree.md](infra-tree.md) (Lemma 1(b)-(c)) across $u_1 \sim u$ yields $d(b_1, b_2) = d(b_1, u_1) + D + d(u_2, b_2)$. Along $[a, b]$, Lemma 1(d) places a unique vertex at each distance from $a$, giving $\deg_{[a, b]}(c) = [c \neq a] + [c \neq b]$.

For (c), inducting on $k$ via the parity relation and Lemma 1(a) of [infra-tree.md](infra-tree.md) shows $d(\gamma(i), \gamma(i + k)) = k$, so lines are geodesics and every locus $A$ is convex with $\deg_A \equiv a(t)$. Any nonempty finite convex $I \subseteq A$ is a singleton, an edge, or $\gamma([i_0, i_1])$ on a line; counting vertices of $A$ at distance $k \ge 1$ from $I$ yields $\pi^{(m)}_t(k)$ directly (leaving $\gamma(i_0 - k)$ and $\gamma(i_1 + k)$ on a line). $\blacksquare$

### Proof of Proposition 2

Set $B := [u_1, u_2]$ and $S := A_1 \cup B \cup A_2$. By Lemma 1(b), $B$ meets each $A_i$ only at $u_i$, so $S$ is convex ([infra-tree.md](infra-tree.md), Lemma 1(d)). By Lemma 1(a)-(c), $\deg_S$ equals $a_i$ on $A_i \setminus \{u_i\}$, $a_i + 1$ at $u_i$, and $2$ on $B \setminus \{u_1, u_2\}$. Distances to $(A_1, A_2)$ are $(0, d(c, u_1) + D)$ on $A_1$, $(d(c, u_2) + D, 0)$ on $A_2$, and $(j, D - j)$ at distance $j$ from $u_1$ along $B$.

If $w_2 \ge w_1 + D$, only vertices $c \in A_1$ with $d(c, u_1) = w_2 - w_1 - D$ contribute, all at height $w_1$: $u_1$ alone when $w_2 = w_1 + D$, and $\pi_{t_1}(w_2 - w_1 - D)$ vertices of degree $a_1$ when $w_2 > w_1 + D$ (Lemma 1(c)). Swapping indices handles $w_1 \ge w_2 + D$. If $|w_1 - w_2| < D$, contributing gates must lie in the interior of $B$ with $w_1 = h + j$ and $w_2 = h + D - j$, i.e., $j = (w_1 + D - w_2)/2 \in (0, D)$ and $h = (w_1 + w_2 - D)/2$, which yields a unique gate of degree $2$ precisely when $w_1 + w_2 - D$ is even and nonnegative. Theorem 3 of [infra-tree.md](infra-tree.md) produces the formula. $\blacksquare$

### Proof of Proposition 3

The union $S := A_1 \cup A_2$ is convex. By Lemma 1(a), a vertex $c \in A_1$ satisfies $d(c, A_1) = 0$ and $d(c, A_2) = d(c, I)$ (symmetrically on $A_2$). If $w_1 < w_2$, the contributing vertices are those $c \in A_1$ with $d(c, I) = w_2 - w_1$ (all outside $A_2$, hence of degree $a_1$ in $S$), counted by $\pi^{(m)}_{t_1}(w_2 - w_1)$ via Lemma 1(c); $w_2 < w_1$ is symmetric. If $w_1 = w_2$, the contributing set is the segment $I$ of size $m + 1$, where $\deg_S(c) = a_1 + a_2 - \deg_I(c)$ by Lemma 1(a)-(b), giving $\deg_I = 0$ when $m = 0$, and two endpoints of $\deg_I = 1$ plus $m - 1$ interior vertices of $\deg_I = 2$ when $m \ge 1$. Theorem 3 of [infra-tree.md](infra-tree.md) yields the count. $\blacksquare$

### Proof of Theorem 4

Set $n := \mu - 2(w_1 + w_2)$. When $n < 0$, write $\mu = 2\xi$ and apply Proposition 2 with $D = w_1 + w_2 - \xi \ge 1$: the regimes $w_2 = w_1 + D$, $w_2 > w_1 + D$, and $|w_1 - w_2| < D$ rewrite as $\xi = 2w_1$, $\xi > 2w_1$, and $\xi < 2\min(w_1, w_2)$, matching $B + S_1 + S_2$ term by term via $\sigma_1(w) = p^w$. When $n \ge 0$, apply Proposition 3 with $m = 0$ (single shared vertex), $m = 1$ (shared edge), or $m = n$ (two lines); comparing the branches $w_1 < w_2$, $w_1 = w_2$, and $w_1 > w_2$ matches cases (II) and (III) of Definition 1 of [q-3-0-1.md](q-3-0-1.md). In particular, at $n = 0$ and $p = 2$, two lines cannot meet in a single vertex $x$, because Lemma 1(a) would force $\deg_{A_1 \cup A_2}(x) = 2 + 2 = 4 > 3$. $\blacksquare$

## Appendix: Lean correspondence

Paths are relative to `singular_moduli/`. Declarations under `ForMathlib/` live in namespace `SimpleGraph`, and all others in `QuadraticOrder`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Lemma 1(a)-(b): convex glue, bridge, segment degrees | `SimpleGraph.IsTree.isConvex_inter`, `exists_gate_mem_inter`, `distTo_eq_distTo_inter`, `mem_of_adj_of_notMem`, `neighborSet_inter_union_of_notMem`, `ncard_neighborSet_inter_union`, `dist_eq_of_isConvex_of_forall_le`, `adj_iff_of_mem_segment`, `ncard_neighborSet_inter_segment`, `exists_setOf_mem_segment_dist_eq`, `segment_eq_pair` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Glue.lean` | proved |
| Lemma 1(c): loci, profile, position, skeleton | `QuadraticOrder.IsLocus`, `LocusType.profile`, `InPosition`, `dist_line`, `adj_line_iff`, `IsLocus.{nonempty,isConvex,ncard_neighborSet_inter,exists_segment_eq,setOf_distTo_eq,setOf_dist_eq}`, `isConvex_range_line`, `neighborSet_inter_range_line`, `sideProfile`, `exists_eq_image_Icc_of_subset_range_line`, `segment_line`, `distTo_image_Icc_line`, `setOf_distTo_image_Icc_line`, `ncard_setOf_distTo_eq_sum_toFinset`, `ncard_setOf_distTo_eq_ncard_mul`, `mem_union_and_contributing_iff` | `QuadraticOrder/Extensions/Tree/{Locus,LocusProfile,Skeleton}.lean` | proved |
| Proposition 2 (disjoint loci) | `QuadraticOrder.IsBridge`, `IsBridge.*`, `apartCount`, `ncard_setOf_distTo_of_forall_dist_le` | `QuadraticOrder/Extensions/Tree/{Bridge,Apart}.lean` | proved |
| Proposition 3 (intersecting loci) | `QuadraticOrder.meetCount`, `ncard_setOf_distTo_of_inter_finite` | `QuadraticOrder/Extensions/Tree/Meet.lean` | proved |
| Theorem 4 (closed form in any regular tree) | `sphere_one`, `sideCount_eq`, `localFactor_of_lt`, `apartCount_eq_localFactor`, `meetCount_zero`, `localFactor_two_mul_add`, `meetCount_zero_eq_localFactor`, `meetCount_{vertex_vertex,edge_edge,edge_line,line_edge,line_line}`, `IsLocus.deg_add_deg_le`, `ncard_setOf_distTo_eq_localFactor*` | `QuadraticOrder/Extensions/Tree/{CountArith,TreeCount}.lean` | proved |

## References

- [q-3-0-1.md](q-3-0-1.md) (Definition 1), [infra-tree.md](infra-tree.md).
- J.-P. Serre, *Trees*, Springer 1980, Chapter I, §2.
