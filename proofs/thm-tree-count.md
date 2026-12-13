# thm-tree-count — Theorem B in an abstract regular tree

**Result class:** research layer, the counting half of the answer to Question 3.0.1
(`proofs/q-3-0-1.md`, Definition 1 and Theorem B). Pure graph theory: the tree is any
tree whose vertices all have $p + 1$ neighbours, and no number theory enters.

## Statement

> **Setting.** $T$ is a tree on a vertex set $V$ in which every vertex has exactly
> $p + 1$ neighbours, $p \ge 0$ an integer. Notation is that of `proofs/infra-tree.md`:
> $x \sim y$, $d(x, y)$, $d(v, A)$, convex sets, gates, segments $[a, b]$, and
> $\sigma_k(h) = 1$ for $h = 0$, $\sigma_k(h) = (p + 1 - k)\,p^{h-1}$ for $h \ge 1$.
>
> **Loci.** A *locus of type* $\mathsf{V}$ is a set $\{a\}$; a locus of type $\mathsf{E}$
> is a set $\{a, b\}$ with $a \sim b$; a locus of type $\mathsf{L}$ (a *line*) is the image
> of an injective map $\gamma : \mathbb{Z} \to V$ with $\gamma(i) \sim \gamma(i + 1)$ for
> all $i$. Put $a(\mathsf{V}) = 0$, $a(\mathsf{E}) = 1$, $a(\mathsf{L}) = 2$, and for
> $k \ge 1$ let the *profile* be $\pi_{\mathsf V}(k) = 0$, $\pi_{\mathsf E}(k) = [k = 1]$,
> $\pi_{\mathsf L}(k) = 2$.
>
> **Position.** Let $A_1, A_2$ be loci of types $t_1, t_2$, let $w_1, w_2, \mu \ge 0$ and
> $n = \mu - 2(w_1 + w_2)$. The pair is *in the position prescribed by $\mu$* if
>
> - $n < 0$: $\mu$ is even, $A_1 \cap A_2 = \emptyset$ and
>   $\min\{d(b_1, b_2) : b_i \in A_i\} = -n/2$;
> - $n = 0$: $A_1 \cap A_2$ is a single vertex;
> - $n > 0$: $A_1 = A_2$ for the types $\mathsf{V}/\mathsf{V}$; $A_1 = A_2$ and $n \ge 2$
>   for $\mathsf{E}/\mathsf{E}$; the edge is contained in the line for
>   $\mathsf{E}/\mathsf{L}$ and $\mathsf{L}/\mathsf{E}$; $A_1 \cap A_2$ has exactly $n + 1$
>   points for $\mathsf{L}/\mathsf{L}$; and no pair is in position for the other types.
>
> Write $a_i = a(t_i)$ and $N(A_1, w_1; A_2, w_2) := \#\{v : d(v, A_1) = w_1,\ d(v, A_2) = w_2\}$.
>
> **Theorem 1 (loci apart).** Let $a_1 \in A_1$, $a_2 \in A_2$ with
> $D := d(a_1, a_2) \ge 1$ and $D \le d(b_1, b_2)$ for all $b_i \in A_i$. Then
> $$N(A_1, w_1; A_2, w_2) = \begin{cases}
> \sigma_{a_1 + 1}(w_1) & w_2 = w_1 + D,\\
> \pi_{t_1}(w_2 - w_1 - D)\,\sigma_{a_1}(w_1) & w_2 > w_1 + D,\\
> \sigma_{a_2 + 1}(w_2) & w_1 = w_2 + D,\\
> \pi_{t_2}(w_1 - w_2 - D)\,\sigma_{a_2}(w_2) & w_1 > w_2 + D,\\
> \sigma_2\bigl(\tfrac12(w_1 + w_2 - D)\bigr) & |w_1 - w_2| < D \le w_1 + w_2,\ w_1 + w_2 - D \text{ even},\\
> 0 & \text{otherwise.}\end{cases}$$
>
> **Theorem 2 (loci meeting).** Let $I := A_1 \cap A_2$ be finite with $m + 1 \ge 1$
> points. For a type $t$ put $\pi^{(m)}_t := \pi_t$ if $m = 0$ or $t = \mathsf{L}$, and
> $\pi^{(m)}_t := 0$ otherwise. Then
> $$N(A_1, w_1; A_2, w_2) = \begin{cases}
> \sigma_{a_1 + a_2}(w_1) & w_1 = w_2,\ m = 0,\\
> 2\,\sigma_{a_1 + a_2 - 1}(w_1) + (m - 1)\,\sigma_{a_1 + a_2 - 2}(w_1) & w_1 = w_2,\ m \ge 1,\\
> \pi^{(m)}_{t_1}(w_2 - w_1)\,\sigma_{a_1}(w_1) & w_1 < w_2,\\
> \pi^{(m)}_{t_2}(w_1 - w_2)\,\sigma_{a_2}(w_2) & w_2 < w_1.\end{cases}$$
>
> **Theorem 3 (Theorem B of `proofs/q-3-0-1.md` in an abstract tree).** If $A_1, A_2$
> are in the position prescribed by $\mu$, then
> $$N(A_1, w_1; A_2, w_2) = N_p(t_1, w_1;\, t_2, w_2;\, \mu),$$
> where the right-hand side is the closed form of Theorem B of `proofs/q-3-0-1.md`
> (cases (I), (II), (III) there).

## Role in the development

Definition 1 of `proofs/q-3-0-1.md` defines the local factor $N_p$ as a count in the
Bruhat–Tits tree, and Theorem B evaluates it. Theorem 3 is that evaluation for every
regular tree; the Bruhat–Tits tree is one, and Lemma 1 and Corollary 2 of
`proofs/q-3-0-1.md` say that the loci of two quadratic orders are in the position
prescribed by $\mu = v_p(m)$. Theorems 1 and 2 are the two geometric situations: the
loci are disjoint and joined by a bridge, or they meet. Everything rests on the counting
formula (9) of `proofs/infra-tree.md`.

## Proof

We cite the statements of `proofs/infra-tree.md` by their numbers (1)–(9) and fact (M).
For a convex set $S$ and $c \in S$ we write $\deg_S(c)$ for the number of neighbours of
$c$ in $S$.

### Part 0: five complements on convex sets

**(10) Intersection.** *The intersection of two convex sets $X$, $Y$ is convex.* For
$c \ne t$ in $X \cap Y$, the neighbour of $c$ towards $t$ lies in $X$ and in $Y$.

**(11) The gate in an intersection.** *Let $X$, $Y$ be convex with a common point $x_0$
and let $c \in X$. The gate $g$ of $c$ in $Y$ lies in $X \cap Y$; hence
$d(c, Y) = d(c, X \cap Y)$.* The gate equation at $x_0$ reads
$d(c, x_0) = d(c, g) + d(g, x_0)$, so $g$ is between the points $c$ and $x_0$ of $X$, and
$g \in X$ by (4). Then $g$ satisfies the gate equation of $c$ in $X \cap Y$ too, and
both distances are $d(c, g)$ by (3).

**(12) Neighbours in a union.** *Let $X$, $Y$ be convex with a common point. If
$c \in X \setminus Y$, every neighbour of $c$ in $Y$ lies in $X$; so
$\deg_{X \cup Y}(c) = \deg_X(c)$. For every vertex $c$,
$\deg_{X \cup Y}(c) + \deg_{X \cap Y}(c) = \deg_X(c) + \deg_Y(c)$.* Let $c' \in Y$ be a
neighbour of $c \in X \setminus Y$ and $g$ the gate of $c$ in $Y$. Then
$1 = d(c, c') = d(c, g) + d(g, c')$ and $d(c, g) \ge 1$ because $c \notin Y$; so
$c' = g$, which lies in $X$ by (11). The second statement is inclusion–exclusion for the
finite set of neighbours of $c$.

**(13) The bridge.** *Let $X_1$, $X_2$ be convex, $a_i \in X_i$ with
$D := d(a_1, a_2) \ge 1$ and $D \le d(b_1, b_2)$ for all $b_i \in X_i$. Then*
$$d(b_1, b_2) = d(b_1, a_1) + D + d(a_2, b_2) \qquad (b_1 \in X_1,\ b_2 \in X_2).$$
Let $u$ be the neighbour of $a_1$ towards $a_2$. It is at distance $D - 1$ from $a_2$,
so $u \notin X_1$, and by the side lemma every $b_1 \in X_1$ has
$d(b_1, u) = d(b_1, a_1) + 1$. Let $g$ be the gate of $a_1$ in $X_2$; from
$D = d(a_1, g) + d(g, a_2)$ and $d(a_1, g) \ge D$ we get $g = a_2$, so
$d(a_1, b_2) = D + d(a_2, b_2)$ for $b_2 \in X_2$. As
$d(u, b_2) \le d(u, a_2) + d(a_2, b_2) = d(a_1, b_2) - 1$, fact (M) gives
$d(b_2, a_1) = d(b_2, u) + 1$. Separation (2) at the edge $a_1 \sim u$ now gives
$d(b_2, b_1) = d(b_2, u) + 1 + d(a_1, b_1) = d(b_2, a_1) + d(a_1, b_1)$.

**(14) Neighbours in a segment.** *Two points $c, x$ of $[a, b]$ are adjacent if and
only if $d(a, x) = d(a, c) \pm 1$. Consequently $\deg_{[a,b]}(c) = [c \ne a] + [c \ne b]$
for $c \in [a, b]$.* If $c \sim x$ the distances from $a$ differ by one by (M).
Conversely, of two points of the segment the one nearer to $a$ is between $a$ and the
other (`infra-tree`, Remark 5), so $d(c, x) = |d(a, c) - d(a, x)|$. The segment has
exactly one point at each distance $0, \dots, d(a, b)$ from $a$ (same remark); so $c$ has
one neighbour at distance $d(a, c) - 1$ unless $c = a$, and one at distance
$d(a, c) + 1$ unless $d(a, c) = d(a, b)$, that is, $c = b$.

### Part 1: loci

Let $A$ be a locus of type $t$.

**(L1) A line is a geodesic:** $d(\gamma(i), \gamma(j)) = |i - j|$. We show
$d(\gamma(i), \gamma(i + k)) = k$ for all $i$ by induction on $k \ge 0$. For $k = 0$
both sides are $0$, and for $k = 1$ we have $\gamma(i) \sim \gamma(i + 1)$ because
$\gamma$ is a line. Let $k \ge 1$ and assume the claim for $k - 1$ and $k$. By (M),
$d(\gamma(i), \gamma(i + k + 1))$ is $k + 1$ or $k - 1$. In the second case
$\gamma(i + k + 1)$ and $\gamma(i + k - 1)$ are both neighbours of $\gamma(i + k)$ one
step nearer to $\gamma(i)$, hence equal by (1), against injectivity.

**(L2) $A$ is nonempty and convex.** For a vertex and an edge this is (6). For a line
and $i \ne j$, the neighbour $\gamma(i \pm 1)$ of $\gamma(i)$ on the side of $j$ is one
step nearer to $\gamma(j)$ by (L1).

**(L3) $\deg_A(c) = a(t)$ for every $c \in A$.** A vertex $a$ has no neighbour in
$\{a\}$, and each end of an edge $\{a, b\}$ has only the other end as a neighbour in
$\{a, b\}$. On a
line, by (L1), $\gamma(j) \sim \gamma(i)$ if and only if $j = i \pm 1$.

**(L4) A nonempty finite convex subset $I$ of $A$ is a segment.** For a vertex,
$I = \{a\} = [a, a]$. For an edge, $I$ is $\{a\}$, $\{b\}$ or $\{a, b\} = [a, b]$. For a
line, the set $\{i : \gamma(i) \in I\}$ is finite and nonempty; let $i_0 \le i_1$ be its
least and greatest elements. For $i_0 \le j \le i_1$, the point $\gamma(j)$ is between
$\gamma(i_0)$ and $\gamma(i_1)$ by (L1), hence in $I$ by (4). So
$I = \gamma([i_0, i_1])$, and this is the segment $[\gamma(i_0), \gamma(i_1)]$: the
segment lies in the line by (4), and a point $\gamma(j)$ is between the two ends if and
only if $i_0 \le j \le i_1$.

**(L5) The side profile.** *Let $I \subseteq A$ be nonempty, finite and convex, with
$m + 1$ points, and let $k \ge 1$. The number of $c \in A$ with $d(c, I) = k$ is
$\pi_t(k)$ if $m = 0$ or $t = \mathsf{L}$, and $0$ otherwise.* For a vertex, $I = A$ and
there is no such $c$. For an edge $\{a, b\}$: if $I = A$ there is none; if $I = \{a\}$,
the only candidate is $b$, at distance $1$. For a line, $I = \gamma([i_0, i_1])$ by
(L4); for $j < i_0$ the point $\gamma(i_0)$ satisfies the gate equation of $\gamma(j)$
in $I$ by (L1), so $d(\gamma(j), I) = i_0 - j$, and likewise
$d(\gamma(j), I) = j - i_1$ for $j > i_1$. So the points at distance $k$ are
$\gamma(i_0 - k)$ and $\gamma(i_1 + k)$, which are distinct. In particular, taking
$I = \{a\}$: the number of $c \in A$ with $d(c, a) = k$ is $\pi_t(k)$.

### Part 2: proof of Theorem 1

Let $B = [a_1, a_2]$ be the bridge and $S = A_1 \cup B \cup A_2$. By (13) applied to the
convex sets $A_1$, $A_2$,
$$d(b_1, b_2) = d(b_1, a_1) + D + d(a_2, b_2) \qquad (b_1 \in A_1,\ b_2 \in A_2). \tag{B}$$

*The skeleton.* A point $c \in A_1 \cap B$ has $d(c, a_2) = d(c, a_1) + D$ by (B) and
$d(a_1, c) + d(c, a_2) = D$, so $c = a_1$; a point of $A_1 \cap A_2$ would give $D = 0$
in (B). Hence $A_1 \cap (B \cup A_2) = \{a_1\}$, symmetrically
$(A_1 \cup B) \cap A_2 = \{a_2\}$, and $S$ is convex by (5), twice.

*Distances.* For $c \in A_1$, (B) says that $d(c, b_2) = (d(c, a_1) + D) + d(a_2, b_2)$
for all $b_2 \in A_2$; so $d(c, A_1) = 0$ and $d(c, A_2) = d(c, a_1) + D$. For
$c \in B$ and $b_1 \in A_1$ the triangle inequality gives
$d(b_1, a_1) + D = d(b_1, a_2) \le d(b_1, c) + d(c, a_2)$, that is,
$d(b_1, c) \ge d(b_1, a_1) + d(a_1, c)$, and the reverse inequality is the triangle
inequality again; so $a_1$ satisfies the gate equation of $c$ in $A_1$ and
$d(c, A_1) = d(a_1, c)$. Symmetrically $d(c, A_2) = d(c, a_2) = D - d(a_1, c)$ on $B$,
and $d(c, A_2) = 0$, $d(c, A_1) = d(c, a_2) + D$ on $A_2$.

*Degrees.* By (12) for $X = A_1$, $Y = B \cup A_2$, a point $c \in A_1$ other than $a_1$
has $\deg_S(c) = \deg_{A_1}(c) = a_1$ (L3). For $c = a_1$, (12) for $X = A_1 \cup B$,
$Y = A_2$ gives $\deg_S(a_1) = \deg_{A_1 \cup B}(a_1)$, and then
$\deg_{A_1 \cup B}(a_1) + \deg_{\{a_1\}}(a_1) = \deg_{A_1}(a_1) + \deg_B(a_1) = a_1 + 1$
by (L3) and (14). For $c \in B$ other than the two ends, $c \notin A_1 \cup A_2$, and
(12) twice gives $\deg_S(c) = \deg_B(c) = 2$ by (14). The points of $A_2$ are symmetric.

*The contributing points.* We apply the counting formula (9). Suppose first
$w_1 + D \le w_2$ and put $k = w_2 - w_1 - D$. A point $c \in A_1$ contributes if and
only if $w_1 = w_2 - d(c, a_1) - D$, that is, $d(c, a_1) = k$. A point of $B$ at distance
$j$ from $a_1$ contributes only if $w_1 - j = w_2 - (D - j)$, that is,
$w_2 - w_1 = D - 2j$, which forces $j = 0$. A point of $A_2$ contributes only if
$w_1 - d(c, a_2) - D = w_2$, impossible. So the contributing points are the
$c \in A_1$ with $d(c, a_1) = k$, each with height $w_1$: the point $a_1$ alone, of
degree $a_1 + 1$, if $k = 0$; and $\pi_{t_1}(k)$ points of degree $a_1$ if $k \ge 1$
(L5). This gives the first two lines of the formula, and the next two by exchanging the
indices.

Suppose now $|w_1 - w_2| < D$. By the same computation no point of $A_1$ or $A_2$
contributes, and the point of $B$ at distance $j$ from $a_1$ contributes if and only if
$j \le w_1$, $D - j \le w_2$ and $w_1 - j = w_2 - D + j$; equivalently
$2j = w_1 + D - w_2$ and $D \le w_1 + w_2$. Such a $j$ exists if and only if
$D \le w_1 + w_2$ and $w_1 + w_2 - D$ is even, it then satisfies $0 < j < D$, the point
has degree $2$, and its height is $w_1 - j = \tfrac12(w_1 + w_2 - D)$. $\square$

### Part 3: proof of Theorem 2

Let $S = A_1 \cup A_2$, convex by (5), and $I = A_1 \cap A_2$, convex by (10).

*Distances and contributing points.* For $c \in A_1$ we have $d(c, A_1) = 0$ and
$d(c, A_2) = d(c, I)$ by (11); symmetrically on $A_2$. So $c \in A_1$ contributes if and
only if $w_1 + d(c, I) = w_2$, and $c \in A_2$ if and only if $w_2 + d(c, I) = w_1$.

*The case $w_1 < w_2$.* The contributing points are the $c \in A_1$ with
$d(c, I) = w_2 - w_1 \ge 1$. They are outside $A_2$, so $\deg_S(c) = \deg_{A_1}(c) = a_1$
by (12) and (L3); their height is $w_1$ and their number is given by (L5). The case
$w_2 < w_1$ is symmetric.

*The case $w_1 = w_2 = w$.* The contributing points are the points of $I$, with height
$w$, and by (12) and (L3), $\deg_S(c) = a_1 + a_2 - \deg_I(c)$ for $c \in I$. By (L4),
$I = [x, y]$ with $d(x, y) = m$. If $m = 0$ the only point has $\deg_I = 0$. If
$m \ge 1$, by (14) the two ends have $\deg_I = 1$ and the other $m - 1$ points have
$\deg_I = 2$. $\square$

### Part 4: proof of Theorem 3

*$n < 0$.* Then $\mu = 2\xi$, the loci are disjoint and Theorem 1 applies with
$D = w_1 + w_2 - \xi \ge 1$. In case (I) of Theorem B: $w_2 = w_1 + D$ means
$\xi = 2w_1$, where $B = \sigma_{1 + a_1}(w_1)$ and $S_1 = S_2 = 0$; $w_2 > w_1 + D$
means $\xi > 2w_1$, where $B = 0$ (it would need $\xi$ even and $\xi/2 \le w_1$),
$S_2 = 0$ and $S_1 = \pi_{t_1}(\xi - 2w_1)\,\sigma_{a_1}(w_1)$, since
$\sigma_1(w) = p^w$; the next two lines are symmetric; and $|w_1 - w_2| < D$ means
$\xi < 2\min(w_1, w_2)$, where $S_1 = S_2 = 0$ and $B = \sigma_2(\xi/2)$ for even $\xi$,
$B = 0$ for odd $\xi$.

*$n = 0$.* Theorem 2 with $m = 0$ gives
$[w_1 = w_2]\,\sigma_{a_1 + a_2}(w_1) + [w_1 < w_2]\,\pi_{t_1}(w_2 - w_1)\sigma_{a_1}(w_1) + [w_2 < w_1]\,\pi_{t_2}(w_1 - w_2)\sigma_{a_2}(w_2)$,
which is case (II). For the types $\mathsf{L}/\mathsf{L}$ the common vertex has degree
$4$ in $S$, so $p + 1 \ge 4$: the exceptional value at $p = 2$ in (II) concerns a
position that does not exist in the tree.

*$n > 0$.* Theorem 2 applies with $m = 0$ for $\mathsf{V}/\mathsf{V}$ ($I$ is the
vertex), $m = 1$ for $\mathsf{E}/\mathsf{E}$ and for an edge on a line ($I$ is the
edge), and $m = n$ for two lines. This gives the rows of the table (III):
$[w_1 = w_2]\,\sigma_0(w)$; $[w_1 = w_2]\,2\sigma_1(w) = [w_1 = w_2]\,2p^w$;
$2\sigma_2(w)$ if $w_1 = w_2$ and $[w_{\mathsf E} > w_{\mathsf L}]\,2\sigma_2(w_{\mathsf L})$
otherwise; and $2\sigma_3(w) + (n - 1)\sigma_2(w)$ if $w_1 = w_2$,
$2\sigma_2(\min(w_1, w_2))$ otherwise. $\square$

## Remarks

**Remark 1 (organisation).** `proofs/q-3-0-1.md`, Part 2, goes through the positions
one by one. Here the positions with $n \ge 0$ are all instances of Theorem 2, whose only
parameter is the number $m$ of edges of $A_1 \cap A_2$; the same vertex twice, the same
edge twice, an edge on a line and two lines sharing $n$ edges are $m = 0, 1, 1, n$.

**Remark 2 (no hypothesis on $p$).** Theorems 1–3 hold for every integer $p \ge 0$.
The closed forms contain truncated differences $p + 1 - k$; they are never evaluated at a
$k$ larger than $p + 1$ in a position that exists, because $k$ is then the number of
neighbours of a vertex inside a subset. The only place where a position is excluded by
the tree itself is two lines crossing in a single vertex, which needs $p \ge 3$.

**Remark 3 (the position in Lean).** In the Lean definition the case $n < 0$ asks for
points $a_i \in A_i$ with $d(a_1, a_2) = w_1 + w_2 - \mu/2$ at the least distance, and
also for disjointness, which follows from it. For $\mathsf{L}/\mathsf{L}$ with $n > 0$
the condition "exactly $n + 1$ common points" is stated with a cardinality that is $0$
for an infinite set; so two lines with an infinite intersection are in no position.

**Remark 4 (agreement with the closed form).** The proof found no input in a defined
position at which the function `localFactor` differs from the count in the tree.

## Lean correspondence

Paths are relative to `singular_moduli/`. Declarations of files under `ForMathlib/` are
in the namespace `SimpleGraph`, the others in `QuadraticOrder`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| (10) intersection | `SimpleGraph.IsTree.isConvex_inter` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Glue.lean` | proved |
| (11) gate in an intersection | `SimpleGraph.IsTree.exists_gate_mem_inter`, `SimpleGraph.IsTree.distTo_eq_distTo_inter` | same | proved |
| (12) neighbours in a union | `SimpleGraph.IsTree.mem_of_adj_of_notMem`, `SimpleGraph.IsTree.neighborSet_inter_union_of_notMem`, `SimpleGraph.ncard_neighborSet_inter_union` | same | proved |
| (13) the bridge | `SimpleGraph.IsTree.dist_eq_of_isConvex_of_forall_le` | same | proved |
| (14) neighbours in a segment | `SimpleGraph.IsTree.adj_iff_of_mem_segment`, `SimpleGraph.IsTree.ncard_neighborSet_inter_segment`; also `SimpleGraph.IsTree.exists_setOf_mem_segment_dist_eq`, `SimpleGraph.IsTree.segment_eq_pair` | same | proved |
| loci, profile, position | `QuadraticOrder.IsLocus`, `QuadraticOrder.LocusType.profile`, `QuadraticOrder.InPosition` | `QuadraticOrder/Extensions/Tree/Locus.lean` | defined |
| (L1) a line is a geodesic | `QuadraticOrder.dist_line`, `QuadraticOrder.adj_line_iff` | same | proved |
| (L2) nonempty, convex | `QuadraticOrder.IsLocus.nonempty`, `QuadraticOrder.IsLocus.isConvex`; for a line `QuadraticOrder.isConvex_range_line` | same | proved |
| (L3) degrees | `QuadraticOrder.IsLocus.ncard_neighborSet_inter`; for a line `QuadraticOrder.neighborSet_inter_range_line` | same | proved |
| (L4) finite convex subsets are segments | `QuadraticOrder.IsLocus.exists_segment_eq`; for a line `QuadraticOrder.exists_eq_image_Icc_of_subset_range_line`, `QuadraticOrder.segment_line` | `QuadraticOrder/Extensions/Tree/LocusProfile.lean` | proved |
| (L5) side profile, profile | `QuadraticOrder.sideProfile` ($\pi^{(m)}_t$), `QuadraticOrder.IsLocus.setOf_distTo_eq`, `QuadraticOrder.IsLocus.setOf_dist_eq`; for a line `QuadraticOrder.distTo_image_Icc_line`, `QuadraticOrder.setOf_distTo_image_Icc_line` | same | proved |
| (9) over the set of contributing points; contributing points of a union (Part 3) | `QuadraticOrder.ncard_setOf_distTo_eq_sum_toFinset`, `QuadraticOrder.ncard_setOf_distTo_eq_ncard_mul`, `QuadraticOrder.mem_union_and_contributing_iff` | `QuadraticOrder/Extensions/Tree/Skeleton.lean` | proved |
| Part 2: equation (B), skeleton, distances, degrees | `QuadraticOrder.IsBridge` with `IsBridge.of_forall_le`, `IsBridge.symm`, `IsBridge.skeleton_comm`, `IsBridge.isConvex_left_union`, `IsBridge.isConvex_skeleton`, `IsBridge.dist_eq_of_mem_left`, `IsBridge.distTo_right_of_mem_left`, `IsBridge.distTo_left_of_mem_segment`, `IsBridge.eq_of_mem_left_of_mem_segment`, `IsBridge.notMem_right_of_mem_left`, `IsBridge.neighborSet_inter_skeleton_of_mem_left`, `IsBridge.ncard_neighborSet_inter_skeleton_left`, `IsBridge.ncard_neighborSet_inter_skeleton_of_mem_segment` | `QuadraticOrder/Extensions/Tree/Bridge.lean` | proved |
| Theorem 1 (loci apart) | `QuadraticOrder.apartCount` (the right-hand side), `QuadraticOrder.ncard_setOf_distTo_of_forall_dist_le` | `QuadraticOrder/Extensions/Tree/Apart.lean` | proved |
| Theorem 2 (loci meeting) | `QuadraticOrder.meetCount` (the right-hand side), `QuadraticOrder.ncard_setOf_distTo_of_inter_finite` | `QuadraticOrder/Extensions/Tree/Meet.lean` | proved |
| Part 4, the arithmetic | `QuadraticOrder.sphere_one`, `QuadraticOrder.sideCount_eq`, `QuadraticOrder.localFactor_of_lt`, `QuadraticOrder.apartCount_eq_localFactor`, `QuadraticOrder.meetCount_zero`, `QuadraticOrder.localFactor_two_mul_add`, `QuadraticOrder.meetCount_zero_eq_localFactor`, `QuadraticOrder.meetCount_vertex_vertex`, `QuadraticOrder.meetCount_edge_edge`, `QuadraticOrder.meetCount_edge_line`, `QuadraticOrder.meetCount_line_edge`, `QuadraticOrder.meetCount_line_line` | `QuadraticOrder/Extensions/Tree/CountArith.lean` | proved |
| Theorem 3, case by case | `QuadraticOrder.ncard_setOf_distTo_eq_localFactor_of_apart` ($n < 0$); `QuadraticOrder.ncard_setOf_distTo_eq_localFactor_of_inter_eq_singleton` ($n = 0$) with `QuadraticOrder.IsLocus.deg_add_deg_le` (Remark 2); `QuadraticOrder.ncard_setOf_distTo_eq_localFactor_of_eq_vertex`, `…_of_eq_edge`, `…_of_edge_subset_line`, `…_of_line_supset_edge`, `…_of_line_line` ($n > 0$) | `QuadraticOrder/Extensions/Tree/TreeCount.lean` | proved |
| **Theorem 3** (Theorem B of `proofs/q-3-0-1.md`) | `QuadraticOrder.ncard_setOf_distTo_eq_localFactor` | same | proved |

The closed form $N_p(t_1, w_1; t_2, w_2; \mu)$ is `QuadraticOrder.localFactor`, $\sigma_k(h)$
is `QuadraticOrder.sphere p k h` and $a(t)$ is `QuadraticOrder.LocusType.deg`, all of
`QuadraticOrder/Extensions/LocalFactor.lean`, which this development does not change. The
hypothesis "every vertex has $p + 1$ neighbours" is
`∀ v, (G.neighborSet v).ncard = p + 1`. All declarations are listed in
`QuadraticOrder/Harness/AxiomAudit.lean`.

## References

* `proofs/q-3-0-1.md` (this repository): Definition 1, Theorem B, Part 2.
* `proofs/infra-tree.md` (this repository): statements (1)–(9).
* J.-P. Serre, *Trees*, Springer 1980, Chapter I, §2.
