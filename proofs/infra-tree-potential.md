# infra-tree-potential — The potential lemma: a height function on a tree and its top level

**Result class:** infrastructure for the answer to Question 3.0.1
(`proofs/thm-tree-dictionary.md`, Theorem 2). Not a statement of the thesis. Pure graph
theory: no number theory enters.

## Statement

> **Setting.** $T$ is a tree on a vertex set $V$. Notation is that of
> `proofs/infra-tree.md`: $x \sim y$ for adjacent vertices, $d(x, y)$ for the distance,
> $d(v, A) = \min_{a \in A} d(v, a)$ for a nonempty set $A$, the neighbour of a vertex
> towards another one, and convex sets. Loci are those of `proofs/thm-tree-count.md`: a
> *locus of type* $\mathsf{V}$ is a set $\{a\}$; of type $\mathsf{E}$, a set $\{a, b\}$
> with $a \sim b$; of type $\mathsf{L}$ (a *line*), the set of values of an injective
> sequence $(\gamma_i)_{i \in \mathbb{Z}}$ with $\gamma_i \sim \gamma_{i+1}$ for all $i$.
> As there, $a(\mathsf{V}) = 0$, $a(\mathsf{E}) = 1$, $a(\mathsf{L}) = 2$.
>
> **(1) Walks without backtracking.** Let $(x_i)$ be a sequence of vertices, indexed by
> $\mathbb{N}$ or by $\mathbb{Z}$, with $x_i \sim x_{i+1}$ and $x_{i+2} \ne x_i$ for all
> $i$. Then $d(x_i, x_j) = |i - j|$ for all $i, j$. In particular the $x_i$ are pairwise
> distinct.
>
> **(2) Filling a line.** Let $A$ be a convex set in which every point has exactly two
> neighbours in $A$, and let $(z_i)_{i \in \mathbb{Z}}$ be points of $A$ with
> $z_i \sim z_{i+1}$ and $z_{i+2} \ne z_i$ for all $i$. Then
> $A = \{z_i : i \in \mathbb{Z}\}$. In particular, if a line $A$ contains all the values
> of an injective sequence $(z_i)_{i \in \mathbb{Z}}$ with $z_i \sim z_{i+1}$, then every
> point of $A$ is one of the $z_i$.
>
> **(3) Recognizing a locus.** Let $A$ be a nonempty convex set and $t$ a type. If every
> point of $A$ has exactly $a(t)$ neighbours in $A$, then $A$ is a locus of type $t$.
>
> **(4) The potential lemma.** Let $h \colon V \to \mathbb{Z}$, $w \in \mathbb{Z}$ and a
> type $t$ be such that
>
> - (a) $h(v) \le w$ for every vertex $v$;
> - (b) every vertex $v$ with $h(v) < w$ has a neighbour $u$ with $h(u) = h(v) + 1$, and
>   $h(u') = h(v) - 1$ for every other neighbour $u'$ of $v$;
> - (c) every vertex $v$ with $h(v) = w$ has exactly $a(t)$ neighbours $u$ with
>   $h(u) = w$, and $h(u') = w - 1$ for every other neighbour $u'$ of $v$.
>
> Then $A := \{v : h(v) = w\}$ is a locus of type $t$, and $h(v) = w - d(v, A)$ for
> every vertex $v$.

## Role in the development

In `proofs/thm-tree-dictionary.md` a matrix $\tau$ defines a height $h_\tau$ on the
vertices of the lattice tree, and a computation at one vertex and its neighbours (the
"local step" there) gives exactly the hypotheses (a), (b), (c). Statement (4) turns this
local information into the global description that the count needs: the vertices of
height $w$ form a locus, and the height of every other vertex is determined by its
distance from that locus. Statement (3) is the converse of the facts (L2), (L3) of
`proofs/thm-tree-count.md` (a locus is nonempty and convex, and its points have $a(t)$
neighbours in it). Statement (2) is used again to identify a line that has been written
down explicitly with a locus that is only known to exist.

## Proof

We use the facts of `proofs/infra-tree.md`: for $v \ne u$ the neighbour of $v$ towards
$u$ exists and is unique (statement (1) there), and for $x \sim y$ and any $z$ the
distances $d(z, x)$, $d(z, y)$ differ by exactly one (fact (M) there).

**(1).** A walk that never turns back is a geodesic. For a sequence indexed by
$\mathbb{N}$ we show $d(x_m, x_{m+k}) = k$ for all $m$ by induction on $k$, carrying the
statement for $k$ and for $k + 1$ together. For $k = 0$ and $k = 1$ it holds because
$x_m \sim x_{m+1}$. Suppose it holds for $k$ and $k + 1$, and fix $m$. By (M) for the edge
$x_{m+k+1} \sim x_{m+k+2}$, the distance $d(x_m, x_{m+k+2})$ is $k + 2$ or $k$. In the
second case $x_{m+k+2}$ and $x_{m+k}$ are two neighbours of $x_{m+k+1}$ at distance $k$
from $x_m$, one less than $d(x_m, x_{m+k+1}) = k + 1$. So both are the neighbour of
$x_{m+k+1}$ towards $x_m$, and they are equal by uniqueness; this contradicts
$x_{m+k+2} \ne x_{m+k}$. Hence $d(x_m, x_{m+k+2}) = k + 2$.

For a sequence indexed by $\mathbb{Z}$ and $i \le j$, apply this to $y_n := x_{i+n}$,
$n \in \mathbb{N}$: $d(x_i, x_j) = d(y_0, y_{j-i}) = j - i$. If $x_i = x_j$ then
$|i - j| = 0$.

**(2).** We show, by induction on $n$, that a point $c \in A$ with $d(z_i, c) = n$ for
some $i$ is a value of the sequence. If $n = 0$ then $c = z_i$. Let $d(z_i, c) = n + 1$.
By convexity the neighbour $c'$ of $z_i$ towards $c$ lies in $A$. The points $z_{i-1}$
and $z_{i+1}$ are neighbours of $z_i$, they lie in $A$, and they are distinct. As $z_i$
has only two neighbours in $A$, $c'$ is $z_{i-1}$ or $z_{i+1}$. Its distance from $c$ is
$n$, so the induction hypothesis applies to it.

For the second assertion: a line is convex and each of its points has exactly two
neighbours on it ((L2), (L3) of `proofs/thm-tree-count.md`), and an injective sequence
has $z_{i+2} \ne z_i$.

**(3).** We treat the three types in turn.

*Type $\mathsf{V}$.* No point of $A$ has a neighbour in $A$. Let $a \in A$. If $A$
contained a point $c \ne a$, the neighbour of $a$ towards $c$ would lie in $A$ by
convexity. So $A = \{a\}$.

*Type $\mathsf{E}$.* Let $a \in A$ and let $b$ be its neighbour in $A$. Then $a$ is a
neighbour of $b$ in $A$, hence the only one. Let $c \in A$. If $c \ne a$, the neighbour
of $a$ towards $c$ lies in $A$, so it is $b$, and $d(b, c) + 1 = d(a, c)$. If $c \ne b$,
in the same way $d(a, c) + 1 = d(b, c)$. The two equations are incompatible, so $c = a$
or $c = b$. Hence $A = \{a, b\}$, and $a \sim b$.

*Type $\mathsf{L}$.* The idea is to walk away from a point of $A$ in both directions,
never turning back; (1) makes the walk injective and (2) makes it exhaust $A$. Every
point $c$ of $A$ has two neighbours in $A$, so for every vertex $x$ it has a neighbour
in $A$ different from $x$; choose one and call it $\nu(c, x)$. Let $a \in A$ and let
$b \ne b'$ be its two neighbours in $A$. Define $r_0 = a$, $r_1 = b$ and
$r_{n+2} = \nu(r_{n+1}, r_n)$; by induction, $r_n \in A$, $r_n \sim r_{n+1}$ and
$r_{n+2} \ne r_n$ for all $n \ge 0$. Define $r'$ in the same way from $a$ and $b'$. Put
$z_i := r_i$ for $i \ge 0$ and $z_i := r'_{-i}$ for $i \le 0$; both give $z_0 = a$. Then
$z_i \in A$ and $z_i \sim z_{i+1}$ for all $i \in \mathbb{Z}$. Moreover
$z_{i+2} \ne z_i$: for $i \ge 0$ and for $i \le -2$ this is the property of $r$ and of
$r'$, and for $i = -1$ it says $b \ne b'$. By (1) the sequence $z$ is injective, and by
(2) its set of values is $A$. So $A$ is a line.

**(4).** Write $A = \{v : h(v) = w\}$. Hypothesis (c) is used only in the last step.

*Step 1: $h(u) \le h(v) + d(v, u)$ for all vertices $u, v$.* Let first $u \sim v$. If
$h(v) < w$, then $h(u) = h(v) \pm 1$ by (b). If $h(v) = w$, then $h(u) \le w = h(v)$ by
(a). So $h(u) \le h(v) + 1$ for adjacent vertices. The general case is by induction on
$d(v, u)$: if $v \ne u$ and $v'$ is the neighbour of $v$ towards $u$, then
$h(u) \le h(v') + d(v', u) \le h(v) + 1 + d(v, u) - 1$.

*Step 2: $h(v) = w - d(v, A)$.* We first show that every vertex $v$ has a point
$a \in A$ with $d(v, a) \le w - h(v)$, by induction on the integer $w - h(v)$, which is
$\ge 0$ by (a). If it is $0$, take $a = v$. Otherwise (b) gives a neighbour $u$ of $v$
with $h(u) = h(v) + 1$; the induction hypothesis gives $a \in A$ with
$d(u, a) \le w - h(v) - 1$, and $d(v, a) \le 1 + d(u, a)$. In particular $A$ is nonempty
(a tree has a vertex) and $d(v, A) \le w - h(v)$. Conversely let $a$ be a point of $A$
nearest to $v$. By Step 1, $w = h(a) \le h(v) + d(v, A)$.

*Step 3: $A$ is convex.* A geodesic that has stepped down once keeps stepping down.
Precisely:

$(*)$ *If $y \sim y^-$, $h(y^-) = h(y) + 1$ and $d(y^-, b) = d(y, b) + 1$, then
$h(b) \le h(y) - d(y, b)$.*

We prove $(*)$ by induction on $d(y, b)$. If $d(y, b) = 0$ then $b = y$. Otherwise let
$y'$ be the neighbour of $y$ towards $b$. It is not $y^-$, because
$d(y', b) = d(y, b) - 1 \ne d(y^-, b)$. Since $h(y) < h(y^-) \le w$, hypothesis (b)
applies at $y$: one neighbour of $y$ has height $h(y) + 1$ and all the others have
height $h(y) - 1$. As $y^-$ has height $h(y) + 1$, it is that one neighbour, and so
$h(y') = h(y) - 1$. Now $y'$ and its neighbour $y$ satisfy the hypotheses of $(*)$, with
$d(y', b) < d(y, b)$, and by induction
$h(b) \le h(y') - d(y', b) = h(y) - d(y, b)$.

Let $c \ne b$ be points of $A$ and let $c'$ be the neighbour of $c$ towards $b$. Suppose
$h(c') \ne w$, so $h(c') < w$ by (a). By (b) at $c'$, its neighbour $c$ has height
$h(c') + 1$ or $h(c') - 1$; the second is impossible because $h(c) = w > h(c')$. So
$h(c) = h(c') + 1$, and $(*)$ for $y = c'$, $y^- = c$ gives
$h(b) \le h(c') - d(c', b) < w$, against $b \in A$. Hence $c' \in A$.

*Step 4: $A$ is a locus of type $t$.* By (c), a point $v$ of $A$ has exactly $a(t)$
neighbours of height $w$, that is, in $A$. By Steps 2 and 3, $A$ is nonempty and convex.
So (3) applies.

## Remarks

**Remark 1 (what uses the tree).** Only (1), and through it the type $\mathsf{L}$ in (3)
and in (4), uses that $T$ has no cycle. Statement (2), the types $\mathsf{V}$ and
$\mathsf{E}$ of (3) and Steps 1–3 of (4) hold in every connected graph, with "some
neighbour of $c$ one step nearer to $t$" in the definition of a convex set; the Lean
statements are in that generality.

**Remark 2 (counting neighbours in Lean).** The number of neighbours of $c$ in $A$ is
`(G.neighborSet c ∩ A).ncard`, and `Set.ncard` of an infinite set is `0`. So (3) has a
separate hypothesis that these sets are finite, which matters for the type $\mathsf{V}$
only. In (4), hypothesis (c) is stated as: there is a finite set $S$ of $a(t)$ neighbours
of $v$ of height $w$ such that every neighbour of $v$ outside $S$ has height $w - 1$.
Then $S$ is the set of neighbours of $v$ in $A$.

**Remark 3 (relation to (L1)).** Statement (1) contains fact (L1) of
`proofs/thm-tree-count.md`, "a line is a geodesic", which is the case of an injective
sequence indexed by $\mathbb{Z}$; the proof is the same.

**Remark 4 (the neighbours of a vertex below the top).** Hypothesis (b) is stronger than
"exactly one neighbour is higher": it says that the other neighbours are lower by
exactly one. Step 1 uses only that no neighbour is higher by more than one, and Step 3
uses the full statement.

## Lean correspondence

Names of the file under `ForMathlib/` are in the namespace `SimpleGraph`; those of
`QuadraticOrder/Extensions/Tree/` in `QuadraticOrder`. Paths are relative to
`singular_moduli/`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| (1), sequences indexed by $\mathbb{N}$ | `SimpleGraph.IsTree.dist_add_eq_of_adj_of_ne` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Geodesic.lean` | proved |
| (1), sequences indexed by $\mathbb{Z}$; injectivity | `SimpleGraph.IsTree.dist_eq_natAbs_of_adj_of_ne`, `SimpleGraph.IsTree.injective_of_adj_of_ne` | same | proved |
| (2) | `QuadraticOrder.range_eq_of_isConvex_of_ncard_eq_two` | `QuadraticOrder/Extensions/Tree/LocusCriterion.lean` | proved |
| (2), a bi-infinite path inside a line | `QuadraticOrder.IsLocus.range_eq_of_line` | same | proved |
| (3), the walk of type $\mathsf{L}$ | `QuadraticOrder.exists_int_seq_of_forall_exists_adj_ne` | same | proved |
| (3) | `QuadraticOrder.isLocus_of_isConvex_of_ncard_neighborSet_inter` | same | proved |
| (4), Step 1 | `QuadraticOrder.le_add_one_of_adj_of_ascent` (adjacent vertices), `QuadraticOrder.le_add_dist_of_forall_adj_le` (induction along a shortest way) | `QuadraticOrder/Extensions/Tree/Potential.lean` | proved |
| (4), Step 2 | `QuadraticOrder.exists_eq_and_dist_le_of_ascent`, `QuadraticOrder.eq_sub_distTo_of_ascent` | same | proved |
| (4), Step 3 | `QuadraticOrder.isConvex_setOf_eq_of_ascent` | same | proved |
| (4), Step 4 and the statement | `QuadraticOrder.isLocus_setOf_eq_and_eq_sub_distTo` | same | proved |

The two half-walks $r$, $r'$ of (3) and the claim $(*)$ of Step 3 are private
declarations of those files (`ray`, `ray_spec`; `add_dist_le_of_ascent`). The facts
quoted from `proofs/infra-tree.md` are `SimpleGraph.Connected.exists_adj_dist_add_one_eq`,
`SimpleGraph.IsTree.eq_of_adj_of_dist_add_one_eq` and
`SimpleGraph.IsTree.dist_eq_add_one_or_of_adj`; (L2), (L3) are
`QuadraticOrder.IsLocus.isConvex` and `QuadraticOrder.IsLocus.ncard_neighborSet_inter`.

## References

* J.-P. Serre, *Trees*, Springer 1980: Chapter I, §2 (geodesics in a tree).
* `proofs/infra-tree.md` and `proofs/thm-tree-count.md` (this repository) — the metric
  facts and the loci used here.
* `proofs/thm-tree-dictionary.md` (this repository) — the height function to which the
  potential lemma is applied.
