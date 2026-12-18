# infra-tree-potential: The potential lemma for height functions on a tree

## Statement

A matrix gives us a [height function on the lattice tree](thm-tree-dictionary.md).
We can compute how the height changes across each edge. Can we recover the whole
function from these local changes? Under the hypotheses below, the vertices at the
maximum height $w$ form a single vertex, an edge or a line. A vertex at distance
$r$ from this set has height $w-r$.

> **Setting.** Let $T$ be a tree on a vertex set $V$. Notation follows the [lemmas on trees](infra-tree.md)
> ($x \sim y$, $d(x, y)$, $d(v, A)$, the neighbor toward a vertex, and convex sets), and
> we use the notation for loci from the [count on a regular tree](thm-tree-count.md) ($\mathsf{V}, \mathsf{E}, \mathsf{L}$, with
> $a(\mathsf{V}) = 0$, $a(\mathsf{E}) = 1$, $a(\mathsf{L}) = 2$).
>
> **(1) Walks without backtracking.** Let $(x_i)$ be a walk indexed by $\mathbb{N}$ or
> $\mathbb{Z}$ with $x_i \sim x_{i+1}$ and $x_{i+2} \neq x_i$ for all $i$. Then
> $d(x_i, x_j) = |i - j|$ for all $i, j$; in particular, the vertices $x_i$ are distinct.
>
> **(2) Filling a line.** Let $A$ be a convex set in which every vertex has exactly two
> neighbors in $A$, and let $(z_i)_{i \in \mathbb{Z}}$ satisfy $z_i \in A$, $z_i \sim z_{i+1}$,
> and $z_{i+2} \neq z_i$ for all $i$. Then $A = \{z_i : i \in \mathbb{Z}\}$. In particular,
> any line containing an injective sequence $(z_i)_{i \in \mathbb{Z}}$ with $z_i \sim z_{i+1}$
> coincides with $\{z_i : i \in \mathbb{Z}\}$.
>
> **(3) Recognizing a locus.** If $A$ is nonempty and convex, and every vertex of $A$ has
> $a(t)$ neighbors inside $A$, then $A$ is a locus of type $t$.
>
> **(4) The potential lemma.** Let $h \colon V \to \mathbb{Z}$, $w \in \mathbb{Z}$, and let
> $t$ be a type. Suppose:
>
> - (a) $h(v) \le w$ for every vertex $v$;
> - (b) whenever $h(v) < w$, $v$ has a unique neighbor $u$ with $h(u) = h(v) + 1$, and
>   every other neighbor $u'$ satisfies $h(u') = h(v) - 1$;
> - (c) whenever $h(v) = w$, $v$ has exactly $a(t)$ neighbors $u$ with $h(u) = w$, and
>   every other neighbor $u'$ satisfies $h(u') = w - 1$.
>
> Then $A := \{v : h(v) = w\}$ is a locus of type $t$, and $h(v) = w - d(v, A)$ for all
> $v \in V$.

## Role in the development

Suppose we know only how an integer-valued function $h$ changes from a vertex to its neighbors. How can we tell whether $w-h(v)$ measures the distance from $v$ to a fixed set? Let $A$ be the vertices of height $w$. Two facts would suffice. No step should raise the height by more than one, and from any vertex below $w$ there should be a step that raises it by exactly one.

The first fact gives a lower bound for the length of a path to $A$. The second supplies a path of that length. To determine the shape of $A$ we need more. A unique upward step below $w$ will force convexity, and the number of neighbors that stay at height $w$ will distinguish a vertex, an edge and a line.

We will verify the hypotheses for the [height of a matrix](thm-tree-dictionary.md). This produces the three kinds of loci used in the [vertex count](thm-tree-count.md). We also use (2) to check that a line constructed from explicit lattices exhausts its locus.

## Proof

We use uniqueness of the neighbor toward a vertex ((1) of the [lemmas on trees](infra-tree.md)) and
the parity relation (M): along any edge $x \sim y$, $d(z, x)$ and $d(z, y)$ differ by $1$.

**(1).** A walk that never backtracks is a geodesic. For an $\mathbb{N}$-indexed
sequence, induct jointly on $k$ and $k + 1$ to show $d(x_m, x_{m+k}) = k$ for every $m$.
The cases $k = 0, 1$ come from $x_m \sim x_{m+1}$. Given the claim for $k$ and $k + 1$,
(M) on $x_{m+k+1} \sim x_{m+k+2}$ gives $d(x_m, x_{m+k+2}) \in \{k + 2, k\}$; the value
$k$ would make both $x_{m+k+2}$ and $x_{m+k}$ the neighbor of $x_{m+k+1}$ toward $x_m$,
contradicting uniqueness and $x_{m+k+2} \neq x_{m+k}$. For a $\mathbb{Z}$-indexed
sequence with $i \le j$, apply the $\mathbb{N}$-case to $y_n := x_{i+n}$.

**(2).** Induct on $n = d(z_i, c)$ to show every $c \in A$ appears among the $z_i$. If
$n = 0$, $c = z_i$. If $n \ge 1$, the neighbor $c'$ of $z_i$ toward $c$ lies in $A$ by
convexity; since $z_{i-1}$ and $z_{i+1}$ are two distinct neighbors of $z_i$ in $A$ and
$z_i$ has only two neighbors there, $c' \in \{z_{i-1}, z_{i+1}\}$, and induction applies
to $c'$ at distance $n - 1$ from $c$. The second assertion holds because a line is convex
with every vertex having degree $2$ inside it ((L2), (L3) of the [count on a regular tree](thm-tree-count.md)),
while injectivity rules out $z_{i+2} = z_i$.

**(3).** Treat the three types in turn.

*Type $\mathsf{V}$.* Fix $a \in A$. Any distinct $c \in A$ would place the neighbor of $a$
toward $c$ in $A$ by convexity, impossible since $a(\mathsf{V}) = 0$; so $A = \{a\}$.

*Type $\mathsf{E}$.* Fix $a \in A$ and its unique neighbor $b \in A$; then $a$ is the
unique neighbor of $b$ in $A$. For any $c \in A$, if $c \neq a$ then convexity forces
$b$ to be the neighbor of $a$ toward $c$ (so $d(b, c) + 1 = d(a, c)$), whereas if
$c \neq b$ then $d(a, c) + 1 = d(b, c)$. Both cannot hold simultaneously, so $A = \{a, b\}$.

*Type $\mathsf{L}$.* Because every vertex $c \in A$ has two neighbors in $A$, for any
vertex $x$ we may choose a neighbor $\nu(c, x) \in A \setminus \{x\}$. Pick $a \in A$
with two distinct neighbors $b \neq b'$ in $A$, build two forward non-backtracking rays
$r_0 = r'_0 = a$, $r_1 = b$, $r'_1 = b'$, $r_{n+2} = \nu(r_{n+1}, r_n)$,
$r'_{n+2} = \nu(r'_{n+1}, r'_n)$, and join them via $z_i := r_i$ ($i \ge 0$) and
$z_i := r'_{-i}$ ($i \le 0$). Then $z_i \in A$, $z_i \sim z_{i+1}$, and $z_{i+2} \neq z_i$
for all $i \in \mathbb{Z}$ (with $i = -1$ expressing $b \neq b'$). By (1), $z$ is injective,
and by (2), its image is all of $A$.

**(4).** Put $A = \{v : h(v) = w\}$. Hypothesis (c) enters only in Step 4.

*Step 1. A lower bound for the distance.* By (a) and (b), each step raises the height by at most one. Summing along a shortest path from $v$ to $u$ gives $h(u)\le h(v)+d(v,u)$. Reaching $A$ must therefore take at least $w-h(v)$ steps.

*Step 2. Attaining the bound.* As long as the height is below $w$, (b) supplies an upward step. Starting at $v$ we reach height $w$ in exactly $w-h(v)$ steps. Thus $A$ is nonempty and $d(v,A)=w-h(v)$.

*Step 3. Convexity.* Why is $A$ convex? Suppose a shortest path between two of its vertices leaves $A$. At the first vertex below $w$, the unique higher neighbor is the vertex we just left. A shortest path cannot retrace an edge, so (b) forces the next step down as well. Repeating this argument, every remaining step lowers the height by one. The path cannot end in $A$, a contradiction.

*Step 4: $A$ is a locus of type $t$.* Steps 2 and 3 show $A$ is nonempty and convex, and
hypothesis (c) gives every vertex of $A$ exactly $a(t)$ neighbors in $A$, so (3) applies.
$\square$

## Remarks

**Remark 1 (what uses acyclicity).** Only (1) (and hence type $\mathsf{L}$ in (3) and (4))
uses that $T$ has no cycles. Statement (2), types $\mathsf{V}$ and $\mathsf{E}$ of (3),
and Steps 1-3 of (4) hold in any connected graph (reading convexity as "some neighbor of
$c$ one step nearer to $t$ lies in $S$").

**Remark 2 (relation to (L1)).** Statement (1) specializes to (L1) of the [count on a regular tree](thm-tree-count.md)
("a line is a geodesic") when indexed by $\mathbb{Z}$ and injective.

**Remark 3 (asymmetry of (b)).** Step 1 only uses that no neighbor jumps by more than $1$,
whereas Step 3 needs the full force of (b) that all remaining neighbors drop by $1$.

## Appendix: Lean correspondence

Declarations under `ForMathlib/` are in namespace `SimpleGraph`; those under
`QuadraticOrder/Extensions/Tree/` are in namespace `QuadraticOrder`. Paths are relative
to `singular_moduli/`. Because `Set.ncard` returns `0` on infinite sets, the Lean version
of (3) assumes finiteness of `G.neighborSet c ∩ A` (relevant for type $\mathsf{V}$), and
(4)(c) posits a finite set $S$ of $a(t)$ height-$w$ neighbors outside which every neighbor
has height $w - 1$. The results of Remark 1 are stated for connected graphs in Lean.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| (1) walks without backtracking | `SimpleGraph.IsTree.dist_add_eq_of_adj_of_ne`, `SimpleGraph.IsTree.dist_eq_natAbs_of_adj_of_ne`, `SimpleGraph.IsTree.injective_of_adj_of_ne` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Geodesic.lean` | proved |
| (2) filling a line | `QuadraticOrder.range_eq_of_isConvex_of_ncard_eq_two`, `QuadraticOrder.IsLocus.range_eq_of_line` | `QuadraticOrder/Extensions/Tree/LocusCriterion.lean` | proved |
| (3) recognizing a locus | `QuadraticOrder.exists_int_seq_of_forall_exists_adj_ne`, `QuadraticOrder.isLocus_of_isConvex_of_ncard_neighborSet_inter` | same | proved |
| (4) Step 1 | `QuadraticOrder.le_add_one_of_adj_of_ascent`, `QuadraticOrder.le_add_dist_of_forall_adj_le` | `QuadraticOrder/Extensions/Tree/Potential.lean` | proved |
| (4) Step 2 | `QuadraticOrder.exists_eq_and_dist_le_of_ascent`, `QuadraticOrder.eq_sub_distTo_of_ascent` | same | proved |
| (4) Step 3 | `QuadraticOrder.isConvex_setOf_eq_of_ascent` | same | proved |
| (4) Step 4 and full theorem | `QuadraticOrder.isLocus_setOf_eq_and_eq_sub_distTo` | same | proved |

The two rays of (3) and the helper $(*)$ of Step 3 are private helpers (`ray`, `ray_spec`,
`add_dist_le_of_ascent`), and facts from `proofs/infra-tree.md` and `proofs/thm-tree-count.md`
enter via `exists_adj_dist_add_one_eq`, `eq_of_adj_of_dist_add_one_eq`,
`dist_eq_add_one_or_of_adj`, `IsLocus.isConvex`, and `IsLocus.ncard_neighborSet_inter`.

## References

- J.-P. Serre, *Trees*, Springer 1980, Chapter I, §2.
- `proofs/infra-tree.md` and `proofs/thm-tree-count.md` (this repository): metric geometry
  and tree loci.
- `proofs/thm-tree-dictionary.md` (this repository): height function on the lattice tree.
