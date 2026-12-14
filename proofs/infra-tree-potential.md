# infra-tree-potential: The potential lemma for height functions on a tree

## Statement

When we represent a quadratic order on the lattice tree in `proofs/thm-tree-dictionary.md`,
it determines an integer height function $h$ whose local change between adjacent vertices is
easy to compute. The potential lemma extracts the global locus from that local information:
where $h$ attains its ceiling $w$, its top level is a vertex, edge, or line, and away from
that locus $h$ drops by $1$ per unit of distance.

> **Setting.** Let $T$ be a tree on a vertex set $V$. Notation follows `proofs/infra-tree.md`
> ($x \sim y$, $d(x, y)$, $d(v, A)$, the neighbour towards a vertex, and convex sets), and
> loci follow `proofs/thm-tree-count.md` ($\mathsf{V}, \mathsf{E}, \mathsf{L}$, with
> $a(\mathsf{V}) = 0$, $a(\mathsf{E}) = 1$, $a(\mathsf{L}) = 2$).
>
> **(1) Walks without backtracking.** Let $(x_i)$ be a walk indexed by $\mathbb{N}$ or
> $\mathbb{Z}$ with $x_i \sim x_{i+1}$ and $x_{i+2} \neq x_i$ for all $i$. Then
> $d(x_i, x_j) = |i - j|$ for all $i, j$; in particular, the vertices $x_i$ are distinct.
>
> **(2) Filling a line.** Let $A$ be a convex set in which every vertex has exactly two
> neighbours in $A$, and let $(z_i)_{i \in \mathbb{Z}}$ satisfy $z_i \in A$, $z_i \sim z_{i+1}$,
> and $z_{i+2} \neq z_i$ for all $i$. Then $A = \{z_i : i \in \mathbb{Z}\}$. In particular,
> any line containing an injective sequence $(z_i)_{i \in \mathbb{Z}}$ with $z_i \sim z_{i+1}$
> coincides with $\{z_i : i \in \mathbb{Z}\}$.
>
> **(3) Recognizing a locus.** If $A$ is nonempty and convex, and every vertex of $A$ has
> $a(t)$ neighbours inside $A$, then $A$ is a locus of type $t$.
>
> **(4) The potential lemma.** Let $h \colon V \to \mathbb{Z}$, $w \in \mathbb{Z}$, and let
> $t$ be a type. Suppose:
>
> - (a) $h(v) \le w$ for every vertex $v$;
> - (b) whenever $h(v) < w$, $v$ has a unique neighbour $u$ with $h(u) = h(v) + 1$, and
>   every other neighbour $u'$ satisfies $h(u') = h(v) - 1$;
> - (c) whenever $h(v) = w$, $v$ has exactly $a(t)$ neighbours $u$ with $h(u) = w$, and
>   every other neighbour $u'$ satisfies $h(u') = w - 1$.
>
> Then $A := \{v : h(v) = w\}$ is a locus of type $t$, and $h(v) = w - d(v, A)$ for all
> $v \in V$.

## Role in the development

In `proofs/thm-tree-dictionary.md`, each matrix $\tau$ induces a height $h_\tau$ on
lattice classes whose behaviour on neighbours of a single vertex gives hypotheses (a)–(c).
Statement (4) promotes that local calculation into the global description required by
`proofs/thm-tree-count.md`. Statement (3) supplies the converse to properties (L2)–(L3)
of loci, and (2) is also used directly to match an explicitly constructed line of lattices
with a locus known only abstractly.

## Proof

We use uniqueness of the neighbour towards a vertex ((1) of `proofs/infra-tree.md`) and
the parity relation (M): along any edge $x \sim y$, $d(z, x)$ and $d(z, y)$ differ by $1$.

**(1).** A walk that never backtracks is a geodesic. For an $\mathbb{N}$-indexed
sequence, induct jointly on $k$ and $k + 1$ to show $d(x_m, x_{m+k}) = k$ for every $m$.
The cases $k = 0, 1$ come from $x_m \sim x_{m+1}$. Given the claim for $k$ and $k + 1$,
(M) on $x_{m+k+1} \sim x_{m+k+2}$ gives $d(x_m, x_{m+k+2}) \in \{k + 2, k\}$; the value
$k$ would make both $x_{m+k+2}$ and $x_{m+k}$ the neighbour of $x_{m+k+1}$ towards $x_m$,
contradicting uniqueness and $x_{m+k+2} \neq x_{m+k}$. For a $\mathbb{Z}$-indexed
sequence with $i \le j$, apply the $\mathbb{N}$-case to $y_n := x_{i+n}$.

**(2).** Induct on $n = d(z_i, c)$ to show every $c \in A$ appears among the $z_i$. If
$n = 0$, $c = z_i$. If $n \ge 1$, the neighbour $c'$ of $z_i$ towards $c$ lies in $A$ by
convexity; since $z_{i-1}$ and $z_{i+1}$ are two distinct neighbours of $z_i$ in $A$ and
$z_i$ has only two neighbours there, $c' \in \{z_{i-1}, z_{i+1}\}$, and induction applies
to $c'$ at distance $n - 1$ from $c$. The second assertion holds because a line is convex
with every vertex having degree $2$ inside it ((L2), (L3) of `proofs/thm-tree-count.md`),
while injectivity rules out $z_{i+2} = z_i$.

**(3).** Treat the three types in turn.

*Type $\mathsf{V}$.* Fix $a \in A$. Any distinct $c \in A$ would place the neighbour of $a$
towards $c$ in $A$ by convexity, impossible since $a(\mathsf{V}) = 0$; so $A = \{a\}$.

*Type $\mathsf{E}$.* Fix $a \in A$ and its unique neighbour $b \in A$; then $a$ is the
unique neighbour of $b$ in $A$. For any $c \in A$, if $c \neq a$ then convexity forces
$b$ to be the neighbour of $a$ towards $c$ (so $d(b, c) + 1 = d(a, c)$), whereas if
$c \neq b$ then $d(a, c) + 1 = d(b, c)$. Both cannot hold simultaneously, so $A = \{a, b\}$.

*Type $\mathsf{L}$.* Because every vertex $c \in A$ has two neighbours in $A$, for any
vertex $x$ we may choose a neighbour $\nu(c, x) \in A \setminus \{x\}$. Pick $a \in A$
with two distinct neighbours $b \neq b'$ in $A$, build two forward non-backtracking rays
$r_0 = r'_0 = a$, $r_1 = b$, $r'_1 = b'$, $r_{n+2} = \nu(r_{n+1}, r_n)$,
$r'_{n+2} = \nu(r'_{n+1}, r'_n)$, and join them via $z_i := r_i$ ($i \ge 0$) and
$z_i := r'_{-i}$ ($i \le 0$). Then $z_i \in A$, $z_i \sim z_{i+1}$, and $z_{i+2} \neq z_i$
for all $i \in \mathbb{Z}$ (with $i = -1$ expressing $b \neq b'$). By (1), $z$ is injective,
and by (2), its image is all of $A$.

**(4).** Put $A = \{v : h(v) = w\}$. Notice that hypothesis (c) enters only in the final step.

*Step 1: $h(u) \le h(v) + d(v, u)$.* If $u \sim v$, then $h(u) \le h(v) + 1$ holds by (b)
when $h(v) < w$ and by (a) when $h(v) = w$. Inducting on $d(v, u)$ along the neighbour of
$v$ towards $u$ gives the general bound.

*Step 2: $h(v) = w - d(v, A)$.* Inducting on $w - h(v) \ge 0$, every vertex $v$ can climb
to some $a \in A$ at distance at most $w - h(v)$ by stepping repeatedly to the higher
neighbour supplied by (b). Thus $A$ is nonempty and $d(v, A) \le w - h(v)$, while taking a
closest $a \in A$ in Step 1 gives $w = h(a) \le h(v) + d(v, A)$.

*Step 3: $A$ is convex.* First check that once a geodesic takes a downward step, it keeps
stepping down:
$$(*) \quad \text{if } y \sim y^-,\ h(y^-) = h(y) + 1,\ \text{and } d(y^-, b) = d(y, b) + 1, \text{ then } h(b) \le h(y) - d(y, b).$$
Induct on $d(y, b)$: if $y \neq b$, the neighbour $y'$ of $y$ towards $b$ cannot be $y^-$,
and since $h(y) < h(y^-) \le w$, hypothesis (b) makes $y^-$ the unique higher neighbour of
$y$, forcing $h(y') = h(y) - 1$; the induction hypothesis then applies to $y'$ and $y$.

Now take $c \neq b$ in $A$ and let $c'$ be the neighbour of $c$ towards $b$. Were
$h(c') < w$, then by (b) at $c'$ its neighbour $c$ must satisfy $h(c) = h(c') + 1$ (since
$h(c) = w > h(c')$); applying $(*)$ to $y = c'$, $y^- = c$ gives
$h(b) \le h(c') - d(c', b) < w$, contradicting $b \in A$. Hence $c' \in A$.

*Step 4: $A$ is a locus of type $t$.* Steps 2 and 3 show $A$ is nonempty and convex, and
hypothesis (c) gives every vertex of $A$ exactly $a(t)$ neighbours in $A$, so (3) applies.
$\square$

## Remarks

**Remark 1 (what uses acyclicity).** Only (1) (and hence type $\mathsf{L}$ in (3) and (4))
uses that $T$ has no cycles. Statement (2), types $\mathsf{V}$ and $\mathsf{E}$ of (3),
and Steps 1–3 of (4) hold in any connected graph (reading convexity as "some neighbour of
$c$ one step nearer to $t$ lies in $S$") and are stated that way in Lean.

**Remark 2 (degree counts in Lean).** Because `Set.ncard` returns `0` on infinite sets,
the Lean version of (3) explicitly assumes finiteness of `G.neighborSet c ∩ A` (relevant
for type $\mathsf{V}$), and (4)(c) posits a finite set $S$ of $a(t)$ height-$w$ neighbours
outside which every neighbour has height $w - 1$.

**Remark 3 (relation to (L1)).** Statement (1) specializes to (L1) of `proofs/thm-tree-count.md`
("a line is a geodesic") when indexed by $\mathbb{Z}$ and injective.

**Remark 4 (asymmetry of (b)).** Step 1 only uses that no neighbour jumps by more than $1$,
whereas Step 3 needs the full force of (b) that all remaining neighbours drop by $1$.

## Appendix: Lean correspondence

Declarations under `ForMathlib/` are in namespace `SimpleGraph`; those under
`QuadraticOrder/Extensions/Tree/` are in namespace `QuadraticOrder`. Paths are relative
to `singular_moduli/`.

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
