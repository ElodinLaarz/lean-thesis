# infra-lattice-tree — The tree of sublattices of $\mathbb{Z}_p^2$ with cyclic quotient

**Result class:** infrastructure for the answer to Question 3.0.1 (`proofs/q-3-0-1.md`).
Not a statement of the thesis. It produces a concrete tree in which every vertex has
$p + 1$ neighbours, so that the count of `proofs/thm-tree-count.md` is not about an empty
class of trees, and it is the model in which the dictionary with $2 \times 2$ matrices
will be written.

## Statement

> **(1) A graph given by a parent map is a tree.** Let $V$ be a set with a *level*
> $\ell : V \to \mathbb{Z}_{\ge 0}$ and a *parent map* $\pi : V \to V$ such that
> $\ell(\pi(v)) = \ell(v) - 1$ whenever $\ell(v) \ge 1$, and suppose that exactly one
> vertex $r$, the *root*, has level $0$. Let $T$ be the graph on $V$ in which $v \sim w$
> if and only if $\ell(v) \ge 1$ and $\pi(v) = w$, or $\ell(w) \ge 1$ and $\pi(w) = v$.
> Call the vertices $w$ with $\ell(w) \ge 1$ and $\pi(w) = v$ the *children* of $v$. Then
>
> - (a) $T$ is a tree;
> - (b) $d(r, v) = \ell(v)$ for every vertex $v$;
> - (c) the neighbours of $v$ are its children, together with $\pi(v)$ if
>   $\ell(v) \ge 1$, and $\pi(v)$ is not a child of $v$. So a vertex with $k$ children has
>   $k$ neighbours if it is the root and $k + 1$ neighbours otherwise.
>
> **Definition (the lattice tree).** Let $p$ be a prime. For $n \ge 0$ let
> $$V_n := \{\,\mathrm{fin}_n(a) : a \in \mathbb{Z}/p^n\,\} \;\sqcup\;
>   \{\,\mathrm{inf}_n(b) : b \in \mathbb{Z}/p^{n-1}\,\},$$
> where the second set is empty for $n = 0$: these are the points $[a : 1]$ and
> $[1 : pb]$ of the projective line over $\mathbb{Z}/p^n$. The vertex set is
> $V := \bigsqcup_{n \ge 0} V_n$, the level of a vertex of $V_n$ is $n$, the root is
> $r := \mathrm{fin}_0(0)$, the only element of $V_0$, and the parent map is reduction:
> $$\pi(\mathrm{fin}_{n+1}(a)) = \mathrm{fin}_n(a \bmod p^n), \qquad
>   \pi(\mathrm{inf}_{n+2}(b)) = \mathrm{inf}_{n+1}(b \bmod p^n), \qquad
>   \pi(\mathrm{inf}_1(b)) = r.$$
> The *lattice tree* $T_p$ is the graph of (1) for these data. To a vertex we attach the
> subset of $\mathbb{Z}_p^2$
> $$L(\mathrm{fin}_n(a)) := \{(x, y) : x \equiv a\,y \pmod{p^n}\}, \qquad
>   L(\mathrm{inf}_n(b)) := \{(x, y) : y \equiv p\,b\,x \pmod{p^n}\}.$$
>
> **(2) The lattice tree is a regular tree.** $T_p$ is a tree, $d(r, v)$ is the level
> of $v$, every vertex of $T_p$ has exactly $p + 1$ neighbours, and
> $\# V_n = p^n + p^{n-1}$ for $n \ge 1$.
>
> **(3) Lattices.** For every vertex $v$ the set $L(v)$ is a $\mathbb{Z}_p$-submodule of
> $\mathbb{Z}_p^2$, $L(r) = \mathbb{Z}_p^2$, and
> $$p\,L(\pi(v)) \subseteq L(v) \subseteq L(\pi(v)).$$
> Moreover $p^n\,\mathbb{Z}_p^2 \subseteq L(v)$ for a vertex $v$ of level $n$,
> $(a, 1) \in L(\mathrm{fin}_n(a))$ and $(1, pb) \in L(\mathrm{inf}_n(b))$.
>
> **(4) Spheres around the root.** For every $w \ge 0$ the number of vertices of $T_p$
> at distance $w$ from $r$ is
> $$N_p(\mathsf{V}, w;\ \mathsf{V}, w;\ 4w) = \sigma_0(w),$$
> the closed form of Theorem B of `proofs/q-3-0-1.md` for two loci of type $\mathsf{V}$
> equal to $\{r\}$; for $w \ge 1$ this number is $(p + 1)\,p^{w-1} = p^w + p^{w-1}$.
> Moreover $\gamma(i) := \mathrm{fin}_i(0)$ for $i \ge 0$, $\gamma(-i) := \mathrm{inf}_i(0)$
> for $i \ge 1$ is a line of $T_p$.

## Role in the development

Theorem 3 of `proofs/thm-tree-count.md` holds in every tree whose vertices all have
$p + 1$ neighbours. Statement (2) exhibits one, and (4) evaluates the theorem in it and
compares the result with a count made by hand. The vertices of $T_p$ are the sublattices
$L \subseteq \mathbb{Z}_p^2$ with $\mathbb{Z}_p^2/L$ cyclic, one in each homothety class
of lattices of $\mathbb{Q}_p^2$ (Remark 1), so $T_p$ is the tree of
$\mathrm{PGL}_2(\mathbb{Q}_p)$ seen from the vertex $\mathbb{Z}_p^2$. Statement (3) is
what the next step uses: a matrix that maps $L(v)$ into itself is studied through the
congruence that defines $L(v)$.

## Proof

**(1).** By the definition of adjacency and the hypothesis on $\pi$, the levels of two
adjacent vertices differ by exactly one, and

$$\text{if } v \sim w \text{ and } \ell(w) \le \ell(v), \text{ then } \ell(v) \ge 1
  \text{ and } w = \pi(v). \tag{P}$$

Indeed the second alternative of the definition, $\pi(w) = v$ with $\ell(w) \ge 1$, gives
$\ell(w) = \ell(v) + 1$.

*Connectedness, and $d(r, v) \le \ell(v)$.* By induction on $\ell(v)$ there is a walk of
length $\ell(v)$ from $v$ to $r$: if $\ell(v) = 0$ then $v = r$; otherwise $v \sim \pi(v)$
and $\ell(\pi(v)) = \ell(v) - 1$.

*(b).* Along a walk the level changes by one at each step, so a walk from $r$ to $v$ has
length at least $\ell(v) - \ell(r) = \ell(v)$. With the walk just constructed,
$d(r, v) = \ell(v)$.

*(a).* It remains to see that $T$ has no cycle. Let $x_0, x_1, \dots, x_k = x_0$ be a
cycle: $k \ge 3$ and $x_0, \dots, x_{k-1}$ are distinct. Choose $i$ with $\ell(x_i)$
maximal. The two neighbours $x_{i-1}$ and $x_{i+1}$ of $x_i$ on the cycle (indices
modulo $k$) have level at most $\ell(x_i)$, so both are equal to $\pi(x_i)$ by (P). But
they are distinct, because $k \ge 3$.

*(c).* The description of the neighbours is the definition of adjacency. A child of $v$
has level $\ell(v) + 1$ and $\pi(v)$ has level $\ell(v) - 1$, so $\pi(v)$ is not a child.

**(2).** The data satisfy the hypotheses of (1): the level drops by one under $\pi$ by
construction, and $V_0 = \{\mathrm{fin}_0(0)\}$ because $\mathbb{Z}/p^0$ is the zero ring.
So $T_p$ is a tree and $d(r, v) = \ell(v)$.

For the neighbours we count children. The reduction
$\mathbb{Z}/p^{n+1} \to \mathbb{Z}/p^n$ is a surjective homomorphism of groups, so each
of its fibres is a coset of its kernel and has $p^{n+1}/p^n = p$ elements.

- The children of $\mathrm{fin}_n(a)$, $n \ge 1$, are the $\mathrm{fin}_{n+1}(a')$ with
  $a' \equiv a \pmod{p^n}$: there are $p$.
- The children of $\mathrm{inf}_n(b)$, $n \ge 1$, are the $\mathrm{inf}_{n+1}(b')$ with
  $b' \equiv b \pmod{p^{n-1}}$: there are $p$.
- The children of $r$ are the $\mathrm{fin}_1(a)$, $a \in \mathbb{Z}/p$, and
  $\mathrm{inf}_1(0)$: there are $p + 1$.

By (1)(c) the root has $p + 1$ neighbours and every other vertex has $p + 1$ neighbours.
Finally $\# V_n = \#(\mathbb{Z}/p^n) + \#(\mathbb{Z}/p^{n-1}) = p^n + p^{n-1}$ for
$n \ge 1$.

**(3).** We use the reductions $\mathbb{Z}_p \to \mathbb{Z}/p^n$, which are ring
homomorphisms compatible with the reductions $\mathbb{Z}/p^{n+1} \to \mathbb{Z}/p^n$, and
two remarks about $z, z' \in \mathbb{Z}/p^{n+1}$:

$$z \equiv 0 \pmod{p^n} \implies p\,z = 0; \qquad\text{hence}\qquad
  z \equiv z' \pmod{p^n} \implies p\,z = p\,z'. \tag{R}$$

In particular, for $b \in \mathbb{Z}/p^{n-1}$ the element $p\,b$ of $\mathbb{Z}/p^n$ is
well defined, which the definition of $L(\mathrm{inf}_n(b))$ uses.

Each $L(v)$ is defined by one congruence that is linear in $(x, y)$, so it is a
submodule; the congruence modulo $p^0$ is empty, so $L(r) = \mathbb{Z}_p^2$.

*$L(v) \subseteq L(\pi(v))$.* For $v = \mathrm{fin}_{n+1}(a)$, reduce
$x \equiv a\,y \pmod{p^{n+1}}$ modulo $p^n$. For $v = \mathrm{inf}_{n+2}(b)$, reduce
$y \equiv p\,b\,x \pmod{p^{n+2}}$ modulo $p^{n+1}$ and use (R): $p\,b$ modulo $p^{n+1}$
depends only on $b$ modulo $p^n$. For $v = \mathrm{inf}_1(b)$ or $v = r$ there is nothing
to prove.

*$p\,L(\pi(v)) \subseteq L(v)$.* Let $v = \mathrm{fin}_{n+1}(a)$ and
$x \equiv a\,y \pmod{p^n}$. Then $x - a\,y \in \mathbb{Z}/p^{n+1}$ reduces to $0$ modulo
$p^n$, so $p\,(x - a\,y) = 0$ by (R), that is $p\,x \equiv a\,(p\,y) \pmod{p^{n+1}}$. Let
$v = \mathrm{inf}_{n+2}(b)$ and $y \equiv p\,b\,x \pmod{p^{n+1}}$. Then $y - p\,b\,x$,
taken in $\mathbb{Z}/p^{n+2}$ with any lift of $b$, reduces to $0$ modulo $p^{n+1}$, so
$p\,y \equiv p\,b\,(p\,x) \pmod{p^{n+2}}$ by (R). For $v = \mathrm{inf}_1(b)$ the
congruence to prove is modulo $p$ and both sides are multiples of $p$.

*The last three statements.* If $x$ and $y$ are multiples of $p^n$, both sides of the
congruence modulo $p^n$ that defines $L(v)$ are $0$. The pairs $(a, 1)$ and $(1, pb)$
satisfy their congruences with equality.

**(4).** The sets $A_1 = A_2 = \{r\}$ are loci of type $\mathsf{V}$ with one common
vertex, which is the position prescribed by $\mu = 4w$ for $w_1 = w_2 = w$ (the case
$n = \mu - 2(w_1 + w_2) = 0$). By (2), Theorem 3 of `proofs/thm-tree-count.md` applies
to $T_p$ and gives
$$\#\{v : d(v, r) = w\} = N_p(\mathsf{V}, w;\ \mathsf{V}, w;\ 4w) = \sigma_0(w),$$
the second equality being the definition of the closed form for two vertices. For
$w \ge 1$, $\sigma_0(w) = (p + 1)\,p^{w-1}$. On the other hand the vertices at distance
$w$ from $r$ are those of $V_w$ by (2), and $\# V_w = p^w + p^{w-1}$: the same number.

The map $\gamma$ is injective, because $\gamma(i)$ has level $|i|$ and $\gamma(i)$,
$\gamma(-i)$ are of different kinds for $i \ge 1$. Consecutive values are adjacent:
$\pi(\mathrm{fin}_{i+1}(0)) = \mathrm{fin}_i(0)$,
$\pi(\mathrm{inf}_{i+2}(0)) = \mathrm{inf}_{i+1}(0)$ and $\pi(\mathrm{inf}_1(0)) = r$.

## Remarks

1. *Why these are the vertices of the Bruhat–Tits tree* (not used, not formalized).
   $L(\mathrm{fin}_n(a))$ has the basis $(a, 1)$, $(p^n, 0)$ and $L(\mathrm{inf}_n(b))$
   the basis $(1, pb)$, $(0, p^n)$, so $\mathbb{Z}_p^2 / L(v) \cong \mathbb{Z}/p^n$ for a
   vertex of level $n$. Conversely a sublattice with cyclic quotient of order $p^n$ is
   the preimage of a free rank-one direct summand of $(\mathbb{Z}/p^n)^2$, that is, of a
   point of $\mathbb{P}^1(\mathbb{Z}/p^n)$; and every lattice of $\mathbb{Q}_p^2$ has
   exactly one multiple $p^k L \subseteq \mathbb{Z}_p^2$ with cyclic quotient. Statement
   (3) says that the parent of $L$ is the lattice of the same kind between $L$ and
   $p^{-1}L$ nearer to $\mathbb{Z}_p^2$; two homothety classes are adjacent in the
   Bruhat–Tits tree exactly when they have representatives $pM \subsetneq L \subsetneq M$.
2. The line of (4) is the standard apartment: $L(\gamma(i)) = p^i\mathbb{Z}_p \oplus
   \mathbb{Z}_p$ and $L(\gamma(-i)) = \mathbb{Z}_p \oplus p^i\mathbb{Z}_p$ for $i \ge 0$.
3. *Encoding in Lean.* A vertex is `fin n a` with `a : ZMod (p ^ n)`, of level `n`, or
   `inf n b` with `b : ZMod (p ^ n)`, of level `n + 1`; the index of `inf` is shifted by
   one against the notation $\mathrm{inf}_n$ above. The root is `fin 0 0`; there is no
   separate constructor for it, so that the parent map and the lattice of `fin n a` need
   no case distinction at `n = 0`. The parent of `fin 0 a` is set to `fin 0 a`; this
   value is never used. In $L(\mathrm{inf}_n(b))$ the lift of $b$ is `ZMod.cast`. A pair
   $(x, y)$ is a vector `z : Fin 2 → ℤ_[p]` with $x$ = `z 0`, $y$ = `z 1`, and $L(v)$ is
   a `Submodule ℤ_[p] (Fin 2 → ℤ_[p])`.
4. Statement (1) asks for nothing but the two properties of the level; it is stated for a
   graph together with data satisfying them (`SimpleGraph.IsRooted`), and the graph
   itself is `SimpleGraph.ofParent`.
5. Primality of $p$ is used in (2) and (4) only through $p \ne 0$, so that
   $\mathbb{Z}/p^n$ is finite, and the Lean statements assume no more; that $T_p$ is a
   tree with $d(r, v) = \ell(v)$ holds for every $p \ge 0$. In (3), $p$ is prime because
   $\mathbb{Z}_p$ appears.
6. Not proved here, and needed when matrices act on the lattices: $v \mapsto L(v)$ is
   injective, and $L(v)$ is spanned by the two vectors of Remark 1.

## Lean correspondence

Paths are relative to `singular_moduli/`. Names of the file under `ForMathlib/` are in
the namespace `SimpleGraph`, the others in `QuadraticOrder`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| (1) the graph, the data | `SimpleGraph.ofParent`, `SimpleGraph.IsRooted`, `SimpleGraph.isRooted_ofParent` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Rooted.lean` | defined |
| (P) | `SimpleGraph.IsRooted.adj_parent`, `SimpleGraph.IsRooted.level_eq_or_of_adj`, `SimpleGraph.IsRooted.eq_parent_of_adj_of_level_le` | same | proved |
| (1) connectedness | `SimpleGraph.IsRooted.exists_walk_length_eq_level`, `SimpleGraph.IsRooted.connected` | same | proved |
| (1)(b) | `SimpleGraph.IsRooted.level_le_add_length`, `SimpleGraph.IsRooted.dist_root` | same | proved |
| (1)(a) | `SimpleGraph.IsRooted.isAcyclic`, `SimpleGraph.IsRooted.isTree` | same | proved |
| (1)(c) | `SimpleGraph.IsRooted.neighborSet_eq`, `SimpleGraph.IsRooted.ncard_neighborSet` | same | proved |
| the lattice tree | `QuadraticOrder.LatticeVertex`, `QuadraticOrder.LatticeVertex.level`, `QuadraticOrder.LatticeVertex.root`, `QuadraticOrder.zmodPowReduce`, `QuadraticOrder.LatticeVertex.parent`, `QuadraticOrder.latticeTree`, `QuadraticOrder.latticeTree_adj_iff` | `QuadraticOrder/Extensions/LatticeTree/Basic.lean` | defined |
| (2) hypotheses of (1) | `QuadraticOrder.LatticeVertex.level_parent`, `QuadraticOrder.LatticeVertex.fin_zero_eq_root`, `QuadraticOrder.LatticeVertex.eq_root_of_level_eq_zero`, `QuadraticOrder.isRooted_latticeTree` | same | proved |
| (2) tree, distance to the root | `QuadraticOrder.latticeTree_isTree`, `QuadraticOrder.latticeTree_dist_root` | same | proved |
| (2) fibres of the reduction | `QuadraticOrder.zmodPowReduce_surjective`, `QuadraticOrder.ncard_zmodPowReduce_fibre` | same | proved |
| (2) children | `QuadraticOrder.LatticeVertex.children_root`, `QuadraticOrder.LatticeVertex.children_fin_succ`, `QuadraticOrder.LatticeVertex.children_inf` | same | proved |
| (2) $p + 1$ neighbours | `QuadraticOrder.ncard_neighborSet_latticeTree` | same | proved |
| (2) $\# V_n$ | `QuadraticOrder.LatticeVertex.setOf_level_eq_zero`, `QuadraticOrder.LatticeVertex.setOf_level_eq_succ`, `QuadraticOrder.LatticeVertex.ncard_setOf_level_eq` | same | proved |
| $L(v)$ | `QuadraticOrder.LatticeVertex.lattice`, `QuadraticOrder.LatticeVertex.mem_lattice_fin`, `QuadraticOrder.LatticeVertex.mem_lattice_inf` | `QuadraticOrder/Extensions/LatticeTree/Lattice.lean` | defined |
| the congruences of $L(v)$ as divisibility by $p^n$ in $\mathbb{Z}_p$ | `QuadraticOrder.toZModPow_eq_zero_iff_dvd`, `QuadraticOrder.LatticeVertex.mem_lattice_fin_iff_dvd`, `QuadraticOrder.LatticeVertex.mem_lattice_inf_iff_dvd` | same | proved |
| (R), compatibility of the reductions | `QuadraticOrder.natCast_mul_eq_zero_of_zmodPowReduce_eq_zero`, `QuadraticOrder.natCast_mul_eq_of_zmodPowReduce_eq`, `QuadraticOrder.zmodPowReduce_cast`, `QuadraticOrder.natCast_mul_cast_zmodPowReduce`, `QuadraticOrder.zmodPowReduce_toZModPow` | same | proved |
| (3) | `QuadraticOrder.LatticeVertex.lattice_root`, `QuadraticOrder.LatticeVertex.lattice_le_lattice_parent`, `QuadraticOrder.LatticeVertex.smul_mem_lattice_of_mem_lattice_parent` | same | proved |
| (3), last three statements | `QuadraticOrder.LatticeVertex.pow_level_smul_mem_lattice`, `QuadraticOrder.LatticeVertex.vec_mem_lattice_fin`, `QuadraticOrder.LatticeVertex.vec_mem_lattice_inf` | same | proved |
| (4) the count, by Theorem 3 | `QuadraticOrder.ncard_setOf_dist_root_eq_localFactor`, `QuadraticOrder.ncard_setOf_dist_root` | `QuadraticOrder/Extensions/LatticeTree/Sphere.lean` | proved |
| (4) the closed form; comparison with $\# V_w$ | `QuadraticOrder.localFactor_vertex_vertex_self`, `QuadraticOrder.sphere_zero_succ`, `QuadraticOrder.localFactor_vertex_vertex_eq_ncard_level` | same | proved |
| (4) the line | `QuadraticOrder.LatticeVertex.axis`, `QuadraticOrder.LatticeVertex.axis_injective`, `QuadraticOrder.LatticeVertex.adj_axis`, `QuadraticOrder.isLocus_range_axis` | same | proved |

Theorem 3 of `proofs/thm-tree-count.md` is `QuadraticOrder.ncard_setOf_distTo_eq_localFactor`.
Mathlib supplies the reductions `PadicInt.toZModPow` and their compatibility
(`PadicInt.zmod_cast_comp_toZModPow`), and the facts about cycles used in (1)(a)
(`SimpleGraph.Walk.IsCycle.rotate`, `SimpleGraph.Walk.IsCycle.snd_ne_penultimate`).

## References

* J.-P. Serre, *Trees*, Springer 1980: Chapter II, §1.1 (the tree of lattice classes of
  a two-dimensional vector space over a local field; its vertices at distance $n$ from a
  given one are the points of the projective line over $\mathcal{O}/\pi^n$).
* `proofs/thm-tree-count.md`, `proofs/infra-tree.md` (this repository).
