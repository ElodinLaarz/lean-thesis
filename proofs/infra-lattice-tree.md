# infra-lattice-tree: The tree of sublattices of $\mathbb{Z}_p^2$ with cyclic quotient

## Statement

Multiplying a lattice $L\subset\mathbb Q_p^2$ by a nonzero scalar leaves $\operatorname{End}(L)$ unchanged. We therefore want one lattice from each homothety class. Scale $L$ until it lies in $\mathbb Z_p^2$ but no longer lies in $p\mathbb Z_p^2$. This determines the lattice uniquely, since scaling by a unit does nothing. In Smith normal form its elementary divisors are now $1$ and $p^n$ for some $n\ge 0$, so the quotient is cyclic of order $p^n$.

This gives a natural level $n$. Level zero consists of $\mathbb Z_p^2$ alone. At each higher level we will specify the parent by reducing a congruence by one power of $p$. The resulting tree $T_p$ is the Bruhat-Tits tree of $\mathrm{PGL}_2(\mathbb Q_p)$.

> **(1) A graph given by a parent map is a tree.** Let $V$ be a set carrying a *level*
> $\ell : V \to \mathbb{Z}_{\ge 0}$ and a *parent map* $\pi : V \to V$ such that
> $\ell(\pi(v)) = \ell(v) - 1$ whenever $\ell(v) \ge 1$, with a unique vertex $r$ (the
> *root*) having level $0$. Let $T$ be the graph on $V$ where $v \sim w$ if and only if
> $\ell(v) \ge 1$ and $\pi(v) = w$, or $\ell(w) \ge 1$ and $\pi(w) = v$; call vertices $w$
> with $\ell(w) \ge 1$ and $\pi(w) = v$ the *children* of $v$. Then:
>
> - (a) $T$ is a tree;
> - (b) $d(r, v) = \ell(v)$ for every vertex $v$;
> - (c) the neighbors of $v$ are its children together with $\pi(v)$ when $\ell(v) \ge 1$,
>   and $\pi(v)$ is never a child of $v$; thus a vertex with $k$ children has $k$ neighbors
>   at the root and $k + 1$ neighbors elsewhere.
>
> **Definition (the lattice tree).** Fix a prime $p$. For each $n \ge 0$, set
> $$V_n := \{\,\mathrm{fin}_n(a) : a \in \mathbb{Z}/p^n\,\} \;\sqcup\;
>   \{\,\mathrm{inf}_n(b) : b \in \mathbb{Z}/p^{n-1}\,\},$$
> where the second summand is empty when $n = 0$ (corresponding to points $[a : 1]$ and
> $[1 : pb]$ in $\mathbb{P}^1(\mathbb{Z}/p^n)$). Let $V := \bigsqcup_{n \ge 0} V_n$ with
> level $n$ on $V_n$, root $r := \mathrm{fin}_0(0)$, and reduction parent map
> $$\pi(\mathrm{fin}_{n+1}(a)) = \mathrm{fin}_n(a \bmod p^n), \qquad
>   \pi(\mathrm{inf}_{n+2}(b)) = \mathrm{inf}_{n+1}(b \bmod p^n), \qquad
>   \pi(\mathrm{inf}_1(b)) = r.$$
> The *lattice tree* $T_p$ is the graph of (1) attached to $(V, \ell, \pi)$. To each vertex
> associate the subset of $\mathbb{Z}_p^2$ defined by
> $$L(\mathrm{fin}_n(a)) := \{(x, y) : x \equiv a\,y \pmod{p^n}\}, \qquad
>   L(\mathrm{inf}_n(b)) := \{(x, y) : y \equiv p\,b\,x \pmod{p^n}\}.$$
>
> **(2) The lattice tree is a regular tree.** $T_p$ is a tree with $d(r, v) = \ell(v)$,
> every vertex has $p + 1$ neighbors, and $\# V_n = p^n + p^{n-1}$ for all $n \ge 1$.
>
> **(3) Lattices.** For every vertex $v$, $L(v)$ is a $\mathbb{Z}_p$-submodule of
> $\mathbb{Z}_p^2$, $L(r) = \mathbb{Z}_p^2$, and
> $$p\,L(\pi(v)) \subseteq L(v) \subseteq L(\pi(v)).$$
> Moreover $p^n\,\mathbb{Z}_p^2 \subseteq L(v)$ for every vertex $v$ of level $n$,
> $(a, 1) \in L(\mathrm{fin}_n(a))$, and $(1, pb) \in L(\mathrm{inf}_n(b))$.
>
> **(4) Spheres around the root.** For every $w \ge 0$, the number of vertices of $T_p$ at
> distance $w$ from $r$ is
> $$N_p(\mathsf{V}, w;\ \mathsf{V}, w;\ 4w) = \sigma_0(w),$$
> the closed form of [Question 3.0.1](q-3-0-1.md), Theorem B, for $A_1 = A_2 = \{r\}$, equal to
> $(p + 1)\,p^{w-1} = p^w + p^{w-1}$ for $w \ge 1$. In addition, $\gamma(i) := \mathrm{fin}_i(0)$
> ($i \ge 0$) and $\gamma(-i) := \mathrm{inf}_i(0)$ ($i \ge 1$) form a line in $T_p$.

## Role in the development

For $n\ge 1$, a lattice with cyclic quotient of order $p^n$ is the kernel of a surjection from $\mathbb Z_p^2$ onto $\mathbb Z/p^n\mathbb Z$. Modulo $p^n$ the kernel is a free rank-one summand. Choose a generator $(x,y)$ of this summand. At least one coordinate is a unit. If $y$ is a unit we can scale to $(a,1)$. Otherwise $x$ is a unit and we can scale to $(1,pb)$. This explains why $a$ is taken modulo $p^n$ and $b$ only modulo $p^{n-1}$.

At level one we get $p$ choices of $a$ and one extra direction $(1,0)$. Farther out each coordinate has $p$ lifts, and the edge to the parent accounts for the remaining neighbor. Thus we can use the [regular tree count](thm-tree-count.md). The congruences for adjacent lattices let us study [how matrices act on them](thm-tree-dictionary.md).

## Proof

**(1).** By construction, adjacent vertices differ in level by $1$, and
$$\text{if } v \sim w \text{ and } \ell(w) \le \ell(v), \text{ then } \ell(v) \ge 1 \text{ and } w = \pi(v), \tag{P}$$
since $\pi(w) = v$ would force $\ell(w) = \ell(v) + 1$. Inducting on $\ell(v)$, the sequence
$v, \pi(v), \pi^2(v), \dots$ walks down to $r$ in $\ell(v)$ steps, proving connectedness and
$d(r, v) \le \ell(v)$; conversely, any walk shifts $\ell$ by at most $1$ per edge, giving
$d(r, v) = \ell(v)$ and proving (b). For acyclicity (a), pick a vertex $x_i$ of maximal
level in any cycle $x_0, x_1, \dots, x_k = x_0$ ($k \ge 3$); its two distinct neighbors
$x_{i-1}$ and $x_{i+1}$ on the cycle have level at most $\ell(x_i)$ and hence both equal
$\pi(x_i)$ by (P), a contradiction. Finally, (c) reads off the definition of adjacency,
noting that children have level $\ell(v) + 1$ whereas $\pi(v)$ has level $\ell(v) - 1$.

**(2).** Since $\ell(\pi(v)) = \ell(v) - 1$ for $\ell(v) \ge 1$ and $V_0 = \{r\}$ (as
$\mathbb{Z}/p^0$ is the zero ring), (1) applies to $T_p$. Reduction
$\mathbb{Z}/p^{n+1} \to \mathbb{Z}/p^n$ is a surjective group homomorphism with kernel of
order $p$, so each $\mathrm{fin}_n(a)$ and $\mathrm{inf}_n(b)$ ($n \ge 1$) has $p$ children
($\mathrm{fin}_{n+1}(a')$ with $a' \equiv a \pmod{p^n}$, respectively $\mathrm{inf}_{n+1}(b')$
with $b' \equiv b \pmod{p^{n-1}}$), while $r$ has $p + 1$ children ($\mathrm{fin}_1(a)$
for $a \in \mathbb{Z}/p$ and $\mathrm{inf}_1(0)$). By (1)(c), every vertex has degree
$p + 1$, and $\#V_n = p^n + p^{n-1}$ for $n \ge 1$.

**(3).** Writing $\mathbb{Z}_p \to \mathbb{Z}/p^n$ compatibly with $\mathbb{Z}/p^{n+1} \to \mathbb{Z}/p^n$,
we use the observation for $z, z' \in \mathbb{Z}/p^{n+1}$:
$$z \equiv 0 \pmod{p^n} \implies p\,z = 0, \qquad\text{so}\qquad z \equiv z' \pmod{p^n} \implies p\,z = p\,z'. \tag{R}$$
In particular, $p\,b \in \mathbb{Z}/p^n$ is well defined for $b \in \mathbb{Z}/p^{n-1}$.
Because each $L(v)$ is defined by a single $\mathbb{Z}_p$-linear congruence (vacuous at
$r$), $L(v)$ is a $\mathbb{Z}_p$-submodule with $L(r) = \mathbb{Z}_p^2$.

Reducing the defining congruence modulo $p^n$ yields $L(v) \subseteq L(\pi(v))$
(using (R) for $\mathrm{inf}_{n+2}(b)$). In the opposite direction, if
$(x, y) \in L(\mathrm{fin}_n(a))$ then $x - ay$ vanishes modulo $p^n$, so (R) gives
$p(x - ay) \equiv 0 \pmod{p^{n+1}}$, placing $(px, py) \in L(\mathrm{fin}_{n+1}(a))$;
similarly (R) puts $p\,L(\mathrm{inf}_{n+1}(b)) \subseteq L(\mathrm{inf}_{n+2}(b))$, and at
$\mathrm{inf}_1(b)$ both sides of $y \equiv 0 \pmod p$ vanish on $p\mathbb{Z}_p^2$. The
remaining three inclusions read directly off the congruences.

**(4).** Taking $A_1 = A_2 = \{r\}$ puts the loci in the position prescribed by $\mu = 4w$
for $w_1 = w_2 = w$. By (2), Theorem 3 of the [count on a regular tree](thm-tree-count.md) applies to give
$\#\{v : d(v, r) = w\} = N_p(\mathsf{V}, w;\ \mathsf{V}, w;\ 4w) = \sigma_0(w)$, matching
$\#V_w = p^w + p^{w-1}$ for $w \ge 1$. The map $\gamma$ is injective because $\ell(\gamma(i)) = |i|$
and $\gamma(i), \gamma(-i)$ lie in distinct constructors for $i \ge 1$, and consecutive
vertices are adjacent by the definition of $\pi$. $\square$

## Remarks

1. *Connection with the Bruhat-Tits tree.* The lattice $L(\mathrm{fin}_n(a))$ has basis
   $(a, 1), (p^n, 0)$ and $L(\mathrm{inf}_n(b))$ has basis $(1, pb), (0, p^n)$, so
   $\mathbb{Z}_p^2/L(v) \cong \mathbb{Z}/p^n\mathbb{Z}$. Conversely, every sublattice with
   cyclic quotient of order $p^n$ corresponds to a free rank-$1$ direct summand of
   $(\mathbb{Z}/p^n\mathbb{Z})^2$, i.e., a point of $\mathbb{P}^1(\mathbb{Z}/p^n\mathbb{Z})$,
   and each homothety class of $\mathbb{Q}_p^2$-lattices contains a unique such sublattice.
   Statement (3) identifies the parent $\pi(v)$ with the lattice between $L(v)$ and
   $p^{-1}L(v)$ one step closer to $\mathbb{Z}_p^2$.
2. The line $\gamma$ in (4) is the standard apartment:
   $L(\gamma(i)) = p^i\mathbb{Z}_p \oplus \mathbb{Z}_p$ and
   $L(\gamma(-i)) = \mathbb{Z}_p \oplus p^i\mathbb{Z}_p$ ($i \ge 0$).
3. Primality of $p$ is used in (2) and (4) only through $p \neq 0$ (finiteness of
   $\mathbb{Z}/p^n\mathbb{Z}$), whereas (3) requires $\mathbb{Z}_p$ and thus primes $p$.
4. The [lattice tree construction](thm-tree-dictionary.md) proves injectivity of $v \mapsto L(v)$
   and construct explicit bases of each $L(v)$.

## Appendix: Lean correspondence

Paths are relative to `singular_moduli/`. Declarations under `ForMathlib/` live in
namespace `SimpleGraph`; all others live in `QuadraticOrder`. Vertices are encoded as
`fin n a` (`a : ZMod (p ^ n)`, level `n`) and `inf n b` (`b : ZMod (p ^ n)`, level `n + 1`,
shifting the index of $\mathrm{inf}$ by $1$ relative to the prose); the root is `fin 0 0`
(whose dummy parent `fin 0 0` is unused). In $L(\mathrm{inf}_n(b))$, $b$ is lifted via
`ZMod.cast`, and $L(v)$ is typed as `Submodule ℤ_[p] (Fin 2 → ℤ_[p])`. Statement (1)
depends only on the two abstract axioms of `SimpleGraph.IsRooted`, paired with
`SimpleGraph.ofParent`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| (1) graph and rooted axioms | `SimpleGraph.ofParent`, `SimpleGraph.IsRooted`, `SimpleGraph.isRooted_ofParent` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Rooted.lean` | defined |
| (P) parent characterization | `SimpleGraph.IsRooted.adj_parent`, `SimpleGraph.IsRooted.level_eq_or_of_adj`, `SimpleGraph.IsRooted.eq_parent_of_adj_of_level_le` | same | proved |
| (1) connectedness | `SimpleGraph.IsRooted.exists_walk_length_eq_level`, `SimpleGraph.IsRooted.connected` | same | proved |
| (1)(b) root distance | `SimpleGraph.IsRooted.level_le_add_length`, `SimpleGraph.IsRooted.dist_root` | same | proved |
| (1)(a) acyclicity / tree | `SimpleGraph.IsRooted.isAcyclic`, `SimpleGraph.IsRooted.isTree` | same | proved |
| (1)(c) neighbor set | `SimpleGraph.IsRooted.neighborSet_eq`, `SimpleGraph.IsRooted.ncard_neighborSet` | same | proved |
| lattice tree definition | `QuadraticOrder.LatticeVertex`, `LatticeVertex.level`, `LatticeVertex.root`, `QuadraticOrder.zmodPowReduce`, `LatticeVertex.parent`, `QuadraticOrder.latticeTree`, `QuadraticOrder.latticeTree_adj_iff` | `QuadraticOrder/Extensions/LatticeTree/Basic.lean` | defined |
| (2) rooted hypotheses | `QuadraticOrder.LatticeVertex.level_parent`, `LatticeVertex.fin_zero_eq_root`, `LatticeVertex.eq_root_of_level_eq_zero`, `QuadraticOrder.isRooted_latticeTree` | same | proved |
| (2) tree and root distance | `QuadraticOrder.latticeTree_isTree`, `QuadraticOrder.latticeTree_dist_root` | same | proved |
| (2) reduction fibers | `QuadraticOrder.zmodPowReduce_surjective`, `QuadraticOrder.ncard_zmodPowReduce_fibre` | same | proved |
| (2) children | `QuadraticOrder.LatticeVertex.children_root`, `LatticeVertex.children_fin_succ`, `LatticeVertex.children_inf` | same | proved |
| (2) regularity and level sizes | `QuadraticOrder.ncard_neighborSet_latticeTree`, `LatticeVertex.setOf_level_eq_zero`, `LatticeVertex.setOf_level_eq_succ`, `LatticeVertex.ncard_setOf_level_eq` | same | proved |
| $L(v)$ and congruences | `QuadraticOrder.LatticeVertex.lattice`, `mem_lattice_fin`, `mem_lattice_inf`, `toZModPow_eq_zero_iff_dvd`, `mem_lattice_fin_iff_dvd`, `mem_lattice_inf_iff_dvd` | `QuadraticOrder/Extensions/LatticeTree/Lattice.lean` | defined/proved |
| (R) reduction compatibility | `QuadraticOrder.natCast_mul_eq_zero_of_zmodPowReduce_eq_zero`, `natCast_mul_eq_of_zmodPowReduce_eq`, `zmodPowReduce_cast`, `natCast_mul_cast_zmodPowReduce`, `zmodPowReduce_toZModPow` | same | proved |
| (3) inclusions and witnesses | `QuadraticOrder.LatticeVertex.lattice_root`, `lattice_le_lattice_parent`, `smul_mem_lattice_of_mem_lattice_parent`, `pow_level_smul_mem_lattice`, `vec_mem_lattice_fin`, `vec_mem_lattice_inf` | same | proved |
| (4) spheres around root | `QuadraticOrder.ncard_setOf_dist_root_eq_localFactor`, `ncard_setOf_dist_root`, `localFactor_vertex_vertex_self`, `sphere_zero_succ`, `localFactor_vertex_vertex_eq_ncard_level` | `QuadraticOrder/Extensions/LatticeTree/Sphere.lean` | proved |
| (4) standard apartment | `QuadraticOrder.LatticeVertex.axis`, `LatticeVertex.axis_injective`, `LatticeVertex.adj_axis`, `QuadraticOrder.isLocus_range_axis` | same | proved |

Theorem 3 of `proofs/thm-tree-count.md` is `QuadraticOrder.ncard_setOf_distTo_eq_localFactor`.
Mathlib provides `PadicInt.toZModPow`, `PadicInt.zmod_cast_comp_toZModPow`, and cycle
rotation utilities (`SimpleGraph.Walk.IsCycle.rotate`, `SimpleGraph.Walk.IsCycle.snd_ne_penultimate`).

## References

- J.-P. Serre, *Trees*, Springer 1980, Chapter II, §1.1 (the Bruhat-Tits tree of lattice
  classes over a local field, with spheres identified with projective lines over $\mathcal{O}/\pi^n$).
- `proofs/thm-tree-count.md`, `proofs/infra-tree.md` (this repository).
