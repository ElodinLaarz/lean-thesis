# The lattice tree $T_p$

## Statement

Every maximal order in $M_2(\mathbb{Q}_p)$ is $\operatorname{End}(L)$ for a lattice $L \subset \mathbb{Q}_p^2$, determined up to scaling by $\mathbb{Q}_p^\times$. Scaling each homothety class to lie inside $\mathbb{Z}_p^2$ but not inside $p\mathbb{Z}_p^2$ singles out a unique representative with cyclic quotient $\mathbb{Z}_p^2 / L \cong \mathbb{Z}/p^n\mathbb{Z}$ ($n \ge 0$), giving the explicit vertex model of the Bruhat-Tits tree $T_p$ below.

> **Definition 1 (The lattice tree $T_p$).** For a prime $p$ and $n \ge 0$, set
> $$V_n := \{\mathrm{fin}_n(a) : a \in \mathbb{Z}/p^n\mathbb{Z}\} \sqcup \{\mathrm{inf}_n(b) : b \in \mathbb{Z}/p^{n-1}\mathbb{Z}\}$$
> (with the second summand empty for $n = 0$), and put $V := \bigsqcup_{n \ge 0} V_n$ with level $\ell(v) := n$ on $V_n$ and root $r := \mathrm{fin}_0(0)$. Define the parent map $\pi \colon V \setminus \{r\} \to V$ by
> $$\pi\bigl(\mathrm{fin}_{n+1}(a)\bigr) = \mathrm{fin}_n(a \bmod p^n), \qquad \pi\bigl(\mathrm{inf}_{n+2}(b)\bigr) = \mathrm{inf}_{n+1}(b \bmod p^n), \qquad \pi\bigl(\mathrm{inf}_1(0)\bigr) = r.$$
> The *lattice tree* $T_p$ is the graph on $V$ in which $v \sim w$ if and only if $w = \pi(v)$ or $v = \pi(w)$. To each vertex $v$, attach the sublattice $L(v) \subseteq \mathbb{Z}_p^2$ defined by
> $$L\bigl(\mathrm{fin}_n(a)\bigr) := \{(x, y) \in \mathbb{Z}_p^2 : x \equiv a\,y \pmod{p^n}\}, \qquad L\bigl(\mathrm{inf}_n(b)\bigr) := \{(x, y) \in \mathbb{Z}_p^2 : y \equiv p\,b\,x \pmod{p^n}\}.$$

> **Proposition 2 (Structure of $T_p$ and its lattices).** Let $p$ be a prime.
> 1. $T_p$ is a $(p + 1)$-regular tree with $d(r, v) = \ell(v)$ for every $v$, and $\#V_n = \sigma_0(n) = (p + 1)p^{n-1}$ for every $n \ge 1$.
> 2. Each $L(v)$ is a $\mathbb{Z}_p$-submodule of $\mathbb{Z}_p^2$ with $L(r) = \mathbb{Z}_p^2$, $p^n\mathbb{Z}_p^2 \subseteq L(v)$ (for $\ell(v) = n$), and $p\,L(\pi(v)) \subseteq L(v) \subseteq L(\pi(v))$ for $v \neq r$. Moreover, $(a, 1) \in L(\mathrm{fin}_n(a))$ and $(1, pb) \in L(\mathrm{inf}_n(b))$.
> 3. The vertices $\gamma(i) := \mathrm{fin}_i(0)$ ($i \ge 0$) and $\gamma(-i) := \mathrm{inf}_i(0)$ ($i \ge 1$) form a line in $T_p$.

## Role in the development

Proposition 2 supplies the concrete $(p + 1)$-regular tree $T_p$ on which [thm-tree-dictionary.md](thm-tree-dictionary.md) defines matrix heights and proves the optimal-embedding dictionary, allowing [thm-tree-count.md](thm-tree-count.md) to count common optimal vertices in $M_2(\mathbb{Z}_p)$.

## Proof

In any graph defined by a level $\ell \colon V \to \mathbb{Z}_{\ge 0}$ with a unique root $r$ of level $0$ and a parent map $\pi$ lowering $\ell$ by $1$, every edge shifts $\ell$ by $1$, iterating $\pi$ reaches $r$ in $\ell(v)$ steps (giving connectedness and $d(r, v) = \ell(v)$), and any cycle would contain a vertex of maximum level with two distinct neighbors both equal to its parent. Thus $T_p$ is a tree. Reduction $\mathbb{Z}/p^{n+1}\mathbb{Z} \to \mathbb{Z}/p^n\mathbb{Z}$ has fibers of size $p$, giving $p$ children plus $1$ parent at every vertex $v \neq r$, and $p + 1$ children at $r$; hence $T_p$ is $(p + 1)$-regular and $\#V_n = p^n + p^{n-1} = \sigma_0(n)$ for $n \ge 1$ (agreeing with $N^{\mathrm{cl}}_p(\mathsf{V}, n; \mathsf{V}, n; 4n)$ via [thm-tree-count.md](thm-tree-count.md)).

For (2), each $L(v)$ is defined by a linear congruence modulo $p^n$ (well defined on $b \bmod p^{n-1}$ since multiplying by $p$ lifts modulo $p^n$), so $L(v)$ is a $\mathbb{Z}_p$-submodule containing $p^n\mathbb{Z}_p^2$. Reducing the congruence modulo $p^{n-1}$ gives $L(v) \subseteq L(\pi(v))$, while scaling by $p$ lifts a congruence modulo $p^{n-1}$ to modulo $p^n$, giving $p\,L(\pi(v)) \subseteq L(v)$. Direct substitution checks $(a, 1) \in L(\mathrm{fin}_n(a))$ and $(1, pb) \in L(\mathrm{inf}_n(b))$. For (3), $\ell(\gamma(i)) = |i|$ and disjointness of $\mathrm{fin}$ and $\mathrm{inf}$ make $\gamma$ injective, and $\pi$ checks adjacency along $\gamma$. $\blacksquare$

## Appendix: Lean correspondence

Paths are relative to `singular_moduli/`. Declarations under `ForMathlib/` live in namespace `SimpleGraph`; all others live in `QuadraticOrder`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Rooted parent-map tree criterion | `SimpleGraph.ofParent`, `SimpleGraph.IsRooted`, `isRooted_ofParent`, `IsRooted.{adj_parent,level_eq_or_of_adj,eq_parent_of_adj_of_level_le,exists_walk_length_eq_level,connected,level_le_add_length,dist_root,isAcyclic,isTree,neighborSet_eq,ncard_neighborSet}` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Rooted.lean` | proved |
| Definition 1 & Proposition 2(1): $T_p$ and regularity | `LatticeVertex`, `LatticeVertex.{level,root,parent,level_parent,fin_zero_eq_root,eq_root_of_level_eq_zero,children_root,children_fin_succ,children_inf,setOf_level_eq_zero,setOf_level_eq_succ,ncard_setOf_level_eq}`, `zmodPowReduce*`, `latticeTree*`, `isRooted_latticeTree`, `ncard_neighborSet_latticeTree` | `QuadraticOrder/Extensions/LatticeTree/Basic.lean` | proved |
| Proposition 2(2): lattices $L(v)$ along edges | `LatticeVertex.{lattice,mem_lattice_fin,mem_lattice_inf,mem_lattice_fin_iff_dvd,mem_lattice_inf_iff_dvd,lattice_root,lattice_le_lattice_parent,smul_mem_lattice_of_mem_lattice_parent,pow_level_smul_mem_lattice,vec_mem_lattice_fin,vec_mem_lattice_inf}`, `natCast_mul_*`, `zmodPowReduce_*`, `toZModPow_eq_zero_iff_dvd` | `QuadraticOrder/Extensions/LatticeTree/Lattice.lean` | proved |
| Proposition 2(1),(3): spheres and standard axis | `ncard_setOf_dist_root_eq_localFactor`, `ncard_setOf_dist_root`, `localFactor_vertex_vertex_self`, `sphere_zero_succ`, `localFactor_vertex_vertex_eq_ncard_level`, `LatticeVertex.{axis,axis_injective,adj_axis}`, `isLocus_range_axis` | `QuadraticOrder/Extensions/LatticeTree/Sphere.lean` | proved |

## References

- J.-P. Serre, *Trees*, Springer 1980, Chapter II, §1.1.
- [thm-tree-count.md](thm-tree-count.md), [infra-tree.md](infra-tree.md).
