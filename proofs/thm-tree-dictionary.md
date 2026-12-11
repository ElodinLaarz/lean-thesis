# thm-tree-dictionary — Optimal embeddings of two quadratic orders, counted in the lattice tree

**Result class:** research layer, part of the answer to Question 3.0.1
(`proofs/q-3-0-1.md`, Parts 0–1: facts (T1)–(T4), Lemma 1, Corollary 2). Not a statement
of the thesis. This document gives the route by which those facts are formalized; it is
shorter than the route of `proofs/q-3-0-1.md` and uses no theory of orders.

**Status.** The definitions and the conditional count (Theorem 1 below) are in Lean. The
dictionary itself (Theorems 2 and 3) is being formalized; its proof is written here in
outline and will be completed, part by part, before the corresponding Lean.

## Statement

Let $p$ be a prime and let $T_p$ be the lattice tree of `proofs/infra-lattice-tree.md`:
its vertices $v$ are the sublattices $L(v) \subseteq \mathbb{Z}_p^2$ with cyclic quotient,
and every vertex has $p + 1$ neighbours.

> **Definition (optimal embedding).** A matrix $\tau \in M_2(\mathbb{Z}_p)$ is *optimally
> embedded at* $v$ if $\tau L(v) \subseteq L(v)$ and there is no $s \in \mathbb{Z}_p$ with
> $(\tau - s)L(v) \subseteq pL(v)$. Equivalently
> $\operatorname{End}(L(v)) \cap \mathbb{Q}_p[\tau] = \mathbb{Z}_p[\tau]$.
>
> **Definition (discriminant, type).** The discriminant of $\tau$ is
> $\operatorname{disc}\tau = (\operatorname{tr}\tau)^2 - 4\det\tau$. An element
> $D \in \mathbb{Z}_p$ is *fundamental at $p$ of type* $\mathsf{V}$, $\mathsf{L}$,
> $\mathsf{E}$ if, for odd $p$: $D$ is a unit and not a square modulo $p$; $D$ is a unit
> and a square modulo $p$; $v_p(D) = 1$. For $p = 2$: $D \equiv 5 \pmod 8$;
> $D \equiv 1 \pmod 8$; $D \equiv 8$ or $12 \pmod{16}$.
>
> **Theorem 1 (the count, given the dictionary).** Let $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$.
> Suppose that for $i = 1, 2$ there is a locus $A_i$ of type $t_i$ of $T_p$ such that
> $\tau_i$ is optimally embedded at $v$ if and only if $d(v, A_i) = w_i$, and that
> $A_1, A_2$ are in the position prescribed by $\mu$ (Definition 1 of
> `proofs/q-3-0-1.md`). Then
> $$\#\{v : \tau_1 \text{ and } \tau_2 \text{ are optimally embedded at } v\}
>   = N_p(t_1, w_1;\, t_2, w_2;\, \mu).$$
>
> **Theorem 2 (one matrix).** Let $\tau \in M_2(\mathbb{Z}_p)$ with
> $\operatorname{disc}\tau = p^{2w}D$, $D$ fundamental at $p$ of type $t$. Then there is a
> locus $A$ of type $t$ of $T_p$ such that $\tau$ is optimally embedded at $v$ if and only
> if $d(v, A) = w$.
>
> **Theorem 3 (two matrices).** Let $\tau_1, \tau_2$ be as in Theorem 2, with loci
> $A_1, A_2$, and suppose $m := \det(\tau_1\tau_2 - \tau_2\tau_1) \ne 0$. Then $A_1, A_2$
> are in the position prescribed by $\mu = v_p(m)$. Hence, by Theorem 1,
> $$\#\{v : \tau_1 \text{ and } \tau_2 \text{ are optimally embedded at } v\}
>   = N_p(t_1, w_1;\, t_2, w_2;\, v_p(m)).$$

## Role in the development

Theorem 3 is Corollary 2 of `proofs/q-3-0-1.md` in the rooted model. There, $e_i$ is an
element with $e_i^2 = d_i$, $e_1e_2 + e_2e_1 = 2x$ and $m = (d_1d_2 - x^2)/4$. With
$e_i = 2\tau_i - \operatorname{tr}\tau_i$ one has $e_1e_2 - e_2e_1 = 4(\tau_1\tau_2 - \tau_2\tau_1)$
and $(e_1e_2 - x)^2 = x^2 - d_1d_2$, so that
$$16\det(\tau_1\tau_2 - \tau_2\tau_1) = \det(e_1e_2 - e_2e_1) = 4(d_1d_2 - x^2):$$
the number $m$ is the determinant of the commutator. Taking $\tau_1, \tau_2$ with entries
in $\mathbb{Z}_p$ loses nothing: when $m \in \mathbb{Z}_p$ the ring
$\mathbb{Z}_p[\tau_1, \tau_2]$ is an order, it lies in a maximal order
$\operatorname{End}(L)$, and in a basis of $L$ both matrices are integral. That reduction
is not formalized; the Lean statements start from integral matrices.

## Proof

### Theorem 1

By hypothesis the set in question is $\{v : d(v, A_1) = w_1,\ d(v, A_2) = w_2\}$, and
$T_p$ is a tree whose vertices all have $p + 1$ neighbours
(`proofs/infra-lattice-tree.md`, (2)). The count is Theorem 3 of
`proofs/thm-tree-count.md`. $\square$

### Theorems 2 and 3: outline

The proof rests on one function on the vertices.

**Height.** Every vertex $v$ has an explicit basis matrix $g_v$, of determinant
$\pm p^{\ell(v)}$ where $\ell(v)$ is the level: its columns are $(a, 1), (p^n, 0)$ for
$v = \mathrm{fin}_n(a)$ and $(1, pb), (0, p^n)$ for $v = \mathrm{inf}_n(b)$. For a
non-scalar matrix $N$ let $\operatorname{cont}(N)$ be the largest $k$ with
$N \in \mathbb{Z}_p + p^kM_2(\mathbb{Z}_p)$, that is
$\min(v_p(N_{01}), v_p(N_{10}), v_p(N_{00} - N_{11}))$, and put
$$h_\tau(v) := \operatorname{cont}\bigl(\operatorname{adj}(g_v)\,\tau\,g_v\bigr) - \ell(v).$$
Since $\operatorname{adj}(g_v)\tau g_v = \det(g_v)\cdot g_v^{-1}\tau g_v$, the number
$h_\tau(v)$ is the largest $h$ such that $\tau$ acts on $L(v)$ as a scalar plus $p^h$
times an endomorphism; so $\tau$ is optimally embedded at $v$ if and only if
$h_\tau(v) = 0$.

**Local step.** Let $(A, B, C)$ be the coefficients of the binary form
$z \mapsto z \wedge Nz$ of $N = \operatorname{adj}(g_v)\tau g_v$, divided by
$p^{\operatorname{cont}N}$: a primitive form of discriminant
$\operatorname{disc}\tau / p^{2h_\tau(v)}$. The $p + 1$ neighbours of $v$ are obtained,
up to a unimodular change of basis and a homothety, by the substitutions
$(x, y) \mapsto (x, \xi x + py)$ for $\xi = 0, \dots, p - 1$ and $(x, y) \mapsto (px, y)$;
they correspond to the points of the projective line over $\mathbb{F}_p$. The height of
the neighbour at a point $P$ is $h_\tau(v) - 1$ if $P$ is not a root of the form modulo
$p$; it is $h_\tau(v) + 1$ if $P$ is a double root at which the form is divisible by
$p^2$; and it is $h_\tau(v)$ otherwise. Which of these occur is read off the
discriminant, as in the root counts of Chapter 3:

- if $h_\tau(v) < w$, exactly one neighbour is higher, by one, and all the others are
  lower by one;
- if $h_\tau(v) = w$, no neighbour is higher, exactly $0$, $1$ or $2$ neighbours have the
  same height for the types $\mathsf{V}$, $\mathsf{E}$, $\mathsf{L}$, and the others are
  lower by one;
- $h_\tau(v) \le w$ always.

**Potential lemma.** In a tree, a function with these three properties has
$\{h = w\}$ a locus of type $t$, and $h(v) = w - d(v, \{h = w\})$
(`proofs/infra-tree-potential.md`). Theorem 2 follows, with $A = \{h_\tau = w\}$.

**Two matrices.** Under $N_i \mapsto \operatorname{adj}(g)N_ig$ the determinant of the
commutator is multiplied by $\det(g)^4$. Hence at every vertex
$$v_p(m) = 2\bigl(h_1(v) + h_2(v)\bigr) + \varepsilon(v), \qquad \varepsilon(v) \ge 0,$$
where $\varepsilon(v)$ is the valuation of the commutator determinant of the two
primitive parts; and $\varepsilon(v) = 0$ if and only if the two primitive forms have no
common root modulo $p$, because that determinant is, up to sign, their resultant. With
$h_i = w_i - d(\cdot, A_i)$ this is
$\varepsilon(v) = v_p(m) - 2(w_1 + w_2) + 2\bigl(d(v, A_1) + d(v, A_2)\bigr)$, and each case
of the position is obtained by evaluating it at a suitable vertex: an end of the shortest
path between disjoint loci, where $\varepsilon = 0$; a common vertex, where
$\varepsilon = v_p(m) - 2(w_1 + w_2)$. The one case that needs more is two lines with
$\varepsilon > 0$ at a common vertex: in a basis that diagonalizes $\tau_1$ there (Hensel)
the line of $\tau_1$ consists of the lattices $g\operatorname{diag}(p^j, 1)$, the second
form is $(A, B, C)$ with $B$ a unit, the common vertices are those with
$-v_p(A) \le j \le v_p(C)$, and $\varepsilon = v_p(A) + v_p(C)$.

## Evidence

`scripts/audit_tree_dictionary.py` checks the conclusion of Theorem 3, with the height
defined as above, for random pairs of integer matrices: 3987 pairs with
$p \in \{2, 3, 5, 7\}$, every pair of types and every position that occurs, no mismatch.

## Lean correspondence

| Statement | Lean |
|---|---|
| optimal embedding | `QuadraticOrder.IsOptimalAt` |
| discriminant, type | `QuadraticOrder.matrixDisc`, `QuadraticOrder.IsFundamentalAt` |
| hypothesis of Theorem 1 for one matrix | `QuadraticOrder.HasLocus` |
| Theorem 1 | `QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor_of_inPosition` |
| Theorems 2 and 3, as a statement | `QuadraticOrder.TreeDictionary` (a `Prop`; not proved) |
| the count, given that statement | `QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor_of_treeDictionary` |

File: `singular_moduli/QuadraticOrder/Extensions/LatticeTree/Optimal.lean`.
