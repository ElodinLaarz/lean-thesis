# thm-tree-dictionary — Optimal embeddings of two quadratic orders, counted in the lattice tree

**Result class:** research layer, part of the answer to Question 3.0.1
(`proofs/q-3-0-1.md`, Parts 0–1: facts (T1)–(T4), Lemma 1, Corollary 2). Not a statement
of the thesis. This document gives the route by which those facts are formalized; it is
shorter than the route of `proofs/q-3-0-1.md` and uses no theory of orders.

**Status.** Proved in Lean: the definitions, Theorem 1, Theorem 2 and Theorem 3
(`QuadraticOrder.treeDictionary`, `QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor`),
and the corollary for integer invariants $(d_1, d_2, x)$
(`QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant`).
The Lean counterparts of the steps of the proof are listed in the table at the end.

## Statement

Let $p$ be a prime and let $T_p$ be the lattice tree of `proofs/infra-lattice-tree.md`:
its vertices $v$ are the sublattices $L(v) \subseteq \mathbb{Z}_p^2$ with cyclic quotient,
and every vertex has $p + 1$ neighbours.

> **Definition (optimal embedding).** A matrix $\tau \in M_2(\mathbb{Z}_p)$ is *optimally
> embedded at* $v$ if $\tau L(v) \subseteq L(v)$ and there is no $s \in \mathbb{Z}_p$ with
> $(\tau - s)L(v) \subseteq pL(v)$. For a non-scalar $\tau$ this says
> $\operatorname{End}(L(v)) \cap \mathbb{Q}_p[\tau] = \mathbb{Z}_p[\tau]$. A scalar matrix
> $\tau = s$ is optimally embedded at no vertex, since $(\tau - s)L(v) = 0$; the
> reformulation fails for it, both sides being $\mathbb{Z}_p$.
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
in $\mathbb{Z}_p$ loses nothing, under two hypotheses on a pair
$\tau_1, \tau_2 \in M_2(\mathbb{Q}_p)$: each $\tau_i$ is integral over $\mathbb{Z}_p$,
that is $t_i := \operatorname{tr}\tau_i$ and $\det\tau_i$ lie in $\mathbb{Z}_p$; and $m$
is a nonzero element of $\mathbb{Z}_p$. (Integrality of the $\tau_i$ cannot be dropped:
replacing $\tau_1$ by $\tau_1 + p^{-1}$ changes neither $d_1$ nor $m$.) First,
$s := \operatorname{tr}(\tau_1\tau_2)$ lies in $\mathbb{Z}_p$. Indeed $x = 2s - t_1t_2$,
and $x^2 = d_1d_2 - 4m \in \mathbb{Z}_p$ gives $x \in \mathbb{Z}_p$; for odd $p$ this
is enough, and for $p = 2$ we have $d_i \equiv t_i^2 \pmod 4$, so
$x^2 \equiv (t_1t_2)^2 \pmod 4$ and therefore $x \equiv t_1t_2 \pmod 2$. Then
$R := \mathbb{Z}_p + \mathbb{Z}_p\tau_1 + \mathbb{Z}_p\tau_2 + \mathbb{Z}_p\tau_1\tau_2$
is closed under multiplication, because
$\tau_2\tau_1 = (s - t_1t_2) + t_2\tau_1 + t_1\tau_2 - \tau_1\tau_2$ and
$\tau_i^2 = t_i\tau_i - \det\tau_i$, and it has rank $4$ because $m \ne 0$ makes
$1, \tau_1, \tau_2, \tau_1\tau_2$ linearly independent. So $R$ is an order of
$M_2(\mathbb{Q}_p)$; it lies in a maximal order $\operatorname{End}(L)$, and in a basis
of $L$ both matrices have entries in $\mathbb{Z}_p$. That reduction is not formalized;
the Lean statements start from integral matrices.

## Proof

### Theorem 1

By hypothesis the set in question is $\{v : d(v, A_1) = w_1,\ d(v, A_2) = w_2\}$, and
$T_p$ is a tree whose vertices all have $p + 1$ neighbours
(`proofs/infra-lattice-tree.md`, (2)). The count is Theorem 3 of
`proofs/thm-tree-count.md`. $\square$

### Theorems 2 and 3

The proof rests on one function on the vertices, the *height* $h_\tau$ of Step 2. Steps
1–4 below are complete proofs: they compute how the height changes from a vertex to its
neighbours, and show that $\tau$ is optimally embedded exactly at the vertices of height
$0$. The passage from this local information to Theorem 2 is the potential lemma of
`proofs/infra-tree-potential.md`, and Theorem 3 is proved after it, in Steps 5 and 6 and in
the section *Two lines*.

Throughout, divisibility is divisibility in $\mathbb{Z}_p$. For a $2 \times 2$ matrix
$g$ we write $\operatorname{adj}(g)$ for its adjugate, so that
$\operatorname{adj}(g)\,g = g\,\operatorname{adj}(g) = \det g$,
$\operatorname{adj}(gh) = \operatorname{adj}(h)\operatorname{adj}(g)$,
$\operatorname{adj}(cg) = c\operatorname{adj}(g)$ and
$\operatorname{adj}(\operatorname{adj}(g)) = g$. A matrix over $\mathbb{Z}_p$ is
*unimodular* if its determinant is a unit. For a class $a$ modulo $p^n$ we write
$\tilde a \in \{0, \dots, p^n - 1\}$ for its representative.

#### Step 1. Bases and directions

**Bases.** To a vertex $v$ of level $n$ we attach the matrix
$$g_v = \begin{pmatrix} \tilde a & p^n \\ 1 & 0 \end{pmatrix}
  \ \text{ for } v = \mathrm{fin}_n(a), \qquad
  g_v = \begin{pmatrix} 1 & 0 \\ p\tilde b & p^n \end{pmatrix}
  \ \text{ for } v = \mathrm{inf}_n(b).$$

**(1.1)** $L(v) = g_v\,\mathbb{Z}_p^2$, and $\det g_v = -p^n$, resp. $p^n$.

Indeed $g_v(u_0, u_1)$ is $(\tilde a u_0 + p^n u_1,\ u_0)$, resp.
$(u_0,\ p\tilde b u_0 + p^n u_1)$, and $(x, y) \in L(v)$ means that $x - \tilde a y$,
resp. $y - p\tilde b x$, is a multiple of $p^n$.

**Directions.** A *direction* is a point $P$ of
$\mathbb{P}^1(\mathbb{F}_p) = \mathbb{F}_p \cup \{\infty\}$. To a direction we attach the
matrix
$$E_\xi = \begin{pmatrix} 1 & 0 \\ \tilde\xi & p \end{pmatrix} \ (\xi \in \mathbb{F}_p),
  \qquad E_\infty = \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix},$$
and to a vertex $v$ and a direction $P$ the vertex $\nu_P(v)$:
$$\nu_\xi(\mathrm{fin}_n(a)) = \mathrm{fin}_{n+1}(\tilde a + p^n\tilde\xi), \qquad
  \nu_\xi(\mathrm{inf}_n(b)) = \mathrm{inf}_{n+1}(\tilde b + p^{n-1}\tilde\xi),$$
$$\nu_\infty(v) = \pi(v) \ \text{ for } v \ne r, \qquad \nu_\infty(r) = \mathrm{inf}_1(0).$$

**(1.2)** For every vertex $v$ the map $P \mapsto \nu_P(v)$ is a bijection from the set of
directions onto the set of neighbours of $v$.

*Proof.* The class $\tilde a + p^n\tilde\xi$ modulo $p^{n+1}$ reduces to $a$ modulo $p^n$,
so $\nu_\xi(v)$ is a child of $v$; and $\nu_\infty(v)$ is the parent of $v$, or the child
$\mathrm{inf}_1(0)$ of $r$. So all $\nu_P(v)$ are neighbours of $v$. The integers
$\tilde a + p^n\tilde\xi < p^{n+1}$ are distinct for distinct $\xi$, so the $\nu_\xi(v)$
are distinct. And $\nu_\infty(v)$ is none of them: for $v \ne r$ it has level
$\ell(v) - 1$, not $\ell(v) + 1$; and $\nu_\xi(r) = \mathrm{fin}_1(\xi)$ is not
$\mathrm{inf}_1(0)$. These are $p + 1$ distinct neighbours, and $v$ has exactly $p + 1$
neighbours (`proofs/infra-lattice-tree.md`, (2)). $\square$

**(1.3) Transition.** For every vertex $v$ and direction $P$ there are $e \in \{0, 1\}$
and a unimodular matrix $U$ with
$$g_v E_P = p^e\, g_{\nu_P(v)}\, U, \qquad \ell(\nu_P(v)) + 2e = \ell(v) + 1.$$

*Proof.* For $P = \xi$ the matrix $g_vE_\xi$ is $g_{\nu_\xi(v)}$ itself ($e = 0$,
$U = 1$):
$$\begin{pmatrix} \tilde a & p^n \\ 1 & 0 \end{pmatrix} E_\xi
  = \begin{pmatrix} \tilde a + p^n\tilde\xi & p^{n+1} \\ 1 & 0 \end{pmatrix}, \qquad
  \begin{pmatrix} 1 & 0 \\ p\tilde b & p^n \end{pmatrix} E_\xi
  = \begin{pmatrix} 1 & 0 \\ p(\tilde b + p^{n-1}\tilde\xi) & p^{n+1} \end{pmatrix}.$$
For $P = \infty$ and $v = r$, where $g_r = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$,
we have $g_rE_\infty = \begin{pmatrix} 0 & 1 \\ p & 0 \end{pmatrix}
= g_{\mathrm{inf}_1(0)}\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ ($e = 0$). For
$P = \infty$ and $v \ne r$ write the label of $v$ as $c + p^{m}\xi$ with $c$ the label of
$\pi(v)$ and $0 \le \xi < p$ ($m = \ell(v) - 1$ for $v$ of the first kind and
$m = \ell(v) - 2$ for the second); then, by the two displayed products,
$g_v = g_{\pi(v)}\begin{pmatrix} 1 & 0 \\ \xi & p \end{pmatrix}$, and
$$g_vE_\infty = g_{\pi(v)}\begin{pmatrix} p & 0 \\ p\xi & p \end{pmatrix}
  = p\, g_{\pi(v)}\begin{pmatrix} 1 & 0 \\ \xi & 1 \end{pmatrix}$$
($e = 1$, and $\ell(\pi(v)) + 2 = \ell(v) + 1$). $\square$

**(1.4) Other bases.** Let $k$ be unimodular. Then there are a direction $P$ and a
unimodular $k'$ with $kE_\infty = E_Pk'$. Consequently, if $B = p^e g_v k$, then
$BE_\infty = p^{e'} g_u k''$ for the neighbour $u = \nu_P(v)$ of $v$, some $e'$ with
$\ell(u) + 2e' = \ell(v) + 2e + 1$ and a unimodular $k''$.

*Proof.* Let $k = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$, so that
$kE_\infty = \begin{pmatrix} pa & b \\ pc & d \end{pmatrix}$. If $p \mid b$, take
$P = \infty$ and $k' = \begin{pmatrix} a & b/p \\ pc & d \end{pmatrix}$. Otherwise $b$ is
a unit; take $\xi \equiv d/b \pmod p$ and
$k' = \begin{pmatrix} pa & b \\ c - \tilde\xi a & (d - \tilde\xi b)/p \end{pmatrix}$. In
both cases $E_Pk' = kE_\infty$ and $\det k' = \det k$. The consequence is (1.3) applied
to $g_vE_P$. $\square$

#### Step 2. The height and the step formula

**Forms.** To a matrix $N \in M_2(\mathbb{Z}_p)$ we attach the binary quadratic form
$$q_N(x, y) = \det\bigl(z \mid Nz\bigr) = Ax^2 + Bxy + Cy^2, \qquad z = (x, y), \qquad
  (A, B, C) = (N_{10},\ N_{11} - N_{00},\ -N_{01}).$$
It is zero exactly when $N$ is a scalar matrix, and $p^k$ divides $A$, $B$, $C$ exactly
when $N \in \mathbb{Z}_p + p^kM_2(\mathbb{Z}_p)$; we then say that $N$ is *scalar modulo*
$p^k$. The discriminant $B^2 - 4AC$ of $q_N$ is
$\operatorname{disc}N = (\operatorname{tr}N)^2 - 4\det N$.

**(2.1) Change of basis.** For every matrix
$g = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ the form of
$\operatorname{adj}(g)Ng$ is $q_N \circ g$; in coefficients it is
$$\bigl(q_N(a, c),\ \ 2abA + (ad + bc)B + 2cdC,\ \ q_N(b, d)\bigr).$$
This is a direct computation. Consequently:

- if $N$ is scalar modulo $p^k$, so is $\operatorname{adj}(g)Ng$; and conversely when
  $g$ is unimodular, because
  $g\bigl(\operatorname{adj}(g)Ng\bigr)\operatorname{adj}(g) = (\det g)^2N$ is the same
  operation applied with $\operatorname{adj}(g)$;
- $p^jN$ is scalar modulo $p^{k+j}$ if and only if $N$ is scalar modulo $p^k$;
- $\operatorname{tr}(\operatorname{adj}(g)Ng) = \det g \cdot \operatorname{tr}N$ and
  $\det(\operatorname{adj}(g)Ng) = (\det g)^2\det N$, so
  $\operatorname{disc}(\operatorname{adj}(g)Ng) = (\det g)^2\operatorname{disc}N$.

**Content and height.** An element of $\mathbb{Z}_p$ divisible by every power of $p$ is
zero. So for a non-scalar $N$ there is a largest $k$ such that $N$ is scalar modulo $p^k$,
the *content* $\operatorname{cont}(N)$. Let $\tau$ be a non-scalar matrix and put
$N_v := \operatorname{adj}(g_v)\,\tau\,g_v$. Since
$g_vN_v\operatorname{adj}(g_v) = p^{2\ell(v)}\tau$, the matrix $N_v$ is not scalar, by
(2.1). The *height* of $\tau$ at $v$ is the integer
$$h_\tau(v) := \operatorname{cont}(N_v) - \ell(v).$$

**(2.2) Other bases.** If $B = p^e g_v k$ with $k$ unimodular, then
$\operatorname{adj}(B)\tau B = p^{2e}\operatorname{adj}(k)N_vk$ has content
$\operatorname{cont}(N_v) + 2e$ by (2.1). So
$h_\tau(v) = \operatorname{cont}(\operatorname{adj}(B)\tau B) - (\ell(v) + 2e)$, where
$\ell(v) + 2e = v_p(\det B)$.

**The primitive form at $v$.** Let $k = \operatorname{cont}(N_v)$ and write
$q_{N_v} = p^k\,(A, B, C)$. The form $(A, B, C)$ is *primitive*: $p$ does not divide all
three coefficients. By (2.1) its discriminant $\Delta_v := B^2 - 4AC$ satisfies
$$p^{2k}\,\Delta_v = \operatorname{disc}N_v = p^{2\ell(v)}\operatorname{disc}\tau.
  \tag{2.3}$$
For a direction $P$ we define three numbers. With $f(x) = A + Bx + Cx^2$ and
$f'(x) = B + 2Cx$,
$$(\mathrm{val}_P, \mathrm{der}_P, \mathrm{thd}_P) =
  \bigl(f(\tilde\xi),\ f'(\tilde\xi),\ C\bigr) \ \text{ for } P = \xi, \qquad
  (\mathrm{val}_\infty, \mathrm{der}_\infty, \mathrm{thd}_\infty) = (C, B, A).$$
These are the value of the form at the point $P$, its derivative there, and the
remaining coefficient after moving $P$ to the origin. In both cases
$$\mathrm{der}_P^2 - 4\,\mathrm{val}_P\,\mathrm{thd}_P = \Delta_v, \tag{2.4}$$
and $p$ does not divide all three numbers: otherwise $p$ divides $C$,
$B = f'(\tilde\xi) - 2C\tilde\xi$ and $A = f(\tilde\xi) - B\tilde\xi - C\tilde\xi^2$.

**(2.5) The step formula.** Let $e_P \in \{0, 1, 2\}$ be defined by: $e_P = 0$ if
$p \nmid \mathrm{val}_P$; $e_P = 2$ if $p^2 \mid \mathrm{val}_P$ and
$p \mid \mathrm{der}_P$; and $e_P = 1$ otherwise. Then
$$h_\tau(\nu_P(v)) = h_\tau(v) + e_P - 1.$$

*Proof.* By (2.1) the form of $\operatorname{adj}(E_P)N_vE_P$ is $q_{N_v} \circ E_P$,
which is
$$p^k\bigl(f(\tilde\xi),\ p\,f'(\tilde\xi),\ p^2C\bigr) \ \text{ for } P = \xi
  \quad (\text{substitute } (x, y) \mapsto (x, \tilde\xi x + py)), \qquad
  p^k\bigl(p^2A,\ pB,\ C\bigr) \ \text{ for } P = \infty.$$
In both cases the coefficients are $p^k$ times $\mathrm{val}_P$, $p\,\mathrm{der}_P$,
$p^2\,\mathrm{thd}_P$. The largest power of $p$ dividing these three numbers is $p^{e_P}$:
$p$ divides all three if and only if $p \mid \mathrm{val}_P$; $p^2$ does if and only if
$p^2 \mid \mathrm{val}_P$ and $p \mid \mathrm{der}_P$; and $p^3$ never does, because $p$
does not divide all of $\mathrm{val}_P$, $\mathrm{der}_P$, $\mathrm{thd}_P$. Hence
$\operatorname{cont}(\operatorname{adj}(E_P)N_vE_P) = k + e_P$.

On the other hand let $u = \nu_P(v)$ and let $e$, $U$ be as in (1.3). Then
$$\operatorname{adj}(E_P)N_vE_P = \operatorname{adj}(g_vE_P)\,\tau\,g_vE_P
  = p^{2e}\operatorname{adj}(U)\,N_u\,U,$$
whose content is $\operatorname{cont}(N_u) + 2e$ by (2.1). Therefore
$h_\tau(u) = k + e_P - 2e - \ell(u) = k + e_P - \ell(v) - 1 = h_\tau(v) + e_P - 1$.
$\square$

#### Step 3. The three local properties

Let $\operatorname{disc}\tau = p^{2w}D$ with $D$ fundamental at $p$ of type $t$. Then
$\tau$ is not scalar, because $D \ne 0$. We prove:

- **(a)** $h_\tau(v) \le w$ for every vertex $v$;
- **(b)** if $h_\tau(v) < w$, exactly one neighbour of $v$ has height $h_\tau(v) + 1$, and
  all the others have height $h_\tau(v) - 1$;
- **(c)** if $h_\tau(v) = w$, exactly $0$, $1$, $2$ neighbours of $v$ have height $w$, for
  $t = \mathsf{V}$, $\mathsf{E}$, $\mathsf{L}$, and all the others have height $w - 1$.

Fix $v$, put $h = h_\tau(v)$, and let $(A, B, C)$, $\Delta = \Delta_v$,
$\mathrm{val}_P$, $\mathrm{der}_P$, $\mathrm{thd}_P$ be as in Step 2. Call a direction
$P$ a *root* if $p \mid \mathrm{val}_P$, and a *double root* if moreover
$p \mid \mathrm{der}_P$. By (2.5) the neighbour $\nu_P(v)$ has height $h - 1$ if $P$ is
not a root, height $h + 1$ if $P$ is a double root with $p^2 \mid \mathrm{val}_P$, and
height $h$ otherwise. By (1.2) it remains to find the roots.

Call $x \in \mathbb{Z}_p$ a *discriminant at $p$* if $p$ is odd, or $p = 2$ and
$x \equiv 0, 1 \pmod 4$.

**(3.1)** The discriminant $b^2 - 4ac$ of a form over $\mathbb{Z}_p$ is a discriminant
at $p$, because a square in $\mathbb{Z}_2$ is $\equiv 0, 1 \pmod 4$. If $x$ is a
discriminant at $p$, so is $p^{2i}x$.

**(3.2)** $D$ is a discriminant at $p$, and $D \ne p^2x$ for every discriminant $x$ at
$p$. For odd $p$ this is $p^2 \nmid D$. For $p = 2$: in the types $\mathsf{V}$,
$\mathsf{L}$, $D$ is odd; in the type $\mathsf{E}$, $D = 4x$ with $x \equiv 2, 3 \pmod 4$.

**(3.3)** If $P$ is a root, then $\mathrm{der}_P^2 \equiv \Delta \pmod p$, by (2.4). So
if $p \mid \Delta$ every root is a double root, and if $p \nmid \Delta$ no root is.

**(3.4)** A double root is the only root. Let $\bar A, \bar B, \bar C$ be the classes
modulo $p$, not all zero. If $\infty$ and $\xi$ are roots and one of them is double, then
$\bar C = 0$, and $\bar B = 0$ (from $\bar B = 0$ or $\bar B + 2\bar C\xi = 0$), and then
$\bar A = \bar f(\xi) = 0$: impossible. If $\xi \ne \xi'$ are roots and $\xi$ is double,
then
$0 = \bar f(\xi') - \bar f(\xi) - (\xi' - \xi)\bar f'(\xi) = \bar C(\xi' - \xi)^2$, so
$\bar C = 0$, then $\bar B = \bar f'(\xi) = 0$ and $\bar A = \bar f(\xi) = 0$:
impossible.

**(3.5)** If $p \mid \Delta$, there is a root. If $p \mid C$, then $\infty$ is a root.
Let $C$ be a unit. For odd $p$ take $\xi = -\bar B/(2\bar C)$: then $p \mid f'(\tilde\xi)$,
and $4C f(\tilde\xi) = f'(\tilde\xi)^2 - \Delta$ by (2.4), so $p \mid f(\tilde\xi)$. For
$p = 2$, $B$ is even because $B^2 = \Delta + 4AC$; if $A$ is even then $0$ is a root, and
if $A$ is odd then $f(1) = A + B + C$ is even and $1$ is a root.

**(3.6)** Let $P$ be a double root. Then $p^2 \mid \mathrm{val}_P$ if and only if
$\Delta = p^2x$ for a discriminant $x$ at $p$.

*Proof.* Write $\mathrm{der}_P = p\beta$. If $\mathrm{val}_P = p^2c$, then
$\Delta = p^2(\beta^2 - 4c\,\mathrm{thd}_P)$ by (2.4), and the second factor is the
discriminant of a form. Conversely let $\Delta = p^2x$. The number $\mathrm{thd}_P$ is a
unit, because $p$ divides $\mathrm{val}_P$ and $\mathrm{der}_P$. For odd $p$, (2.4) gives
$p^2 \mid \mathrm{der}_P^2 - \Delta = 4\,\mathrm{val}_P\,\mathrm{thd}_P$, hence
$p^2 \mid \mathrm{val}_P$. For $p = 2$, (2.4) divided by $4$ is
$\mathrm{val}_P\,\mathrm{thd}_P = \beta^2 - x$. Both $\beta^2$ and $x$ are
$\equiv 0, 1 \pmod 4$, so the left side is $\equiv 0, 1, 3 \pmod 4$; it is even, so it is
divisible by $4$; and $\mathrm{thd}_P$ is odd. $\square$

**Proof of (a).** Suppose $h > w$. By (2.3), with $k = h + \ell(v)$,
$D = p^{2(h - w)}\Delta = p^2 \cdot p^{2(h - w - 1)}\Delta$, and
$p^{2(h - w - 1)}\Delta$ is a discriminant at $p$ by (3.1). This contradicts (3.2).

**Proof of (b).** Let $h < w$. By (2.3), $\Delta = p^{2(w - h)}D = p^2x$ with
$x = p^{2(w - h - 1)}D$, a discriminant at $p$ by (3.1) and (3.2). Since $p \mid \Delta$,
there is a root $P_0$ by (3.5); it is a double root by (3.3) and the only root by (3.4);
and $p^2 \mid \mathrm{val}_{P_0}$ by (3.6). So $\nu_{P_0}(v)$ has height $h + 1$ and every
other neighbour has height $h - 1$.

**Proof of (c).** Let $h = w$; then $\Delta = D$ by (2.3).

*Type $\mathsf{V}$: there is no root.* Let $P$ be a root. For odd $p$, (3.3) makes $D$ a
square modulo $p$. For $p = 2$, $\mathrm{der}_P$ is odd because $D$ is, so
$\mathrm{der}_P^2 \equiv 1 \pmod 8$, and $4\,\mathrm{val}_P\,\mathrm{thd}_P \equiv 0
\pmod 8$; so $D \equiv 1 \pmod 8$ by (2.4), but $D \equiv 5 \pmod 8$. Hence all
neighbours have height $w - 1$.

*Type $\mathsf{E}$: there is exactly one root $P_0$, and $\nu_{P_0}(v)$ has height $w$.*
Here $p \mid D$, so as in (b) there is exactly one root $P_0$, a double root. By (3.6)
and (3.2), $p^2 \nmid \mathrm{val}_{P_0}$. So $e_{P_0} = 1$.

*Type $\mathsf{L}$: there are exactly two roots, and at both the height is $w$.* Here
$p \nmid D$, so no root is double by (3.3), and $e_P = 1$ at every root. It remains to
count the roots.

Let $p$ be odd, and $\bar D = s^2$ with $s \in \mathbb{F}_p^\times$. If
$\bar C \ne 0$, then $\infty$ is not a root, and $\xi$ is a root if and only if
$(2\bar C\xi + \bar B)^2 = 4\bar C\bar f(\xi) + \bar D$ equals $s^2$, that is, if and only
if $\xi = (-\bar B \pm s)/(2\bar C)$: two values, distinct because $s \ne -s$. If
$\bar C = 0$, then $\bar B^2 = \bar D \ne 0$, the point $\infty$ is a root, and
$\bar f(\xi) = \bar A + \bar B\xi$ vanishes exactly at $\xi = -\bar A/\bar B$.

Let $p = 2$, so $D \equiv 1 \pmod 8$. Then $B$ is odd, $B^2 \equiv 1 \pmod 8$, and
$4AC = B^2 - D \equiv 0 \pmod 8$: one of $A$, $C$ is even. The three directions
$\infty$, $0$, $1$ are roots exactly when $C$, $A$, $A + B + C$ are even. If $A$ and $C$
are even, the roots are $\infty$ and $0$; if only $A$ is even, they are $0$ and $1$; if
only $C$ is even, they are $\infty$ and $1$. $\square$

#### Step 4. Optimal embedding is height zero

**(4.1)** Let $g$ be a matrix with $\det g = d \ne 0$, let $\sigma$ be a matrix and
$c \in \mathbb{Z}_p$. Then $\sigma\,g\mathbb{Z}_p^2 \subseteq c\,g\mathbb{Z}_p^2$ if and
only if $cd$ divides every entry of $\operatorname{adj}(g)\sigma g$.

*Proof.* The inclusion says $\sigma g = c\,gM$ for a matrix $M$ over $\mathbb{Z}_p$.
Multiplying on the left by $\operatorname{adj}(g)$ gives
$\operatorname{adj}(g)\sigma g = cd\,M$. Conversely, if
$\operatorname{adj}(g)\sigma g = cd\,M$, multiplying on the left by $g$ gives
$d\,\sigma g = cd\,gM$, and $d$ can be cancelled. $\square$

**(4.2)** For every vertex $v$ of level $n$ and every matrix $\tau$, $p^n$ divides the
two entries of the first row of $N_v$.

*Proof.* The first row of $\operatorname{adj}(g_v)$ is $(0, -p^n)$ for
$v = \mathrm{fin}_n(a)$ and $(p^n, 0)$ for $v = \mathrm{inf}_n(b)$, and
$N_v = \operatorname{adj}(g_v) \cdot (\tau g_v)$. $\square$

**(4.3)** *For a non-scalar $\tau$: $\tau$ is optimally embedded at $v$ if and only if
$h_\tau(v) = 0$.* (A scalar matrix is optimally embedded at no vertex, and has no
height.)

*Proof.* Let $n = \ell(v)$, $g = g_v$, $N = N_v$, so that $L(v) = g\mathbb{Z}_p^2$ and
$\det g = \varepsilon p^n$ with $\varepsilon = \pm 1$, by (1.1). By (4.1) with $c = 1$,
$\tau L(v) \subseteq L(v)$ if and only if $p^n$ divides every entry of $N$; and by (4.1)
with $c = p$ and $\sigma = \tau - s$, $(\tau - s)L(v) \subseteq pL(v)$ if and only if
$p^{n+1}$ divides every entry of
$\operatorname{adj}(g)(\tau - s)g = N - s\varepsilon p^n$. On the other hand
$h_\tau(v) = 0$ means that $N$ is scalar modulo $p^n$ and not modulo $p^{n+1}$.

Let $\tau$ be optimally embedded at $v$. Then $p^n$ divides every entry of $N$, so $N$ is
scalar modulo $p^n$. If it were scalar modulo $p^{n+1}$, then with $N_{00} = p^nc_0$ and
$s = \varepsilon c_0$ the matrix $N - s\varepsilon p^n = N - N_{00}$ would have all its
entries $N_{01}$, $N_{10}$, $N_{11} - N_{00}$ divisible by $p^{n+1}$: a contradiction.

Conversely let $N$ be scalar modulo $p^n$ and not modulo $p^{n+1}$. Then $p^n$ divides
$N_{00}$ and $N_{01}$ by (4.2), and $N_{10}$ and $N_{11} - N_{00}$ because $N$ is scalar
modulo $p^n$. Hence $p^n$ divides every entry of $N$, and $\tau L(v) \subseteq L(v)$. If
$(\tau - s)L(v) \subseteq pL(v)$ for some $s$, then $p^{n+1}$ divides the entries of
$N - s\varepsilon p^n$, in particular $N_{01}$, $N_{10}$, and the difference
$N_{11} - N_{00}$ of its diagonal entries: a contradiction. $\square$

### Theorem 2, conclusion, and Theorem 3

**Potential lemma.** In a tree, a function with the properties (a), (b), (c) of Step 3
has $\{h = w\}$ a locus of type $t$, and $h(v) = w - d(v, \{h = w\})$
(`proofs/infra-tree-potential.md`). With (4.3), Theorem 2 follows, with
$A = \{h_\tau = w\}$.

**Two matrices.** Theorem 3 is proved in Steps 5 and 6. The idea is that the determinant
of the commutator is, up to sign, the resultant of the two forms, and that under
$N_i \mapsto \operatorname{adj}(g)N_ig$ it is multiplied by $\det(g)^4$. Dividing out the
contents of the two forms at a vertex $v$ gives
$$v_p(m) = 2\bigl(h_1(v) + h_2(v)\bigr) + \varepsilon(v), \qquad \varepsilon(v) \ge 0,$$
where $\varepsilon(v)$ is the valuation of the resultant of the two primitive forms at
$v$. With $h_i = w_i - d(\cdot, A_i)$ the left side and the heights are known, so
$\varepsilon(v)$ is known at every vertex; on the other hand $\varepsilon(v)$ is read off
from the common roots modulo $p$ of the two primitive forms, and the roots are the
directions of the neighbours of $v$ in the loci. Each case of the position is obtained by
comparing the two at a suitable vertex: an end of a shortest path between disjoint loci,
or a common vertex.

#### Step 5. The resultant of two forms

For two binary forms $q_1 = (A_1, B_1, C_1)$ and $q_2 = (A_2, B_2, C_2)$ over a commutative
ring put
$$R(q_1, q_2) := (A_1C_2 - A_2C_1)^2 - (A_1B_2 - A_2B_1)(B_1C_2 - B_2C_1).$$
This is the resultant of the two forms, but we use nothing about resultants: only the
following identities, each of which is verified by expanding both sides. Note that
$R(q_2, q_1) = R(q_1, q_2)$.

**(5.1) Commutators.** For two matrices $N_1, N_2$,
$$\det(N_1N_2 - N_2N_1) = -R(q_{N_1}, q_{N_2}).$$
Moreover, for every matrix $g$, the matrices $N_i' = \operatorname{adj}(g)N_ig$ satisfy
$$\det(N_1'N_2' - N_2'N_1') = (\det g)^4\,\det(N_1N_2 - N_2N_1).$$
Indeed $N_1'N_2' = \operatorname{adj}(g)N_1\,(g\operatorname{adj}(g))\,N_2g
= \det g \cdot \operatorname{adj}(g)N_1N_2g$, so that
$N_1'N_2' - N_2'N_1' = \det g \cdot \operatorname{adj}(g)(N_1N_2 - N_2N_1)g$; the
determinant of a $2 \times 2$ matrix is homogeneous of degree $2$, and
$\det\operatorname{adj}(g) = \det g$.

**(5.2) Scaling.** $R(\lambda q_1, \mu q_2) = \lambda^2\mu^2R(q_1, q_2)$ for scalars
$\lambda$, $\mu$.

**(5.3) Moving a direction to the origin.** For a form $q$ over $\mathbb{Z}_p$ and a
direction $P$ let $q^P$ be the form with coefficients
$(\mathrm{val}_P, \mathrm{der}_P, \mathrm{thd}_P)$, computed for $q$ as in Step 2. Then
$$R(q_1^P, q_2^P) = R(q_1, q_2).$$
For $P = \infty$ this says that $R$ does not change when $A_i$ and $C_i$ are exchanged
in both forms. For $P = \xi$ it says that $R$ does not change under the substitution
$(x, y) \mapsto (x, \tilde\xi x + y)$ in both forms. By (2.4), $q^P$ has the same
discriminant as $q$, and $q^P$ is primitive when $q$ is.

**(5.4) Congruences.** Write $q_1(x, y) = A_1x^2 + B_1xy + C_1y^2$. Then
$$R(q_1, q_2) = A_1\,q_1(C_2, -B_2)
  + A_2\bigl(A_2C_1^2 - 2A_1C_1C_2 + B_1^2C_2 - B_1B_2C_1\bigr),$$
$$R(q_1, q_2) = (A_1C_2)^2 + A_2\bigl(A_2C_1^2 - 2A_1C_1C_2 + B_1^2C_2 - B_1B_2C_1\bigr)
  + B_2\,A_1\bigl(B_2C_1 - B_1C_2\bigr).$$
Consequently, for an element $d$ of the ring:

- (i) if $d$ divides $A_1$ and $A_2$, then $d$ divides $R(q_1, q_2)$, because every term
  of the definition contains $A_1$ or $A_2$;
- (ii) if $d$ divides $A_2$, then $R(q_1, q_2) \equiv A_1\,q_1(C_2, -B_2) \pmod d$;
- (iii) if $d$ divides $A_2$ and $B_2$, then $R(q_1, q_2) \equiv (A_1C_2)^2 \pmod d$;
- (iv) if $d$ divides $A_1$, $A_2$, $B_1$ and $B_2$, then $d^2$ divides $R(q_1, q_2)$:
  the first term of the definition is the square of a multiple of $d$, and in the second
  $d^2$ divides $A_1B_2 - A_2B_1$.

**(5.5) Roots.** Let $q_1, q_2$ be primitive forms over $\mathbb{Z}_p$ and $P$ a
direction; roots and double roots are those of Step 3. By (5.3) we may compute
$R(q_1, q_2)$ from $q_1^P$ and $q_2^P$, whose first coefficients are the values of $q_1$
and $q_2$ at $P$ and whose second coefficients are the derivatives.

- (i) *If $P$ is a root of $q_1$ and of $q_2$, then $p \mid R(q_1, q_2)$.* This is (5.4)
  (i) with $d = p$.
- (ii) *If $P$ is a double root of $q_2$ and $p \mid R(q_1, q_2)$, then $P$ is a root of
  $q_1$.* By (5.4) (iii), $R(q_1, q_2) \equiv (\mathrm{val}_P(q_1)\,\mathrm{thd}_P(q_2))^2
  \pmod p$, and $\mathrm{thd}_P(q_2)$ is a unit because $q_2$ is primitive and $p$ divides
  $\mathrm{val}_P(q_2)$ and $\mathrm{der}_P(q_2)$.
- (iii) *If $P$ is a double root of $q_1$ and of $q_2$, then $p^2 \mid R(q_1, q_2)$.*
  This is (5.4) (iv) with $d = p$.
- (iv) *If the discriminant of $q_1$ is fundamental at $p$ of type $\mathsf{V}$ and $q_2$
  has a root, then $p \nmid R(q_1, q_2)$.*

*Proof of (iv).* We first show that a form $q = (a, b, c)$ whose discriminant is
fundamental of type $\mathsf{V}$ takes unit values at all pairs $(x, y)$ of elements of
$\mathbb{Z}_p$ that are not both divisible by $p$. By the proof of (c) in Step 3, which
uses only the discriminant, $q$ has no root: $c$ and all the numbers
$a + b\tilde\xi + c\tilde\xi^2$ are units. If $p \mid x$, then $y$ is a unit and
$q(x, y) \equiv cy^2 \pmod p$. If $x$ is a unit, let $\xi$ be the class of $y/x$ modulo
$p$; then $q(x, y) \equiv x^2(a + b\tilde\xi + c\tilde\xi^2) \pmod p$. In both cases
$q(x, y)$ is a unit.

Now let $P$ be a root of $q_2$. By (5.4) (ii), applied to $q_1^P$ and $q_2^P$,
$$R(q_1, q_2) \equiv \mathrm{val}_P(q_1) \cdot
  q_1^P\bigl(\mathrm{thd}_P(q_2), -\mathrm{der}_P(q_2)\bigr) \pmod p.$$
The first factor is a unit because $q_1$ has no root. The form $q_1^P$ has the
discriminant of $q_1$, and $\mathrm{thd}_P(q_2)$, $\mathrm{der}_P(q_2)$ are not both
divisible by $p$, because $q_2$ is primitive and $p \mid \mathrm{val}_P(q_2)$. So the
second factor is a unit as well. $\square$

**(5.6) The key identity.** *Let $\tau_1, \tau_2$ be non-scalar matrices and
$m = \det(\tau_1\tau_2 - \tau_2\tau_1)$. At a vertex $v$ let $k_i$ be the content of
$N_{i,v} = \operatorname{adj}(g_v)\tau_ig_v$ and $Q_i$ the primitive form of $\tau_i$ at
$v$. Then*
$$m \cdot p^{4\ell(v)} = -\,p^{2(k_1 + k_2)}\,R(Q_1, Q_2).$$
*If $m \ne 0$, then $R(Q_1, Q_2) \ne 0$, and with
$\varepsilon(v) := v_p\bigl(R(Q_1, Q_2)\bigr)$*
$$v_p(m) = 2\bigl(h_{\tau_1}(v) + h_{\tau_2}(v)\bigr) + \varepsilon(v).$$
*In particular, for every $j \ge 0$: $p^j \mid R(Q_1, Q_2)$ if and only if
$2\bigl(h_{\tau_1}(v) + h_{\tau_2}(v)\bigr) + j \le v_p(m)$.*

*Proof.* By (5.1) with $g = g_v$, and $(\det g_v)^2 = p^{2\ell(v)}$ from (1.1), the
determinant of $N_{1,v}N_{2,v} - N_{2,v}N_{1,v}$ is $p^{4\ell(v)}m$. By (5.1) again it is
$-R(p^{k_1}Q_1, p^{k_2}Q_2)$, which is $-p^{2k_1 + 2k_2}R(Q_1, Q_2)$ by (5.2). Taking
valuations gives $v_p(m) + 4\ell(v) = 2(k_1 + k_2) + \varepsilon(v)$, and
$h_{\tau_i}(v) = k_i - \ell(v)$. $\square$

#### Step 6. The position of the two loci

Let $\operatorname{disc}\tau_i = p^{2w_i}D_i$ with $D_i$ fundamental at $p$ of type $t_i$,
for $i = 1, 2$, and $m = \det(\tau_1\tau_2 - \tau_2\tau_1) \ne 0$. Write
$h_i = h_{\tau_i}$, $A_i = \{v : h_i(v) = w_i\}$, $\mu = v_p(m)$ and
$n = \mu - 2(w_1 + w_2)$. By Theorem 2, $A_i$ is a locus of type $t_i$, so it is nonempty
and convex (`proofs/thm-tree-count.md`, (L2)), and $h_i(v) = w_i - d(v, A_i)$ for every
vertex $v$. With (5.6) this gives, at every vertex $v$,
$$\varepsilon(v) = n + 2\,d(v, A_1) + 2\,d(v, A_2). \tag{6.1}$$
The hypotheses are symmetric in the two matrices: $\det(\tau_2\tau_1 - \tau_1\tau_2) = m$.

**(6.2) The neighbours of a vertex of the locus.** *Let $v \in A_i$ and let $Q_i$ be the
primitive form of $\tau_i$ at $v$. Then the discriminant of $Q_i$ is $D_i$, and for every
direction $P$ the neighbour $\nu_P(v)$ lies in $A_i$ if and only if $P$ is a root of
$Q_i$.* This is contained in the proof of (c) in Step 3: there $\Delta = D_i$, and
$e_P = 1$ at every root, while $e_P = 0$ at the other directions.

**(6.3) Disjoint loci.** *If $A_1 \cap A_2 = \emptyset$, then $\mu$ is even,
$\mu < 2(w_1 + w_2)$, and the least distance between a point of $A_1$ and a point of
$A_2$ is $w_1 + w_2 - \mu/2$.*

*Proof.* Choose $a_1 \in A_1$ and $a_2 \in A_2$ at the least possible distance
$\beta = d(a_1, a_2)$; then $\beta \ge 1$. We evaluate (6.1) at $a_1$, and for this we
look at the neighbour $u$ of $a_1$ towards $a_2$; let $u = \nu_P(a_1)$, and let $Q_1$,
$Q_2$ be the primitive forms of $\tau_1$, $\tau_2$ at $a_1$.

By the choice of the pair, $d(a_1, A_2) = \beta$. Moreover $d(u, A_2) = \beta - 1$: it is
at most $d(u, a_2) = \beta - 1$, and $\beta \le d(a_1, b) \le 1 + d(u, b)$ for every
$b \in A_2$. Hence $h_2(u) = h_2(a_1) + 1$, and by the step formula (2.5) this happens
only if $e_P = 2$ for $\tau_2$: the direction $P$ is a double root of $Q_2$.

The vertex $u$ is not in $A_1$, because $d(u, a_2) < \beta$. By (6.2), $P$ is not a root
of $Q_1$. So $p \nmid R(Q_1, Q_2)$ by (5.5) (ii), that is, $\varepsilon(a_1) = 0$. Now
(6.1) at $a_1$ reads $0 = n + 2\beta$, so $\mu = 2(w_1 + w_2) - 2\beta$. $\square$

**(6.4) A common vertex.** *If $v \in A_1 \cap A_2$, then $\mu \ge 2(w_1 + w_2)$. If
moreover $\mu = 2(w_1 + w_2)$, then $A_1 \cap A_2 = \{v\}$.*

*Proof.* By (6.1), $n = \varepsilon(v) \ge 0$. Suppose there is a second common vertex
$v' \ne v$, and let $u = \nu_P(v)$ be the neighbour of $v$ towards $v'$. It lies in $A_1$
and in $A_2$, because both sets are convex. By (6.2), $P$ is a root of both primitive
forms at $v$, and $p$ divides their resultant by (5.5) (i). So $n = \varepsilon(v) \ge 1$.
$\square$

**(6.5) The case $n > 0$.** Let $\mu > 2(w_1 + w_2)$. By (6.3) there is a common vertex
$v$. Let $Q_1, Q_2$ be the primitive forms at $v$; their discriminants are $D_1$, $D_2$
by (6.2), and $p \mid R(Q_1, Q_2)$ because $\varepsilon(v) = n \ge 1$.

*A locus of type $\mathsf{V}$.* Let $t_1 = \mathsf{V}$. By (5.5) (iv), $Q_2$ has no root.
By (c) of Step 3 the number of roots of $Q_2$ is $0$, $1$, $2$ for
$t_2 = \mathsf{V}, \mathsf{E}, \mathsf{L}$; so $t_2 = \mathsf{V}$, and then
$A_1 = \{v\} = A_2$. By symmetry the same holds when $t_2 = \mathsf{V}$. So the pairs of
types $\mathsf{V}/\mathsf{E}$, $\mathsf{V}/\mathsf{L}$, $\mathsf{E}/\mathsf{V}$,
$\mathsf{L}/\mathsf{V}$ do not occur with $n > 0$.

*A locus of type $\mathsf{E}$ lies in the other locus.* Let $t_1 = \mathsf{E}$. Since
$p \mid D_1$, the form $Q_1$ has a root $P_1$, and it is a double root, by (3.5) and
(3.3). By (5.5) (ii), with the roles of the two forms exchanged, $P_1$ is a root of
$Q_2$. By (6.2) the vertex $u = \nu_{P_1}(v)$ lies in $A_1$ and in $A_2$. Now $A_1$ is the
set of the two ends of an edge and contains the two distinct vertices $v$, $u$; so
$A_1 = \{v, u\} \subseteq A_2$.

This is the claim for $\mathsf{E}/\mathsf{L}$, and by symmetry for
$\mathsf{L}/\mathsf{E}$. For $\mathsf{E}/\mathsf{E}$ both inclusions hold, so $A_1 = A_2$.
Moreover $P_1$ is then a root of $Q_2$, hence a double root because $p \mid D_2$; by
(5.5) (iii), $p^2 \mid R(Q_1, Q_2)$, that is, $n = \varepsilon(v) \ge 2$.

*Two lines.* For $t_1 = t_2 = \mathsf{L}$ the intersection $A_1 \cap A_2$ has exactly
$n + 1$ points. This needs more than the roots at one vertex and is proved separately,
in the section *Two lines* below.

**Conclusion.** We check the position prescribed by $\mu$
(`proofs/thm-tree-count.md`, *Position*). If $n < 0$, the loci are disjoint by (6.4), and
(6.3) gives the rest. If $n = 0$, the loci have a common vertex by (6.3), and exactly one
by (6.4). If $n > 0$, the claim is (6.5). This proves the first assertion of Theorem 3,
and the count follows from Theorem 1, whose hypotheses are Theorem 2 and the position.
$\square$

### Two lines

This section proves the case of Theorem 3 in which both loci are lines and meet.

> **Proposition (two lines).** Let $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ have
> discriminants $p^{2w_i}D_i$ with $D_i$ fundamental at $p$ of type $\mathsf{L}$, let
> $m = \det(\tau_1\tau_2 - \tau_2\tau_1) \ne 0$, and let
> $A_i = \{v : h_{\tau_i}(v) = w_i\}$ be the two lines of Theorem 2. If $A_1$ and $A_2$
> have a common vertex, then $v_p(m) \ge 2(w_1 + w_2)$ and
> $$\#(A_1 \cap A_2) = v_p(m) - 2(w_1 + w_2) + 1.$$

The idea is to choose, at a common vertex, a basis $(b_1, b_2)$ in which $\tau_1$ is
diagonal. The lattices spanned by $(p^jb_1, b_2)$ and by $(b_1, p^jb_2)$, $j \ge 0$, are
then the vertices of the line $A_1$, in order, and the height of $\tau_2$ at each of them
is read off from the form of $\tau_2$ in the basis $(b_1, b_2)$.

Throughout, $S = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and
$\Delta_j = \begin{pmatrix} p^j & 0 \\ 0 & 1 \end{pmatrix}$ for $j \ge 0$, so that
$\Delta_1 = E_\infty$ and $\Delta_{j+1} = \Delta_jE_\infty$.

**Bases at a vertex.** A matrix $G$ is a *basis at* the vertex $u$, *of exponent* $n$, if
$G = p^e g_u U$ with $e \ge 0$, $U$ unimodular and $n = \ell(u) + 2e$. Its columns are
then a basis of the lattice $p^eL(u)$, and $n = v_p(\det G)$. The matrix $g_u$ is a basis
at $u$ of exponent $\ell(u)$. Steps 1 and 2 give three facts.

- **(7.1)** If $G$ is a basis at $u$ of exponent $n$ and $k$ is unimodular, then $Gk$ is
  a basis at $u$ of exponent $n$.
- **(7.2)** If $G$ is a basis at $u$ of exponent $n$, then $GE_\infty$ is a basis, of
  exponent $n + 1$, at a neighbour of $u$. This is (1.4).
- **(7.3)** If $G$ is a basis at $u$ of exponent $n$ and $\tau$ is not scalar, then
  $h_\tau(u) = \operatorname{cont}(\operatorname{adj}(G)\tau G) - n$. This is (2.2).

**(7.4) Rays.** Let $G$ be a basis at $u$ of exponent $n$. By (7.2) and induction there
are vertices $r_0 = u, r_1, r_2, \dots$ such that $G\Delta_j$ is a basis at $r_j$ of
exponent $n + j$ and $r_j$, $r_{j+1}$ are adjacent, for every $j \ge 0$. Let $\tau$ be a
non-scalar matrix and let $p^c(A, B, C)$ be the form of $\operatorname{adj}(G)\tau G$,
with $(A, B, C)$ primitive. By (2.1) the form of
$\operatorname{adj}(G\Delta_j)\tau G\Delta_j =
\operatorname{adj}(\Delta_j)\bigl(\operatorname{adj}(G)\tau G\bigr)\Delta_j$ is
$$p^c\,(p^{2j}A,\ p^jB,\ C), \tag{7.5}$$
so by (7.3) the height $h_\tau(r_j)$ is $c - n - j$ plus the largest $i$ such that $p^i$
divides $p^{2j}A$, $p^jB$ and $C$. We use this in three cases.

- *$p \nmid B^2 - 4AC$, and $i \le j$ is such that $p^i \mid C$ and either $i = j$ or
  $p^{i+1} \nmid C$.* Then $h_\tau(r_j) = c - n - (j - i)$. Indeed $p^i$ divides the three
  coefficients. If $p^{i+1}$ divided them, then $i = j$, so $p \mid B$, and $p \mid C$:
  then $p \mid B^2 - 4AC$.
- *$A = B = 0$.* Then $C$ is a unit and $h_\tau(r_j) = c - n - j$.
- *$B = C = 0$.* Then $A$ is a unit and $h_\tau(r_j) = c - n + j$.

**(7.6) Exchanging the basis vectors.** By (2.1) the form of
$\operatorname{adj}(S)NS$ is $q_N(y, x)$: if the form of $N$ is $p^c(A, B, C)$, that of
$\operatorname{adj}(S)NS$ is $p^c(C, B, A)$.

**(7.7) Diagonalization.** *Let $N$ be a matrix with primitive form $(A, B, C)$ and
content $c$, and suppose that $B^2 - 4AC$ is fundamental at $p$ of type $\mathsf{L}$.
Then there is a unimodular matrix $\kappa$ such that the form of
$\operatorname{adj}(\kappa)N\kappa$ is $p^c(0, \beta, 0)$, with $\beta$ a unit.*

*Proof.* Let $Q(x, y) = Ax^2 + Bxy + Cy^2$. For a direction $P$ and $t \in \mathbb{Z}_p$
let $z_P(t)$ be the vector $(1, \tilde\xi + t)$ if $P = \xi$, and $(t, 1)$ if
$P = \infty$. In both cases
$$Q(z_P(t)) = \mathrm{val}_P + \mathrm{der}_P\,t + \mathrm{thd}_P\,t^2.$$
By the proof of (c) in Step 3 the form has exactly two roots $P_1 \ne P_2$ modulo $p$,
and $p \nmid \mathrm{der}_{P_i}$ by (3.3). So the polynomial
$\mathrm{val}_{P_i} + \mathrm{der}_{P_i}T + \mathrm{thd}_{P_i}T^2$ has a value divisible
by $p$ and a unit derivative at $T = 0$. By Hensel's lemma it has a root
$t_i \in p\mathbb{Z}_p$. Put $z_i = z_{P_i}(t_i)$, so that $Q(z_1) = Q(z_2) = 0$, and let
$\kappa$ be the matrix with columns $z_1$, $z_2$. Modulo $p$ its determinant is
$\xi_2 - \xi_1$ if $P_1 = \xi_1$ and $P_2 = \xi_2$, it is $1$ if $P_1 = \xi_1$ and
$P_2 = \infty$, and $-1$ if $P_1 = \infty$ and $P_2 = \xi_2$. So $\kappa$ is unimodular.
By (2.1) the form of $\operatorname{adj}(\kappa)N\kappa$ is
$p^c\bigl(Q(z_1), \beta, Q(z_2)\bigr) = p^c(0, \beta, 0)$ for some $\beta$, and this
matrix is scalar modulo $p^c$ and not modulo $p^{c+1}$, like $N$. Hence $p \nmid \beta$.
$\square$

**(7.8) The commutator.** For matrices $g$, $\tau_1$, $\tau_2$ put
$M_i = \operatorname{adj}(g)\tau_ig$. Since $g\operatorname{adj}(g) = \det g$, as in (5.1),
$$M_1M_2 - M_2M_1 = \det g \cdot \operatorname{adj}(g)(\tau_1\tau_2 - \tau_2\tau_1)g,
  \qquad \det(M_1M_2 - M_2M_1) = (\det g)^4\det(\tau_1\tau_2 - \tau_2\tau_1).$$
If moreover $M_1$ is diagonal, with diagonal entries $a$ and $d$, then $M_1M_2 - M_2M_1$
has diagonal $0$ and the entries $(a - d)(M_2)_{01}$ and $(d - a)(M_2)_{10}$ off the
diagonal, so
$$\det(M_1M_2 - M_2M_1) = (d - a)^2\,(M_2)_{01}\,(M_2)_{10}.$$

**Proof of the proposition.** Let $v$ be a common vertex, of level $n$, and let
$N_i = \operatorname{adj}(g_v)\tau_ig_v$. Its content is $c_i = n + w_i$, because
$h_{\tau_i}(v) = w_i$, and its primitive form has discriminant $D_i$ by (2.3).

*The basis.* Let $\kappa$ be the matrix of (7.7) for $N_1$, and put $G = g_v\kappa$, a
basis at $v$ of exponent $n$ by (7.1). Let $M_i = \operatorname{adj}(G)\tau_iG =
\operatorname{adj}(\kappa)N_i\kappa$. The form of $M_1$ is $p^{c_1}(0, \beta, 0)$ with
$\beta$ a unit. By (2.1) the matrix $M_2$ has content $c_2$, like $N_2$; let
$p^{c_2}(A, B, C)$ be its form, with $(A, B, C)$ primitive. By (2.1),
$p^{2c_2}(B^2 - 4AC) = \operatorname{disc}M_2 = (\det\kappa)^2\operatorname{disc}N_2
= (\det\kappa)^2p^{2c_2}D_2$, so $B^2 - 4AC = (\det\kappa)^2D_2$ is a unit.

*The valuation of $m$.* By (7.8) with $g = G$, where $M_1$ is diagonal with
$d - a = p^{c_1}\beta$, and $(M_2)_{10} = p^{c_2}A$, $(M_2)_{01} = -p^{c_2}C$:
$$(\det G)^4\,m = -p^{2c_1 + 2c_2}\,\beta^2AC.$$
Here $(\det G)^2 = p^{2n}(\det\kappa)^2$ and $c_i = n + w_i$, so
$$(\det\kappa)^4\,m = -p^{2(w_1 + w_2)}\,\beta^2AC.$$
Since $m \ne 0$, both $A$ and $C$ are non-zero, and since $\det\kappa$ and $\beta$ are
units,
$$v_p(m) = 2(w_1 + w_2) + v_p(A) + v_p(C). \tag{7.9}$$

*The line.* The matrix $GS$ is a basis at $v$ of exponent $n$, by (7.1). Let $r_j$,
$j \ge 0$, be a ray as in (7.4) for $G$, and $r'_j$ one for $GS$, and put $z_j = r_j$ and
$z_{-j} = r'_j$ for $j \ge 0$; this is consistent because $r_0 = r'_0 = v$. Consecutive
terms of the sequence $(z_j)_{j \in \mathbb{Z}}$ are adjacent.

*The heights of $\tau_1$.* The form of $\operatorname{adj}(G)\tau_1G$ is
$p^{c_1}(0, \beta, 0)$, and so is the form of $\operatorname{adj}(GS)\tau_1GS$, by (7.6).
Its discriminant $\beta^2$ is a unit, so the first case of (7.4), with $i = j$, gives
$h_{\tau_1}(z_j) = c_1 - n = w_1$ for every $j \in \mathbb{Z}$. Hence every $z_j$ lies
on $A_1$.

*The $z_j$ are distinct.* Let $\sigma = G\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}
\operatorname{adj}(G)$. Then
$\operatorname{adj}(G)\sigma G = (\det G)^2\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$
has the form $p^{2n}(0, 0, -(\det\kappa)^2)$; in particular $\sigma$ is not scalar. By
(7.6) the form of $\operatorname{adj}(GS)\sigma GS$ is $p^{2n}(-(\det\kappa)^2, 0, 0)$.
The second and third cases of (7.4) give $h_\sigma(z_j) = n - j$ and
$h_\sigma(z_{-j}) = n + j$ for $j \ge 0$. So $h_\sigma(z_j) = n - j$ for every
$j \in \mathbb{Z}$, and the $z_j$ are pairwise distinct.

*The line is $A_1$.* The sequence $(z_j)$ is injective, its consecutive terms are
adjacent, and it lies on $A_1$, which is a line by Theorem 2. A bi-infinite path inside a
line is the whole line (`proofs/infra-tree-potential.md`, (2)). So
$A_1 = \{z_j : j \in \mathbb{Z}\}$.

*The heights of $\tau_2$.* Let $j \ge 0$ and $i = \min(j, v_p(C))$. Then $p^i \mid C$,
and $i = j$ or $p^{i+1} \nmid C$. By the first case of (7.4),
$h_{\tau_2}(z_j) = c_2 - n - (j - i) = w_2 - (j - i)$. So $z_j \in A_2$ if and only if
$j \le v_p(C)$. The form of $\operatorname{adj}(GS)\tau_2GS$ is $p^{c_2}(C, B, A)$ by
(7.6), with the same discriminant, so in the same way $z_{-j} \in A_2$ if and only if
$j \le v_p(A)$.

*Conclusion.* $A_1 \cap A_2 = \{z_j : -v_p(A) \le j \le v_p(C)\}$. The $z_j$ are
distinct, so this set has $v_p(A) + v_p(C) + 1$ elements, and by (7.9) this number is
$v_p(m) - 2(w_1 + w_2) + 1$. The inequality $v_p(m) \ge 2(w_1 + w_2)$ is (7.9) as well.
$\square$

### In terms of $(d_1, d_2, x)$

Theorem 3 reads the count off the determinant of the commutator. In
`proofs/q-3-0-1.md` a pair of embeddings is described by three numbers instead: the two
discriminants $d_1$, $d_2$ and an integer $x$, from which $m = (d_1d_2 - x^2)/4$ is
formed. This section defines $x$ for a pair of matrices, shows that $m$ is then the
determinant of the commutator, and restates the count for integers.

> **Corollary (integer invariants).** Let $d_1, d_2, x, m$ be integers with
> $4m = d_1d_2 - x^2$ and $m \ne 0$. For $i = 1, 2$ let $d_i = p^{2w_i}D_i$ with
> $w_i \ge 0$ and $D_i$ an integer of type $t_i$ at $p$, in the following sense. For odd
> $p$: $\bigl(\frac{D_i}{p}\bigr) = -1$ for $t_i = \mathsf{V}$;
> $\bigl(\frac{D_i}{p}\bigr) = 1$ for $t_i = \mathsf{L}$; $p \mid D_i$ and
> $p^2 \nmid D_i$ for $t_i = \mathsf{E}$. For $p = 2$: $D_i \equiv 5 \pmod 8$;
> $D_i \equiv 1 \pmod 8$; $D_i \equiv 8$ or $12 \pmod{16}$. Let
> $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ be any two matrices with
> $\operatorname{disc}\tau_i = d_i$ and
> $2\operatorname{tr}(\tau_1\tau_2) - \operatorname{tr}\tau_1\operatorname{tr}\tau_2 = x$.
> Then
> $$\#\{v : \tau_1 \text{ and } \tau_2 \text{ are optimally embedded at } v\}
>   = N_p(t_1, w_1;\, t_2, w_2;\, v_p(m)),$$
> where $v_p(m)$ is the exponent of $p$ in the integer $m$.

**The invariant.** For two $2 \times 2$ matrices $\tau_1, \tau_2$ over a commutative ring
put
$$x(\tau_1, \tau_2) := 2\operatorname{tr}(\tau_1\tau_2)
  - \operatorname{tr}\tau_1\operatorname{tr}\tau_2.$$
It is symmetric in the two matrices, because
$\operatorname{tr}(\tau_1\tau_2) = \operatorname{tr}(\tau_2\tau_1)$.

**(8.1)** *Let $e_i = 2\tau_i - \operatorname{tr}\tau_i$. Then
$e_i^2 = \operatorname{disc}\tau_i$ and $e_1e_2 + e_2e_1 = 2x(\tau_1, \tau_2)$.* So
$x(\tau_1, \tau_2)$ is the number $x$ attached to a pair of embeddings in
`proofs/q-3-0-1.md`.

*Proof.* Let $s_i = \operatorname{tr}\tau_i$. By the Cayley–Hamilton theorem
$\tau_i^2 = s_i\tau_i - \det\tau_i$, so
$e_i^2 = 4\tau_i^2 - 4s_i\tau_i + s_i^2 = s_i^2 - 4\det\tau_i$. For the second identity,
two matrices of trace zero $a = \begin{pmatrix} u & v \\ w & -u \end{pmatrix}$ and
$b = \begin{pmatrix} u' & v' \\ w' & -u' \end{pmatrix}$ satisfy
$ab + ba = 2uu' + vw' + wv' = \operatorname{tr}(ab)$, by a direct computation. The
matrices $e_1$ and $e_2$ have trace zero, and
$e_1e_2 = 4\tau_1\tau_2 - 2s_2\tau_1 - 2s_1\tau_2 + s_1s_2$. Hence
$$e_1e_2 + e_2e_1 = \operatorname{tr}(e_1e_2)
  = 4\operatorname{tr}(\tau_1\tau_2) - 2s_1s_2 = 2x(\tau_1, \tau_2). \qquad \square$$

**(8.2) The commutator.** *For two $2 \times 2$ matrices over a commutative ring,*
$$4\det(\tau_1\tau_2 - \tau_2\tau_1)
  = \operatorname{disc}\tau_1\,\operatorname{disc}\tau_2 - x(\tau_1, \tau_2)^2.$$

*Proof.* Let $q_i = (A_i, B_i, C_i)$ be the form of $\tau_i$ (Step 2). Its discriminant
$B_i^2 - 4A_iC_i$ is $\operatorname{disc}\tau_i$, and writing out the traces gives
$$x(\tau_1, \tau_2) = B_1B_2 - 2A_1C_2 - 2A_2C_1.$$
By (5.1) the left side of the claim is $-4R(q_1, q_2)$. So the claim is the identity
$$-4R(q_1, q_2) = (B_1^2 - 4A_1C_1)(B_2^2 - 4A_2C_2) - (B_1B_2 - 2A_1C_2 - 2A_2C_1)^2,$$
which is verified by expanding both sides. $\square$

**(8.3) Integers in $\mathbb{Z}_p$.** *Let $a$ be an integer and $n \ge 0$. Then $p^n$
divides $a$ in $\mathbb{Z}_p$ if and only if $p^n$ divides $a$ in $\mathbb{Z}$. If
$a \ne 0$, the valuation of $a$ in $\mathbb{Z}_p$ is the exponent of $p$ in $a$.*

Indeed, if $a \ne 0$ and $p^k$ is the exact power of $p$ dividing $a$, then
$|a|_p = p^{-k}$; and $p^n$ divides an element $z$ of $\mathbb{Z}_p$ exactly when
$|z|_p \le p^{-n}$.

**(8.4) Types of integers.** *Let $D$ be an integer. Then $D$ is fundamental at $p$ of
type $\mathsf{V}$, $\mathsf{L}$, $\mathsf{E}$, as an element of $\mathbb{Z}_p$, if and
only if it is of that type at $p$ in the sense of the corollary.*

*Proof.* For $p = 2$ the definition asks that $2^3$ divide $D - 5$, resp. $D - 1$, or
that $2^4$ divide $D - 8$ or $D - 12$, in $\mathbb{Z}_2$. By (8.3) these are the same
divisibilities in $\mathbb{Z}$. Let $p$ be odd. The type $\mathsf{E}$ is $p \mid D$ and
$p^2 \nmid D$ in $\mathbb{Z}_p$, which is the same in $\mathbb{Z}$ by (8.3). For the other
two types, the reduction $\mathbb{Z}_p \to \mathbb{F}_p$ maps $D$ to its class $\bar D$
modulo $p$, and $D$ is a unit of $\mathbb{Z}_p$ exactly when $\bar D \ne 0$. By the
definition of the Legendre symbol, $\bigl(\frac{D}{p}\bigr) = 1$ means that $\bar D$ is a
non-zero square, and $\bigl(\frac{D}{p}\bigr) = -1$ that $\bar D$ is not a square; in the
second case $\bar D \ne 0$, because $0$ is a square. These are the conditions that define
the types $\mathsf{L}$ and $\mathsf{V}$. $\square$

**(8.5) The symbol.** Let $\chi_p(D)$ be the symbol of `proofs/notation.md`, (N11): the
Legendre symbol for odd $p$, and for $p = 2$ the number $1$, $-1$, $0$ according as
$D \equiv 1 \pmod 8$, $D \equiv 5 \pmod 8$, or neither. By (8.4) an integer $D$ is of
type $\mathsf{V}$ at $p$ if and only if $\chi_p(D) = -1$, and of type $\mathsf{L}$ if and
only if $\chi_p(D) = 1$. If $D$ is of type $\mathsf{E}$, then $\chi_p(D) = 0$: for odd
$p$ because $p \mid D$, and for $p = 2$ because $D$ is even. So an integer $D$ that has a
type at $p$ is of type $\mathsf{E}$ if and only if $\chi_p(D) = 0$: its type is read off
the symbol.

A fundamental discriminant $D$ has a type at every prime $p$. For odd $p$: if $p \nmid D$
the Legendre symbol is $\pm 1$, and if $p \mid D$ then $p^2 \nmid D$, because $D$ or
$D/4$ is squarefree. For $p = 2$: either $D \equiv 1 \pmod 4$, so that $D \equiv 1$ or
$5 \pmod 8$; or $D = 4k$ with $k \equiv 2, 3 \pmod 4$, so that $D \equiv 8$ or
$12 \pmod{16}$.

*Proof of the corollary.* By (8.2), in $\mathbb{Z}_p$,
$$4\det(\tau_1\tau_2 - \tau_2\tau_1) = d_1d_2 - x^2 = 4m.$$
The ring $\mathbb{Z}_p$ is an integral domain of characteristic zero, so the factor $4$
can be cancelled, also when $p = 2$: $\det(\tau_1\tau_2 - \tau_2\tau_1) = m$. This is
not zero, because $m \ne 0$, and its valuation is the exponent of $p$ in $m$ by (8.3).
The discriminant of $\tau_i$ is $p^{2w_i}D_i$, and $D_i$ is fundamental at $p$ of type
$t_i$ by (8.4). The count is now Theorem 3. $\square$

## Evidence

`scripts/audit_tree_dictionary.py` checks the conclusion of Theorem 3, with the height
defined as above, for random pairs of integer matrices: 3987 pairs with
$p \in \{2, 3, 5, 7\}$, every pair of types and every position that occurs, no mismatch.

Five instances of Theorem 3 are proved in Lean (the theorems
`QuadraticOrder.ncard_setOf_isOptimalAt_*` of
`singular_moduli/QuadraticOrder/Extensions/LatticeTree/Examples.lean`); they show that its
hypotheses are satisfiable for each of the three types, for $p$ odd and for $p = 2$. Write
$J_c = \begin{pmatrix} 0 & -c \\ 1 & 0 \end{pmatrix}$, of discriminant $-4c$, and
$w = (w_1, w_2)$. For $p = 3$: the pair $(J_1, J_2)$ ($\mathsf{V}/\mathsf{L}$,
$w = (0, 0)$, $m = -1$) has count $1$; the pair $(J_9, J_2)$
($\operatorname{disc}J_9 = 3^2 \cdot (-4)$, $\mathsf{V}/\mathsf{L}$, $w = (1, 0)$,
$m = -49$) has count $1$; and the pair $\begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$,
$\begin{pmatrix} 0 & 3 \\ 3 & 1 \end{pmatrix}$ (discriminants $1$ and $37$,
$\mathsf{L}/\mathsf{L}$, $w = (0, 0)$, $m = 9$) has count $3$. For $p = 2$: the pair
$(J_1, J_2)$ ($\mathsf{E}/\mathsf{E}$, $w = (0, 0)$, $m = -1$) has count $1$; and the pair
$J_1$, $\begin{pmatrix} 1 & -2 \\ 1 & 0 \end{pmatrix}$ (discriminants $-4$ and $-7$,
$\mathsf{E}/\mathsf{L}$, $w = (0, 0)$, $m = -2$) has count $2$. The enumeration of the
script, applied to these five pairs, returns the same five counts.

## Lean correspondence

| Statement | Lean |
|---|---|
| optimal embedding | `QuadraticOrder.IsOptimalAt` |
| discriminant, type | `QuadraticOrder.matrixDisc`, `QuadraticOrder.IsFundamentalAt` |
| hypothesis of Theorem 1 for one matrix | `QuadraticOrder.HasLocus` |
| Theorem 1 | `QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor_of_inPosition` |
| Theorems 2 and 3, packaged as one `Prop` (internal; cite the row *Theorem 3*) | `QuadraticOrder.TreeDictionary`, proved by `QuadraticOrder.treeDictionary` |
| the count, given that `Prop` (internal) | `QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor_of_treeDictionary` |
| (1.1) basis, determinant | `QuadraticOrder.LatticeVertex.basis`, `QuadraticOrder.LatticeVertex.mem_lattice_iff`, `QuadraticOrder.LatticeVertex.det_basis_fin`, `QuadraticOrder.LatticeVertex.det_basis_inf`, `QuadraticOrder.LatticeVertex.exists_det_basis`, `QuadraticOrder.LatticeVertex.det_basis_sq` |
| directions, $E_P$, $\nu_P(v)$ | `Option (ZMod p)` (`none` is $\infty$), `QuadraticOrder.dirMatrix`, `QuadraticOrder.LatticeVertex.child`, `QuadraticOrder.LatticeVertex.nbr` |
| (1.2) | `QuadraticOrder.LatticeVertex.adj_nbr`, `QuadraticOrder.LatticeVertex.nbr_injective`, `QuadraticOrder.LatticeVertex.range_nbr`, `QuadraticOrder.LatticeVertex.adj_iff_exists_nbr` |
| (1.3) | `QuadraticOrder.LatticeVertex.basis_child`, `QuadraticOrder.LatticeVertex.basis_mul_dirMatrix` |
| (1.4) | `QuadraticOrder.exists_dirMatrix_mul_eq`, `QuadraticOrder.LatticeVertex.exists_nbr_basis_eq` |
| scalar modulo $p^k$, content, $N_v$, height | `QuadraticOrder.IsScalarMod`, `QuadraticOrder.content`, `QuadraticOrder.content_eq_of`, `QuadraticOrder.isScalarMod_content`, `QuadraticOrder.localMatrix`, `QuadraticOrder.height` |
| (2.1) | `QuadraticOrder.conj_apply_one_zero`, `QuadraticOrder.conj_apply_diag`, `QuadraticOrder.conj_apply_zero_one`, `QuadraticOrder.IsScalarMod.conj`, `QuadraticOrder.isScalarMod_conj_iff`, `QuadraticOrder.isScalarMod_pow_smul`, `QuadraticOrder.isScalarMod_smul_conj_iff`, `QuadraticOrder.matrixDisc_conj` |
| non-scalar matrices; $N_v$ is not scalar | `QuadraticOrder.eq_zero_of_forall_pow_dvd`, `QuadraticOrder.exists_not_isScalarMod_of_ne_smul_one`, `QuadraticOrder.exists_not_isScalarMod_of_matrixDisc_ne_zero`, `QuadraticOrder.exists_not_isScalarMod_localMatrix` |
| (2.2) | `QuadraticOrder.height_eq_of_basis` |
| primitive form, (2.3) | `QuadraticOrder.HasForm`, `QuadraticOrder.exists_hasForm`, `QuadraticOrder.exists_hasForm_localMatrix`, `QuadraticOrder.HasForm.content_eq`, `QuadraticOrder.HasForm.height_eq`, `QuadraticOrder.matrixDisc_localMatrix`, `QuadraticOrder.HasForm.disc_localMatrix` |
| $\mathrm{val}_P$, $\mathrm{der}_P$, $\mathrm{thd}_P$, (2.4) | `QuadraticOrder.dirVal`, `QuadraticOrder.dirDer`, `QuadraticOrder.dirThd`, `QuadraticOrder.dirDer_sq_sub`, `QuadraticOrder.dvd_of_dvd_dir` |
| (2.5) | `QuadraticOrder.HasForm.isScalarMod_conj_dirMatrix`, `QuadraticOrder.conj_dirMatrix_localMatrix`, `QuadraticOrder.height_nbr_eq`, `QuadraticOrder.height_nbr_of_not_dvd`, `QuadraticOrder.height_nbr_of_dvd`, `QuadraticOrder.height_nbr_of_sq_dvd` |
| roots modulo $p$, in $\mathbb{F}_p$ | `QuadraticOrder.resVal`, `QuadraticOrder.resDer`, `QuadraticOrder.toZMod_dirVal`, `QuadraticOrder.toZMod_dirDer`, `QuadraticOrder.dvd_dirVal_iff`, `QuadraticOrder.dvd_dirDer_iff` |
| discriminant at $p$, (3.1), (3.2) | `QuadraticOrder.IsDiscAt`, `QuadraticOrder.isDiscAt_disc`, `QuadraticOrder.IsDiscAt.pow_mul`, `QuadraticOrder.IsFundamentalAt.isDiscAt`, `QuadraticOrder.IsFundamentalAt.ne_sq_mul`, `QuadraticOrder.IsFundamentalAt.ne_zero` |
| (3.3) | `QuadraticOrder.dvd_dirDer_of_dvd_disc`, `QuadraticOrder.not_dvd_dirDer_of_not_dvd_disc` |
| (3.4) | `QuadraticOrder.resVal_unique`, `QuadraticOrder.eq_of_dvd_dirVal` |
| (3.5) | `QuadraticOrder.exists_resVal_eq_zero`, `QuadraticOrder.exists_resVal_eq_zero_two`, `QuadraticOrder.exists_dvd_dirVal` |
| (3.6) | `QuadraticOrder.exists_disc_eq_of_sq_dvd`, `QuadraticOrder.sq_dvd_dirVal` |
| squares in $\mathbb{Z}_2$ modulo $4$ and $8$ | `QuadraticOrder.two_dvd_or_two_dvd_sub_one`, `QuadraticOrder.four_dvd_sq_or`, `QuadraticOrder.eight_dvd_sq_sub_one` |
| (c), the number of roots | `QuadraticOrder.not_dvd_dirVal_of_vertex`, `QuadraticOrder.exists_pair_resVal_of_ne_two`, `QuadraticOrder.exists_pair_resVal_two`, `QuadraticOrder.ncard_setOf_dvd_dirVal` |
| (a), (b), (c) | `QuadraticOrder.height_le`, `QuadraticOrder.exists_adj_height_eq_add_one`, `QuadraticOrder.exists_setOf_adj_height_eq` |
| (4.1) | `QuadraticOrder.forall_exists_mulVec_eq_iff`, `QuadraticOrder.LatticeVertex.forall_mem_lattice_iff` |
| (4.2) | `QuadraticOrder.pow_level_dvd_localMatrix_zero` |
| (4.3) | `QuadraticOrder.isOptimalAt_iff_height_eq_zero` (hypothesis: $\tau$ is not scalar modulo some power of $p$), `QuadraticOrder.not_isOptimalAt_smul_one` |
| Theorem 2 | `QuadraticOrder.heightLocus`, `QuadraticOrder.isLocus_heightLocus`, `QuadraticOrder.height_eq_sub_distTo`, `QuadraticOrder.height_eq_zero_iff_distTo_eq`, `QuadraticOrder.hasLocus_heightLocus` |
| the resultant $R(q_1, q_2)$ | `QuadraticOrder.formRes` |
| (5.1) | `QuadraticOrder.det_comm_eq_neg_formRes`, `QuadraticOrder.det_comm_swap`, `QuadraticOrder.conj_mul_conj`, `QuadraticOrder.det_comm_conj` |
| symmetry of $R$, (5.2) | `QuadraticOrder.formRes_comm`, `QuadraticOrder.formRes_mul` |
| (5.3) | `QuadraticOrder.formRes_swap`, `QuadraticOrder.formRes_translate`, `QuadraticOrder.formRes_dir` |
| (5.4) | `QuadraticOrder.formRes_eq_add`, `QuadraticOrder.formRes_eq_sq_add`, `QuadraticOrder.dvd_formRes` (i), `QuadraticOrder.dvd_formRes_sub_mul` (ii), `QuadraticOrder.dvd_formRes_sub_sq` (iii), `QuadraticOrder.sq_dvd_formRes` (iv); also `QuadraticOrder.formRes_zero_left` |
| (5.5) | `QuadraticOrder.dvd_formRes_of_dvd_dirVal` (i), `QuadraticOrder.dvd_dirVal_of_dvd_formRes` (ii), `QuadraticOrder.sq_dvd_formRes_of_dvd_dir` (iii), `QuadraticOrder.not_dvd_eval_of_vertex`, `QuadraticOrder.not_dvd_formRes_of_vertex` (iv) |
| (5.6) | `QuadraticOrder.det_comm_localMatrix`, `QuadraticOrder.det_comm_mul_pow_level`, `QuadraticOrder.formRes_ne_zero`, `QuadraticOrder.valuation_det_comm_add`, `QuadraticOrder.valuation_det_comm`, `QuadraticOrder.pow_dvd_formRes_iff` |
| (6.1), (6.2) | `QuadraticOrder.HasForm.disc_eq_of_mem_heightLocus`, `QuadraticOrder.HasForm.nbr_mem_heightLocus_iff`, `QuadraticOrder.exists_forms_of_mem_inter` |
| (6.3) | `QuadraticOrder.HasForm.dvd_dir_of_height_nbr` (the step formula backwards), `QuadraticOrder.position_of_disjoint` |
| (6.4) | `QuadraticOrder.two_mul_le_valuation_of_mem_inter`, `QuadraticOrder.inter_eq_singleton_of_valuation_eq` |
| (6.5) | `QuadraticOrder.IsLocus.eq_singleton_of_mem`, `QuadraticOrder.IsLocus.eq_pair_of_mem`, `QuadraticOrder.IsFundamentalAt.dvd_of_edge`, `QuadraticOrder.exists_dvd_dirVal_of_ne_vertex`, `QuadraticOrder.exists_dvd_dir_of_edge`, `QuadraticOrder.false_of_vertex_of_ne_vertex`, `QuadraticOrder.heightLocus_subset_of_edge`, `QuadraticOrder.add_two_le_valuation_of_edge_edge` |
| Theorem 3, the position (given the count for two lines) | `QuadraticOrder.inPosition_heightLocus` |
| *Two lines*: a basis at a vertex, (7.1), (7.2), (7.3) | `QuadraticOrder.IsBasisAt`, `QuadraticOrder.isBasisAt_basis_mul`, `QuadraticOrder.IsBasisAt.mul_right`, `QuadraticOrder.IsBasisAt.exists_nbr`, `QuadraticOrder.IsBasisAt.height_eq` |
| the matrices $\Delta_j$ and $S$ | `QuadraticOrder.rayMatrix`, `QuadraticOrder.swapMatrix`, `QuadraticOrder.rayMatrix_zero`, `QuadraticOrder.rayMatrix_succ`, `QuadraticOrder.isUnit_det_swapMatrix`, `QuadraticOrder.conj_mul_eq_conj_conj` |
| (7.4), the ray | `QuadraticOrder.IsBasisAt.exists_ray` |
| (7.5) | `QuadraticOrder.HasForm.isScalarMod_conj_rayMatrix` |
| (7.4), the three cases | `QuadraticOrder.HasForm.content_conj_rayMatrix`, `QuadraticOrder.HasForm.content_conj_rayMatrix_of_right`, `QuadraticOrder.HasForm.content_conj_rayMatrix_of_left`, `QuadraticOrder.IsBasisAt.height_eq_of_ray`, `QuadraticOrder.IsBasisAt.height_eq_of_ray_of_right`, `QuadraticOrder.IsBasisAt.height_eq_of_ray_of_left`, `QuadraticOrder.IsBasisAt.height_eq_iff_of_ray` |
| (7.6) | `QuadraticOrder.HasForm.conj_swapMatrix` |
| units and valuations in $\mathbb{Z}_p$ | `QuadraticOrder.isUnit_iff_not_dvd`, `QuadraticOrder.pow_dvd_iff_le_valuation`, `QuadraticOrder.valuation_eq_zero_of_not_dvd`, `QuadraticOrder.IsFundamentalAt.not_dvd_of_line` |
| (7.7) | `QuadraticOrder.dirVecX`, `QuadraticOrder.dirVecY`, `QuadraticOrder.form_dirVec`, `QuadraticOrder.exists_dirVal_add_eq_zero` (Hensel's lemma), `QuadraticOrder.isUnit_det_dirVec`, `QuadraticOrder.HasForm.exists_conj_diagonal` |
| (7.8) | `QuadraticOrder.det_conj_mul_conj_sub`, `QuadraticOrder.det_mul_sub_mul_of_diagonal` |
| the forms at a common vertex, a unimodular change of basis | `QuadraticOrder.exists_hasForm_localMatrix_of_height_eq`, `QuadraticOrder.HasForm.exists_conj_of_isUnit_det` |
| the sequence $(z_j)_{j \in \mathbb{Z}}$ from two rays | `QuadraticOrder.exists_int_seq_of_rays` |
| Proposition (two lines), with (7.9) | `QuadraticOrder.ncard_heightLocus_inter_of_line_line` |
| Theorem 3: the position, the dictionary, the count | `QuadraticOrder.inPosition_heightLocus_valuation`, `QuadraticOrder.treeDictionary`, `QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor` |
| the invariant $x(\tau_1, \tau_2)$, over any commutative ring | `QuadraticOrder.pairInvariant`, `QuadraticOrder.pairInvariant_comm` |
| (8.1) | `QuadraticOrder.two_smul_sub_trace_sq`, `QuadraticOrder.two_smul_sub_trace_mul_add` |
| (8.2) | `QuadraticOrder.pairInvariant_eq`, `QuadraticOrder.trace_sq_sub_four_mul_det`, `QuadraticOrder.neg_four_mul_formRes`, `QuadraticOrder.four_mul_det_comm` (any commutative ring), `QuadraticOrder.four_mul_det_comm_matrixDisc` (over $\mathbb{Z}_p$, with `QuadraticOrder.matrixDisc`) |
| (8.3) | Mathlib's `PadicInt.pow_p_dvd_int_iff` and `Padic.valuation_intCast`; `QuadraticOrder.natCast_dvd_intCast_iff`, `QuadraticOrder.two_pow_dvd_intCast_sub_iff`, `QuadraticOrder.valuation_intCast` |
| an integer of type $t$ at $p$ | `QuadraticOrder.IsFundamentalAtInt` (decidable) |
| (8.4) | `QuadraticOrder.isFundamentalAt_intCast_iff` |
| (8.5) | `QuadraticOrder.isFundamentalAtInt_vertex_iff`, `QuadraticOrder.isFundamentalAtInt_line_iff`, `QuadraticOrder.IsFundamentalAtInt.kroneckerAtPrime_eq_zero`, `QuadraticOrder.isFundamentalAtInt_edge_iff`, `QuadraticOrder.IsFundamentalDiscriminant.exists_isFundamentalAtInt` |
| Corollary (integer invariants) | `QuadraticOrder.det_comm_eq_intCast` (the determinant of the commutator is $m$), `QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant` (the valuation of $m$ is `padicValInt p m`); two instances as `example`s, for $p = 3$ with $w_1 = 1$ and for $p = 2$ |

Files, under `singular_moduli/QuadraticOrder/Extensions/LatticeTree/`: `Optimal.lean` (the
first six rows), `Basis.lean` (Step 1), `Height.lean` (Step 2), `LocalStep.lean` (Step 3),
`OptimalHeight.lean` (Step 4), `HeightLocus.lean` (Theorem 2), `Resultant.lean` (Step 5),
`Position.lean` (Step 6), `Diagonal.lean` and `LineLine.lean` (the section *Two lines*),
`Dictionary.lean` (Theorem 3), `Invariants.lean` (the section *In terms of
$(d_1, d_2, x)$*).
All the declarations listed are proved. `QuadraticOrder.TreeDictionary` is a `Prop` left
from the stage at which Theorems 2 and 3 were a target; `QuadraticOrder.treeDictionary` is
its proof, and the statement to cite is
`QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor`, which has no hypothesis.
