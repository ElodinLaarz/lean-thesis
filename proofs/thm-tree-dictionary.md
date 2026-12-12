# thm-tree-dictionary — Optimal embeddings of two quadratic orders, counted in the lattice tree

**Result class:** research layer, part of the answer to Question 3.0.1
(`proofs/q-3-0-1.md`, Parts 0–1: facts (T1)–(T4), Lemma 1, Corollary 2). Not a statement
of the thesis. This document gives the route by which those facts are formalized; it is
shorter than the route of `proofs/q-3-0-1.md` and uses no theory of orders.

**Status.** The definitions, the conditional count (Theorem 1 below) and Steps 1–4 of the
proof of Theorems 2 and 3 are in Lean. The rest of that proof is written here in outline
and will be completed, part by part, before the corresponding Lean.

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

### Theorems 2 and 3

The proof rests on one function on the vertices, the *height* $h_\tau$ of Step 2. Steps
1–4 below are complete proofs: they compute how the height changes from a vertex to its
neighbours, and show that $\tau$ is optimally embedded exactly at the vertices of height
$0$. The passage from this local information to Theorem 2 is the potential lemma of
`proofs/infra-tree-potential.md`, and Theorem 3 is outlined after it.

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

### Theorem 2, conclusion, and Theorem 3: outline

**Potential lemma.** In a tree, a function with the properties (a), (b), (c) of Step 3
has $\{h = w\}$ a locus of type $t$, and $h(v) = w - d(v, \{h = w\})$
(`proofs/infra-tree-potential.md`). With (4.3), Theorem 2 follows, with
$A = \{h_\tau = w\}$.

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

Files, under `singular_moduli/QuadraticOrder/Extensions/LatticeTree/`: `Optimal.lean` (the
first six rows), `Basis.lean` (Step 1), `Height.lean` (Step 2), `LocalStep.lean` (Step 3),
`OptimalHeight.lean` (Step 4), `HeightLocus.lean` (Theorem 2).
All the declarations listed are proved, except `QuadraticOrder.TreeDictionary`, which is a
statement.
