# thm-tree-dictionary: Optimal embeddings of two quadratic orders in the lattice tree

## Statement

Fix a matrix $\tau\in M_2(\mathbb Z_p)$. At which vertices $v$ does $\mathbb Z_p[\tau]$ embed optimally in $\operatorname{End}(L(v))$? First $\tau$ must preserve the lattice. Even then the intersection with $\mathbb Q_p[\tau]$ may be too large. For instance, if $\tau$ is nonscalar and acts as a scalar $s$ modulo $p$ on $L(v)$, then $(\tau-s)/p$ also preserves $L(v)$ and lies outside $\mathbb Z_p[\tau]$.

We will measure how close $\tau$ is to acting as a scalar. The resulting height is zero exactly at the optimal vertices. Its maximum is the conductor exponent $w$, and moving away from the set of maxima lowers the height by one per edge. Thus optimality becomes the distance condition $d(v,A)=w$.

We prove this directly in the [lattice tree](infra-lattice-tree.md). Applying the construction to two matrices proves the assertions (T1)-(T4), Lemma 1 and Corollary 2 in [Parts 0 and 1](q-3-0-1.md).

> **Definition (optimal embedding).** A matrix $\tau \in M_2(\mathbb{Z}_p)$ is *optimally
> embedded at* a vertex $v$ of $T_p$ if $\tau L(v) \subseteq L(v)$ and no $s \in \mathbb{Z}_p$
> satisfies $(\tau - s)L(v) \subseteq p L(v)$. When $\tau$ is non-scalar, this is
> equivalent to $\operatorname{End}(L(v)) \cap \mathbb{Q}_p[\tau] = \mathbb{Z}_p[\tau]$;
> a scalar matrix $\tau = s$ is optimally embedded at no vertex.
>
> **Definition (discriminant, type).** Set $\operatorname{disc}\tau := (\operatorname{tr}\tau)^2 - 4\det\tau$.
> An element $D \in \mathbb{Z}_p$ is *fundamental at $p$ of type* $\mathsf{V}$,
> $\mathsf{L}$, or $\mathsf{E}$ if, for odd $p$, $D$ is a non-square unit, a square unit,
> or satisfies $v_p(D) = 1$; and for $p = 2$, $D \equiv 5 \pmod 8$, $D \equiv 1 \pmod 8$,
> or $D \equiv 8$ or $12 \pmod{16}$.
>
> **Theorem 1 (counting from loci).** Let $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ admit
> loci $A_1, A_2$ of types $t_1, t_2$ in $T_p$ such that $\tau_i$ is optimally embedded at
> $v$ if and only if $d(v, A_i) = w_i$, with $A_1, A_2$ in the position prescribed by $\mu$
> ([Question 3.0.1](q-3-0-1.md), Definition 1). Then
> $$\#\{v \in T_p : \tau_1 \text{ and } \tau_2 \text{ are optimally embedded at } v\}
>   = N_p(t_1, w_1;\, t_2, w_2;\, \mu).$$
>
> **Theorem 2 (the locus of one matrix).** If $\tau \in M_2(\mathbb{Z}_p)$ has
> $\operatorname{disc}\tau = p^{2w} D$ with $D$ fundamental at $p$ of type $t$, then there
> exists a locus $A$ of type $t$ in $T_p$ such that $\tau$ is optimally embedded at $v$ if
> and only if $d(v, A) = w$.
>
> **Theorem 3 (the position of two matrices).** Let $\tau_1, \tau_2$ be as in Theorem 2
> with loci $A_1, A_2$, and suppose $m := \det(\tau_1\tau_2 - \tau_2\tau_1) \neq 0$. Then
> $A_1$ and $A_2$ stand in the position prescribed by $\mu = v_p(m)$, and therefore
> $$\#\{v \in T_p : \tau_1 \text{ and } \tau_2 \text{ are optimally embedded at } v\}
>   = N_p(t_1, w_1;\, t_2, w_2;\, v_p(m)).$$

## Role in the development

[Corollary 2](q-3-0-1.md) uses the integer $m=(d_1d_2-x^2)/4$. The matrix invariant in Theorem 3 is the same number. Indeed, for $e_i=2\tau_i-\operatorname{tr}(\tau_i)I$ we have $e_i^2=d_iI$ and $e_1e_2+e_2e_1=2xI$. Thus $e_1e_2-e_2e_1=2(e_1e_2-xI)$, and
$$16\det(\tau_1\tau_2-\tau_2\tau_1)=\det(e_1e_2-e_2e_1)=4(d_1d_2-x^2).$$

Why may we work over $\mathbb Z_p$? Suppose the matrices initially lie in $M_2(\mathbb Q_p)$, are integral over $\mathbb Z_p$, and have $m\in\mathbb Z_p\setminus\{0\}$. Write $t_i=\operatorname{tr}\tau_i$. The identity $x^2=d_1d_2-4m$ makes $x$ integral. At $p=2$ it also gives $x\equiv t_1t_2\pmod 2$, since $d_i\equiv t_i^2\pmod 4$. Hence $\operatorname{tr}(\tau_1\tau_2)=(x+t_1t_2)/2$ is integral in every case.

Cayley-Hamilton reduces each square to a linear expression. Applying it also to $\tau_1+\tau_2$ gives
$$\tau_2\tau_1=-\tau_1\tau_2+t_1\tau_2+t_2\tau_1+(\operatorname{tr}(\tau_1\tau_2)-t_1t_2)I.$$
Thus $R=\mathbb Z_p[\tau_1,\tau_2]$ is spanned by $I,\tau_1,\tau_2,\tau_1\tau_2$. The lattice $R\mathbb Z_p^2$ contains $\mathbb Z_p^2$ and is stable under both matrices. Choosing a basis of this lattice puts both in $M_2(\mathbb Z_p)$.

## Proof

### Theorem 1

By assumption the common optimal vertices form $\{v : d(v, A_1) = w_1,\ d(v, A_2) = w_2\}$,
and $T_p$ is $(p+1)$-regular ([lattice tree](infra-lattice-tree.md), (2)), so Theorem 3 of
the [count on a regular tree](thm-tree-count.md) applies directly. $\square$

### Theorems 2 and 3

We have two tasks. For one matrix we need only compute what happens to the height at neighboring vertices. The potential lemma then gives the whole locus. For two matrices we must also place the loci relative to one another. We will do this by testing whether the two matrices have a common direction modulo $p$ after a suitable change of basis. Steps 1-4 treat the first question using the [potential lemma](infra-tree-potential.md). Steps 5-6 and the case of two lines treat the second.

Throughout, divisibility is in $\mathbb{Z}_p$, $\operatorname{adj}(g)$ denotes the
adjugate of $g$, a matrix over $\mathbb{Z}_p$ is *unimodular* when $\det g \in \mathbb{Z}_p^\times$,
and $\tilde a \in \{0, \dots, p^n - 1\}$ denotes the least non-negative representative of
$a \in \mathbb{Z}/p^n$.

#### Step 1. Bases and directions

**Bases.** To any vertex $v$ of level $n$ associate the matrix
$$g_v = \begin{pmatrix} \tilde a & p^n \\ 1 & 0 \end{pmatrix} \ \text{ for } v = \mathrm{fin}_n(a),
  \qquad
  g_v = \begin{pmatrix} 1 & 0 \\ p\tilde b & p^n \end{pmatrix} \ \text{ for } v = \mathrm{inf}_n(b).$$

**(1.1)** $L(v) = g_v\mathbb{Z}_p^2$ and $\det g_v = \mp p^n$ ($-$ for $\mathrm{fin}$,
$+$ for $\mathrm{inf}$), since $g_v(u_0, u_1)$ is $(\tilde a u_0 + p^n u_1, u_0)$ or
$(u_0, p\tilde b u_0 + p^n u_1)$, matching the congruences defining $L(v)$.

**Directions.** A *direction* is a point $P \in \mathbb{P}^1(\mathbb{F}_p) = \mathbb{F}_p \cup \{\infty\}$,
carrying the transition matrix
$$E_\xi = \begin{pmatrix} 1 & 0 \\ \tilde\xi & p \end{pmatrix} \ (\xi \in \mathbb{F}_p),
  \qquad E_\infty = \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix},$$
and neighbor $\nu_P(v)$ defined by
$$\nu_\xi(\mathrm{fin}_n(a)) = \mathrm{fin}_{n+1}(\tilde a + p^n\tilde\xi), \qquad
  \nu_\xi(\mathrm{inf}_n(b)) = \mathrm{inf}_{n+1}(\tilde b + p^{n-1}\tilde\xi),$$
$$\nu_\infty(v) = \pi(v) \ (v \neq r), \qquad \nu_\infty(r) = \mathrm{inf}_1(0).$$

**(1.2)** *For every vertex $v$, $P \mapsto \nu_P(v)$ bijects the $p + 1$ directions onto
the $p + 1$ neighbors of $v$.* Each $\nu_\xi(v)$ is a child of $v$ (distinct for
distinct $\tilde\xi$), while $\nu_\infty(v)$ is $\pi(v)$ (or $\mathrm{inf}_1(0)$ at $r$);
all $p + 1$ vertices are distinct and exhaust the neighbors ([lattice tree](infra-lattice-tree.md), (2)).

**(1.3) Transition.** *For every $v$ and $P$, there exist $e \in \{0, 1\}$ and a unimodular
$U$ such that $g_v E_P = p^e g_{\nu_P(v)} U$ and $\ell(\nu_P(v)) + 2e = \ell(v) + 1$.*

*Proof.* For $P = \xi$, direct multiplication gives $g_v E_\xi = g_{\nu_\xi(v)}$ ($e = 0$,
$U = I$). For $P = \infty$ and $v = r$, $g_r E_\infty = g_{\mathrm{inf}_1(0)} \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$
($e = 0$). For $P = \infty$ and $v \neq r$, writing the vertex label as $c + p^m\xi$ with
$c$ the label of $\pi(v)$ and $0 \le \xi < p$ gives
$g_v = g_{\pi(v)}\begin{pmatrix} 1 & 0 \\ \xi & p \end{pmatrix}$, hence
$g_v E_\infty = p\,g_{\pi(v)}\begin{pmatrix} 1 & 0 \\ \xi & 1 \end{pmatrix}$ ($e = 1$).
$\square$

**(1.4) Other bases.** *For any unimodular $k$, there exist a direction $P$ and a
unimodular $k'$ with $k E_\infty = E_P k'$. Consequently, whenever $B = p^e g_v k$,
$B E_\infty = p^{e'} g_u k''$ for a neighbor $u = \nu_P(v)$, some $e'$ with
$\ell(u) + 2e' = \ell(v) + 2e + 1$, and a unimodular $k''$.* For
$k = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$, take $P = \infty$ and
$k' = \begin{pmatrix} a & b/p \\ pc & d \end{pmatrix}$ when $p \mid b$, or choose
$\xi \equiv d/b \pmod p$ and
$k' = \begin{pmatrix} pa & b \\ c - \tilde\xi a & (d - \tilde\xi b)/p \end{pmatrix}$
otherwise, then apply (1.3). $\square$

#### Step 2. The height and the step formula

In the basis $g_v$, the matrix of $\tau$ is $g_v^{-1}\tau g_v$. Its entries need not be integral. Multiplying by $\det g_v$ clears the denominators and gives $N_v=\operatorname{adj}(g_v)\tau g_v$. Since $v_p(\det g_v)=\ell(v)$, we must subtract $\ell(v)$ when we measure divisibility in $N_v$.

Which entries should we measure? Adding a scalar matrix leaves both off-diagonal entries and the difference of the diagonal entries unchanged. These three quantities are precisely the coefficients of $\det(z\mid N_v z)$. This form also detects directions, since its vanishing modulo $p$ on a nonzero vector means that the line spanned by that vector is stable.

**Forms.** Associate to $N \in M_2(\mathbb{Z}_p)$ the binary quadratic form
$$q_N(x, y) = \det(z \mid Nz) = Ax^2 + Bxy + Cy^2, \qquad z = (x, y), \qquad
  (A, B, C) = (N_{10},\, N_{11} - N_{00},\, -N_{01}).$$
We have $q_N = 0$ if and only if $N$ is scalar, and $p^k \mid A, B, C$ if and only if
$N \in \mathbb{Z}_p + p^k M_2(\mathbb{Z}_p)$ (in which case we call $N$ *scalar modulo $p^k$*);
the discriminant $B^2 - 4AC$ equals $\operatorname{disc} N = (\operatorname{tr} N)^2 - 4\det N$.

**(2.1) Change of basis.** *For $g = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$, the form
of $\operatorname{adj}(g) N g$ is $q_N \circ g$, with coefficients
$\bigl(q_N(a, c),\, 2abA + (ad + bc)B + 2cdC,\, q_N(b, d)\bigr)$.* Expanding both sides
gives the formula; hence scalarity modulo $p^k$ passes from $N$ to $\operatorname{adj}(g)Ng$
(and back when $g$ is unimodular, using $\operatorname{adj}(g)$), scaling by $p^j$ shifts
the scalarity exponent by $j$, and $\operatorname{disc}(\operatorname{adj}(g)Ng) = (\det g)^2 \operatorname{disc} N$.

**Content and height.** For non-scalar $N$, let $\operatorname{cont}(N)$ be the largest
$k \ge 0$ such that $N$ is scalar modulo $p^k$. For non-scalar $\tau$, put
$N_v := \operatorname{adj}(g_v)\tau g_v$ (never scalar since
$g_v N_v \operatorname{adj}(g_v) = p^{2\ell(v)}\tau$), and define the *height* of $\tau$
at $v$ by
$$h_\tau(v) := \operatorname{cont}(N_v) - \ell(v).$$

**(2.2) Other bases.** If $B = p^e g_v k$ ($k$ unimodular), then
$\operatorname{adj}(B)\tau B = p^{2e}\operatorname{adj}(k) N_v k$ has content
$\operatorname{cont}(N_v) + 2e$, so
$h_\tau(v) = \operatorname{cont}(\operatorname{adj}(B)\tau B) - v_p(\det B)$.

**The primitive form.** Writing $k = \operatorname{cont}(N_v)$ and $q_{N_v} = p^k(A, B, C)$,
the form $(A, B, C)$ is *primitive* ($p$ does not divide all three coefficients) and its
discriminant $\Delta_v := B^2 - 4AC$ satisfies
$$p^{2k}\,\Delta_v = \operatorname{disc} N_v = p^{2\ell(v)} \operatorname{disc}\tau. \tag{2.3}$$
With $f(x) = A + Bx + Cx^2$, attach to each direction $P$ the triple
$$(\mathrm{val}_P, \mathrm{der}_P, \mathrm{thd}_P) =
  \bigl(f(\tilde\xi),\, f'(\tilde\xi),\, C\bigr) \ (P = \xi), \qquad
  (\mathrm{val}_\infty, \mathrm{der}_\infty, \mathrm{thd}_\infty) = (C, B, A).$$
Then
$$\mathrm{der}_P^2 - 4\,\mathrm{val}_P\,\mathrm{thd}_P = \Delta_v, \tag{2.4}$$
and $p$ cannot divide all three of $\mathrm{val}_P, \mathrm{der}_P, \mathrm{thd}_P$
(else $p$ divides $C$, $B = f'(\tilde\xi) - 2C\tilde\xi$, and
$A = f(\tilde\xi) - B\tilde\xi - C\tilde\xi^2$).

**(2.5) The step formula.** *Define $e_P \in \{0, 1, 2\}$ by: $e_P = 0$ if
$p \nmid \mathrm{val}_P$; $e_P = 2$ if $p^2 \mid \mathrm{val}_P$ and $p \mid \mathrm{der}_P$;
and $e_P = 1$ otherwise. Then $h_\tau(\nu_P(v)) = h_\tau(v) + e_P - 1$.*

*Proof.* Set $k=\operatorname{cont}(N_v)$. In the direction $P$, the change of basis adds one to the valuation of the determinant. To see how much the content changes, remove the common factor $p^k$ from the transformed form. The three coefficients left are
$$
  \mathrm{val}_P,\qquad p\,\mathrm{der}_P,\qquad p^2\,\mathrm{thd}_P.
$$
If the first is a unit we gain nothing. We gain at least two powers of $p$ precisely when $p^2\mid\mathrm{val}_P$ and $p\mid\mathrm{der}_P$. In that case primitivity forces $\mathrm{thd}_P$ to be a unit, so we gain exactly two. Every other case gives one.

Thus (2.1) gives content $k+e_P$ for $\operatorname{adj}(E_P)N_v E_P$. At $u=\nu_P(v)$ this matrix is $p^{2e}\operatorname{adj}(U)N_u U$ with $U$ unimodular and $2e+\ell(u)=\ell(v)+1$ by (1.3). Subtracting gives
$$h_\tau(u)=k+e_P-2e-\ell(u)=h_\tau(v)+e_P-1.\qquad\square$$

#### Step 3. The three local properties

Assume $\operatorname{disc}\tau = p^{2w} D$ with $D$ fundamental at $p$ of type $t$ (so
$D \neq 0$ and $\tau$ is non-scalar). We verify the three hypotheses of the potential
lemma:

- **(a)** $h_\tau(v) \le w$ for all $v$;
- **(b)** if $h_\tau(v) < w$, exactly one neighbor has height $h_\tau(v) + 1$ and all
  others have height $h_\tau(v) - 1$;
- **(c)** if $h_\tau(v) = w$, exactly $0, 1, 2$ neighbors have height $w$ (for
  $t = \mathsf{V}, \mathsf{E}, \mathsf{L}$) and all others have height $w - 1$.

Call a direction $P$ a *root* if $p \mid \mathrm{val}_P$, and a *double root* if also
$p \mid \mathrm{der}_P$. By (2.5), $\nu_P(v)$ has height $h - 1$ at non-roots, $h + 1$ at
double roots with $p^2 \mid \mathrm{val}_P$, and $h$ at remaining roots. Call
$x \in \mathbb{Z}_p$ a *discriminant at $p$* if $p$ is odd, or $p = 2$ and
$x \equiv 0, 1 \pmod 4$. Five checks characterize the roots of $(A, B, C)$:

- **(3.1)** Discriminants of forms over $\mathbb{Z}_p$ (and their multiples by $p^{2i}$)
  are discriminants at $p$, since squares in $\mathbb{Z}_2$ are $0, 1 \pmod 4$.
- **(3.2)** Fundamental elements $D$ are discriminants at $p$ with $D \neq p^2 x$ for
  every discriminant $x$ at $p$ ($p^2 \nmid D$ for odd $p$; $D$ odd or $D \equiv 8, 12 \pmod{16}$
  for $p = 2$).
- **(3.3)** At any root $P$, $\mathrm{der}_P^2 \equiv \Delta \pmod p$ by (2.4); thus
  every root is double when $p \mid \Delta$, and none is when $p \nmid \Delta$.
- **(3.4)** Any double root is unique: modulo $p$, if $\xi \neq \xi'$ are roots with
  $\xi$ double, then $\bar f(\xi') - \bar f(\xi) - (\xi' - \xi)\bar f'(\xi) = \bar C(\xi' - \xi)^2 = 0$,
  forcing $\bar C = \bar B = \bar A = 0$; similarly $\infty$ and $\xi$ cannot coexist with
  either double.
- **(3.5)** If $p \mid \Delta$, a root exists: $\infty$ if $p \mid C$, $\xi = -\bar B/(2\bar C)$
  if $p \nmid 2C$ (via $4C f(\tilde\xi) = f'(\tilde\xi)^2 - \Delta$), and $0$ or $1$ when
  $p = 2$ and $2 \nmid C$ (as $B$ is even).
- **(3.6)** For a double root $P$ ($\mathrm{der}_P = p\beta$), $p^2 \mid \mathrm{val}_P$ iff
  $\Delta = p^2 x$ for a discriminant $x$ at $p$: $\mathrm{val}_P = p^2 c$ gives
  $\Delta = p^2(\beta^2 - 4c\,\mathrm{thd}_P)$, while conversely $\Delta = p^2 x$ forces
  $\mathrm{thd}_P$ to be a unit (by primitivity), giving $p^2 \mid 4\,\mathrm{val}_P\,\mathrm{thd}_P$
  for odd $p$, and $\mathrm{val}_P\,\mathrm{thd}_P = \beta^2 - x \equiv 0 \pmod 4$ (as
  $2 \mid \mathrm{val}_P$ and $\beta^2, x \in \{0, 1\} \bmod 4$) for $p = 2$.

With these in hand, let $h = h_\tau(v)$ so $p^{2h}\Delta = p^{2w} D$ by (2.3).

*Proof of (a).* $h > w$ would yield $D = p^2 \cdot p^{2(h - w - 1)}\Delta$, against (3.1)-(3.2).

*Proof of (b).* When $h < w$, $\Delta = p^2 x$ ($x = p^{2(w - h - 1)}D$), so (3.5), (3.3),
(3.4), and (3.6) provide a unique root $P_0$, which is double and satisfies
$p^2 \mid \mathrm{val}_{P_0}$.

*Proof of (c).* When $h = w$, $\Delta = D$. By (3.6) and (3.2), no neighbor reaches
height $w + 1$, so it remains to count roots. In type $\mathsf{V}$, a root would force
$D \equiv \mathrm{der}_P^2 \pmod p$ (square modulo odd $p$) or $D \equiv 1 \pmod 8$ ($p = 2$),
leaving $0$ roots. In type $\mathsf{E}$, $p \mid D$ gives $1$ root by (3.5), (3.3), (3.4).
In type $\mathsf{L}$, for odd $p$ ($\bar D = s^2 \neq 0$) either $p \nmid C$ and
$(2\bar C\xi + \bar B)^2 = s^2$ gives two roots $(-\bar B \pm s)/(2\bar C)$, or $p \mid C$
and $\{\infty, -\bar A/\bar B\}$ are the two roots; for $p = 2$ ($D \equiv 1 \pmod 8$),
$B$ is odd and $4AC = B^2 - D \equiv 0 \pmod 8$, so among $C, A, A + B + C$ two
are even, picking out two roots in $\{\infty, 0, 1\}$. $\square$

#### Step 4. Optimal embedding is height zero

**(4.1)** *If $\det g = d \neq 0$, $\sigma \in M_2(\mathbb{Z}_p)$, and $c \in \mathbb{Z}_p$,
then $\sigma g\mathbb{Z}_p^2 \subseteq c\,g\mathbb{Z}_p^2$ iff $cd \mid \operatorname{adj}(g)\sigma g$.*
Multiplying $\sigma g = c g M$ on the left by $\operatorname{adj}(g)$ gives
$\operatorname{adj}(g)\sigma g = cd M$, and multiplying back by $g$ cancels $d \neq 0$. $\square$

**(4.2)** *$p^{\ell(v)}$ divides the top row of $N_v$*, because the first row of
$\operatorname{adj}(g_v)$ is $(0, -p^{\ell(v)})$ or $(p^{\ell(v)}, 0)$.

**(4.3)** *A non-scalar $\tau$ is optimally embedded at $v$ if and only if $h_\tau(v) = 0$.*

*Proof.* We use (4.1) and (4.2). Put $n=\ell(v)$, $N=N_v$ and $\det g_v=\lambda p^n$ with $\lambda=\pm1$. There are two divisibility tests. The lattice is stable precisely when $p^n\mid N$. A scalar $s$ acts like $\tau$ modulo $p$ on the lattice precisely when $p^{n+1}\mid N-s\lambda p^n I$.

At first sight height zero gives too little for stability. It says that $N$ is scalar modulo $p^n$, which might allow a nonzero scalar. But the top row is divisible by $p^n$, so the scalar must be zero modulo $p^n$. This is where we use the special basis of $L(v)$.

Once $p^n\mid N$, the second test succeeds for some $s$ exactly when $N$ is scalar modulo $p^{n+1}$. Indeed, if $N_{00}=p^n c_0$, take $s=\lambda c_0$ to match the top left entry. Thus optimality is equivalent to $\operatorname{cont}(N)=n$, or $h_\tau(v)=0$. $\square$

### Theorem 2, conclusion, and Theorem 3

By the [potential lemma](infra-tree-potential.md), Step 3 implies that
$A_\tau = \{v : h_\tau(v) = w\}$ is a locus of type $t$ satisfying
$h_\tau(v) = w - d(v, A_\tau)$, and (4.3) proves Theorem 2.

For Theorem 3 (Steps 5-6 and *Two lines*), we express $\det(\tau_1\tau_2 - \tau_2\tau_1)$
at any vertex $v$ through the resultant of the two primitive forms $Q_1, Q_2$ at $v$:
$$v_p(m) = 2\bigl(h_1(v) + h_2(v)\bigr) + v_p\bigl(R(Q_1, Q_2)\bigr), \qquad v_p\bigl(R(Q_1, Q_2)\bigr) \ge 0.$$
Since $h_i(v) = w_i - d(v, A_i)$, the valuation $v_p(R(Q_1, Q_2))$ records both the
distance/overlap data and the shared roots modulo $p$ of $Q_1$ and $Q_2$, which represent
shared neighbors in $A_1 \cap A_2$. Comparing these at closest points or common vertices
resolves every case.

#### Step 5. The resultant of two forms

The shape of each locus is now known. What tells us whether the two loci meet, or how far apart they lie? A direction common to both primitive forms is a common projective root modulo $p$. The resultant is useful because it records this shared root and, before reduction, can be computed from the commutator of the original matrices. We will evaluate it at a vertex chosen to make its valuation easy to read.

For binary forms $q_1 = (A_1, B_1, C_1)$ and $q_2 = (A_2, B_2, C_2)$ over a commutative
ring, set
$$R(q_1, q_2) := (A_1 C_2 - A_2 C_1)^2 - (A_1 B_2 - A_2 B_1)(B_1 C_2 - B_2 C_1).$$
Note $R(q_2, q_1) = R(q_1, q_2)$. Four algebraic identities hold directly by expansion:

- **(5.1) Commutators.** $\det(N_1 N_2 - N_2 N_1) = -R(q_{N_1}, q_{N_2})$, and for
  $N_i' = \operatorname{adj}(g)N_i g$,
  $\det(N_1' N_2' - N_2' N_1') = (\det g)^4 \det(N_1 N_2 - N_2 N_1)$ (using
  $g\operatorname{adj}(g) = \det g$).
- **(5.2) Scaling.** $R(\lambda q_1, \mu q_2) = \lambda^2 \mu^2 R(q_1, q_2)$.
- **(5.3) Moving a direction.** For $q^P = (\mathrm{val}_P, \mathrm{der}_P, \mathrm{thd}_P)$,
  $R(q_1^P, q_2^P) = R(q_1, q_2)$ (swapping $A_i, C_i$ for $P = \infty$, or substituting
  $(x, y) \mapsto (x, \tilde\xi x + y)$ for $P = \xi$).
- **(5.4) Congruences.** Expanding $R(q_1, q_2)$ as
  $A_1 q_1(C_2, -B_2) + A_2 K = (A_1 C_2)^2 + A_2 K + B_2 A_1(B_2 C_1 - B_1 C_2)$
  (with $K = A_2 C_1^2 - 2A_1 C_1 C_2 + B_1^2 C_2 - B_1 B_2 C_1$) shows: (i) $d \mid A_1, A_2 \implies d \mid R$;
  (ii) $d \mid A_2 \implies R \equiv A_1 q_1(C_2, -B_2) \pmod d$; (iii)
  $d \mid A_2, B_2 \implies R \equiv (A_1 C_2)^2 \pmod d$; and (iv)
  $d \mid A_1, A_2, B_1, B_2 \implies d^2 \mid R$.

**(5.5) Roots and $R(q_1, q_2)$.** For primitive forms $q_1, q_2$ over $\mathbb{Z}_p$ and
any direction $P$, applying (5.3) and (5.4) with $d = p$ yields:
(i) if $P$ is a common root, $p \mid R(q_1, q_2)$; (ii) if $P$ is a double root of $q_2$
and $p \mid R(q_1, q_2)$, then $P$ is a root of $q_1$ (as $\mathrm{thd}_P(q_2)$ is a unit);
(iii) if $P$ is a common double root, $p^2 \mid R(q_1, q_2)$; and (iv) if
$\operatorname{disc}(q_1)$ is fundamental of type $\mathsf{V}$ and $q_2$ has a root $P$,
then $p \nmid R(q_1, q_2)$. (For (iv), $q_1$ has no roots modulo $p$ and hence takes unit
values on all primitive pairs $(x, y) \in \mathbb{Z}_p^2$, making both factors in
$R(q_1, q_2) \equiv \mathrm{val}_P(q_1)\,q_1^P(\mathrm{thd}_P(q_2), -\mathrm{der}_P(q_2)) \pmod p$
units.)

**(5.6) The key identity.** *At any vertex $v$, let $k_i = \operatorname{cont}(N_{i, v})$
and let $Q_i$ be the primitive form of $\tau_i$ at $v$. Then*
$$m \cdot p^{4\ell(v)} = -\,p^{2(k_1 + k_2)}\,R(Q_1, Q_2).$$
*When $m \neq 0$, $R(Q_1, Q_2) \neq 0$ and*
$$v_p(m) = 2\bigl(h_{\tau_1}(v) + h_{\tau_2}(v)\bigr) + v_p\bigl(R(Q_1, Q_2)\bigr).$$
Write $n=\ell(v)$. Passing from $\tau_i$ to $N_{i,v}$ multiplies the commutator determinant by $(\det g_v)^4=p^{4n}$. In the new basis this determinant is the negative of the resultant. Each form $q_{N_{i,v}}=p^{k_i}Q_i$ occurs with degree two in the resultant, so extracting the two factors gives $-p^{2k_1+2k_2}R(Q_1,Q_2)$. These are (5.1) and (5.2). Taking valuations and subtracting $4n$ gives (5.6), since $h_{\tau_i}(v)=k_i-n$.

#### Step 6. The position of the two loci

Put $h_i = h_{\tau_i}$, $A_i = \{v : h_i(v) = w_i\}$, $\mu = v_p(m)$, and
$n = \mu - 2(w_1 + w_2)$. By Theorem 2, $h_i(v) = w_i - d(v, A_i)$, so (5.6) reads
$$v_p\bigl(R(Q_1, Q_2)\bigr) = n + 2\,d(v, A_1) + 2\,d(v, A_2). \tag{6.1}$$
Moreover, **(6.2)** for $v \in A_i$ with primitive form $Q_i$, $\operatorname{disc}(Q_i) = D_i$
and $\nu_P(v) \in A_i$ iff $P$ is a root of $Q_i$ (Step 3(c)).

**(6.3) Disjoint loci.** *If $A_1 \cap A_2 = \emptyset$, then $\mu$ is even,
$\mu < 2(w_1 + w_2)$, and $\min_{a_i \in A_i} d(a_1, a_2) = w_1 + w_2 - \mu/2$.*
To make the resultant a unit, stand at the endpoint of the shortest path on $A_1$ and look toward $A_2$. This direction raises the second height but leaves the first locus. It will therefore be the only root of the second form and will fail to be a root of the first.

Pick closest points $a_i \in A_i$ at distance $\beta = d(a_1, a_2) \ge 1$, and let
$u = \nu_P(a_1)$ be the neighbor of $a_1$ toward $a_2$. Because $d(a_1, A_2) = \beta$
and $d(u, A_2) = \beta - 1$, Theorem 2 gives $h_2(u) = h_2(a_1) + 1$, forcing $P$ to be a
double root of $Q_2$ at $a_1$ by (2.5); meanwhile $u \notin A_1$ (as $d(u, a_2) < \beta$),
so $P$ is not a root of $Q_1$ by (6.2). By (5.5)(ii), $p \nmid R(Q_1, Q_2)$, so
$v_p(R(Q_1, Q_2)) = 0$ and (6.1) at $a_1$ gives $0 = n + 2\beta$. $\square$

**(6.4) A common vertex.** *If $v \in A_1 \cap A_2$, then $n \ge 0$, and $n = 0$ forces
$A_1 \cap A_2 = \{v\}$.* Formula (6.1) at $v$ gives $n = v_p(R(Q_1, Q_2)) \ge 0$; any
second common vertex $v' \neq v$ puts its neighbor $\nu_P(v)$ from $v$ toward $v'$ in
both loci by convexity, making $P$ a common root by (6.2) and forcing
$n = v_p(R(Q_1, Q_2)) \ge 1$ by (5.5)(i). $\square$

**(6.5) The case $n > 0$.** Let $v \in A_1 \cap A_2$ (existing by (6.3)), with primitive
forms $Q_1, Q_2$ of discriminants $D_1, D_2$, so $p \mid R(Q_1, Q_2)$ since
$v_p(R(Q_1, Q_2)) = n \ge 1$. If $t_1 = \mathsf{V}$, (5.5)(iv) implies $Q_2$ has no root,
forcing $t_2 = \mathsf{V}$ and $A_1 = \{v\} = A_2$; thus $\mathsf{V}$ cannot pair with
$\mathsf{E}$ or $\mathsf{L}$. If $t_1 = \mathsf{E}$, $Q_1$ has a double root $P_1$
((3.5), (3.3)), which is also a root of $Q_2$ by (5.5)(ii); hence $\nu_{P_1}(v) \in A_1 \cap A_2$
by (6.2), giving $A_1 = \{v, \nu_{P_1}(v)\} \subseteq A_2$. For $\mathsf{E}/\mathsf{E}$,
this gives $A_1 = A_2$, and $P_1$ is a double root of both forms, forcing $n \ge 2$ by
(5.5)(iii). Together with the $\mathsf{L}/\mathsf{L}$ proposition below, this proves all
cases of Theorem 3. $\square$

### Two lines

> **Proposition (two lines).** Under Theorem 3 with $t_1 = t_2 = \mathsf{L}$, whenever
> $A_1 \cap A_2 \neq \emptyset$ we have $v_p(m) \ge 2(w_1 + w_2)$ and
> $$\#(A_1 \cap A_2) = v_p(m) - 2(w_1 + w_2) + 1.$$

*Proof.* Start at a shared vertex. How far can we walk in each direction along $A_1$ before leaving $A_2$? Choose the two coordinate axes along the eigenlines of the first matrix. Changing the scale on one axis then moves us along $A_1$. The two outer coefficients of the second form will tell us how many steps we can take to either side.

Put $S = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and
$\Delta_j = \begin{pmatrix} p^j & 0 \\ 0 & 1 \end{pmatrix}$ ($j \ge 0$,
$\Delta_{j+1} = \Delta_j E_\infty$). Call $G = p^e g_u U$ ($U$ unimodular) a *basis at $u$
of exponent $n = \ell(u) + 2e$*. Repeatedly applying (1.4) and (2.2) builds a ray
$r_0 = u, r_1, r_2, \dots$ ($r_j \sim r_{j+1}$) with $G\Delta_j$ a basis at $r_j$ of
exponent $n + j$.

Suppose $\operatorname{adj}(G)\tau G$ has form $p^c(A,B,C)$ with $(A,B,C)$ primitive. On replacing $G$ by $G\Delta_j$ the coefficients become $p^c(p^{2j}A,p^jB,C)$. Swapping the axes with $S$ interchanges $A$ and $C$.

(1) If $p\nmid B^2-4AC$, the extra common power of $p$ has exponent $i=\min(j,v_p(C))$, with $v_p(0)=+\infty$. Indeed, if $C$ is a unit there is no gain, and otherwise $B$ must be a unit. Subtracting the new exponent $n+j$ gives $h_\tau(r_j)=c-n-(j-i)$.

We will also need two forms with a single nonzero coefficient. (2) If $A=B=0$, the content stays at $c$, so $h_\tau(r_j)=c-n-j$. (3) If $B=C=0$, the content grows by $2j$, so $h_\tau(r_j)=c-n+j$.

Fix $v \in A_1 \cap A_2$ of level $n$, put $N_i = \operatorname{adj}(g_v)\tau_i g_v$ of
content $c_i = n + w_i$, and pick roots $P_1 \neq P_2$ of the primitive form of $N_1$
(Step 3(c) for type $\mathsf{L}$). Since $p \nmid \mathrm{der}_{P_i}$, Hensel's lemma
lifts $P_1, P_2$ to exact zeros $z_1, z_2 \in \mathbb{Z}_p^2$ of $q_{N_1}$ whose column
matrix $\kappa$ is unimodular modulo $p$, making the form of
$\operatorname{adj}(\kappa) N_1 \kappa$ equal to $p^{c_1}(0, \beta, 0)$ with $\beta$ a
unit. Put $G = g_v\kappa$, $M_i = \operatorname{adj}(G)\tau_i G$, and write
$p^{c_2}(A, B, C)$ for the form of $M_2$ ($B^2 - 4AC = (\det\kappa)^2 D_2$ is a unit).
Computing $\det(M_1 M_2 - M_2 M_1)$ directly gives
$(\det G)^4 m = -p^{2c_1 + 2c_2}\beta^2 A C$, so
$(\det\kappa)^4 m = -p^{2(w_1 + w_2)}\beta^2 A C$ and therefore
$$v_p(m) = 2(w_1 + w_2) + v_p(A) + v_p(C). \tag{7.9}$$

Join the rays for $G$ and $GS$ by setting $z_j=r_j$ and $z_{-j}=r'_j$ for $j\ge 0$. The two rays stay in $A_1$ by (1). We still have to check that they never revisit a vertex. The first height is constant on both rays and cannot tell their vertices apart. We use a second matrix whose height changes by one at every step along the joined path. Take
$$\sigma=G\begin{pmatrix}0&1\\0&0\end{pmatrix}\operatorname{adj}(G).$$
In the $G$ coordinates its form has only the last coefficient nonzero, with valuation $2n$. The swap $S$ moves this coefficient to the first position. Thus (2) and (3) give $h_\sigma(z_j)=n-j$ for all $j\in\mathbb Z$, proving injectivity. By [the line criterion](infra-tree-potential.md), (2), we have $A_1=\{z_j:j\in\mathbb Z\}$.

On the positive ray, (1) keeps the second height at $w_2$ exactly through $j=v_p(C)$. On the other ray the same argument uses $A$ instead. The common segment is therefore $-v_p(A)\le j\le v_p(C)$, with $v_p(A)+v_p(C)+1=v_p(m)-2(w_1+w_2)+1$ vertices by (7.9). $\square$

### In terms of $(d_1, d_2, x)$

> **Corollary (integer invariants).** Let $d_1, d_2, x, m \in \mathbb{Z}$ with
> $4m = d_1 d_2 - x^2$ and $m \neq 0$, write $d_i = p^{2w_i} D_i$ ($w_i \ge 0$) with
> $D_i$ of type $t_i$ at $p$ (for odd $p$: $\bigl(\frac{D_i}{p}\bigr) = -1, +1$, or
> $p \mid D_i, p^2 \nmid D_i$; for $p = 2$: $D_i \equiv 5 \pmod 8$, $1 \pmod 8$, or
> $8, 12 \pmod{16}$). For any $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ with
> $\operatorname{disc}\tau_i = d_i$ and
> $2\operatorname{tr}(\tau_1\tau_2) - \operatorname{tr}\tau_1\operatorname{tr}\tau_2 = x$,
> we have $\det(\tau_1\tau_2 - \tau_2\tau_1) = m$ and
> $$\#\{v \in T_p : \tau_1 \text{ and } \tau_2 \text{ are optimally embedded at } v\}
>   = N_p(t_1, w_1;\, t_2, w_2;\, v_p(m)).$$

*Proof.* Set $x(\tau_1, \tau_2) = 2\operatorname{tr}(\tau_1\tau_2) - \operatorname{tr}\tau_1\operatorname{tr}\tau_2$
and $e_i = 2\tau_i - \operatorname{tr}\tau_i$. By Cayley-Hamilton,
$e_i^2 = \operatorname{disc}\tau_i$; trace-zero matrices satisfy $ab + ba = \operatorname{tr}(ab)$,
giving $e_1 e_2 + e_2 e_1 = 2 x(\tau_1, \tau_2)$; and expanding
$-4 R(q_1, q_2) = \operatorname{disc}\tau_1\,\operatorname{disc}\tau_2 - x(\tau_1, \tau_2)^2$
gives $4\det(\tau_1\tau_2 - \tau_2\tau_1) = d_1 d_2 - x^2 = 4m$ in $\mathbb{Z}_p$ (so $4$
cancels even at $p = 2$). Divisibility of integers by $p^n$ coincides in $\mathbb{Z}$ and
$\mathbb{Z}_p$, translating the type conditions directly into the Kronecker symbol
$\chi_p(D_i)$ of [notation](notation.md), (N11) (every fundamental discriminant admits a
valid type at every prime). Theorem 3 then concludes. $\square$

## Evidence

`scripts/audit_tree_dictionary.py` tests Theorem 3 on 3,987 random pairs of integer
matrices across $p \in \{2, 3, 5, 7\}$, covering every type pair and position with zero
mismatches.

Five concrete matrix instances witness satisfiability for every type at both odd $p$ and
$p = 2$ (writing $J_c = \begin{pmatrix} 0 & -c \\ 1 & 0 \end{pmatrix}$):
at $p = 3$, $(J_1, J_2)$ ($\mathsf{V}/\mathsf{L}$, $w = (0, 0)$, $m = -1$, count $1$),
$(J_9, J_2)$ ($\mathsf{V}/\mathsf{L}$, $w = (1, 0)$, $m = -49$, count $1$), and
$\bigl(\begin{smallmatrix} 0 & 0 \\ 0 & 1 \end{smallmatrix}, \begin{smallmatrix} 0 & 3 \\ 3 & 1 \end{smallmatrix}\bigr)$
($\mathsf{L}/\mathsf{L}$, $w = (0, 0)$, $m = 9$, count $3$); at $p = 2$, $(J_1, J_2)$
($\mathsf{E}/\mathsf{E}$, $w = (0, 0)$, $m = -1$, count $1$) and
$\bigl(J_1, \begin{smallmatrix} 1 & -2 \\ 1 & 0 \end{smallmatrix}\bigr)$
($\mathsf{E}/\mathsf{L}$, $w = (0, 0)$, $m = -2$, count $2$).

## Appendix: Lean correspondence

All declarations below are proved under `singular_moduli/QuadraticOrder/Extensions/LatticeTree/`:
`Optimal.lean` (rows 1-6), `Basis.lean` (Step 1), `Height.lean` (Step 2), `LocalStep.lean`
(Step 3), `OptimalHeight.lean` (Step 4), `HeightLocus.lean` (Theorem 2), `Resultant.lean`
(Step 5), `Position.lean` (Step 6), `Diagonal.lean` and `LineLine.lean` (*Two lines*),
`Dictionary.lean` (Theorem 3), and `Invariants.lean` (*In terms of $(d_1, d_2, x)$*).
The formalization begins with integral matrices in $M_2(\mathbb{Z}_p)$ (the reduction from
integral elements of $M_2(\mathbb{Q}_p)$ stays in prose). The five concrete instances in
the Evidence section are proved in `QuadraticOrder/Extensions/LatticeTree/Examples.lean`
via `ncard_setOf_isOptimalAt_*`.
`QuadraticOrder.treeDictionary` proves `QuadraticOrder.TreeDictionary`, and the clean
statement to cite is `QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor` (plus
`QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant` for integers).

| Statement | Lean |
|---|---|
| optimal embedding | `QuadraticOrder.IsOptimalAt` |
| discriminant, type | `QuadraticOrder.matrixDisc`, `QuadraticOrder.IsFundamentalAt` |
| hypothesis of Theorem 1 for one matrix | `QuadraticOrder.HasLocus` |
| Theorem 1 | `QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor_of_inPosition` |
| Theorems 2 and 3 packaged / count | `QuadraticOrder.TreeDictionary`, `QuadraticOrder.treeDictionary`, `QuadraticOrder.ncard_setOf_isOptimalAt_eq_localFactor_of_treeDictionary` |
| (1.1) basis, determinant | `LatticeVertex.basis`, `LatticeVertex.mem_lattice_iff`, `det_basis_fin`, `det_basis_inf`, `exists_det_basis`, `det_basis_sq` |
| directions, $E_P$, $\nu_P(v)$ | `Option (ZMod p)`, `QuadraticOrder.dirMatrix`, `LatticeVertex.child`, `LatticeVertex.nbr` |
| (1.2)-(1.4) | `LatticeVertex.adj_nbr`, `nbr_injective`, `range_nbr`, `adj_iff_exists_nbr`, `basis_child`, `basis_mul_dirMatrix`, `exists_dirMatrix_mul_eq`, `exists_nbr_basis_eq` |
| scalar modulo $p^k$, content, height | `QuadraticOrder.IsScalarMod`, `content`, `content_eq_of`, `isScalarMod_content`, `localMatrix`, `height` |
| (2.1)-(2.2) change of basis and non-scalarity | `conj_apply_one_zero`, `conj_apply_diag`, `conj_apply_zero_one`, `IsScalarMod.conj`, `isScalarMod_conj_iff`, `isScalarMod_pow_smul`, `isScalarMod_smul_conj_iff`, `matrixDisc_conj`, `eq_zero_of_forall_pow_dvd`, `exists_not_isScalarMod_of_ne_smul_one`, `exists_not_isScalarMod_of_matrixDisc_ne_zero`, `exists_not_isScalarMod_localMatrix`, `height_eq_of_basis` |
| primitive form, (2.3)-(2.5) | `HasForm`, `exists_hasForm`, `exists_hasForm_localMatrix`, `HasForm.content_eq`, `HasForm.height_eq`, `matrixDisc_localMatrix`, `HasForm.disc_localMatrix`, `dirVal`, `dirDer`, `dirThd`, `dirDer_sq_sub`, `dvd_of_dvd_dir`, `HasForm.isScalarMod_conj_dirMatrix`, `conj_dirMatrix_localMatrix`, `height_nbr_eq`, `height_nbr_of_not_dvd`, `height_nbr_of_dvd`, `height_nbr_of_sq_dvd` |
| (3.1)-(3.6) roots and Step 3(a)-(c) | `resVal`, `resDer`, `toZMod_dirVal`, `toZMod_dirDer`, `dvd_dirVal_iff`, `dvd_dirDer_iff`, `IsDiscAt`, `isDiscAt_disc`, `IsDiscAt.pow_mul`, `IsFundamentalAt.isDiscAt`, `IsFundamentalAt.ne_sq_mul`, `IsFundamentalAt.ne_zero`, `dvd_dirDer_of_dvd_disc`, `not_dvd_dirDer_of_not_dvd_disc`, `resVal_unique`, `eq_of_dvd_dirVal`, `exists_resVal_eq_zero`, `exists_resVal_eq_zero_two`, `exists_dvd_dirVal`, `exists_disc_eq_of_sq_dvd`, `sq_dvd_dirVal`, `two_dvd_or_two_dvd_sub_one`, `four_dvd_sq_or`, `eight_dvd_sq_sub_one`, `not_dvd_dirVal_of_vertex`, `exists_pair_resVal_of_ne_two`, `exists_pair_resVal_two`, `ncard_setOf_dvd_dirVal`, `height_le`, `exists_adj_height_eq_add_one`, `exists_setOf_adj_height_eq` |
| (4.1)-(4.3) and Theorem 2 | `forall_exists_mulVec_eq_iff`, `LatticeVertex.forall_mem_lattice_iff`, `pow_level_dvd_localMatrix_zero`, `isOptimalAt_iff_height_eq_zero`, `not_isOptimalAt_smul_one`, `heightLocus`, `isLocus_heightLocus`, `height_eq_sub_distTo`, `height_eq_zero_iff_distTo_eq`, `hasLocus_heightLocus` |
| (5.1)-(5.6) resultant and key identity | `formRes`, `det_comm_eq_neg_formRes`, `det_comm_swap`, `conj_mul_conj`, `det_comm_conj`, `formRes_comm`, `formRes_mul`, `formRes_swap`, `formRes_translate`, `formRes_dir`, `formRes_eq_add`, `formRes_eq_sq_add`, `dvd_formRes`, `dvd_formRes_sub_mul`, `dvd_formRes_sub_sq`, `sq_dvd_formRes`, `formRes_zero_left`, `dvd_formRes_of_dvd_dirVal`, `dvd_dirVal_of_dvd_formRes`, `sq_dvd_formRes_of_dvd_dir`, `not_dvd_eval_of_vertex`, `not_dvd_formRes_of_vertex`, `det_comm_localMatrix`, `det_comm_mul_pow_level`, `formRes_ne_zero`, `valuation_det_comm_add`, `valuation_det_comm`, `pow_dvd_formRes_iff` |
| (6.1)-(6.5) and position | `HasForm.disc_eq_of_mem_heightLocus`, `HasForm.nbr_mem_heightLocus_iff`, `exists_forms_of_mem_inter`, `HasForm.dvd_dir_of_height_nbr`, `position_of_disjoint`, `two_mul_le_valuation_of_mem_inter`, `inter_eq_singleton_of_valuation_eq`, `IsLocus.eq_singleton_of_mem`, `IsLocus.eq_pair_of_mem`, `IsFundamentalAt.dvd_of_edge`, `exists_dvd_dirVal_of_ne_vertex`, `exists_dvd_dir_of_edge`, `false_of_vertex_of_ne_vertex`, `heightLocus_subset_of_edge`, `add_two_le_valuation_of_edge_edge`, `inPosition_heightLocus` |
| *Two lines* and Theorem 3 | `IsBasisAt`, `isBasisAt_basis_mul`, `IsBasisAt.mul_right`, `IsBasisAt.exists_nbr`, `IsBasisAt.height_eq`, `rayMatrix`, `swapMatrix`, `rayMatrix_zero`, `rayMatrix_succ`, `isUnit_det_swapMatrix`, `conj_mul_eq_conj_conj`, `IsBasisAt.exists_ray`, `HasForm.isScalarMod_conj_rayMatrix`, `HasForm.content_conj_rayMatrix`, `content_conj_rayMatrix_of_right`, `content_conj_rayMatrix_of_left`, `IsBasisAt.height_eq_of_ray`, `height_eq_of_ray_of_right`, `height_eq_of_ray_of_left`, `height_eq_iff_of_ray`, `HasForm.conj_swapMatrix`, `isUnit_iff_not_dvd`, `pow_dvd_iff_le_valuation`, `valuation_eq_zero_of_not_dvd`, `IsFundamentalAt.not_dvd_of_line`, `dirVecX`, `dirVecY`, `form_dirVec`, `exists_dirVal_add_eq_zero`, `isUnit_det_dirVec`, `HasForm.exists_conj_diagonal`, `det_conj_mul_conj_sub`, `det_mul_sub_mul_of_diagonal`, `exists_hasForm_localMatrix_of_height_eq`, `HasForm.exists_conj_of_isUnit_det`, `exists_int_seq_of_rays`, `ncard_heightLocus_inter_of_line_line`, `inPosition_heightLocus_valuation`, `ncard_setOf_isOptimalAt_eq_localFactor` |
| integer invariants corollary | `pairInvariant`, `pairInvariant_comm`, `two_smul_sub_trace_sq`, `two_smul_sub_trace_mul_add`, `pairInvariant_eq`, `trace_sq_sub_four_mul_det`, `neg_four_mul_formRes`, `four_mul_det_comm`, `four_mul_det_comm_matrixDisc`, `natCast_dvd_intCast_iff`, `two_pow_dvd_intCast_sub_iff`, `valuation_intCast`, `IsFundamentalAtInt`, `isFundamentalAt_intCast_iff`, `isFundamentalAtInt_vertex_iff`, `isFundamentalAtInt_line_iff`, `IsFundamentalAtInt.kroneckerAtPrime_eq_zero`, `isFundamentalAtInt_edge_iff`, `IsFundamentalDiscriminant.exists_isFundamentalAtInt`, `det_comm_eq_intCast`, `ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant` |
