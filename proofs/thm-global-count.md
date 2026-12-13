# thm-global-count — The count for two discriminants, and Theorem F from its cited inputs

**Result class:** research layer, part of the answer to Question 3.0.1
(`proofs/q-3-0-1.md`: Definition 1, Theorem F and Part 7). Not a statement of the thesis.
This document connects the count of `proofs/thm-tree-dictionary.md`, which is a statement
about two matrices over $\mathbb{Z}_p$, with the formula of Theorem F, which is a
statement about two discriminants.

**Status.** Proved in Lean: Propositions 1, 3, 4 and Theorem 2 in
`Extensions/GlobalCount.lean`, Theorem 5 in `Extensions/TheoremF.lean`; the table at the
end lists the declarations. Theorem 5 is an implication: it is stated for an abstract
system of data satisfying the statements (F1)–(F4) below, which are quoted from the
literature. Those four statements are hypotheses of Theorem 5 (in Lean, fields of a
structure); they are argued in `proofs/q-3-0-1.md`, Part 7, and they are not formalized.
Theorem F itself — the statement about $J(d_1, d_2)$ — is therefore not proved in Lean.

## Statement

Throughout, $p$ and $\ell$ are primes and $v_p(n)$ is the exponent of $p$ in a nonzero
integer $n$. The lattice tree $T_p$, the notion of a matrix $\tau \in M_2(\mathbb{Z}_p)$
*optimally embedded at* a vertex of $T_p$, the discriminant
$\operatorname{disc}\tau = (\operatorname{tr}\tau)^2 - 4\det\tau$ and the invariant
$x(\tau_1, \tau_2) = 2\operatorname{tr}(\tau_1\tau_2) - \operatorname{tr}\tau_1\operatorname{tr}\tau_2$
of a pair of matrices are those of `proofs/thm-tree-dictionary.md`. The number
$N_p(t_1, w_1;\, t_2, w_2;\, \mu)$ is the local factor of Definition 1 of
`proofs/q-3-0-1.md`, in the closed form of Theorem B there, which is proved in
`proofs/thm-tree-count.md`.

**Types of integers.** As in the corollary of `proofs/thm-tree-dictionary.md`, an integer
$D$ is *of type* $\mathsf{V}$, $\mathsf{L}$, $\mathsf{E}$ *at* $p$ if, for odd $p$,
respectively $\bigl(\frac{D}{p}\bigr) = -1$; $\bigl(\frac{D}{p}\bigr) = 1$; $p \mid D$ and
$p^2 \nmid D$; and, for $p = 2$, if $D \equiv 5 \pmod 8$; $D \equiv 1 \pmod 8$;
$D \equiv 8$ or $12 \pmod{16}$. Let $\chi_p(D)$ be the Legendre symbol
$\bigl(\frac{D}{p}\bigr)$ for odd $p$, and for $p = 2$ the number $1$, $-1$, $0$ according
as $D \equiv 1 \pmod 8$, $D \equiv 5 \pmod 8$, or neither.

**The local data of a discriminant.** Let $d$ be an integer with $d \equiv 0$ or
$1 \pmod 4$, $d \ne 0$. For a prime $p$ put
$$w_p(d) := \max\bigl\{k \ge 0 : p^{2k} \mid d \ \text{ and } \ d/p^{2k} \equiv 0, 1 \ (\mathrm{mod}\ 4)\bigr\},
  \qquad d^{(p)} := d/p^{2w_p(d)},$$
and let the *type of $d$ at $p$* be
$$t_p(d) := \mathsf{V},\ \mathsf{E},\ \mathsf{L} \quad\text{according as}\quad
  \chi_p\bigl(d^{(p)}\bigr) = -1,\ 0,\ 1.$$
The set of which $w_p(d)$ is the maximum contains $0$ and is bounded by $v_p(d)/2$. For
the discriminant $d = Df^2$ of a quadratic order of conductor $f$ these are the
conductor exponent $w(p) = v_p(f)$ and the type $t(p)$ of `proofs/q-3-0-1.md`, and
$d^{(p)}$ is the discriminant of the smallest order containing $\mathcal{O}_d$ that is
maximal at $p$ (Proposition 1 (3)).

> **Proposition 1 (the local data of a discriminant).** Let $d \ne 0$ be an integer with
> $d \equiv 0, 1 \pmod 4$, let $p$ be a prime, and put $w = w_p(d)$, $\tilde d = d^{(p)}$.
>
> 1. $d = p^{2w}\tilde d$, and $\tilde d \equiv 0, 1 \pmod 4$.
> 2. The integer $\tilde d$ is of type $t_p(d)$ at $p$.
> 3. If $d = Df^2$ with $D$ a fundamental discriminant and $f \ne 0$ an integer, then
>    $w = v_p(f)$.

> **Theorem 2 (the count for two discriminants).** Let $d_1, d_2$ be integers with
> $d_i \equiv 0, 1 \pmod 4$, and let $x$ be an integer with $x^2 < d_1d_2$ and
> $x \equiv d_1d_2 \pmod 2$. Then $d_1d_2 - x^2$ is a positive multiple of $4$; put
> $m = (d_1d_2 - x^2)/4$. Let $p$ be a prime and let
> $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ be any two matrices with
> $\operatorname{disc}\tau_i = d_i$ and $x(\tau_1, \tau_2) = x$. Then
> $$\#\{v \in T_p : \tau_1 \text{ and } \tau_2 \text{ are optimally embedded at } v\}
>   = N_p\bigl(t_p(d_1), w_p(d_1);\, t_p(d_2), w_p(d_2);\, v_p(m)\bigr).$$
> If $p \nmid m$, this number is $1$.

> **Proposition 3 (the local factor for $\mu = 0$).** For all types $t_1, t_2$ and all
> $w_1, w_2 \ge 0$,
> $$N_p(t_1, w_1;\, t_2, w_2;\, 0) = 1,$$
> except when $p = 2$, $t_1 = t_2 = \mathsf{L}$ and $w_1 = w_2 = 0$; in that case no
> position is defined and the value is $0$.

The fourth statement is about the formula by which the Hilbert symbol enters
Definition 1 and Theorem F. For nonzero integers $a = p^\alpha u$ and $b = p^\beta v$,
with $u$ and $v$ prime to $p$, put
$$(a, b)_p := (-1)^{\alpha\beta(p-1)/2}\Bigl(\frac{u}{p}\Bigr)^{\beta}\Bigl(\frac{v}{p}\Bigr)^{\alpha}
  \quad (p \text{ odd}), \qquad
  (a, b)_2 := (-1)^{\varepsilon(u)\varepsilon(v) + \alpha\,\omega(v) + \beta\,\omega(u)},$$
where $\varepsilon(u) = (u-1)/2$ and $\omega(u) = (u^2-1)/8$ for an odd integer $u$.

> **Proposition 4 (the Hilbert symbol, from its formula).** Let $a$, $b$, $c$ be nonzero
> integers.
>
> 1. $(a, b)_p = \pm 1$, and $(a, b)_p = (b, a)_p$.
> 2. $(ac^2, b)_p = (a, b)_p$ and $(a, bc^2)_p = (a, b)_p$.
> 3. If $p$ is odd and divides neither $a$ nor $b$, then $(a, b)_p = 1$.

These are properties of the formula. That the formula computes the Hilbert symbol — that
$(a, b)_p = 1$ exactly when $z^2 = ax^2 + by^2$ has a nonzero solution in
$\mathbb{Q}_p$ — is not used in this document.

**Theorem F and its inputs.** Let $d_1, d_2$ be discriminants of imaginary quadratic
orders: negative integers $\equiv 0, 1 \pmod 4$. Let $\ell$ be a prime, and put
$$s_i = w_\ell(d_i), \qquad \tilde d_i = d_i^{(\ell)} = d_i\,\ell^{-2s_i}, \qquad
  \delta_i = \begin{cases} 1 & t_\ell(d_i) = \mathsf{E},\\ 0 & \text{otherwise.}\end{cases}$$
Let $\tilde X$ be the set of the integers $\tilde x$ with
$\tilde x^2 < \tilde d_1\tilde d_2$ and $\tilde x \equiv \tilde d_1\tilde d_2 \pmod 2$;
it is finite. For $\tilde x \in \tilde X$ put
$$\tilde m = \frac{\tilde d_1\tilde d_2 - \tilde x^2}{4}, \qquad
  x = \ell^{s_1+s_2}\,\tilde x, \qquad m = m_x = \frac{d_1d_2 - x^2}{4}.$$
We call $\tilde x \in \tilde X$ a *supersingular index* if $\ell$ is the only prime $p$
with $(\tilde d_1, -\tilde m)_p = -1$, and moreover $\ell \mid \tilde m$,
$t_\ell(d_1) \ne \mathsf{L}$ and $t_\ell(d_2) \ne \mathsf{L}$. (For the last three
conditions see the Remarks.) Let $H$ be the term of Theorem F:
$H = \tfrac{4}{\#\mathcal{O}_d^\times}\,\#\operatorname{Pic}(\mathcal{O}_d)$, with $d$
the one of $d_1, d_2$ of smaller absolute value, if $d_1/d_2 = \ell^{2k}$ with $k \ne 0$,
and $H = 0$ otherwise; and let $I_\ell(\delta_1, s_1;\, \delta_2, s_2;\, \mu)$ be the
factor at $\ell$ defined before Theorem F in `proofs/q-3-0-1.md`. For a triple
$(d_1, d_2, x)$ and a prime $p$, the factor $N_p(m_x)$ of Definition 1 is
$N_p\bigl(t_p(d_1), w_p(d_1);\, t_p(d_2), w_p(d_2);\, v_p(m_x)\bigr)$ if
$(d_1, -m_x)_p = 1$, and $0$ otherwise.

Theorem F of `proofs/q-3-0-1.md` says that
$$v_\ell\bigl(J(d_1, d_2)^{8/(W_1W_2)}\bigr) = H + \sum_{\tilde x}
  I_\ell\bigl(\delta_1, s_1;\, \delta_2, s_2;\, v_\ell(\tilde m)\bigr)
  \prod_{p \mid \tilde m,\ p \ne \ell} N_p(m), \tag{F}$$
the sum over the supersingular indices. Its proof there has two layers. One is geometry
taken from the literature: the valuation is a sum of intersection numbers in deformation
spaces, the pairs of embeddings are counted through maximal orders of a quaternion
algebra, a maximal order is a family of local maximal orders, and the intersection
number is given by the Gross–Keating formula. The other is the arithmetic that turns
these statements into the explicit right-hand side of (F). The next definition isolates
the first layer as four properties, (F1)–(F4), of a rational number and two functions;
Theorem 5
is the second layer.

> **Definition (inputs for Theorem F).** A *system of inputs for Theorem F* for
> $(d_1, d_2, \ell)$ consists of a rational number $\nu$ and two functions
> $n, \iota : \tilde X \to \mathbb{Z}_{\ge 0}$ with the following properties.
>
> - **(F1) Reduction.** $\nu = H + \sum_{\tilde x \in \tilde X} \iota(\tilde x)\,n(\tilde x)$.
> - **(F2) The algebra.** $n(\tilde x) = 0$ if $\tilde x$ is not a supersingular index.
> - **(F3) Local–global.** If $\tilde x$ is a supersingular index, there are, for every
>   prime $p \ne \ell$, two matrices $\tau_{1,p}, \tau_{2,p} \in M_2(\mathbb{Z}_p)$ with
>   $\operatorname{disc}\tau_{i,p} = d_i$ and $x(\tau_{1,p}, \tau_{2,p}) = x$, such that
>   $$n(\tilde x) = \prod_{p \ne \ell} c_p, \qquad
>     c_p := \#\{v \in T_p : \tau_{1,p} \text{ and } \tau_{2,p} \text{ are optimally embedded at } v\}.$$
>   (By Theorem 2, $c_p = 1$ for $p \nmid m$, so the product is finite.)
> - **(F4) The intersection number.** If $\tilde x$ is a supersingular index, then
>   $\iota(\tilde x) = I_\ell\bigl(\delta_1, s_1;\, \delta_2, s_2;\, v_\ell(\tilde m)\bigr)$.

In `proofs/q-3-0-1.md` the three objects are the following: $\nu$ is
$v_\ell\bigl(J(d_1, d_2)^{8/(W_1W_2)}\bigr)$; $n(\tilde x)$ is the number of maximal
orders, in the quaternion algebra generated by $\tilde\tau_1, \tilde\tau_2$ with
invariants $(\tilde d_1, \tilde d_2, \tilde x)$, that contain
$\mathbb{Z}[\tilde\tau_1, \tilde\tau_2]$ and in which the two orders $\mathcal{O}_{d_i}$
are optimally embedded away from $\ell$; and $\iota(\tilde x)$ is the intersection
number of the divisors of quasi-canonical liftings of levels $s_1$ and $s_2$ at a
supersingular point. The four properties are quoted from Part 7 of that document:

- (F1) is Steps 3, 4, 6, 7 and the paragraphs *Normalizing the count* and *From triples
  to maximal orders* of Step 5: each maximal order contributes one intersection number,
  and the pairs of embeddings with the same image, and the ordinary points, contribute
  $H$.
- (F2) is the last sentence of Step 5 with Part 3, Step 1: the algebra is the one
  ramified at $\ell$ and $\infty$ if and only if $\ell$ is the only finite prime $p$ with
  $(\tilde d_1, -\tilde m)_p = -1$, and otherwise there is no pair of embeddings with
  invariant $\tilde x$.
- (F3) is the paragraph *Counting the maximal orders* of Step 5, with Part 3, Step 1: a
  maximal order is a family of local maximal orders, at $\ell$ there is one maximal order
  and no condition, and at $p \ne \ell$ the maximal orders of $M_2(\mathbb{Q}_p)$ are the
  vertices of the tree; the local data of $(\tilde d_1, \tilde d_2, \tilde x)$ at
  $p \ne \ell$ are those of $(d_1, d_2, x)$.
- (F4) is Step 1 with Lemma G (Step 2), which rest on the cited results (QC) and (GK).

> **Theorem 5 (Theorem F from its inputs).** Let $d_1, d_2$ be discriminants of imaginary
> quadratic orders and $\ell$ a prime, and let $(\nu, n, \iota)$ be a system of inputs
> for Theorem F for $(d_1, d_2, \ell)$. Then
> $$\nu = H + \sum_{\tilde x}
>   I_\ell\bigl(\delta_1, s_1;\, \delta_2, s_2;\, v_\ell(\tilde m)\bigr)
>   \prod_{p \mid \tilde m,\ p \ne \ell} N_p(m),$$
> the sum over the supersingular indices $\tilde x$, with $N_p(m)$ the factor of
> Definition 1 for the triple $(d_1, d_2, x)$. Consequently, with
> $W_i = \#\mathcal{O}_{d_i}^\times$, the number $W_1W_2\,\nu$ is the natural number
> $W_1W_2\bigl(H + \sum_{\tilde x} I_\ell \prod_p N_p(m)\bigr)$.

## Role in the development

The corollary of `proofs/thm-tree-dictionary.md` counts the vertices at which two
matrices are optimally embedded when the discriminants are given in the form
$d_i = p^{2w_i}D_i$ with $D_i$ of a known type. Proposition 1 produces that form from
$d_i$ alone, for every prime at once, by the arithmetic that the function computing the
right-hand side of Theorem F uses; Theorem 2 is the count with these data. Proposition 3
is the reason why the product over all primes $p \ne \ell$ in (F3) is a finite product
over the primes dividing $\tilde m$, and Proposition 4 is what is needed to pass from the
Hilbert symbols of $(\tilde d_1, -\tilde m)$, which decide whether $\tilde x$ is a
supersingular index, to those of $(d_1, -m)$, which enter the factors $N_p(m)$.

Theorem 5 is the form in which Theorem F enters the formalization. The left-hand side
of (F) cannot be defined there: the library has neither singular moduli nor class
polynomials. So the geometric statements are made hypotheses, as the four properties of
a system of inputs, and what is proved is that they imply (F) with its explicit
right-hand side — the function that `proofs/q-3-0-1.md`, section *Evidence*, compares
with resultants of class polynomials.

## Proof

### Proposition 1

(1) By the definition of $w$, the power $p^{2w}$ divides $d$, and
$\tilde d = d/p^{2w} \equiv 0, 1 \pmod 4$.

**(1.1) Maximality.** *If $\tilde d = p^2e$ with an integer $e$, then
$e \not\equiv 0, 1 \pmod 4$.* Indeed $p^{2(w+1)}$ divides $d$, with quotient $e$; if $e$
were $\equiv 0, 1 \pmod 4$, the number $w + 1$ would belong to the set of which $w$ is
the maximum.

(2) We determine the type of $\tilde d$ and compare it with $\chi_p(\tilde d)$.

Let $p$ be odd. If $p \nmid \tilde d$, the Legendre symbol
$\bigl(\frac{\tilde d}{p}\bigr) = \chi_p(\tilde d)$ is $1$ or $-1$, and $\tilde d$ is of
type $\mathsf{L}$, resp. $\mathsf{V}$. If $p \mid \tilde d$, then $p^2 \nmid \tilde d$:
otherwise $\tilde d = p^2e$, and since $p^2 \equiv 1 \pmod 4$ we get
$e \equiv \tilde d \equiv 0, 1 \pmod 4$, against (1.1). So $\tilde d$ is of type
$\mathsf{E}$, and $\chi_p(\tilde d) = 0$.

Let $p = 2$. If $\tilde d$ is odd, then $\tilde d \equiv 1 \pmod 4$ by (1), so
$\tilde d \equiv 1$ or $5 \pmod 8$: it is of type $\mathsf{L}$, resp. $\mathsf{V}$, and
$\chi_2(\tilde d) = 1$, resp. $-1$. If $\tilde d$ is even, then
$\tilde d \equiv 0 \pmod 4$ by (1), say $\tilde d = 4e$, and $e \equiv 2, 3 \pmod 4$ by
(1.1). So $\tilde d \equiv 8$ or $12 \pmod{16}$: it is of type $\mathsf{E}$, and
$\chi_2(\tilde d) = 0$ because $\tilde d$ is even.

In each case $\tilde d$ has a type, and it is the one that $t_p(d)$ reads off
$\chi_p(\tilde d)$.

(3) Let $d = Df^2$ and write $f = p^ag$ with $p \nmid g$, so that $d = p^{2a}E$ with
$E := Dg^2$. We use three properties of $E$. First, $E \equiv 0, 1 \pmod 4$: this holds
for $D$, and $g^2 \equiv 0, 1 \pmod 4$. Second, if $p$ is odd then $p^2 \nmid E$,
because $p^2 \nmid D$ ($D$ or $D/4$ is squarefree) and $p \nmid g$. Third, if $p = 2$
and $E$ is even, then $E/4 \equiv 2, 3 \pmod 4$: here $g$ is odd, so $D$ is even,
$D = 4k$ with $k \equiv 2, 3 \pmod 4$, and $E/4 = kg^2 \equiv k \pmod 4$ because
$g^2 \equiv 1 \pmod 4$.

Since $p^{2a} \mid d$ and $d/p^{2a} = E \equiv 0, 1 \pmod 4$, the number $a$ belongs to
the set of which $w$ is the maximum: $a \le w$. Suppose $a < w$. Then
$E = p^{2(w-a)}\tilde d$ is divisible by $p^2$, so $p = 2$ by the second property, and
$E/4 = 4^{w-a-1}\tilde d$ is $\equiv 0, 1 \pmod 4$: it is $\tilde d$ or a multiple of
$4$. This contradicts the third property. Hence $w = a = v_p(f)$. $\square$

### Proposition 3

We evaluate the closed form of Theorem B of `proofs/q-3-0-1.md` at $\mu = 0$. In its
notation $n = -2(w_1 + w_2)$ and $\sigma_k(0) = 1$ for every $k$.

Suppose $w_1 + w_2 > 0$. Then $n < 0$, and we are in case (I) with $\mu = 2\xi$,
$\xi = 0$, so $N_p = B + S_1 + S_2$. If $w_1$ and $w_2$ are both positive,
$\xi/2 = 0 < \min(w_1, w_2)$ and $B = \sigma_2(0) = 1$. If one of them is zero, say
$w_i = 0 < w_j$, then $\xi/2 = w_i < w_j$ and $B = \sigma_{1 + a_i}(0) = 1$. The terms
$S_i$ vanish, because their conditions $\xi = 2w_i + 1$ and $\xi > 2w_i$ fail for
$\xi = 0$. So $N_p = 1$.

Suppose $w_1 = w_2 = 0$. Then $n = 0$, and we are in case (II). If $p = 2$ and both types
are $\mathsf{L}$, no position is defined and $N_p = 0$. Otherwise
$N_p = \sigma_{a_1 + a_2}(0) + S'_1 + S'_2 = 1$, the terms $S'_i$ being zero because
their conditions require $w_j > w_i$. $\square$

### Theorem 2

*The number $m$.* If $d_1d_2$ is odd, both $d_i$ are odd, hence $\equiv 1 \pmod 4$, and
$x$ is odd, so $d_1d_2 \equiv 1 \equiv x^2 \pmod 4$. If $d_1d_2$ is even, one of the
$d_i$ is even, hence divisible by $4$, and $x$ is even, so $4$ divides both $d_1d_2$ and
$x^2$. In both cases $4 \mid d_1d_2 - x^2$, and this number is positive by hypothesis.
So $m$ is a positive integer and $4m = d_1d_2 - x^2$. Moreover $d_1d_2 > x^2 \ge 0$, so
$d_1$ and $d_2$ are not zero.

*The count.* By Proposition 1, $d_i = p^{2w_i}\tilde d_i$ with $w_i = w_p(d_i)$ and
$\tilde d_i = d_i^{(p)}$ an integer of type $t_p(d_i)$ at $p$. The corollary of
`proofs/thm-tree-dictionary.md` (integer invariants), applied with $D_i = \tilde d_i$
and with the nonzero integer $m$, gives the count.

*The case $p \nmid m$.* Then $v_p(m) = 0$, and by Proposition 3 the count is $1$ unless
$p = 2$, both types are $\mathsf{L}$ and $w_1 = w_2 = 0$. In that case
$d_i = \tilde d_i$ and $\chi_2(d_i) = 1$, that is, $d_i \equiv 1 \pmod 8$. Then $d_1d_2$
is odd, so $x$ is odd and $x^2 \equiv 1 \pmod 8$. Hence
$4m = d_1d_2 - x^2 \equiv 0 \pmod 8$ and $m$ is even, which is excluded by
$2 \nmid m$. $\square$

### Proposition 4

Write $a = p^\alpha u$ and $b = p^\beta v$ with $u, v$ prime to $p$.

(1) The Legendre symbol of an integer prime to $p$ is $\pm 1$, so $(a, b)_p$ is a product
of numbers $\pm 1$. The formulas are unchanged when $(\alpha, u)$ and $(\beta, v)$ are
exchanged.

(2) By the symmetry it is enough to treat $(ac^2, b)_p$. Write $c = p^\gamma c'$ with
$p \nmid c'$. Then $ac^2 = p^{\alpha + 2\gamma}\,uc'^2$, and $uc'^2$ is prime to $p$. So
the symbol $(ac^2, b)_p$ is given by the formula for $(a, b)_p$ with $\alpha$ replaced
by $\alpha + 2\gamma$ and $u$ by $uc'^2$, and we check that neither replacement changes
its value.

Let $p$ be odd. The formula depends on $\alpha$ only through its parity, and
$\bigl(\frac{uc'^2}{p}\bigr) = \bigl(\frac{u}{p}\bigr)\bigl(\frac{c'}{p}\bigr)^2 = \bigl(\frac{u}{p}\bigr)$,
because the Legendre symbol is multiplicative and $\bigl(\frac{c'}{p}\bigr) = \pm 1$.

Let $p = 2$. The exponent $\varepsilon(u)\varepsilon(v) + \alpha\,\omega(v) + \beta\,\omega(u)$
matters only modulo $2$. Replacing $\alpha$ by $\alpha + 2\gamma$ changes it by an even
number. The odd integer $c'$ has $c'^2 \equiv 1 \pmod 8$, so $u' := uc'^2 \equiv u \pmod 8$.
The parity of $\varepsilon(u) = (u-1)/2$ depends only on $u$ modulo $4$. The parity of
$\omega(u) = (u^2-1)/8$ depends only on $u$ modulo $8$: if $u' = u + 8k$ then
$u'^2 = u^2 + 16(ku + 4k^2)$, so $\omega(u') = \omega(u) + 2(ku + 4k^2)$. Hence the
exponent keeps its parity.

(3) Here $\alpha = \beta = 0$, and every factor of the formula for odd $p$ is $1$.
$\square$

### Theorem 5

Let $\tilde x \in \tilde X$. We first relate the triple $(d_1, d_2, x)$ to
$(\tilde d_1, \tilde d_2, \tilde x)$, then evaluate the term
$\iota(\tilde x)\,n(\tilde x)$ of (F1).

**Step 1. The triple $(d_1, d_2, x)$.** By Proposition 1 (1), applied at the prime
$\ell$, $d_i = \ell^{2s_i}\tilde d_i$ and $\tilde d_i \equiv 0, 1 \pmod 4$. Put
$\lambda = \ell^{s_1+s_2}$, so that $x = \lambda\tilde x$ and
$d_1d_2 = \lambda^2\,\tilde d_1\tilde d_2$. Then
$$x^2 = \lambda^2\tilde x^2 < \lambda^2\,\tilde d_1\tilde d_2 = d_1d_2, \qquad
  x = \lambda\tilde x \equiv \lambda\,\tilde d_1\tilde d_2 \equiv \lambda^2\,\tilde d_1\tilde d_2 = d_1d_2 \pmod 2,$$
because $\lambda \equiv \lambda^2 \pmod 2$. So $x$ satisfies the hypotheses of Theorem 2
for $(d_1, d_2)$, as $\tilde x$ does for $(\tilde d_1, \tilde d_2)$. By Theorem 2,
$\tilde m$ and $m$ are positive integers, and
$$4m = d_1d_2 - x^2 = \lambda^2\bigl(\tilde d_1\tilde d_2 - \tilde x^2\bigr) = 4\lambda^2\tilde m,
  \qquad\text{that is,}\qquad m = \ell^{2(s_1+s_2)}\,\tilde m.$$
In particular a prime $p \ne \ell$ divides $m$ if and only if it divides $\tilde m$.

**Step 2. Indices that are not supersingular.** If $\tilde x$ is not a supersingular
index, $n(\tilde x) = 0$ by (F2). The term $\iota(\tilde x)\,n(\tilde x)$ of (F1) is
zero, and $\tilde x$ does not occur in the sum of the theorem.

**Step 3. The number of maximal orders.** Let $\tilde x$ be a supersingular index, and
let $\tau_{1,p}, \tau_{2,p}$ and $c_p$ be as in (F3). By Step 1, Theorem 2 applies to
$(d_1, d_2, x)$ and to the pair $(\tau_{1,p}, \tau_{2,p})$, for every prime $p \ne \ell$:
$$c_p = N_p\bigl(t_p(d_1), w_p(d_1);\, t_p(d_2), w_p(d_2);\, v_p(m)\bigr),
  \qquad\text{and}\qquad c_p = 1 \ \text{ if } p \nmid m.$$
By Step 1 the primes $p \ne \ell$ dividing $m$ are those dividing $\tilde m$. So the
product in (F3) is the finite product
$$n(\tilde x) = \prod_{p \mid \tilde m,\ p \ne \ell}
  N_p\bigl(t_p(d_1), w_p(d_1);\, t_p(d_2), w_p(d_2);\, v_p(m)\bigr).$$

**Step 4. The Hilbert symbols.** Let $p \ne \ell$ be a prime dividing $\tilde m$. By
Proposition 4 (2), applied in each argument,
$$(d_1, -m)_p = \bigl(\tilde d_1\,(\ell^{s_1})^2,\ -\tilde m\,(\ell^{s_1+s_2})^2\bigr)_p
  = (\tilde d_1, -\tilde m)_p.$$
Since $\tilde x$ is a supersingular index and $p \ne \ell$, this number is not $-1$; by
Proposition 4 (1) it is $1$. So the factor of Step 3 at $p$ is the factor $N_p(m)$ of
Definition 1 for the triple $(d_1, d_2, x)$.

**Step 5. Conclusion.** For a supersingular index, Steps 3 and 4 and (F4) give
$$\iota(\tilde x)\,n(\tilde x) = I_\ell\bigl(\delta_1, s_1;\, \delta_2, s_2;\, v_\ell(\tilde m)\bigr)
  \prod_{p \mid \tilde m,\ p \ne \ell} N_p(m).$$
With Step 2, the sum in (F1) is the sum of the theorem. The last assertion follows by
multiplying by $W_1W_2$: the number $W_1W_2H$ is zero or $4W'\,\#\operatorname{Pic}(\mathcal{O}_d)$,
with $W'$ the unit count of the discriminant of larger absolute value. $\square$

## Remarks

**What Theorem 5 does and does not contain.** Theorem 5 is an implication. Its
hypotheses (F1)–(F4) are statements about elliptic curves and quaternion algebras; they
are argued in `proofs/q-3-0-1.md`, Part 7, from the cited results (QC), (GK), (D), (C)
listed there, and nothing in this document or in its Lean counterpart proves them.
In particular the system of inputs of `proofs/q-3-0-1.md` — the actual valuation, numbers
of orders and intersection numbers — is not constructed; that *some* system of inputs
exists is shown in the next remark. What Theorem 5 adds to Part 7
is a complete verification of the arithmetic between those statements and the explicit
right-hand side: the local data, the finiteness of the product, the Hilbert symbols,
and the passage from $(\tilde d_1, \tilde d_2, \tilde x)$ to $(d_1, d_2, x)$.

**The four properties are consistent.** The properties (F1)–(F4) can be satisfied as
soon as the matrices that (F3) asks for exist. Precisely: *let
$d_1, d_2 \equiv 0, 1 \pmod 4$ and let $\ell$ be a prime, and suppose that for every
supersingular index $\tilde x$ and every prime $p \ne \ell$ there is a pair of matrices
in $M_2(\mathbb{Z}_p)$ with invariants $(d_1, d_2, x)$. Then a system of inputs for
$(d_1, d_2, \ell)$ exists.* Indeed, put
$\iota(\tilde x) = I_\ell\bigl(\delta_1, s_1;\, \delta_2, s_2;\, v_\ell(\tilde m)\bigr)$;
let $n(\tilde x) = \prod_{p \mid \tilde m,\ p \ne \ell} N_p(m)$ if $\tilde x$ is a
supersingular index and $n(\tilde x) = 0$ otherwise; and let
$\nu = H + \sum_{\tilde x} \iota(\tilde x)\,n(\tilde x)$. Then (F1), (F2) and (F4) hold
by construction, and (F3) holds for every choice of the pairs, by Steps 3 and 4 of the
proof of Theorem 5: the product of the numbers $c_p$ is the number $n(\tilde x)$ just
defined. This system is not the one of `proofs/q-3-0-1.md`. It shows that the four
properties do not contradict each other, and it says nothing about $J(d_1, d_2)$.

The matrices exist. *At a supersingular index, $(d_1, -m)_p = 1$ for every prime
$p \ne \ell$:* by Step 4, which is valid at every prime, this symbol is
$(\tilde d_1, -\tilde m)_p$; it is $\pm 1$ by Proposition 4 (1), and it is not $-1$
because $\tilde x$ is a supersingular index. (In Lean the condition is tested only at the
primes dividing $2\tilde d_1\tilde m$, and Proposition 4 (3) gives the others.) By
Theorem 3 of `proofs/thm-local-pair.md`, which applies because $d_1 \ne 0$, $m \ne 0$ and
$4m = d_1d_2 - x^2$, a pair of matrices in $M_2(\mathbb{Z}_p)$ with invariants
$(d_1, d_2, x)$ then exists. So a system of inputs exists for all
$d_1, d_2 \equiv 0, 1 \pmod 4$ and every prime $\ell$, without any hypothesis on pairs.
The two statements in italics and this conclusion are proved in Lean; the conclusion is
in `Extensions/LocalCount.lean`, with Corollary 4 of `proofs/thm-local-pair.md`.

**The conditions defining a supersingular index.** In `proofs/q-3-0-1.md` the sum of
Theorem F is over the $\tilde x$ for which $\ell$ is the only finite prime $p$ with
$(d_1, -\tilde m)_p = -1$; by Proposition 4 (2) this is the same as the condition on
$(\tilde d_1, -\tilde m)_p$ used here. The three further conditions — $\ell \mid \tilde m$,
and $\ell$ split in neither field — are consequences of that one for an actual pair of
orders: the algebra $(\tilde d_1, -\tilde m)$ is then ramified at $\ell$, so
$\mathbb{Q}_\ell(\sqrt{d_i})$ is a field for both $i$, and the reduced discriminant
$\tilde m$ of the order $\mathbb{Z}[\tilde\tau_1, \tilde\tau_2]$ is divisible by $\ell$.
They are part of the definition because the function that computes the right-hand side
tests them. That they follow from the Hilbert condition is a statement about the Hilbert
symbol alone, with no orders in it: for $p = \ell$, the symbol $(\tilde d_1, -\tilde m)_\ell$
is $1$ if $\tilde d_1$ or $\tilde d_2$ is a square in $\mathbb{Q}_\ell$, and also if
$\ell \nmid \tilde m$. The criterion needed for this is Theorem 1 of
`proofs/thm-local-pair.md` (the symbol is $1$ exactly when $z^2 = ax^2 + by^2$ has a
nonzero solution), but the implication itself is not yet written out or proved in Lean.
Granting it, the definition agrees with the condition of Theorem F. Without it, (F2) as
stated asks slightly more than with the Hilbert condition alone — that $n(\tilde x) = 0$ also for a $\tilde x$
satisfying the Hilbert condition but not the three others — and (F3), (F4) ask slightly
less.

**The matrices in (F3).** In `proofs/q-3-0-1.md` the count at $p \ne \ell$ is made for
the orders of discriminants $\tilde d_1, \tilde d_2$ and the invariant $\tilde x$, with
the remark that the local data are those of $(d_1, d_2, x)$. In (F3) the matrices have
invariants $(d_1, d_2, x)$ directly. The two are equivalent: if
$\tilde\tau_1, \tilde\tau_2 \in M_2(\mathbb{Z}_p)$ have invariants
$(\tilde d_1, \tilde d_2, \tilde x)$, then $\ell^{s_1}\tilde\tau_1$ and
$\ell^{s_2}\tilde\tau_2$ have invariants $(d_1, d_2, x)$, and since $\ell$ is a unit of
$\mathbb{Z}_p$ they are optimally embedded at the same vertices.

**Hypotheses.** Proposition 1 (1) holds for every integer $d$ in its first assertion
(for $d \not\equiv 0, 1 \pmod 4$ the set defining $w_p(d)$ may be empty, and $w_p(d) = 0$
by convention). Theorem 2 does not assume $d_i \ne 0$ or $d_i < 0$: the hypothesis
$x^2 < d_1d_2$ gives $d_1d_2 > 0$. In Theorem 5 the negativity of $d_1, d_2$ is not used
by the proof; it is the setting of Theorem F.

**Lean formulation.** The set $\tilde X$ is the list `admissibleX d̃₁ d̃₂`; the functions
$n$ and $\iota$ are defined on all integers and constrained on that list. The pair of
matrices of (F3) at a prime $p$ is a term of the structure `LocalPair p d₁ d₂ x`, and the
index $x = \ell^{s_1+s_2}\tilde x$ is written as in the function `intersectionTerm`. The
product in (F3) is Mathlib's `finprod` over the primes $p \ne \ell$ (the type
`Nat.Primes`); its convention for a product with infinitely many factors $\ne 1$ is never
invoked, by Theorem 2. The sum of Theorem 5 is the function `intersectionSum`, which is
defined to be $0$ when $\ell$ splits in one of the fields; this agrees with the sum over
the supersingular indices because there is then no such index. The finite product over
the primes dividing $\tilde m$ is a product over the list `primeDivisors m̃`, which is
shown to have no repetition. Theorem 5 is stated for `IsDiscriminant d₁`,
`IsDiscriminant d₂`; of these hypotheses only $d_i \equiv 0, 1 \pmod 4$ is used.
Theorem 2 is stated without the hypotheses $d_i \ne 0$, which follow from
$x^2 < d_1d_2$, and Proposition 4 (2) with only the hypotheses it needs (the argument
that is multiplied by $c^2$, and $c$, are not zero). Proposition 3 is proved by
evaluating the function `localFactor`, which transcribes the closed form with one
difference of presentation: its first branch is $\mu < 2(w_1 + w_2) + e_1 + e_2$, where
$e_i = 1$ if $t_i = \mathsf{E}$, so that for $\mu = 0$ the case $w_1 = w_2 = 0$ with an
edge is evaluated there and gives $\sigma_{a_1+a_2}(0) = 1$ as in case (II).

**What is not in Lean.** The system of inputs of `proofs/q-3-0-1.md` is not constructed,
for any $(d_1, d_2, \ell)$: the three objects $\nu$, $n$, $\iota$ of that document are
not defined in the library. (The system of the remark *The four properties are
consistent* is constructed.) That the three
additional conditions of a supersingular index follow from the Hilbert condition is not
proved either (see above).

## Evidence

The right-hand side of Theorem 5 is the function `valuationFormulaRat`, and
`valuationFormula` is $W_1W_2$ times it. The comparison of this function with
resultants of class polynomials is described in `proofs/q-3-0-1.md`, section *Evidence*
(Part U of `scripts/audit_singular_moduli.py`, and the table of
`Extensions/GlobalFormulaVectors.lean`).

Two instances of Theorem 2, with the local data computed by the functions of
Proposition 1, are proved in Lean as `example`s. They concern one pair of integer
matrices,
$$\tau_1 = \begin{pmatrix} 0 & -9 \\ -8 & 0 \end{pmatrix}, \qquad
  \tau_2 = \begin{pmatrix} 0 & -1 \\ 0 & 1 \end{pmatrix}, \qquad
  d_1 = 288, \quad d_2 = 1, \quad x = 16, \quad m = \frac{288 - 256}{4} = 8,$$
read in $M_2(\mathbb{Z}_3)$ and in $M_2(\mathbb{Z}_2)$. For $p = 3$:
$w_3(d_1) = 1$, $d_1^{(3)} = 32$ is of type $\mathsf{V}$, $d_2$ is of type $\mathsf{L}$,
and the count is $1$, as $3 \nmid m$. For $p = 2$: $w_2(d_1) = 1$, $d_1^{(2)} = 72$ is of
type $\mathsf{E}$, $d_2$ is of type $\mathsf{L}$, $v_2(m) = 3$, and the count is
$N_2(\mathsf{E}, 1;\, \mathsf{L}, 0;\, 3) = 2$. (The discriminants are positive. Two real
matrices with negative discriminants have $x^2 \ge d_1d_2$, by the reverse
Cauchy–Schwarz inequality for the form $2\operatorname{tr}(ab)$ of signature $(2, 1)$ on
the matrices of trace zero; so a pair with $d_1, d_2 < 0$ and $x^2 < d_1d_2$ has no model
over $\mathbb{Z}$, and the instances are taken with $d_i > 0$.)

An instance of Theorem 5, proved in Lean as `example`s: $d_1 = -27$, $d_2 = -4$,
$\ell = 3$. Here $s_1 = 1$, $\tilde d_1 = -3$, $s_2 = 0$, and
$\tilde X = \{-2, 0, 2\}$ with $\tilde m = 2, 3, 2$. The only supersingular index is
$\tilde x = 0$, and the right-hand side of Theorem 5 is $1$; so every system of inputs
has $\nu = 1$. This is the true value: $W_1W_2 = 8$, and
$J(-27, -4) = -12288000 - 1728 = -2^6 \cdot 3 \cdot 11^2 \cdot 23^2$ has $3$-adic
valuation $1$.

## Lean correspondence

| Statement | Lean |
|---|---|
| $w_p(d)$, $d^{(p)}$, $t_p(d)$; $(a, b)_p$; $\tilde X$, $m_x$, $N_p(m_x)$ | `QuadraticOrder.conductorExp`, `QuadraticOrder.maximalDisc`, `QuadraticOrder.localType`; `QuadraticOrder.hilbertSym`; `QuadraticOrder.admissibleX`, `QuadraticOrder.mInvariant`, `QuadraticOrder.localFactorAt` (`Extensions/GlobalFormula.lean`) |
| the recursion that computes $w_p(d)$: its value is the maximum | `QuadraticOrder.conductorExpAux_le`, `QuadraticOrder.conductorExpAux_spec`, `QuadraticOrder.not_of_conductorExpAux_lt`, `QuadraticOrder.two_mul_conductorExp_le` |
| Proposition 1 (1) | `QuadraticOrder.pow_conductorExp_dvd`, `QuadraticOrder.eq_pow_mul_maximalDisc`, `QuadraticOrder.maximalDisc_ne_zero`, `QuadraticOrder.maximalDisc_emod_four` |
| (1.1) maximality | `QuadraticOrder.not_emod_four_of_maximalDisc_eq` |
| Proposition 1 (2) | `QuadraticOrder.sq_emod_eight_of_odd`, `QuadraticOrder.sq_emod_four_of_odd`, `QuadraticOrder.exists_isFundamentalAtInt_maximalDisc`, `QuadraticOrder.isFundamentalAtInt_maximalDisc` |
| Proposition 1 (3) | `QuadraticOrder.mul_sq_emod_four`, `QuadraticOrder.conductorExp_eq_padicValNat` |
| Theorem 2, the number $m$ | `QuadraticOrder.four_dvd_mul_sub_sq`, `QuadraticOrder.four_mul_mInvariant`, `QuadraticOrder.mInvariant_ne_zero`, `QuadraticOrder.ne_zero_of_mem_admissibleX` |
| **Theorem 2**, the count | `QuadraticOrder.HasInvariants.ncard_setOf_isOptimalAt_of_mem_admissibleX` |
| Theorem 2, the case $p \nmid m$ | `QuadraticOrder.localFactor_eq_one_of_not_dvd`, `QuadraticOrder.HasInvariants.ncard_setOf_isOptimalAt_eq_one` |
| the count is $N_p(m_x)$ when $(d_1, -m_x)_p = 1$ | `QuadraticOrder.HasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt` |
| Proposition 3 | `QuadraticOrder.sphere_zero`, `QuadraticOrder.sideCount_zero`, `QuadraticOrder.localFactor_zero` |
| the decomposition $a = p^\alpha u$ in the formula for $(a, b)_p$ | `QuadraticOrder.exists_eq_pow_mul_of_ne_zero`, `QuadraticOrder.primeVal_natAbs_pow_mul`, `QuadraticOrder.pow_mul_ediv_pow` |
| the Legendre symbol and $\omega(u)$ in Proposition 4 | `QuadraticOrder.legendreEuler_eq_one_or_neg_one`, `QuadraticOrder.legendreEuler_mul_sq`, `QuadraticOrder.sq_sub_one_ediv_eight_emod_two` |
| Proposition 4 (1) | `QuadraticOrder.hilbertSym_eq_one_or_neg_one`, `QuadraticOrder.hilbertSym_comm` |
| Proposition 4 (2) | `QuadraticOrder.hilbertSym_mul_sq_left`, `QuadraticOrder.hilbertSym_mul_sq_right` |
| Proposition 4 (3) | `QuadraticOrder.hilbertSym_eq_one_of_not_dvd` |
| the instances of Theorem 2 in *Evidence* | three `example`s at the end of `Extensions/GlobalCount.lean` |
| a pair $(\tau_{1,p}, \tau_{2,p})$ with invariants $(d_1, d_2, x)$; the number $c_p$ | `QuadraticOrder.LocalPair`, `QuadraticOrder.LocalPair.optimalCount`; for $p$ in `Nat.Primes`: `QuadraticOrder.factPrimeOfPrimes` |
| Theorem 2 for such a pair | `QuadraticOrder.LocalPair.optimalCount_eq_localFactor`, `QuadraticOrder.LocalPair.optimalCount_eq_one`, `QuadraticOrder.LocalPair.optimalCount_eq_localFactorAt` |
| supersingular index | `QuadraticOrder.IsSupersingularIndex` (decidable) |
| system of inputs for Theorem F: $\nu$, $n$, $\iota$ | `QuadraticOrder.TheoremFInputs` with the fields `valuation`, `orderCount`, `intersection` |
| (F1), (F2), (F3), (F4) — **hypotheses**, not proved | the fields `valuation_eq`, `orderCount_eq_zero`, `orderCount_eq`, `intersection_eq` of `QuadraticOrder.TheoremFInputs` |
| the term $H$; $I_\ell$; the summand and the sum of Theorem 5; its right-hand side | `QuadraticOrder.hTerm`; `QuadraticOrder.ellFactor`; `QuadraticOrder.intersectionTerm`, `QuadraticOrder.intersectionSum`; `QuadraticOrder.valuationFormulaRat`, `QuadraticOrder.valuationFormula` |
| Theorem 5, Step 1 | `QuadraticOrder.mul_pow_mem_admissibleX`, `QuadraticOrder.mInvariant_mul_pow` |
| Theorem 5, Steps 3 and 4 | `QuadraticOrder.hilbertSym_neg_mInvariant_mul_pow`, `QuadraticOrder.hilbertSym_eq_one_of_hilbertNegOnlyAt`, `QuadraticOrder.finprod_optimalCount`; the list of the primes dividing $\tilde m$ has no repetition: `QuadraticOrder.nodup_primeDivisorsAux`, `QuadraticOrder.nodup_primeDivisors` |
| Theorem 5, Steps 2 and 5 | `QuadraticOrder.TheoremFInputs.intersection_mul_orderCount` |
| Remark *The four properties are consistent*: the symbol at $p \ne \ell$; the system of inputs, given the pairs; the system of inputs, with no hypothesis | `QuadraticOrder.hilbertSym_eq_one_of_hilbertNegOnlyAt`; `QuadraticOrder.TheoremFInputs.nonempty_of_localPair`; `QuadraticOrder.TheoremFInputs.nonempty` (`Extensions/LocalCount.lean`) |
| **Theorem 5** | `QuadraticOrder.TheoremFInputs.valuation_eq_valuationFormulaRat` |
| Theorem 5, the last assertion | `QuadraticOrder.TheoremFInputs.unitCount_mul_valuation` |
| the instance of Theorem 5 in *Evidence* | four `example`s at the end of `Extensions/TheoremF.lean` |

The declarations of the first row and of the row of $H$ are definitions of
`Extensions/GlobalFormula.lean`, `Extensions/LocalFactor.lean` and
`Extensions/EllFactor.lean`. The rows up to the instances of Theorem 2 are in
`Extensions/GlobalCount.lean`, the others in `Extensions/TheoremF.lean`.

## References

- `proofs/q-3-0-1.md` — Definition 1, Theorem B, Theorem F; Part 7 for (F1)–(F4).
- `proofs/thm-tree-dictionary.md` — the corollary for integer invariants.
- `proofs/thm-tree-count.md` — the closed form of the local factor.
- [Ser73] J.-P. Serre, *A Course in Arithmetic*, Chapter III, Theorem 1 — the formulas
  for the Hilbert symbol.
