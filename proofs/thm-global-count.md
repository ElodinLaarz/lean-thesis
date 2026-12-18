# thm-global-count: Local data for discriminants, and Theorem F from its cited inputs

## Statement

The local count uses a conductor exponent and a splitting type at each prime. Both can be read from the discriminant $d$. The only subtlety is that removing the largest square power of $p$ need not leave a discriminant. For example, dividing $-12$ by $4$ leaves $-3$, but dividing $-4$ by $4$ leaves $-1$, which is $3$ modulo $4$. The congruence in the definition of $w_p(d)$ distinguishes these cases.

With these data the [matrix count](thm-tree-dictionary.md) applies directly to the discriminants. We then derive [Theorem F](q-3-0-1.md) under the four hypotheses (F1)-(F4) and show why one Hilbert symbol condition suffices to select the terms of the sum.

Throughout, $p$ and $\ell$ are primes, and notation for $T_p$, $\operatorname{disc}\tau$,
and $x(\tau_1, \tau_2)$ follows the [lattice tree construction](thm-tree-dictionary.md), while $N_p$ denotes the
[count on a regular tree](thm-tree-count.md) given by Theorem B in [Question 3.0.1](q-3-0-1.md).

**Types and local data of a discriminant.** An integer $D$ has *type* $\mathsf{V}$,
$\mathsf{L}$, or $\mathsf{E}$ at $p$ if, for odd $p$, $\bigl(\frac{D}{p}\bigr) = -1$,
$\bigl(\frac{D}{p}\bigr) = 1$, or $p \mid D$ with $p^2 \nmid D$; and for $p = 2$,
$D \equiv 5 \pmod 8$, $D \equiv 1 \pmod 8$, or $D \equiv 8$ or $12 \pmod{16}$. Writing
$\chi_p(D)$ for $\bigl(\frac{D}{p}\bigr)$ (odd $p$) or $1, -1, 0$ according as
$D \equiv 1 \pmod 8$, $5 \pmod 8$, or neither ($p = 2$), for any nonzero integer
$d \equiv 0, 1 \pmod 4$ set
$$w_p(d) := \max\bigl\{k \ge 0 : p^{2k} \mid d \text{ and } d/p^{2k} \equiv 0, 1 \pmod 4\bigr\},
  \qquad d^{(p)} := d/p^{2w_p(d)},$$
and define the *type of $d$ at $p$* by $t_p(d) := \mathsf{V}, \mathsf{E}, \mathsf{L}$
according as $\chi_p(d^{(p)}) = -1, 0, 1$.

> **Proposition 1 (local data).** Let $d \neq 0$ satisfy $d \equiv 0, 1 \pmod 4$, let $p$ be
> prime, and write $w = w_p(d)$, $\tilde d = d^{(p)}$. Then:
>
> 1. $d = p^{2w}\tilde d$ with $\tilde d \equiv 0, 1 \pmod 4$;
> 2. $\tilde d$ has type $t_p(d)$ at $p$;
> 3. if $d = Df^2$ with $D$ fundamental and $f \neq 0$, then $w = v_p(f)$.
>
> **Theorem 2 (the count for two discriminants).** Let $d_1, d_2 \equiv 0, 1 \pmod 4$, let
> $x \in \mathbb{Z}$ satisfy $x^2 < d_1 d_2$ and $x \equiv d_1 d_2 \pmod 2$, and set
> $m = (d_1 d_2 - x^2)/4$. For any prime $p$ and any pair $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$
> with $\operatorname{disc}\tau_i = d_i$ and $x(\tau_1, \tau_2) = x$,
> $$\#\{v \in T_p : \tau_1 \text{ and } \tau_2 \text{ are optimally embedded at } v\}
>   = N_p\bigl(t_p(d_1), w_p(d_1);\, t_p(d_2), w_p(d_2);\, v_p(m)\bigr).$$
> When $p \nmid m$, this count equals $1$.
>
> **Proposition 3 (the local factor at $\mu = 0$).** For all types $t_1, t_2$ and all
> $w_1, w_2 \ge 0$, $N_p(t_1, w_1;\, t_2, w_2;\, 0) = 1$, except when $p = 2$,
> $t_1 = t_2 = \mathsf{L}$, and $w_1 = w_2 = 0$, where no configuration exists and the value
> is $0$.

For nonzero integers $a = p^\alpha u$ and $b = p^\beta v$ with $p \nmid uv$, recall the
explicit formulas for $(a, b)_p$:
$$(a, b)_p := (-1)^{\alpha\beta(p-1)/2}\Bigl(\frac{u}{p}\Bigr)^{\beta}\Bigl(\frac{v}{p}\Bigr)^{\alpha}
  \quad (p \text{ odd}), \qquad
  (a, b)_2 := (-1)^{\epsilon(u)\epsilon(v) + \alpha\,\omega(v) + \beta\,\omega(u)},$$
with $\epsilon(u) = (u - 1)/2$ and $\omega(u) = (u^2 - 1)/8$.

> **Proposition 4 (algebraic properties of the Hilbert symbol formula).** For nonzero
> integers $a, b, c$:
>
> 1. $(a, b)_p = \pm 1$ and $(a, b)_p = (b, a)_p$;
> 2. $(a c^2, b)_p = (a, b)_p$ and $(a, b c^2)_p = (a, b)_p$;
> 3. $(a, b)_p = 1$ whenever $p$ is odd and $p \nmid ab$.

**Theorem F and its cited inputs.** Let $d_1, d_2 < 0$ be discriminants of imaginary
quadratic orders and $\ell$ a prime. Write $W(d) := \#\mathcal{O}_d^\times$ for the unit
count, and set $s_i = w_\ell(d_i)$, $\tilde d_i = d_i \ell^{-2s_i}$, and
$\delta_i = [t_\ell(d_i) = \mathsf{E}]$. Let
$\tilde X$ be the finite set of integers $\tilde x$ with $\tilde x^2 < \tilde d_1 \tilde d_2$
and $\tilde x \equiv \tilde d_1 \tilde d_2 \pmod 2$; for $\tilde x \in \tilde X$, set
$\tilde m = (\tilde d_1 \tilde d_2 - \tilde x^2)/4$, $x = \ell^{s_1 + s_2}\tilde x$, and
$m = m_x = (d_1 d_2 - x^2)/4$. Call $\tilde x \in \tilde X$ a *supersingular index* if
$\ell$ is the only prime $p$ with $(\tilde d_1, -\tilde m)_p = -1$, and in addition
$\ell \mid \tilde m$, $t_\ell(d_1) \neq \mathsf{L}$, and $t_\ell(d_2) \neq \mathsf{L}$.
(Proposition 6 shows the last three follow from the first.) Write $H$ and $I_\ell$ for the
terms in Theorem F of [Question 3.0.1](q-3-0-1.md), and $N_p(m_x)$ for the factor of Definition 1.

> **Definition (inputs for Theorem F).** A *system of inputs for Theorem F* at
> $(d_1, d_2, \ell)$ is a rational number $\nu$ together with functions
> $n, \iota : \tilde X \to \mathbb{Z}_{\ge 0}$ satisfying:
>
> - **(F1) Reduction:** $\nu = H + \sum_{\tilde x \in \tilde X} \iota(\tilde x)\,n(\tilde x)$;
> - **(F2) Quaternion algebra:** $n(\tilde x) = 0$ if $\tilde x$ is not a supersingular index;
> - **(F3) Local-global decomposition:** for each supersingular index $\tilde x$ and every
>   prime $p \neq \ell$, there exist $\tau_{1, p}, \tau_{2, p} \in M_2(\mathbb{Z}_p)$ with
>   $\operatorname{disc}\tau_{i, p} = d_i$ and $x(\tau_{1, p}, \tau_{2, p}) = x$ such that
>   $n(\tilde x) = \prod_{p \neq \ell} c_p$, where $c_p$ counts common optimal vertices of
>   $\tau_{1, p}, \tau_{2, p}$ in $T_p$;
> - **(F4) Intersection multiplicity:** for each supersingular index $\tilde x$,
>   $\iota(\tilde x) = I_\ell\bigl(\delta_1, s_1;\, \delta_2, s_2;\, v_\ell(\tilde m)\bigr)$.
>
> **Theorem 5 (Theorem F from its inputs).** For any imaginary quadratic discriminants
> $d_1, d_2$, any prime $\ell$, and any system of inputs $(\nu, n, \iota)$,
> $$\nu = H + \sum_{\tilde x}
>   I_\ell\bigl(\delta_1, s_1;\, \delta_2, s_2;\, v_\ell(\tilde m)\bigr)
>   \prod_{p \mid \tilde m,\ p \neq \ell} N_p(m),$$
> summed over supersingular indices $\tilde x$, and $W(d_1) W(d_2)\,\nu$ is a natural number.
>
> **Proposition 6 (the index condition).** Let $d_1, d_2 \neq 0$ satisfy
> $d_i \equiv 0, 1 \pmod 4$, let $\ell$ be prime, and let $\tilde x \in \tilde X$ with
> $\tilde d_i = d_i^{(\ell)}$ and $\tilde m = (\tilde d_1 \tilde d_2 - \tilde x^2)/4$.
>
> 1. If $t_\ell(d_1) = \mathsf{L}$ or $t_\ell(d_2) = \mathsf{L}$, then
>    $(\tilde d_1, -\tilde m)_\ell = 1$.
> 2. If $\ell \nmid \tilde m$, then $(\tilde d_1, -\tilde m)_\ell = 1$.
> 3. Thus $\tilde x$ is a supersingular index iff $\ell$ is the sole prime $p$ with
>    $(\tilde d_1, -\tilde m)_p = -1$.
>
> **Corollary 7 (symmetry of the symbol).** For $d_1, d_2 \equiv 0, 1 \pmod 4$,
> $x^2 < d_1 d_2$ with $x \equiv d_1 d_2 \pmod 2$, and $m = (d_1 d_2 - x^2)/4$,
> $(d_1, -m)_p = (d_2, -m)_p$ for every prime $p$.
>
> **Corollary 8 (valuation of $\tilde m$ at a supersingular index).** Under Proposition 6,
> if $(\tilde d_1, -\tilde m)_\ell = -1$ and $\mu = v_\ell(\tilde m)$, then neither
> $t_\ell(d_1)$ nor $t_\ell(d_2)$ is $\mathsf{L}$, and:
>
> 1. if $t_\ell(d_1) = \mathsf{V}$ or $t_\ell(d_2) = \mathsf{V}$, then $\mu$ is odd;
> 2. if one type is $\mathsf{V}$ and the other is $\mathsf{E}$, then $\mu = 1$;
> 3. if $t_\ell(d_1) = t_\ell(d_2) = \mathsf{E}$, then $\mu \ge 2$.
>
> Thus exactly one of $\mathsf{V}/\mathsf{V}$ ($\mu$ odd), $\mathsf{V}/\mathsf{E}$ or
> $\mathsf{E}/\mathsf{V}$ ($\mu = 1$), or $\mathsf{E}/\mathsf{E}$ ($\mu \ge 2$) holds.

## Role in the development

The four hypotheses separate two questions. How many maximal orders contribute at a given index $\tilde x$? This is $n(\tilde x)$. How much does each contribute? This is the intersection multiplicity $\iota(\tilde x)$ of two divisors of quasi-canonical liftings.

In the application, $\nu=v_\ell(J(d_1,d_2)^{8/(W_1W_2)})$. Hypothesis (F1) writes this valuation as a sum of intersection numbers and a separate term $H$. Hypothesis (F2) restricts the sum to the quaternion algebra ramified at $\ell$ and $\infty$. Hypothesis (F3) counts maximal orders by independent choices away from $\ell$. Finally (F4) evaluates the intersection at $\ell$ by the Gross-Keating formula and [Lemma G](q-3-0-1.md).

Theorem 5 proves the implication from these hypotheses to the valuation formula. It uses only the explicit formula for the Hilbert symbol. To simplify the index condition and determine the possible valuations in Proposition 6 and Corollaries 7-8, we also use the [ternary equation and matrix criterion](thm-local-pair.md).

## Proof

### Proposition 1

Part (1) follows from the definition of $w$. Maximality of $w$ yields **(1.1)**: if
$\tilde d = p^2 e$ for an integer $e$, then $e \not\equiv 0, 1 \pmod 4$ (else $w + 1$ would
lie in the defining set). For (2), if $p$ is odd and $p \nmid \tilde d$ then
$\chi_p(\tilde d) = \pm 1$ matches $\mathsf{L}, \mathsf{V}$, whereas if $p \mid \tilde d$
then $p^2 \nmid \tilde d$ by (1.1) (as $p^2 \equiv 1 \pmod 4$), giving type $\mathsf{E}$
and $\chi_p(\tilde d) = 0$. If $p = 2$, odd $\tilde d \equiv 1 \pmod 4$ lies in
$\{1, 5\} \pmod 8$ ($\mathsf{L}$ or $\mathsf{V}$), while even $\tilde d = 4e$ has
$e \equiv 2, 3 \pmod 4$ by (1.1), giving $\tilde d \equiv 8, 12 \pmod{16}$ ($\mathsf{E}$
and $\chi_2(\tilde d) = 0$). For (3), writing $f = p^a g$ ($p \nmid g$) and $E = D g^2$ gives
$d = p^{2a} E$ with $E \equiv 0, 1 \pmod 4$, hence $a \le w$. Were $a < w$, then
$p^2 \mid E = p^{2(w-a)}\tilde d$; this is impossible for odd $p$ ($D$ is fundamental and
$p \nmid g$), while for $p = 2$, $D = 4k$ ($k \equiv 2, 3 \pmod 4$) gives
$E/4 = k g^2 \equiv k \equiv 2, 3 \pmod 4$, contradicting
$E/4 = 4^{w - a - 1}\tilde d \equiv 0, 1 \pmod 4$. $\square$

### Proposition 3

Setting $\mu = 0$ ($n = -2(w_1 + w_2)$) in Theorem B of [Question 3.0.1](q-3-0-1.md): when
$w_1 + w_2 > 0$, case (I) at $\xi = 0$ gives $B = \sigma_k(0) = 1$ (either $k = 2$ if
$w_1, w_2 > 0$, or $k = 1 + a_i$ if $w_i = 0 < w_j$) and $S_1 = S_2 = 0$; when
$w_1 = w_2 = 0$, case (II) gives $\sigma_{a_1 + a_2}(0) = 1$, except at $p = 2$,
$\mathsf{L}/\mathsf{L}$ where $N_2$ is $0$. $\square$

### Theorem 2

Inspecting parities mod $4$ confirms $4 \mid (d_1 d_2 - x^2)$, so $m$ is a positive
integer and $d_1, d_2 \neq 0$ (since $d_1 d_2 > x^2 \ge 0$). Proposition 1 writes
$d_i = p^{2w_p(d_i)} d_i^{(p)}$ with $d_i^{(p)}$ of type $t_p(d_i)$ at $p$, so the integer
invariants corollary of the [lattice tree construction](thm-tree-dictionary.md) produces the count. When $p \nmid m$
($v_p(m) = 0$), Proposition 3 gives $1$, noting that its $p = 2$, $\mathsf{L}/\mathsf{L}$,
$w_1 = w_2 = 0$ exclusion would force $d_1 \equiv d_2 \equiv 1 \pmod 8$, $x^2 \equiv 1 \pmod 8$,
and $4m = d_1 d_2 - x^2 \equiv 0 \pmod 8$, contradicting $2 \nmid m$. $\square$

### Proposition 4

Write $a = p^\alpha u$, $b = p^\beta v$, $c = p^\gamma c'$ with $p \nmid uvc'$. Parts (1)
and (3) read directly from the definitions. For (2), by symmetry inspect $(ac^2, b)_p$:
replacing $\alpha$ by $\alpha + 2\gamma$ keeps $\alpha \bmod 2$ unchanged, while replacing
$u$ by $u c'^2$ leaves $\bigl(\frac{u}{p}\bigr)$ unchanged for odd $p$ and preserves
$u \bmod 8$ (hence the parities of $\epsilon(u)$ and $\omega(u)$) for $p = 2$. $\square$

### Theorem 5

Set $\lambda=\ell^{s_1+s_2}$. For $\tilde x\in\tilde X$, the identity $d_1d_2=\lambda^2\tilde d_1\tilde d_2$ gives $x^2<d_1d_2$ and $x\equiv d_1d_2\pmod 2$, since $\lambda^2\equiv\lambda\pmod 2$. More importantly,
$$
  m=\lambda^2\tilde m,\qquad v_p(m)=v_p(\tilde m)\quad(p\ne\ell).
$$

By (F2) we can discard the indices that are not supersingular. Fix one of the remaining indices. By Proposition 1 and Theorem 2, the matrices in (F3) give
$$c_p=N_p(t_p(d_1),w_p(d_1);\,t_p(d_2),w_p(d_2);\,v_p(m)).$$
This equals $1$ when $p\nmid m$, so the only primes we need in (F3) are the divisors of $\tilde m$ other than $\ell$.

There is one more check. The definition of $N_p(m)$ includes a Hilbert symbol test. Both $d_1$ and $m$ differ from their tilded versions by squares, so Proposition 4(2) gives $(d_1,-m)_p=(\tilde d_1,-\tilde m)_p=1$ for $p\ne\ell$. The last equality holds because $\tilde x$ is supersingular. Thus each $c_p$ is exactly $N_p(m)$. Substituting their product and (F4) into (F1) gives the formula for $\nu$. Multiplying by $W(d_1)W(d_2)$ gives the stated normalization. In particular the scaled $H$ is zero or $4W(d')\,\#\operatorname{Pic}(\mathcal O_d)$, where $d$ has smaller absolute value and $d'$ is the other discriminant. $\square$

### Proposition 6

Write $\mathrm{LP}$ for the [matrix pair criterion](thm-local-pair.md). By Proposition 1 and Theorem 2,
$\tilde d_1, \tilde d_2 \neq 0$ have type $t_\ell(d_i)$ at $\ell$ and
$4\tilde m = \tilde d_1 \tilde d_2 - \tilde x^2 > 0$ (6.1). Moreover **(6.2)** any integer
of type $\mathsf{L}$ at $p$ is a square in $\mathbb{Z}_p$ by LP (2.1)-(2.2). By LP
Theorem 1, showing $(\tilde d_1, -\tilde m)_\ell = 1$ means exhibiting a nonzero solution
to $Z^2 = \tilde d_1 X^2 - \tilde m Y^2$ in $\mathbb{Z}_\ell$.

**(1)** If $t_\ell(d_1) = \mathsf{L}$, write $\tilde d_1 = t^2$ by (6.2) and take
$(1, 0, t)$. If $t_\ell(d_2) = \mathsf{L}$, write $\tilde d_2 = t^2$ so (6.1) becomes
$\tilde x^2 = \tilde d_1 t^2 - \tilde m \cdot 2^2$, giving $(t, 2, \tilde x)$.

**(2)** Suppose $\ell\nmid\tilde m$. If $\ell$ is odd and $\ell\nmid\tilde d_1$, both entries are units and Proposition 4(3) applies. If $\ell$ is odd and divides $\tilde d_1$, then $-4\tilde m\equiv\tilde x^2\pmod\ell$. Thus $-\tilde m$ is a nonzero square modulo $\ell$, so it lifts to a square in $\mathbb Z_\ell$.

Now let $\ell=2$. If $\tilde d_1\equiv1\pmod8$, use (1). If $\tilde d_1\equiv5\pmod8$, use LP (4.1). Otherwise write $\tilde d_1=4e$ and $\tilde x=2y$. Removing the square factor $4$ leaves the pair $(e,-\tilde m)$ with $\tilde m=e\tilde d_2-y^2$ (6.3).

If $e\equiv3\pmod4$, the two terms $e\tilde d_2$ and $-y^2$ are each $0$ or $3$ modulo $4$. Their sum is odd, so $-\tilde m\equiv1\pmod4$. If $e=2u$ with $u$ odd, then $y$ is odd and $y^2\equiv1\pmod8$. Hence $-\tilde m\equiv1$ or $1-2u\pmod8$ according as $\tilde d_2\equiv0$ or $1\pmod4$. These are exactly the alternatives in LP (4.1) and (4.2).

**(3)** if the symbol at $\ell$ is $-1$, neither order can have type $\mathsf L$ by (1), and $\ell$ must divide $\tilde m$ by (2). Thus the Hilbert condition already implies all the other requirements in the definition of a supersingular index. $\square$

### Corollary 7

By Theorem 2 and LP Theorem 3, $(d_1, -m)_p = 1$ iff a matrix pair in $M_2(\mathbb{Z}_p)$
with invariants $(d_1, d_2, x)$ exists; swapping $(\tau_1, \tau_2) \mapsto (\tau_2, \tau_1)$
bijects these with pairs of invariants $(d_2, d_1, x)$ since
$\operatorname{tr}(\tau_2 \tau_1) = \operatorname{tr}(\tau_1 \tau_2)$, and both symbols lie
in $\{\pm 1\}$ by Proposition 4(1). $\square$

### Corollary 8

By Proposition 6(1)-(2) and Corollary 7, neither $t_\ell(d_i)$ is $\mathsf{L}$,
$\mu \ge 1$, and $(\tilde d_2, -\tilde m)_\ell = -1$ too. For (1), assuming
$t_\ell(d_1) = \mathsf{V}$ by symmetry, if $\mu = 2k$ were even then factoring
$\tilde m = m'(\ell^k)^2$ ($\ell \nmid m'$) gives
$(\tilde d_1, -\tilde m)_\ell = (\tilde d_1, -m')_\ell = 1$ via Proposition 4(2)-(3) when
$\ell$ is odd ($\ell \nmid \tilde d_1$) and LP (4.1) when $\ell = 2$ ($\tilde d_1 \equiv 5 \pmod 8$).
For (2) and (3) at odd $\ell$: $\ell \mid \tilde d_1 \tilde d_2$ and $\ell \mid \tilde m$
force $\ell \mid \tilde x$ in (6.1) and thus $\ell^2 \mid \tilde x^2$ (phrased via
divisibility so $\tilde x = 0$ works without separate treatment, as for $d_1 = -27$, $d_2 = -4$,
$\ell = 3$); since $\ell \parallel \tilde d_i$ in type $\mathsf{E}$ and
$\ell \nmid \tilde d_i$ in type $\mathsf{V}$, (2) gives $\ell^2 \nmid \tilde m$ ($\mu = 1$)
and (3) gives $\ell^2 \mid \tilde m$ ($\mu \ge 2$). Finally at $\ell = 2$, type $\mathsf{E}$
is $4e$ ($e \equiv 2, 3 \pmod 4$) and type $\mathsf{V}$ is $D' \equiv 5 \pmod 8$,
forcing $\tilde x = 2y$: in (2), $\tilde m = e D' - y^2 \equiv e - y^2 \not\equiv 0 \pmod 4$
gives $\mu = 1$, while in (3), $\tilde m = 4 e_1 e_2 - y^2$ even forces $2 \mid y$ and
$4 \mid \tilde m$. Because $\{t_\ell(d_1), t_\ell(d_2)\}$ partitions into
$\{\mathsf{V}, \mathsf{V}\}$, $\{\mathsf{V}, \mathsf{E}\}$, and $\{\mathsf{E}, \mathsf{E}\}$,
the three cases are mutually exclusive. $\square$

## Remarks

**Scope of Theorem 5.** Theorem 5 is an arithmetic deduction from `(F1)`-`(F4)`. Mutual
consistency of `(F1)`-`(F4)` for arbitrary discriminants is shown in
the [matrix pair criterion](thm-local-pair.md) (via Corollary 4(2) and Proposition 4(2)), independently of
$J(d_1, d_2)$.

**The two descriptions of supersingular indices.** Theorem F sums over
$(d_1, -\tilde m)_p = -1$ at $p = \ell$ alone (equivalent to $(\tilde d_1, -\tilde m)_p = -1$
by Proposition 4(2)), whereas the computable function in Definition 1 tests $\ell \mid \tilde m$
and non-splitting of $\ell$ as well. Proposition 6 proves that both index sets coincide
from Hilbert-symbol arithmetic alone, without invoking quaternion algebras. Likewise,
Corollary 8 recovers the $\mu$-ranges required by $I_\ell$ directly from the symbol and
(6.1) (agreeing with Lemma G in [Question 3.0.1](q-3-0-1.md)).

**Minimality of hypotheses in Proposition 6 and Corollary 8.** In Proposition 6(1), only the
line discriminant needs to be a square; odd-$\ell$ Proposition 6(2) holds for any nonzero
$\tilde d_1$ with (6.1) and $\ell \nmid \tilde m$. For $\ell = 2$, $\tilde d_2 \equiv 0, 1 \pmod 4$
is essential (e.g., $D_1 = 12, D_2 = 3, x = 4$ gives $m = 5$ with $(12, -5)_2 = -1$),
while maximality of $\tilde d_1$ at $2$ can be dropped by sliding powers of $4$
between $\tilde d_1$ and $\tilde d_2$ (verified across all $867{,}600$ triples with
$|D_i| \le 120$ and odd $m$). Corollary 8(1) uses only one type-$\mathsf{V}$ discriminant,
and the $\ell^2$-divisibility implications in (2)-(3) hold whenever $\ell \mid \tilde m$.

**Scaling in (F3).** [Question 3.0.1](q-3-0-1.md) counts orders for $(\tilde d_1, \tilde d_2, \tilde x)$
at $p \neq \ell$, whereas `(F3)` uses $(d_1, d_2, x)$ directly; multiplying matrices by
$\ell^{s_i} \in \mathbb{Z}_p^\times$ preserves optimal embeddings.

## Evidence

Concrete worked instances illustrating Theorems 2 and 5:

- Theorem 2 for $\tau_1 = \begin{pmatrix} 0 & -9 \\ -8 & 0 \end{pmatrix}$,
  $\tau_2 = \begin{pmatrix} 0 & -1 \\ 0 & 1 \end{pmatrix}$ ($d_1 = 288$, $d_2 = 1$,
  $x = 16$, $m = 8$, using positive discriminants because real matrices of negative
  discriminants satisfy $x^2 \ge d_1 d_2$): count $1$ at $p = 3$ and
  $N_2(\mathsf{E}, 1;\, \mathsf{L}, 0;\, 3) = 2$ at $p = 2$.
- Theorem 5 at $d_1 = -27$, $d_2 = -4$, $\ell = 3$: $s_1 = 1$, $\tilde d_1 = -3$,
  $s_2 = 0$, $\tilde X = \{-2, 0, 2\}$, single supersingular index $\tilde x = 0$,
  yielding $\nu = 1$, matching $J(-27, -4) = -2^6 \cdot 3 \cdot 11^2 \cdot 23^2$ and
  $W(-27) W(-4) = 8$.

## Appendix: Lean correspondence

All declarations lie in `QuadraticOrder`; files are under
`singular_moduli/QuadraticOrder/Extensions/`: `GlobalCount.lean` (up to Theorem 5 inputs),
`SupersingularIndex.lean` (`(6.2)` through Corollary 7), `SupersingularAtTwo.lean`
(Proposition 6(2) at $\ell = 2$), `SupersingularValuation.lean` (Corollary 8),
`TheoremF.lean` (Theorem 5 and examples), and `LocalCount.lean` (`TheoremFInputs.nonempty`).
Because singular moduli and class polynomials are absent from Lean, neither `(F1)`-`(F4)`
themselves nor the geometric quantities attached to $J(d_1, d_2)$ are constructed in Lean;
Theorem 5 connects `(F1)`-`(F4)` directly to `valuationFormulaRat`, and the two worked
instances in the Evidence section are checked as `example`s in `Extensions/GlobalCount.lean`
and `Extensions/TheoremF.lean`.
In Lean, $\tilde X$ is `admissibleX d̃₁ d̃₂`, `(F1)`-`(F4)` are structure fields of
`TheoremFInputs`, the product in `(F3)` is `finprod` over `Nat.Primes`, `localFactor`
evaluates $\mu = 0$ via its first branch $\mu < 2(w_1 + w_2) + e_1 + e_2$, and
`IsSupersingularIndex` tests `HilbertNegOnlyAt ℓ d̃₁ m̃` together with $\ell \mid \tilde m$
and $t_\ell(d_i) \neq \mathsf{L}$ (shown equivalent to the all-primes condition in
`isSupersingularIndex_iff_forall_prime`). Zero-discriminant inputs default cleanly via
`conductorExp 0 p = 0` and `maximalDisc 0 p = 0`.

| Statement | Lean |
|---|---|
| local data, $(a, b)_p$, $\tilde X$, $m_x$, $N_p(m_x)$ | `conductorExp`, `maximalDisc`, `localType`, `hilbertSym`, `admissibleX`, `mInvariant`, `localFactorAt` (`GlobalFormula.lean`) |
| $w_p(d)$ recursion and maximality | `conductorExpAux_le`, `conductorExpAux_spec`, `not_of_conductorExpAux_lt`, `two_mul_conductorExp_le` |
| **Proposition 1** and (1.1) | `pow_conductorExp_dvd`, `eq_pow_mul_maximalDisc`, `maximalDisc_ne_zero`, `maximalDisc_emod_four`, `not_emod_four_of_maximalDisc_eq`, `sq_emod_eight_of_odd`, `sq_emod_four_of_odd`, `exists_isFundamentalAtInt_maximalDisc`, `isFundamentalAtInt_maximalDisc`, `mul_sq_emod_four`, `conductorExp_eq_padicValNat` |
| **Theorem 2** and $p \nmid m$ | `four_dvd_mul_sub_sq`, `four_mul_mInvariant`, `mInvariant_ne_zero`, `ne_zero_of_mem_admissibleX`, `HasInvariants.ncard_setOf_isOptimalAt_of_mem_admissibleX`, `localFactor_eq_one_of_not_dvd`, `HasInvariants.ncard_setOf_isOptimalAt_eq_one`, `HasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt` |
| **Proposition 3** | `sphere_zero`, `sideCount_zero`, `localFactor_zero` |
| **Proposition 4** | `exists_eq_pow_mul_of_ne_zero`, `primeVal_natAbs_pow_mul`, `pow_mul_ediv_pow`, `legendreEuler_eq_one_or_neg_one`, `legendreEuler_mul_sq`, `sq_sub_one_ediv_eight_emod_two`, `hilbertSym_eq_one_or_neg_one`, `hilbertSym_comm`, `hilbertSym_mul_sq_left`, `hilbertSym_mul_sq_right`, `hilbertSym_eq_one_of_not_dvd` |
| `TheoremFInputs` and `(F1)`-`(F4)` | `LocalPair`, `LocalPair.optimalCount`, `factPrimeOfPrimes`, `LocalPair.optimalCount_eq_localFactor`, `LocalPair.optimalCount_eq_one`, `LocalPair.optimalCount_eq_localFactorAt`, `IsSupersingularIndex`, `TheoremFInputs` (`valuation`, `orderCount`, `intersection`, `valuation_eq`, `orderCount_eq_zero`, `orderCount_eq`, `intersection_eq`), `hTerm`, `ellFactor`, `intersectionTerm`, `intersectionSum`, `valuationFormulaRat`, `valuationFormula` |
| **Theorem 5** and consistency | `mul_pow_mem_admissibleX`, `mInvariant_mul_pow`, `hilbertSym_neg_mInvariant_mul_pow`, `hilbertSym_eq_one_of_hilbertNegOnlyAt`, `finprod_optimalCount`, `nodup_primeDivisorsAux`, `nodup_primeDivisors`, `TheoremFInputs.intersection_mul_orderCount`, `TheoremFInputs.nonempty_of_localPair`, `TheoremFInputs.nonempty`, `TheoremFInputs.valuation_eq_valuationFormulaRat`, `TheoremFInputs.unitCount_mul_valuation` |
| **Proposition 6** | `IsFundamentalAtInt.isSquare_intCast`, `hilbertSym_eq_one_of_line`, `IsFundamentalAtInt.not_dvd`, `hilbertSym_eq_one_of_vertex_of_not_dvd`, `hilbertSym_eq_one_of_isSquare_of_four_mul`, `hilbertSym_eq_one_of_localType_eq_line_left`, `hilbertSym_eq_one_of_localType_eq_line_right`, `ne_zero_of_maximalDisc_ne_zero`, `exists_eq_two_mul_of_four_mul`, `sq_emod_eight`, `emod_four_eq_three_of_odd`, `neg_emod_eight_of_odd`, `four_dvd_intCast_sub_one_iff`, `hilbertSym_two_eq_one_of_odd`, `hilbertSym_two_eq_one_of_two_mul`, `hilbertSym_eq_one_of_not_dvd_of_four_mul`, `hilbertSym_eq_one_of_not_dvd_mInvariant`, `isSupersingularIndex_iff_hilbertNegOnlyAt`, `hilbertNegOnlyAt_iff`, `isSupersingularIndex_iff_forall_prime` |
| **Corollary 7** | `mInvariant_comm`, `mem_admissibleX_comm`, `hilbertSym_neg_mInvariant_comm` |
| **Corollary 8** | `dvd_mInvariant_of_hilbertSym_eq_neg_one`, `IsSupersingularIndex.hilbertSym_eq_neg_one`, `primeVal_odd_of_vertex`, `primeVal_mInvariant_odd_of_vertex`, `not_sq_dvd_of_edge_of_vertex`, `not_four_dvd_of_emod_four`, `primeVal_mInvariant_eq_one`, `sq_dvd_of_edge_of_edge`, `two_le_primeVal_mInvariant`, `IsSupersingularIndex.primeVal_cases` |

## References

- `proofs/q-3-0-1.md`: Definition 1, Theorem B, Theorem F, and Part 7 for `(F1)`-`(F4)`.
- `proofs/thm-tree-dictionary.md`: integer invariants corollary.
- `proofs/thm-tree-count.md`: closed form of the local factor.
- `proofs/thm-local-pair.md`: Theorems 1 and 3 on the Hilbert symbol and existence of pairs.
- [Ser73] J.-P. Serre, *A Course in Arithmetic*, Chapter III, Theorem 1.
