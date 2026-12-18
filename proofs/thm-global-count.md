# Intersection multiplicities at $\ell$ and global assembly

## Statement

We adopt the local data $(w_p(d), d^{(p)}, t_p(d))$, the index set $\tilde X$, and the quantities $\tilde d_i, s_i, \delta_i, \tilde m, m, N_p(m), I_\ell, H, V_\ell, \widehat V_\ell$ from Definitions 1-3 of [q-3-0-1.md](q-3-0-1.md).

> **Proposition 1 (Local discriminant data and optimal vertex count).** Let $d_1, d_2 \equiv 0$ or $1 \pmod 4$, let $x \in \mathbb{Z}$ satisfy $x^2 < d_1 d_2$ and $x \equiv d_1 d_2 \pmod 2$, and put $m := (d_1 d_2 - x^2)/4 \in \mathbb{Z}_{\ge 1}$. For every prime $p$:
> 1. $d_i = p^{2w_p(d_i)} d_i^{(p)}$ with $d_i^{(p)}$ fundamental at $p$ of type $t_p(d_i)$, and $w_p(d_i) = v_p(f_i)$ when $d_i = D_i f_i^2$ with $D_i$ fundamental.
> 2. A matrix pair $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ with invariants $(d_1, d_2, x)$ exists if and only if $(d_1, -m)_p = 1$. Whenever a pair exists, its number $c_p$ of common optimal vertices in $T_p$ depends only on $(d_1, d_2, x)$ and equals $N_p(m)$ (setting $c_p := 0$ when no pair exists gives $c_p = N_p(m)$ unconditionally).
> 3. Whenever $p \nmid m$, we have $N^{\mathrm{cl}}_p(t_p(d_1), w_p(d_1);\, t_p(d_2), w_p(d_2);\, 0) = 1$, and hence $c_p = 1$ whenever a pair exists.

> **Proposition 2 (Supersingular indices and valuation parity).** Let $d_1, d_2 \neq 0$ satisfy $d_i \equiv 0$ or $1 \pmod 4$, let $\ell$ be a prime, and let $\tilde x \in \tilde X$ with $\tilde m = (\tilde d_1 \tilde d_2 - \tilde x^2)/4$.
> 1. For every prime $p$, $(\tilde d_1, -\tilde m)_p = (\tilde d_2, -\tilde m)_p$.
> 2. If $(\tilde d_1, -\tilde m)_\ell = -1$, then necessarily $t_\ell(d_1) \neq \mathsf{L}$, $t_\ell(d_2) \neq \mathsf{L}$, and $\ell \mid \tilde m$. Moreover, setting $\mu := v_\ell(\tilde m)$, the surviving local type pairs satisfy: $\mu$ is odd for $\mathsf{V}/\mathsf{V}$; $\mu = 1$ for $\mathsf{V}/\mathsf{E}$ or $\mathsf{E}/\mathsf{V}$; and $\mu \ge 2$ for $\mathsf{E}/\mathsf{E}$.

> **Lemma 3 (Gross-Keating invariants of two quadratic orders).** Let $B_\ell$ be the quaternion division algebra over $\mathbb{Q}_\ell$, let $K_1 \neq K_2$ be quadratic subfields with maximal orders $\mathcal{O}_1, \mathcal{O}_2$, set $\delta_i := 1$ if $K_i$ is ramified and $0$ otherwise, and let $\ell^\mu$ be the reduced discriminant of $\mathbb{Z}_\ell[\mathcal{O}_1, \mathcal{O}_2]$. For all $c_1, c_2 \ge 0$, the Gross-Keating invariants of $L := \mathbb{Z}_\ell + \ell^{c_1}\mathcal{O}_1 + \ell^{c_2}\mathcal{O}_2$ (with the reduced norm) are $(0, a_2, a_3)$, where
> $$a_2 = \min(2c_1 + \delta_1,\, 2c_2 + \delta_2) \qquad\text{and}\qquad a_2 + a_3 = \mu + 2c_1 + 2c_2.$$

> **Definition 4 (Geometric inputs `(F1)`-`(F4)`).** Call $\tilde x \in \tilde X$ a *supersingular index* if $\ell$ is the unique prime $p$ with $(\tilde d_1, -\tilde m)_p = -1$ (by Proposition 2(2), this automatically implies $\ell \mid \tilde m$ and $t_\ell(d_i) \neq \mathsf{L}$). A *system of inputs* for $(d_1, d_2, \ell)$ consists of $\nu \in \mathbb{Q}$ and functions $n, \iota \colon \tilde X \to \mathbb{Z}_{\ge 0}$ satisfying:
> * **(F1)** $\nu = H + \sum_{\tilde x \in \tilde X} \iota(\tilde x)\,n(\tilde x)$;
> * **(F2)** $n(\tilde x) = 0$ whenever $\tilde x$ is not a supersingular index;
> * **(F3)** for each supersingular index $\tilde x$ and each prime $p \neq \ell$, there exist $\tau_{1,p}, \tau_{2,p} \in M_2(\mathbb{Z}_p)$ with invariants $(d_1, d_2, x)$ such that $n(\tilde x) = \prod_{p \neq \ell} c_p$, where $c_p$ is the number of common optimal vertices of $\tau_{1,p}, \tau_{2,p}$ in $T_p$;
> * **(F4)** for each supersingular index $\tilde x$, $\iota(\tilde x) = I_\ell(\delta_1, s_1;\, \delta_2, s_2;\, v_\ell(\tilde m))$.

> **Theorem 5 (Assembly of the valuation formula from `(F1)`-`(F4)`).** For any imaginary quadratic discriminants $d_1 \neq d_2$ and any prime $\ell$:
> 1. a system of inputs $(\nu, n, \iota)$ exists (so `(F1)`-`(F4)` are mutually consistent);
> 2. every system of inputs satisfies $\nu = V_\ell(d_1, d_2)$ and $W(d_1) W(d_2)\,\nu = \widehat V_\ell(d_1, d_2)$.

> **Proposition 6 (Interpretation via ideals of $\mathcal{O}_{d_1}$ at odd $p$).** Let $p \neq \ell$ be an odd prime, let $m = (d_1 d_2 - x^2)/4 \neq 0$ with $\mu := v_p(m) \ge 1$, and put $\mathcal{O}_p := \mathbb{Z}_p[\tau_1]$ and $\mathfrak{D}_p := \sqrt{d_1}\,\mathcal{O}_p$. Then $N_p(m)$ counts pairs $(\mathfrak{b}, \beta)$ consisting of an invertible ideal $\mathfrak{b} \subseteq \mathcal{O}_p$ of norm $p^\mu$ and a generator $\beta$ of $\mathfrak{b}$, taken modulo norm-one units congruent to $1$ modulo $\mathfrak{D}_p$, subject to:
> * **(D0)** $N(\beta) = -m$;
> * **(D1)** $\beta \equiv \frac{1}{2}(x + d_2\sqrt{d_1}) \pmod{\mathfrak{D}_p}$;
> * **(D2)** if $p \mid f_2$ and $p \mid x$, then $\beta \not\equiv \frac{1}{2}(x + \frac{d_2}{p}\sqrt{d_1}) \pmod{p\mathfrak{D}_p}$.

## Role in the development

This document completes the proof of the main valuation formula (Theorem 4 of [q-3-0-1.md](q-3-0-1.md)). Proposition 1 couples [thm-tree-dictionary.md](thm-tree-dictionary.md) and [thm-local-pair.md](thm-local-pair.md), Proposition 2 reduces the supersingular index test to a single Hilbert symbol condition while certifying the parity conditions required by $I_\ell$, Lemma 3 computes the Gross-Keating invariants at $\ell$, Theorem 5 assembles the global formula from `(F1)`-`(F4)`, and Proposition 6 closes the circle back to Chapter 2's ideal counts at odd conductor primes.

## Proof

### Proof of Proposition 1

For (1), maximality of $w = w_p(d)$ ensures that $\tilde d = d^{(p)}$ cannot equal $p^2 e$ with $e \equiv 0, 1 \pmod 4$: thus $p^2 \nmid \tilde d$ for odd $p$, and for $p = 2$ an even $\tilde d = 4e$ forces $e \equiv 2, 3 \pmod 4$ ($\tilde d \equiv 8, 12 \pmod{16}$), making $\tilde d$ fundamental at $p$ of type $t_p(d)$. If $d = Df^2$ with $f = p^a g$ ($p \nmid g$), then $Dg^2 \equiv 0, 1 \pmod 4$ gives $a \le w$, while $a < w$ would contradict fundamentality of $D$.

For (2), $d_1 d_2 > x^2 \ge 0$ and $x \equiv d_1 d_2 \pmod 2$ give $d_1, d_2 \neq 0$ and $m \in \mathbb{Z}_{\ge 1}$. [thm-local-pair.md](thm-local-pair.md) (Theorem 4) supplies the existence criterion, and part (1) with [thm-tree-dictionary.md](thm-tree-dictionary.md) (Theorem 7) identifies the optimal vertex count with $N_p(m)$ whenever $(d_1, -m)_p = 1$ (both sides vanishing otherwise).

For (3), evaluating Definition 1 of [q-3-0-1.md](q-3-0-1.md) at $\mu = 0$ gives $B = \sigma_k(0) = 1$ (if $w_1 + w_2 > 0$) or $\sigma_{a_1 + a_2}(0) = 1$ (if $w_1 = w_2 = 0$), outside the single excluded case $p = 2$, $t_1 = t_2 = \mathsf{L}$, $w_1 = w_2 = 0$; that case cannot occur with $2 \nmid m$, because $d_1 \equiv d_2 \equiv 1 \pmod 8$ and $x^2 \equiv 1 \pmod 8$ force $8 \mid d_1 d_2 - x^2$, hence $2 \mid m$. $\blacksquare$

### Proof of Proposition 2

Part (1) follows from [thm-local-pair.md](thm-local-pair.md) (Theorem 4), because the existence of a matrix pair over $\mathbb{Z}_p$ with invariants $(\tilde d_1, \tilde d_2, \tilde x)$ is symmetric in $\tilde d_1$ and $\tilde d_2$.

For (2), we first prove the contrapositive of the three non-vanishing conditions via [thm-local-pair.md](thm-local-pair.md) (Theorem 1(2)). If $t_\ell(d_1) = \mathsf{L}$, then $\tilde d_1$ is a square in $\mathbb{Z}_\ell$, giving $(\tilde d_1, -\tilde m)_\ell = 1$; symmetrically for $t_\ell(d_2) = \mathsf{L}$ (or directly via $(t, 2, \tilde x)$ for $\tilde d_2 = t^2$). Suppose $\ell \nmid \tilde m$. For odd $\ell$: if $\ell \nmid \tilde d_1$, Theorem 1(1) of [thm-local-pair.md](thm-local-pair.md) gives $(\tilde d_1, -\tilde m)_\ell = 1$; if $\ell \mid \tilde d_1$, then $-4\tilde m \equiv \tilde x^2 \pmod\ell$ makes $-\tilde m$ a square in $\mathbb{Z}_\ell$. For $\ell = 2$: $\tilde d_1 \equiv 1 \pmod 8$ has type $\mathsf{L}$, and $\tilde d_1 \equiv 5 \pmod 8$ gives $(\tilde d_1, -\tilde m)_2 = 1$ since both entries are odd and $\tilde d_1 \equiv 1 \pmod 4$. Otherwise $\tilde d_1 = 4e$ and $\tilde x = 2y$ with $\tilde m = e\tilde d_2 - y^2$: if $e \equiv 3 \pmod 4$, then $e\tilde d_2, -y^2 \in \{0, 3\} \pmod 4$ with odd sum gives $-\tilde m \equiv 1 \pmod 4$; if $e = 2u$ ($u$ odd), then $y$ is odd and $-\tilde m \equiv 1$ or $1 - 2u \pmod 8$ according as $\tilde d_2 \equiv 0$ or $1 \pmod 4$; in both cases $(e, -\tilde m)_2 = 1$.

Thus $(\tilde d_1, -\tilde m)_\ell = -1$ forces $t_\ell(d_i) \in \{\mathsf{V}, \mathsf{E}\}$ and $\mu \ge 1$. If either type is $\mathsf{V}$ (say $t_\ell(d_1) = \mathsf{V}$ by (1)), an even $\mu = 2k$ would write $\tilde m = m'\ell^{2k}$ ($\ell \nmid m'$) and give $(\tilde d_1, -\tilde m)_\ell = (\tilde d_1, -m')_\ell = 1$ (since $\ell \nmid \tilde d_1$ for odd $\ell$ and $\tilde d_1 \equiv 5 \pmod 8$ for $\ell = 2$), so $\mu$ is odd. Finally, for $\mathsf{V}/\mathsf{E}$ and $\mathsf{E}/\mathsf{E}$: when $\ell$ is odd, $\ell \mid \tilde d_1 \tilde d_2$ and $\ell \mid \tilde m$ force $\ell \mid \tilde x$, so $4\tilde m = \tilde d_1\tilde d_2 - \tilde x^2$ gives $\mu = 1$ for $\mathsf{V}/\mathsf{E}$ and $\mu \ge 2$ for $\mathsf{E}/\mathsf{E}$; when $\ell = 2$, type $\mathsf{E}$ has $\tilde d_i = 4e$ ($e \equiv 2, 3 \pmod 4$) and $\tilde x = 2y$, giving $\tilde m = eD' - y^2 \not\equiv 0 \pmod 4$ ($\mu = 1$) for $\mathsf{V}/\mathsf{E}$ and $2 \mid y$, $4 \mid \tilde m$ ($\mu \ge 2$) for $\mathsf{E}/\mathsf{E}$. $\blacksquare$

### Proof of Lemma 3

Normalize the valuation on $B_\ell$ by $v_B(\ell) = 2$. Because $2v_\ell(\operatorname{tr}(x\bar y)) \ge v_B(x) + v_B(y)$ for all $x, y \in B_\ell$, sorting any $\mathbb{Z}_\ell$-basis of $L$ by valuation automatically satisfies the Gross-Keating off-diagonal bounds, so the invariants are obtained by maximizing the sorted valuations lexicographically. Since $1 \in L$, the first invariant is $0$. On nonscalar classes in $L/\mathbb{Z}_\ell$, define $n(\varphi) := \max_{a \in \mathbb{Z}_\ell} v_B(\varphi - a)$. Choosing a primitive class maximizing $n$ and completing it to a basis of $L/\mathbb{Z}_\ell$ shows that $a_2$ and $a_3$ are the minimum and maximum of $n$ on primitive classes.

The two generators $\ell^{c_i}\omega_i$ satisfy $n(\ell^{c_i}\omega_i) = 2c_i + \delta_i$ (an unramified generator remains nonscalar modulo the maximal ideal, while a ramified uniformizer has valuation $1$, which no scalar attains), yielding $a_2 = \min(2c_1 + \delta_1, 2c_2 + \delta_2)$. Adjoining the product of the two optimized representatives yields a valuation-orthogonal basis of the generated order whose reduced discriminant has valuation $a_2 + a_3 = \mu + 2c_1 + 2c_2$. $\blacksquare$

### Proof of Theorem 5

Set $\lambda := \ell^{s_1 + s_2}$. For $\tilde x \in \tilde X$, $d_1 d_2 = \lambda^2 \tilde d_1 \tilde d_2$ implies $x^2 < d_1 d_2$, $x \equiv d_1 d_2 \pmod 2$, and $m = \lambda^2 \tilde m$, so $v_p(m) = v_p(\tilde m)$ for every $p \neq \ell$. Furthermore, scaling by squares preserves the Hilbert symbol ([thm-local-pair.md](thm-local-pair.md), Theorem 1(1)), so at a supersingular index $\tilde x$ we have $(d_1, -m)_p = (\tilde d_1, -\tilde m)_p = 1$ for every $p \neq \ell$.

For (2), discard non-supersingular indices by (F2). At each supersingular index $\tilde x$ and each $p \neq \ell$, Proposition 1(2)-(3) evaluates the factor $c_p$ in (F3) as $N_p(m)$, with $c_p = 1$ whenever $p \nmid \tilde m$. Thus $n(\tilde x) = \prod_{p \mid \tilde m,\ p \neq \ell} N_p(m)$. Substituting this product and (F4) into (F1) yields $\nu = V_\ell(d_1, d_2)$ and $W(d_1)W(d_2)\,\nu = \widehat V_\ell(d_1, d_2)$. For (1), Proposition 1(2) supplies the local matrix pairs over $\mathbb{Z}_p$ at every supersingular index and $p \neq \ell$ (since $(d_1, -m)_p = 1$), so defining $\iota, n, \nu$ by the right-hand sides satisfies `(F1)`-`(F4)`. $\blacksquare$

### Proof of Theorem 4 of [q-3-0-1.md](q-3-0-1.md)

Up to sign, $J(d_1, d_2)$ is the resultant of the Hilbert class polynomials of $d_1$ and $d_2$, so $v_\ell(J(d_1, d_2))$ is a sum of intersection multiplicities on the $j$-line in characteristic $\ell$. At a supersingular reduction $E_0$, pulling back the two CM divisors to the deformation space of $E_0$ produces the quasi-canonical lifting divisors of levels $s_1, s_2$, indexed by conjugate pairs of optimal embeddings of $\mathcal{O}_{\tilde d_i}$ into $\operatorname{End}(E_0)$ (which exist only when the definite quaternion algebra $(\tilde d_1, -\tilde m)$ is ramified precisely at $\ell$ and $\infty$, giving (F2)). Matching maximal orders locally away from $\ell$ gives (F3), while pairs with the same embedded field (plus ordinary points when $\ell$ splits) contribute the diagonal term $H$ in (F1).

For distinct embedded fields at a supersingular index $\tilde x$, Gross's lifting theorem identifies the lifting locus of a generator of conductor $\ell^{c_i}$ with the sum of quasi-canonical divisors of levels $0, \dots, c_i$. By bilinearity, the Gross-Keating intersection length $T(c_1, c_2)$ computed via Lemma 3 sums the intersections for all pairs of levels up to $(c_1, c_2)$, so taking the second difference isolates the exact pair $(s_1, s_2)$ and yields $\iota(\tilde x) = I_\ell$ in (F4). Each maximal order gives two isomorphism classes of triples weighted by $1/2$ after normalization by $8/(W_1W_2)$, completing `(F1)`-`(F4)`. Theorem 5(2) now gives $v_\ell(J(d_1, d_2)^{8/(W_1 W_2)}) = V_\ell(d_1, d_2)$. $\blacksquare$

### Proof of Proposition 6

Set $K := \mathbb{Q}_p[\tau_1]$ and let $\tau_1$ act on $K$ by left multiplication. If $(d_1, -m)_p = -1$, then $-m$ is not a norm from $K$, so both sides vanish. Assume $(d_1, -m)_p = 1$, choose $\nu \in K$ with $N(\nu) = -4m$, and define $\tau_2(z) := (az + \frac{1}{2}\nu\bar z)/\sqrt{d_1}$ with $a := \frac{1}{2}(x + d_2\sqrt{d_1})$, so $\tau_1, \tau_2$ have invariants $(d_1, d_2, x)$.

The vertices of $T_p$ at which $\mathcal{O}_p$ embeds optimally are the homothety classes $[\gamma\mathcal{O}_p]$ ($\gamma \in K^\times$). Conjugating by $\gamma$ turns $\tau_2$ on $\gamma\mathcal{O}_p$ into $z \mapsto (az - \beta\bar z)/\sqrt{d_1}$ on $\mathcal{O}_p$, where $\beta := -\frac{1}{2}\nu\bar\gamma/\gamma$ satisfies $N(\beta) = -m$. This operator preserves $\mathcal{O}_p$ if and only if $(a - \beta)/\sqrt{d_1} \in \mathcal{O}_p$, i.e., (D1), which places $\beta \in \mathcal{O}_p$ and makes $\mathfrak{b} := \beta\mathcal{O}_p$ an invertible ideal of norm $p^\mu$. Optimality of $\mathbb{Z}_p[\tau_2]$ fails precisely when $p \mid f_2$ and $(\tau_2 - k)/p$ preserves $\gamma\mathcal{O}_p$, which translates by the same calculation to $p \mid x$ and the negated congruence in (D2). By Hilbert's Theorem 90, $\gamma \mapsto \bar\gamma/\gamma$ bijects $K^\times/\mathbb{Q}_p^\times$ onto norm-$1$ elements of $K$, so classes $[\gamma\mathcal{O}_p]$ correspond bijectively to elements $\beta$ of norm $-m$ modulo $G := \{\bar\epsilon/\epsilon : \epsilon \in \mathcal{O}_p^\times\}$. Since $p$ is odd, every $\eta \in \mathcal{O}_p^\times$ of norm $1$ with $\eta \equiv 1 \pmod{\mathfrak{D}_p}$ lies in $G$ (taking $\epsilon = 1 + \bar\eta$ when $p \mid d_1$, or $\epsilon = (u^{-1}, 1)$ in the split unramified case, and $\epsilon = 1 + \bar\eta$ or $\sqrt{d_1}(1 - \bar\eta)$ in the inert unramified case). Proposition 1(2) concludes the proof. $\blacksquare$

## Remarks

Direct evaluation of $\widehat V_\ell(d_1, d_2)$ matches $8\,v_\ell(J(d_1, d_2))$ computed independently in PARI/GP on all $227$ triples of a test suite spanning $53$ triples from $17$ pairs of class-number-one discriminants together with $174$ regime representatives covering $\ell = 2, 3, \ge 5$, conductor divisibility by $\ell$ (none in $96$, one in $78$, both in $53$), all local type combinations ($82$ cases at $\ell = 2$ with $18$ doubly ramified), nontrivial conductors away from $\ell$, and $40$ cases with $H \neq 0$.

## Appendix: Lean correspondence

All declarations lie in `QuadraticOrder` under `singular_moduli/QuadraticOrder/Extensions/`: `GlobalCount.lean`, `LocalCount.lean`, `SupersingularIndex.lean`, `SupersingularAtTwo.lean`, `SupersingularValuation.lean`, `TheoremF.lean`, and `GlobalFormula.lean`.

| Statement | Lean declarations | File |
|---|---|---|
| Proposition 1(1): local discriminant data | `conductorExpAux_{le,spec}`, `not_of_conductorExpAux_lt`, `maximalDisc_{emod_four,ne_zero}`, `two_mul_conductorExp_le`, `pow_conductorExp_dvd`, `eq_pow_mul_maximalDisc`, `not_emod_four_of_maximalDisc_eq`, `sq_emod_{eight,four}_of_odd`, `exists_isFundamentalAtInt_maximalDisc`, `isFundamentalAtInt_maximalDisc`, `mul_sq_emod_four`, `exists_eq_pow_mul_of_ne_zero`, `primeVal_natAbs_pow_mul`, `pow_mul_ediv_pow`, `conductorExp_eq_padicValNat` | `GlobalCount.lean` |
| Proposition 1(2)-(3): optimal vertex count & $\mu = 0$ | `sphere_zero`, `sideCount_zero`, `localFactor_zero`, `four_dvd_mul_sub_sq`, `four_mul_mInvariant`, `mInvariant_ne_zero`, `ne_zero_of_mem_admissibleX`, `HasInvariants.{ncard_setOf_isOptimalAt_of_mem_admissibleX,ncard_setOf_isOptimalAt_eq_localFactorAt,ncard_setOf_isOptimalAt_eq_one,hilbertSym_eq_one,ncard_setOf_isOptimalAt_eq_localFactorAt_of_mem_admissibleX}`, `localFactor_eq_one_of_not_dvd`, `localCount`, `localCount_eq_localFactorAt`, `LocalPair.{optimalCount_eq_localCount,optimalCount_eq_localFactorAt_of_mem_admissibleX}`, `nonempty_localPair_iff`, `exists_hasInvariants_iff_of_mem_admissibleX`, `localFactorAt_eq_zero_of_isEmpty` | `GlobalCount.lean`, `LocalCount.lean` |
| Proposition 2: supersingular index, symmetry, valuation parity | `sq_emod_eight`, `exists_eq_two_mul_of_four_mul`, `emod_four_eq_three_of_odd`, `neg_emod_eight_of_odd`, `four_dvd_intCast_sub_one_iff`, `hilbertSym_two_eq_one_of_{odd,two_mul}`, `IsFundamentalAtInt.{not_dvd,isSquare_intCast}`, `hilbertSym_eq_one_of_*`, `ne_zero_of_maximalDisc_ne_zero`, `isSupersingularIndex_iff_{hilbertNegOnlyAt,forall_prime}`, `hilbertNegOnlyAt_iff`, `mInvariant_comm`, `mem_admissibleX_comm`, `hilbertSym_neg_mInvariant_comm`, `not_four_dvd_of_emod_four`, `primeVal_odd_of_vertex`, `not_sq_dvd_of_edge_of_vertex`, `sq_dvd_of_edge_of_edge`, `dvd_mInvariant_of_hilbertSym_eq_neg_one`, `primeVal_mInvariant_*`, `two_le_primeVal_mInvariant`, `IsSupersingularIndex.{hilbertSym_eq_neg_one,primeVal_cases}` | `SupersingularIndex.lean`, `SupersingularAtTwo.lean`, `SupersingularValuation.lean` |
| Definition 4 & Theorem 5: inputs `(F1)`-`(F4)` & global assembly | `factPrimeOfPrimes`, `LocalPair`, `LocalPair.optimalCount*`, `IsSupersingularIndex`, `TheoremFInputs`, `nodup_primeDivisors*`, `mul_pow_mem_admissibleX`, `mInvariant_mul_pow`, `hilbertSym_neg_mInvariant_mul_pow`, `hilbertSym_eq_one_of_hilbertNegOnlyAt`, `finprod_optimalCount`, `TheoremFInputs.{intersection_mul_orderCount,valuation_eq_valuationFormulaRat,unitCount_mul_valuation,nonempty_of_localPair,nonempty}` | `TheoremF.lean`, `LocalCount.lean` |
| Remark: computational bridges & 227-triple verification | `valuationFormula_cast`, `primeVal_eq_padicValNat`, `kroneckerSym_eq_kroneckerAtPrime`, `localType_eq`, `mem_admissibleX`, `mem_primeDivisors` | `GlobalFormula.lean`, `GlobalFormulaVectors.lean` |

## References

- [q-3-0-1.md](q-3-0-1.md), [thm-tree-dictionary.md](thm-tree-dictionary.md), [thm-tree-count.md](thm-tree-count.md), [thm-local-pair.md](thm-local-pair.md).
- B. Gross, *On canonical and quasi-canonical liftings*, Invent. Math. 84 (1986), 321-326.
- B. Gross, K. Keating, *On the intersection of modular correspondences*, Invent. Math. 112 (1993), 225-245.
- J.-P. Serre, *A Course in Arithmetic*, Springer, 1973, Chapter III, Theorem 1.
