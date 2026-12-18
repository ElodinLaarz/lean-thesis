# Ideal counts in the maximal order

## Statement

> **Lemma 1 (Root counts for a fundamental discriminant).** Let $D$ be a fundamental discriminant (of either sign, $D = 1$ allowed) and $p$ a rational prime. Then $\rho_D(1) = 1$, and for every $i \ge 1$,
> $$\rho_D(p^i) = \begin{cases} 2 & \text{if } \chi_p(D) = 1,\\ 0 & \text{if } \chi_p(D) = -1,\\ 1 & \text{if } \chi_p(D) = 0 \text{ and } i = 1,\\ 0 & \text{if } \chi_p(D) = 0 \text{ and } i \ge 2. \end{cases}$$
> In particular, when $p \mid D$, we have $p^2 \nmid g_D(a)$ for every $a \in \mathbb{Z}$.

> **Proposition 2 (Ideal counts in the maximal order).** Let $D$ be a fundamental discriminant (of either sign, $D = 1$ allowed), $p$ a rational prime, and $m \ge 0$. Then
> $$r_D(p^m) = \sum_{j=0}^{m} \chi_p(D)^j = \begin{cases} m + 1 & \text{if } \chi_p(D) = 1 \text{ ($p$ split)},\\ 1 & \text{if } \chi_p(D) = 0 \text{ ($p$ ramified), or } \chi_p(D) = -1,\ m \text{ even},\\ 0 & \text{if } \chi_p(D) = -1 \text{ ($p$ inert) and } m \text{ odd}, \end{cases}$$
> with the convention $0^0 = 1$.

## Role in the development

Lemma 1 and Proposition 2 determine the polynomial root counts $\rho_D(p^i)$ and ideal counts $r_D(p^m)$ in the maximal order $\mathcal{O}_D$. Via the change of variables in [infra-glue.md](infra-glue.md), they directly govern primes away from the conductor and supply the $i > 2w$ regime at conductor primes in [thm-3-1-2.md](thm-3-1-2.md) and [cor-3-1-3.md](cor-3-1-3.md).

## Proof

### Proof of Lemma 1

Expanding via $4\cdot\frac{D^2 - D}{4} = D^2 - D$ gives three identities valid for all integers $a, x, t$:
$$4g_D(a) = (2a - D)^2 - D, \qquad g_D(x) = (x - a)\bigl(x - (D - a)\bigr) + g_D(a), \qquad g_D(a + t) = g_D(a) + (2a - D)t + t^2.$$

First suppose $p \nmid D$. If $\chi_p(D) = -1$, then $g_D$ has no root modulo $p$: for odd $p$ the first identity would make $D$ a square modulo $p$, while for $p = 2$ we have $D = 8j + 5$, making $\frac{D^2 - D}{4}$ odd and $a^2 - Da$ even for every $a \in \mathbb{Z}$. Thus $\rho_D(p^i) = 0$ for all $i \ge 1$.

If $\chi_p(D) = 1$, then $g_D$ has a root modulo $p$: for odd $p$, choose $y^2 \equiv D \pmod p$ and take $a = (y + D)\frac{p+1}{2}$ so $2a - D \equiv y \pmod p$; for $p = 2$, $D = 8j + 1$ gives $2 \mid g_D(0) = 2j(8j + 1)$. Any root $a$ modulo $p$ satisfies $p \nmid 2a - D$ by the first identity, since $p \nmid D$. Inducting on $i \ge 1$, if $g_D(a) = p^i u$, choosing $t \equiv -u(2a - D)^{-1} \pmod p$ makes $g_D(a + t p^i) \equiv 0 \pmod{p^{i+1}}$ by the third identity, so a root $a$ modulo $p^i$ exists for every $i \ge 1$. For any $x$, the second identity gives $p^i \mid g_D(x) \iff p^i \mid (x - a)(x - (D - a))$; because the two factors differ by $D - 2a \not\equiv 0 \pmod p$, $p$ divides at most one of them, yielding the two distinct roots $a$ and $D - a$ modulo $p^i$ and hence $\rho_D(p^i) = 2$.

Now suppose $\chi_p(D) = 0$, so $p \mid D$. A root modulo $p$ exists: $p \mid g_D(0)$ for odd $p$ (from $4g_D(0) = D(D - 1)$), and $2 \mid g_D(k) = k(k - 1)$ when $p = 2$ and $D = 4k$. Any root $a$ modulo $p$ satisfies $p \mid 2a - D$ by the first identity, so by the second identity every root $x$ modulo $p$ satisfies $x \equiv a \pmod p$, giving $\rho_D(p) = 1$. Finally, $p^2 \nmid g_D(a)$ for all $a \in \mathbb{Z}$: for odd $p$, $p^2 \mid g_D(a)$ together with $p \mid 2a - D$ would force $p^2 \mid D$ in the first identity, contradicting fundamentality; for $p = 2$, writing $D = 4k$ with $k \equiv 2$ or $3 \pmod 4$ gives $g_D(a) = (a - 2k)^2 - k \equiv -k$ or $1 - k \pmod 4$, never $0 \pmod 4$. Hence $\rho_D(p^i) = 0$ for all $i \ge 2$. $\blacksquare$

### Proof of Proposition 2

As $k$ runs from $\lceil m/2 \rceil$ to $m$ in [lem-3-2-4.md](lem-3-2-4.md) (Theorem 2(3)), the exponent $2k - m$ visits each integer $i \in \{0, \dots, m\}$ with $i \equiv m \pmod 2$ once. Substituting Lemma 1 and $\rho_D(1) = 1$ yields $1 + 2(m/2) = m + 1$ (even $m$) or $2\frac{m+1}{2} = m + 1$ (odd $m$) when $\chi_p(D) = 1$; $1$ (even $m$) or $0$ (odd $m$) when $\chi_p(D) = -1$; and $1$ when $\chi_p(D) = 0$ (from $\rho_D(1) = 1$ for even $m$ and $\rho_D(p) = 1$ for odd $m$). All three cases match $\sum_{j=0}^{m} \chi_p(D)^j$. $\blacksquare$

## Appendix: Lean correspondence

Abbreviations under `singular_moduli/QuadraticOrder/`: `IR` = `RootCounting/IntegerRoots.lean`, `RC` = `RootCounting/Maximal.lean`, `Sym` = `RootCounting/Symbol.lean`, `MC` = `MaximalCase.lean`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Lemma 1: root-count helpers & identities | `eval_map_poly_eq_zero_iff_dvd_normEval`, `rootCountMod_eq_{zero,one,two}`, `rootCountMod_pow_zero`, `four_mul_normEval`, `normEval_eq_mul_add`, `normEval_add` | `IR` | **Proved** |
| Lemma 1: Kronecker symbol bridges | `IsFundamentalDiscriminant.emod_four`, `kroneckerAtPrime_two_eq_*`, `kroneckerAtPrime_eq_zero_iff_of_ne_two`, `IsFundamentalDiscriminant.not_sq_dvd_of_ne_two` | `Sym` | **Proved** |
| Lemma 1: roots mod $p$, Hensel lift, ramified primes, full table | `not_dvd_and_exists_dvd_normEval_of_kroneckerAtPrime_eq_one`, `not_dvd_normEval_of_kroneckerAtPrime_eq_neg_one`, `dvd_of_kroneckerAtPrime_eq_zero`, `not_dvd_two_mul_sub_of_dvd_normEval`, `exists_dvd_normEval_pow_succ`, `exists_dvd_normEval_pow`, `dvd_normEval_pow_iff`, `rootCountMod_prime_pow_eq_{two,zero}`, `exists_dvd_normEval_of_dvd`, `dvd_two_mul_sub_of_dvd_normEval`, `dvd_sub_of_dvd_normEval`, `rootCountMod_prime_eq_one`, `not_sq_dvd_normEval`, `rootCountMod_prime_pow_eq_zero_of_dvd`, `rootCountMod_prime_pow_of_kroneckerAtPrime_eq_*`, `rootCountMod_prime_of_kroneckerAtPrime_eq_zero` | `RC` | **Proved** |
| Proposition 2: ideal counts (split, inert, ramified) | `maximalIdealCount_split`, `maximalIdealCount_inert`, `maximalIdealCount_ramified` | `MC` | **Proved** |

## References

* C. Geiger, *Singular Moduli and the Ideal Class Group*, University of Washington, 2020: §3.1, Proposition 3.1.1 (pp. 11-12).
* D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013: §§5.2-5.3.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999: Ch. I §§3, 6, 8.
