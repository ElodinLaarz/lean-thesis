# Ideal counts in the maximal order

## Statement

Take $D$ fundamental of either sign and put $\mathcal O_D=\mathbb Z[x]/(g_D)$, where $g_D(x)=x^2-Dx+(D^2-D)/4$. We include $D=1$, for which $\mathcal O_1\cong\mathbb Z\times\mathbb Z$. Write $\chi_p(D)=\left(\frac Dp\right)$ for the Kronecker symbol of [notation.md](notation.md).

At index $p$, we count roots of $g_D$ modulo $p$. To use the [normal form](lem-3-2-4.md) at every higher index, we need to know which of these roots lift. Each simple root lifts uniquely through all powers of $p$. A double root stops at the first power, and this is the step that uses the fundamentality of $D$. We call an integer $a$ a root modulo $N$ when $N\mid g_D(a)$.

> **Lemma 1 (Counting roots through integer representatives).** Let $N \ge 1$. A residue class $x \in \mathbb{Z}/N\mathbb{Z}$ is a root of $g_D$ if and only if $N \mid g_D(\tilde x)$ for its integer representative $\tilde x$. In particular, $\rho_D(1) = 1$, and:
> * **(R0)** $\rho_D(N) = 0$ if $g_D$ has no integer root modulo $N$;
> * **(R1)** $\rho_D(N) = 1$ if $g_D$ has a root $a$ modulo $N$ and every root $x$ modulo $N$ satisfies $x \equiv a \pmod N$;
> * **(R2)** $\rho_D(N) = 2$ if there exist $a \not\equiv b \pmod N$ such that $N \mid g_D(x)$ if and only if $x \equiv a$ or $x \equiv b \pmod N$.

> **Lemma 2 (Three identities for $g_D$).** For all integers $a, x, t$:
> $$4\,g_D(a) = (2a - D)^2 - D, \tag{I1}$$
> $$g_D(x) = (x - a)\bigl(x - (D - a)\bigr) + g_D(a), \tag{I2}$$
> $$g_D(a + t) = g_D(a) + (2a - D)\,t + t^2. \tag{I3}$$

> **Lemma 3 (The Kronecker symbol and roots modulo $p$).** Let $p$ be a prime.
> * **(a)** If $\left(\frac{D}{p}\right) = 1$, then $p \nmid D$ and $g_D$ has a root modulo $p$.
> * **(b)** If $\left(\frac{D}{p}\right) = -1$, then $g_D$ has no root modulo $p$.
> * **(c)** If $\left(\frac{D}{p}\right) = 0$, then $p \mid D$.

> **Lemma 4 (Unramified primes: Hensel lifting and two roots).** Let $p$ be a prime with $p \nmid D$.
> * **(a)** If $p \mid g_D(a)$, then $p \nmid 2a - D$.
> * **(b)** If $i \ge 1$ and $p^i \mid g_D(a)$, there exists $b \in \mathbb{Z}$ with $p^{i+1} \mid g_D(b)$.
> * **(c)** If $g_D$ has a root modulo $p$, it has a root modulo $p^i$ for every $i \ge 0$.
> * **(d)** If $i \ge 1$ and $p^i \mid g_D(a)$, then $p^i \mid g_D(x)$ if and only if $x \equiv a$ or $x \equiv D - a \pmod{p^i}$, and $a \not\equiv D - a \pmod{p^i}$.
> * **(e)** For $i \ge 1$, $\rho_D(p^i) = 2$ if $g_D$ has a root modulo $p$, and $\rho_D(p^i) = 0$ if it has none (the second assertion holds for every prime $p$).

> **Lemma 5 (Ramified primes: one root modulo $p$, none modulo $p^2$).** Let $p$ be a prime dividing $D$.
> * **(a)** $g_D$ has a root modulo $p$.
> * **(b)** If $p \mid g_D(a)$ and $p \mid g_D(x)$, then $x \equiv a \pmod p$; hence $\rho_D(p) = 1$.
> * **(c)** Because $D$ is fundamental, $p^2 \nmid g_D(a)$ for every integer $a$, so $\rho_D(p^i) = 0$ for all $i \ge 2$.

> **Proposition 6 (Root counts of $g_D$ for a fundamental discriminant).** Let $D$ be a fundamental discriminant, $p$ a prime, and $i \ge 1$. Then $\rho_D(1) = 1$ and
> $$\rho_D(p^i) = \begin{cases} 2 & \text{if } \left(\frac{D}{p}\right) = 1,\\[2pt] 0 & \text{if } \left(\frac{D}{p}\right) = -1,\\[2pt] 1 & \text{if } \left(\frac{D}{p}\right) = 0 \text{ and } i = 1,\\[2pt] 0 & \text{if } \left(\frac{D}{p}\right) = 0 \text{ and } i \ge 2. \end{cases}$$

> **Proposition 7 (Ideal counts in the maximal order).** Let $D$ be a fundamental discriminant (of either sign, $D = 1$ allowed), let $p$ be a rational prime, and let $m \ge 0$. Then
> $$r_D(p^m) = \sum_{j=0}^{m} \left(\frac{D}{p}\right)^{\!j}$$
> (with $0^0 = 1$). Explicitly,
> $$r_D(p^m) = \begin{cases} m + 1 & \text{if } \left(\frac{D}{p}\right) = 1 \text{ ($p$ split)},\\[3pt] 1 & \text{if } \left(\frac{D}{p}\right) = -1 \text{ and } m \text{ is even ($p$ inert), or } \left(\frac{D}{p}\right) = 0 \text{ ($p$ ramified)},\\[3pt] 0 & \text{if } \left(\frac{D}{p}\right) = -1 \text{ and } m \text{ is odd ($p$ inert)}. \end{cases}$$

## Role in the development

For example, at an inert prime the polynomial has no root modulo $p$, so it has none modulo any higher power. The [normal form](lem-3-2-4.md) leaves only the term of modulus $1$, which occurs exactly when $m$ is even. The sole ideal in that case is $p^{m/2}\mathcal O_D$. We use the same count [away from the conductor](infra-glue.md) of a smaller order. At a [conductor prime](thm-3-1-2.md) the roots can persist for several levels before the splitting type becomes visible.

## Proof

### Proof of Lemma 1

Because $g_D \in \mathbb{Z}[x]$, the divisibility $N \mid g_D(a)$ depends only on $a \bmod N$, so $\rho_D(N)$ counts the residue classes modulo $N$ of integer roots. At $N = 1$, every integer is congruent to $0$, giving $\rho_D(1) = 1$. $\blacksquare$

### Proof of Lemma 2

Each identity follows by expanding both sides using $4 \cdot \frac{D^2 - D}{4} = D^2 - D$. $\blacksquare$

### Proof of Lemma 3

Suppose $p$ is odd. Part (c) holds because the Legendre symbol vanishes if and only if $p \mid D$. For (a), we have $p \nmid D$ and $D \equiv y^2 \pmod p$ for some $y \in \mathbb{Z}$; setting $a := (y + D)\frac{p+1}{2}$ gives $2a - D \equiv y \pmod p$, so (I1) yields $4g_D(a) \equiv y^2 - D \equiv 0 \pmod p$ and hence $p \mid g_D(a)$. For (b), if $p \mid g_D(a)$, then (I1) makes $D \equiv (2a - D)^2 \pmod p$ a square modulo $p$, incompatible with $\left(\frac{D}{p}\right) = -1$.

Suppose $p = 2$. For (c), $D \equiv 0$ or $1 \pmod 4$ together with $D \not\equiv 1, 5 \pmod 8$ forces $4 \mid D$. For (a), $D = 8j + 1$ is odd and $g_D(0) = 2j(8j + 1)$ is even. For (b), $D = 8j + 5$ gives $\frac{D^2 - D}{4} = (8j + 5)(2j + 1)$ odd, while $a^2 - Da = a(a - D)$ is even for every integer $a$, so $g_D(a)$ is always odd. $\blacksquare$

### Proof of Lemma 4

If $p$ divided both $g_D(a)$ and $2a-D$, then (I1) would give $p\mid D$, proving (a).

For (b), write $g_D(a)=p^i u$. Every candidate for a lift is $b=a+t p^i$ with $t$ taken modulo $p$. By (I3), we need $u+t(2a-D)\equiv 0\pmod p$, since $2i\ge i+1$. Part (a) gives a unique choice of $t$ modulo $p$. Explicitly, choose $s,r\in\mathbb Z$ with $sp+r(2a-D)=1$ and take $t=-ur$. Then
$$g_D(b) = p^i u\bigl(1 - r(2a - D)\bigr) + t^2 p^{2i} = p^{i+1} u s + t^2 p^{2i},$$
which is divisible by $p^{i+1}$ since $2i \ge i + 1$. Induction on $i$ yields (c). For (d), identity (I2) gives $p^i \mid g_D(x) \iff p^i \mid (x - a)(x - (D - a))$. The two factors differ by $D - 2a$, which is coprime to $p$ by (a), so $p$ divides at most one of them; hence $p^i$ divides one factor and $a \not\equiv D - a \pmod{p^i}$. Combining (c), (d), and Lemma 1 proves (e), since any root modulo $p^i$ reduces to a root modulo $p$. $\blacksquare$

### Proof of Lemma 5

For (a), when $p$ is odd we have $4g_D(0) = D(D - 1) \equiv 0 \pmod p$, so $p \mid g_D(0)$; when $p = 2$, writing $D = 4k$ gives $g_D(k) = k(k - 1)$, which is even. For (b), $p \mid g_D(a)$ and (I1) yield $p \mid (2a - D)^2$, hence $p \mid 2a - D$. By (I2), $p$ divides either $x - a$ or $x - (D - a) = (x - a) + (2a - D)$, so $p \mid x - a$ in both cases, giving $\rho_D(p) = 1$ by Lemma 1(R1).

For (c), suppose $p^2 \mid g_D(a)$. When $p$ is odd, $p \mid 2a - D$ by (b), so (I1) forces $p^2 \mid D$, contradicting fundamentality of $D$. When $p = 2$, write $D = 4k$ with $k \equiv 2$ or $3 \pmod 4$; then $g_D(a) = (a - 2k)^2 - k$ is congruent to $-k \pmod 4$ for even $a$ and $1 - k \pmod 4$ for odd $a$, neither of which vanishes modulo $4$. Thus $p^2 \nmid g_D(a)$, so $\rho_D(p^i) = 0$ for all $i \ge 2$. $\blacksquare$

### Proof of Proposition 6

Translate $\left(\frac{D}{p}\right)$ via Lemma 3, then apply Lemma 4(e) when $p \nmid D$ and Lemma 5(b)-(c) when $p \mid D$. $\blacksquare$

### Proof of Proposition 7

By [lem-3-2-4.md](lem-3-2-4.md) (Theorem 8), $r_D(p^m) = \sum_{k = \lceil m/2 \rceil}^{m} \rho_D(p^{2k - m})$. As $k$ runs from $\lceil m/2 \rceil$ to $m$, the exponent $2k - m$ visits each $i \in \{0, \dots, m\}$ with $i \equiv m \pmod 2$ once, giving
$$r_D\bigl(p^{2n}\bigr) = \rho_D(1) + \sum_{j=1}^{n} \rho_D\bigl(p^{2j}\bigr), \qquad r_D\bigl(p^{2n+1}\bigr) = \sum_{j=0}^{n} \rho_D\bigl(p^{2j+1}\bigr).$$
Substitute Proposition 6 and $\rho_D(1) = 1$. If $p$ splits, every term with positive exponent equals $2$, giving $1 + 2n$ for $m = 2n$ and $2(n + 1)$ for $m = 2n + 1$, so $r_D(p^m) = m + 1$. If $p$ is inert, every term with positive exponent vanishes, leaving $1$ for even $m$ and $0$ for odd $m$. If $p$ ramifies, only $\rho_D(1) = 1$ survives when $m$ is even and only $\rho_D(p) = 1$ survives when $m$ is odd, giving $r_D(p^m) = 1$. Checking $\chi \in \{1, -1, 0\}$ matches $\sum_{j=0}^m \chi^j$ in each case. $\blacksquare$

## Remarks

**The role of fundamentality.** Lemmas 1-4 require only $D \equiv 0$ or $1 \pmod 4$. Fundamentality enters only in Lemma 5(c) to exclude roots of $g_D$ modulo $p^2$ at ramified primes. For a non-maximal order $\mathcal{O}_d$ with $p \mid f$, $g_d$ acquires roots modulo higher powers of $p$, generating the extra ideals counted in [thm-3-1-2.md](thm-3-1-2.md).

## Appendix: Lean correspondence

Abbreviations under `singular_moduli/QuadraticOrder/`: `IR` = `RootCounting/IntegerRoots.lean`, `RC` = `RootCounting/Maximal.lean`, `Sym` = `RootCounting/Symbol.lean`, `MC` = `MaximalCase.lean`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Lemma 1 (counting roots via integer representatives) | `eval_map_poly_eq_zero_iff_dvd_normEval`, `rootCountMod_eq_zero`, `rootCountMod_eq_one`, `rootCountMod_eq_two`, `rootCountMod_pow_zero` | `IR` | **Proved** |
| Lemma 2 (identities (I1)-(I3)) | `four_mul_normEval`, `normEval_eq_mul_add`, `normEval_add` | `IR` | **Proved** |
| Kronecker symbol bridges | `IsFundamentalDiscriminant.emod_four`, `kroneckerAtPrime_two_eq_*`, `kroneckerAtPrime_eq_zero_iff_of_ne_two`, `IsFundamentalDiscriminant.not_sq_dvd_of_ne_two` | `Sym` | **Proved** |
| Lemma 3 (roots mod $p$ from symbol) | `not_dvd_and_exists_dvd_normEval_of_kroneckerAtPrime_eq_one`, `not_dvd_normEval_of_kroneckerAtPrime_eq_neg_one`, `dvd_of_kroneckerAtPrime_eq_zero` | `RC` | **Proved** |
| Lemma 4 (unramified Hensel step and two roots) | `not_dvd_two_mul_sub_of_dvd_normEval`, `exists_dvd_normEval_pow_succ`, `exists_dvd_normEval_pow`, `dvd_normEval_pow_iff`, `rootCountMod_prime_pow_eq_two`, `rootCountMod_prime_pow_eq_zero` | `RC` | **Proved** |
| Lemma 5 (ramified primes) | `exists_dvd_normEval_of_dvd`, `dvd_two_mul_sub_of_dvd_normEval`, `dvd_sub_of_dvd_normEval`, `rootCountMod_prime_eq_one`, `not_sq_dvd_normEval`, `rootCountMod_prime_pow_eq_zero_of_dvd` | `RC` | **Proved** |
| Proposition 6 (root counts of $g_D$) | `rootCountMod_prime_pow_of_kroneckerAtPrime_eq_*`, `rootCountMod_prime_of_kroneckerAtPrime_eq_zero` | `RC` | **Proved** |
| Proposition 7 (ideal counts: split, inert, ramified) | `maximalIdealCount_split`, `maximalIdealCount_inert`, `maximalIdealCount_ramified` | `MC` | **Proved** |

## References

* C. Geiger, *Singular Moduli and the Ideal Class Group*, University of Washington, 2020: §3.1, Proposition 3.1.1 (pp. 11-12).
* D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013: §§5.2-5.3.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999: Ch. I §§3, 6, 8.
