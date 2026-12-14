# Proposition 3.1.1: Ideal counts in the maximal order

## Statement

Let $D$ be a fundamental discriminant (of either sign, with $D = 1$ allowed): either $D \equiv 1 \pmod 4$ is squarefree, or $D = 4k$ with $k$ squarefree and $k \equiv 2, 3 \pmod 4$. Put
$$g_D(x) \;:=\; x^2 - Dx + \frac{D^2 - D}{4} \;\in\; \mathbb{Z}[x], \qquad \mathcal{O}_D \;:=\; \mathbb{Z}[x]/(g_D).$$
When $D \neq 1$, $\mathcal{O}_D$ is the ring of integers $\mathcal{O}_K$ of $K = \mathbb{Q}(\sqrt{D})$; when $D = 1$, $\mathcal{O}_1 \cong \mathbb{Z} \times \mathbb{Z}$. For an ideal $\mathfrak{a} \subseteq \mathcal{O}_D$, its norm is the additive-subgroup index $[\mathcal{O}_D : \mathfrak{a}] = \#(\mathcal{O}_D/\mathfrak{a})$.

Write $\left(\tfrac{D}{p}\right)$ for the Kronecker symbol at a prime $p$: the Legendre symbol when $p$ is odd, and for $p = 2$ equal to $1$ if $D \equiv 1 \pmod 8$, $-1$ if $D \equiv 5 \pmod 8$, and $0$ if $2 \mid D$. We call $p$ *split*, *inert*, or *ramified* in $\mathcal{O}_D$ according as $\left(\tfrac{D}{p}\right) = 1, -1, 0$.

> **Proposition 3.1.1.** Let $D$ be a fundamental discriminant, let $p$ be a rational prime, and let $m \ge 0$ be an integer. Then
> $$\#\bigl\{\, \mathfrak{a} \subseteq \mathcal{O}_D \text{ ideal} \;:\; [\mathcal{O}_D : \mathfrak{a}] = p^m \,\bigr\} \;=\; \sum_{j=0}^{m} \left(\frac{D}{p}\right)^{\!j}$$
> (with the convention $0^0 = 1$). Explicitly, this count equals:
> $$\begin{cases} m + 1, & \text{if } \left(\frac{D}{p}\right) = 1 \quad (p \text{ split}),\\[2pt] 1, & \text{if } \left(\frac{D}{p}\right) = -1 \text{ and } m \text{ is even } (p \text{ inert}), \text{ or } \left(\frac{D}{p}\right) = 0 \quad (p \text{ ramified}),\\[2pt] 0, & \text{if } \left(\frac{D}{p}\right) = -1 \text{ and } m \text{ is odd } (p \text{ inert}). \end{cases}$$

## Role in the development

This proposition handles the maximal order, and hence also supplies the local factors at primes $p \nmid f$ when counting ideals of arbitrary norm in $\mathcal{O}_d$ ([infra-glue]). Rather than appealing to unique factorization of ideals in $\mathcal{O}_K$ (which requires $D \neq 1$), we obtain the counts directly from the normal-form counting formula of Lemma 3.2.4 together with elementary root counting for $g_D$ modulo powers of $p$. This puts Proposition 3.1.1 and Theorem 3.1.2 on the same footing.

## Proof

Write $r_D(n) := \#\{\mathfrak{a} \subseteq \mathcal{O}_D : [\mathcal{O}_D : \mathfrak{a}] = n\}$ and, for $N \ge 1$,
$$\rho_D(N) \;:=\; \#\bigl\{\, x \in \mathbb{Z}/N\mathbb{Z} \;:\; g_D(x) \equiv 0 \pmod N \,\bigr\}.$$
Because $g_D \in \mathbb{Z}[x]$, divisibility $N \mid g_D(a)$ depends only on $a \bmod N$, so $\rho_D(N)$ counts residue classes of integer roots (with $\rho_D(1) = 1$). By Lemma 3.2.4 ([lem-3-2-4], which holds for every prime $p$ and every integer $D$),
$$r_D(p^m) \;=\; \sum_{k = \lceil m/2 \rceil}^{m} \rho_D\bigl(p^{\,2k-m}\bigr). \tag{CF}$$

We evaluate $\rho_D(p^i)$ using three algebraic identities for $g_D$, all verified by direct expansion (using $4 \cdot \tfrac{D^2 - D}{4} = D^2 - D$):
$$4\,g_D(a) = (2a - D)^2 - D, \tag{I1}$$
$$g_D(x) = (x - a)\bigl(x - (D - a)\bigr) + g_D(a), \tag{I2}$$
$$g_D(a + t) = g_D(a) + (2a - D)\,t + t^2. \tag{I3}$$

**Step 1 (roots modulo $p$ from the Kronecker symbol).** Fix a prime $p$.

* If $\left(\tfrac{D}{p}\right) = 1$, then $p \nmid D$ and $g_D$ has a root modulo $p$. When $p$ is odd, $D \equiv y^2 \pmod p$ for some $y$; putting $a := (y + D)\frac{p+1}{2}$ makes $2a - D \equiv y \pmod p$, so (I1) gives $4g_D(a) \equiv y^2 - D \equiv 0 \pmod p$ and hence $p \mid g_D(a)$. When $p = 2$, $D = 8j + 1$ is odd and $g_D(0) = 2j(8j + 1)$ is even.
* If $\left(\tfrac{D}{p}\right) = -1$, then $g_D$ has no root modulo $p$. When $p$ is odd, $p \mid g_D(a)$ would force $D \equiv (2a - D)^2 \pmod p$ by (I1), contradicting $\left(\tfrac{D}{p}\right) = -1$. When $p = 2$, $D = 8j + 5$ gives $\tfrac{D^2 - D}{4} = (8j + 5)(2j + 1)$ odd, while $a^2 - Da = a(a - D)$ is always even, so $g_D(a)$ is odd for every $a$.
* If $\left(\tfrac{D}{p}\right) = 0$, then $p \mid D$ (for $p = 2$, $D \not\equiv 1, 5 \pmod 8$ and $D \equiv 0, 1 \pmod 4$ force $4 \mid D$).

**Step 2 (unramified primes: Hensel lifting).** Suppose $p \nmid D$. If $p \mid g_D(a)$, then $p \nmid 2a - D$ (otherwise (I1) would give $p \mid D$). Consequently, any root $a$ modulo $p^i$ ($i \ge 1$) lifts to a root modulo $p^{i+1}$: picking integers $s, r$ with $sp + r(2a - D) = 1$, writing $g_D(a) = p^i u$, and putting $b := a - ur\,p^i$, identity (I3) gives
$$g_D(b) = p^i u\bigl(1 - r(2a - D)\bigr) + u^2 r^2 p^{2i} = p^{i+1}us + u^2 r^2 p^{2i} \equiv 0 \pmod{p^{i+1}}.$$
Moreover, once $p^i \mid g_D(a)$ ($i \ge 1$), identity (I2) reads $p^i \mid g_D(x) \iff p^i \mid (x - a)(x - (D - a))$. Because the two factors differ by $D - 2a$, which is prime to $p$, $p$ cannot divide both; hence $p^i \mid g_D(x)$ if and only if $x \equiv a$ or $x \equiv D - a \pmod{p^i}$, and these two roots are distinct modulo $p^i$. Thus for every $i \ge 1$, $\rho_D(p^i) = 2$ when $\left(\tfrac{D}{p}\right) = 1$, and $\rho_D(p^i) = 0$ when $\left(\tfrac{D}{p}\right) = -1$ (as a root modulo $p^i$ would reduce to a root modulo $p$).

**Step 3 (ramified primes).** Suppose $p \mid D$. First, $g_D$ has a root modulo $p$: for odd $p$, $4g_D(0) = D(D - 1)$ is divisible by $p$, so $p \mid g_D(0)$; for $p = 2$, $D = 4k$ gives $g_D(k) = k(k - 1)$, which is even. Any root $a$ modulo $p$ satisfies $p \mid 2a - D$ by (I1), so for any other root $x$ modulo $p$, identity (I2) forces $p$ to divide $x - a$ or $x - (D - a) = (x - a) + (2a - D)$, giving $x \equiv a \pmod p$. Hence $\rho_D(p) = 1$.

When $D$ is fundamental, $g_D$ has no roots modulo $p^2$ (and hence $\rho_D(p^i) = 0$ for all $i \ge 2$). Indeed, if $p^2 \mid g_D(a)$ for odd $p$, then $p \mid 2a - D$ gives $p^2 \mid (2a - D)^2 - 4g_D(a) = D$, contradicting fundamentality ($D$ or $D/4$ is squarefree). For $p = 2$, $D = 4k$ with $k \equiv 2, 3 \pmod 4$, and $g_D(a) = (a - 2k)^2 - k$ is congruent to $-k \pmod 4$ for even $a$ and $1 - k \pmod 4$ for odd $a$, never $0 \pmod 4$.

**Step 4 (summing (CF)).** As $k$ runs from $\lceil m/2 \rceil$ to $m$, the exponent $2k - m$ visits each integer $i \in \{0, \dots, m\}$ with $i \equiv m \pmod 2$ once:
$$r_D\bigl(p^{2n}\bigr) = \rho_D(1) + \sum_{j=1}^{n} \rho_D\bigl(p^{2j}\bigr), \qquad r_D\bigl(p^{2n+1}\bigr) = \sum_{j=0}^{n} \rho_D\bigl(p^{2j+1}\bigr).$$
Inserting the root counts from Steps 1–3 (with $\rho_D(1) = 1$):
* when $\left(\tfrac{D}{p}\right) = 1$, we get $1 + 2n$ for $m = 2n$ and $2(n + 1)$ for $m = 2n + 1$, giving $m + 1$ in both cases;
* when $\left(\tfrac{D}{p}\right) = -1$, all terms with positive exponent vanish, giving $1$ for even $m$ and $0$ for odd $m$;
* when $\left(\tfrac{D}{p}\right) = 0$, only $\rho_D(1) = 1$ (if $m$ is even) or $\rho_D(p) = 1$ (if $m$ is odd) survives, giving $1$ for every $m$.

Checking $\chi \in \{1, -1, 0\}$ directly verifies that $\sum_{j=0}^{m} \chi^j$ agrees with these three counts in every case. $\blacksquare$

## Remarks

1. **Comparison with the thesis.** In the thesis, Proposition 3.1.1 is stated for imaginary quadratic fields ($D < 0$) and proved via unique factorization of ideals in the Dedekind domain $\mathcal{O}_K$. That argument breaks at $D = 1$ (where $\mathcal{O}_1 \cong \mathbb{Z} \times \mathbb{Z}$ is not a domain, with $m + 1$ ideals $p^a\mathbb{Z} \times p^{m-a}\mathbb{Z}$ of index $p^m$), whereas the root-counting proof above works for every fundamental discriminant regardless of sign.
2. **Where fundamentality enters.** Steps 1 and 2 require only $D \equiv 0, 1 \pmod 4$, so the split and inert counts remain valid for any non-fundamental discriminant $d$ with $p \nmid d$. Fundamentality is used solely in Step 3 to rule out roots modulo $p^2$; in non-maximal orders $g_d$ does acquire roots modulo $p^2$ at conductor primes, which is the subject of Theorem 3.1.2.

## Appendix: Lean correspondence

Abbreviations under `singular_moduli/QuadraticOrder/`: `IR` = `RootCounting/IntegerRoots.lean`, `RC` = `RootCounting/Maximal.lean`, `Sym` = `RootCounting/Symbol.lean`, `MC` = `MaximalCase.lean`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Counting roots via integer representatives | `eval_map_poly_eq_zero_iff_dvd_normEval`, `rootCountMod_eq_zero`, `rootCountMod_eq_one`, `rootCountMod_eq_two`, `rootCountMod_pow_zero` | `IR` | **Proved** |
| Three identities (I1)–(I3) | `four_mul_normEval`, `normEval_eq_mul_add`, `normEval_add` | `IR` | **Proved** |
| Kronecker symbol bridges | `IsFundamentalDiscriminant.emod_four`, `kroneckerAtPrime_two_eq_*`, `kroneckerAtPrime_eq_zero_iff_of_ne_two`, `IsFundamentalDiscriminant.not_sq_dvd_of_ne_two` | `Sym` | **Proved** |
| Step 1 (roots mod $p$ from symbol) | `not_dvd_and_exists_dvd_normEval_of_kroneckerAtPrime_eq_one`, `not_dvd_normEval_of_kroneckerAtPrime_eq_neg_one`, `dvd_of_kroneckerAtPrime_eq_zero` | `RC` | **Proved** |
| Step 2 (unramified Hensel step and two roots) | `not_dvd_two_mul_sub_of_dvd_normEval`, `exists_dvd_normEval_pow_succ`, `exists_dvd_normEval_pow`, `dvd_normEval_pow_iff`, `rootCountMod_prime_pow_eq_two`, `rootCountMod_prime_pow_eq_zero` | `RC` | **Proved** |
| Step 3 (ramified primes) | `exists_dvd_normEval_of_dvd`, `dvd_two_mul_sub_of_dvd_normEval`, `dvd_sub_of_dvd_normEval`, `rootCountMod_prime_eq_one`, `not_sq_dvd_normEval`, `rootCountMod_prime_pow_eq_zero_of_dvd` | `RC` | **Proved** |
| Root counts of $g_D$ | `rootCountMod_prime_pow_of_kroneckerAtPrime_eq_*`, `rootCountMod_prime_of_kroneckerAtPrime_eq_zero` | `RC` | **Proved** |
| Ideal counts (split, inert, ramified) | `maximalIdealCount_split`, `maximalIdealCount_inert`, `maximalIdealCount_ramified` | `MC` | **Proved** |

## References

* C. Geiger, *Singular Moduli and the Ideal Class Group*, University of Washington, 2020: §3.1, Proposition 3.1.1 (pp. 11–12).
* D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013: §§5.2–5.3.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999: Ch. I §§3, 6, 8.
