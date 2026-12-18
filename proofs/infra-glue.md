# Ideal counts for arbitrary norm $n$

## Statement

Suppose $n=2^a3^b$ and only $2$ divides the conductor among these primes. An ideal of index $n$ determines two ideals, of indices $2^a$ and $3^b$. We can choose them independently, and the second is automatically invertible. Thus the entire difference between the two counting problems comes from the choice at $2$.

For general $n$, we use the [maximal-order count](prop-3-1-1.md) away from the conductor. At primes dividing the conductor we use the formulas for [all ideals](thm-3-1-2.md) and [invertible ideals](cor-3-1-3.md), with the conventions of [notation.md](notation.md). We prove first that these local counts multiply and then explain why passing to the maximal order preserves the count away from the conductor.

> **Lemma 1 (Prime-power factorization of $r_d(n)$).** For any integer $d$ and $\mathcal{O}_d = \mathbb{Z}[x]/(g_d)$ with $g_d(x) = x^2 - dx + \lfloor (d^2 - d)/4 \rfloor$, we have $r_d(1) = 1$, and for every integer $n \ge 1$,
> $$r_d(n) = \prod_{p \mid n} r_d\bigl(p^{v_p(n)}\bigr).$$

> **Lemma 2 (Prime-power factorization of $R_d(n)$).** Let $d$ be an integer for which $\mathcal{O} = \mathcal{O}_d$ is an integral domain (in particular, any imaginary quadratic discriminant). Then:
> * **(U$^\times$)** $R_d(1) = 1$;
> * **(I)** if $n_1, n_2 \ge 1$ are coprime and $[\mathcal{O} : \mathfrak{a}] = n_1 n_2$, then $\mathfrak{a}$ is invertible if and only if both $\mathfrak{a} + n_1\mathcal{O}$ and $\mathfrak{a} + n_2\mathcal{O}$ are invertible;
> * **(M$^\times$)** $R_d(n_1 n_2) = R_d(n_1)\,R_d(n_2)$ for coprime $n_1, n_2 \ge 1$.
>
> Consequently, for every integer $n \ge 1$,
> $$R_d(n) = \prod_{p \mid n} R_d\bigl(p^{v_p(n)}\bigr).$$

> **Proposition 3 (Primary-component bijection for ideal counts).** Let $d$ be an imaginary quadratic discriminant and $n \ge 1$. Sending an ideal to its $p$-primary components induces a bijection
> $$\{\mathfrak{a} \subseteq \mathcal{O}_d : [\mathcal{O}_d : \mathfrak{a}] = n\} \longleftrightarrow \prod_{p \mid n} \{\mathfrak{b} \subseteq \mathcal{O}_d : [\mathcal{O}_d : \mathfrak{b}] = p^{v_p(n)}\},$$
> under which $\mathfrak{a}$ is invertible if and only if every component is invertible. Hence
> $$r_d(n) = \prod_{p \mid n} r_d\bigl(p^{v_p(n)}\bigr), \qquad R_d(n) = \prod_{p \mid n} R_d\bigl(p^{v_p(n)}\bigr).$$

Away from the conductor, a linear change of variables matches the roots of $g_d$ and $g_D$ modulo any integer coprime to $f$, and [lem-3-2-4.md](lem-3-2-4.md) (Theorem 8) converts that bijection into equal ideal counts.

> **Lemma 4 (The substitution $x = fy + c_0$).** Let $D \equiv 0$ or $1 \pmod 4$, let $f \in \mathbb{Z}$, and set $d := Df^2$ and $c_0 := \frac{Df(f - 1)}{2} \in \mathbb{Z}$. Then $d \equiv 0$ or $1 \pmod 4$, and for every integer $y$,
> $$g_d(fy + c_0) = f^2\,g_D(y).$$

> **Lemma 5 (Root bijection away from the conductor).** In the setting of Lemma 4, let $N \ge 1$ satisfy $\gcd(N, f) = 1$. Then $\varphi(y) := fy + c_0$ permutes $\mathbb{Z}/N\mathbb{Z}$ and restricts to a bijection between the roots of $g_D$ modulo $N$ and those of $g_d$ modulo $N$; in particular, $\rho_d(N) = \rho_D(N)$.

> **Theorem 6 (Transfer to the maximal order away from the conductor).** Let $d = Df^2$ with $D \equiv 0$ or $1 \pmod 4$ and $f \ge 1$, and let $n \ge 1$ satisfy $\gcd(n, f) = 1$. Then $r_d(n) = r_D(n)$.

> **Corollary 7 (Total and invertible counts away from the conductor).** Let $d = Df^2 < 0$ be an imaginary quadratic discriminant with $D$ fundamental, and let $n \ge 1$ satisfy $\gcd(n, f) = 1$. Then every ideal of $\mathcal{O}_d$ of index $n$ is invertible, and
> $$r_d(n) = R_d(n) = r_D(n) = R_D(n).$$

> **Theorem 8 (Ideal counts for arbitrary norm).** Let $d = Df^2 < 0$ be an imaginary quadratic discriminant with $D$ fundamental. For each rational prime $p$ and integer $m \ge 0$, define local factors $t_p(m)$ and $u_p(m)$ as follows. When $p \nmid f$:
> $$t_p(m) = u_p(m) = \begin{cases} m + 1 & \text{if } p \text{ splits in } \mathcal{O}_K,\\ 1 & \text{if } p \text{ is inert in } \mathcal{O}_K \text{ and } m \text{ is even, or } p \mid D,\\ 0 & \text{if } p \text{ is inert in } \mathcal{O}_K \text{ and } m \text{ is odd.} \end{cases}$$
> When $p \mid f$, put $w := v_p(f) \ge 1$ and $\varepsilon := m \bmod 2$:
> $$t_p(m) = \begin{cases} \dfrac{p^{\lfloor m/2 \rfloor + 1} - 1}{p - 1} & \text{if } m \le 2w,\\[2ex] \dfrac{p^{w+1} - 1}{p - 1} & \text{if } m > 2w \text{ and } p \mid D,\\[2ex] \dfrac{p^{w + 1 - \varepsilon} - 1}{p - 1} & \text{if } m > 2w \text{ and } p \text{ is inert},\\[2ex] \dfrac{p^{w + 1 - \varepsilon} - 1}{p - 1} + p^w(m - 2w + \varepsilon) & \text{if } m > 2w \text{ and } p \text{ splits}, \end{cases}$$
> and
> $$u_p(m) = \begin{cases} p^{m/2} & \text{if } m < 2w \text{ and } m \text{ is even},\\ 0 & \text{if } m < 2w \text{ and } m \text{ is odd},\\ p^w & \text{if } m \ge 2w \text{ and } p \mid D,\\ p^w + p^{w-1} & \text{if } m \ge 2w,\ p \text{ is inert, and } m \text{ is even},\\ 0 & \text{if } m \ge 2w,\ p \text{ is inert, and } m \text{ is odd},\\ (p^w - p^{w-1})(m + 1 - 2w) & \text{if } m \ge 2w \text{ and } p \text{ splits.} \end{cases}$$
> Then for every integer $n \ge 1$,
> $$r_d(n) = \prod_{p \mid n} t_p\bigl(v_p(n)\bigr), \qquad R_d(n) = \prod_{p \mid n} u_p\bigl(v_p(n)\bigr),$$
> and both products may run over all primes since $t_p(0) = u_p(0) = 1$.

## Role in the development

The [Chinese remainder theorem](infra-index.md) recovers an ideal by multiplying its factors of coprime index. A product is invertible exactly when each factor is invertible. These two facts let us use the same decomposition for $r_d(n)$ and $R_d(n)$, even when some ideals of index $n$ are noninvertible.

## Proof

### Proof of Lemma 1

The only ideal of index $1$ is $\mathcal{O}_d$, giving $r_d(1) = 1$. By the prime-power factorization of the ideal count ([infra-index.md](infra-index.md)), $r_d(n_1 n_2) = r_d(n_1)\,r_d(n_2)$ for coprime $n_1, n_2 \ge 1$. Inducting on the number of distinct prime divisors of $n$ yields the product formula. $\blacksquare$

### Proof of Lemma 2

The unit ideal $\mathcal{O}$ is invertible, proving (U$^\times$). For (I), two-factor coprime splitting ([infra-index.md](infra-index.md)) factors $\mathfrak{a} = (\mathfrak{a} + n_1\mathcal{O})(\mathfrak{a} + n_2\mathcal{O})$, and in an integral domain a product of two ideals is invertible if and only if both factors are ([infra-invertibility.md](infra-invertibility.md)). Thus the two-factor bijection restricts to invertible ideals, giving (M$^\times$), and induction on the number of prime divisors of $n$ gives the product formula. $\blacksquare$

### Proof of Proposition 3

The prime-power factorization theorem ([infra-index.md](infra-index.md)) establishes the bijection $\mathfrak{a} \mapsto (\mathfrak{a} + p^{v_p(n)}\mathcal{O}_d)_{p \mid n}$ with inverse $(\mathfrak{b}_p)_p \mapsto \prod_p \mathfrak{b}_p$. Since $\mathcal{O}_d$ is an integral domain, the invertibility arithmetic of [infra-invertibility.md](infra-invertibility.md) shows by induction on the number of prime divisors of $n$ that $\prod_p \mathfrak{a}_p$ is invertible if and only if each $\mathfrak{a}_p$ is invertible. Taking cardinalities yields both product formulas. $\blacksquare$

### Proof of Lemma 4

Checking $D \equiv 0$ or $1 \pmod 4$ gives $d = Df^2 \equiv 0$ or $1 \pmod 4$, so $4g_e(a) = (2a - e)^2 - e$ holds for both $d$ and $D$ ([prop-3-1-1.md](prop-3-1-1.md), Lemma 2). Since $2(fy + c_0) - d = 2fy + Df(f - 1) - Df^2 = f(2y - D)$, we obtain
$$4\,g_d(fy + c_0) = f^2(2y - D)^2 - Df^2 = f^2\bigl((2y - D)^2 - D\bigr) = 4f^2\,g_D(y),$$
and dividing by $4$ gives the identity (reflecting $\tau_d = f\tau_D + c_0$ and norm multiplicativity on $f(y - \tau_D)$). $\blacksquare$

### Proof of Lemma 5

Since $\gcd(N, f) = 1$, $f$ is a unit modulo $N$, so $\varphi$ permutes $\mathbb{Z}/N\mathbb{Z}$. For any integer representative $\tilde y$ of $y$, Lemma 4 gives $N \mid g_d(f\tilde y + c_0) = f^2 g_D(\tilde y) \iff N \mid g_D(\tilde y)$ because $\gcd(N, f^2) = 1$. $\blacksquare$

### Proof of Theorem 6

By Lemma 1 applied to $d$ and $D$, it suffices to check $r_d(p^m) = r_D(p^m)$ for each prime $p \mid n$ and $m \ge 0$. By [lem-3-2-4.md](lem-3-2-4.md) (Theorem 8), both counts equal $\sum_{k = \lceil m/2 \rceil}^{m} \rho(p^{2k - m})$. Because $p \nmid f$, each modulus $p^{2k - m}$ is coprime to $f$, so Lemma 5 gives $\rho_d(p^{2k - m}) = \rho_D(p^{2k - m})$ term by term. $\blacksquare$

### Proof of Corollary 7

Every ideal of index coprime to the conductor is invertible by [infra-invertibility.md](infra-invertibility.md) (applied to $\mathcal{O}_d$ and $\mathcal{O}_D$), and Theorem 6 gives $r_d(n) = r_D(n)$. $\blacksquare$

### Proof of Theorem 8

Set $m_p := v_p(n)$. Proposition 3 factors $r_d(n) = \prod_{p \mid n} r_d(p^{m_p})$ and $R_d(n) = \prod_{p \mid n} R_d(p^{m_p})$. When $p \nmid f$, Corollary 7 and [prop-3-1-1.md](prop-3-1-1.md) (Proposition 7) give $r_d(p^{m_p}) = R_d(p^{m_p}) = t_p(m_p) = u_p(m_p)$. When $p \mid f$, [thm-3-1-2.md](thm-3-1-2.md) (Theorem 6) yields $r_d(p^{m_p}) = t_p(m_p)$ and [cor-3-1-3.md](cor-3-1-3.md) (Proposition 4) yields $R_d(p^{m_p}) = u_p(m_p)$. At $m = 0$, $t_p(0) = u_p(0) = 1$ in every branch (for $p \mid f$, $w \ge 1$ places $0 < 2w$). $\blacksquare$

## Remarks

1. **Extension and contraction away from the conductor.** For $\gcd(n,f)=1$, choose $\alpha n+\beta f=1$ in $\mathbb Z$. The inclusion of orders induces an isomorphism $\mathcal O_d/n\mathcal O_d\to\mathcal O_K/n\mathcal O_K$. Indeed, every $x\in\mathcal O_K$ is congruent to $\beta f x\in\mathcal O_d$ modulo $n\mathcal O_K$. If $nx\in\mathcal O_d$, then $x=\alpha(nx)+\beta f x\in\mathcal O_d$, proving injectivity. Every ideal of index $n$ contains the corresponding multiple of $n$, so extension $\mathfrak{a} \mapsto \mathfrak{a}\mathcal{O}_K$ and contraction $\mathfrak{A} \mapsto \mathfrak{A} \cap \mathcal{O}_d$ are inverse, index-preserving bijections on ideals of index $n$. In the normal form of [lem-3-2-4.md](lem-3-2-4.md), extension sends $(k, [fy + c_0])$ to $(k, [y])$, inverting the root bijection of Lemma 5.
2. **Coprimality and the divisor-sum identity.** Because ideal index fails to be multiplicative on non-invertible ideals ([infra-index.md](infra-index.md)), Proposition 3 relies on the comaximal Chinese remainder decomposition. The coprimality hypothesis in Theorem 6 is sharp: $r_{-12}(2) = 1$ while $r_{-3}(2) = 0$, since $x \mapsto 2x + c_0$ collapses modulo $2$. When $\gcd(n, f) = 1$, Theorem 8 recovers the divisor-sum identity $r_d(n) = \sum_{c \mid n} \left(\frac{D}{c}\right)$.

## Appendix: Lean correspondence

Namespace `QuadraticOrder`; `Glue` = `singular_moduli/QuadraticOrder/Glue.lean`, `CC` = `singular_moduli/QuadraticOrder/RootCounting/CoprimeConductor.lean`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Lemma 1 (total count factorization) | `idealCount_one`, `idealCount_eq_prod_primeFactors_of_pos`, `idealCount_eq_prod_primeFactors` | `Glue` | **Proved** |
| Two-factor ideal bijection | `idealSplitEquiv`, `coe_idealSplitEquiv_{fst,snd,symm}` | `Index/Basic.lean` | **Proved** |
| Lemma 2 and Proposition 3 (invertible count factorization) | `isInvertibleIdeal_iff_sup_span_natCast`, `invertibleIdealCount_multiplicative`, `invertibleIdealCount_one`, `invertibleIdealCount_eq_prod_primeFactors_of_pos`, `invertibleIdealCount_eq_prod_primeFactors` | `Glue` | **Proved** |
| Lemma 4 (substitution $x = fy + c_0$) | `emod_four_mul_sq`, `normEval_mul_sq_conductor` | `CC` | **Proved** |
| Lemma 5 (root bijection $\rho_d(N) = \rho_D(N)$) | `rootCountMod_eq_of_coprime_conductor` | `CC` | **Proved** |
| Theorem 6 (transfer $r_d(n) = r_D(n)$) | `idealCount_eq_of_coprime_of_eq_mul_sq`, `idealCount_eq_of_coprime_conductor` | `Glue` | **Proved** |
| Corollary 7 (coprime invertibility) | `isInvertibleIdeal_of_coprime_conductor` | `Index/Invertible.lean` | **Proved** |

Note: Theorem 8 is obtained by combining `idealCount_eq_prod_primeFactors` / `invertibleIdealCount_eq_prod_primeFactors` with `idealCount_eq_of_coprime_conductor` and the closed forms of [prop-3-1-1.md](prop-3-1-1.md), [thm-3-1-2.md](thm-3-1-2.md), and [cor-3-1-3.md](cor-3-1-3.md).

## References

* C. Geiger, *Singular Moduli and the Ideal Class Group*, University of Washington, 2020: §3.1 and §3.4.
* D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013: §7.
