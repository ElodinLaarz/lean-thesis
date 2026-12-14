# Ideal counts for arbitrary norm $n$

## Statement

Let $d = Df^2 < 0$ be an imaginary quadratic discriminant with $D$ fundamental and $f \geq 1$ the conductor, and let $\mathcal{O}_d = \mathbb{Z}[\tau_d]$ ($\tau_d = \tfrac{d + \sqrt{d}}{2}$) inside $\mathcal{O}_K = \mathcal{O}_D = \mathbb{Z}[\tau_D]$. Write $r_d(n)$ and $r_d^{\times}(n)$ for the numbers of all ideals and of invertible ideals of $\mathcal{O}_d$ of index $n$, and $r_D(n)$ for the count in $\mathcal{O}_K$. Set $\varepsilon(m) := 1$ if $m$ is even and $0$ if $m$ is odd, and for $p \mid f$ set $w := v_p(f) \geq 1$ and $v := v_p(d/4)$ ($v_p(d)$ for odd $p$, $v_2(d) - 2$ for $p = 2$).

> **Proposition 1 (prime-power factorization).** For any imaginary quadratic discriminant $d$ and $n \geq 1$, sending an ideal to its primary components gives a bijection
> $$\{\mathfrak{a} \subseteq \mathcal{O}_d : [\mathcal{O}_d : \mathfrak{a}] = n\} \;\longleftrightarrow\; \prod_{p \mid n} \{\mathfrak{b} \subseteq \mathcal{O}_d : [\mathcal{O}_d : \mathfrak{b}] = p^{v_p(n)}\},$$
> under which $\mathfrak{a}$ is invertible if and only if every component is invertible. Consequently,
> $$r_d(n) = \prod_{p \mid n} r_d\!\left(p^{v_p(n)}\right) \qquad\text{and}\qquad r_d^{\times}(n) = \prod_{p \mid n} r_d^{\times}\!\left(p^{v_p(n)}\right).$$

> **Theorem 2 (transfer to the maximal order away from the conductor).** Let $d = Df^2$ with $D \equiv 0, 1 \pmod 4$ and $f \geq 1$, and let $n \geq 1$ satisfy $\gcd(n, f) = 1$. Then $r_d(n) = r_D(n)$. Moreover, when $d < 0$ and $D$ is fundamental, every ideal of $\mathcal{O}_d$ of index coprime to $f$ is invertible, so
> $$r_d(n) = r_d^{\times}(n) = r_D(n) = r_D^{\times}(n) \qquad (\gcd(n, f) = 1).$$

> **Theorem 3 (assembled closed form).** Let $d = Df^2 < 0$ with $D$ fundamental. Define local factors $t_p(m)$ and $u_p(m)$ for a prime $p$ and $m \geq 0$ as follows.
>
> * If $p \nmid f$, then
>   $$t_p(m) = u_p(m) = \begin{cases} m + 1 & \text{if } p \text{ splits in } \mathcal{O}_K,\\ \varepsilon(m) & \text{if } p \text{ is inert in } \mathcal{O}_K,\\ 1 & \text{if } p \mid D. \end{cases}$$
> * If $p \mid f$, then
>   $$t_p(m) = \begin{cases} \dfrac{p^{\lfloor m/2\rfloor + 1} - 1}{p - 1} & \text{if } m \leq v,\\[2ex] \dfrac{p^{w+1} - 1}{p - 1} & \text{if } m > v \text{ and } p \mid D,\\[2ex] \dfrac{p^{w+\varepsilon(m)} - 1}{p - 1} & \text{if } m > v \text{ and } p \text{ is inert},\\[2ex] \dfrac{p^{w+\varepsilon(m)} - 1}{p - 1} + p^w\,(m + 1 - 2w - \varepsilon(m)) & \text{if } m > v \text{ and } p \text{ splits}, \end{cases}$$
>   and (reading $\varepsilon(m)p^{m/2}$ as $p^{m/2}$ for even $m$ and $0$ for odd $m$)
>   $$u_p(m) = \begin{cases} \varepsilon(m)\, p^{m/2} & \text{if } m < v \text{ or } m = v = 2w - 2,\\ p^w & \text{if } (m > v \text{ or } m = v \geq 2w) \text{ and } p \mid D,\\ \varepsilon(m)\,\bigl(p^w + p^{w-1}\bigr) & \text{if } (m > v \text{ or } m = v \geq 2w) \text{ and } p \text{ is inert},\\ \bigl(p^w - p^{w-1}\bigr)(m + 1 - 2w) & \text{if } (m > v \text{ or } m = v \geq 2w) \text{ and } p \text{ splits}. \end{cases}$$
>
> Then for every $n \geq 1$,
> $$r_d(n) = \prod_{p \mid n} t_p\bigl(v_p(n)\bigr), \qquad r_d^{\times}(n) = \prod_{p \mid n} u_p\bigl(v_p(n)\bigr),$$
> and the products may run over all primes since $t_p(0) = u_p(0) = 1$.

## Role in the development

The thesis computes ideal counts only for prime-power norms $p^m$, whereas Lauter and Viray's formula in Question 3.0.1 asks about invertible ideals of arbitrary composite norm $N$. Assembling Proposition 3.1.1, Theorem 3.1.2, and Corollary 3.1.3 via Chinese remainder decomposition and a root-level transfer away from the conductor supplies closed formulas for $r_d(n)$ and $r_d^{\times}(n)$ at every $n \geq 1$.

## Proof

### Part 1: Proof of Proposition 1

Let $\mathfrak{a} \subseteq \mathcal{O}_d$ have finite index $n$, and put $M := \mathcal{O}_d/\mathfrak{a}$. Note two elementary index facts ([infra-index]): Lagrange's theorem gives $n \in \mathfrak{a}$, and ideals of coprime finite indices are comaximal (the index of their sum divides both indices).

As a finite abelian group, $M$ splits into its $p$-primary components $M = \bigoplus_{p \mid n} M_p$ with $|M_p| = p^{v_p(n)}$. Since multiplication by any $y \in \mathcal{O}_d$ commutes with multiplication by $p^k$, each $M_p$ is an $\mathcal{O}_d$-submodule, so the projections $\pi_p \colon M \to M_p$ are $\mathcal{O}_d$-linear. Setting $\mathfrak{a}_p := \ker(\mathcal{O}_d \twoheadrightarrow M \xrightarrow{\pi_p} M_p)$ gives ideals of index $p^{v_p(n)}$ satisfying $\bigcap_{p \mid n} \mathfrak{a}_p = \mathfrak{a}$.

Conversely, given ideals $\mathfrak{b}_p$ of indices $p^{v_p(n)}$ for $p \mid n$, they are pairwise comaximal, so by the Chinese remainder theorem $\mathfrak{b} := \bigcap_{p \mid n} \mathfrak{b}_p$ satisfies $\mathcal{O}_d/\mathfrak{b} \cong \prod_{p \mid n} \mathcal{O}_d/\mathfrak{b}_p$, which has index $n$ and $p$-primary component $\mathcal{O}_d/\mathfrak{b}_p$. Thus the two maps are inverse bijections.

For invertibility, pairwise comaximality gives $\mathfrak{a} = \bigcap_{p \mid n} \mathfrak{a}_p = \prod_{p \mid n} \mathfrak{a}_p$. If each $\mathfrak{a}_p$ has a fractional inverse $\mathfrak{c}_p$, then $\prod_p \mathfrak{c}_p$ inverts $\mathfrak{a}$; conversely, if $\mathfrak{a}\mathfrak{c} = \mathcal{O}_d$, then $\mathfrak{c}\prod_{q \neq p} \mathfrak{a}_q$ inverts $\mathfrak{a}_p$. Counting both sides yields both product formulas. (For the formalization, one only needs the two-factor bijection $\mathfrak{a} \mapsto (\mathfrak{a} + n_1\mathcal{O}_d, \mathfrak{a} + n_2\mathcal{O}_d)$ for coprime $n_1, n_2$ together with induction on the number of prime factors of $n$.) $\blacksquare$

### Part 2: Proof of Theorem 2

Instead of relating the rings $\mathcal{O}_d$ and $\mathcal{O}_D$ directly, we match the roots of their defining polynomials $g_e(x) = x^2 - ex + \tfrac{e^2 - e}{4}$ modulo powers of $p$. Let $D \equiv 0, 1 \pmod 4$, $f \in \mathbb{Z}$, $d := Df^2$, and $c_0 := \tfrac{Df(f-1)}{2} \in \mathbb{Z}$. First, $d \equiv 0, 1 \pmod 4$, so completing the square ($4g_e(a) = (2a - e)^2 - e$) applies to both $d$ and $D$. Since $2(fy + c_0) - d = f(2y - D)$, we have
$$4\,g_d(fy + c_0) = f^2(2y - D)^2 - Df^2 = f^2\bigl((2y - D)^2 - D\bigr) = 4f^2\,g_D(y),$$
so $g_d(fy + c_0) = f^2\,g_D(y)$ for all $y \in \mathbb{Z}$.

When $\gcd(N, f) = 1$, $f$ is a unit modulo $N$, so $\varphi(y) := fy + c_0$ is a bijection of $\mathbb{Z}/N\mathbb{Z}$. Because $\gcd(N, f^2) = 1$, we have $N \mid g_d(f\tilde y + c_0) = f^2 g_D(\tilde y)$ if and only if $N \mid g_D(\tilde y)$, so $\varphi$ maps the roots of $g_D$ modulo $N$ bijectively onto those of $g_d$ modulo $N$, giving $\rho_d(N) = \rho_D(N)$.

Now let $\gcd(n, f) = 1$. By Proposition 1, it suffices to verify $r_d(p^m) = r_D(p^m)$ for each prime $p \mid n$ and $m \geq 0$. By Lemma 3.2.4 ([lem-3-2-4], valid for every prime and every $e \equiv 0, 1 \pmod 4$),
$$r_d(p^m) = \sum_{k = \lceil m/2 \rceil}^{m} \rho_d\bigl(p^{2k-m}\bigr), \qquad r_D(p^m) = \sum_{k = \lceil m/2 \rceil}^{m} \rho_D\bigl(p^{2k-m}\bigr).$$
Since $p \nmid f$, every $p^{2k-m}$ is coprime to $f$, so the two sums agree term by term. Finally, when $d < 0$ and $D$ is fundamental, every ideal of $\mathcal{O}_d$ of index coprime to $f$ is invertible ([infra-invertibility]), as is every nonzero ideal of $\mathcal{O}_K$. $\blacksquare$

### Part 3: Proof of Theorem 3

Put $m_p := v_p(n)$. Proposition 1 gives $r_d(n) = \prod_{p \mid n} r_d(p^{m_p})$ and $r_d^{\times}(n) = \prod_{p \mid n} r_d^{\times}(p^{m_p})$. For $p \nmid f$, Theorem 2 and Proposition 3.1.1 yield $r_d(p^{m_p}) = r_d^{\times}(p^{m_p}) = t_p(m_p) = u_p(m_p)$. For $p \mid f$, Theorem 3.1.2 evaluates $r_d(p^{m_p}) = t_p(m_p)$ and Corollary 3.1.3 evaluates $r_d^{\times}(p^{m_p}) = u_p(m_p)$ (recall $v - 2w \in \{0, 1, -2\}$, so the regimes of $u_p$ partition $m \geq 0$ cleanly). At $m = 0$, checking each branch gives $t_p(0) = u_p(0) = 1$ (for $p \mid f$ and $v = 0$, we must have $p = 2$, $D$ odd, and $w = 1$, so $m = v = 2w - 2$ gives $1$). $\blacksquare$

## Remarks

1. **Non-multiplicativity of ideal index.** Ideal index is not multiplicative on non-invertible ideals in $\mathcal{O}_d$: for $d = -12$ ($\mathcal{O}_{-12} = \mathbb{Z}[\sqrt{-3}]$), the unique prime $\mathfrak{p} = (2, 1 + \sqrt{-3})$ over $2$ has index $2$, whereas $\mathfrak{p}^2 = 2\mathfrak{p}$ has index $8 \neq 4$. This is why Proposition 1 relies on comaximal Chinese remainder decomposition rather than norm multiplicativity.
2. **Necessity of coprimality in Theorem 2.** For $d = -12$ and $n = 2$, we have $r_{-12}(2) = 1$ while $r_{-3}(2) = 0$: the affine shift $y \mapsto 2y + c_0$ is not a bijection modulo $2$. When $\gcd(n, f) = 1$, Theorem 2 and Proposition 3.1.1 recover the classical divisor sum $r_d(n) = \sum_{c \mid n} \chi_D(c)$.
3. **The classical ideal correspondence.** When $\gcd(n, f) = 1$, $1 = \alpha n + \beta f$ induces $\mathcal{O}_d/n\mathcal{O}_d \cong \mathcal{O}_K/n\mathcal{O}_K$, showing that extension $\mathfrak{a} \mapsto \mathfrak{a}\mathcal{O}_K$ and contraction $\mathfrak{A} \mapsto \mathfrak{A} \cap \mathcal{O}_d$ are inverse, index-preserving bijections on ideals of index $n$. On the normal-form parameters of Lemma 3.2.4, extension sends $(k, [fy + c_0])$ to $(k, [y])$, which is the inverse of the root bijection of Part 2.

## Appendix: Lean correspondence

Namespace `QuadraticOrder`; `Glue` = `singular_moduli/QuadraticOrder/Glue.lean`, `CC` = `singular_moduli/QuadraticOrder/RootCounting/CoprimeConductor.lean`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Total count factorization | `idealCount_one`, `idealCount_eq_prod_primeFactors_of_pos`, `idealCount_eq_prod_primeFactors` | `Glue` | **Proved** |
| Two-factor ideal bijection | `idealSplitEquiv`, `coe_idealSplitEquiv_{fst,snd,symm}` | `Index/Basic.lean` | **Proved** |
| Invertible count factorization | `isInvertibleIdeal_iff_sup_span_natCast`, `invertibleIdealCount_multiplicative`, `invertibleIdealCount_one`, `invertibleIdealCount_eq_prod_primeFactors_of_pos`, `invertibleIdealCount_eq_prod_primeFactors` | `Glue` | **Proved** |
| Substitution $x = fy + c_0$ | `emod_four_mul_sq`, `normEval_mul_sq_conductor` | `CC` | **Proved** |
| Root bijection $\rho_d(N) = \rho_D(N)$ | `rootCountMod_eq_of_coprime_conductor` | `CC` | **Proved** |
| Transfer $r_d(n) = r_D(n)$ | `idealCount_eq_of_coprime_of_eq_mul_sq`, `idealCount_eq_of_coprime_conductor` | `Glue` | **Proved** |
| Coprime invertibility | `isInvertibleIdeal_of_coprime_conductor` | `Index/Invertible.lean` | **Proved** |

Note: Theorem 3 is obtained by combining `idealCount_eq_prod_primeFactors` / `invertibleIdealCount_eq_prod_primeFactors` with `idealCount_eq_of_coprime_conductor` and the closed forms of [prop-3-1-1], [thm-3-1-2], and [cor-3-1-3].

## References

* C. Geiger, *Singular Moduli and the Ideal Class Group*, University of Washington, 2020: §3.1 and §3.4.
* D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013: §7.
