# Change of variables and ideals coprime to the conductor

## Statement

Because $\tau = f\omega + c_0$ with $c_0 = \frac{Df(f - 1)}{2}$, the minimal polynomials of $\mathcal{O}_d$ and $\mathcal{O}_K$ are related by a single affine shift.

> **Lemma 1 (Change of variables between $g_d$ and $g_D$).** Let $D \equiv 0$ or $1 \pmod 4$, let $f \ge 1$, and set $d := Df^2$ and $c_0 := \frac{Df(f - 1)}{2} \in \mathbb{Z}$. Then $d \equiv 0$ or $1 \pmod 4$, and for all integers $y$ and $X$,
> $$g_d(fy + c_0) = f^2\,g_D(y), \qquad g_d(X + c_0) = X^2 - Df\,X + f^2\,\frac{D^2 - D}{4}.$$

> **Theorem 2 (Ideals of index coprime to the conductor).** Let $d = Df^2 < 0$ be an imaginary quadratic discriminant with $D$ fundamental, and let $n \ge 1$ satisfy $\gcd(n, f) = 1$. Then every ideal of $\mathcal{O}_d$ of index $n$ is invertible (in fact an integer divisor), and
> $$r_d(n) = R_d(n) = r_D(n) = \prod_{p \mid n} r_D\bigl(p^{v_p(n)}\bigr),$$
> where each factor $r_D(p^m) = \sum_{j=0}^m \chi_p(D)^j$ is given by [prop-3-1-1.md](prop-3-1-1.md).

## Role in the development

Lemma 1 is the single algebraic engine connecting $\mathcal{O}_d$ to the maximal order $\mathcal{O}_K$. Away from the conductor ($\gcd(n, f) = 1$), Theorem 2 uses it to identify $r_d(n) = R_d(n) = r_D(n)$ and prove automatic invertibility. At a conductor prime ($p \mid f$), [thm-3-1-2.md](thm-3-1-2.md) uses the second identity of Lemma 1 to compute $\rho_d(p^i)$ uniformly for every prime including $p = 2$.

## Proof

### Proof of Lemma 1

Since $D \equiv 0$ or $1 \pmod 4$ and $f^2 \equiv 0$ or $1 \pmod 4$, we have $d \equiv 0$ or $1 \pmod 4$, so $4g_e(a) = (2a - e)^2 - e$ holds for both $d$ and $D$. For any integer $X$, $2(X + c_0) - d = 2X + Df(f - 1) - Df^2 = 2X - Df$, so
$$4g_d(X + c_0) = (2X - Df)^2 - Df^2 = 4X^2 - 4Df\,X + f^2(D^2 - D),$$
and dividing by $4$ gives the second identity. Setting $X = fy$ yields the first. $\blacksquare$

### Proof of Theorem 2

For any integer $N \ge 1$ coprime to $f$, multiplication by $f$ is invertible modulo $N$, so $y \mapsto fy + c_0$ permutes $\mathbb{Z}/N\mathbb{Z}$. By the first identity of Lemma 1, $N \mid g_d(fy + c_0) = f^2 g_D(y)$ if and only if $N \mid g_D(y)$, whence $\rho_d(N) = \rho_D(N)$.

Let $q \mid n$ be a prime (so $q \nmid f$) and $m \ge 0$. Applying $\rho_d(q^{2k-m}) = \rho_D(q^{2k-m})$ term by term in [lem-3-2-4.md](lem-3-2-4.md) (Theorem 2(3)) gives $r_d(q^m) = r_D(q^m)$. Furthermore, if $q \mid d$ (hence $q \mid D$), then $q^2 \nmid g_d(A)$ for every integer $A$: otherwise, choosing $y \in \mathbb{Z}$ with $fy + c_0 \equiv A \pmod{q^2}$ would give $q^2 \mid g_d(fy + c_0) = f^2 g_D(y)$ and hence $q^2 \mid g_D(y)$, contradicting [prop-3-1-1.md](prop-3-1-1.md) (Lemma 1).

Now let $\mathfrak{a} \subseteq \mathcal{O}_d$ have index $q^m$, and write $\mathfrak{a} = \mathfrak{a}_{k,A}$ with $s = 2k - m \ge 0$ via [lem-3-2-4.md](lem-3-2-4.md). If $s = 0$, then $\mathfrak{a} = q^k\mathcal{O}_d$. If $s \ge 1$, the joint divisibilities $q \mid 2A - d$ and $q^{s+1} \mid g_d(A)$ cannot both hold, because $(2A - d)^2 - 4g_d(A) = d$ would force $q \mid d$ and $q^2 \mid g_d(A)$, impossible by the previous paragraph. Thus [infra-invertibility.md](infra-invertibility.md) (Theorem 2(b)) gives $\mathfrak{a}\cdot(q^s, \bar\tau - A) = q^k\mathcal{O}_d$, so every ideal of index $q^m$ is an integer divisor and hence invertible.

Finally, for arbitrary $n \ge 1$ coprime to $f$, [infra-index.md](infra-index.md) (Theorem 2) factors each ideal $\mathfrak{a}$ of index $n$ into a product of prime-power components of indices $q^{v_q(n)}$ ($q \nmid f$). Since each component is an integer divisor, so is their product, yielding $R_d(n) = r_d(n) = \prod_{q \mid n} r_d(q^{v_q(n)}) = \prod_{q \mid n} r_D(q^{v_q(n)}) = r_D(n)$. $\blacksquare$

## Appendix: Lean correspondence

Namespace `QuadraticOrder`; paths relative to `singular_moduli/QuadraticOrder/`: `Glue` = `Glue.lean`, `CC` = `RootCounting/CoprimeConductor.lean`, `ICo` = `Index/InvertibleCoprime.lean`, `II` = `Index/Invertible.lean`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Lemma 1 (substitution $x = fy + c_0$) | `emod_four_mul_sq`, `normEval_mul_sq_conductor` | `CC` | **Proved** |
| Theorem 2 (root bijection $\rho_d(N) = \rho_D(N)$) | `rootCountMod_eq_of_coprime_conductor` | `CC` | **Proved** |
| Theorem 2 (transfer $r_d(n) = r_D(n)$) | `idealCount_eq_of_coprime_of_eq_mul_sq`, `idealCount_eq_of_coprime_conductor` | `Glue` | **Proved** |
| Theorem 2 (no root mod $q^2$ & coprime invertibility) | `not_sq_dvd_normEval_of_not_dvd_conductor`, `exists_mul_eq_span_natCast_of_idealIndex_prime_pow`, `exists_mul_eq_span_natCast_of_coprime_conductor`, `isInvertibleIdeal_of_coprime_conductor` | `ICo`, `II` | **Proved** |

## References

* C. Geiger, *Singular Moduli and the Ideal Class Group*, University of Washington, 2020: §3.1 and §3.4.
* D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013: §7 (Lemma 7.18).
