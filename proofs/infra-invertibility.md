# Invertible ideals and the normal-form invertibility criterion

## Statement

> **Proposition 1 (Arithmetic of invertible ideals and prime-power factorization).** Let $R$ be an integral domain (in particular $R = \mathcal{O}_d$ for $d < 0$), and let $I, J, A, B \subseteq R$ be ideals.
> * **(a)** Every invertible ideal is nonzero, and every nonzero principal ideal is invertible; in particular, if $IJ = N\mathcal{O}_d$ for an integer $N \ge 1$ (an *integer divisor*), then $I$ is invertible.
> * **(b)** $IJ$ is invertible if and only if both $I$ and $J$ are invertible.
> * **(c)** If $I$ is invertible and $IA = IB$, then $A = B$.
> * **(d)** In $\mathcal{O}_d$, an ideal $\mathfrak{a}$ of index $N \ge 1$ is invertible if and only if every component $\mathfrak{a} + p^{v_p(N)}\mathcal{O}_d$ ($p \mid N$) is invertible. Consequently, $R_d(1) = 1$ and
> $$R_d(N) = \prod_{p \mid N} R_d\bigl(p^{v_p(N)}\bigr).$$

> **Theorem 2 (Invertibility criterion for normal-form ideals).** Let $d < 0$ be an imaginary quadratic discriminant, $p$ a prime, $(k, A)$ an admissible pair for $(p, m)$ as in [lem-3-2-4.md](lem-3-2-4.md), and $s := 2k - m \ge 0$.
> * **(a)** If $s = 0$, then $\mathfrak{a}_{k,A} = p^k\mathcal{O}_d$, which is invertible.
> * **(b)** If $s \ge 1$, then $\mathfrak{a}_{k,A}$ is invertible if and only if $p \nmid 2A - d$ or $p^{s+1} \nmid g_d(A)$, in which case
> $$\mathfrak{a}_{k,A}\cdot(p^s, \bar\tau - A) = p^k\mathcal{O}_d.$$
> * **(c)** If $s \ge 1$ and $p \mid d$, then $p \mid 2A - d$ holds automatically, so $\mathfrak{a}_{k,A}$ is invertible if and only if $v_p(g_d(A)) = s$.

## Role in the development

Proposition 1 reduces counting invertible ideals $R_d(N)$ to prime powers. Theorem 2 then determines invertibility directly on the normal form of [lem-3-2-4.md](lem-3-2-4.md) by multiplying by the conjugate ideal, yielding both invertibility away from the conductor ([infra-glue.md](infra-glue.md)) and the exact count $R_d(p^m)$ at conductor primes ([cor-3-1-3.md](cor-3-1-3.md)). The classical local-principality characterization of invertibility is recorded as an alternative route in [lem-3-2-2.md](lem-3-2-2.md).

## Proof

### Proof of Proposition 1

Parts (a) and (b) follow from Definition (N4) of [notation.md](notation.md): $0 \cdot J = 0 \neq xR$ for $x \neq 0$; $(aR)\cdot R = aR$; in a domain, $IJ_1 = xR$ and $JJ_2 = yR$ imply $(IJ)(J_1J_2) = xyR$ with $xy \neq 0$, while $(IJ)L = xR$ implies $I(JL) = xR$ and $J(IL) = xR$. For (c), multiplying $IA = IB$ by $J$ (where $IJ = xR$, $x \neq 0$) gives $xA = xB$, and cancelling $x$ yields $A = B$.

For (d), [infra-index.md](infra-index.md) (Theorem 2) factors $\mathfrak{a} = \prod_{p \mid N}(\mathfrak{a} + p^{v_p(N)}\mathcal{O}_d)$, so part (b) shows by induction that $\mathfrak{a}$ is invertible if and only if every factor is invertible. Restricting the prime-power bijection to invertible ideals and taking cardinalities gives the product formula for $R_d(N)$. $\blacksquare$

### Proof of Theorem 2

Write $g = g_d$, $\gamma_1 := p^k$, $\gamma_2 := p^{m-k}(\tau - A)$, and recall $k = (m - k) + s$. At $s = 0$, $\gamma_2 = \gamma_1(\tau - A)$ gives $\mathfrak{a}_{k,A} = p^k\mathcal{O}_d$.

Assume $s \ge 1$ and write $g(A) = p^s c$. Set $\mathfrak{b} := (p^s, \bar\tau - A)$. Using $(\tau - A)(\bar\tau - A) = g(A)$, the four products of generators of $\mathfrak{a}_{k,A}$ and $\mathfrak{b}$ are
$$\pi_1 = p^k p^s, \qquad \pi_2 = p^k(\bar\tau - A), \qquad \pi_3 = p^k(\tau - A), \qquad \pi_4 = p^k c,$$
so $\mathfrak{a}_{k,A}\mathfrak{b} \subseteq p^k\mathcal{O}_d$ and $\mathfrak{a}_{k,A}\mathfrak{b}$ contains $\pi_1 = p^k p^s$, $\pi_2 + \pi_3 = p^k(d - 2A)$, and $\pi_4 = p^k c$. If $p \nmid 2A - d$ or $p \nmid c$, Bézout's identity with $p^s$ expresses $p^k$ as an integer combination of $\pi_1$ and either $\pi_2 + \pi_3$ or $\pi_4$, giving $\mathfrak{a}_{k,A}\mathfrak{b} = p^k\mathcal{O}_d$; hence $\mathfrak{a}_{k,A}$ is invertible by Proposition 1(a).

Conversely, suppose $d - 2A = pe$ and $g(A) = p^{s+1} c'$. Using $(\tau - A)^2 = (d - 2A)(\tau - A) - g(A)$, we compute on the two generators:
$$(\tau - A)\gamma_1 = p\cdot(p^{s-1}\gamma_2), \qquad (\tau - A)\gamma_2 = p\,(e\gamma_2 - c'\gamma_1),$$
so $(\tau - A)\mathfrak{a}_{k,A} \subseteq p\mathfrak{a}_{k,A}$. If $\mathfrak{a}_{k,A}\mathfrak{j} = x\mathcal{O}_d$ with $x \neq 0$, multiplying by $\mathfrak{j}$ gives $(\tau - A)x \in px\mathcal{O}_d$, and cancelling $x$ in the domain $\mathcal{O}_d$ forces $\tau - A \in p\mathcal{O}_d$, contradicting that its $\tau$-coordinate is $1$ ([infra-units.md](infra-units.md), Lemma 1(1)). This proves (b).

For (c), since $p \mid g(A)$ (as $s \ge 1$) and $(2A - d)^2 = 4g(A) + d$, the divisibility $p \mid d$ forces $p \mid 2A - d$. $\blacksquare$

## Appendix: Lean correspondence

Declarations are in namespace `QuadraticOrder`; file abbreviations under `singular_moduli/QuadraticOrder/`: `DC` = `Defs/Counting.lean`, `IB` = `Index/InvertibleBasic.lean`, `CI` = `CanonicalForm/Invertible.lean`, `Glue` = `Glue.lean`. The local-principality equivalence (`Index/Invertible.lean` and `ForMathlib/RingTheory/Ideal/LocallyPrincipal.lean`) is documented in [lem-3-2-2.md](lem-3-2-2.md), and coprime-conductor invertibility (`Index/InvertibleCoprime.lean`) in [infra-glue.md](infra-glue.md).

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Invertibility definition | `IsInvertibleIdeal` | `DC` | defined (frozen) |
| Proposition 1(a)-(b): basic arithmetic & integer divisors | `IsInvertibleIdeal.ne_bot`, `isInvertibleIdeal_span_singleton`, `isInvertibleIdeal_top`, `IsInvertibleIdeal.of_mul_left`, `IsInvertibleIdeal.of_mul_right`, `isInvertibleIdeal_of_mul_eq_span_natCast`, `exists_mul_eq_span_natCast_mul`, `IsInvertibleIdeal.mul`, `isInvertibleIdeal_mul_iff` | `IB` | **Proved** |
| Proposition 1(d): prime-power factorization of $R_d(N)$ | `invertibleIdealCount_one`, `isInvertibleIdeal_iff_sup_span_natCast`, `invertibleIdealCount_multiplicative`, `invertibleIdealCount_eq_prod_primeFactors_of_pos`, `invertibleIdealCount_eq_prod_primeFactors` | `Glue` | **Proved** |
| Theorem 2(a)-(c): normal-form invertibility criterion | `tau_sub_mul_tauConj_sub`, `canonicalIdeal_eq_span_pow_of_eq_two_mul`, `isInvertibleIdeal_canonicalIdeal_of_eq_two_mul`, `canonicalIdeal_mul_span_eq_span_pow`, `isInvertibleIdeal_canonicalIdeal_of_not`, `exists_mem_canonicalIdeal_tau_sub_mul_eq`, `not_isInvertibleIdeal_canonicalIdeal`, `isInvertibleIdeal_canonicalIdeal_iff`, `isInvertibleIdeal_canonicalIdeal_iff_of_dvd` | `CI` | **Proved** |

## References

- D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013, §7.A (Proposition 7.4: proper versus invertible ideals) and §7.C (Lemma 7.18: ideals prime to the conductor).
- J. Neukirch, *Algebraic Number Theory*, Springer, Grundlehren der mathematischen Wissenschaften 322, 1999, Ch. I §§11-12.
- M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969, Ch. 3 and Theorem 9.3.
