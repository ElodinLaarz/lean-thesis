# Ideal index and prime-power factorization

## Statement

> **Lemma 1 (Basic properties of the ideal index).** Let $\mathfrak{a}, I, J \subseteq \mathcal{O}_d$ be ideals.
> 1. For every integer $c \ge 1$, $[\mathcal{O}_d : c\mathcal{O}_d] = c^2$.
> 2. If $\mathfrak{a} \neq 0$, then $[\mathcal{O}_d : \mathfrak{a}]$ is finite and positive; if $[\mathcal{O}_d : \mathfrak{a}] = n \ge 1$, then $n\mathcal{O}_d \subseteq \mathfrak{a}$. Consequently, for each $n \ge 1$, the set of ideals of index $n$ is finite, and $[\mathcal{O}_d : \mathfrak{a}] = 1$ if and only if $\mathfrak{a} = \mathcal{O}_d$.
> 3. If $I + J = \mathcal{O}_d$, then $IJ = I \cap J$ and $[\mathcal{O}_d : IJ] = [\mathcal{O}_d : I]\,[\mathcal{O}_d : J]$.

> **Theorem 2 (Coprime and prime-power factorization of ideals).** Let $m, n \ge 1$ be coprime integers. The assignment $\mathfrak{a} \mapsto (\mathfrak{a} + m\mathcal{O}_d,\, \mathfrak{a} + n\mathcal{O}_d)$ is a bijection from ideals of index $mn$ onto pairs of ideals of indices $m$ and $n$, with inverse $(\mathfrak{b}_1, \mathfrak{b}_2) \mapsto \mathfrak{b}_1\mathfrak{b}_2 = \mathfrak{b}_1 \cap \mathfrak{b}_2$.
>
> Iterating over the prime divisors of any integer $N \ge 1$ gives a bijection
> $$\{\mathfrak{a} \subseteq \mathcal{O}_d : [\mathcal{O}_d : \mathfrak{a}] = N\} \xrightarrow{\sim} \prod_{p \mid N} \{\mathfrak{b} \subseteq \mathcal{O}_d : [\mathcal{O}_d : \mathfrak{b}] = p^{v_p(N)}\}, \qquad \mathfrak{a} \longmapsto \bigl(\mathfrak{a} + p^{v_p(N)}\mathcal{O}_d\bigr)_{p \mid N},$$
> with inverse $(\mathfrak{b}_p)_p \mapsto \prod_p \mathfrak{b}_p = \bigcap_p \mathfrak{b}_p$. Consequently, $r_d(1) = 1$ and
> $$r_d(N) = \prod_{p \mid N} r_d\bigl(p^{v_p(N)}\bigr).$$

## Role in the development

In a nonmaximal order, ideal index is no longer multiplicative on arbitrary products. Theorem 2 recovers multiplicativity across coprime indices by decomposing ideals via comaximal components, reducing both $r_d(N)$ and (with [infra-invertibility.md](infra-invertibility.md)) $R_d(N)$ to prime-power norms $p^m$.

## Proof

### Proof of Lemma 1

In the $\mathbb{Z}$-basis $(1, \tau)$ of $\mathcal{O}_d$, $\mathcal{O}_d/c\mathcal{O}_d \cong (\mathbb{Z}/c\mathbb{Z})^2$ has order $c^2$, proving (1). For (2), any nonzero $\alpha \in \mathfrak{a}$ puts $c := N(\alpha) = \alpha\bar\alpha \in \mathfrak{a}$ with $c \ge 1$ by [infra-units.md](infra-units.md) (Lemma 1(3)), so $\mathcal{O}_d/\mathfrak{a}$ is a quotient of the finite group $\mathcal{O}_d/c\mathcal{O}_d$. If $[\mathcal{O}_d : \mathfrak{a}] = n$, Lagrange's theorem in $\mathcal{O}_d/\mathfrak{a}$ gives $n \in \mathfrak{a}$, so $n\mathcal{O}_d \subseteq \mathfrak{a}$ and $\mathfrak{a}$ is determined by its image in the finite ring $\mathcal{O}_d/n\mathcal{O}_d$; index $1$ occurs only for $\mathfrak{a} = \mathcal{O}_d$.

For (3), $IJ \subseteq I \cap J$ always holds, while comaximality gives $I \cap J = (I \cap J)(I + J) \subseteq JI + IJ = IJ$, so $IJ = I \cap J$. Writing $1 = e + h$ with $e \in I$ and $h \in J$, the map $\mathcal{O}_d \to \mathcal{O}_d/I \times \mathcal{O}_d/J$ has kernel $I \cap J$ and is surjective (sending $ah + be$ to $(a \bmod I,\, b \bmod J)$), yielding $[\mathcal{O}_d : IJ] = [\mathcal{O}_d : I]\,[\mathcal{O}_d : J]$. $\blacksquare$

### Proof of Theorem 2

Choose $u, v \in \mathbb{Z}$ with $um + vn = 1$, so $m\mathcal{O} + n\mathcal{O} = \mathcal{O}$. For an ideal $\mathfrak{a}$ of index $mn$, put $\mathfrak{a}_1 := \mathfrak{a} + m\mathcal{O}$ and $\mathfrak{a}_2 := \mathfrak{a} + n\mathcal{O}$. Then $\mathfrak{a}_1 + \mathfrak{a}_2 = \mathcal{O}$, so Lemma 1(3) gives $\mathfrak{a}_1\mathfrak{a}_2 = \mathfrak{a}_1 \cap \mathfrak{a}_2 \supseteq \mathfrak{a}$. Conversely, Lemma 1(2) puts $mn \in \mathfrak{a}$, so expanding gives $\mathfrak{a}_1\mathfrak{a}_2 \subseteq \mathfrak{a} + mn\mathcal{O} = \mathfrak{a}$. Thus $\mathfrak{a}_1\mathfrak{a}_2 = \mathfrak{a}$ and $[\mathcal{O} : \mathfrak{a}_1][\mathcal{O} : \mathfrak{a}_2] = mn$. Since $m\mathcal{O} \subseteq \mathfrak{a}_1$, the index $[\mathcal{O} : \mathfrak{a}_1]$ divides $[\mathcal{O} : m\mathcal{O}] = m^2$ (Lemma 1(1)), hence is coprime to $n$ and divides $m$; symmetrically $[\mathcal{O} : \mathfrak{a}_2]$ divides $n$, forcing $[\mathcal{O} : \mathfrak{a}_1] = m$ and $[\mathcal{O} : \mathfrak{a}_2] = n$.

Conversely, if $[\mathcal{O} : \mathfrak{b}_1] = m$ and $[\mathcal{O} : \mathfrak{b}_2] = n$, then $m \in \mathfrak{b}_1$ and $n \in \mathfrak{b}_2$ make $\mathfrak{b}_1 + \mathfrak{b}_2 = \mathcal{O}$ and $[\mathcal{O} : \mathfrak{b}_1\mathfrak{b}_2] = mn$. Moreover, $\mathfrak{b}_2 + m\mathcal{O} = \mathcal{O}$ yields $\mathfrak{b}_1 = \mathfrak{b}_1(\mathfrak{b}_2 + m\mathcal{O}) \subseteq \mathfrak{b}_1\mathfrak{b}_2 + m\mathcal{O} \subseteq \mathfrak{b}_1$, and symmetrically $\mathfrak{b}_1\mathfrak{b}_2 + n\mathcal{O} = \mathfrak{b}_2$. Hence the two maps are mutual inverses.

For the prime-power bijection, induct on the number of distinct prime divisors of $N$. For $N = 1$, both sides are singletons by Lemma 1(2). If $N = p^{v_p(N)} N'$ with $p \nmid N'$, the two-factor bijection splits off $\mathfrak{a} + p^{v_p(N)}\mathcal{O}$ and $\mathfrak{a}' := \mathfrak{a} + N'\mathcal{O}$; for each prime $q \mid N'$, we have $q^{v_q(N)} \mid N'$, so $\mathfrak{a}' + q^{v_q(N)}\mathcal{O} = \mathfrak{a} + q^{v_q(N)}\mathcal{O}$, completing the induction. Taking cardinalities of the finite sets (Lemma 1(2)) yields the product formula for $r_d(N)$. $\blacksquare$

## Remarks

Comaximality in Lemma 1(3) cannot be dropped in a nonmaximal order. In $\mathcal{O}_{-12} = \mathbb{Z}[\sqrt{-3}]$, the ideal $\mathfrak{P} = (2, 1 + \sqrt{-3})$ has index $2$ and satisfies $(1 + \sqrt{-3})^2 = 2(1 + \sqrt{-3}) - 4$, so $\mathfrak{P}^2 = 2\mathfrak{P}$ has index $8 \neq 4 = [\mathcal{O}_{-12} : \mathfrak{P}]^2$. Because $\mathfrak{P} \neq 2\mathcal{O}_{-12}$, cancellation fails and $\mathfrak{P}$ is not invertible. The primary-ideal property at conductor primes is recorded alongside the localization route in [prop-3-2-1.md](prop-3-2-1.md).

## Appendix: Lean correspondence

The definition `idealIndex` lives in `QuadraticOrder/Defs/Counting.lean`; the theorems above are proved in `QuadraticOrder/Index/Basic.lean` and `QuadraticOrder/Glue.lean`. Names are in the `QuadraticOrder` namespace.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Definition: $[\mathcal{O} : \mathfrak{a}]$ | `QuadraticOrder.idealIndex` | `QuadraticOrder/Defs/Counting.lean` | defined (frozen) |
| Lemma 1(2): $n \in \mathfrak{a}$ and finiteness | `QuadraticOrder.span_nat_le_of_idealIndex_eq`, `QuadraticOrder.natCast_mem_of_idealIndex_eq`, `QuadraticOrder.finite_setOf_idealIndex_eq` | `QuadraticOrder/Index/Basic.lean` | **Proved** |
| Lemma 1(3): comaximal multiplicativity | `QuadraticOrder.idealIndex_mul_of_codisjoint` | `QuadraticOrder/Index/Basic.lean` | **Proved** |
| Theorem 2: two-factor splitting bijection | `QuadraticOrder.sup_span_natCast_mul_sup_span_natCast`, `QuadraticOrder.idealIndex_sup_span_natCast`, `QuadraticOrder.mul_sup_span_natCast_eq_left`, `QuadraticOrder.idealSplitEquiv`, `QuadraticOrder.coe_idealSplitEquiv_{fst,snd,symm}` | `QuadraticOrder/Index/Basic.lean` | **Proved** |
| Theorem 2: coprime and prime-power count factorization | `QuadraticOrder.idealCount_multiplicative`, `QuadraticOrder.idealCount_one`, `QuadraticOrder.idealCount_eq_prod_primeFactors_of_pos`, `QuadraticOrder.idealCount_eq_prod_primeFactors` | `QuadraticOrder/Index/Basic.lean`, `QuadraticOrder/Glue.lean` | **Proved** |

## References

- M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969, Propositions 1.10, 1.14, and 4.2.
- D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013, §7 (orders in imaginary quadratic fields, conductor, ideal index).
