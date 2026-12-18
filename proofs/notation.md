# Notation and standing conventions

## Statement

How many ideals of a given index does an imaginary quadratic order have, and how many of them are invertible? Write $r_d(n)$ for the first count and $R_d(n)$ for the second. The distinction already matters at index $2$. In $\mathcal O_{-12}=\mathbb Z[\sqrt{-3}]$ the ideal $\mathfrak P=(2,1+\sqrt{-3})$ has index $2$ and satisfies $\mathfrak P^2=2\mathfrak P$. If we could cancel $\mathfrak P$, we would get $\mathfrak P=2\mathcal O_{-12}$, an ideal of index $4$.

The integer that tells us where to expect this difficulty is the conductor $f$. It measures the index of our order in the full ring of integers. Only primes dividing $f$ can distinguish the two counts.

> The following conventions remain in force throughout the algebraic preliminaries and ideal counting results.
>
> **(N1) Discriminants.** An integer $d$ is a *discriminant* if $d \equiv 0$ or $1 \pmod 4$, and an *imaginary quadratic discriminant* if in addition $d < 0$. Unless stated otherwise, $d$ denotes an imaginary quadratic discriminant.
>
> **(N2) Fundamental discriminant and conductor.** A discriminant $D$ is *fundamental* if either $D \equiv 1 \pmod 4$ and $D$ is squarefree, or $D = 4m$ with $m$ squarefree and $m \equiv 2$ or $3 \pmod 4$. Every imaginary quadratic discriminant factors uniquely as
> $$d = D f^2, \qquad D \text{ fundamental}, \; f \in \mathbb{Z}_{\geq 1},$$
> where $f$ is the *conductor* of $d$. We set $K := \mathbb{Q}(\sqrt{d}) = \mathbb{Q}(\sqrt{D})$ and $\mathcal{O}_K := \mathbb{Z}[\omega]$ with $\omega := \frac{D + \sqrt{D}}{2}$, so that $D = \operatorname{disc}(K)$.
>
> **(N3) The order.** Put
> $$g(x) := x^2 - dx + \frac{d^2 - d}{4} \in \mathbb{Z}[x], \qquad \tau := \frac{d + \sqrt{d}}{2}$$
> (taking $\sqrt{d}$ in the upper half-plane). Then $g$ is the minimal polynomial of $\tau$, with $\operatorname{disc}(g) = d$. The order of discriminant $d$ is
> $$\mathcal{O}_d := \mathbb{Z}[\tau] \cong \mathbb{Z}[x]/(g(x)),$$
> a free $\mathbb{Z}$-module with basis $(1, \tau)$. When $d = D f^2$, we have $\tau = f\omega + \frac{Df(f - 1)}{2}$, so $\mathcal{O}_d = \mathbb{Z} + f\mathcal{O}_K$ and $[\mathcal{O}_K : \mathcal{O}_d] = f$. We write $\mathcal{O}$ for $\mathcal{O}_d$ when $d$ is fixed, and $g_d$ for $g$ when several discriminants appear together.
>
> **(N4) Conjugation and norm.** Write $\bar\tau := d - \tau$ for the second root of $g$, and let $\alpha \mapsto \bar\alpha$ be the ring involution of $\mathcal{O}_d$ fixing $\mathbb{Z}$ with $\tau \mapsto \bar\tau$. Vieta's relations give $\tau + \bar\tau = d$, $\tau\bar\tau = \frac{d^2 - d}{4}$, and $(\tau - \bar\tau)^2 = d$. The *norm* $N(\alpha) := \alpha\bar\alpha$ takes the coordinate form
> $$N(x + y\tau) = x^2 + d\,xy + \frac{d^2 - d}{4}\,y^2,$$
> so $N(x - \tau) = g(x)$ and $N(x + y\tau) = y^2 g(-x/y)$ for $y \neq 0$. The norm is multiplicative and, since $d < 0$, positive definite ($N(\alpha) > 0$ for $\alpha \neq 0$).
>
> **(N5) Ideal index and norm.** For an ideal $\mathfrak{a} \subseteq \mathcal{O}_d$, its *index* is
> $$[\mathcal{O}_d : \mathfrak{a}] := \#\bigl(\mathcal{O}_d / \mathfrak{a}\bigr),$$
> taken to be $0$ when the quotient is infinite (which happens only for $\mathfrak{a} = (0)$). The *norm* of a nonzero ideal $\mathfrak{a}$ is its index, $N(\mathfrak{a}) := [\mathcal{O}_d : \mathfrak{a}]$. On principal ideals this agrees with the element norm: $[\mathcal{O}_d : \alpha\mathcal{O}_d] = N(\alpha)$ for $\alpha \neq 0$.
>
> **(N6) Invertible ideals and class group.** An ideal $\mathfrak{a} \subseteq \mathcal{O}_d$ is *invertible* if $\mathfrak{a}\mathfrak{b} = x\mathcal{O}_d$ for some ideal $\mathfrak{b} \subseteq \mathcal{O}_d$ and nonzero $x \in \mathcal{O}_d$. The equivalence between this condition and local principality is proved in [infra-invertibility.md](infra-invertibility.md). We write $\operatorname{Cl}(\mathcal{O}_d) = \operatorname{Pic}(\mathcal{O}_d)$ for the group of invertible ideals modulo nonzero principal ideals, $h_d := \#\operatorname{Cl}(\mathcal{O}_d)$ for the class number, and $W(d) := \#\mathcal{O}_d^\times$ for the unit count.
>
> **(N7) Ideal counting functions.** For each integer $n \geq 1$, set
> $$r_d(n) := \#\{\mathfrak{a} \subseteq \mathcal{O}_d \text{ ideal} : [\mathcal{O}_d : \mathfrak{a}] = n\}, \qquad R_d(n) := \#\{\mathfrak{a} \subseteq \mathcal{O}_d \text{ invertible ideal} : [\mathcal{O}_d : \mathfrak{a}] = n\}.$$
>
> **(N8) Conductor-prime setup.** In the local counting results, we fix an imaginary quadratic discriminant $d = D f^2$ with $D$ fundamental, a rational prime $p \mid f$ with $w := v_p(f) \geq 1$ (where $v_p$ is the $p$-adic valuation), and a norm exponent $m \in \mathbb{Z}_{\geq 0}$.
>
> **(N9) The adjusted valuation $v$.** Completing the square gives $(x-d/2)^2=g(x)+d/4$. At a conductor prime $p$, the valuation that matters is
> $$v := v_p(d/4) := \begin{cases} v_p(d), & p \text{ odd}, \\ v_2(d) - 2, & p = 2. \end{cases}$$
> When $p = 2$ and $2 \mid f$, we have $v_2(d) = v_2(D) + 2w \geq 2$, so $v$ is a nonnegative integer in all cases: $v = v_p(D) + 2w$ for odd $p$ (with $v_p(D) \in \{0, 1\}$) and $v = v_2(D) + 2w - 2$ for $p = 2$ (with $v_2(D) \in \{0, 2, 3\}$).
>
> **(N10) Parity indicator.** For an integer $m \geq 0$, write $\varepsilon = \varepsilon(m) := m \bmod 2$, so $\varepsilon(m) = 0$ if $m$ is even and $\varepsilon(m) = 1$ if $m$ is odd.
>
> **(N11) Kronecker symbol.** For a fundamental discriminant $D$ and a prime $p$, define
> $$\chi_p(D) := \left(\frac{D}{p}\right) := \begin{cases} \left(\dfrac{D}{p}\right) \text{ (Legendre symbol)}, & p \text{ odd}, \\[2mm] 1, & p = 2,\ D \equiv 1 \pmod 8, \\ -1, & p = 2,\ D \equiv 5 \pmod 8, \\ 0, & p = 2,\ 4 \mid D. \end{cases}$$
> Every odd fundamental discriminant satisfies $D \equiv 1 \pmod 4$, so the $p = 2$ cases partition all possibilities. The prime $p$ splits in $\mathcal{O}_K$ if and only if $\chi_p(D) = 1$, is inert if and only if $\chi_p(D) = -1$, and ramifies if and only if $\chi_p(D) = 0$ (equivalently $p \mid D$).
>
> **(N12) Square-root and polynomial-root counts.** For $n \geq 1$ and $c \in \mathbb{Z}$, define
> $$\eta_n(c) := \#\{x \in \mathbb{Z}/n\mathbb{Z} : x^2 \equiv c \pmod n\}, \qquad \rho_d(n) := \#\{A \in \mathbb{Z}/n\mathbb{Z} : g_d(A) \equiv 0 \pmod n\}.$$
> In particular, $\rho_d(1) = 1$, and $\rho_D(n)$ denotes the root count for the maximal order $\mathcal{O}_D$.

## Role in the development

A quotient of order $n$ makes sense for every ideal of index $n$, including the ideals we cannot cancel. This is why we use the additive index in (N5). The [index formula](infra-index.md) reduces both counts to prime powers once we know how [invertibility](infra-invertibility.md) behaves under products. At a prime dividing $f$, (N8)-(N12) give the data needed to turn those counts into congruences.

## Proof

We check that the order, its conductor and the two counts are well defined.

**Integrality of $g$ and basis of $\mathcal{O}_d$ ((N1), (N3)).** The quotient $\frac{d^2 - d}{4}$ is an integer if and only if $d^2 \equiv d \pmod 4$. Testing the four residue classes modulo $4$ shows this holds if and only if $d \equiv 0$ or $1 \pmod 4$. Because $g(x) = x^2 - dx + \frac{d^2 - d}{4} \in \mathbb{Z}[x]$ is monic of degree $2$, the quotient $\mathcal{O}_d = \mathbb{Z}[\tau] \cong \mathbb{Z}[x]/(g)$ is a free $\mathbb{Z}$-module with basis $(1, \tau)$. Its discriminant is $\operatorname{disc}(g) = d^2 - 4 \cdot \frac{d^2 - d}{4} = d$, and its two roots are $\tau = \frac{d + \sqrt{d}}{2}$ and $\bar\tau = \frac{d - \sqrt{d}}{2}$, which satisfy $(\tau - \bar\tau)^2 = d$.

**Existence and uniqueness of $(D, f)$ ((N2)).** Write $d = c^2 m$ with $m \in \mathbb{Z}$ squarefree and $c \geq 1$. If $m \equiv 1 \pmod 4$, setting $D := m$ and $f := c$ yields a fundamental discriminant $D$ with $d = Df^2$. If $m \equiv 2$ or $3 \pmod 4$, then $c$ must be even, because an odd integer satisfies $c^2 \equiv 1 \pmod 4$ and would force $d \equiv m \pmod 4$, contradicting $d \equiv 0$ or $1 \pmod 4$; setting $D := 4m$ and $f := c/2 \geq 1$ again yields a fundamental discriminant with $d = Df^2$. In either case $K = \mathbb{Q}(\sqrt{d}) = \mathbb{Q}(\sqrt{D})$ has discriminant $D$ and ring of integers $\mathcal{O}_K = \mathbb{Z}[\omega]$ with $\omega = \frac{D + \sqrt{D}}{2}$. For uniqueness, suppose $D f^2 = D' f'^2$ with $D, D'$ fundamental and $f, f' \geq 1$. Then $D$ and $D'$ share the same sign, and $D/D' = (f'/f)^2$ is a rational square. For every odd prime $p$, fundamentality restricts $v_p(D), v_p(D') \in \{0, 1\}$, so $v_p(D) \equiv v_p(D') \pmod 2$ forces $v_p(D) = v_p(D')$. Hence $D$ and $D'$ have the same odd part $u$. At $p = 2$, fundamentality restricts $v_2(D), v_2(D') \in \{0, 2, 3\}$; parity forces $v_2(D) = v_2(D') = 3$ if either equals $3$, while $\{v_2(D), v_2(D')\} = \{0, 2\}$ is impossible because $v_2 = 0$ requires $u \equiv 1 \pmod 4$ whereas $v_2 = 2$ requires $u \equiv 3 \pmod 4$. Therefore $v_2(D) = v_2(D')$, giving $D = D'$ and $f = f'$.

**Subring description ((N3)).** Subtracting directly gives
$$\tau - f\omega = \frac{Df^2 + f\sqrt{D}}{2} - \frac{fD + f\sqrt{D}}{2} = \frac{Df(f - 1)}{2},$$
which is an integer because $f(f - 1)$ is even. Hence $\mathcal{O}_d = \mathbb{Z} + \mathbb{Z}\tau = \mathbb{Z} + \mathbb{Z}(f\omega) = \mathbb{Z} + f\mathcal{O}_K$, a sublattice of index $f$ in $\mathcal{O}_K = \mathbb{Z} + \mathbb{Z}\omega$.

**Conjugation and norm ((N4)).** Since $g(\bar\tau) = (d - \tau)^2 - d(d - \tau) + \frac{d^2 - d}{4} = g(\tau) = 0$, the universal property of $\mathbb{Z}[x]/(g)$ yields a ring endomorphism $\alpha \mapsto \bar\alpha$ fixing $\mathbb{Z}$ with $\tau \mapsto \bar\tau$. Because $\overline{\bar\tau} = d - (d - \tau) = \tau$, this map is an involution. Expanding $N(x + y\tau) = (x + y\tau)(x + y\bar\tau)$ via Vieta's relations gives
$$N(x + y\tau) = x^2 + d\,xy + \frac{d^2 - d}{4}\,y^2,$$
which equals $y^2 g(-x/y)$ when $y \neq 0$ and $g(x)$ when $y = -1$. Multiplicativity follows from conjugation being a ring homomorphism, and completing the square yields $4N(x + y\tau) = (2x + dy)^2 + |d|\,y^2$, which is positive whenever $(x, y) \neq (0, 0)$ because $d < 0$.

**Finiteness of index and counting functions ((N5), (N7)).** Let $\mathfrak{a} \subseteq \mathcal{O}_d$ be a nonzero ideal and pick a nonzero $\alpha \in \mathfrak{a}$. Since $\bar\alpha \in \mathcal{O}_d$, the positive integer $N(\alpha) = \alpha\bar\alpha$ lies in $\mathfrak{a}$, giving $N(\alpha)\mathcal{O}_d \subseteq \mathfrak{a}$ and hence $\#(\mathcal{O}_d/\mathfrak{a}) \leq \#(\mathcal{O}_d/N(\alpha)\mathcal{O}_d) = N(\alpha)^2 < \infty$. For a principal ideal $\alpha\mathcal{O}_d$ with $\alpha = x + y\tau \neq 0$, multiplication by $\alpha$ on the free $\mathbb{Z}$-module $\mathcal{O}_d$ has matrix
$$\begin{pmatrix} x & -q y \\ y & x + dy \end{pmatrix}, \qquad q := \frac{d^2 - d}{4},$$
in the basis $(1, \tau)$. Its determinant is $x(x + dy) + qy^2 = N(\alpha) > 0$, so $[\mathcal{O}_d : \alpha\mathcal{O}_d] = N(\alpha)$. By Lagrange's theorem in $\mathcal{O}_d/\mathfrak{a}$, every ideal of index $n \geq 1$ contains $n\mathcal{O}_d$ and is therefore determined by its image inside the finite group $\mathcal{O}_d/n\mathcal{O}_d \cong (\mathbb{Z}/n\mathbb{Z})^2$, making both sets in (N7) finite.

**Adjusted valuation and Kronecker symbol ((N9), (N11)).** For odd $p \mid f$, fundamentality gives $v_p(D) \in \{0, 1\}$, so $v = v_p(d) = v_p(D) + 2w \geq 2$. For $p = 2$ with $2 \mid f$, we have $w \geq 1$ and hence $v_2(d) = v_2(D) + 2w \geq 2$, so $v = v_2(d) - 2 \geq 0$. The possibilities $D$ odd ($v_2(D) = 0$), $D = 4m$ with $m \equiv 3 \pmod 4$ ($v_2(D) = 2$), and $D = 4m$ with $m \equiv 2 \pmod 4$ ($v_2(D) = 3$) account for all fundamental discriminants, giving $v_2(D) \in \{0, 2, 3\}$ and exhausting the $p = 2$ cases of (N11). The correspondence between $\chi_p(D)$ and the splitting of $p$ in $\mathcal{O}_K$ follows from factoring $g_D \bmod p$ as established in [prop-3-2-1.md](prop-3-2-1.md) and [prop-3-1-1.md](prop-3-1-1.md). $\blacksquare$

## Remarks

1. **Non-multiplicativity of ideal index.** With $N(\mathfrak{a}) = [\mathcal{O}_d : \mathfrak{a}]$, multiplicativity holds for comaximal ideals ([infra-index.md](infra-index.md)) and for invertible ideals, while failing on general non-invertible ideals in non-maximal orders; [infra-index.md](infra-index.md) records the explicit failure $\mathfrak{P}^2 = 2\mathfrak{P}$ at $d = -12$.
2. **The adjusted valuation $v_p(d/4)$.** For odd $p$, $d/4$ need not be an integer when $d \equiv 1 \pmod 4$, so (N9) defines $v := v_p(d)$ directly. For $p = 2$ and $2 \mid f$, we always have $4 \mid d$ (with $v_2(d) = 2$ occurring when $D$ is odd and $w = 1$, such as $d = -12$), making $v = v_2(d) - 2$ the $2$-adic valuation of the integer $d/4$.

## Appendix: Lean correspondence

Target files: `singular_moduli/QuadraticOrder/Defs/Setup.lean` and `singular_moduli/QuadraticOrder/Defs/Counting.lean`. Both files carry the frozen API declarations below. In Lean, the conductor-prime hypotheses of (N8) are bundled as the typeclass `ConductorPrimeSetup d D f p` (fields `d_neg`, `d_eq`, `D_fund`, `f_pos`, `p_prime`, `p_dvd_f`); $w$ is derived inline as `padicValNat p f`, and the norm exponent $m$ is passed as a separate parameter. The Lean function `QuadraticOrder.epsilonEven m` computes the complementary parity flag $1 - \varepsilon(m)$ (`1` when $m$ is even, `0` when $m$ is odd).

| Item | Notion | Lean declaration | File | Status |
|---|---|---|---|---|
| N1 | $d$ is an imaginary quadratic discriminant | `QuadraticOrder.IsDiscriminant` | `Defs/Setup.lean` | defined (frozen); precursor congruence hypotheses inlined in `Discriminant.lean` |
| N2 | $D$ fundamental (and $d = Df^2$, conductor) | `QuadraticOrder.IsFundamentalDiscriminant` | `Defs/Setup.lean` | defined (frozen) |
| N3 | $\mathcal{O}_d$, $\tau$, $g$; coordinates $x + y\tau$ | `QuadraticOrder`, `QuadraticOrder.poly`, `QuadraticOrder.tau`, `QuadraticOrder.basis`; `QuadraticOrder.exists_eq_add_smul_tau`, `QuadraticOrder.add_smul_tau_inj`, `QuadraticOrder.coordEquiv` | `Basic.lean`; `Coords.lean` | proved (sorry-free) |
| N4 | norm form $N(x + y\tau)$; conjugation | `QuadraticOrder.normForm`, `QuadraticOrder.tauConj` (with `normForm_mul`); `QuadraticOrder.conj` (`Conj.lean`); `QuadraticOrder.normForm_eq_zero_iff` (`Domain.lean`); one-variable specialization $g(a) = N(\tau - a)$ is `QuadraticOrder.normEval` | `Norm.lean`; `Defs/Setup.lean` (`normEval`) | proved (`Norm.lean`, `Conj.lean`, `Domain.lean`); `normEval` frozen |
| N5 | $[\mathcal{O}_d : \mathfrak{a}]$ | `QuadraticOrder.idealIndex` | `Defs/Counting.lean` | defined (frozen) as `Nat.card` of the quotient (`Submodule.cardQuot` convention), avoiding the Dedekind-gated `Ideal.absNorm` |
| N6 | invertible ideal | `QuadraticOrder.IsInvertibleIdeal` | `Defs/Counting.lean` | defined (frozen) |
| N7 | $r_d(n)$ | `QuadraticOrder.idealCount` | `Defs/Counting.lean` | defined (frozen) |
| N7 | $R_d(n)$ | `QuadraticOrder.invertibleIdealCount` | `Defs/Counting.lean` | defined (frozen) |
| N8 | standing hypotheses bundle | `QuadraticOrder.ConductorPrimeSetup` | `Defs/Setup.lean` | defined (frozen); fields `d_neg`, `d_eq`, `D_fund`, `f_pos`, `p_prime`, `p_dvd_f` |
| N9 | $v = v_p(d/4)$ | `QuadraticOrder.valD4` | `Defs/Setup.lean` | defined (frozen) |
| N10 | parity indicator ($1 - \varepsilon(m)$ in Lean) | `QuadraticOrder.epsilonEven` | `Defs/Setup.lean` | defined (frozen); returns `1` for even $m$ and `0` for odd $m$ |
| N11 | $\chi_p(D)$ | `QuadraticOrder.kroneckerAtPrime`; named hypotheses `QuadraticOrder.IsRamified`, `QuadraticOrder.IsInert`, `QuadraticOrder.IsSplit` | `Defs/Setup.lean`; `RootCounting/Symbol.lean` | defined (frozen; odd-$p$ branch uses Mathlib `legendreSym p D`) |
| N12 | $\eta_n(c)$ | `QuadraticOrder.cardSqrts` | `RootCounting/Defs.lean` | defined; closed forms proved for every prime, including $p = 2$ in `RootCounting/TwoPower.lean` |
| N12 | $\rho_d(n)$, roots of $g_d$ mod $n$ | `QuadraticOrder.rootCountMod` | `Defs/Counting.lean` | defined (frozen) |

## References

- D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013, §§5, 7 (splitting, Legendre and Kronecker symbols, orders, conductor, $\mathcal{O} = \mathbb{Z} + f\mathcal{O}_K$, class groups).
- W. Stein, *Algebraic Number Theory: A Computational Approach*, 2012, Proposition 6.2.6 (conductor of an order).
- K. Lauter, B. Viray, *On singular moduli for arbitrary discriminants*, IMRN 2015, no. 19, 9206-9250.
