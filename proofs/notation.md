# Standing conventions for imaginary quadratic orders

## Statement

The following standing conventions remain in force throughout the monograph.

> **(N1) Discriminants and conductor.** An integer $d$ is a *discriminant* if $d \equiv 0$ or $1 \pmod 4$, and an *imaginary quadratic discriminant* if in addition $d < 0$. A discriminant $D$ is *fundamental* if either $D \equiv 1 \pmod 4$ is squarefree, or $D = 4m$ with $m$ squarefree and $m \equiv 2$ or $3 \pmod 4$. Every imaginary quadratic discriminant factors uniquely as $d = Df^2$ with $D$ fundamental and $f \in \mathbb{Z}_{\ge 1}$, the *conductor* of $d$. Put $K := \mathbb{Q}(\sqrt d) = \mathbb{Q}(\sqrt D)$ and $\mathcal{O}_K := \mathbb{Z}[\omega]$ with $\omega := \frac{D + \sqrt D}{2}$.

> **(N2) The order $\mathcal{O}_d$.** Set $g_d(x) := x^2 - dx + \frac{d^2 - d}{4} \in \mathbb{Z}[x]$ (written $g$ when $d$ is fixed) and $\tau := \frac{d + \sqrt d}{2}$ (with $\operatorname{Im}\sqrt d > 0$). Then $g_d$ is the minimal polynomial of $\tau$ of discriminant $d$, and $\mathcal{O}_d := \mathbb{Z}[\tau] \cong \mathbb{Z}[x]/(g_d)$ is a free $\mathbb{Z}$-module with basis $(1, \tau)$. Setting $c_0 := \frac{Df(f - 1)}{2} \in \mathbb{Z}$, we have $\tau = f\omega + c_0$, $\mathcal{O}_d = \mathbb{Z} + f\mathcal{O}_K$, and $[\mathcal{O}_K : \mathcal{O}_d] = f$. Write $\mathcal{O}$ for $\mathcal{O}_d$ when $d$ is fixed.

> **(N3) Conjugation and norm.** Write $\bar\tau := d - \tau$ for the second root of $g_d$, and let $\alpha \mapsto \bar\alpha$ be the involution of $\mathcal{O}_d$ fixing $\mathbb{Z}$ with $\tau \mapsto \bar\tau$. The *norm* $N(\alpha) := \alpha\bar\alpha$ has coordinate form
> $$N(x + y\tau) = x^2 + d\,xy + \frac{d^2 - d}{4}\,y^2,$$
> so $N(x - \tau) = g_d(x)$.

> **(N4) Ideal index, invertibility, and counts.** For an ideal $\mathfrak{a} \subseteq \mathcal{O}_d$, its *index* (or *norm*) is $[\mathcal{O}_d : \mathfrak{a}] := \#(\mathcal{O}_d/\mathfrak{a})$ (taken to be $0$ when infinite). An ideal $\mathfrak{a}$ is *invertible* if $\mathfrak{a}\mathfrak{b} = x\mathcal{O}_d$ for some ideal $\mathfrak{b} \subseteq \mathcal{O}_d$ and nonzero $x \in \mathcal{O}_d$. Write $\operatorname{Cl}(\mathcal{O}_d) = \operatorname{Pic}(\mathcal{O}_d)$ for the group of invertible ideals modulo nonzero principal ideals, $h_d := \#\operatorname{Cl}(\mathcal{O}_d)$ for the class number, and $W(d) := \#\mathcal{O}_d^\times$ for the unit count. For each integer $n \ge 1$, define
> $$r_d(n) := \#\{\mathfrak{a} \subseteq \mathcal{O}_d \text{ ideal} : [\mathcal{O}_d : \mathfrak{a}] = n\}, \qquad R_d(n) := \#\{\mathfrak{a} \subseteq \mathcal{O}_d \text{ invertible ideal} : [\mathcal{O}_d : \mathfrak{a}] = n\}.$$

> **(N5) Kronecker symbol and polynomial root counts.** For a fundamental discriminant $D$ and prime $p$, the *Kronecker symbol* $\chi_p(D) = \left(\frac{D}{p}\right)$ is the Legendre symbol for odd $p$, while for $p = 2$ it equals $1$, $-1$, or $0$ according as $D \equiv 1 \pmod 8$, $D \equiv 5 \pmod 8$, or $4 \mid D$. Thus $p$ splits, is inert, or ramifies in $\mathcal{O}_K$ according as $\chi_p(D) = 1$, $-1$, or $0$. For $N \ge 1$, set
> $$\rho_d(N) := \#\{A \in \mathbb{Z}/N\mathbb{Z} : g_d(A) \equiv 0 \pmod N\},$$
> so $\rho_d(1) = 1$ and $\rho_D(N)$ counts roots of $g_D$ modulo $N$.

## Role in the development

These conventions fix the core objects used throughout both parts of the monograph: the ideal counts $r_d(n)$ and $R_d(n)$ in [infra-index.md](infra-index.md) through [cor-3-1-3.md](cor-3-1-3.md), and the valuation formula for differences of singular moduli $v_\ell(J(d_1, d_2))$ in [q-3-0-1.md](q-3-0-1.md) through [thm-global-count.md](thm-global-count.md). Auxiliary local parameters ($w = v_p(f)$, $\varepsilon(m) = m \bmod 2$, and the alternative-route symbols $v = v_p(d/4)$ and $\eta_{p^s}$) are introduced where they enter the argument.

## Proof

This document records definitions only. The basic arithmetic properties of coordinates, conjugation, positive definiteness, and unit counts are proved in [infra-units.md](infra-units.md), and finiteness of $r_d(n)$ and $R_d(n)$ is proved in [infra-index.md](infra-index.md).

## Appendix: Lean correspondence

Target files: `singular_moduli/QuadraticOrder/Defs/Setup.lean` and `singular_moduli/QuadraticOrder/Defs/Counting.lean`. Both files carry the frozen API declarations below. In Lean, the conductor-prime hypotheses are bundled as the typeclass `ConductorPrimeSetup d D f p` (fields `d_neg`, `d_eq`, `D_fund`, `f_pos`, `p_prime`, `p_dvd_f`), $w$ is derived inline as `padicValNat p f`, `QuadraticOrder.valD4` encodes $v = v_p(d/4)$ (see [lem-3-2-6.md](lem-3-2-6.md)), and `QuadraticOrder.epsilonEven m` computes the complementary parity flag $1 - (m \bmod 2)$ (`1` when $m$ is even, `0` when $m$ is odd).

| Item | Notion | Lean declaration | File | Status |
|---|---|---|---|---|
| N1 | $d$ is an imaginary quadratic discriminant | `QuadraticOrder.IsDiscriminant` | `Defs/Setup.lean` | defined (frozen) |
| N1 | $D$ fundamental (and $d = Df^2$, conductor) | `QuadraticOrder.IsFundamentalDiscriminant` | `Defs/Setup.lean` | defined (frozen) |
| N2 | $\mathcal{O}_d$, $\tau$, $g$; coordinates $x + y\tau$ | `QuadraticOrder`, `QuadraticOrder.poly`, `QuadraticOrder.tau`, `QuadraticOrder.basis`; `QuadraticOrder.exists_eq_add_smul_tau`, `QuadraticOrder.add_smul_tau_inj`, `QuadraticOrder.coordEquiv` | `Basic.lean`; `Coords.lean` | proved (sorry-free) |
| N3 | norm form $N(x + y\tau)$; conjugation | `QuadraticOrder.normForm`, `QuadraticOrder.tauConj` (with `normForm_mul`); `QuadraticOrder.conj` (`Conj.lean`); `QuadraticOrder.normForm_eq_zero_iff` (`Domain.lean`); one-variable specialization $g_d(a) = N(\tau - a)$ is `QuadraticOrder.normEval` | `Norm.lean`; `Defs/Setup.lean` (`normEval`) | proved (`Norm.lean`, `Conj.lean`, `Domain.lean`); `normEval` frozen |
| N4 | $[\mathcal{O}_d : \mathfrak{a}]$ | `QuadraticOrder.idealIndex` | `Defs/Counting.lean` | defined (frozen) as `Nat.card` of the quotient |
| N4 | invertible ideal | `QuadraticOrder.IsInvertibleIdeal` | `Defs/Counting.lean` | defined (frozen) |
| N4 | $r_d(n)$ and $R_d(n)$ | `QuadraticOrder.idealCount`, `QuadraticOrder.invertibleIdealCount` | `Defs/Counting.lean` | defined (frozen) |
| N5 | $\chi_p(D)$ | `QuadraticOrder.kroneckerAtPrime`; `QuadraticOrder.IsRamified`, `QuadraticOrder.IsInert`, `QuadraticOrder.IsSplit` | `Defs/Setup.lean`; `RootCounting/Symbol.lean` | defined (frozen) |
| N5 | $\rho_d(N)$, roots of $g_d$ mod $N$ | `QuadraticOrder.rootCountMod` | `Defs/Counting.lean` | defined (frozen) |

## References

- D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013, §§5, 7 (splitting, Legendre and Kronecker symbols, orders, conductor, $\mathcal{O} = \mathbb{Z} + f\mathcal{O}_K$, class groups).
- W. Stein, *Algebraic Number Theory: A Computational Approach*, 2012, Proposition 6.2.6 (conductor of an order).
- K. Lauter, B. Viray, *On singular moduli for arbitrary discriminants*, IMRN 2015, no. 19, 9206-9250.
