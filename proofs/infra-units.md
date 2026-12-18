# Arithmetic and unit groups of $\mathcal{O}_d$

## Statement

> **Lemma 1 (Arithmetic of $\mathcal{O}_d$).** Let $d < 0$ be an imaginary quadratic discriminant and set $q := \frac{d^2 - d}{4}$.
> 1. Every element of $\mathcal{O}_d$ has a unique coordinate representation $x + y\tau$ with $x, y \in \mathbb{Z}$, and
>    $$(x + y\tau)(x' + y'\tau) = (xx' - q\,yy') + (xy' + yx' + d\,yy')\,\tau.$$
>    An integer $n$ divides $x + y\tau$ in $\mathcal{O}_d$ if and only if $n \mid x$ and $n \mid y$; in particular, $\mathcal{O}_d$ has characteristic $0$.
> 2. The map $\sigma(x + y\tau) := (x + dy) - y\tau$ is an involutive ring automorphism of $\mathcal{O}_d$ sending $\tau \mapsto \bar\tau = d - \tau$, and satisfies $\alpha\,\sigma(\alpha) = N(\alpha)$ and $N(\alpha\beta) = N(\alpha)N(\beta)$.
> 3. For all $x, y \in \mathbb{Z}$,
>    $$4\,N(x + y\tau) = (2x + dy)^2 + |d|\,y^2.$$
>    Hence $N(\alpha) \ge 0$, with $N(\alpha) = 0$ if and only if $\alpha = 0$; consequently, $\mathcal{O}_d$ is an integral domain, and $\alpha \in \mathcal{O}_d^\times$ if and only if $N(\alpha) = 1$.

> **Proposition 2 (Unit groups of imaginary quadratic orders).** Let $d < 0$ be an imaginary quadratic discriminant.
> 1. If $d < -4$, then $\mathcal{O}_d^\times = \{\pm 1\}$ and $W(d) = 2$.
> 2. $\mathcal{O}_{-4}^\times = \{\pm 1, \pm(2 + \tau)\} \cong \mathbb{Z}/4\mathbb{Z}$, so $W(-4) = 4$.
> 3. $\mathcal{O}_{-3}^\times = \{\pm 1, \pm(1 + \tau), \pm(2 + \tau)\} \cong \mathbb{Z}/6\mathbb{Z}$, so $W(-3) = 6$.
>
> In particular, every imaginary quadratic discriminant has $W(d) \in \{2, 4, 6\}$.

## Role in the development

Lemma 1 supplies the coordinate uniqueness, conjugation, positive-definite norm, and integral-domain property used throughout the ideal counting proofs ([infra-index.md](infra-index.md), [lem-3-2-4.md](lem-3-2-4.md), [infra-invertibility.md](infra-invertibility.md)). Proposition 2 determines the unit counts $W(d)$ entering the normalization $J(d_1, d_2)^{8/(W_1 W_2)}$ and the diagonal term $H$ in [q-3-0-1.md](q-3-0-1.md) and [thm-global-count.md](thm-global-count.md).

## Proof

### Proof of Lemma 1

Since $g_d(x) = x^2 - dx + q$ is monic of degree $2$, $(1, \tau)$ is a $\mathbb{Z}$-basis of $\mathcal{O}_d \cong \mathbb{Z}[x]/(g_d)$, giving uniqueness of coordinates, the divisibility criterion, and (via $\tau^2 = d\tau - q$) the multiplication law. Direct substitution yields $g_d(d - \tau) = g_d(\tau) = 0$, so $\tau \mapsto \bar\tau$ defines an involutive ring automorphism $\sigma$ of $\mathcal{O}_d$. Vieta's relations $\tau + \bar\tau = d$ and $\tau\bar\tau = q$ give $\alpha\,\sigma(\alpha) = N(\alpha)$, making $N$ multiplicative.

Because $4q = d^2 - d$, expanding gives $4N(x + y\tau) = 4x^2 + 4d\,xy + (d^2 - d)\,y^2 = (2x + dy)^2 + |d|\,y^2$. Since $|d| \ge 3$, both summands are nonnegative and vanish together only at $(x, y) = (0, 0)$. Multiplicativity of $N$ then forces $\mathcal{O}_d$ to be an integral domain (with $1 \neq 0$ by rank $2$). If $\alpha\beta = 1$, then $N(\alpha)N(\beta) = 1$ in $\mathbb{Z}_{\ge 0}$ forces $N(\alpha) = 1$; conversely, $N(\alpha) = 1$ gives $\alpha\,\sigma(\alpha) = 1$, so $\alpha \in \mathcal{O}_d^\times$. $\blacksquare$

### Proof of Proposition 2

By Lemma 1(3), an element $x + y\tau$ is a unit if and only if $(2x + dy)^2 + |d|\,y^2 = 4$. When $d < -4$, we have $|d| \ge 5$, forcing $y = 0$ and $x = \pm 1$; since $\operatorname{char}\mathcal{O}_d = 0$, this gives $W(d) = 2$.

The integers $-1, -2, -5, -6$ are congruent to $2$ or $3 \pmod 4$, leaving only $d = -4$ and $d = -3$. For $d = -4$, $(x - 2y)^2 + y^2 = 1$ gives $(x, y) \in \{(\pm 1, 0), \pm(2, 1)\}$, and $(2 + \tau)^2 = -1$ shows $2 + \tau$ has order $4$. For $d = -3$, $(2x - 3y)^2 + 3y^2 = 4$ forces $y \in \{0, \pm 1\}$, yielding the six units $\pm 1, \pm(1 + \tau), \pm(2 + \tau)$, with $-(1 + \tau)$ of order $6$ since $(1 + \tau)^2 = -(2 + \tau)$ and $(1 + \tau)^3 = 1$. $\blacksquare$

## Appendix: Lean correspondence

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Lemma 1(1): coordinates, multiplication, integer divisibility | `QuadraticOrder.exists_eq_add_smul_tau`, `QuadraticOrder.add_smul_tau_inj`, `QuadraticOrder.add_smul_tau_mul`, `QuadraticOrder.intCast_dvd_add_smul_tau_iff`, `QuadraticOrder.coordEquiv` | `singular_moduli/QuadraticOrder/Coords.lean` | **Proved** |
| Norm form $N(x + y\tau)$, Vieta, multiplicativity | `QuadraticOrder.normForm`, `QuadraticOrder.tauConj`, `QuadraticOrder.normForm_eq_mul_conj`, `QuadraticOrder.normForm_mul` | `singular_moduli/QuadraticOrder/Norm.lean` | **Proved** |
| Lemma 1(2): conjugation $\sigma$ and $\alpha\,\sigma(\alpha) = N(\alpha)$ | `QuadraticOrder.conj`, `QuadraticOrder.conj_tau`, `QuadraticOrder.conj_conj`, `QuadraticOrder.conj_add_smul_tau`, `QuadraticOrder.mul_conj_add_smul_tau` | `singular_moduli/QuadraticOrder/Conj.lean` | **Proved** |
| Lemma 1(3): completed square, positive definiteness, domain | `QuadraticOrder.four_mul_normForm`, `QuadraticOrder.normForm_nonneg`, `QuadraticOrder.normForm_eq_zero_iff`, `QuadraticOrder.isDomain_of_isDiscriminant` | `singular_moduli/QuadraticOrder/Domain.lean` | **Proved** |
| Proposition 2(1): $\mathcal{O}_d^\times = \{1, -1\}$ and $W(d) = 2$ for $d < -4$ | `QuadraticOrder.units_eq_one_or_neg_one`, `QuadraticOrder.card_units_eq_two` | `singular_moduli/QuadraticOrder/Units.lean` | **Proved** |
| Proposition 2(2)-(3): $W(-4) = 4$, $W(-3) = 6$ | (none) | (none) | not mechanized |

Implementation notes: In Lean, `QuadraticOrder d` is defined for every integer $d$ using $\lfloor (d^2 - d)/4 \rfloor$ for the constant term of $g_d$, so `isDomain_of_isDiscriminant`, `units_eq_one_or_neg_one`, and `card_units_eq_two` carry the hypothesis `d % 4 = 0 ∨ d % 4 = 1`.

## References

- B. Gross, D. Zagier, *On singular moduli*, J. reine angew. Math. 355 (1985), 191-220.
- D. Dorman, *Special values of the elliptic modular function and factorization formulae*, J. reine angew. Math. 383 (1988), 207-220.
- K. Lauter, B. Viray, *On singular moduli for arbitrary discriminants*, IMRN 2015, no. 19, 9206-9250.
- D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013, §7 (orders in imaginary quadratic fields and their unit groups).
