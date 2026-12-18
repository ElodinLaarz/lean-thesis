# Primes above $p$, splitting trichotomy, and primary ideals at conductor primes

## Statement

> **Proposition 1 (Primes above $p$ and splitting trichotomy).** Let $d = Df^2 < 0$ be an imaginary quadratic discriminant with $D$ fundamental, let $p$ be a rational prime, and let $\bar g \in \mathbb{F}_p[X]$ be the reduction of $g_d$ modulo $p$.
> 1. There is a ring isomorphism $\mathcal{O}_d/p\mathcal{O}_d \xrightarrow{\sim} \mathbb{F}_p[X]/(\bar g)$ sending $\tau \mapsto X$. Consequently, the prime ideals of $\mathcal{O}_d$ containing $p$ are the maximal ideals $p\mathcal{O}_d + g_i(\tau)\mathcal{O}_d$ attached to the distinct monic irreducible factors $\bar g_i$ of $\bar g$.
> 2. One of three mutually exclusive cases holds:
>    * *Inert:* $\bar g$ is irreducible $\iff p\mathcal{O}_d$ is maximal (for odd $p$, $\left(\frac{d}{p}\right) = -1$; for $p = 2$, $d \equiv 5 \pmod 8$).
>    * *Split:* $\bar g$ has two distinct linear factors $\iff p\mathcal{O}_d$ is radical and not maximal (for odd $p$, $\left(\frac{d}{p}\right) = 1$; for $p = 2$, $d \equiv 1 \pmod 8$; equivalently, $p$ splits in $\mathcal{O}_K$ and $p \nmid f$).
>    * *Ramified:* $\bar g = (X - \bar A)^2 \iff p\mathcal{O}_d$ is not radical (for odd $p$, $p \mid d$; for $p = 2$, $4 \mid d$).
> 3. When $p \mid f$, we have $\bar g = (X - \bar A)^2$ (with $A = 0$ for odd $p$ and $A = \frac{d^2 - d}{4}$ for $p = 2$), and $\mathfrak{P} := p\mathcal{O}_d + (\tau - A)\mathcal{O}_d = p\mathbb{Z} \oplus (\tau - A)\mathbb{Z}$ is the unique prime ideal containing $p$, of index $p$. Moreover, every ideal $\mathfrak{a} \subseteq \mathcal{O}_d$ of index $p^m$ ($m \ge 1$) is $\mathfrak{P}$-primary.

## Role in the development

The main ideal-counting proofs ([thm-3-1-2.md](thm-3-1-2.md), [cor-3-1-3.md](cor-3-1-3.md)) test invertibility directly on normal forms without using prime-ideal structure. This document opens the alternative localization route (continued in [lem-3-2-2.md](lem-3-2-2.md), [lem-3-2-7.md](lem-3-2-7.md), and [lem-3-2-8.md](lem-3-2-8.md)), starting from the unique prime $\mathfrak{P}$ above a conductor prime $p \mid f$.

## Proof

Under $\mathbb{Z}[X] \twoheadrightarrow \mathbb{Z}[X]/(g_d) = \mathcal{O}_d$, the preimage of $p\mathcal{O}_d$ is $(p, g_d)$, so $\mathcal{O}_d/p\mathcal{O}_d \cong \mathbb{Z}[X]/(p, g_d) \cong \mathbb{F}_p[X]/(\bar g)$. The correspondence theorem in the PID $\mathbb{F}_p[X]$ identifies primes above $p$ with monic irreducible factors of $\bar g$, proving (1).

For (2), the three factorization shapes of a monic quadratic $\bar g$ produce quotients $\mathbb{F}_{p^2}$ (maximal), $\mathbb{F}_p \times \mathbb{F}_p$ (radical, not maximal), and $\mathbb{F}_p[Y]/(Y^2)$ (not radical, since $(\tau - A)^2 \in p\mathcal{O}_d$ while $\tau - A \notin p\mathcal{O}_d$). Completing the square modulo odd $p$ or testing $d \bmod 8$ at $p = 2$ gives the discriminant criteria; for $p \nmid f$, [infra-glue.md](infra-glue.md) (Lemma 1) makes $X \mapsto \bar f X + \bar c_0$ an automorphism of $\mathbb{F}_p[X]$ matching $\bar g_d$ to a unit multiple of $\bar g_D$.

For (3), $p \mid f$ forces $p^2 \mid d$, so $\bar g = X^2$ for odd $p$ and $\bar g = (X - \bar A)^2$ for $p = 2$. By (1), $\mathfrak{P} = p\mathcal{O}_d + (\tau - A)\mathcal{O}_d$ is the unique prime above $p$, with index $p$ and $\mathbb{Z}$-basis $(p, \tau - A)$. If $[\mathcal{O}_d : \mathfrak{a}] = p^m$ ($m \ge 1$), then $\mathfrak{a}$ is proper and contains $p^m$ ([infra-index.md](infra-index.md), Lemma 1(2)), so every prime containing $\mathfrak{a}$ equals $\mathfrak{P}$. Hence $\sqrt{\mathfrak{a}} = \mathfrak{P}$ is the unique maximal ideal of $\mathcal{O}_d/\mathfrak{a}$, so every $y \notin \mathfrak{P}$ acts as a unit modulo $\mathfrak{a}$, making $\mathfrak{a}$ $\mathfrak{P}$-primary. $\blacksquare$

## Appendix: Lean correspondence

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Proposition 1(1): quotient presentation | `QuadraticOrder.quadraticOrderModP_equiv_polyModQuot` | `singular_moduli/QuadraticOrder/Prime/QuotientIso.lean` | **Proved** |
| Reduction $\bar g$ and symbol bridges | `QuadraticOrder.polyMod`, `polyMod_discrim_eq`, `polyMod_eq_X_sq_of_p_dvd_d`, `quadraticOrderModP_equiv_X_sq_quot` | `Prime/PolyMod.lean`, `Prime/QuotientIso.lean` | **Proved** |
| Proposition 1(2): inert, ramified, split (odd $p$) | `QuadraticOrder.prime_inert_iff`, `prime_ramified_iff`, `prime_split_iff` | `Prime/{Inert,Ramified,Split}.lean` | **Proved** (odd $p$) |
| Proposition 1(3): unique prime over $p \mid f$ & primary property | `QuadraticOrder.existsUnique_isPrime_mem_of_dvd_conductor`, `QuadraticOrder.isPrimary_of_idealIndex_prime_pow` | `Prime/ConductorPrime.lean`, `Index/Primary.lean` | **Proved** (all $p$) |

## References

* C. Geiger, *Singular Moduli and the Ideal Class Group*, University of Washington, 2020: §3.2, Proposition 3.2.1 and Remark 3.2.3 (pp. 14-15).
* D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013: §7.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999: Proposition I.8.3.
