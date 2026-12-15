# Primes of $\mathcal{O}_d$ above $p$

## Statement

Throughout this document, $d = D f^2$ is a non-square discriminant ($D$ fundamental, $f \ge 1$; $d$ may have either sign), $\mathcal{O} = \mathcal{O}_d = \mathbb{Z}[\tau] \cong \mathbb{Z}[X]/(g)$ with $g(X) = X^2 - dX + \frac{d^2 - d}{4}$ (see [notation.md](notation.md)), and $\bar g \in \mathbb{F}_p[X]$ is the reduction of $g$ modulo a rational prime $p$. Because $\mathcal{O}$ fails to be a Dedekind domain when $f > 1$, we define the splitting type of $p$ directly in terms of the ideal $p\mathcal{O}$.

> **Definition 1 (Splitting type in a quadratic order).** Let $p$ be a rational prime. We say that:
> * $p$ is *inert* in $\mathcal{O}$ if $p\mathcal{O}$ is a maximal ideal of $\mathcal{O}$;
> * $p$ is *split* in $\mathcal{O}$ if $p\mathcal{O}$ is a radical ideal of $\mathcal{O}$ that is not maximal;
> * $p$ is *ramified* in $\mathcal{O}$ if $p\mathcal{O}$ is not a radical ideal of $\mathcal{O}$.
>
> Every maximal ideal is radical, so these three conditions partition the rational primes.

Because $\mathcal{O} = \mathbb{Z}[X]/(g)$ is monogenic, reducing modulo $p$ turns ideal-theoretic questions about $p\mathcal{O}$ into polynomial arithmetic over $\mathbb{F}_p$.

> **Lemma 2 (Quotient presentation of $\mathcal{O}/p\mathcal{O}$).** For every rational prime $p$, there is a ring isomorphism
> $$\Phi \colon \mathcal{O}/p\mathcal{O} \xrightarrow{\ \sim\ } \mathbb{F}_p[X]/(\bar g)$$
> sending $\tau \bmod p\mathcal{O}$ to $X \bmod (\bar g)$ and each integer $n \bmod p\mathcal{O}$ to $\bar n \bmod (\bar g)$.

> **Proposition 3 (Primes of $\mathcal{O}_d$ above $p$).** Let $p$ be a rational prime, and factor $\bar g = \prod_{i=1}^{r} \bar g_i^{\,e_i}$ into powers of pairwise distinct monic irreducible polynomials $\bar g_i \in \mathbb{F}_p[X]$. Choose an integer polynomial lift $g_i \in \mathbb{Z}[X]$ for each $\bar g_i$. Then the prime ideals of $\mathcal{O}$ containing $p$ are
> $$\mathfrak{p}_i = p\mathcal{O} + g_i(\tau)\,\mathcal{O} \qquad (1 \le i \le r).$$
> These ideals are pairwise distinct, independent of the chosen lifts $g_i$, and maximal, with residue fields $\mathcal{O}/\mathfrak{p}_i \cong \mathbb{F}_p[X]/(\bar g_i) \cong \mathbb{F}_{p^{\deg \bar g_i}}$. In particular, $r \in \{1, 2\}$.

> **Theorem 4 (Trichotomy of primes in $\mathcal{O}_d$).** Let $p$ be a rational prime. One of the following three cases holds, and within each case the listed conditions are equivalent:
> 1. **Inert:** $\bar g$ is irreducible in $\mathbb{F}_p[X]$ if and only if $p\mathcal{O}$ is maximal. Then $\mathcal{O}/p\mathcal{O} \cong \mathbb{F}_{p^2}$, and $p\mathcal{O}$ is the unique prime of $\mathcal{O}$ above $p$.
> 2. **Split:** $\bar g = (X - \bar r)(X - \bar s)$ with $\bar r \neq \bar s$ in $\mathbb{F}_p$ if and only if $p\mathcal{O}$ is radical and not maximal. Then $\mathcal{O}/p\mathcal{O} \cong \mathbb{F}_p \times \mathbb{F}_p$, and the primes above $p$ are $p\mathcal{O} + (\tau - r)\mathcal{O}$ and $p\mathcal{O} + (\tau - s)\mathcal{O}$ for integer lifts $r, s$.
> 3. **Ramified:** $\bar g = (X - \bar A)^2$ for some $\bar A \in \mathbb{F}_p$ if and only if $p\mathcal{O}$ is not radical. Then $\mathcal{O}/p\mathcal{O} \cong \mathbb{F}_p[Y]/(Y^2)$, and $\mathfrak{p} = p\mathcal{O} + (\tau - A)\mathcal{O}$ is the unique prime above $p$ (for any integer lift $A$), satisfying $\mathfrak{p}^2 \subseteq p\mathcal{O} \subsetneq \mathfrak{p}$.
>
> For odd $p$, these three cases correspond to $\left(\frac{d}{p}\right) = -1$, $1$, and $0$ (i.e., $p \mid d$); for $p = 2$, they correspond to $d \equiv 5 \pmod 8$, $d \equiv 1 \pmod 8$, and $4 \mid d$.

> **Lemma 5 (Split criterion).** For every rational prime $p$,
> $$p \text{ splits in } \mathcal{O}_d \iff p \text{ splits in } \mathcal{O}_K \text{ and } p \nmid f.$$

> **Proposition 6 (Unique prime above a conductor prime).** Suppose $p \mid f$. Then $\bar g = (X - \bar A)^2$ in $\mathbb{F}_p[X]$ (taking $A = 0$ for odd $p$ and $A = \frac{d^2 - d}{4}$ for $p = 2$), and $\mathcal{O}$ has a unique prime ideal containing $p$, namely
> $$\mathfrak{p} = p\mathcal{O} + (\tau - A)\mathcal{O} = p\mathbb{Z} \oplus (\tau - A)\mathbb{Z}, \qquad [\mathcal{O} : \mathfrak{p}] = p, \qquad \mathcal{O}/\mathfrak{p} \cong \mathbb{F}_p.$$

## Role in the development

Proposition 3 and Theorem 4 establish the Kummer–Dedekind classification of primes above $p$ in the monogenic order $\mathbb{Z}[\tau]$, including primes dividing the conductor $f$. Proposition 6 guarantees the unique prime ideal $\mathfrak{p}$ above a conductor prime $p \mid f$ used in the localization results ([lem-3-2-2.md](lem-3-2-2.md), [lem-3-2-7.md](lem-3-2-7.md), [lem-3-2-8.md](lem-3-2-8.md)) and in the $\mathfrak{p}$-primary interpretation of the normal-form bijection ([lem-3-2-4.md](lem-3-2-4.md), [infra-index.md](infra-index.md)). Lemma 5 compares splitting in $\mathcal{O}_d$ with splitting in the maximal order $\mathcal{O}_K = \mathcal{O}_D$.

## Proof

### Proof of Lemma 2

Identify $\mathcal{O}$ with $\mathbb{Z}[X]/(g)$, and let $\pi \colon \mathbb{Z}[X] \twoheadrightarrow \mathbb{F}_p[X]$ be reduction modulo $p$, whose kernel is $p\mathbb{Z}[X]$. Composing $\pi$ with the quotient by $(\bar g)$ yields a surjection $\mathbb{Z}[X] \twoheadrightarrow \mathbb{F}_p[X]/(\bar g)$ with kernel $p\mathbb{Z}[X] + g\mathbb{Z}[X]$: any $h \in \mathbb{Z}[X]$ with $\pi(h) = \bar g \bar k$ lifts to $\pi(h - gk) = 0$ for any lift $k \in \mathbb{Z}[X]$ of $\bar k$. The first isomorphism theorem gives $\mathbb{Z}[X]/(p, g) \cong \mathbb{F}_p[X]/(\bar g)$.

Under $\rho \colon \mathbb{Z}[X] \twoheadrightarrow \mathbb{Z}[X]/(g) = \mathcal{O}$, the preimage of $p\mathcal{O}$ consists of those $h$ with $h(\tau) = p\beta$ for some $\beta \in \mathcal{O}$; lifting $\beta$ to $b \in \mathbb{Z}[X]$ places $h - pb \in (g)$, so $\rho^{-1}(p\mathcal{O}) = (p, g)$. The third isomorphism theorem yields $\mathcal{O}/p\mathcal{O} \cong \mathbb{Z}[X]/(p, g)$, and composing the two isomorphisms produces $\Phi$. $\blacksquare$

### Proof of Proposition 3

By the correspondence theorem and Lemma 2, prime ideals of $\mathcal{O}$ containing $p$ correspond (preserving inclusion, maximality, and residue rings) to prime ideals of $\mathbb{F}_p[X]$ containing $(\bar g)$. Since $\mathbb{F}_p[X]$ is a principal ideal domain and $\bar g$ is nonzero, these are the pairwise distinct maximal ideals $(\bar g_1), \dots, (\bar g_r)$.

Let $\chi \colon \mathcal{O} \twoheadrightarrow \mathbb{F}_p[X]/(\bar g)$ be reduction modulo $p\mathcal{O}$ followed by $\Phi$, so $\chi(h(\tau)) = \bar h \bmod (\bar g)$. Pulling back $(\bar g_i)/(\bar g)$ along $\chi$ yields a maximal ideal $\mathfrak{p}_i$ containing both $p$ and $g_i(\tau)$, hence $p\mathcal{O} + g_i(\tau)\mathcal{O} \subseteq \mathfrak{p}_i$. Conversely, if $h(\tau) \in \mathfrak{p}_i$, then $\bar h \equiv \bar k \bar g_i \pmod{\bar g}$ for some $\bar k$; lifting $\bar k$ and the quotient to $\mathbb{Z}[X]$ gives $h - k g_i - l g \in p\mathbb{Z}[X]$, and evaluating at $\tau$ places $h(\tau) \in p\mathcal{O} + g_i(\tau)\mathcal{O}$. Any two lifts of $\bar g_i$ differ by a multiple of $p$, so $\mathfrak{p}_i$ is independent of the lift. The third isomorphism theorem yields $\mathcal{O}/\mathfrak{p}_i \cong \mathbb{F}_p[X]/(\bar g_i)$, and $\deg \bar g = 2$ bounds $r \in \{1, 2\}$. $\blacksquare$

### Proof of Theorem 4

A monic quadratic $\bar g \in \mathbb{F}_p[X]$ either is irreducible, splits into two distinct linear factors, or is the square of a linear factor. Because both these polynomial shapes and the three cases of Definition 1 partition all possibilities, showing that each shape implies its matching ideal property proves all three equivalences.

If $\bar g$ is irreducible, then $(\bar g)$ is maximal in $\mathbb{F}_p[X]$, so Lemma 2 gives $\mathcal{O}/p\mathcal{O} \cong \mathbb{F}_{p^2}$; thus $p\mathcal{O}$ is maximal and is the unique prime above $p$ by Proposition 3.

If $\bar g = (X - \bar r)(X - \bar s)$ with $\bar r \neq \bar s$, the Chinese remainder theorem gives $\mathcal{O}/p\mathcal{O} \cong \mathbb{F}_p \times \mathbb{F}_p$. A product of two fields is reduced without being a domain, so $p\mathcal{O}$ is radical and not maximal, and Proposition 3 produces the two primes above $p$.

If $\bar g = (X - \bar A)^2$, comparing coefficients yields $2A \equiv d \pmod p$ and $g(A) \equiv 0 \pmod p$. Expanding $g(A + Y) = Y^2 + (2A - d)Y + g(A)$ at $Y = \tau - A$ gives
$$(\tau - A)^2 = (d - 2A)(\tau - A) - g(A) \in p\mathcal{O},$$
while $\tau - A \notin p\mathcal{O} = p\mathbb{Z} \oplus p\mathbb{Z}\tau$ because its $\tau$-coordinate is $1$. Thus $p\mathcal{O}$ is not radical. Substituting $X \mapsto X + \bar A$ identifies $\mathcal{O}/p\mathcal{O} \cong \mathbb{F}_p[Y]/(Y^2)$, and Proposition 3 gives the unique prime $\mathfrak{p} = p\mathcal{O} + (\tau - A)\mathcal{O}$, which strictly contains $p\mathcal{O}$ and satisfies $\mathfrak{p}^2 \subseteq p\mathcal{O}$ because $p^2$, $p(\tau - A)$, and $(\tau - A)^2$ all belong to $p\mathcal{O}$.

It remains to translate the factorization of $\bar g$ into congruences on $d$. For odd $p$, completing the square in $\mathbb{F}_p[X]$ gives $\bar g(X) = (X - \bar d/2)^2 - \bar d/4$, which is irreducible, split, or a square according as $\left(\frac{d}{p}\right) = -1, 1, 0$. For $p = 2$, set $q = \frac{d(d - 1)}{4} \in \mathbb{Z}$. If $4 \mid d$, then $\bar g = X^2 + \bar q = (X + \bar q)^2$ is a square in $\mathbb{F}_2[X]$. If $d \equiv 1 \pmod 4$, then $\bar g = X^2 + X + \bar q$ with $\bar q = \overline{(d - 1)/4}$: when $d \equiv 1 \pmod 8$ we have $\bar g = X(X + 1)$ (split), and when $d \equiv 5 \pmod 8$ we have $\bar g = X^2 + X + 1$ (irreducible). $\blacksquare$

### Proof of Lemma 5

If $p \mid f$, then $p^2 \mid d = Df^2$. For odd $p$, both $d$ and $\frac{d^2 - d}{4}$ vanish modulo $p$, so $\bar g_d = X^2$; for $p = 2$, we have $4 \mid d$ and $\bar g_d = (X + \bar q)^2$. In either case $p$ ramifies in $\mathcal{O}_d$, so it does not split.

Suppose $p \nmid f$, and put $c := \frac{Df(f - 1)}{2} \in \mathbb{Z}$. Expanding $g_d(fX + c)$ in $\mathbb{Z}[X]$ gives linear coefficient $f(2c - d) = -Df^2$ and constant term
$$c^2 - dc + \frac{d^2 - d}{4} = \frac{D^2 f^2 - D f^2}{4} = f^2 \cdot \frac{D^2 - D}{4},$$
so $g_d(fX + c) = f^2 g_D(X)$. Since $\bar f \in \mathbb{F}_p^\times$, the substitution $X \mapsto \bar f X + \bar c$ is an automorphism of $\mathbb{F}_p[X]$ carrying $\bar g_d$ to a unit multiple of $\bar g_D$. Hence $\bar g_d$ and $\bar g_D$ have the same factorization over $\mathbb{F}_p$, and Theorem 4 gives the same splitting type for $p$ in $\mathcal{O}_d$ and in $\mathcal{O}_K$. $\blacksquare$

### Proof of Proposition 6

By the proof of Lemma 5, $\bar g = (X - \bar A)^2$ with the stated choice of $A$ (noting $X + \bar q = X - \bar q$ in $\mathbb{F}_2[X]$). Proposition 3 therefore produces the unique prime $\mathfrak{p} = p\mathcal{O} + (\tau - A)\mathcal{O}$, with residue field $\mathcal{O}/\mathfrak{p} \cong \mathbb{F}_p[X]/(X - \bar A) \cong \mathbb{F}_p$ and index $p$.

As an additive group, $\mathfrak{p}$ is generated by $p$, $p\tau$, $\tau - A$, and $(\tau - A)\tau$. The identities $p\tau = p(\tau - A) + pA$ and $(\tau - A)\tau = (\tau - A)^2 + A(\tau - A) = (d - A)(\tau - A) - g(A)$ (with $p \mid g(A)$) express all four generators as $\mathbb{Z}$-linear combinations of $p$ and $\tau - A$. Since $(p, 0)$ and $(-A, 1)$ are linearly independent in the basis $(1, \tau)$, the sum $p\mathbb{Z} \oplus (\tau - A)\mathbb{Z}$ is direct. $\blacksquare$

## Remarks

**Failure of unique factorization at conductor primes.** When $p \mid f$, the Dedekind relation $p\mathcal{O} = \mathfrak{p}^2$ breaks down, leaving only $\mathfrak{p}^2 \subseteq p\mathcal{O} \subsetneq \mathfrak{p}$. For example, at $d = -27$ ($D = -3$, $f = 3$) and $p = 3$, the unique prime above $3$ is $\mathfrak{p} = (3, \tau) = 3\mathbb{Z} \oplus \tau\mathbb{Z}$; since $\tau^2 = -27\tau - 189 \in (9, 3\tau)$, we obtain $\mathfrak{p}^2 = 3\mathfrak{p}$ of index $27$, while $3\mathcal{O}$ has index $9$. In particular, $\mathfrak{p}$ is not invertible.

## Appendix: Lean correspondence

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Lemma 2 (quotient presentation $\Phi$) | `QuadraticOrder.quadraticOrderModP_equiv_polyModQuot` | `singular_moduli/QuadraticOrder/Prime/QuotientIso.lean` | **Proved** (no $p \neq 2$ or $d \equiv 0,1 \pmod 4$ hypotheses) |
| Reduction $\bar g$ and symbol bridges | `QuadraticOrder.polyMod`, `polyMod_eq`, `polyMod_monic`, `polyMod_natDegree`, `polyMod_discrim_eq`, `polyMod_exists_root_iff_isSquare_d`, `polyMod_no_root_iff_legendreSym_eq_neg_one`, `legendreSym_eq_zero_iff_dvd`, `polyMod_eq_X_sq_of_p_dvd_d`, `polyMod_exists_two_distinct_roots_of_legendreSym_eq_one`, `polyMod_irreducible_iff_legendreSym_eq_neg_one` | `singular_moduli/QuadraticOrder/Prime/PolyMod.lean` | **Proved** (symbol statements for odd $p$) |
| Proposition 3 (primes $\leftrightarrow$ irreducible factors) | Realized through `QuotientIso.lean` and trichotomy files | `Prime/*` | Implicit |
| Theorem 4, inert | `QuadraticOrder.prime_inert_iff` (via `span_p_isMaximal_iff_irreducible_polyMod`) | `singular_moduli/QuadraticOrder/Prime/Inert.lean` | **Proved** (odd $p$) |
| Theorem 4, ramified | `QuadraticOrder.prime_ramified_iff`, `tau_sq_mem_span_p_of_p_dvd_d`, `tau_not_mem_span_p`, `quadraticOrderModP_equiv_X_sq_quot` | `singular_moduli/QuadraticOrder/Prime/Ramified.lean`, `Prime/QuotientIso.lean` | **Proved** (odd $p$; lift $A = 0$) |
| Theorem 4, split | `QuadraticOrder.prime_split_iff` | `singular_moduli/QuadraticOrder/Prime/Split.lean` | **Proved** (odd $p$) |
| Theorem 4, $p = 2$ congruence form | Not formalized separately | (future) | Not formalized |
| Lemma 5 (split criterion) | Not formalized separately | (future) | Not formalized |
| Proposition 6 (unique prime above $p \mid f$) | `QuadraticOrder.existsUnique_isPrime_mem_of_dvd_conductor` | `singular_moduli/QuadraticOrder/Prime/ConductorPrime.lean` | **Proved** (including $p = 2$) |

Notes: The Lean formalization defines $\mathcal{O}_d := \mathbb{Z}[X]/(g)$ (`AdjoinRoot (poly d)`) for arbitrary $d \in \mathbb{Z}$ without requiring $d < 0$ or $d$ non-square, and `prime_inert_iff` / `prime_ramified_iff` / `prime_split_iff` assume $p \neq 2$ because Mathlib's `legendreSym` requires an odd prime.

## References

* C. Geiger, *Singular Moduli and the Ideal Class Group*, University of Washington, 2020: §3.2, Proposition 3.2.1 and Remark 3.2.3 (pp. 14–15).
* D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013: §7 (orders in imaginary quadratic fields).
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999: Proposition I.8.3 (Kummer–Dedekind factorization).
