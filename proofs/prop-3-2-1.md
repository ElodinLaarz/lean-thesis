# Proposition 3.2.1 and Remark 3.2.3: Primes of $\mathbb{Z}[\tau]$ above $p$

## Statement

Throughout, let $d$ be a non-square integer satisfying $d \equiv 0$ or $1 \pmod 4$, and factor $d = D f^2$ where $D$ is the fundamental discriminant of $K = \mathbb{Q}(\sqrt{d})$ and $f \geq 1$ is the conductor. Putting $\tau := (d + \sqrt d)/2$ with minimal polynomial
$$g(X) := X^2 - dX + \frac{d^2 - d}{4} \in \mathbb{Z}[X],$$
the order of discriminant $d$ is $\mathcal{O} = \mathcal{O}_d = \mathbb{Z}[\tau] = \mathbb{Z} \oplus \mathbb{Z}\tau \cong \mathbb{Z}[X]/(g)$, sitting inside the maximal order $\mathcal{O}_K = \mathcal{O}_D = \mathbb{Z}[\tau_D]$ as $\mathbb{Z} + f\mathcal{O}_K$. For a rational prime $p$, we write $\bar g \in \mathbb{F}_p[X]$ for the coefficientwise reduction of $g$ modulo $p$. (Nothing below requires $d$ to be negative.)

Because $\mathcal{O}$ fails to be a Dedekind domain whenever $f > 1$, a rational prime $p$ need not factor into prime ideals in $\mathcal{O}$, so we define splitting behavior through the quotient $\mathcal{O}/p\mathcal{O}$ instead.

> **Definition 1 (splitting type).** Let $p$ be a rational prime and $\mathcal{O} = \mathcal{O}_d$. We say that:
> * $p$ is **inert** in $\mathcal{O}$ if $p\mathcal{O}$ is a maximal ideal of $\mathcal{O}$;
> * $p$ is **split** in $\mathcal{O}$ if $p\mathcal{O}$ is a radical ideal of $\mathcal{O}$ but not maximal;
> * $p$ is **ramified** in $\mathcal{O}$ if $p\mathcal{O}$ is not a radical ideal of $\mathcal{O}$.
>
> Since every maximal ideal is radical, these three possibilities partition the rational primes.

> **Lemma 2 (quotient presentation).** For every rational prime $p$, there is a ring isomorphism
> $$\Phi \colon \mathcal{O}/p\mathcal{O} \;\xrightarrow{\;\sim\;}\; \mathbb{F}_p[X]/(\bar g),$$
> sending $\tau \bmod p\mathcal{O}$ to $X \bmod (\bar g)$ and each integer $n \bmod p\mathcal{O}$ to $\bar n \bmod (\bar g)$.

> **Proposition 3 (Proposition 3.2.1).** Let $p$ be a rational prime, and factor $\bar g = \prod_{i=1}^{r} \bar g_i^{\,e_i}$ into powers of pairwise distinct monic irreducible polynomials $\bar g_i \in \mathbb{F}_p[X]$. Choose any integer polynomial lift $g_i \in \mathbb{Z}[X]$ for each $\bar g_i$. Then the prime ideals of $\mathcal{O}$ containing $p$ are precisely
> $$\mathfrak{p}_i = p\mathcal{O} + g_i(\tau)\,\mathcal{O} \qquad (1 \leq i \leq r).$$
> These ideals are pairwise distinct, independent of the chosen lifts $g_i$, and all maximal, with residue fields $\mathcal{O}/\mathfrak{p}_i \cong \mathbb{F}_p[X]/(\bar g_i) \cong \mathbb{F}_{p^{\deg \bar g_i}}$. In particular, there are $r \in \{1, 2\}$ primes of $\mathcal{O}$ above $p$.

> **Theorem 4 (trichotomy).** Let $p$ be a rational prime. Exactly one of the following three cases holds, and within each case all listed descriptions are equivalent:
> 1. **(Inert)** $\bar g$ is irreducible in $\mathbb{F}_p[X]$ if and only if $p\mathcal{O}$ is maximal. Then $\mathcal{O}/p\mathcal{O} \cong \mathbb{F}_{p^2}$, and $p\mathcal{O}$ itself is the unique prime of $\mathcal{O}$ containing $p$.
> 2. **(Split)** $\bar g = (X - \bar r)(X - \bar s)$ with $\bar r \neq \bar s$ in $\mathbb{F}_p$ if and only if $p\mathcal{O}$ is radical but not maximal. Then $\mathcal{O}/p\mathcal{O} \cong \mathbb{F}_p \times \mathbb{F}_p$, and the primes above $p$ are $p\mathcal{O} + (\tau - r)\mathcal{O}$ and $p\mathcal{O} + (\tau - s)\mathcal{O}$ for integer lifts $r, s$.
> 3. **(Ramified)** $\bar g = (X - \bar A)^2$ for some $\bar A \in \mathbb{F}_p$ if and only if $p\mathcal{O}$ is not radical. Then $\mathcal{O}/p\mathcal{O} \cong \mathbb{F}_p[Y]/(Y^2)$ and $\mathfrak{p} = p\mathcal{O} + (\tau - A)\mathcal{O}$ is the unique prime above $p$ (for any integer lift $A$), satisfying $\mathfrak{p}^2 \subseteq p\mathcal{O} \subsetneq \mathfrak{p}$.
>
> Moreover, for odd $p$ the three cases correspond to $\left(\tfrac{d}{p}\right) = -1$, $1$, and $0$ (that is, $p \mid d$); for $p = 2$, they correspond to $d \equiv 5 \pmod 8$, $d \equiv 1 \pmod 8$, and $2 \mid d$ (equivalently $4 \mid d$).

> **Lemma 5 (split criterion; Remark 3.2.3).** For every rational prime $p$,
> $$p \text{ splits in } \mathcal{O}_d \iff p \text{ splits in } \mathcal{O}_K \text{ and } p \nmid f,$$
> where splitting in $\mathcal{O}_K = \mathcal{O}_D$ is taken in the sense of Definition 1 (which agrees with the usual factorization $p\mathcal{O}_K = \mathfrak{q}\mathfrak{q}'$, $\mathfrak{q} \neq \mathfrak{q}'$, by Theorem 4).

> **Corollary 6 (unique prime above a conductor prime).** Suppose $p \mid f$. Then $\bar g = (X - \bar A)^2$ is the square of a monic linear polynomial (one may take $A = 0$ for odd $p$, and $A = \tfrac{d^2 - d}{4}$ for $p = 2$), and there is a unique prime ideal of $\mathcal{O}$ containing $p$, namely
> $$\mathfrak{p} = p\mathcal{O} + (\tau - A)\mathcal{O} = p\mathbb{Z} \oplus (\tau - A)\mathbb{Z}, \qquad [\mathcal{O} : \mathfrak{p}] = p, \qquad \mathcal{O}/\mathfrak{p} \cong \mathbb{F}_p.$$

## Role in the development

Proposition 3 and Theorem 4 serve as the Kummer–Dedekind analogue for the monogenic order $\mathbb{Z}[\tau]$, classifying the primes above $p$ even when $p \mid f$. Corollary 6 makes explicit the standing hypothesis of §§3.2–3.3 of the thesis: every localization and normal-form argument there speaks of "the" prime $\mathfrak{p}$ above $p \mid f$, whose uniqueness fails at split primes. Lemma 5 supplies the proof of Remark 3.2.3 of the thesis, linking splitting in $\mathcal{O}_d$ to splitting in $\mathcal{O}_K$.

## Proof

### Proof of Lemma 2

Identify $\mathcal{O}$ with $\mathbb{Z}[X]/(g)$, and let $\pi \colon \mathbb{Z}[X] \twoheadrightarrow \mathbb{F}_p[X]$ be coefficientwise reduction modulo $p$, whose kernel is $p\mathbb{Z}[X]$. Composing $\pi$ with the quotient by $(\bar g)$ gives a surjective ring homomorphism $\mathbb{Z}[X] \twoheadrightarrow \mathbb{F}_p[X]/(\bar g)$ whose kernel is $\pi^{-1}((\bar g)) = p\mathbb{Z}[X] + g\mathbb{Z}[X]$; indeed, if $\pi(h) = \bar g\,\bar k$, picking any lift $k \in \mathbb{Z}[X]$ of $\bar k$ gives $\pi(h - gk) = 0$, so $h - gk \in p\mathbb{Z}[X]$. By the first isomorphism theorem, $\mathbb{Z}[X]/(p, g) \cong \mathbb{F}_p[X]/(\bar g)$.

On the other hand, under the projection $\rho \colon \mathbb{Z}[X] \twoheadrightarrow \mathbb{Z}[X]/(g) = \mathcal{O}$, the preimage of $p\mathcal{O}$ consists of those $h$ satisfying $h(\tau) = p\beta$ for some $\beta \in \mathcal{O}$; lifting $\beta$ to $b \in \mathbb{Z}[X]$ puts $h - pb$ in $\ker\rho = (g)$, so $\rho^{-1}(p\mathcal{O}) = (p) + (g)$. The third isomorphism theorem yields $\mathcal{O}/p\mathcal{O} \cong \mathbb{Z}[X]/(p, g)$, and composing the two isomorphisms produces $\Phi$ with the claimed images on constants and $\tau$. (Primality of $p$ is not needed here.) $\blacksquare$

### Proof of Proposition 3

A prime ideal of $\mathcal{O}$ contains $p$ if and only if it contains $p\mathcal{O}$. By the correspondence theorem for quotients together with Lemma 2, prime ideals of $\mathcal{O}$ containing $p$ correspond, preserving inclusions, maximality, and residue rings, to prime ideals of $\mathbb{F}_p[X]$ containing $\bar g$. Because $\mathbb{F}_p[X]$ is a principal ideal domain and $\bar g$ is nonzero and monic, the primes containing $\bar g$ are precisely the pairwise distinct maximal ideals $(\bar g_1), \dots, (\bar g_r)$.

To recover the explicit generators in $\mathcal{O}$, let $\chi \colon \mathcal{O} \twoheadrightarrow \mathbb{F}_p[X]/(\bar g)$ be reduction modulo $p\mathcal{O}$ followed by $\Phi$, so $\chi(h(\tau)) = \bar h \bmod (\bar g)$. Pulling back $(\bar g_i)/(\bar g)$ under $\chi$ produces a maximal ideal $\mathfrak{p}_i$ containing both $p$ and $g_i(\tau)$, hence containing $p\mathcal{O} + g_i(\tau)\mathcal{O}$. Conversely, if $h(\tau) \in \mathfrak{p}_i$, then $\bar h \equiv \bar k\,\bar g_i \pmod{\bar g}$ for some $\bar k$, and lifting $\bar k$ and the quotient to $\mathbb{Z}[X]$ gives $h - k g_i - l g \in p\mathbb{Z}[X]$; evaluating at $\tau$ places $h(\tau)$ inside $p\mathcal{O} + g_i(\tau)\mathcal{O}$. Any two lifts of $\bar g_i$ differ by an element of $p\mathbb{Z}[X]$, so $\mathfrak{p}_i$ is independent of the choice of lift. The third isomorphism theorem gives $\mathcal{O}/\mathfrak{p}_i \cong \mathbb{F}_p[X]/(\bar g_i)$, and since $\deg \bar g = 2$, $\bar g$ has either $1$ or $2$ distinct monic irreducible factors. $\blacksquare$

### Proof of Theorem 4

Over the field $\mathbb{F}_p$, a monic quadratic polynomial $\bar g$ either has no root (and is therefore irreducible) or splits into two monic linear factors, distinct or equal. Both these three polynomial shapes and the three ideal properties of Definition 1 partition all possibilities, so showing that each polynomial shape implies the corresponding ideal property suffices to prove all three equivalences.

If $\bar g$ is irreducible, $(\bar g)$ is maximal in $\mathbb{F}_p[X]$, so $\mathcal{O}/p\mathcal{O} \cong \mathbb{F}_p[X]/(\bar g) \cong \mathbb{F}_{p^2}$ by Lemma 2. Thus $p\mathcal{O}$ is maximal, and Proposition 3 with $g_1 = g$ shows it is the unique prime above $p$.

If $\bar g = (X - \bar r)(X - \bar s)$ with $\bar r \neq \bar s$, the two linear factors generate comaximal ideals in $\mathbb{F}_p[X]$, so the Chinese remainder theorem gives $\mathcal{O}/p\mathcal{O} \cong \mathbb{F}_p \times \mathbb{F}_p$. Since a product of fields is reduced (so $p\mathcal{O}$ is radical) yet not an integral domain (so $p\mathcal{O}$ is not maximal), $p$ splits, and Proposition 3 applied to the lifts $X - r$ and $X - s$ yields the two primes above $p$.

If $\bar g = (X - \bar A)^2$, comparing coefficients gives $2A \equiv d \pmod p$ and $g(A) \equiv 0 \pmod p$. Substituting $Y = \tau - A$ into the polynomial identity $g(A + Y) = Y^2 + (2A - d)Y + g(A)$ and using $g(\tau) = 0$ yields
$$(\tau - A)^2 = (d - 2A)(\tau - A) - g(A) \in p\mathcal{O},$$
whereas $\tau - A \notin p\mathcal{O} = p\mathbb{Z} \oplus p\mathbb{Z}\tau$ since its $\tau$-coordinate is $1$. Hence $p\mathcal{O}$ is not radical. Translating $X \mapsto X + \bar A$ identifies $\mathcal{O}/p\mathcal{O}$ with $\mathbb{F}_p[Y]/(Y^2)$, and Proposition 3 (with lift $X - A$) gives the unique prime $\mathfrak{p} = p\mathcal{O} + (\tau - A)\mathcal{O}$, which strictly contains $p\mathcal{O}$ and satisfies $\mathfrak{p}^2 \subseteq p\mathcal{O}$ because $p^2$, $p(\tau - A)$, and $(\tau - A)^2$ all belong to $p\mathcal{O}$.

It remains to match these three shapes with congruences on $d$. When $p$ is odd, $4$ is invertible modulo $p$, so completing the square gives $\bar g = (X - \bar d/2)^2 - \bar d/4$ in $\mathbb{F}_p[X]$ (equivalently, $\operatorname{disc}(\bar g) = \bar d^2 - 4\overline{(d^2 - d)/4} = \bar d$). The shift $X \mapsto X + \bar d/2$ turns $\bar g$ into $Y^2 - \bar d/4$, which is irreducible, splits into distinct linear factors, or is a square according as $\bar d$ is a nonsquare, a nonzero square, or $0$ modulo $p$, i.e., according as $\left(\tfrac{d}{p}\right) = -1, 1, 0$. When $p = 2$, write $q = \tfrac{d(d-1)}{4} \in \mathbb{Z}$. If $d \equiv 0 \pmod 4$, then $\bar d = 0$ in $\mathbb{F}_2$ and $\bar g = X^2 + \bar q = (X + \bar q)^2$ is a square. If $d \equiv 1 \pmod 4$, then $\bar d = 1$ and $\bar q = \overline{(d-1)/4}$: for $d \equiv 1 \pmod 8$ we have $\bar q = 0$ and $\bar g = X(X + 1)$ (split), while for $d \equiv 5 \pmod 8$ we have $\bar q = 1$ and $\bar g = X^2 + X + 1$ has no root in $\mathbb{F}_2$ (inert). $\blacksquare$

### Proof of Lemma 5

First suppose $p \mid f$. Since $d = Df^2$, we have $p^2 \mid d$. If $p$ is odd, then $p \mid d$ and $4 \cdot \tfrac{d^2 - d}{4} = d(d - 1) \equiv 0 \pmod p$ force $\bar g_d = X^2$; if $p = 2$, then $4 \mid d$ and the previous proof already gave $\bar g_d = (X + \bar q)^2$. In either case $p$ is ramified in $\mathcal{O}_d$, and therefore cannot split.

Suppose instead that $p \nmid f$. For odd $p$ one could simply compute $\left(\tfrac{d}{p}\right) = \left(\tfrac{D}{p}\right)\left(\tfrac{f}{p}\right)^2 = \left(\tfrac{D}{p}\right)$, but a polynomial substitution handles $p = 2$ simultaneously. Set $c := \tfrac{d - Df}{2} = \tfrac{Df(f-1)}{2} \in \mathbb{Z}$. Expanding $g_d(fX + c)$ in $\mathbb{Z}[X]$ gives the linear coefficient $f(2c - d) = -Df^2$ and constant term
$$c^2 - dc + \frac{d^2 - d}{4} = \frac{(d - Df)^2 - 2d(d - Df) + d^2 - d}{4} = \frac{D^2 f^2 - D f^2}{4} = f^2 \cdot \frac{D^2 - D}{4},$$
whence $g_d(fX + c) = f^2\,g_D(X)$. Reducing modulo $p$, since $\bar f \in \mathbb{F}_p^\times$, the substitution $X \mapsto \bar f X + \bar c$ is an $\mathbb{F}_p$-algebra automorphism of $\mathbb{F}_p[X]$ carrying $\bar g_d$ to a unit multiple of $\bar g_D$. Thus $\bar g_d$ and $\bar g_D$ have the same factorization shape over $\mathbb{F}_p$, and Theorem 4 ensures that $p$ has the same splitting type in $\mathcal{O}_d$ as in $\mathcal{O}_K$. $\blacksquare$

### Proof of Corollary 6

By the first part of Lemma 5, $\bar g = (X - \bar A)^2$ with $A = 0$ for odd $p$ and $A = q = \tfrac{d^2 - d}{4}$ for $p = 2$ (over $\mathbb{F}_2$, $X + \bar q = X - \bar q$). Proposition 3 therefore yields a single prime ideal above $p$, namely $\mathfrak{p} = p\mathcal{O} + (\tau - A)\mathcal{O}$, with $\mathcal{O}/\mathfrak{p} \cong \mathbb{F}_p[X]/(X - \bar A) \cong \mathbb{F}_p$ and $[\mathcal{O} : \mathfrak{p}] = p$.

As an additive group, $\mathfrak{p}$ is generated by $p$, $p\tau$, $\tau - A$, and $(\tau - A)\tau$. Using $p\tau = p(\tau - A) + pA$ and $(\tau - A)\tau = (\tau - A)^2 + A(\tau - A) = (d - A)(\tau - A) - g(A)$ (from case 3 of Theorem 4, where $p \mid g(A)$) puts all four generators into $p\mathbb{Z} + (\tau - A)\mathbb{Z}$. Because $p$ and $\tau - A$ have coordinates $(p, 0)$ and $(-A, 1)$ in the basis $\{1, \tau\}$, the sum is direct. $\blacksquare$

## Remarks

1. **Comparison with the thesis.** In Proposition 3.2.1, the thesis writes a candidate prime above $p$ as $\mathfrak{p} = (p) + I$ and passes to $\bigl(\mathbb{Z}/p[x]/(\prod \bar g_i)\bigr)/\bar I$, arguing that for this quotient to be an integral domain $\bar I$ must contain $(\bar g_i)$ for some $i$. Routing the argument through the single isomorphism $\Phi$ of Lemma 2 makes explicit the distinctness of the $\mathfrak{p}_i$, independence of the lifts $g_i$ (dropped multiplicities: $\bar g = (X - \bar A)^2$ gives one prime, not two), and maximality of every prime above $p$. Also, Remark 3.2.3 is stated without proof in the thesis, though Corollary 6 depends on it; Lemma 5 supplies that proof.
2. **Ramification at a conductor prime.** In $\mathcal{O}_K$, a ramified prime satisfies $p\mathcal{O}_K = \mathfrak{p}^2$. When $p \mid f$, only $\mathfrak{p}^2 \subseteq p\mathcal{O} \subsetneq \mathfrak{p}$ holds. For example, take $d = -27$ ($D = -3$, $f = 3$) and $p = 3$; then $\mathfrak{p} = (3, \tau) = 3\mathbb{Z} \oplus \tau\mathbb{Z}$ and $\tau^2 = -27\tau - 189 \in (9, 3\tau)$, so $\mathfrak{p}^2 = 3\mathfrak{p}$ has index $27$ while $3\mathcal{O}$ has index $9$. In particular, $\mathfrak{p}$ is not invertible, which is why counting ideals in $\mathcal{O}_d$ cannot proceed by unique factorization into primes.
3. **$p = 2$ and the Kronecker symbol.** With the Kronecker symbol $\left(\tfrac{d}{2}\right)$ ($0$ if $2 \mid d$, $1$ if $d \equiv \pm 1 \bmod 8$, $-1$ if $d \equiv \pm 3 \bmod 8$), the symbol criterion in Theorem 4 becomes uniform across all primes $p$.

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
| Corollary 6 (unique prime above $p \mid f$) | `QuadraticOrder.existsUnique_isPrime_mem_of_dvd_conductor` | `singular_moduli/QuadraticOrder/Prime/ConductorPrime.lean` | **Proved** (including $p = 2$) |

Notes: The Lean formalization defines $\mathcal{O}_d := \mathbb{Z}[X]/(g)$ (`AdjoinRoot (poly d)`) for arbitrary $d \in \mathbb{Z}$ without requiring $d < 0$ or $d$ non-square, and `prime_inert_iff` / `prime_ramified_iff` / `prime_split_iff` assume $p \neq 2$ because Mathlib's `legendreSym` requires an odd prime.

## References

* C. Geiger, *Singular Moduli and the Ideal Class Group*, University of Washington, 2020: §3.2, Proposition 3.2.1 and Remark 3.2.3 (pp. 14–15).
* D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013: §7 (orders in imaginary quadratic fields).
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999: Proposition I.8.3 (Kummer–Dedekind factorization).
