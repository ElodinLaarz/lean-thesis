# Ideal index, finiteness, coprime factorization, and primary ideals

## Statement

We work with an imaginary quadratic order $\mathcal{O} = \mathcal{O}_d = \mathbb{Z}[\tau]$ of discriminant $d = Df^2$ and defining polynomial $g(x) = x^2 - dx + \frac{d^2 - d}{4}$, following the conventions of [notation.md](notation.md).

> **Definition (Ideal index).** For an ideal $\mathfrak{a} \subseteq \mathcal{O}$, the *index* (or *norm*) of $\mathfrak{a}$ is
> $$[\mathcal{O} : \mathfrak{a}] := \#\bigl(\mathcal{O}/\mathfrak{a}\bigr) \in \mathbb{Z}_{\ge 0},$$
> defined as the cardinality of the additive quotient group when finite and $0$ when infinite.

> **Lemma 1 (Basic properties of the index).** Let $\mathfrak{a} \subseteq \mathcal{O}$ be an ideal.
> 1. For every integer $c \ge 1$, $[\mathcal{O} : c\mathcal{O}] = c^2$.
> 2. If $\mathfrak{a} \neq 0$, then $[\mathcal{O} : \mathfrak{a}] \ge 1$, so the quotient $\mathcal{O}/\mathfrak{a}$ is finite.
> 3. If $[\mathcal{O} : \mathfrak{a}] = n \ge 1$, then $n \in \mathfrak{a}$ and hence $n\mathcal{O} \subseteq \mathfrak{a}$.
> 4. $[\mathcal{O} : \mathfrak{a}] = 1$ if and only if $\mathfrak{a} = \mathcal{O}$.

> **Lemma 2 (Finiteness of ideals of a given index).** For every integer $n \ge 1$, the set
> $$\{\mathfrak{a} \subseteq \mathcal{O} \text{ ideal} : [\mathcal{O} : \mathfrak{a}] = n\}$$
> is finite.

> **Proposition 3 (Comaximal multiplicativity of the index).** Let $I, J \subseteq \mathcal{O}$ be ideals satisfying $I + J = \mathcal{O}$. Then
> $$[\mathcal{O} : IJ] = [\mathcal{O} : I]\,[\mathcal{O} : J].$$

> **Lemma 4 (Comaximal families).** Let $I_1, \dots, I_k \subseteq \mathcal{O}$ be pairwise comaximal ideals ($I_i + I_j = \mathcal{O}$ for $i \neq j$). Then:
> 1. $I_1 \cdots I_k = I_1 \cap \dots \cap I_k$;
> 2. the natural map $\mathcal{O}/(I_1 \cdots I_k) \to \prod_{j=1}^{k} \mathcal{O}/I_j$ is a ring isomorphism;
> 3. $[\mathcal{O} : I_1 \cdots I_k] = \prod_{j=1}^{k} [\mathcal{O} : I_j]$.

> **Theorem 5 (Prime-power factorization of the ideal count).** Let $n \ge 1$ and write $m_p := v_p(n)$ for each prime $p \mid n$. The map
> $$\mathfrak{a} \longmapsto \bigl(\mathfrak{a} + p^{m_p}\mathcal{O}\bigr)_{p \mid n}$$
> is a bijection
> $$\{\mathfrak{a} \subseteq \mathcal{O} : [\mathcal{O} : \mathfrak{a}] = n\} \xrightarrow{\sim} \prod_{p \mid n} \{\mathfrak{b} \subseteq \mathcal{O} : [\mathcal{O} : \mathfrak{b}] = p^{m_p}\},$$
> with inverse $(\mathfrak{b}_p)_p \mapsto \prod_p \mathfrak{b}_p = \bigcap_p \mathfrak{b}_p$. Consequently,
> $$r_d(n) = \prod_{p \mid n} r_d\bigl(p^{v_p(n)}\bigr),$$
> and $r_d(n_1 n_2) = r_d(n_1)\,r_d(n_2)$ whenever $\gcd(n_1, n_2) = 1$.

> **Proposition 6 (Two-factor coprime splitting).** Let $m, n \ge 1$ be coprime integers. For an ideal $\mathfrak{a} \subseteq \mathcal{O}$ of index $mn$, put $\mathfrak{a}_1 := \mathfrak{a} + m\mathcal{O}$ and $\mathfrak{a}_2 := \mathfrak{a} + n\mathcal{O}$. Then:
> - **(a)** $\mathfrak{a}_1\mathfrak{a}_2 = \mathfrak{a}$;
> - **(b)** $[\mathcal{O} : \mathfrak{a}_1] = m$ and $[\mathcal{O} : \mathfrak{a}_2] = n$;
> - **(c)** if $\mathfrak{b}_1, \mathfrak{b}_2$ are ideals of indices $m$ and $n$, then $[\mathcal{O} : \mathfrak{b}_1\mathfrak{b}_2] = mn$, $\mathfrak{b}_1\mathfrak{b}_2 + m\mathcal{O} = \mathfrak{b}_1$, and $\mathfrak{b}_1\mathfrak{b}_2 + n\mathcal{O} = \mathfrak{b}_2$.
>
> Hence $\mathfrak{a} \mapsto (\mathfrak{a}_1, \mathfrak{a}_2)$ is a bijection from ideals of index $mn$ to pairs of ideals of indices $m$ and $n$, with inverse $(\mathfrak{b}_1, \mathfrak{b}_2) \mapsto \mathfrak{b}_1\mathfrak{b}_2$. This holds in $\mathcal{O}_d$ for every integer $d$.

> **Lemma 7 ($p$-power index implies $\mathfrak{P}$-primary at conductor primes).** Suppose $p \mid f$. Then $g(x) \equiv (x - A)^2 \pmod p$ for some integer $A$, and $\mathcal{O}$ has a unique prime ideal containing $p$, namely the maximal ideal $\mathfrak{P} := p\mathcal{O} + (\tau - A)\mathcal{O}$ of index $p$. Moreover, every ideal $\mathfrak{a} \subseteq \mathcal{O}$ with $[\mathcal{O} : \mathfrak{a}] = p^m$ ($m \ge 1$) is $\mathfrak{P}$-primary: $\mathfrak{a}$ is proper, $\sqrt{\mathfrak{a}} = \mathfrak{P}$, and $xy \in \mathfrak{a}$ implies $x \in \mathfrak{a}$ or $y \in \mathfrak{P}$.

## Role in the development

Suppose an ideal $\mathfrak a$ has index $12$. The group $\mathcal O/\mathfrak a$ splits into a part of order $4$ and a part of order $3$. To keep just the part of order $4$, we can quotient out the image of multiplication by $4$. Indeed, multiplication by $4$ kills the first part and acts as the identity on the second. Back in $\mathcal O$, the ideal we want is therefore $\mathfrak a+4\mathcal O$.

Theorem 5 gives this construction for every index, and Proposition 6 gives the two-factor version used to [test invertibility](infra-invertibility.md). This lets us [multiply the counts](infra-glue.md) without factoring an ideal into prime ideals. When $p$ divides the conductor there is just one prime $\mathfrak P$ above $p$, so the [normal form](lem-3-2-4.md) for index $p^m$ with $m>0$ counts precisely the $\mathfrak P$-primary ideals of that index.

## Proof

### Proof of Lemma 1

In the $\mathbb{Z}$-basis $(1, \tau)$ of $\mathcal{O}$, the quotient $\mathcal{O}/c\mathcal{O}$ is isomorphic to $(\mathbb{Z}/c\mathbb{Z})^2$ of order $c^2$, proving (1). For (2), pick a nonzero $\alpha \in \mathfrak{a}$. Since $\mathfrak{a}$ is an ideal and $\bar\alpha \in \mathcal{O}$, the integer $c := N(\alpha) = \alpha\bar\alpha$ lies in $\mathfrak{a}$, and $c > 0$ because the norm form has discriminant $d < 0$. Hence $c\mathcal{O} \subseteq \mathfrak{a}$, so $\mathcal{O}/\mathfrak{a}$ is a quotient of the finite group $\mathcal{O}/c\mathcal{O}$. For (3), Lagrange's theorem in the finite additive group $\mathcal{O}/\mathfrak{a}$ of order $n$ forces $n \cdot 1 \equiv 0 \pmod{\mathfrak{a}}$, giving $n \in \mathfrak{a}$ and $n\mathcal{O} \subseteq \mathfrak{a}$. Statement (4) holds because an additive subgroup has index $1$ if and only if it equals the whole group. $\blacksquare$

### Proof of Lemma 2

Every ideal $\mathfrak{a}$ of index $n$ contains $n\mathcal{O}$ by Lemma 1(3), so $\mathfrak{a}$ is uniquely determined by its image $\mathfrak{a}/n\mathcal{O}$ inside $\mathcal{O}/n\mathcal{O}$. By Lemma 1(1), this quotient has size $n^2$, leaving at most $2^{n^2}$ subsets. $\blacksquare$

### Proof of Proposition 3

The inclusion $IJ \subseteq I \cap J$ holds for any two ideals. Conversely, comaximality gives
$$I \cap J = (I \cap J)(I + J) = (I \cap J)I + (I \cap J)J \subseteq JI + IJ = IJ,$$
so $IJ = I \cap J$.

Consider the ring homomorphism $\varphi \colon \mathcal{O} \to \mathcal{O}/I \times \mathcal{O}/J$ sending $x \mapsto (x \bmod I, x \bmod J)$, whose kernel is $I \cap J$. Writing $1 = e + h$ with $e \in I$ and $h \in J$, for any $a, b \in \mathcal{O}$ the element $x := ah + be$ satisfies $x \equiv a(1 - e) \equiv a \pmod I$ and $x \equiv b(1 - h) \equiv b \pmod J$, so $\varphi$ is surjective. Thus $\mathcal{O}/(I \cap J) \cong \mathcal{O}/I \times \mathcal{O}/J$. Taking cardinalities yields $[\mathcal{O} : IJ] = [\mathcal{O} : I \cap J] = [\mathcal{O} : I]\,[\mathcal{O} : J]$ (including when either quotient is infinite, since both quotients are nonempty and infinite index is recorded as $0$). This argument holds in any commutative ring. $\blacksquare$

### Proof of Lemma 4

Whenever $I + J_1 = \mathcal{O}$ and $I + J_2 = \mathcal{O}$, expanding
$$\mathcal{O} = (I + J_1)(I + J_2) = I^2 + IJ_2 + J_1 I + J_1 J_2 \subseteq I + J_1 J_2$$
shows that $I$ is comaximal with $J_1 J_2$. Induct on $k$, the case $k = 1$ holding identically. Put $P := I_1 \cdots I_{k-1}$; iterating the observation above gives $I_k + P = \mathcal{O}$. Applying the proof of Proposition 3 to $(P, I_k)$ together with the inductive hypothesis establishes (1) and (2), and taking cardinalities yields (3). $\blacksquare$

### Proof of Theorem 5

Write $P(n)$ for the set of primes dividing $n$, so $n = \prod_{p \in P(n)} p^{m_p}$ with each $m_p \ge 1$. For $n = 1$, both sides are singletons ($\{\mathcal{O}\}$ by Lemma 1(4) and the empty product). Assume $n > 1$.

Let $\pi\colon\mathcal O\to M=\mathcal O/\mathfrak a$ be the quotient map. For $p\mid n$, let $M_p$ consist of the elements killed by some power of $p$. Each has order dividing $p^{m_p}$ by Lagrange's theorem. We claim that $M$ is the direct sum of these subgroups.

Put $n'_p=n/p^{m_p}$. No prime divides all the $n'_p$, so we can write $1=\sum_p c_p n'_p$ with $c_p\in\mathbb Z$. Thus $x=\sum_p c_p(n'_p x)$ for every $x\in M$. Each term belongs to $M_p$ because $p^{m_p}n'_p x=nx=0$. Moreover, $n'_p$ kills every $M_q$ with $q\ne p$. An element of $M_p\cap\sum_{q\ne p}M_q$ is therefore killed by the coprime integers $p^{m_p}$ and $n'_p$, so it is zero. This proves the claim.

By Cauchy's theorem the order of $M_p$ is a power of $p$. Comparing orders in the direct sum gives $\#M_p=p^{m_p}$. Now multiplication by $p^{m_p}$ kills $M_p$ and is invertible on every other summand, since $p^{m_p}$ is prime to $q^{m_q}$. Hence $p^{m_p}M=\bigoplus_{q\ne p}M_q$ and $M/p^{m_p}M\cong M_p$.

Set $\mathfrak{a}_p := \mathfrak{a} + p^{m_p}\mathcal{O}$ for $p \in P(n)$. Its image in $M$ is $p^{m_p} M$, so $\mathcal{O}/\mathfrak{a}_p \cong M/p^{m_p} M \cong M_p$ has cardinality $p^{m_p}$. For distinct primes $p, q \in P(n)$, Bézout's identity for $p^{m_p}$ and $q^{m_q}$ places $1 \in \mathfrak{a}_p + \mathfrak{a}_q$, so the ideals $\mathfrak{a}_p$ are pairwise comaximal. Since $\mathfrak{a}_p = \pi^{-1}\bigl(\bigoplus_{q \neq p} M_q\bigr)$, their intersection is $\pi^{-1}(0) = \mathfrak{a}$, and Lemma 4(1) gives $\prod_p \mathfrak{a}_p = \mathfrak{a}$. Thus the forward map is well defined and injective.

Conversely, let $(\mathfrak{b}_p)_{p \in P(n)}$ satisfy $[\mathcal{O} : \mathfrak{b}_p] = p^{m_p}$. By Lemma 1(3), $p^{m_p} \in \mathfrak{b}_p$, so the ideals $\mathfrak{b}_p$ are pairwise comaximal. Put $\mathfrak{a} := \bigcap_p \mathfrak{b}_p = \prod_p \mathfrak{b}_p$. Lemma 4 gives $[\mathcal{O} : \mathfrak{a}] = \prod_p p^{m_p} = n$ and a ring isomorphism $\psi \colon \mathcal{O}/\mathfrak{a} \xrightarrow{\sim} \prod_q \mathcal{O}/\mathfrak{b}_q$.

To recover the original factors, look at one coordinate at a time. Under $\psi$, the subgroup $\mathfrak{b}_p/\mathfrak{a}$ maps onto $H_p := 0 \times \prod_{q \neq p} \mathcal{O}/\mathfrak{b}_q$. On the other hand, multiplication by $p^{m_p}$ vanishes on $\mathcal{O}/\mathfrak{b}_p$ and is bijective on each $\mathcal{O}/\mathfrak{b}_q$ ($q \neq p$), so $\psi\bigl(p^{m_p}(\mathcal{O}/\mathfrak{a})\bigr) = H_p$ as well. Pulling back along $\mathcal{O} \to \mathcal{O}/\mathfrak{a}$ yields $\mathfrak{a} + p^{m_p}\mathcal{O} = \mathfrak{b}_p$.

Both sides of the bijection are finite by Lemma 2, so taking cardinalities gives the product formula for $r_d(n)$. Grouping prime divisors yields multiplicativity for coprime $n_1, n_2$. The entire proof holds in any commutative ring. $\blacksquare$

### Proof of Proposition 6

Choose integers $u, v$ with $um + vn = 1$, so $m\mathcal{O} + n\mathcal{O} = \mathcal{O}$.

For (a), expanding gives $\mathfrak{a}_1\mathfrak{a}_2 \subseteq \mathfrak{a}^2 + n\mathfrak{a} + m\mathfrak{a} + mn\mathcal{O} \subseteq \mathfrak{a}$ since $mn \in \mathfrak{a}$ by Lemma 1(3). Conversely, $\mathfrak{a}_1 + \mathfrak{a}_2 \supseteq m\mathcal{O} + n\mathcal{O} = \mathcal{O}$, so $\mathfrak{a}_1\mathfrak{a}_2 = \mathfrak{a}_1 \cap \mathfrak{a}_2 \supseteq \mathfrak{a}$ by the proof of Proposition 3.

For (b), part (a) and Proposition 3 give $[\mathcal{O} : \mathfrak{a}_1][\mathcal{O} : \mathfrak{a}_2] = mn$. Since $m\mathcal{O} \subseteq \mathfrak{a}_1$, the index $[\mathcal{O} : \mathfrak{a}_1]$ divides $[\mathcal{O} : m\mathcal{O}] = m^2$ (which holds for every integer $d$ because $(1, \tau)$ is a $\mathbb{Z}$-basis of $\mathcal{O}_d$), so it is coprime to $n$ and therefore divides $m$. Symmetrically $[\mathcal{O} : \mathfrak{a}_2]$ divides $n$. Since their product is $mn$, we must have $[\mathcal{O} : \mathfrak{a}_1] = m$ and $[\mathcal{O} : \mathfrak{a}_2] = n$.

For (c), Lemma 1(3) gives $m \in \mathfrak{b}_1$ and $n \in \mathfrak{b}_2$, so $\mathfrak{b}_1 + \mathfrak{b}_2 = \mathcal{O}$ and $[\mathcal{O} : \mathfrak{b}_1\mathfrak{b}_2] = mn$ by Proposition 3. Since $m \in \mathfrak{b}_1$, we have $\mathfrak{b}_1\mathfrak{b}_2 + m\mathcal{O} \subseteq \mathfrak{b}_1$; conversely, $\mathfrak{b}_2 + m\mathcal{O} = \mathcal{O}$ implies
$$\mathfrak{b}_1 = \mathfrak{b}_1(\mathfrak{b}_2 + m\mathcal{O}) = \mathfrak{b}_1\mathfrak{b}_2 + m\mathfrak{b}_1 \subseteq \mathfrak{b}_1\mathfrak{b}_2 + m\mathcal{O}.$$
The equality for $\mathfrak{b}_2$ is symmetric, showing that the two maps are mutual inverses. $\blacksquare$

### Proof of Lemma 7

First we show that $g \bmod p$ is the square of a linear polynomial. Since $p \mid f$ and $d = Df^2$, we have $p^2 \mid d$. If $p$ is odd, completing the square in $\mathbb{F}_p[x]$ gives
$$g(x) = (x - d \cdot 2^{-1})^2 - d \cdot 4^{-1} \equiv (x - d \cdot 2^{-1})^2 \pmod p,$$
and we lift $d \cdot 2^{-1} \bmod p$ to an integer $A$. If $p = 2$, then $4 \mid d$, so in $\mathbb{F}_2[x]$ we have $g(x) \equiv x^2 + c = (x + c)^2 \pmod 2$ with $c := \frac{d^2 - d}{4} \bmod 2$ (as $c^2 = c$ in $\mathbb{F}_2$), and we take $A := c$. In either case, $x - A$ is the unique monic irreducible factor of $g \bmod p$.

By the classification of primes above $p$ ([prop-3-2-1.md](prop-3-2-1.md)), the primes of $\mathcal{O} = \mathbb{Z}[x]/(g)$ containing $p$ correspond to the monic irreducible factors of $g \bmod p$, leaving the unique prime $\mathfrak{P} = p\mathcal{O} + (\tau - A)\mathcal{O}$. Its residue ring is
$$\mathcal{O}/\mathfrak{P} \cong \mathbb{F}_p[x]/(g \bmod p,\, x - A) = \mathbb{F}_p[x]/(x - A) \cong \mathbb{F}_p,$$
so $\mathfrak{P}$ is maximal of index $p$.

Now let $[\mathcal{O} : \mathfrak{a}] = p^m$ with $m \ge 1$. Then $\mathfrak{a}$ is proper and contains $p^m$ by Lemma 1(3). Any prime ideal $\mathfrak{q} \supseteq \mathfrak{a}$ contains $p^m$, hence $p$, and therefore equals $\mathfrak{P}$. Since $\mathcal{O}$ is Noetherian and $\mathfrak{a}$ is proper, at least one prime contains $\mathfrak{a}$, so $\sqrt{\mathfrak{a}} = \mathfrak{P}$. Passing to the quotient $R := \mathcal{O}/\mathfrak{a}$, the nilradical $\mathfrak{P}/\mathfrak{a}$ is maximal, hence is the unique maximal ideal of $R$. If $xy \in \mathfrak{a}$ and $y \notin \mathfrak{P}$, then $\bar y$ is a unit of $R$, so $\bar x \bar y = 0$ forces $\bar x = 0$, that is, $x \in \mathfrak{a}$. Thus $\mathfrak{a}$ is $\mathfrak{P}$-primary. $\blacksquare$

## Remarks

1. **Failure of multiplicativity without comaximality.** In a non-maximal order, ideal index fails to be multiplicative on non-invertible ideals. Take $d = -12$ ($D = -3$, $f = 2$), where $\mathcal{O}_{-12} = \mathbb{Z}[\sqrt{-3}]$ and $\mathfrak{P} = (2, 1 + \sqrt{-3})$ is the unique prime over $2$, of index $2$. Since $(1 + \sqrt{-3})^2 = 2(1 + \sqrt{-3}) - 4$, we have $\mathfrak{P}^2 = (4, 2 + 2\sqrt{-3}) = 2\mathfrak{P}$, so
   $$[\mathcal{O}_{-12} : \mathfrak{P}^2] = 8 \neq 4 = [\mathcal{O}_{-12} : \mathfrak{P}]^2.$$
   The equality $\mathfrak{P}^2 = 2\mathfrak{P}$ with $\mathfrak{P} \neq 2\mathcal{O}_{-12}$ also shows that $\mathfrak{P}$ is not invertible (Proposition 2(e) of [infra-invertibility.md](infra-invertibility.md)).
2. **$p$-parts need not be primary.** The factorization in Theorem 5 groups components by rational prime $p$. A $p$-part $\mathfrak{a} + p^{v_p(n)}\mathcal{O}$ has $p$-power index, yet need not be a primary ideal: when $p \nmid f$ splits in $\mathcal{O}$ as $p\mathcal{O} = \mathfrak{p}_1\mathfrak{p}_2$ with distinct primes $\mathfrak{p}_1, \mathfrak{p}_2$, the ideal $\mathfrak{a} = \mathfrak{p}_1\mathfrak{p}_2$ has index $p^2$ and non-prime radical $\mathfrak{p}_1 \cap \mathfrak{p}_2$. At primes $p \mid f$, Lemma 7 shows that every ideal of nontrivial $p$-power index is primary.
3. **Generality.** Proposition 3, Lemma 4, and Theorem 5 hold verbatim in any commutative ring, and Lemma 2 holds for any ring whose additive group is finitely generated.

## Appendix: Lean correspondence

The definition `idealIndex` lives in `QuadraticOrder/Defs/Counting.lean`; the theorems above are proved in `QuadraticOrder/Index/Basic.lean` and `QuadraticOrder/Index/Primary.lean`. Names are in the `QuadraticOrder` namespace.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Definition: $[\mathcal{O} : \mathfrak{a}]$ as `Nat.card` of the quotient | `QuadraticOrder.idealIndex` | `QuadraticOrder/Defs/Counting.lean` | defined (frozen) |
| Lemma 1(3): an ideal of index $n$ contains $n$ | `QuadraticOrder.span_nat_le_of_idealIndex_eq`, `QuadraticOrder.natCast_mem_of_idealIndex_eq` | `QuadraticOrder/Index/Basic.lean` | **Proved** |
| Lemma 2: finiteness of $\{\mathfrak{a} : [\mathcal{O} : \mathfrak{a}] = n\}$, $n \ge 1$ | `QuadraticOrder.finite_setOf_idealIndex_eq` | `QuadraticOrder/Index/Basic.lean` | **Proved** |
| Proposition 3: $I + J = \mathcal{O} \Rightarrow [\mathcal{O} : IJ] = [\mathcal{O} : I][\mathcal{O} : J]$ | `QuadraticOrder.idealIndex_mul_of_codisjoint` | `QuadraticOrder/Index/Basic.lean` | **Proved** |
| Theorem 5: coprime multiplicativity `idealCount d (m * n) = idealCount d m * idealCount d n` | `QuadraticOrder.idealCount_multiplicative` | `QuadraticOrder/Index/Basic.lean` | **Proved** |
| Proposition 6(a): $\mathfrak{a}_1\mathfrak{a}_2 = \mathfrak{a}$ | `QuadraticOrder.sup_span_natCast_mul_sup_span_natCast` | `QuadraticOrder/Index/Basic.lean` | **Proved** |
| Proposition 6(b): indices of $\mathfrak{a} + m\mathcal{O}$ and $\mathfrak{a} + n\mathcal{O}$ | `QuadraticOrder.idealIndex_sup_span_natCast` | `QuadraticOrder/Index/Basic.lean` | **Proved** |
| Proposition 6(c): $\mathfrak{b}_1\mathfrak{b}_2 + m\mathcal{O} = \mathfrak{b}_1$ | `QuadraticOrder.mul_sup_span_natCast_eq_left` | `QuadraticOrder/Index/Basic.lean` | **Proved** |
| Proposition 6: two-factor splitting bijection | `QuadraticOrder.idealSplitEquiv`, `QuadraticOrder.coe_idealSplitEquiv_fst`, `QuadraticOrder.coe_idealSplitEquiv_snd`, `QuadraticOrder.coe_idealSplitEquiv_symm` | `QuadraticOrder/Index/Basic.lean` | **Proved** |
| Lemma 7: $p \mid f$, $[\mathcal{O} : \mathfrak{a}] = p^m$, $m \ge 1 \Rightarrow \mathfrak{a}$ is $\mathfrak{P}$-primary | `QuadraticOrder.isPrimary_of_idealIndex_prime_pow` | `QuadraticOrder/Index/Primary.lean` | **Proved** |

Implementation notes: `idealIndex` is defined as `Nat.card` of the quotient ring (matching `Submodule.cardQuot` and `AddSubgroup.index`) because Mathlib's `Ideal.absNorm` is a multiplicative homomorphism requiring `IsDedekindDomain`, which fails for non-maximal orders. In Lean, Proposition 3 phrases comaximality as `I ⊔ J = ⊤`. Lemma 7 takes `[ConductorPrimeSetup d D f p]`, concludes `Ideal.IsPrimary I`, and applies `QuadraticOrder.existsUnique_isPrime_mem_of_dvd_conductor` (`QuadraticOrder/Prime/ConductorPrime.lean`) to identify $\sqrt{\mathfrak{a}} = \mathfrak{P}$ before invoking `Ideal.isPrimary_of_isMaximal_radical`. Key Mathlib ingredients are `Ideal.quotientMulEquivQuotientProd`, `Ideal.mul_eq_inf_of_coprime`, `Nat.card_prod`, `Nat.card_congr`, `AddSubgroup.index_dvd_of_le`, and `ModN.natCard_eq`. The Lean proof of `idealCount_multiplicative` obtains coprime multiplicativity by taking cardinalities in `idealSplitEquiv`, and the full prime-power product formula is `idealCount_eq_prod_primeFactors` in [infra-glue.md](infra-glue.md).

## References

- M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969, Propositions 1.10, 1.14, and 4.2.
- D. A. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley, 2013, §7 (orders in imaginary quadratic fields, conductor, ideal index).
