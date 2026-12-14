# Proposition 3.1.1 — Ideal counts in the maximal order

## Statement

**Setting and notation** (restated so that this document is self-contained).

- For an integer $D \equiv 0, 1 \pmod 4$ put
  $$g_D(x) := x^2 - Dx + \frac{D^2-D}{4} \in \mathbb{Z}[x]$$
  (the constant term is an integer because $4 \mid D(D-1)$; note $\operatorname{disc}(g_D) = D$)
  and
  $$\mathcal{O}_D := \mathbb{Z}[x]/(g_D) = \mathbb{Z} \oplus \mathbb{Z}\tau, \qquad \tau := x \bmod g_D .$$
  When $D$ is not a square, $\mathcal{O}_D \cong \mathbb{Z}\bigl[\tfrac{D+\sqrt D}{2}\bigr]$ is the
  quadratic order of discriminant $D$ in $\mathbb{Q}(\sqrt D\,)$.
- $D$ is a *fundamental discriminant* if either $D \equiv 1 \pmod 4$ and $D$ is squarefree, or
  $D = 4k$ with $k$ squarefree and $k \equiv 2, 3 \pmod 4$. No sign is imposed, and $D = 1$
  satisfies the definition. For a fundamental discriminant $D \ne 1$, $D$ is the discriminant of
  the quadratic field $K = \mathbb{Q}(\sqrt D\,)$ and $\mathcal{O}_D = \mathcal{O}_K$ is its ring
  of integers, the **maximal order** (for $D \equiv 1 \pmod 4$,
  $\tfrac{D+\sqrt D}{2} = \tfrac{D-1}{2} + \tfrac{1+\sqrt D}{2}$ with $\tfrac{D-1}{2} \in \mathbb{Z}$;
  for $D = 4k$, $\tfrac{D+\sqrt D}{2} = 2k + \sqrt k$). For $D = 1$,
  $\mathcal{O}_1 = \mathbb{Z}[x]/(x^2 - x) \cong \mathbb{Z} \times \mathbb{Z}$, which is not a
  domain; the proposition below is true for it as well.
- For an ideal $\mathfrak{a} \subseteq \mathcal{O}_D$, the *(index-)norm* is
  $N(\mathfrak{a}) := [\mathcal{O}_D : \mathfrak{a}]$, the index of $\mathfrak{a}$ as a subgroup of
  the additive group $(\mathcal{O}_D, +)$. "An ideal of norm $n$" means an ideal of finite index
  $n$.
- **Kronecker symbol at $p$.** For an integer $D \equiv 0, 1 \pmod 4$ and a prime $p$, define
  $\left(\frac{D}{p}\right)$ by:
  - $p$ odd: the Legendre symbol — $0$ if $p \mid D$; $+1$ if $D$ is a nonzero square mod $p$;
    $-1$ otherwise;
  - $p = 2$: $+1$ if $D \equiv 1 \pmod 8$; $-1$ if $D \equiv 5 \pmod 8$; $0$ otherwise (that
    is, since $D \equiv 0, 1 \pmod 4$, if $D$ is even).

  The prime $p$ is called *split*, *inert*, *ramified* in $\mathcal{O}_D$ according as
  $\left(\frac{D}{p}\right) = 1, -1, 0$. (For $D \ne 1$ fundamental this is the usual splitting
  behaviour of $p$ in $\mathcal{O}_K$: $p\mathcal{O}_K = \mathfrak{p}_1\mathfrak{p}_2$ with
  $\mathfrak{p}_1 \ne \mathfrak{p}_2$, $p\mathcal{O}_K$ prime, $p\mathcal{O}_K = \mathfrak{p}^2$;
  see Remark 2. The proof below does not use this.)

> **Proposition 3.1.1** (ideal counts in the maximal order; stated for every quadratic field, see
> Remark 3).
> Let $D$ be a fundamental discriminant — of either sign, $D = 1$ allowed — let $p$ be a rational
> prime and $m \ge 0$ an integer. Then
> $$\#\bigl\{\, \mathfrak{a} \subseteq \mathcal{O}_D \text{ ideal} \;:\; [\mathcal{O}_D : \mathfrak{a}] = p^m \,\bigr\} \;=\; \sum_{j=0}^{m} \left(\frac{D}{p}\right)^{\!j},$$
> with the convention $0^0 = 1$. Explicitly, the count equals
> $$\begin{cases} m + 1, & \text{if } \left(\frac{D}{p}\right) = 1 \quad (p \text{ split}),\\[2pt] 1, & \text{if } \left(\frac{D}{p}\right) = -1 \text{ and } m \text{ even} \quad (p \text{ inert}), \text{ or } \left(\frac{D}{p}\right) = 0 \quad (p \text{ ramified}),\\[2pt] 0, & \text{if } \left(\frac{D}{p}\right) = -1 \text{ and } m \text{ odd} \quad (p \text{ inert}). \end{cases}$$
> In particular this holds for the ring of integers $\mathcal{O}_K$ of every quadratic field $K$,
> real or imaginary, with $D$ the discriminant of $K$.

## Role in the development

This is the base case of the counting program: it answers, for the maximal order, the question
that Theorem 3.1.2 (all ideals) and Corollary 3.1.3 (invertible ideals) answer for non-maximal
orders at primes dividing the conductor. Downstream, it supplies the local factors at every
prime $p \nmid f$ in the CRT gluing of the full count $\#\{\mathfrak{a} : N(\mathfrak{a}) = n\}$
for arbitrary $n$ (document `infra-glue`: the count of ideals of index coprime to the conductor
in $\mathcal{O}_d$ equals the count in $\mathcal{O}_K$), and it is the quantity underlying Dorman's
maximal-order count $R^{\mathrm{Dor}}(n)$ in Chapter 2 (the collision-resolved name of document
`notation`, N13; the thesis writes $R(n)$).

It **uses** exactly one earlier result: the counting formula of Lemma 3.2.4 (document
`lem-3-2-4`, "The bijection and the counting formula"), which holds for *every* prime $p$ and
*every* integer $D$ and converts the count of ideals of index $p^m$ into counts of roots of
$g_D$ modulo powers of $p$. Everything else is elementary arithmetic of the quadratic polynomial
$g_D$. No Dedekind-domain theory, no unique factorization of ideals
and no description of the primes above $p$ is used; the thesis's proof, which uses all three,
is recorded in Remark 2.

## Proof

Throughout, $D$ is an integer with $D \equiv 0, 1 \pmod 4$ (further hypotheses are stated where
they are used), $g := g_D$, $\mathcal{O} := \mathcal{O}_D$, and $p$ is a prime. For an integer
$N \ge 1$ let
$$\rho_D(N) \;:=\; \#\bigl\{\, x \in \mathbb{Z}/N\mathbb{Z} \;:\; g(x) \equiv 0 \pmod N \,\bigr\}$$
be the number of roots of $g$ modulo $N$ (the notation (N12) of document `notation`, with the
discriminant $D$ in place of $d$). We say that an integer $a$ *is a root of $g$ modulo $N$* if $N \mid g(a)$. This depends only on
the class of $a$ modulo $N$ (as $g$ has integer coefficients), every class has an integer
representative, and so $\rho_D(N)$ is the number of classes modulo $N$ of integer roots of $g$
modulo $N$. In particular:

- **(R0)** $\rho_D(N) = 0$ if no integer is a root of $g$ modulo $N$;
- **(R1)** $\rho_D(N) = 1$ if some integer $a$ is a root modulo $N$ and every integer root $x$
  modulo $N$ satisfies $x \equiv a \pmod N$;
- **(R2)** $\rho_D(N) = 2$ if there are integers $a \not\equiv b \pmod N$ such that an integer $x$
  is a root modulo $N$ if and only if $x \equiv a$ or $x \equiv b \pmod N$;
- $\rho_D(1) = 1$ (by (R1): every integer is a root modulo $1$, and all integers are congruent
  modulo $1$).

Write $r_D(n) := \#\{\mathfrak{a} \subseteq \mathcal{O} : [\mathcal{O} : \mathfrak{a}] = n\}$ for the
number of ideals of $\mathcal{O} = \mathcal{O}_D$ of index $n$ (the notation (N7) of document
`notation`).

**Input: the counting formula.** By Lemma 3.2.4, in the form proved in document `lem-3-2-4`
for every prime $p$ and every integer $D$ (nothing there needs $D < 0$, $D$ nonsquare, or
$\mathcal{O}$ a domain): for all $m \ge 0$,
$$r_D(p^m) \;=\; \sum_{k = \lceil m/2 \rceil}^{m} \rho_D\bigl(p^{\,2k-m}\bigr). \tag{CF}$$

### Step 0 — three identities for $g$

For all integers $a, x, t$:

$$4\,g(a) \;=\; (2a - D)^2 - D, \tag{I1}$$
$$g(x) \;=\; (x - a)\bigl(x - (D - a)\bigr) + g(a), \tag{I2}$$
$$g(a + t) \;=\; g(a) + (2a - D)\,t + t^2 . \tag{I3}$$

*Proof.* Write $c := \tfrac{D^2 - D}{4}$, an integer with $4c = D^2 - D$ (this is where
$D \equiv 0, 1 \pmod 4$ is used). (I1):
$(2a - D)^2 - D = 4a^2 - 4Da + D^2 - D = 4(a^2 - Da + c)$. (I2):
$(x - a)(x - D + a) = x^2 - Dx + aD - a^2$, and adding $g(a) = a^2 - Da + c$ gives
$x^2 - Dx + c$. (I3): $(a + t)^2 - D(a + t) + c = (a^2 - Da + c) + (2a - D)t + t^2$.
$\blacksquare$

(I1) is "completing the square" (it says $g'(a)^2 = 4g(a) + D$ with $g'(a) = 2a - D$); (I2) is
the factorization of $g$ at an approximate root $a$, the "other root" being $D - a$; (I3) is
the Taylor expansion of $g$ at $a$.

### Step 1 — what the symbol says about roots modulo $p$

*Let $D \equiv 0, 1 \pmod 4$ and let $p$ be a prime.*

- **(a)** *If $\left(\frac{D}{p}\right) = 1$, then $p \nmid D$ and $g$ has a root modulo $p$.*
- **(b)** *If $\left(\frac{D}{p}\right) = -1$, then $g$ has no root modulo $p$.*
- **(c)** *If $\left(\frac{D}{p}\right) = 0$, then $p \mid D$.*

*Proof for $p$ odd.* (c) The Legendre symbol vanishes exactly when $p \mid D$.
(a) $\left(\frac{D}{p}\right) = 1$ means $p \nmid D$ and $D \equiv y^2 \pmod p$ for some integer
$y$. As $p$ is odd, $h := \tfrac{p+1}{2}$ is an integer with $2h = p + 1$; put
$a := (y + D)\,h$. Then $2a - D = (y + D)(p + 1) - D = y + p\,(y + D)$, so by (I1)
$$4\,g(a) = \bigl(y + p(y + D)\bigr)^2 - D \equiv y^2 - D \equiv 0 \pmod p,$$
and since $p$ is an odd prime, $p \mid g(a)$.
(b) If $p \mid g(a)$ for some integer $a$, then by (I1) $D \equiv (2a - D)^2 \pmod p$ is a square
modulo $p$, so $\left(\frac{D}{p}\right) \ne -1$.

*Proof for $p = 2$.* (c) The symbol is $0$ exactly when $D \not\equiv 1, 5 \pmod 8$. If $D$
were $\equiv 1 \pmod 4$ it would be $\equiv 1$ or $5 \pmod 8$; hence $D \equiv 0 \pmod 4$, and
$2 \mid D$.
(a) $D = 8j + 1$ is odd, and $g(0) = \tfrac{D^2 - D}{4} = \tfrac{(8j+1)\,8j}{4} = 2j(8j + 1)$ is
even: $0$ is a root modulo $2$.
(b) $D = 8j + 5$, so $\tfrac{D^2 - D}{4} = \tfrac{(8j+5)(8j+4)}{4} = (8j+5)(2j+1)$ is odd, while
$a^2 - Da = a(a - D)$ is even for every integer $a$ (the factors $a$ and $a - D$ have opposite
parities, $D$ being odd). So $g(a)$ is odd for every $a$. $\blacksquare$

### Step 2 — the unramified case: simple roots, the Hensel step, and exactly two roots

*Let $D \equiv 0, 1 \pmod 4$ and let $p$ be a prime with $p \nmid D$.*

**(a) Roots are simple.** *If $p \mid g(a)$ then $p \nmid 2a - D$.* Indeed, if $p$ divided
$2a - D$ it would divide $(2a - D)^2 - 4g(a)$, which is $D$ by (I1).

**(b) One Hensel step.** *Let $i \ge 1$ and $p^i \mid g(a)$. Then there is an integer $b$ with
$p^{i+1} \mid g(b)$* (namely $b = a + t\,p^i$ for a suitable $t$).
*Proof.* By (a) and $i \ge 1$, $p \nmid 2a - D$; as $p$ is prime, there are integers $s, r$ with
$$s\,p + r\,(2a - D) = 1 .$$
Write $g(a) = p^i u$ and put $t := -u\,r$, $b := a + t\,p^i$. By (I3),
$$g(b) = p^i u + (2a - D)\,t\,p^i + t^2 p^{2i} = p^i\,u\,\bigl(1 - r(2a - D)\bigr) + t^2 p^{2i} = p^{i+1}\,u\,s + p^{2i}\,t^2 ,$$
and $2i \ge i + 1$ because $i \ge 1$. So $p^{i+1} \mid g(b)$. $\blacksquare$

**(c) Roots at every level.** *If $g$ has a root modulo $p$, then for every $i \ge 0$ it has a
root modulo $p^i$.* Induction on $i$: $i = 0$ is trivial, $i = 1$ is the hypothesis, and (b)
passes from $i \ge 1$ to $i + 1$.

**(d) The roots modulo $p^i$ are $a$ and $D - a$.** *Let $i \ge 1$ and $p^i \mid g(a)$. Then
for every integer $x$:*
$$p^i \mid g(x) \iff x \equiv a \ \text{ or } \ x \equiv D - a \pmod{p^i}, \qquad\text{and}\qquad a \not\equiv D - a \pmod{p^i}.$$
*Proof.* By (I2) and $p^i \mid g(a)$:
$p^i \mid g(x) \iff p^i \mid (x - a)\bigl(x - (D - a)\bigr)$. This gives ($\Leftarrow$) at once.
($\Rightarrow$) The two factors differ by $(x - a) - (x - (D - a)) = D - 2a$, which is not
divisible by $p$ by (a); so $p$ does not divide both factors. If $p \nmid x - a$, then $p^i$ is
coprime to $x - a$ and hence divides the other factor $x - (D - a)$; if $p \mid x - a$, then
$p \nmid x - (D - a)$ and symmetrically $p^i \mid x - a$. Finally $a - (D - a) = 2a - D$ is not
divisible by $p$, hence not by $p^i$ ($i \ge 1$). $\blacksquare$

**(e) Root counts.** *Let $i \ge 1$. If $g$ has a root modulo $p$, then $\rho_D(p^i) = 2$. If $g$
has no root modulo $p$ (for this half $p \nmid D$ is not needed), then $\rho_D(p^i) = 0$.*
In the first case (c) provides $a$ with $p^i \mid g(a)$, and (d) and (R2) give $\rho_D(p^i) = 2$.
In the second, a root modulo $p^i$ would be a root modulo $p$ (as $p \mid p^i$), so there is
none, and (R0) applies.

### Step 3 — the ramified case

*Let $D \equiv 0, 1 \pmod 4$ and let $p$ be a prime with $p \mid D$.*

**(a) There is a root modulo $p$.** For $p$ odd: $4\,g(0) = D^2 - D = D(D - 1)$ is divisible by
$p$, hence so is $g(0)$. For $p = 2$: $D$ is even, so $D \equiv 0 \pmod 4$; write $D = 4k$. Then
$\tfrac{D^2 - D}{4} = 4k^2 - k$ and $g(k) = k^2 - 4k\cdot k + 4k^2 - k = k(k - 1)$ is even.

**(b) The root modulo $p$ is unique.** *If $p \mid g(a)$ and $p \mid g(x)$, then
$x \equiv a \pmod p$.* By (I1), $(2a - D)^2 = 4g(a) + D$ is divisible by $p$, so $p \mid 2a - D$
($p$ is prime). By (I2), $p \mid (x - a)\bigl(x - (D - a)\bigr)$, so $p$ divides $x - a$ or
$x - (D - a) = (x - a) + (2a - D)$; in both cases $p \mid x - a$. With (a) and (R1):
$\rho_D(p) = 1$.

**(c) There is no root modulo $p^2$ when $D$ is fundamental.** *Let $D$ be a fundamental
discriminant and $p \mid D$. Then $p^2 \nmid g(a)$ for every integer $a$; consequently
$\rho_D(p^i) = 0$ for all $i \ge 2$* (a root modulo $p^i$ is a root modulo $p^2$; (R0)).
*Proof.* Suppose $p^2 \mid g(a)$.

*$p$ odd.* As in (b), $p \mid 2a - D$, so $p^2 \mid (2a - D)^2$, and by (I1)
$D = (2a - D)^2 - 4g(a)$ is divisible by $p^2$. But a fundamental discriminant is not divisible
by the square of an odd prime: if $D \equiv 1 \pmod 4$ then $D$ is squarefree; if $D = 4k$ with
$k$ squarefree, then $p^2 \mid 4k$ and $\gcd(p^2, 4) = 1$ give $p^2 \mid k$. Contradiction.

*$p = 2$.* $D$ is even, so $D = 4k$ with $k \equiv 2, 3 \pmod 4$ (the case $D \equiv 1 \pmod 4$
is odd). Then $g(a) = a^2 - 4ka + 4k^2 - k$. If $a = 2b$ is even,
$g(a) = 4(b^2 - 2kb + k^2) - k \equiv -k \pmod 4$; if $a = 2b + 1$ is odd,
$g(a) = 4(b^2 + b - 2kb - k + k^2) + 1 - k \equiv 1 - k \pmod 4$. For $k \equiv 2, 3 \pmod 4$
neither $-k$ nor $1 - k$ is $\equiv 0 \pmod 4$. Contradiction. $\blacksquare$

### Step 4 — the root counts of $g_D$ for a fundamental discriminant

Combining Steps 1–3: *let $D$ be a fundamental discriminant, $p$ a prime and $i \ge 1$. Then*

| $\left(\frac{D}{p}\right)$ | $\rho_D(p^i)$ | by |
|:---:|:---|:---|
| $1$ | $2$ for every $i \ge 1$ | Step 1(a), Step 2(e) |
| $-1$ | $0$ for every $i \ge 1$ | Step 1(b), Step 2(e) |
| $0$ | $1$ for $i = 1$; $\;0$ for every $i \ge 2$ | Step 1(c), Step 3(b), Step 3(c) |

*and $\rho_D(p^0) = \rho_D(1) = 1$ in every case.* (The first two rows use only
$D \equiv 0, 1 \pmod 4$; fundamentality enters only through Step 3(c). See Remark 4.)

### Step 5 — the sums

In (CF) the exponent $i = 2k - m$ takes, as $k$ runs from $\lceil m/2 \rceil$ to $m$, each value
$i \in \{0, 1, \dots, m\}$ with $i \equiv m \pmod 2$ exactly once (namely for $k = (m + i)/2$).
Separating the parities of $m$:
$$r_D\bigl(p^{2n}\bigr) = \sum_{j=0}^{n} \rho_D\bigl(p^{2j}\bigr) = \rho_D(1) + \sum_{j=1}^{n} \rho_D\bigl(p^{2j}\bigr), \qquad r_D\bigl(p^{2n+1}\bigr) = \sum_{j=0}^{n} \rho_D\bigl(p^{2j+1}\bigr). \tag{5.1}$$
(For $m = 2n$: $\lceil m/2 \rceil = n$ and $k = n + j$, $0 \le j \le n$, gives $2k - m = 2j$. For
$m = 2n + 1$: $\lceil m/2 \rceil = n + 1$ and $k = n + 1 + j$, $0 \le j \le n$, gives
$2k - m = 2j + 1$.) Insert the table of Step 4:

- **Split**, $\left(\frac{D}{p}\right) = 1$: $r_D(p^{2n}) = 1 + 2n$ and
  $r_D(p^{2n+1}) = 2(n + 1)$; in both cases $r_D(p^m) = m + 1$.
- **Inert**, $\left(\frac{D}{p}\right) = -1$: $r_D(p^{2n}) = 1 + 0 = 1$ and $r_D(p^{2n+1}) = 0$;
  that is, $r_D(p^m) = 1$ for $m$ even and $0$ for $m$ odd.
- **Ramified**, $\left(\frac{D}{p}\right) = 0$: $r_D(p^{2n}) = 1 + 0 = 1$, because every exponent
  $2j$ with $j \ge 1$ is $\ge 2$; and $r_D(p^{2n+1}) = \rho_D(p) + 0 = 1$, because the exponents
  $2j + 1$ with $j \ge 1$ are $\ge 3$. So $r_D(p^m) = 1$ for every $m$.

### Step 6 — uniform form

Let $\chi := \left(\frac{D}{p}\right) \in \{1, -1, 0\}$ and evaluate $\sum_{j=0}^m \chi^j$
(convention $0^0 = 1$): for $\chi = 1$ the sum is $m + 1$; for $\chi = -1$ it telescopes to $1$
if $m$ is even and $0$ if $m$ is odd; for $\chi = 0$ only the $j = 0$ term survives, giving $1$.
This matches Step 5 in every case.

$\blacksquare$

## Remarks

**Remark 1 (Divergence from the thesis — the route).** The thesis (Prop 3.1.1, p. 12) proves
the proposition from the unique factorization of ideals in the Dedekind domain $\mathcal{O}_K$
and the splitting of $p$; that argument is reproduced in Remark 2. The proof above replaces it
by the root counts of $g_D$ modulo powers of $p$ (route R2 of `WORKPLAN.md`, signed off
2026-12-01), for three reasons.
(i) *Scope.* The statement as frozen in Lean carries neither $D < 0$ nor $D \ne 1$. For $D = 1$
the ring $\mathcal{O}_1 \cong \mathbb{Z} \times \mathbb{Z}$ is not a domain, so no Dedekind
argument can prove the statement as frozen; the root-count proof does not notice.
(ii) *Economy.* The Dedekind route needs the identification of $\mathbb{Z}[x]/(g_D)$ with a
ring of integers, unique factorization of ideals, multiplicativity of the norm, and the
splitting trichotomy including $p = 2$. The route above needs the counting formula (CF) —
already proved for every prime — and one page of congruences, uniform in $p$.
(iii) *Coherence.* Theorem 3.1.2 is proved the same way (counting formula, then root counts);
Proposition 3.1.1 is now the case "$p \nmid f$" of one mechanism, and Step 2 is exactly the
statement that this mechanism sees no conductor at such primes.

**Remark 2 (The thesis's route: unique factorization — not used above; needs $D \ne 1$).**
For comparison, here is the thesis's argument, with the trichotomy derived from Proposition
3.2.1 (primes of $\mathbb{Z}[\tau]$ above $p$; document `prop-3-2-1`) and the $p = 2$ analysis
made explicit (the thesis invokes the trichotomy and the norms of the primes without derivation
and does not treat $p = 2$ separately). It applies to a fundamental discriminant $D \ne 1$, for
which $\mathcal{O} = \mathcal{O}_K = \mathbb{Z}[\tau]$, $\tau = \tfrac{D + \sqrt D}{2}$, is the
ring of integers of the quadratic field $K = \mathbb{Q}(\sqrt D\,)$ and hence a Dedekind domain;
**it does not apply to $D = 1$**, where $\mathcal{O}_1 \cong \mathbb{Z} \times \mathbb{Z}$ is not
a domain (Fact T below fails: $(0) = (1,0)\cdot(0,1)$ is a product of two nonzero ideals). In
this remark $g = g_D$ and bars denote reduction mod $p$; the labels T1–T5 are local to the
remark.

**Fact T (Dedekind toolkit).** $\mathcal{O}_K$ is a Dedekind domain, and:

1. *(Unique factorization)* Every nonzero ideal of $\mathcal{O}_K$ is uniquely a finite product
   of nonzero prime ideals, and $\mathfrak{a} \subseteq \mathfrak{b}$ iff
   $\mathfrak{b} \mid \mathfrak{a}$ ("to contain is to divide"). Nonzero primes are maximal.
   *These are the standard facts about rings of integers; see [Neu99, I.3.3, I.3.5] or [Mar18,
   Ch. 3].*
2. *(Finiteness)* Every nonzero ideal $\mathfrak{a}$ has finite index. Indeed, choose
   $0 \neq \alpha \in \mathfrak{a}$; then $n := |N_{K/\mathbb{Q}}(\alpha)| = |\alpha\bar\alpha|$
   is a nonzero integer lying in $\mathfrak{a}$ (as $\bar\alpha \in \mathcal{O}_K$), so
   $n\mathcal{O} \subseteq \mathfrak{a} \subseteq \mathcal{O}$ and
   $[\mathcal{O} : \mathfrak{a}] \le [\mathcal{O} : n\mathcal{O}] = n^2 < \infty$
   ($\mathcal{O} \cong \mathbb{Z}^2$ as a group).
3. *(Comaximal multiplicativity)* If $\mathfrak{a} + \mathfrak{b} = \mathcal{O}$ then
   $\mathfrak{a}\mathfrak{b} = \mathfrak{a} \cap \mathfrak{b}$ and, by the Chinese remainder
   theorem,
   $\mathcal{O}/\mathfrak{a}\mathfrak{b} \cong \mathcal{O}/\mathfrak{a} \times \mathcal{O}/\mathfrak{b}$;
   hence $N(\mathfrak{a}\mathfrak{b}) = N(\mathfrak{a})N(\mathfrak{b})$. Powers of distinct
   nonzero primes are comaximal: if $\mathfrak{q} \neq \mathfrak{q}'$ are nonzero primes, then
   $\mathfrak{q}^a + \mathfrak{q}'^b$ is contained in no maximal ideal (a maximal ideal
   containing it would divide both $\mathfrak{q}^a$ and $\mathfrak{q}'^b$, hence equal both
   $\mathfrak{q}$ and $\mathfrak{q}'$ by uniqueness of factorization), so it is $\mathcal{O}$.
4. *(Prime-power towers)* For a nonzero prime $\mathfrak{q}$ and $k \ge 0$,
   $N(\mathfrak{q}^k) = N(\mathfrak{q})^k$. Proof: in the filtration
   $\mathcal{O} \supseteq \mathfrak{q} \supseteq \cdots \supseteq \mathfrak{q}^k$, each quotient
   $\mathfrak{q}^i/\mathfrak{q}^{i+1}$ is an $\mathcal{O}/\mathfrak{q}\text{-vector}$ space; its
   subspaces are exactly the ideals $\mathfrak{c}$ with
   $\mathfrak{q}^{i+1} \subseteq \mathfrak{c} \subseteq \mathfrak{q}^i$, and by (1) any such
   $\mathfrak{c}$ divides $\mathfrak{q}^{i+1}$ and is divisible by $\mathfrak{q}^i$, forcing
   $\mathfrak{c} \in \{\mathfrak{q}^i, \mathfrak{q}^{i+1}\}$. Since
   $\mathfrak{q}^{i+1} \subsetneq \mathfrak{q}^i$ (uniqueness of factorization),
   $\mathfrak{q}^i/\mathfrak{q}^{i+1}$ is a *one-dimensional*
   $\mathcal{O}/\mathfrak{q}\text{-vector}$ space, so
   $\#(\mathfrak{q}^i/\mathfrak{q}^{i+1}) = N(\mathfrak{q})$ and
   $N(\mathfrak{q}^k) = \prod_{i=0}^{k-1} \#(\mathfrak{q}^i/\mathfrak{q}^{i+1}) = N(\mathfrak{q})^k$.
5. *(Primes lie over rational primes)* If $\mathfrak{q}$ is a nonzero prime, then
   $\mathfrak{q} \cap \mathbb{Z} = (q)$ for a rational prime $q$ (it is a nonzero prime ideal of
   $\mathbb{Z}$ — nonzero by the integer produced in (2)), and $N(\mathfrak{q}) \in \{q, q^2\}$:
   $\mathcal{O}/\mathfrak{q}$ is a quotient ring of $\mathcal{O}/q\mathcal{O}$, which has order
   $q^2$, and it is a finite integral domain, hence a field of characteristic $q$.

**Step T1 (Primes above $p$, via Proposition 3.2.1).** By Proposition 3.2.1 applied to
$\mathcal{O} = \mathbb{Z}[\tau] \cong \mathbb{Z}[x]/(g)$ with $d = D$: the primes of
$\mathcal{O}$ containing $p$ are exactly the ideals $\mathfrak{p}_i = (p, \, g_i(\tau))$, where
$\bar g = \prod_i \bar g_i$ is the factorization of $\bar g \in \mathbb{F}_p[x]$ into (monic)
irreducibles and $g_i \in \mathbb{Z}[x]$ is any lift of $\bar g_i$. Moreover
$$\mathcal{O}/\mathfrak{p}_i \;\cong\; \mathbb{F}_p[x]\,/\,(\bar g, \bar g_i) \;=\; \mathbb{F}_p[x]/(\bar g_i), \qquad\text{so}\qquad N(\mathfrak{p}_i) = p^{\deg \bar g_i}. \tag{T1.a}$$

Since $\bar g$ is a monic quadratic over the field $\mathbb{F}_p$, exactly one of three shapes
occurs, and we claim each shape is detected by the Kronecker symbol:

$$\bar g = \begin{cases} (x-\bar a)(x - \bar b), \ \bar a \neq \bar b & \iff \left(\frac{D}{p}\right) = 1,\\ \text{irreducible} & \iff \left(\frac{D}{p}\right) = -1,\\ (x - \bar a)^2 & \iff \left(\frac{D}{p}\right) = 0. \end{cases} \tag{T1.b}$$

*Proof of (T1.b) for $p$ odd.* Since $2$ is invertible in $\mathbb{F}_p$, complete the square:
$\bar g(x) = \bigl(x - \tfrac{\bar D}{2}\bigr)^2 - \tfrac{\bar D}{4}$ (using
$\operatorname{disc} g = D$). So $\bar g$ has two distinct roots iff $\bar D$ is a nonzero
square in $\mathbb{F}_p$, a double root iff $\bar D = 0$, and no root (hence is irreducible,
being a quadratic) iff $\bar D$ is a nonsquare — matching the Legendre symbol, which is the
Kronecker symbol at odd $p$.

*Proof of (T1.b) for $p = 2$.* Write $c := \frac{D^2 - D}{4} = \frac{D(D-1)}{4}$, the constant
term of $g$; over $\mathbb{F}_2$ the middle coefficient is $\bar D$. Three cases:

- $D$ even (i.e. $\left(\frac{D}{2}\right) = 0$; $D = 4k$): then
  $c = \frac{D}{4}(D-1) \equiv \frac{D}{4} \pmod 2$ since $D - 1$ is odd, and
  $\bar g = x^2 + \bar c = (x + \bar c)^2$ over $\mathbb{F}_2$ — a double root.
- $D \equiv 1 \pmod 8$ (i.e. $\left(\frac{D}{2}\right) = 1$): then $8 \mid D - 1$, so
  $\frac{D-1}{4}$ is even and $c = D\cdot\frac{D-1}{4}$ is even; $\bar D = 1$, so
  $\bar g = x^2 + x = x(x+1)$ — two distinct roots.
- $D \equiv 5 \pmod 8$ (i.e. $\left(\frac{D}{2}\right) = -1$): then $\frac{D-1}{4}$ is odd and
  $D$ is odd, so $c$ is odd; $\bar g = x^2 + x + 1$, which has no root in $\mathbb{F}_2$
  ($\bar g(0) = \bar g(1) = 1$) and is therefore irreducible.

Since for odd $D$ (fundamental $\Rightarrow D \equiv 1 \bmod 4$) the residues $1, 5 \bmod 8$ are
the only possibilities, (T1.b) is proved in all cases.

**Step T2 (The splitting trichotomy).** We now show the three shapes in (T1.b) realize the three
named splitting behaviors, and record the norms of the primes above $p$. Throughout, if
$\bar h \mid \bar g$ with lift $h$, then $g = h\,\tilde h + p\,r$ for some
$\tilde h, r \in \mathbb{Z}[x]$ (lift the complementary factor; the difference $g - h\tilde h$
reduces to $0$ mod $p$), so that, evaluating at $\tau$ (where $g(\tau) = 0$),
$$h(\tau)\,\tilde h(\tau) = -p\, r(\tau) \in p\,\mathcal{O}. \tag{T2.a}$$

**Case $\left(\frac{D}{p}\right) = 1$.** Here $\bar g = (x - \bar a)(x - \bar b)$,
$\bar a \neq \bar b$, and by Step T1 the primes above $p$ are exactly
$\mathfrak{p}_1 = (p, \tau - a)$ and $\mathfrak{p}_2 = (p, \tau - b)$, each of norm $p$ by
(T1.a). They are distinct: if $\mathfrak{p}_1 = \mathfrak{p}_2 =: \mathfrak{q}$, then
$(\tau - a) - (\tau - b) = b - a \in \mathfrak{q}$ and $p \in \mathfrak{q}$; but $p \nmid b - a$
in $\mathbb{Z}$ (as $\bar a \neq \bar b$), so $\gcd(b - a, p) = 1$ and $1 \in \mathfrak{q}$, a
contradiction. Finally $p\mathcal{O} = \mathfrak{p}_1\mathfrak{p}_2$: the product is generated
by $p^2$, $p(\tau - a)$, $p(\tau - b)$, and $(\tau - a)(\tau - b)$, the last lying in
$p\mathcal{O}$ by (T2.a) with $h = x - a$, $\tilde h = x - b$; hence
$\mathfrak{p}_1\mathfrak{p}_2 \subseteq p\mathcal{O}$, while
$N(\mathfrak{p}_1\mathfrak{p}_2) = N(\mathfrak{p}_1)N(\mathfrak{p}_2) = p^2 = [\mathcal{O} : p\mathcal{O}]$
by Fact T(3) (distinct maximal ideals are comaximal), so the containment of equal finite indices
is an equality. Thus $p$ **splits**.

**Case $\left(\frac{D}{p}\right) = -1$.** Here $\bar g$ is irreducible, so by Step T1 the unique
prime above $p$ is $(p, g(\tau)) = (p) = p\mathcal{O}$ (as $g(\tau) = 0$), with
$\mathcal{O}/p\mathcal{O} \cong \mathbb{F}_p[x]/(\bar g) \cong \mathbb{F}_{p^2}$ and
$N(p\mathcal{O}) = p^2$. Thus $p$ is **inert**.

**Case $\left(\frac{D}{p}\right) = 0$.** Here $\bar g = (x - \bar a)^2$, so the unique prime
above $p$ is $\mathfrak{p} = (p, \tau - a)$, of norm $p$ by (T1.a). Then
$\mathfrak{p}^2 = (p^2, \, p(\tau - a), \, (\tau - a)^2) \subseteq p\mathcal{O}$, using (T2.a)
with $h = \tilde h = x - a$; and
$N(\mathfrak{p}^2) = N(\mathfrak{p})^2 = p^2 = [\mathcal{O} : p\mathcal{O}]$ by Fact T(4), so
again $\mathfrak{p}^2 = p\mathcal{O}$. Thus $p$ **ramifies**.

**Step T3 (Reduction to primes above $p$).** Let $\mathfrak{a} \subseteq \mathcal{O}$ be an ideal
with $N(\mathfrak{a}) = p^m$. Finiteness of the index forces $\mathfrak{a} \neq 0$, so by
Fact T(1) $\mathfrak{a} = \mathfrak{q}_1^{a_1}\cdots \mathfrak{q}_t^{a_t}$ uniquely, with
$\mathfrak{q}_i$ distinct nonzero primes and $a_i \ge 1$. By Fact T(3)+(4),
$$p^m = N(\mathfrak{a}) = \prod_{i=1}^{t} N(\mathfrak{q}_i)^{a_i},$$
and by Fact T(5) each $N(\mathfrak{q}_i)$ is a power $q_i^{f_i} > 1$ of the rational prime $q_i$
under $\mathfrak{q}_i$. By uniqueness of prime factorization in $\mathbb{Z}$, every $q_i = p$;
that is, **every prime factor of $\mathfrak{a}$ lies above** $p$. Conversely, any product of
primes above $p$ has norm a power of $p$ by the same computation. By uniqueness of the
factorization, distinct exponent vectors give distinct ideals. So
$$\#\{\mathfrak{a} : N(\mathfrak{a}) = p^m\} = \#\Bigl\{ (a_{\mathfrak{q}})_{\mathfrak{q} \mid p} \in \mathbb{Z}_{\ge 0}^{\{\mathfrak{q} \text{ above } p\}} \;:\; \textstyle\prod_{\mathfrak{q}} N(\mathfrak{q})^{a_{\mathfrak{q}}} = p^m \Bigr\}. \tag{T3.a}$$
(For $m = 0$ the only solution is the zero vector, i.e. $\mathfrak{a} = \mathcal{O}$; the count
is $1$, consistent with every case below.)

**Step T4 (Counting in each case).** Combine (T3.a) with Steps T1–T2:

- *Split* ($\left(\frac{D}{p}\right) = 1$): the primes above $p$ are
  $\mathfrak{p}_1 \neq \mathfrak{p}_2$, both of norm $p$. Condition (T3.a) reads $p^{r+s} = p^m$,
  i.e. $r + s = m$ with $r, s \ge 0$: the ideals of norm $p^m$ are exactly
  $\mathfrak{p}_1^{r}\mathfrak{p}_2^{\,m-r}$, $r \in \{0, 1, \dots, m\}$, pairwise distinct —
  that is, $m + 1$ ideals.
- *Inert* ($\left(\frac{D}{p}\right) = -1$): the unique prime above $p$ is $p\mathcal{O}$ of
  norm $p^2$; condition (T3.a) reads $p^{2r} = p^m$. If $m = 2r$ is even the unique solution is
  $\mathfrak{a} = (p\mathcal{O})^{m/2} = p^{m/2}\mathcal{O}$ — one ideal; if $m$ is odd there is
  none.
- *Ramified* ($\left(\frac{D}{p}\right) = 0$): the unique prime above $p$ is $\mathfrak{p}$ of
  norm $p$; condition (T3.a) reads $p^{r} = p^m$, with unique solution
  $\mathfrak{a} = \mathfrak{p}^m$ — one ideal, for every $m \ge 0$.

**Step T5 (Uniform form).** Let $\chi := \left(\frac{D}{p}\right) \in \{1, -1, 0\}$ and evaluate
$\sum_{j=0}^m \chi^j$ (convention $0^0 = 1$): for $\chi = 1$ the sum is $m + 1$; for $\chi = -1$
it telescopes to $1$ if $m$ is even and $0$ if $m$ is odd; for $\chi = 0$ only the $j = 0$ term
survives, giving $1$. This matches Step T4 in every case.

This completes the thesis's argument. Compared with the proof above: Steps T1–T2 establish the
splitting of $p$, which the root-count proof never needs, and Steps T3–T4 use unique
factorization where the root-count proof uses (CF).

**Remark 3 (Divergence from the thesis — scope).** The thesis (Prop 3.1.1, p. 11) states the
result for *imaginary* quadratic $K$ only. Per **ERRATA E6.9**, imaginarity is never used, so we
state and prove it for an arbitrary fundamental discriminant. (Units, where real and imaginary
fields genuinely differ, never enter: we count ideals, not elements.) The degenerate fundamental
discriminant $D = 1$ is included as well; there every prime is split, and indeed the ideals of
index $p^m$ in $\mathbb{Z} \times \mathbb{Z}$ are the $m + 1$ ideals
$p^a\mathbb{Z} \times p^{m-a}\mathbb{Z}$, $0 \le a \le m$.

**Remark 4 (Which hypothesis is used where; orders at primes not dividing the discriminant).**
Steps 0–2 use only $D \equiv 0, 1 \pmod 4$. Consequently the split and inert rows of Step 4, and
with them the split and inert counts of Step 5, hold for **every** integer
$d \equiv 0, 1 \pmod 4$ in place of $D$ — fundamental or not — with the symbol
$\left(\frac{d}{p}\right)$ computed from $d$ itself: if $\left(\frac{d}{p}\right) = 1$ then
$\mathcal{O}_d$ has $m + 1$ ideals of index $p^m$, and if $\left(\frac{d}{p}\right) = -1$ it has
$1$ or $0$ according to the parity of $m$. (Such a prime does not divide $d = Df^2$, hence not
the conductor $f$; this is consistent with the transfer theorem of document `infra-glue`.)
Fundamentality is used only in Step 3(c), and it is essential there: for $d = Df^2$ and
$p \mid f$ the polynomial $g_d$ does have roots modulo $p^2$, and the resulting extra ideals are
the subject of Theorem 3.1.2.

**Remark 5 (Invertible = all, in the maximal order).** For $D \ne 1$ the ring $\mathcal{O}_K$ is
a Dedekind domain, in which every nonzero ideal is invertible, so Proposition 3.1.1
simultaneously counts *all* ideals of norm $p^m$ and *invertible* ideals of norm $p^m$. In
non-maximal orders these counts genuinely differ — that is precisely the gap between Theorem
3.1.2 and Corollary 3.1.3.

**Remark 6 ($p\text{-independence}$).** Given the splitting type, the count depends only on $m$,
not on $p$ — visible in the formula $\sum_j \chi^j$, where $p$ enters only through
$\chi = \left(\frac{D}{p}\right)$, and in Step 4, where the root counts $2, 0, 1$ do not involve
$p$. The thesis highlights (p. 13) that this fails in non-maximal orders: in Theorem 3.1.2 the
counts grow with $p$ (e.g. the ramified count $\frac{p^{w+1}-1}{p-1}$), because there the root
counts are powers of $p$.

**Remark 7 (Conventions and pitfalls).** (i) The convention $0^0 = 1$ in the uniform sum is
load-bearing for the ramified case; equivalently one may write the count as
$\sum_{c \mid p^m} \chi_D(c)$, where $\chi_D$ is the completely multiplicative extension of
$\left(\frac{D}{\cdot}\right)$ with $\chi_D(1) = 1$. (ii) The case $m = 0$ is included: all
three branches correctly give $1$ (the unit ideal; in (CF) the single term is $\rho_D(1) = 1$).
Contrast Corollary 3.1.3, whose thesis statement has an $m = 0$ defect (ERRATA E5). (iii) An
ideal of norm $p^m$ has finite index by definition; the zero ideal has infinite index and is
never counted (in Lean the index of an ideal with infinite quotient is $0$, which is not a power
of a prime). (iv) In the Lean development the norm is the additive-subgroup index
$[\mathcal{O} : \mathfrak{a}]$ (`idealIndex`, the cardinality of the quotient), *not* Mathlib's
bundled multiplicative `Ideal.absNorm` API — the latter is Dedekind-gated and unavailable for
the non-maximal orders treated by the neighboring results, and the development uses one uniform
norm. For $\mathcal{O}_K$ the two agree. (v) In Step 1(a) for odd $p$, any integer $a$ with
$2a \equiv y + D \pmod p$ works; the explicit choice $a = (y + D)\tfrac{p+1}{2}$ only avoids
speaking of inverses modulo $p$. (vi) Lean bookkeeping in Step 5: the lower summation bound
$\lceil m/2 \rceil$ is written `(m + 1) / 2`, and the exponent $2k - m$ is a natural-number
subtraction, harmless because $2k \ge m$ on the summation range.

## Lean correspondence

`IR` abbreviates `singular_moduli/QuadraticOrder/RootCounting/IntegerRoots.lean`, `RC`
abbreviates `singular_moduli/QuadraticOrder/RootCounting/Maximal.lean`, `Sym` abbreviates
`singular_moduli/QuadraticOrder/RootCounting/Symbol.lean` and `MC` abbreviates
`singular_moduli/QuadraticOrder/MaximalCase.lean`. All declarations are in the namespace
`QuadraticOrder`; $g(a)$ is `normEval D a`, $\rho_D(N)$ is `rootCountMod D N` and $r_D(n)$ is
`idealCount D n`. The Lean docstrings write $\rho(N)$ and $r(n)$, without the subscript, for
the same two counts; the tags (R0)–(R2), (I1)–(I3), (CF) and (5.1) that they cite are the
labelled facts and displays of the proof.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| A class is a root iff $N \mid g$ of its representative | `eval_map_poly_eq_zero_iff_dvd_normEval` | `IR` | **proved** (WP-E) |
| (R0), (R1), (R2) | `rootCountMod_eq_zero`, `rootCountMod_eq_one`, `rootCountMod_eq_two` | `IR` | **proved** (WP-E) |
| $\rho_D(p^0) = \rho_D(1) = 1$ | `rootCountMod_pow_zero` | `IR` | **proved** (WP-E) |
| A fundamental discriminant is $\equiv 0, 1 \pmod 4$ | `IsFundamentalDiscriminant.emod_four` | `Sym` | **proved** (WP-F) |
| The values of the symbol used in Step 1: at $p = 2$ by $D \bmod 8$; nonzero symbol $\Rightarrow p \nmid D$; for odd $p$, symbol $0 \iff p \mid D$ | `kroneckerAtPrime_two_eq_one_iff`, `kroneckerAtPrime_two_eq_neg_one_iff`, `kroneckerAtPrime_two_eq_zero_iff_of_emod_four`; `IsSplit.not_dvd`; `kroneckerAtPrime_eq_zero_iff_of_ne_two` | `Sym` | **proved** (WP-F) |
| Step 3(c), last step: $p^2 \nmid D$ for odd $p$ | `IsFundamentalDiscriminant.not_sq_dvd_of_ne_two` | `Sym` | **proved** (WP-F) |
| Step 0: (I1), (I2), (I3) | `four_mul_normEval`, `normEval_eq_mul_add`, `normEval_add` | `IR` | **proved** (WP-E) |
| Step 1(a) | `not_dvd_and_exists_dvd_normEval_of_kroneckerAtPrime_eq_one` | `RC` | **proved** (WP-E) |
| Step 1(b) | `not_dvd_normEval_of_kroneckerAtPrime_eq_neg_one` | `RC` | **proved** (WP-E) |
| Step 1(c) | `dvd_of_kroneckerAtPrime_eq_zero` | `RC` | **proved** (WP-E) |
| Step 2(a) | `not_dvd_two_mul_sub_of_dvd_normEval` | `RC` | **proved** (WP-E) |
| Step 2(b), (c) | `exists_dvd_normEval_pow_succ`, `exists_dvd_normEval_pow` | `RC` | **proved** (WP-E) |
| Step 2(d) | `dvd_normEval_pow_iff` | `RC` | **proved** (WP-E) |
| Step 2(e) | `rootCountMod_prime_pow_eq_two`, `rootCountMod_prime_pow_eq_zero` | `RC` | **proved** (WP-E) |
| Step 3(a) | `exists_dvd_normEval_of_dvd` | `RC` | **proved** (WP-E) |
| Step 3(b) | `dvd_two_mul_sub_of_dvd_normEval` ($p \mid 2a - D$), `dvd_sub_of_dvd_normEval`, `rootCountMod_prime_eq_one` | `RC` | **proved** (WP-E) |
| Step 3(c) | `not_sq_dvd_normEval`, `rootCountMod_prime_pow_eq_zero_of_dvd` | `RC` | **proved** (WP-E) |
| Step 4, split row | `rootCountMod_prime_pow_of_kroneckerAtPrime_eq_one` | `RC` | **proved** (WP-E, E1) |
| Step 4, inert row | `rootCountMod_prime_pow_of_kroneckerAtPrime_eq_neg_one` | `RC` | **proved** (WP-E, E1) |
| Step 4, ramified row | `rootCountMod_prime_of_kroneckerAtPrime_eq_zero`, `rootCountMod_prime_pow_of_kroneckerAtPrime_eq_zero` | `RC` | **proved** (WP-E, E1) |
| (CF), every prime | `idealCount_prime_pow_eq_sum_rootCount_of_prime` | `CanonicalForm/Count.lean` | **proved** (WP-C) |
| Step 5, split: count $= m+1$ | `maximalIdealCount_split` | `MC` | **proved** (WP-E, E2; frozen statement unchanged) |
| Step 5, inert: count $=$ `if Even m then 1 else 0` | `maximalIdealCount_inert` | `MC` | **proved** (WP-E, E2; frozen statement unchanged) |
| Step 5, ramified: count $= 1$ | `maximalIdealCount_ramified` | `MC` | **proved** (WP-E, E2; frozen statement unchanged) |

Notes. The three frozen statements take `IsFundamentalDiscriminant D` and
`kroneckerAtPrime D p = 1` / `-1` / `0` and count via `idealCount D (p ^ m)`; they carry no
sign hypothesis and admit $D = 1$. The parity split in the inert case is an if-then-else on
`Even m`; the uniform Kronecker-sum form (Step 6) is prose-level packaging of the three
declarations, not a fourth declaration. The reindexing (5.1) is carried by two private lemmas
of `MC` (`idealCount_prime_pow_two_mul`, `idealCount_prime_pow_two_mul_add_one`). Every
lemma of `IR` and `RC` except Step 3(c) and the higher-level ramified row of Step 4 is stated
for every integer $D \equiv 0, 1 \pmod 4$, fundamental or not (Remark 4). The facts about
the symbol and about fundamental discriminants are stated once, in `Sym`, and shared with
the proof of Theorem 3.1.2\* (`proofs/thm-3-1-2.md`, Step 4). The splitting
trichotomy of Remark 2, which the proof no longer uses, is formalized for odd $p$ in
`QuadraticOrder/Prime/{PolyMod,QuotientIso,Inert,Ramified,Split}.lean` (the formal home of
Proposition 3.2.1's content).

## References

- Thesis: C. Geiger, *Singular Moduli and the Ideal Class Group*, UW 2020 — §3.1, Proposition
  3.1.1 (statement p. 11, proof p. 12); the supporting Proposition 3.2.1 is §3.2, p. 14; the
  counting formula is Lemma 3.2.4 read as in §3.3, p. 18.
- `proofs/lem-3-2-4.md` — the counting formula (CF) for every prime (route R1).
- `WORKPLAN.md` §3, route R2; §6, WP-E.
- ERRATA.md, item E6.9 (scope: any quadratic field).
- [Neu99] J. Neukirch, *Algebraic Number Theory*, Springer GMW 322 — Ch. I §3 (Dedekind domains,
  unique factorization, to-contain-is-to-divide), §6 (ideal norm), §8 (splitting in extensions);
  used only in Remark 2.
- [Mar18] D. Marcus, *Number Fields*, 2nd ed., Springer — Ch. 3, in particular Theorem 25
  (explicit splitting laws in quadratic fields, the classical form of Steps T1–T2 of Remark 2).
- [Cox13] D. Cox, *Primes of the Form* $x^2 + ny^2$, 2nd ed., Wiley — §5.2–5.3 (orders, maximal
  order of a quadratic field, Kronecker symbol conventions).
