# thm-local-pair: The Hilbert symbol, and existence of matrix pairs with given invariants

## Statement

The tree count starts with two matrices. The valuation formula starts with three integers $d_1,d_2,x$. Can we find two integral matrices with those discriminants and that trace invariant? Put $4m=d_1d_2-x^2$. Under the hypotheses below, the answer is yes exactly when $(d_1,-m)_p=1$. Theorem 3 proves the criterion, and Corollary 4 uses it to turn the [tree count](thm-tree-dictionary.md) into a function of the three integers alone.

Let $p$ be a prime. For $\tau \in M_2(\mathbb{Z}_p)$, set
$\operatorname{disc}\tau := (\operatorname{tr}\tau)^2 - 4\det\tau$, and for
$\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$, set
$x(\tau_1, \tau_2) := 2\operatorname{tr}(\tau_1\tau_2) - \operatorname{tr}\tau_1\operatorname{tr}\tau_2$.
The pair $(\tau_1, \tau_2)$ *has invariants* $(d_1, d_2, x)$ if
$\operatorname{disc}\tau_1 = d_1$, $\operatorname{disc}\tau_2 = d_2$, and
$x(\tau_1, \tau_2) = x$.

> **Definition (the Hilbert symbol).** Let $a, b$ be nonzero integers, written
> $a = p^\alpha u$ and $b = p^\beta v$ with $p \nmid uv$. Put
> $$(a, b)_p := (-1)^{\alpha\beta(p-1)/2}\Bigl(\frac{u}{p}\Bigr)^{\beta}\Bigl(\frac{v}{p}\Bigr)^{\alpha}
> \qquad (p \text{ odd}),$$
> and for $p = 2$,
> $$(a, b)_2 := (-1)^{\epsilon(u)\epsilon(v) + \alpha\,\omega(v) + \beta\,\omega(u)},
>   \qquad \epsilon(u) = \frac{u - 1}{2},\quad \omega(u) = \frac{u^2 - 1}{8}.$$
>
> **Theorem 1 (the ternary criterion).** For nonzero integers $a, b$, $(a, b)_p = 1$ if
> and only if $z^2 = ax^2 + by^2$ has a nonzero solution $(x, y, z) \in \mathbb{Z}_p^3$.
>
> **Theorem 2 (a pair gives a zero).** Let $d_1, d_2, x, m \in \mathbb{Z}$ with
> $4m = d_1 d_2 - x^2$. Any pair $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ with invariants
> $(d_1, d_2, x)$ produces a nonzero solution $(X, Y, Z) \in \mathbb{Z}_p^3$ to
> $Z^2 = d_1 X^2 - m Y^2$.
>
> **Theorem 3 (existence of a pair).** Let $d_1, d_2, x, m \in \mathbb{Z}$ satisfy
> $d_1, d_2 \equiv 0$ or $1 \pmod 4$, $4m = d_1 d_2 - x^2$, $d_1 \neq 0$, and $m \neq 0$.
> A pair $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ with invariants $(d_1, d_2, x)$ exists if
> and only if $(d_1, -m)_p = 1$.
>
> **Corollary 4 (the local factor is the count).** Let $d_1, d_2 \equiv 0, 1 \pmod 4$,
> let $x \in \mathbb{Z}$ with $x^2 < d_1 d_2$ and $x \equiv d_1 d_2 \pmod 2$, and set
> $m = (d_1 d_2 - x^2)/4$. Write $N_p(m)$ for the factor of Definition 1 in
> [Question 3.0.1](q-3-0-1.md) ($0$ if $(d_1, -m)_p = -1$, otherwise
> $N_p(t_1, w_1;\, t_2, w_2;\, v_p(m))$), and let $c_p(d_1, d_2, x)$ be the number of
> common optimal vertices in $T_p$ of a pair with invariants $(d_1, d_2, x)$ (or $0$ if
> none exists). Then:
>
> 1. $c_p(d_1, d_2, x)$ does not depend on the pair chosen;
> 2. a pair with invariants $(d_1, d_2, x)$ exists iff $(d_1, -m)_p = 1$;
> 3. $c_p(d_1, d_2, x) = N_p(m)$.

## Role in the development

The Hilbert symbol and the tree answer different questions. The first decides whether there is a pair at all. For a pair that exists, the [common vertex theorem](thm-global-count.md) counts the vertices where both embeddings are optimal. This explains the two steps in [Definition 1](q-3-0-1.md), including the zero assigned when the pair does not exist.

Theorem 1 checks Serre's ternary criterion ([Se], Ch. III, Thm. 1) for the explicit symbol used in Theorem F. We then have to turn a solution into two integral matrices. Dividing a scaled pair by powers of $p$ might introduce denominators. The descent in Section 7 changes the lattice so that both matrices stay integral.

## Proof

Throughout, $p$ is prime and "unit" means element of $\mathbb{Z}_p^\times$. Say
**$(a, b)$ has a zero** if $z^2 = ax^2 + by^2$ admits a nonzero solution $(x, y, z)$ in
$\mathbb{Z}_p^3$.

### 1. Zeros: formal properties

- **(1.1)** $(a, b)$ has a zero iff $(b, a)$ has one (swap $x, y$).
- **(1.2)** For $c \neq 0$, $(ac^2, b)$ has a zero iff $(a, b)$ has one: send $(x, y, z)$
  for $(ac^2, b)$ to $(cx, y, z)$, and $(x, y, z)$ for $(a, b)$ to $(x, cy, cz)$.
- **(1.3)** For $a \neq 0$, $(a, b)$ has a zero iff $(a, -ab)$ has one: $z^2 = ax^2 + by^2$
  rewrites as $(ax)^2 = az^2 + (-ab)y^2$, sending $(x, y, z)$ to $(z, y, ax)$; applying
  this twice lands in $(a, a^2 b)$, reducing to $(a, b)$ via (1.1)-(1.2).
- **(1.4)** If $a = t^2$ is a square in $\mathbb{Z}_p$, take $(1, 0, t)$.
- **(1.5)** Any zero $(x, y, z)$ can be made *primitive* ($p$ does not divide all three
  coordinates) by dividing by the maximal $p^n$ dividing $x, y, z$.

### 2. Squares in $\mathbb{Z}_p$

By Hensel's lemma on $F(T) = T^2 - u$ ($|F(t_0)|_p < |F'(t_0)|_p^2$):
**(2.1)** for odd $p$, if $u$ is a nonzero square modulo $p$, then $u$ is a square in
$\mathbb{Z}_p$ (starting at a root mod $p$, where $F'(t_0) = 2t_0$ is a unit);
**(2.2)** for $p = 2$, if $u \equiv 1 \pmod 8$, then $u$ is a square in $\mathbb{Z}_2$
(taking $t_0 = 1$, since $|1 - u|_2 \le 1/8 < 1/4 = |2|_2^2$).

### 3. Odd $p$

Let $p$ be odd and $u, v \in \mathbb{Z}_p^\times$.

**(3.1)** *$(u, v)$ has a zero.* On $\mathbb{F}_p$, $\bar u T^2$ and $1 - \bar v T^2$
each take $(p + 1)/2$ values and must intersect, giving $ux^2 + vy^2 \equiv 1 \pmod p$,
which is a square $z^2$ in $\mathbb{Z}_p$ by (2.1).

**(3.2)** *$(pu, v)$ has a zero iff $v$ is a square modulo $p$.* Sufficiency uses (2.1),
(1.4), and (1.1). Necessity: in a primitive zero $z^2 = pux^2 + vy^2$, $p \mid y$ forces
$p \mid z$ and $p^2 \mid pux^2$, hence $p \mid x$ (contradiction); thus $y$ is a unit and
$\bar v = (\bar z/\bar y)^2$.

**(3.3)** *$(pu, pv)$ has a zero iff $-uv$ is a square modulo $p$.* By (1.3), (1.2), and
(1.1), $(pu, pv)$ reduces to $(pu, -p^2 uv)$ and then $(pu, -uv)$, handled by (3.2).

### 4. The prime $2$

Let $u, v \in \mathbb{Z}_2^\times$. Every unit square in $\mathbb{Z}_2$ is $\equiv 1 \pmod 8$
(since $(1 + 2t)^2 = 1 + 4t(t+1)$), so any square in $\mathbb{Z}_2$ is $\equiv 0, 1, 4 \pmod 8$.

**(4.1)** *$(u, v)$ has a zero iff $u \equiv 1$ or $v \equiv 1 \pmod 4$.* Assuming
$u \equiv 1 \pmod 4$, either $u \equiv 1 \pmod 8$ ($u$ is a square by (2.2)), or
$u \equiv 5 \pmod 8$, in which case $u + 4v \equiv 1 \pmod 8$ is $z^2$, giving $(1, 2, z)$.
Conversely, if $u \equiv v \equiv 3 \pmod 4$, then $x^2 + y^2 + z^2 \equiv 0 \pmod 4$
forces all three squares $\equiv 0 \pmod 4$, violating primitivity.

**(4.2)** *$(2u, v)$ has a zero iff $v \equiv 1$ or $v \equiv 1 - 2u \pmod 8$.* If
$v \equiv 1 \pmod 8$, $v$ is a square; if $v \equiv 1 - 2u \pmod 8$, $2u + v = z^2$ gives
$(1, 1, z)$. Conversely, in a primitive zero $z^2 = 2ux^2 + vy^2$, $y$ even forces $z$ even
and $4 \mid 2ux^2$, hence $x$ even (impossible); thus $y$ and $z$ are units, giving
$1 \equiv 2ux^2 + v \pmod 8$ with $2ux^2 \equiv 0$ or $2u \pmod 8$.

**(4.3)** *$(2u, 2v)$ has a zero iff $-uv \equiv 1$ or $-uv \equiv 1 - 2u \pmod 8$.*
Reduce to $(2u, -uv)$ via (1.1)-(1.3) and apply (4.2).

### 5. Proof of Theorem 1

Writing $a = p^\alpha u$ and $b = p^\beta v$ with $p \nmid uv$, let $i, j \in \{0, 1\}$
be the parities of $\alpha, \beta$. By (1.1)-(1.2), $(a, b)$ has a zero iff $(p^i u, p^j v)$
has one, and the symbol depends only on $i, j, u, v$. For odd $p$, (3.1)-(3.3) match the
Legendre-symbol formula directly across the four cases of $(i, j)$ (using
$\bigl(\frac{-1}{p}\bigr) = (-1)^{(p-1)/2}$ for $i = j = 1$). For $p = 2$,
$\epsilon(u)$ is even iff $u \equiv 1 \pmod 4$ and $\omega(u)$ is even iff
$u \equiv \pm 1 \pmod 8$; checking parity of
$\epsilon(u)\epsilon(v) + i\,\omega(v) + j\,\omega(u)$ on each $(i, j)$ yields
(4.1) when $i = j = 0$, $v \equiv 1, 7 \pmod 8$ ($u \equiv 1 \pmod 4$) or
$v \equiv 1, 3 \pmod 8$ ($u \equiv 3 \pmod 4$) matching (4.2) when $i + j = 1$, and
$u + v \equiv 0, 2 \pmod 8$ (equivalent to $-uv \equiv 1$ or $1 - 2u \pmod 8$ upon
multiplying by $u$) matching (4.3) when $i = j = 1$. $\square$

### 6. Proof of Theorem 2

For $\tau_1 = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$,
$\tau_2 = \begin{pmatrix} a & b \\ c & e \end{pmatrix}$, and $h = A - D$, $h' = a - e$,
direct calculation gives
$$\operatorname{disc}\tau_1 = h^2 + 4BC, \qquad \operatorname{disc}\tau_2 = h'^2 + 4bc, \qquad
  x(\tau_1, \tau_2) = hh' + 2(Bc + Cb). \tag{6.1}$$
Expanding $d_1(Ch' - hc)^2 - (d_1 c - xC)^2$ and substituting
$h^2 - d_1 = -4BC$ and $x - hh' = 2(Bc + Cb)$ yields
$$(d_1 c - xC)^2 = d_1\,(Ch' - hc)^2 - m\,(2C)^2. \tag{6.3}$$
(Conceptually, $E = 2\tau_1 - \operatorname{tr}\tau_1$ and
$J = d_1(2\tau_2 - \operatorname{tr}\tau_2) - xE$ satisfy $E^2 = d_1$ and $J^2 = 4md_1$,
and (6.3) compares their lower-left entries.) Swapping $B \leftrightarrow C$ and
$b \leftrightarrow c$ gives the transposed identity $(d_1 b - xB)^2 = d_1(Bh' - hb)^2 - m(2B)^2$
(6.4). Thus $(Ch' - hc, 2C, d_1 c - xC)$ solves $Z^2 = d_1 X^2 - m Y^2$ if $C \neq 0$,
$(Bh' - hb, 2B, d_1 b - xB)$ solves it if $B \neq 0$, and $(1, 0, h)$ solves it if
$B = C = 0$ (as $d_1 = h^2$). $\square$

### 7. Proof of Theorem 3

Necessity follows from Theorems 2 and 1. Conversely, given a zero of $(d_1, -m)$, we
construct a matrix pair scaled by squares and then descend one factor $p^2$ at a time,
using the symmetry $x(\tau_1, \tau_2) = x(\tau_2, \tau_1)$, transposition invariance, and
scaling $\operatorname{disc}(s\tau) = s^2\operatorname{disc}\tau$,
$x(s\tau_1, \tau_2) = s\,x(\tau_1, \tau_2)$.

**(7.1) A pair with invariants $(c_1^2 d_1, c_2^2 d_2, c_1c_2x)$.** The first step is to find $r,s,c$ with $r^2-d_1s^2=4md_1c^2$ and $c\ne 0$. If $Y\ne 0$, multiplying $d_1X^2-Z^2=mY^2$ by $4d_1$ gives $(r,s,c)=(2d_1X,2Z,Y)$. If $Y=0$, that choice would give $c=0$. Instead use $Z^2=d_1X^2\ne 0$ and $(1+m)^2-(m-1)^2=4m$. Taking $(r,s,c)=(Z^2(1+m),XZ(m-1),XZ)$ gives the required identity.

With this choice, setting
$$\tau_1 = \begin{pmatrix} 0 & d_1 \\ 1 & 0 \end{pmatrix}, \qquad
  \tau_2 = \begin{pmatrix} r & d_1(cx - s) \\ cx + s & -r \end{pmatrix}$$
yields invariants $(4d_1, (2c d_1)^2 d_2, 4c d_1 x)$ by (6.1).

**(7.2) Congruences.** Let $C(d, D, x)$ mean $d \equiv 0, 1 \pmod{4\mathbb{Z}_p}$ and
$x \equiv dD \pmod{2\mathbb{Z}_p}$ (vacuous for odd $p$). Whenever $C(d, D, x)$ holds,
$C(p^2 d, D, px)$ and $C(d, p^2 D, px)$ hold as well.

**(7.3) The descent step.** Suppose $\operatorname{disc}\tau_1=p^2d$, $x(\tau_1,\tau_2)=px$ and $C(d,\operatorname{disc}\tau_2,x)$. A scalar shift of either matrix leaves all three invariants unchanged. Thus we may divide the first matrix by $p$ as soon as its off-diagonal entries and the difference of its diagonal entries are multiples of $p$. The difficulty is to arrange this by a change of basis that keeps the second matrix integral. Write $h=A-D$ and $h'=a-e$. The given identities are
$$h^2+4BC=p^2d,\qquad hh'+2(Bc+Cb)=px,\qquad h'^2+4bc=d_2.$$

- *Case 1 ($p \mid B, C$):* $p \mid A - D$, and $\tau_1' = \begin{pmatrix} (A - D)/p & B/p \\ C/p & 0 \end{pmatrix}$,
  $\tau_2' = \tau_2$ give $(d, d_2, x)$.
- *Case 2.* Suppose $C$ is a unit. Conjugate both matrices by $U=\bigl(\begin{smallmatrix}p&\mu\\0&1\end{smallmatrix}\bigr)$, replacing each $\tau$ by $U^{-1}\tau U$. For the first matrix the three entries of interest become
  $$
    h-2C\mu,\qquad (B+h\mu-C\mu^2)/p,\qquad pC.
  $$
  To make the first of these divisible by $p$, choose $\rho\in\{0,1\}$ with $4\mid\rho^2-d$ and solve $2C\mu=h+p\rho$. Set $4Ck=\rho^2-d$. The discriminant identity then gives $B+h\mu-C\mu^2=-p^2 k$. A scalar shift followed by division by $p$ now gives the triple $(-\rho,-k,C)$.

  The only possible denominator in the second matrix occurs in $G=(b+h'\mu-c\mu^2)/p$. Substituting the expression for $B$ into the mixed identity gives
  $$
    2C(b+h'\mu-c\mu^2)=p(x+\rho h'-2c\rho\mu+2cpk).
  $$
  Thus $G=C^{-1}(w-c\rho\mu+cpk)$ with $2w=x+\rho h'$. At $p=2$ we need to check both divisions by $2$. The first discriminant identity makes $h$ even, and $x\equiv d d_2\equiv\rho h'^2\pmod 2$ gives $x+\rho h'\equiv0\pmod 2$. Hence $\mu,w$ and $G$ are integral at every prime.

  The second triple is $(h'-2\mu c,G,pc)$. Simultaneous conjugation and the scalar shift preserve the invariants. Dividing the first matrix by $p$ changes them to $(d,d_2,x)$ as required. The corresponding matrices are
  $$\tau_1'=\begin{pmatrix}-\rho&-k\\ C&0\end{pmatrix},\qquad
    \tau_2'=\begin{pmatrix}a-\mu c&G\\pc&c\mu+e\end{pmatrix}.$$
- *Case 3 ($B \in \mathbb{Z}_p^\times$):* Transpose, apply Case 2, and transpose back.

**(7.4) Removing the squares.** Given invariants $(c_1^2 d_1, c_2^2 d_2, c_1 c_2 x)$ with
$C(d_1, d_2, x)$ and $C(d_2, d_1, x)$, write $c_i = p^{k_i} u_i$ ($u_i \in \mathbb{Z}_p^\times$),
divide out $u_i$, and by (7.2) iterate (7.3) $k_1$ times in the first variable and then
$k_2$ times in the second to reach invariants $(d_1, d_2, x)$.

Under Theorem 3, $(d_1, -m)_p = 1$ gives a zero by Theorem 1, (7.1) builds a pair up to
squares, and $x \equiv x^2 = d_1 d_2 - 4m \equiv d_1 d_2 \pmod 2$ checks $C(d_1, d_2, x)$
and $C(d_2, d_1, x)$ so (7.4) finishes the proof. $\square$

### 8. Proof of Corollary 4

Because $x^2 < d_1 d_2$ and $x \equiv d_1 d_2 \pmod 2$, $m = (d_1 d_2 - x^2)/4$ is a positive
integer and $d_1 \neq 0$, so Theorems 2 and 3 apply. Part (2) is Theorem 3. For any pair
$(\tau_1, \tau_2)$ with invariants $(d_1, d_2, x)$, we get $(d_1, -m)_p = 1$, and
Theorem 2 of the [global valuation formula](thm-global-count.md) identifies its common optimal vertex count with
$N_p(m)$ independently of the pair; when no pair exists, both $c_p$ and $N_p(m)$ vanish.
$\square$

Applied at every $p \neq \ell$ for a supersingular index $\tilde x$ (where
$(d_1, -m)_p = 1$), Corollary 4(2) supplies the matrices requested by `(F3)` in
the [global valuation formula](thm-global-count.md), proving unconditionally that a consistent system of inputs
satisfying `(F1)`-`(F4)` exists for all $d_1, d_2 \equiv 0, 1 \pmod 4$ and every prime
$\ell$ (without saying anything about $J(d_1, d_2)$).

## Remarks

- Theorem 2 needs neither $d_1 \neq 0$ nor $m \neq 0$; Theorem 3 uses both through
  Theorem 1, and $d_1 \neq 0$ again in (7.1).
- The descent proof stays entirely inside $M_2(\mathbb{Z}_p)$, avoiding any embedding of
  $\mathbb{Z}_p[\tau_1, \tau_2]$ in $M_2(\mathbb{Q}_p)$ or conjugation along the tree;
  step (7.3) is one edge of that conjugation written out in coordinates.
- When $p$ is odd, the congruences $d_i \equiv 0, 1 \pmod 4$ are unnecessary and are kept
  solely to match the global discriminant hypothesis of Theorem F.

## Evidence

`scripts/audit_hilbert_symbol.py` compares the explicit formula for $(a, b)_p$ against a
Hensel-lifted modular search for primitive solutions to $z^2 \equiv ax^2 + by^2 \pmod{p^N}$
($N = 2\max(v_p(a), v_p(b)) + 2v_p(2) + 1$), covering all nonzero integer pairs $(a, b)$
in a box with zero disagreements across 36,400 pairs:

| $p$ | box | pairs | symbol $+1$ | symbol $-1$ | with $p \mid ab$ |
|---|---|---|---|---|---|
| 2 | $\lvert a\rvert, \lvert b\rvert \le 40$ | 6400 | 3932 | 2468 | 4800 |
| 3 | $\le 40$ | 6400 | 5000 | 1400 | 3484 |
| 5 | $\le 40$ | 6400 | 5408 | 992 | 2304 |
| 7 | $\le 50$ | 10000 | 8872 | 1128 | 2604 |
| 11 | $\le 30$ | 3600 | 3368 | 232 | 464 |
| 13 | $\le 30$ | 3600 | 3384 | 216 | 464 |

## Appendix: Lean correspondence

All declarations below are proved in namespace `QuadraticOrder` under
`singular_moduli/QuadraticOrder/Extensions/`. `hilbertSym` is defined in
`GlobalFormula.lean`. Note that `(7.3)` operates on triples `(h, B, C)` via `existsPair_iff`,
`C(d, D, x)` is written directly via divisibility by `4` and `2` in `ℤ_[p]`, and
`localCount` uses Classical choice on `Nonempty (LocalPair p d₁ d₂ x)`.

| Statement | Lean | File |
|---|---|---|
| "$(a, b)$ has a zero", (1.1)-(1.5) | `HasZero`, `hasZero_comm`, `hasZero_mul_sq_left`, `hasZero_mul_sq_right`, `HasZero.neg_mul`, `hasZero_neg_mul_iff`, `HasZero.of_isSquare_left`, `HasZero.of_isSquare_right`, `HasZero.exists_primitive`, `HasZero.exists_primitive_two` | `HilbertSymbol/Zero.lean`, `HilbertSymbol/Two.lean` |
| (2.1)-(2.2) squares in $\mathbb{Z}_p$ | `isSquare_of_isSquare_toZMod`, `isSquare_of_eight_dvd_sub_one` | `HilbertSymbol/Zero.lean` |
| Section 3 (odd $p$) | `hasZero_of_isUnit`, `hasZero_p_mul_iff`, `hasZero_p_mul_p_mul_iff`, `hilbertSym_eq_one_iff_of_ne_two`, `hilbertSym_of_ne_two` | `HilbertSymbol/Odd.lean` |
| Section 4 ($p = 2$) | `exists_sq_residue`, `four_dvd_add_one_of_isUnit`, `HasZero.of_four_dvd_sub_one`, `hasZero_iff_of_isUnit`, `hasZero_two_mul_iff`, `hasZero_two_mul_two_mul_iff`, `eps_even_iff`, `omega_even_iff`, `exponent_even_iff`, `hilbertSym_two`, `hilbertSym_two_eq_one_iff` | `HilbertSymbol/Two.lean` |
| **Theorem 1** | `hilbertSym_eq_one_iff`, `hilbertSym_eq_one_iff_hasZero` (`eq_pow_primeVal_mul`, `not_dvd_div_pow_primeVal`, `hasZero_intCast_iff`) | `HilbertSymbol.lean`, `HilbertSymbol/Zero.lean` |
| (6.1), (6.3), (6.4), **Theorem 2** | `matrixDisc_eq_entries`, `pairInvariant_eq_entries`, `sq_eq_of_entries`, `HasInvariants.exists_zero`, `hilbertSym_eq_one_of_hasInvariants` | `LatticeTree/PairDescent.lean`, `LatticeTree/LocalPair.lean` |
| `ExistsPair` and descent (7.1)-(7.4) | `ExistsPair`, `existsPair_iff`, `existsPair_intCast_iff`, `ExistsPair.symm`, `ExistsPair.of_isUnit_mul`, `exists_sq_sub_eq`, `existsPair_of_zero`, `two_dvd_of_ne_two`, `four_dvd_of_ne_two`, `two_dvd_natCast_mul`, `four_dvd_natCast_sq_mul`, `two_dvd_of_two_dvd_sq`, `two_dvd_sq_add_self`, `exists_coords_of_isUnit`, `ExistsPair.descent`, `ExistsPair.descent_pow`, `ExistsPair.of_mul_sq` | `LatticeTree/PairDescent.lean` |
| **Theorem 3** | `exists_hasInvariants_of_exists_zero`, `exists_hasInvariants_iff` | `LatticeTree/LocalPair.lean` |
| **Corollary 4** | `HasInvariants.hilbertSym_eq_one`, `exists_hasInvariants_iff_of_mem_admissibleX`, `nonempty_localPair_iff`, `HasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt_of_mem_admissibleX`, `LocalPair.optimalCount_eq_localFactorAt_of_mem_admissibleX`, `localFactorAt_eq_zero_of_isEmpty`, `localCount`, `LocalPair.optimalCount_eq_localCount`, `localCount_eq_localFactorAt` | `LocalCount.lean` |
| `(F1)`-`(F4)` consistency | `TheoremFInputs.nonempty` | `LocalCount.lean` |

## References

- [Se] J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer
  1973: Ch. II §2 (squares in $\mathbb{Q}_p$), Ch. III §1 (the Hilbert symbol, Thm. 1).
