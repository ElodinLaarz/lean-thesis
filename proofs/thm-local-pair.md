# thm-local-pair — The Hilbert symbol, and when a pair of matrices with given invariants exists

**Result class:** research layer, part of the answer to Question 3.0.1
(`proofs/q-3-0-1.md`, Definition 1: the condition $(d_1, -m_x)_p = 1$ in the local factor
$N_p(m_x)$). Not a statement of the thesis.

**Status.** Theorems 1, 2 and 3 and Corollary 4 are proved in Lean, for every prime
including $2$; see the table at the end.

## Statement

Let $p$ be a prime. For $\tau \in M_2(\mathbb{Z}_p)$ let
$\operatorname{disc}\tau = (\operatorname{tr}\tau)^2 - 4\det\tau$, and for
$\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ let
$x(\tau_1, \tau_2) = 2\operatorname{tr}(\tau_1\tau_2) - \operatorname{tr}\tau_1\operatorname{tr}\tau_2$,
as in `proofs/thm-tree-dictionary.md`. The pair $(\tau_1, \tau_2)$ *has invariants*
$(d_1, d_2, x)$ if $\operatorname{disc}\tau_1 = d_1$, $\operatorname{disc}\tau_2 = d_2$ and
$x(\tau_1, \tau_2) = x$.

> **Definition (the symbol).** Let $a, b$ be nonzero integers, and write $a = p^\alpha u$,
> $b = p^\beta v$ with $u, v$ prime to $p$. For odd $p$,
> $$(a, b)_p := (-1)^{\alpha\beta(p-1)/2}\Bigl(\frac{u}{p}\Bigr)^{\beta}\Bigl(\frac{v}{p}\Bigr)^{\alpha},$$
> and for $p = 2$,
> $$(a, b)_2 := (-1)^{\varepsilon(u)\varepsilon(v) + \alpha\,\omega(v) + \beta\,\omega(u)},
>   \qquad \varepsilon(u) = \frac{u - 1}{2},\quad \omega(u) = \frac{u^2 - 1}{8}.$$
>
> **Theorem 1 (the criterion).** Let $a, b$ be nonzero integers. Then $(a, b)_p = 1$ if
> and only if the equation $z^2 = ax^2 + by^2$ has a solution
> $(x, y, z) \ne (0, 0, 0)$ in $\mathbb{Z}_p$.
>
> **Theorem 2 (a pair gives a zero).** Let $d_1, d_2, x, m$ be integers with
> $4m = d_1d_2 - x^2$. If a pair of matrices
> $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ has invariants $(d_1, d_2, x)$, then the equation
> $Z^2 = d_1X^2 - mY^2$ has a solution $(X, Y, Z) \ne (0, 0, 0)$ in $\mathbb{Z}_p$.
>
> **Theorem 3 (existence).** Let $d_1, d_2, x, m$ be integers with
> $d_1, d_2 \equiv 0$ or $1 \pmod 4$, $4m = d_1d_2 - x^2$, $d_1 \ne 0$ and $m \ne 0$. Then
> a pair of matrices $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ with invariants
> $(d_1, d_2, x)$ exists if and only if $(d_1, -m)_p = 1$.
>
> **Corollary 4 (the local factor is the count).** Let $d_1, d_2$ be integers with
> $d_1, d_2 \equiv 0$ or $1 \pmod 4$, let $x$ be an integer with $x^2 < d_1d_2$ and
> $x \equiv d_1d_2 \pmod 2$, and put $m = (d_1d_2 - x^2)/4$. Let $N_p(m)$ be the factor of
> Definition 1 of `proofs/q-3-0-1.md`: it is $0$ if $(d_1, -m)_p = -1$, and otherwise it
> is $N_p(t_1, w_1;\, t_2, w_2;\, v_p(m))$ for the local data $(t_i, w_i)$ of $d_i$ at
> $p$. Let $c_p(d_1, d_2, x)$ be the number of vertices of the tree of $\mathbb{Z}_p$ at
> which both matrices of a pair with invariants $(d_1, d_2, x)$ are optimally embedded,
> and $0$ if there is no such pair. Then:
>
> 1. the number of common optimal vertices is the same for every pair with invariants
>    $(d_1, d_2, x)$, so $c_p(d_1, d_2, x)$ does not depend on the pair;
> 2. a pair with invariants $(d_1, d_2, x)$ exists if and only if $(d_1, -m)_p = 1$;
> 3. $c_p(d_1, d_2, x) = N_p(m)$.

## Role in the development

Definition 1 of `proofs/q-3-0-1.md` puts $N_p(m_x) = 0$ when $(d_1, -m_x)_p = -1$, and
otherwise lets $N_p(m_x)$ be a count of vertices of the tree. The corollary of
`proofs/thm-tree-dictionary.md` (*In terms of $(d_1, d_2, x)$*) shows that this count is
the number of vertices at which both matrices of any pair with invariants
$(d_1, d_2, x)$ are optimally embedded. Theorem 3 supplies the other half: such a pair
exists exactly when the symbol is $1$. So the number $N_p(m_x)$ of Definition 1, the
condition on the symbol included, is the number of common optimal vertices of every pair
with invariants $(d_1, d_2, x)$, and it is $0$ exactly when there is no pair or the count
of the tree is $0$. This is Corollary 4. It turns the factor $N_p(m_x)$, which is defined
by a formula and computed by a program, into a number defined without any formula.

Theorem 1 is the classical description of the Hilbert symbol ([Se], Ch. III, Thm. 1); it
is proved here for the symbol defined by the explicit formulas, because those are the
formulas that the right-hand side of Theorem F of `proofs/q-3-0-1.md` evaluates.

## Proof

Throughout, $p$ is a prime, and "unit" means unit of $\mathbb{Z}_p$: an element not
divisible by $p$. For $a, b \in \mathbb{Z}_p$ we say that **$(a, b)$ has a zero** if
there are $x, y, z \in \mathbb{Z}_p$, not all zero, with $z^2 = ax^2 + by^2$.

### 1. Zeros: formal properties

**(1.1)** *$(a, b)$ has a zero if and only if $(b, a)$ has one.* Exchange $x$ and $y$.

**(1.2)** *Let $c \ne 0$. Then $(ac^2, b)$ has a zero if and only if $(a, b)$ has one.*
If $z^2 = ac^2x^2 + by^2$, then $(cx, y, z)$ is a zero of $(a, b)$; it is not
$(0, 0, 0)$ because $c \ne 0$. If $z^2 = ax^2 + by^2$, then
$(cz)^2 = ac^2x^2 + b(cy)^2$, and $(x, cy, cz) \ne (0, 0, 0)$.

**(1.3)** *Let $a \ne 0$. Then $(a, b)$ has a zero if and only if $(a, -ab)$ has one.*
If $z^2 = ax^2 + by^2$, then $(ax)^2 = a(z^2 - by^2) = az^2 + (-ab)y^2$, so $(z, y, ax)$
is a zero of $(a, -ab)$, and it is not $(0, 0, 0)$ because $a \ne 0$. This proves one
implication for every $b$. Applied to $-ab$ in place of $b$ it shows that a zero of
$(a, -ab)$ gives a zero of $(a, a^2b)$, hence one of $(a, b)$ by (1.1) and (1.2).

**(1.4)** *If $a$ is a square in $\mathbb{Z}_p$, then $(a, b)$ has a zero.* If $a = t^2$,
take $(x, y, z) = (1, 0, t)$.

**(1.5)** *If $(a, b)$ has a zero, it has a zero $(x, y, z)$ in which $x, y, z$ are not
all divisible by $p$.* We call such a zero **primitive**. Let $(x, y, z)$ be a zero. One
of the three coordinates is not zero, so the exponents $n$ with $p^n \mid x, y, z$ are
bounded; let $n$ be the largest. Then $(x/p^n, y/p^n, z/p^n)$ is a zero, because the
equation is homogeneous, and $p$ does not divide all three of its coordinates.

### 2. Squares in $\mathbb{Z}_p$

Hensel's lemma: if $F \in \mathbb{Z}_p[T]$ and $t_0 \in \mathbb{Z}_p$ satisfy
$|F(t_0)|_p < |F'(t_0)|_p^2$, then $F$ has a root in $\mathbb{Z}_p$.

**(2.1)** *Let $p$ be odd and let $u \in \mathbb{Z}_p$. If the class of $u$ modulo $p$ is
a nonzero square, then $u$ is a square in $\mathbb{Z}_p$.* Choose $t_0$ with
$t_0^2 \equiv u \pmod p$; it is a unit. For $F = T^2 - u$ we have $|F(t_0)|_p < 1$, and
$F'(t_0) = 2t_0$ is a unit because $p$ is odd. Hensel's lemma gives a root.

**(2.2)** *Let $u \in \mathbb{Z}_2$ with $u \equiv 1 \pmod 8$. Then $u$ is a square in
$\mathbb{Z}_2$.* For $F = T^2 - u$ and $t_0 = 1$ we have $|F(1)|_2 = |1 - u|_2 \le 1/8$
and $|F'(1)|_2^2 = |2|_2^2 = 1/4$.

### 3. Odd $p$

In this section $p$ is odd and $u, v$ are units.

**(3.1)** *$(u, v)$ has a zero.* The polynomials $\bar u T^2$ and $1 - \bar v T^2$ each
take $(p + 1)/2$ values on $\mathbb{F}_p$, so they have a common value: there are
$\bar x, \bar y \in \mathbb{F}_p$ with $\bar u \bar x^2 + \bar v \bar y^2 = 1$. Lift them
to $x, y \in \mathbb{Z}_p$. Then $ux^2 + vy^2 \equiv 1 \pmod p$, so $ux^2 + vy^2 = z^2$
for some $z$ by (2.1), and $z \ne 0$.

**(3.2)** *$(pu, v)$ has a zero if and only if $v$ is a square modulo $p$.* If $v$ is a
square modulo $p$, it is a square in $\mathbb{Z}_p$ by (2.1), and $(v, pu)$ has a zero by
(1.4); use (1.1). Conversely let $z^2 = pux^2 + vy^2$ be a primitive zero (1.5). Suppose
$p \mid y$. Then $p \mid z^2$, so $p \mid z$; then $p^2$ divides $z^2 - vy^2 = pux^2$, so
$p \mid ux^2$ and $p \mid x$, against primitivity. Hence $y$ is a unit, and modulo $p$
the equation reads $\bar z^2 = \bar v \bar y^2$: the class of $v$ is the square of
$\bar z/\bar y$.

**(3.3)** *$(pu, pv)$ has a zero if and only if $-uv$ is a square modulo $p$.* By (1.3),
$(pu, pv)$ has a zero if and only if $(pu, -p^2uv)$ has one; by (1.2) and (1.1) this is
so if and only if $(pu, -uv)$ has one; and $-uv$ is a unit, so (3.2) applies.

### 4. The prime $2$

In this section $p = 2$ and $u, v$ are units of $\mathbb{Z}_2$. We use that an element of
$\mathbb{Z}_2$ is even or differs from $1$ by an even element, and that the square of a
unit is $\equiv 1 \pmod 8$: $(1 + 2t)^2 = 1 + 4t(t + 1)$ and $t(t + 1)$ is even.

**(4.1)** *$(u, v)$ has a zero if and only if $u \equiv 1$ or $v \equiv 1 \pmod 4$.*
Suppose $u \equiv 1 \pmod 4$; the case of $v$ follows by (1.1). Then $u \equiv 1$ or
$5 \pmod 8$. If $u \equiv 1 \pmod 8$, then $u$ is a square by (2.2), and (1.4) applies.
If $u \equiv 5 \pmod 8$, then $u + 4v \equiv 5 + 4 \equiv 1 \pmod 8$ because $v$ is odd,
so $u + 4v = z^2$ by (2.2), and $(1, 2, z)$ is a zero. Conversely let
$z^2 = ux^2 + vy^2$ be a primitive zero. The square of an element of $\mathbb{Z}_2$ is
$\equiv 1 \pmod 4$ if the element is a unit and $\equiv 0 \pmod 4$ if it is even. If
$u \equiv v \equiv 3 \pmod 4$, the equation gives $x^2 + y^2 + z^2 \equiv 0 \pmod 4$ with
each term $0$ or $1$, so all three squares are $\equiv 0$ and $x, y, z$ are even: a
contradiction. Since $u$ and $v$ are odd, one of them is $\equiv 1 \pmod 4$.

**(4.2)** *$(2u, v)$ has a zero if and only if $v \equiv 1$ or $v \equiv 1 - 2u \pmod 8$.*
If $v \equiv 1 \pmod 8$, then $v$ is a square, and (1.4), (1.1) apply. If
$v \equiv 1 - 2u \pmod 8$, then $2u + v = z^2$ by (2.2), and $(1, 1, z)$ is a zero.
Conversely let $z^2 = 2ux^2 + vy^2$ be a primitive zero. Suppose $y$ is even. Then $z^2$
is even, so $z$ is even; then $4$ divides $z^2 - vy^2 = 2ux^2$, so $x$ is even, against
primitivity. Hence $y$ is a unit, and then $z^2 = 2ux^2 + vy^2$ is odd, so $z$ is a unit.
Modulo $8$ we get $1 \equiv 2ux^2 + v$. A square is $\equiv 0, 1$ or $4 \pmod 8$, so
$2ux^2 \equiv 0$ or $2u \pmod 8$, and $v \equiv 1$ or $1 - 2u \pmod 8$.

**(4.3)** *$(2u, 2v)$ has a zero if and only if $-uv \equiv 1$ or
$-uv \equiv 1 - 2u \pmod 8$.* As in (3.3): by (1.3), (1.2) and (1.1), $(2u, 2v)$ has a
zero if and only if $(2u, -uv)$ has one, and (4.2) applies to the unit $-uv$.

### 5. Proof of Theorem 1

Write $a = p^\alpha u$ and $b = p^\beta v$ with $u, v$ integers prime to $p$, and let
$i, j \in \{0, 1\}$ be the residues of $\alpha, \beta$ modulo $2$. Since
$p^\alpha = p^i (p^{(\alpha - i)/2})^2$, (1.2) and (1.1) show that $(a, b)$ has a zero if
and only if $(p^iu, p^jv)$ has one. The symbol $(a, b)_p$ also depends only on $i$, $j$,
$u$ and $v$: the exponents $\alpha, \beta$ enter its definition only through their
parities. There are four cases, and in each we compare the value of the symbol with the
criterion of Section 3 or 4.

*Odd $p$.* The Legendre symbols of $u$ and $v$ are $\pm 1$, and a Legendre symbol is $1$
exactly when its argument is a square modulo $p$.

- $i = j = 0$: the symbol is $1$, and $(u, v)$ has a zero by (3.1).
- $i = 1$, $j = 0$: the symbol is $\bigl(\frac{v}{p}\bigr)$, and $(pu, v)$ has a zero if
  and only if $v$ is a square modulo $p$ by (3.2).
- $i = 0$, $j = 1$: the symbol is $\bigl(\frac{u}{p}\bigr)$; use (1.1) and (3.2).
- $i = j = 1$: the symbol is
  $(-1)^{(p-1)/2}\bigl(\frac{u}{p}\bigr)\bigl(\frac{v}{p}\bigr) = \bigl(\frac{-uv}{p}\bigr)$,
  because $\bigl(\frac{-1}{p}\bigr) = (-1)^{(p-1)/2}$ and the Legendre symbol is
  multiplicative; and $(pu, pv)$ has a zero if and only if $-uv$ is a square modulo $p$
  by (3.3).

*The prime $2$.* For an odd integer $u = 8k + r$ with $r \in \{1, 3, 5, 7\}$ we have
$\varepsilon(u) = 4k + (r - 1)/2$ and $\omega(u) = 8k^2 + 2kr + (r^2 - 1)/8$. Hence
$\varepsilon(u)$ is even exactly when $u \equiv 1 \pmod 4$, and $\omega(u)$ is even
exactly when $u \equiv \pm 1 \pmod 8$. The symbol is $1$ exactly when the exponent
$\varepsilon(u)\varepsilon(v) + i\,\omega(v) + j\,\omega(u)$ is even.

- $i = j = 0$: the exponent $\varepsilon(u)\varepsilon(v)$ is even exactly when
  $u \equiv 1$ or $v \equiv 1 \pmod 4$, which is the criterion (4.1).
- $i = 1$, $j = 0$: the exponent is $\varepsilon(u)\varepsilon(v) + \omega(v)$. If
  $u \equiv 1 \pmod 4$ it is $\omega(v)$ modulo $2$, even exactly when
  $v \equiv 1, 7 \pmod 8$; and $1 - 2u \equiv 7 \pmod 8$. If $u \equiv 3 \pmod 4$ it is
  $\varepsilon(v) + \omega(v)$, whose values modulo $2$ at $v \equiv 1, 3, 5, 7 \pmod 8$
  are $0, 0, 1, 1$, so it is even exactly when $v \equiv 1, 3 \pmod 8$; and
  $1 - 2u \equiv 3 \pmod 8$. In both cases this is the criterion (4.2).
- $i = 0$, $j = 1$: the same with $u$ and $v$ exchanged, by (1.1).
- $i = j = 1$: the exponent is $\varepsilon(u)\varepsilon(v) + \omega(u) + \omega(v)$.
  Its parity at $u, v \in \{1, 3, 5, 7\}$ modulo $8$ is even exactly for the pairs
  $(1, 1), (1, 7), (3, 5), (3, 7), (5, 3), (5, 5), (7, 1), (7, 3)$, that is, exactly when
  $u + v \equiv 0$ or $2 \pmod 8$. The criterion (4.3) is $-uv \equiv 1$ or
  $-uv \equiv 1 - 2u \pmod 8$; multiplying by the unit $u$ and using
  $u^2 \equiv 1 \pmod 8$, it reads $-v \equiv u$ or $-v \equiv u - 2 \pmod 8$, the same
  condition.

This proves Theorem 1. $\square$

### 6. Proof of Theorem 2

For $\tau = \begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix}$ and
$\tau' = \begin{pmatrix} \alpha' & \beta' \\ \gamma' & \delta' \end{pmatrix}$ a direct
computation gives

$$\operatorname{disc}\tau = (\alpha - \delta)^2 + 4\beta\gamma, \qquad
  x(\tau, \tau') = (\alpha - \delta)(\alpha' - \delta') + 2(\beta\gamma' + \gamma\beta').
  \tag{6.1}$$

Let $(\tau_1, \tau_2)$ have invariants $(d_1, d_2, x)$, and write
$\tau_1 = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$,
$\tau_2 = \begin{pmatrix} a & b \\ c & e \end{pmatrix}$, $h = A - D$, $h' = a - e$. By
(6.1),

$$d_1 = h^2 + 4BC, \qquad d_2 = h'^2 + 4bc, \qquad x = hh' + 2(Bc + Cb). \tag{6.2}$$

We claim that

$$(d_1c - xC)^2 = d_1\,(Ch' - hc)^2 - m\,(2C)^2. \tag{6.3}$$

Indeed, expanding the two squares,

$$d_1(Ch' - hc)^2 - (d_1c - xC)^2
  = d_1\bigl(C^2h'^2 + (h^2 - d_1)c^2 + 2Cc\,(x - hh')\bigr) - x^2C^2 .$$

By (6.2), $h^2 - d_1 = -4BC$ and $x - hh' = 2(Bc + Cb)$, so the bracket is
$C^2h'^2 - 4BCc^2 + 4Cc(Bc + Cb) = C^2(h'^2 + 4bc) = C^2d_2$, and the right-hand side is
$C^2(d_1d_2 - x^2) = 4mC^2$. This proves (6.3). The relations (6.2) are unchanged when
$B$ is exchanged with $C$ and $b$ with $c$, so (6.3) also holds after this exchange:

$$(d_1b - xB)^2 = d_1\,(Bh' - hb)^2 - m\,(2B)^2. \tag{6.4}$$

Now there are three cases. If $C \ne 0$, then by (6.3) the triple
$(X, Y, Z) = (Ch' - hc,\ 2C,\ d_1c - xC)$ satisfies $Z^2 = d_1X^2 - mY^2$, and $Y \ne 0$.
If $B \ne 0$, then $(Bh' - hb,\ 2B,\ d_1b - xB)$ is such a triple by (6.4). If
$B = C = 0$, then $d_1 = h^2$ by (6.2), and $(X, Y, Z) = (1, 0, h)$ is a zero.
$\square$

Where (6.3) comes from: $E = 2\tau_1 - \operatorname{tr}\tau_1$ has square $d_1$, and
$J = d_1(2\tau_2 - \operatorname{tr}\tau_2) - xE$ anticommutes with $E$ and has square
$4md_1$, by (8.1) of `proofs/thm-tree-dictionary.md`. The identity (6.3) is the relation
between the lower left entries of $E$ and $J$ that these two facts imply, divided by
$4d_1^2$.

### 7. Proof of Theorem 3

If a pair with invariants $(d_1, d_2, x)$ exists, then $(d_1, -m)$ has a zero by
Theorem 2, and $(d_1, -m)_p = 1$ by Theorem 1. The rest of this section proves the
converse: from a zero of $(d_1, -m)$ we construct a pair. The construction has two
parts. First we write down a pair of integral matrices whose invariants are those we
want multiplied by squares (7.1). Then we remove the squares, one factor $p^2$ at a time
(7.3); this is the step that uses the congruences modulo $4$.

By (6.1), the invariants of a pair are polynomials in the entries, and they have the
following symmetries, which we use freely: $x(\tau_1, \tau_2) = x(\tau_2, \tau_1)$;
transposing both matrices changes nothing; and for a scalar $s$,
$\operatorname{disc}(s\tau) = s^2\operatorname{disc}\tau$ and
$x(s\tau_1, \tau_2) = s\,x(\tau_1, \tau_2)$.

**(7.1) A pair with invariants $(c_1^2d_1,\ c_2^2d_2,\ c_1c_2x)$.** *If $(d_1, -m)$ has a
zero, there are $c_1, c_2 \ne 0$ in $\mathbb{Z}_p$ and a pair of matrices over
$\mathbb{Z}_p$ with invariants $(c_1^2d_1, c_2^2d_2, c_1c_2x)$.*

First we find $r, s, c \in \mathbb{Z}_p$ with

$$r^2 - d_1s^2 = 4md_1c^2, \qquad c \ne 0. \tag{7.1.1}$$

Let $Z^2 = d_1X^2 - mY^2$ be a zero. If $Y \ne 0$, take $(r, s, c) = (2d_1X, 2Z, Y)$:
then $r^2 - d_1s^2 = 4d_1(d_1X^2 - Z^2) = 4md_1Y^2$. If $Y = 0$, then $Z^2 = d_1X^2$, and
$X \ne 0$ (otherwise $Z = 0$ too), so $Z \ne 0$. In this case $d_1 = (Z/X)^2$ is a
square, and $4m$ is a difference of two squares, $(1 + m)^2 - (m - 1)^2 = 4m$; clearing
the denominator $X$ gives the triple
$(r, s, c) = (Z^2(1 + m),\ XZ(m - 1),\ XZ)$: then
$r^2 - d_1s^2 = Z^4(1 + m)^2 - Z^4(m - 1)^2 = 4mZ^4 = 4md_1(XZ)^2$.

Now put

$$\tau_1 = \begin{pmatrix} 0 & d_1 \\ 1 & 0 \end{pmatrix}, \qquad
  \tau_2 = \begin{pmatrix} r & d_1(cx - s) \\ cx + s & -r \end{pmatrix}.$$

By (6.1) and (7.1.1), $\operatorname{disc}\tau_1 = 4d_1$,

$$\operatorname{disc}\tau_2 = 4r^2 + 4d_1(c^2x^2 - s^2) = 4d_1c^2(4m + x^2)
  = (2cd_1)^2d_2,$$

and $x(\tau_1, \tau_2) = 2\bigl(d_1(cx + s) + d_1(cx - s)\bigr) = 4cd_1x$. So the claim
holds with $c_1 = 2$ and $c_2 = 2cd_1$.

**(7.2) The congruence conditions.** For $d, D, x \in \mathbb{Z}_p$ let $C(d, D, x)$ be
the condition

$$d \equiv 0 \text{ or } 1 \pmod{4\mathbb{Z}_p} \quad\text{and}\quad
  x \equiv dD \pmod{2\mathbb{Z}_p}.$$

For odd $p$ it is empty, because $2$ is a unit. *If $C(d, D, x)$ holds, then so do
$C(p^2d, D, px)$ and $C(d, p^2D, px)$.* For $p = 2$: $4d \equiv 0 \pmod 4$, and $2x$,
$4dD$ are even.

**(7.3) The descent step.** *Let $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ and
$d, x \in \mathbb{Z}_p$ with $\operatorname{disc}\tau_1 = p^2d$ and
$x(\tau_1, \tau_2) = px$, and suppose $C(d, \operatorname{disc}\tau_2, x)$. Then there
are $\tau_1', \tau_2' \in M_2(\mathbb{Z}_p)$ with $\operatorname{disc}\tau_1' = d$,
$\operatorname{disc}\tau_2' = \operatorname{disc}\tau_2$ and $x(\tau_1', \tau_2') = x$.*

The idea: either $\tau_1$ is a scalar modulo $p$, and we divide its non-scalar part by
$p$; or it is not, and then it has a double eigenvalue modulo $p$ with a single
eigenline, and conjugating both matrices by a matrix of determinant $p$ adapted to that
line makes $\tau_1$ a scalar modulo $p$. We give the result of the conjugation by
explicit formulas and check the invariants directly.

Write $\tau_1 = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$ and
$\tau_2 = \begin{pmatrix} a & b \\ c & e \end{pmatrix}$. By (6.1) the hypotheses are

$$(A - D)^2 + 4BC = p^2d, \qquad (A - D)(a - e) + 2(Bc + Cb) = px. \tag{7.3.1}$$

*Case 1: $p \mid B$ and $p \mid C$.* Then $p^2 \mid (A - D)^2$, so $p \mid A - D$. Put
$\tau_1' = \begin{pmatrix} (A - D)/p & B/p \\ C/p & 0 \end{pmatrix}$ and
$\tau_2' = \tau_2$. By (6.1), $p^2\operatorname{disc}\tau_1' = p^2d$ and
$p\,x(\tau_1', \tau_2) = px$; cancel.

*Case 2: $C$ is a unit.* We first choose four elements of $\mathbb{Z}_p$.

- $\rho \in \{0, 1\}$ with $4 \mid \rho^2 - d$: possible by the first part of $C$.
- $\mu$ with $2C\mu = A - D + p\rho$. We need $2 \mid A - D + p\rho$. For odd $p$, $2$ is
  a unit in $\mathbb{Z}_p$. For $p = 2$, (7.3.1) shows that $(A - D)^2$ is even, so
  $A - D$ is even.
- $k$ with $4Ck = \rho^2 - d$.
- $w$ with $2w = x + \rho(a - e)$. For odd $p$, $2$ is a unit in $\mathbb{Z}_p$. For
  $p = 2$: $\rho^2 = \rho$
  and $4 \mid \rho^2 - d$ give $d \equiv \rho \pmod 2$, and
  $\operatorname{disc}\tau_2 \equiv (a - e)^2 \pmod 2$, so the second part of $C$ gives
  $x \equiv \rho(a - e)^2 \pmod 2$, and
  $x + \rho(a - e) \equiv \rho\,(a - e)(a - e + 1) \equiv 0 \pmod 2$, because one of two
  consecutive elements of $\mathbb{Z}_2$ is even.

From $2C\mu = A - D + p\rho$, $4Ck = \rho^2 - d$ and the first identity (7.3.1),
$$4C\bigl(B + (A - D)\mu - C\mu^2\bigr) = 4BC + (A - D)^2 - p^2\rho^2 = -4Cp^2k, \quad
  \text{so}\quad B = C\mu^2 - (A - D)\mu - p^2k. \tag{7.3.2}$$
Let $G = C^{-1}(w - c\rho\mu + cpk)$, and put

$$\tau_1' = \begin{pmatrix} -\rho & -k \\ C & 0 \end{pmatrix}, \qquad
  \tau_2' = \begin{pmatrix} a - \mu c & G \\ pc & c\mu + e \end{pmatrix}.$$

(With $g = \begin{pmatrix} p & \mu \\ 0 & 1 \end{pmatrix}$ one has
$\tau_1 g = g\,(C\mu + D + p\tau_1')$ and $\tau_2 g = g\tau_2'$; this is where the
formulas come from, but it is not used.) We check the three invariants with (6.1).
First, $\operatorname{disc}\tau_1' = \rho^2 - 4Ck = d$. Next we claim

$$pG = b + (a - e)\mu - c\mu^2. \tag{7.3.3}$$

Indeed, by the second identity (7.3.1), then (7.3.2) and $2C\mu = A - D + p\rho$,
$$\begin{aligned}
2C\bigl(b + (a - e)\mu - c\mu^2\bigr)
 &= px - (A - D)(a - e) - 2Bc + 2C\mu(a - e) - 2Cc\mu^2 \\
 &= px + p\rho(a - e) - 2c\bigl(B + C\mu^2\bigr) \\
 &= px + p\rho(a - e) - 2c\mu(2C\mu - (A - D)) + 2cp^2k \\
 &= p\bigl(x + \rho(a - e) - 2c\rho\mu + 2cpk\bigr) = 2C \cdot pG,
\end{aligned}$$
and $2C \ne 0$. With (7.3.3),
$$\operatorname{disc}\tau_2' = (a - e - 2\mu c)^2 + 4c \cdot pG
  = (a - e)^2 + 4bc = \operatorname{disc}\tau_2,$$
and, since $2CG = 2w - 2c\rho\mu + 2cpk = x + \rho(a - e) - 2c\rho\mu + 2cpk$,
$$x(\tau_1', \tau_2') = -\rho\,(a - e - 2\mu c) + 2(-kpc + CG) = x.$$

*Case 3: $B$ is a unit.* The hypotheses (7.3.1) and the condition $C$ are unchanged when
both matrices are transposed. Apply Case 2 to the transposes and transpose the result.

One of the three cases occurs, because an element of $\mathbb{Z}_p$ is a unit or
divisible by $p$.

**(7.4) Removing the squares.** *Let $d_1, d_2, x \in \mathbb{Z}_p$ satisfy
$C(d_1, d_2, x)$ and $C(d_2, d_1, x)$, and let $c_1, c_2 \ne 0$. If a pair of matrices
over $\mathbb{Z}_p$ has invariants $(c_1^2d_1, c_2^2d_2, c_1c_2x)$, then a pair with
invariants $(d_1, d_2, x)$ exists.*

Write $c_i = p^{k_i}u_i$ with units $u_i$. Dividing the $i$-th matrix by $u_i$ we may
assume that the invariants are $(p^{2k_1}d_1,\ p^{2k_2}d_2,\ p^{k_1 + k_2}x)$. By (7.2),
applied $k_2$ times, $C(d_1, p^{2k_2}d_2, p^{k_2}x)$ holds; and applied $j$ more times,
$C(p^{2j}d_1, p^{2k_2}d_2, p^{j + k_2}x)$ holds for every $j$. So the descent step (7.3)
applies $k_1$ times in succession, to $d = p^{2j}d_1$ and $p^{j + k_2}x$ for
$j = k_1 - 1, \dots, 0$, and produces a pair with invariants
$(d_1,\ p^{2k_2}d_2,\ p^{k_2}x)$. Exchange the two matrices. In the same way, since
$C(p^{2j}d_2, d_1, p^jx)$ holds for every $j$, $k_2$ further applications of (7.3)
produce a pair with invariants $(d_2, d_1, x)$. Exchange again.

**Conclusion.** Let $d_1, d_2, x, m$ be as in Theorem 3 and suppose $(d_1, -m)_p = 1$.
By Theorem 1, $(d_1, -m)$ has a zero, and (7.1) gives a pair with invariants
$(c_1^2d_1, c_2^2d_2, c_1c_2x)$. The integers $d_1, d_2$ are $\equiv 0, 1 \pmod 4$, and
$x \equiv x^2 = d_1d_2 - 4m \equiv d_1d_2 \pmod 2$; so $C(d_1, d_2, x)$ and
$C(d_2, d_1, x)$ hold, and (7.4) gives a pair with invariants $(d_1, d_2, x)$.
$\square$

### 8. Proof of Corollary 4

Since $x^2 < d_1d_2$, the integer $d_1$ is not zero and $d_1d_2 - x^2 > 0$. The number
$d_1d_2 - x^2$ is divisible by $4$: if $d_1d_2$ is odd, then $x$ is odd and both $d_1d_2$
and $x^2$ are $\equiv 1 \pmod 4$; if $d_1d_2$ is even, then one of $d_1, d_2$ is divisible
by $4$, and $x$ is even. So $m$ is a positive integer with $4m = d_1d_2 - x^2$, and
Theorems 2 and 3 apply to $(d_1, d_2, x, m)$.

(2) is Theorem 3.

(1) and (3), when a pair exists. Let $(\tau_1, \tau_2)$ be any pair with invariants
$(d_1, d_2, x)$. By (2), $(d_1, -m)_p = 1$, so $N_p(m) = N_p(t_1, w_1;\, t_2, w_2;\, v_p(m))$
by definition. By Theorem 2 of `proofs/thm-global-count.md`, the number of vertices at
which $\mathbb{Z}_p[\tau_1]$ and $\mathbb{Z}_p[\tau_2]$ are both optimally embedded is
this number. It does not depend on the pair, and it is $c_p(d_1, d_2, x)$.

(3), when no pair exists. Then $c_p(d_1, d_2, x) = 0$ by definition, and
$(d_1, -m)_p \ne 1$ by (2), so $N_p(m) = 0$ by definition. $\square$

**A consequence for the inputs of Theorem 5 of `proofs/thm-global-count.md`.** Among the
properties (F1)–(F4) assumed there, only (F3) asks for the existence of something: at a
supersingular index $\tilde x$ and at every prime $p \ne \ell$, a pair of matrices over
$\mathbb{Z}_p$ with invariants $(d_1, d_2, x)$. At such an index $(d_1, -m)_p = 1$ for
every $p \ne \ell$ (Step 4 of the proof of that theorem), so the pair exists by
Corollary 4 (2). Hence for all $d_1, d_2 \equiv 0, 1 \pmod 4$ and every prime $\ell$ there
is a system of numbers satisfying (F1)–(F4): the four properties do not contradict each
other. This says nothing about $J(d_1, d_2)$; that the actual valuation, the actual
numbers of orders and the actual intersection numbers satisfy (F1)–(F4) is the content of
the cited results.

## Remarks

- Theorem 2 needs neither $d_1 \ne 0$ nor $m \ne 0$. In Theorem 3 both are used through
  Theorem 1, which is stated for nonzero arguments, and $d_1 \ne 0$ is used again in
  (7.1).
- The proof of Theorem 3 never leaves $\mathbb{Z}_p$. The usual argument embeds the
  quaternion order $\mathbb{Z}_p\langle\tau_1, \tau_2\rangle$ in $M_2(\mathbb{Q}_p)$ and
  conjugates it into a maximal order; the descent step (7.3) is one edge of that
  conjugation, written out.
- The conditions $d_i \equiv 0, 1 \pmod 4$ of Theorem 3 are necessary for the existence
  of a pair when $p = 2$ (a discriminant is a square modulo $4$); for odd $p$ they are
  not needed, and the Lean statement keeps them only to match Theorem F.

## Evidence

`scripts/audit_hilbert_symbol.py` compares the symbol of the Definition, computed by the
same formulas as the Lean function, with a search for primitive solutions of
$z^2 \equiv ax^2 + by^2$ modulo $p^N$, $N = 2\max(v_p(a), v_p(b)) + 2v_p(2) + 1$. This
$N$ decides the question: in a primitive solution modulo $p^N$ one coordinate is a unit,
the partial derivative in that coordinate has valuation at most
$\max(v_p(a), v_p(b)) + v_p(2)$, and Hensel's lemma in that one variable lifts the
solution to $\mathbb{Z}_p$. The script checks every pair $(a, b)$ of nonzero integers in
a box, including the pairs with $p \mid ab$, which are the ones where the symbol is not
forced:

| $p$ | box | pairs | symbol $+1$ | symbol $-1$ | with $p \mid ab$ |
|---|---|---|---|---|---|
| 2 | $\lvert a\rvert, \lvert b\rvert \le 40$ | 6400 | 3932 | 2468 | 4800 |
| 3 | $\le 40$ | 6400 | 5000 | 1400 | 3484 |
| 5 | $\le 40$ | 6400 | 5408 | 992 | 2304 |
| 7 | $\le 50$ | 10000 | 8872 | 1128 | 2604 |
| 11 | $\le 30$ | 3600 | 3368 | 232 | 464 |
| 13 | $\le 30$ | 3600 | 3384 | 216 | 464 |

In total 36,400 pairs, no disagreement. (An earlier version of the script skipped every
pair with $p \mid ab$ for $p = 5, 7$; the table above is from the corrected script.)

## Lean correspondence

All declarations are in the namespace `QuadraticOrder`; file names are relative to
`singular_moduli/QuadraticOrder/Extensions/`. The symbol of the Definition is the
function `hilbertSym` of `GlobalFormula.lean`, which is not changed here.

| Statement | Lean | File |
|---|---|---|
| "$(a, b)$ has a zero" | `HasZero` | `HilbertSymbol/Zero.lean` |
| (1.1) | `hasZero_comm` | `HilbertSymbol/Zero.lean` |
| (1.2) | `hasZero_mul_sq_left`, `hasZero_mul_sq_right` | `HilbertSymbol/Zero.lean` |
| (1.3) | `HasZero.neg_mul`, `hasZero_neg_mul_iff` | `HilbertSymbol/Zero.lean` |
| (1.4) | `HasZero.of_isSquare_left`, `HasZero.of_isSquare_right` | `HilbertSymbol/Zero.lean` |
| (1.5) | `HasZero.exists_primitive`; for $p = 2$: `HasZero.exists_primitive_two` | `HilbertSymbol/Zero.lean`, `HilbertSymbol/Two.lean` |
| (2.1) | `isSquare_of_isSquare_toZMod` | `HilbertSymbol/Zero.lean` |
| (2.2) | `isSquare_of_eight_dvd_sub_one` | `HilbertSymbol/Zero.lean` |
| (3.1) | `hasZero_of_isUnit` | `HilbertSymbol/Odd.lean` |
| (3.2) | `hasZero_p_mul_iff` | `HilbertSymbol/Odd.lean` |
| (3.3) | `hasZero_p_mul_p_mul_iff` | `HilbertSymbol/Odd.lean` |
| Section 4, squares modulo $8$ | `exists_sq_residue`, `four_dvd_add_one_of_isUnit` | `HilbertSymbol/Two.lean` |
| (4.1) | `HasZero.of_four_dvd_sub_one`, `hasZero_iff_of_isUnit` | `HilbertSymbol/Two.lean` |
| (4.2) | `hasZero_two_mul_iff` | `HilbertSymbol/Two.lean` |
| (4.3) | `hasZero_two_mul_two_mul_iff` | `HilbertSymbol/Two.lean` |
| Section 5, reduction to $(p^iu, p^jv)$ | `eq_pow_primeVal_mul`, `not_dvd_div_pow_primeVal`, `hasZero_intCast_iff` | `HilbertSymbol/Zero.lean` |
| Section 5, the value of the symbol | `hilbertSym_of_ne_two`; `eps_even_iff`, `omega_even_iff`, `exponent_even_iff`, `hilbertSym_two` | `HilbertSymbol/Odd.lean`; `HilbertSymbol/Two.lean` |
| Theorem 1, odd $p$ | `hilbertSym_eq_one_iff_of_ne_two` | `HilbertSymbol/Odd.lean` |
| Theorem 1, $p = 2$ | `hilbertSym_two_eq_one_iff` | `HilbertSymbol/Two.lean` |
| **Theorem 1** | `hilbertSym_eq_one_iff` (with `HasZero`: `hilbertSym_eq_one_iff_hasZero`) | `HilbertSymbol.lean` |
| (6.1) | `matrixDisc_eq_entries`, `pairInvariant_eq_entries` | `LatticeTree/PairDescent.lean` |
| (6.3), (6.4) | `sq_eq_of_entries` | `LatticeTree/LocalPair.lean` |
| **Theorem 2** | `HasInvariants.exists_zero`; with Theorem 1: `hilbertSym_eq_one_of_hasInvariants` | `LatticeTree/LocalPair.lean` |
| "a pair with invariants $(d_1, d_2, x)$ exists", for $d_1, d_2, x \in \mathbb{Z}_p$ | `ExistsPair`, `existsPair_iff`; for integers: `existsPair_intCast_iff` | `LatticeTree/PairDescent.lean`; `LatticeTree/LocalPair.lean` |
| Section 7, the symmetries | `ExistsPair.symm`, `ExistsPair.of_isUnit_mul` | `LatticeTree/PairDescent.lean` |
| (7.1.1) | `exists_sq_sub_eq` | `LatticeTree/PairDescent.lean` |
| (7.1) | `existsPair_of_zero` | `LatticeTree/PairDescent.lean` |
| (7.2) | `two_dvd_of_ne_two`, `four_dvd_of_ne_two`, `two_dvd_natCast_mul`, `four_dvd_natCast_sq_mul` | `LatticeTree/PairDescent.lean` |
| (7.3), Case 2 | `two_dvd_of_two_dvd_sq`, `two_dvd_sq_add_self`, `exists_coords_of_isUnit` | `LatticeTree/PairDescent.lean` |
| (7.3) | `ExistsPair.descent` | `LatticeTree/PairDescent.lean` |
| (7.4) | `ExistsPair.descent_pow`, `ExistsPair.of_mul_sq` | `LatticeTree/PairDescent.lean` |
| Theorem 3, "if" | `exists_hasInvariants_of_exists_zero` | `LatticeTree/LocalPair.lean` |
| **Theorem 3** | `exists_hasInvariants_iff` | `LatticeTree/LocalPair.lean` |
| Corollary 4 (2) | `HasInvariants.hilbertSym_eq_one`, `exists_hasInvariants_iff_of_mem_admissibleX`, `nonempty_localPair_iff` | `LocalCount.lean` |
| Corollary 4 (1), (3), for a given pair | `HasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt_of_mem_admissibleX`, `LocalPair.optimalCount_eq_localFactorAt_of_mem_admissibleX` | `LocalCount.lean` |
| Corollary 4 (3), when no pair exists | `localFactorAt_eq_zero_of_isEmpty` | `LocalCount.lean` |
| the number $c_p(d_1, d_2, x)$ | `localCount` | `LocalCount.lean` |
| **Corollary 4** (1) and (3) | `LocalPair.optimalCount_eq_localCount`, `localCount_eq_localFactorAt` | `LocalCount.lean` |
| (F1)–(F4) are consistent | `TheoremFInputs.nonempty` | `LocalCount.lean` |

Notes on the correspondence.

- The condition $C(d, D, x)$ of (7.2) is not a definition in Lean; its two parts appear
  as the hypotheses `4 ∣ d ∨ 4 ∣ d - 1` and `2 ∣ x - d * D` in `ℤ_[p]`.
- In (7.3) the Lean proof works with the triples $(h, B, C)$ of (6.1) rather than with
  matrices (`existsPair_iff`); Case 3 is Case 2 with $B, C$ and $b, c$ exchanged.
- For $p = 2$ the congruences modulo $4$ and $8$ of Sections 4 and 5 are divisibilities
  in `ℤ_[2]`, and for integers they are compared with residues by
  `four_dvd_intCast_iff`, `eight_dvd_intCast_iff`.
- The statement of `hilbertSym_eq_one_iff` is Theorem 1 with the definition of a zero
  written out, so that it can be read without `HasZero`.
- In Corollary 4 the hypotheses "$x^2 < d_1d_2$ and $x \equiv d_1d_2 \pmod 2$" are the
  membership `x ∈ admissibleX d₁ d₂`, the number $m$ is `mInvariant d₁ d₂ x`, the factor
  $N_p(m)$ is `localFactorAt d₁ d₂ x p`, and a pair is a term of the structure
  `LocalPair p d₁ d₂ x` (all three from `GlobalFormula.lean` and `TheoremF.lean`).
  `localCount` chooses a pair when one exists; `LocalPair.optimalCount_eq_localCount`
  says that the choice does not matter.

## References

- [Se] J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer
  1973: Ch. II §2 (squares in $\mathbb{Q}_p$), Ch. III §1 (the Hilbert symbol, Thm. 1).
