# Hilbert symbol criterion and existence of local matrix pairs

## Statement

Say that $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ *have invariants* $(d_1, d_2, x)$ if $\operatorname{disc}\tau_i = d_i$ and $x(\tau_1, \tau_2) = x$.

> **Theorem 1 (The Hilbert symbol detects ternary zeros).** For any prime $p$ and nonzero integers $a, b, c$:
> 1. $(a, b)_p \in \{1, -1\}$, $(a, b)_p = (b, a)_p$, $(ac^2, b)_p = (a, b)_p$, and $(a, b)_p = 1$ whenever $p$ is odd and $p \nmid ab$.
> 2. $(a, b)_p = 1$ if and only if $z^2 = ax^2 + by^2$ has a nonzero solution in $\mathbb{Z}_p$.

> **Lemma 2 (Matrix invariants and an initial pair up to squares).** Write $\tau_1 = \bigl(\begin{smallmatrix} A & B \\ C & D \end{smallmatrix}\bigr)$, $\tau_2 = \bigl(\begin{smallmatrix} a & b \\ c & e \end{smallmatrix}\bigr)$, $h := A - D$, and $h' := a - e$. Let $d_1, d_2, x, m \in \mathbb{Z}_p$ satisfy $4m = d_1 d_2 - x^2$.
> 1. $\tau_1, \tau_2$ have invariants $(d_1, d_2, x)$ if and only if $h^2 + 4BC = d_1$, $h'^2 + 4bc = d_2$, and $hh' + 2(Bc + Cb) = x$. Such a pair satisfies
> $$(d_1 c - xC)^2 = d_1(Ch' - hc)^2 - m(2C)^2,$$
> forcing $Z^2 = d_1 X^2 - mY^2$ to have a nonzero solution in $\mathbb{Z}_p$ (hence $(d_1, -m)_p = 1$ when $d_1, m \in \mathbb{Z} \setminus \{0\}$).
> 2. Conversely, if $d_1 \neq 0$ and $Z^2 = d_1 X^2 - mY^2$ has a nonzero solution in $\mathbb{Z}_p$, then there exist nonzero $c_1, c_2 \in \mathbb{Z}_p$ and matrices in $M_2(\mathbb{Z}_p)$ with invariants $(c_1^2 d_1,\, c_2^2 d_2,\, c_1 c_2 x)$.

> **Proposition 3 (Simultaneous descent).** Let $d_1, d_2, x \in \mathbb{Z}_p$ satisfy $d_1, d_2 \equiv 0$ or $1 \pmod{4\mathbb{Z}_p}$ and $x \equiv d_1 d_2 \pmod{2\mathbb{Z}_p}$ (both automatic for odd $p$). If $c_1, c_2 \in \mathbb{Z}_p \setminus \{0\}$ and a matrix pair over $\mathbb{Z}_p$ has invariants $(c_1^2 d_1,\, c_2^2 d_2,\, c_1 c_2 x)$, then a pair over $\mathbb{Z}_p$ exists with invariants $(d_1, d_2, x)$.

> **Theorem 4 (Existence of a matrix pair with given invariants).** Let $d_1, d_2, x, m \in \mathbb{Z}$ satisfy $d_1, d_2 \equiv 0$ or $1 \pmod 4$, $4m = d_1 d_2 - x^2$, $d_1 \neq 0$, and $m \neq 0$. A pair $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ with invariants $(d_1, d_2, x)$ exists if and only if $(d_1, -m)_p = 1$.

## Role in the development

Theorem 4 bridges the tree dictionary of [thm-tree-dictionary.md](thm-tree-dictionary.md) (which starts from two matrices over $\mathbb{Z}_p$) to the valuation formula of [q-3-0-1.md](q-3-0-1.md) (which starts from integers $(d_1, d_2, x)$). In [thm-global-count.md](thm-global-count.md), Theorem 4 matches both branches of $N_p(m)$ and verifies consistency of the geometric inputs `(F1)`-`(F4)`.

## Proof

### Proof of Theorem 1

Part (1) follows directly from Definition 3(2) of [q-3-0-1.md](q-3-0-1.md), since scaling by $c^2$ preserves valuation parities, Legendre symbols for odd $p$, and odd parts modulo $8$.

For (2), call $(a, b) \in \mathbb{Z}_p^2$ *isotropic* if $z^2 = ax^2 + by^2$ has a nonzero solution in $\mathbb{Z}_p$ (equivalently, a primitive solution, after dividing out the common power of $p$). Isotropy is symmetric in $(a, b)$, invariant under scaling either entry by a nonzero square, holds whenever $a$ or $b$ is a square in $\mathbb{Z}_p$, and satisfies $(a, b)$ isotropic $\iff (a, -ab)$ isotropic (via $(x, y, z) \mapsto (z, y, ax)$). By Hensel's lemma on $T^2 - u$, a unit $u \in \mathbb{Z}_p^\times$ is a square if and only if it is a square modulo $p$ (odd $p$) or $u \equiv 1 \pmod 8$ ($p = 2$). Writing $a = p^\alpha u$ and $b = p^\beta v$ ($u, v \in \mathbb{Z}_p^\times$) reduces to $(p^i u, p^j v)$ with $i, j \in \{0, 1\}$.

For odd $p$: (i) $(u, v)$ is always isotropic because $\{\bar u T^2\}$ and $\{1 - \bar v T^2\}$ in $\mathbb{F}_p$ each have size $(p + 1)/2$ and intersect, lifting via Hensel; (ii) $(pu, v)$ is isotropic iff $v$ is a square modulo $p$ (a primitive solution cannot have $p \mid y$, else $p \mid z$ and $p \mid x$); (iii) $(pu, pv)$ reduces via $(pu, -p^2 uv) \sim (pu, -uv)$ to $-uv$ being a square modulo $p$. Comparing with $(-1)^{ij(p-1)/2}\left(\frac{u}{p}\right)^j\left(\frac{v}{p}\right)^i$ (using $\left(\frac{-1}{p}\right) = (-1)^{(p-1)/2}$) settles odd $p$.

For $p = 2$: squares in $\mathbb{Z}_2$ are $\equiv 0, 1, 4 \pmod 8$. (i) $(u, v)$ is isotropic iff $u \equiv 1$ or $v \equiv 1 \pmod 4$: if $u \equiv 1 \pmod 8$, $u$ is a square; if $u \equiv 5 \pmod 8$, $u + 4v \equiv 1 \pmod 8$ is a square; if $u \equiv v \equiv 3 \pmod 4$, then $x^2 + y^2 + z^2 \equiv 0 \pmod 4$ forbids a primitive solution. (ii) $(2u, v)$ is isotropic iff $v \equiv 1$ or $1 - 2u \pmod 8$: both values produce squares $v$ or $2u + v$, while a primitive solution forces $y, z$ odd and $1 \equiv 2ux^2 + v \pmod 8$. (iii) $(2u, 2v)$ reduces to $(2u, -uv)$. Since $\epsilon(u) = (u - 1)/2$ is even iff $u \equiv 1 \pmod 4$ and $\omega(u) = (u^2 - 1)/8$ is even iff $u \equiv \pm 1 \pmod 8$, all four parity cases match $(-1)^{\epsilon(u)\epsilon(v) + i\omega(v) + j\omega(u)}$. $\blacksquare$

### Proof of Lemma 2

Part (1)'s entry formulas and the quadratic identity follow by direct expansion. Taking $(Ch' - hc, 2C, d_1 c - xC)$ when $C \neq 0$, its transpose when $B \neq 0$, or $(1, 0, h)$ when $B = C = 0$ (where $d_1 = h^2$) produces a nonzero solution of $Z^2 = d_1 X^2 - mY^2$, giving $(d_1, -m)_p = 1$ via Theorem 1(2).

For (2), we first produce $r, s, c \in \mathbb{Z}_p$ with $c \neq 0$ and $r^2 - d_1 s^2 = 4m d_1 c^2$: if $Y \neq 0$, take $(r, s, c) = (2d_1 X, 2Z, Y)$; if $Y = 0$, then $Z^2 = d_1 X^2 \neq 0$ and $(r, s, c) = (Z^2(1 + m), XZ(m - 1), XZ)$ works via $(1 + m)^2 - (m - 1)^2 = 4m$. By (1), the matrices
$$\tau_1 = \begin{pmatrix} 0 & d_1 \\ 1 & 0 \end{pmatrix}, \qquad \tau_2 = \begin{pmatrix} r & d_1(cx - s) \\ cx + s & -r \end{pmatrix}$$
have invariants $(4d_1,\, (2c d_1)^2 d_2,\, 4c d_1 x)$. $\blacksquare$

### Proof of Proposition 3

Writing $c_i = p^{k_i} u_i$ ($u_i \in \mathbb{Z}_p^\times$) and dividing $(h, B, C)$ by $u_1$ and $(h', b, c)$ by $u_2$ reduces to $(p^{2k_1} d_1, p^{2k_2} d_2, p^{k_1 + k_2} x)$. Because the congruences persist under multiplying a discriminant by $p^2$ and $x$ by $p$, it suffices by induction and symmetry to descend one step from $(p^2 d, d_2, px)$ to $(d, d_2, x)$.

In the entry coordinates of Lemma 2(1), we have $h^2 + 4BC = p^2 d$, $hh' + 2(Bc + Cb) = px$, and $h'^2 + 4bc = d_2$. If $p \mid B$ and $p \mid C$, then $p \mid h$, and $(h/p, B/p, C/p)$, $(h', b, c)$ have invariants $(d, d_2, x)$. Otherwise $C$ or $B$ is a unit; by simultaneous transposition, assume $C \in \mathbb{Z}_p^\times$. Conjugating both matrices by $U = \bigl(\begin{smallmatrix} p & \mu \\ 0 & 1 \end{smallmatrix}\bigr)$ sends the first triple to $(h - 2C\mu,\ (B + h\mu - C\mu^2)/p,\ pC)$ and the second to $(h' - 2c\mu,\ (b + h'\mu - c\mu^2)/p,\ pc)$. Choose $\rho \in \{0, 1\}$ with $4 \mid \rho^2 - d$, and solve $2C\mu = h + p\rho$ (at $p = 2$, $h^2 + 4BC = 4d$ forces $2 \mid h$, so $\mu \in \mathbb{Z}_p$). Putting $4Ck := \rho^2 - d$, the discriminant identity yields $B + h\mu - C\mu^2 = -p^2 k$, so dividing the first conjugated triple by $p$ gives the integral triple $(-\rho, -k, C)$ of discriminant $d$.

To check that $G := (b + h'\mu - c\mu^2)/p$ is integral, eliminate $B$ using the mixed invariant identity:
$$2C(b + h'\mu - c\mu^2) = p(x + \rho h' - 2c\rho\mu + 2cpk).$$
Thus $G = C^{-1}(w - c\rho\mu + cpk)$ with $2w = x + \rho h'$. At $p = 2$, $d \equiv \rho$ and $d_2 \equiv h'^2 \equiv h' \pmod 2$ give $x \equiv d d_2 \equiv \rho h' \pmod 2$, so $w$ and $G$ lie in $\mathbb{Z}_p$. Simultaneous conjugation and dividing the first matrix by $p$ therefore produce an integral pair with invariants $(d, d_2, x)$. $\blacksquare$

### Proof of Theorem 4

Necessity is Lemma 2(1). Conversely, $(d_1, -m)_p = 1$ produces a nonzero solution of $Z^2 = d_1 X^2 - mY^2$ (Theorem 1(2)), hence an integral pair up to squares (Lemma 2(2)), and Proposition 3 descends to $(d_1, d_2, x)$ since $x \equiv x^2 = d_1 d_2 - 4m \equiv d_1 d_2 \pmod 2$. $\blacksquare$

## Appendix: Lean correspondence

All declarations below are proved in namespace `QuadraticOrder` under `singular_moduli/QuadraticOrder/Extensions/`. The local count consequences (`LocalCount.lean`) are documented in [thm-global-count.md](thm-global-count.md).

| Statement | Lean declarations | File |
|---|---|---|
| Theorem 1: algebraic properties of $(a, b)_p$ | `sq_sub_one_ediv_eight_emod_two`, `legendreEuler_eq_one_or_neg_one`, `legendreEuler_mul_sq`, `hilbertSym_comm`, `hilbertSym_eq_one_or_neg_one`, `hilbertSym_mul_sq_left`, `hilbertSym_mul_sq_right`, `hilbertSym_eq_one_of_not_dvd` | `GlobalCount.lean` |
| Theorem 1: isotropy & Hilbert symbol criterion | `HasZero`, `hasZero_*`, `HasZero.{neg_mul,of_isSquare_left,of_isSquare_right,exists_primitive,exists_primitive_two,of_four_dvd_sub_one}`, `isSquare_of_*`, `toZMod_ne_zero_of_isUnit`, `exists_sq_residue`, `four_dvd_add_one_of_isUnit`, `eps_even_iff`, `omega_even_iff`, `exponent_even_iff`, `hilbertSym_{of_ne_two,two,eq_one_iff,eq_one_iff_hasZero,eq_one_iff_of_ne_two,two_eq_one_iff}` | `HilbertSymbol.lean`, `HilbertSymbol/{Zero,Odd,Two}.lean` |
| Lemma 2: invariants, necessity, initial pair | `HasInvariants`, `ExistsPair`, `pairInvariant_eq_entries`, `matrixDisc_eq_entries`, `existsPair_iff`, `ExistsPair.{symm,of_isUnit_mul}`, `sq_eq_of_entries`, `HasInvariants.exists_zero`, `hilbertSym_eq_one_of_hasInvariants`, `exists_sq_sub_eq`, `existsPair_of_zero` | `LatticeTree/{PairDescent,LocalPair}.lean` |
| Proposition 3: simultaneous descent | `two_dvd_of_ne_two`, `four_dvd_of_ne_two`, `two_dvd_of_two_dvd_sq`, `two_dvd_sq_add_self`, `exists_coords_of_isUnit`, `ExistsPair.{descent,descent_pow,of_mul_sq}`, `two_dvd_natCast_mul`, `four_dvd_natCast_sq_mul` | `LatticeTree/PairDescent.lean` |
| Theorem 4: existence criterion | `exists_hasInvariants_of_exists_zero`, `exists_hasInvariants_iff`, `existsPair_intCast_iff` | `LatticeTree/LocalPair.lean` |

## References

- [Se] J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer, 1973: Ch. II §2 (squares in $\mathbb{Q}_p$), Ch. III §1 (the Hilbert symbol, Thm. 1).
