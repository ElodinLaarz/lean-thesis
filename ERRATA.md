# Errata and statement hygiene for "Singular Moduli and the Ideal Class Group" (Geiger, UW 2020)

Found during formalization planning (July 2026) by close re-reading plus independent
numerical verification. Two independent enumeration methods were used and agree:
(a) enumeration of ideals via the Lemma 3.2.4 normal form `(p^k, p^{m-k}(τ - A))`,
(b) enumeration of Hermite-normal-form sublattices of ℤ² closed under multiplication by τ.

**Status: needs the author's confirmation before being treated as ground truth**, but every
claimed counterexample below was checked by explicit enumeration, and the corrected
formulas are what the Lean blueprint should target. This is exactly the kind of thing the
formalization is for — each correction becomes a `decide`/`#eval` test vector in Lean.

**Reproduce it.** `python3 scripts/audit_counts.py` (pure Python, ~30 s) is a third,
independently written enumerator. It checks the corrected statements below, as frozen in
Lean, on 7,839 cases `(d, p, m)` — every fundamental `−120 ≤ D < 0`, conductor `f ≤ 18`,
prime `p ≤ 13`, `p^m ≤ 4200` — and also evaluates the thesis's printed formulas on the
same grid. Result (2026-12-01): the corrected statements agree everywhere; the printed
Theorem 3.1.2 fails at 636 points, all with `p = 2` and `D ≡ 4` or `5 (mod 8)` (E2, E1);
the printed Corollary 3.1.3 fails at 234 points, all with `p = 2` and `D` odd (E5). There
is no failure for odd `p`, and none for `D ≡ 0 (mod 8)`: on this grid E1, E2 and E5 are
the complete list.

---

## E1. Theorem 3.1.2, 2-adic inert case (D ≡ 5 mod 8), w = v₂(f) ≥ 2 — FALSE as stated

Stated count of ideals of norm 2^m (for v₂(d/4) < m): `2^{w-1+ε} - 1`.
Correct count: `2^{w+ε} - 1` for **all** w ≥ 1 (the stated w = 1 special value `2^{1+ε} - 1`
agrees with this at w = 1; the w ≠ 1 branch is wrong).

Counterexamples (explicit enumeration):

| d    | D  | f | w | m | actual | thesis says |
|------|----|---|---|---|--------|-------------|
| -48  | -3 | 4 | 2 | 3 | 3      | 1           |
| -48  | -3 | 4 | 2 | 4 | 7      | 3           |
| -192 | -3 | 8 | 3 | 5 | 7      | 3           |

Independent corroboration: 16 has 12 representations by the two reduced primitive forms of
discriminant -48, i.e. 6 invertible ideals of norm 16 — already exceeding the stated *total* of 3.

## E2. Theorem 3.1.2, 2 ramified with D ≡ 4 mod 8, m odd — FALSE as stated

Stated: `2^{w+ε} - 1` (= `2^w - 1` for m odd). Correct: `2^{w+1} - 1` for **both** parities of m.

Counterexample: d = -16 (D = -4, f = 2, w = 1), m = 3: the three ideals
`(4, 2τ)`, `(8, τ-2)`, `(8, τ-6)` of ℤ[2i] (hand-verified index-8 ideals) vs. stated 1.
Also m = 5: actual 3 vs. stated 1.

Internal contradiction in the thesis itself: the proof of Cor 3.1.3's ramified case derives
`2^w` *invertible* ideals of norm 2^m in exactly this situation, exceeding the theorem's
stated total `2^w - 1`.

## E3. Root cause of E1/E2 (proof bug, §3.3)

Roots of `x² ≡ d/4 = 2^{2r}u mod 2^{2k-m}` beyond κ are ruled out by testing
`2k - m ∈ {1, 2}`, but Lemma 3.2.6's residue condition is on `s - 2r = (2k-m) - 2r`
(r = w-1 for D odd, r = w for D ≡ 4 mod 8), **not** on `s = 2k - m`. The k = κ+1 term
contributes `2^{w-1+ε}` (inert) resp. `2^w` (D ≡ 4 mod 8, m odd) additional ideals for
*every* w whenever v₂(d/4) < m; the proof's correction term `δ·2^ε` with `δ = [w = 1]`
equals it only at w = 1.

## E4. After E1/E2, the 2-adic display collapses

With the corrections, the entire p = 2 case of Thm 3.1.2 coincides with the p ≠ 2 formulas
evaluated at p = 2:

- ramified (4 | D): `(2^{w+1} - 1)`
- inert (D ≡ 5 mod 8): `(2^{w+ε} - 1)`
- split (D ≡ 1 mod 8): `(2^{w+ε} - 1) + 2^w(m + 1 - 2w - ε)`

**The blueprint should state ONE p-uniform theorem.** The five-case 2-adic display is
unnecessary.

### Corrected Theorem 3.1.2 (target statement)

Let p | f, w = v_p(f), m ≥ 0, ε = 1 if m even else 0. Write v := v_p(d/4), meaning
v_p(d) for odd p and v₂(d) - 2 for p = 2.

- If v ≥ m: `#{a ⊆ O : [O:a] = p^m} = (p^{⌊m/2⌋+1} - 1)/(p - 1)`.
- If v < m:
  - p ramified in O_K (p | D): `(p^{w+1} - 1)/(p - 1)`
  - p inert in O_K:           `(p^{w+ε} - 1)/(p - 1)`
  - p split in O_K:           `(p^{w+ε} - 1)/(p - 1) + p^w(m + 1 - 2w - ε)`

## E5. Corollary 3.1.3 boundary regime — wrong for p = 2 with D odd; missing m > 0 hypothesis

The Thm(≥/<) vs Cor(>/≤) boundary conventions at v_p(d/4) = m are **not** an off-by-one:
each is forced as written for p odd (and p = 2 with 4 | D). Verified: p = 3 split, d = -72,
m = 2: invertible count 2 = (p^w - p^{w-1})(m+1-2w), not p^{m/2} = 3; p = 3 inert, d = -36,
m = 2: 4 = p^w + p^{w-1}; p = 3 ramified, d = -27, m = 3: 3 = p^w. **Do not harmonize the
two conditions.**

But the corollary's assignment of the boundary m = v_p(d/4) is itself false for p = 2 with
D odd (where v₂(d/4) = 2w - 2):

| d    | case      | w | m | actual | formula gives |
|------|-----------|---|---|--------|---------------|
| -48  | 2 inert   | 2 | 2 | 2      | 6 (> total 3!) |
| -112 | 2 split   | 2 | 2 | 2      | -2 (absurd)    |
| -192 | 2 inert   | 3 | 4 | 4      | 12 (> total 7) |

Also m = 0, p = 2, w = 1, D odd: stated branch yields nonsense (split: -1; inert: 3); true
count is 1. The §3.3 proof assumes m > 0 explicitly; the statement doesn't.

### Corrected Corollary 3.1.3 regime (target statement)

Number of **invertible** ideals of norm p^m in O_d (p | f, w = v_p(f), v := v_p(d/4)):

- Trivial branch — iff `m < v` **or** (`m = v` and `v = 2w - 2`, i.e. p = 2 and D odd):
  `p^{m/2}` if m even, `0` if m odd.
- Case branch — iff `m > v` **or** (`m = v ≥ 2w`, i.e. p odd or 4 | D):
  - ramified: `p^w`
  - inert: `p^w + p^{w-1}` if m even, `0` if m odd
  - split: `(p^w - p^{w-1})(m + 1 - 2w)`

This regime also fixes the m = 0 corner automatically (gives 1).

## E6. Statement hygiene (not mathematical errors, but formalization blockers)

1. **Cor 3.1.3 display** reads `#{a ⊆ O : [O:a] = p^m}` — typographically identical to
   Thm 3.1.2's LHS — but means *invertible* ideals; and it omits the case "p inert, m odd: 0"
   (proved in §3.3).
2. **Lemmas 3.2.7 / 3.2.8** rely on unrestated §3.2 standing hypotheses (p | f, hence unique
   prime over p, and O_p = ℤ_(p)[τ] via Lemma 3.2.2 + Remark 3.2.3); both are FALSE for
   split p. Formal versions must carry the hypothesis.
3. **Remark 3.2.3** (split in O ⇔ split in O_K and coprime to f) is asserted without proof
   yet load-bearing. Needs its own blueprint lemma (easy from Prop 3.2.1: for p | f,
   g mod p is the square of a linear polynomial).
4. **Two unstated bridge lemmas** for Thm 3.1.2:
   (a) every ideal of index p^m is automatically p-primary when p | f (unique prime above p);
   (b) Lemma 3.2.4's converse needs "the constructed ideal has minimal integer exactly p^k"
   so (k, [A]) ↔ a is a bijection (no double-counting across k).
5. **Lemma 3.2.6 statement**: "u is a QR mod p^{s-2r}" for p = 2 means
   u ≡ 1 mod min(2^{s-2r}, 8). State the solution *count* directly rather than via a
   chosen square root of u. (An earlier version of this note said the first display line
   prints "2p^r when p = 2". It does not: the PDF prints "p ≠ 2" correctly; only the
   extracted text layer shows `p 6= 2`. See E7.)
6. **ε convention**: ε = 0/1 for m odd/even — the *reverse* of the natural parity indicator.
   Consistent in the thesis, but rename in the blueprint (e.g. `ε := 1 - m % 2` or use
   `Even m` case splits).
7. **Name collisions to resolve**: R(n) = Dorman's maximal-order count (§2.3) vs
   R(p^m) = locally-principal count (§3.3); ε(l) Gross-Zagier character (§2.2) vs ε parity
   flag (Thm 3.1.2) vs ε̃ weight (Conj 2.4.3); s = modulus exponent (Lem 3.2.6) vs integer
   shift (Lem 3.2.7).
8. **v_p(d/4) notation**: means v_p(d) for odd p (d/4 isn't an integer when d ≡ 1 mod 4);
   for p = 2, 2 | f forces 16 | d and v₂(d/4) = 2w - 2 + v₂(D).
9. **Minor proof typos**: Cor 3.1.3 split p ≠ 2 m-even final sum's first term prints p^w,
   should be p^{w-1}; trivial-branch sum prints φ(p^{2k-m}), means φ(p^{k-m/2}); sign slips
   in Lemma 3.2.4's two-generator reduction; Prop 3.1.1 holds for any quadratic field
   (imaginary not needed). Two more in the proof of Cor 3.1.3 (p. 25), neither affecting
   the final formulas: in the split p ≠ 2, m even case, "2p^w roots mod p^{2w+1}, giving
   p^{w-1} reductions" should read 2p^{w-1} reductions (the next clause, "we gain
   p^w − 2p^{w-1}", is right); and in the 2-split, m odd case the displayed product
   `2(2^w − 2^{w-1})(m − (w + 1 + (m+1)/2) + 1)` evaluates to `(2^w − 2^{w-1})(m − 1 − 2w)`,
   not the claimed `(2^w − 2^{w-1})(m + 1 − 2w)` — the sum must start at `k = w + (m+1)/2`
   (first exponent `2k − m = 2w + 1`), which gives the claimed value.
10. **Lemma 3.2.2 scope**: the thesis states it for every prime that is *not split in O*
   (so also for inert and ramified primes not dividing f). The frozen Lean statements
   cover conductor primes only (`ConductorPrimeSetup`), which is all Chapter 3 uses.
11. **Proposition 3.1.1 at D = 1**: the frozen Lean statement asks only that D be a
   fundamental discriminant in the sense of `IsFundamentalDiscriminant`, which admits
   D = 1, where the "order" is ℤ × ℤ. The counts m + 1 are still correct there (audited),
   but the thesis's unique-factorization proof does not apply; the root-counting proof
   (WORKPLAN R2) does.

## E7. Chapter 2: the PDF renders correctly; only its text layer is damaged

**Correction (2026-12-01).** An earlier version of this section said the Chapter 2
statements were unreadable. That is true of the *extracted text layer* only (`pdftotext`
turns ∤ into `-`, ≠ into `6=`, and scrambles `cases` environments). The **rendered pages
are clean**. The thesis's own statements, read from the rendered pages 5–10, are:

- **§2.1** For fundamental `D_i`: `J(D₁,D₂)^{4/(w₁w₂)}` is an integer unless some
  `D_i = −4`, in which case `J(D₁,D₂)^{8/(w₁w₂)}` is.
- **§2.2** `D₁, D₂` coprime fundamental, `w_i = |O_{D_i}^×|`, `D = D₁D₂`. For primes `ℓ`
  with `(D/ℓ) ≠ 1`: `ε(ℓ) = (D₁/ℓ)` if `(ℓ, D₁) = 1`, `(D₂/ℓ)` if `(ℓ, D₂) = 1`; extended
  multiplicatively.
- **Thm 2.2.1** [GZ85, Thm 1.3]:
  `J(D₁,D₂)^{8/(w₁w₂)} = ± ∏_{n, n′ > 0, x² + 4nn′ = D} n^{ε(n′)}`. With
  `F(m) = ∏_{nn′ = m, n, n′ > 0} n^{ε(n′)}` this is `± ∏_{x² < D, x² ≡ D mod 4} F((D − x²)/4)`.
- **Cor 2.2.2** [GZ85, Cor 1.6]: if `ℓ` divides `J(D₁,D₂)^{8/(w₁w₂)}` then `(D₁/ℓ) ≠ 1`,
  `(D₂/ℓ) ≠ 1`, and `ℓ` divides a positive integer of the form `(D − x²)/4`. In
  particular `ℓ ≤ D/4`; if `D ≡ 1 mod 8` then `ℓ < D/8`; if `D₁ ≡ D₂ ≡ 5 mod 8` then
  `ℓ < D/16`.
- **§2.3** `K = ℚ(√D₁)`, `R(n) = #{𝔞 ⊆ O_K : |O_K/𝔞| = n}`, `R(x) = 0` off the positive
  integers. For `n = u·p^{a_p}`, `gcd(p, u) = 1`: `ε_p(n) = sgn(n)` if `p = ∞`;
  `Frob(p)^{a_p}` if `p ∤ D₁` (`Frob(p) = 1` split, `−1` inert);
  `χ_p(u)·χ_{D₁/p}(p)^{a_p}` if `p ∣ D₁`.
- **Thm 2.3.1** [Dor88, Thm 1.2]: for `ℓ` with ramification index `e` in `K`,
  `ord_ℓ(J(D₁,D₂)^{4/(w₁w₂)}) = (1/(2e)) Σ_{x ∈ ℤ} Σ_{n ≥ 1} ρ_ℓ(x)·R((D₁D₂ − x²)/(4ℓⁿ))`,
  where `ρ_ℓ(x) = 0` if some `p ∣ D₁`, `p ≠ ℓ`, has `ε_p(x² − D₁D₂) = −1`, and
  `2^{#{p : p ∣ gcd(x, D₁)}}` otherwise.
- **Thm 2.4.1** [LV15b, Thm 1.1]: for distinct discriminants `d₁, d₂` there is `F`, from
  non-negative integers of the form `m = (d₁d₂ − x²)/4` to (possibly fractional) prime
  powers, with `J(d₁,d₂)^{8/(w₁w₂)} = ± ∏_{x² ≤ d₁d₂, x² ≡ d₁d₂ mod 4} F((d₁d₂ − x²)/4)`.
  `F(m) = 1` unless (i) `m = 0` and `d₂ = d₁ℓ^{2k}` for a prime `ℓ`, or (ii) the Hilbert
  symbol `(d₁, −m)_ℓ = −1` at a unique finite prime `ℓ` and `ℓ ∣ m`; then `F(m)` is a
  power of `ℓ`.
- **Thm 2.4.2** [LV15b, Thm 1.5]: `ℓ` coprime to `f₁ = cond(d₁)`. If `m > 0` and (`ℓ > 2`
  or 2 does not ramify in both `ℚ(√d₁)` and `ℚ(√d₂)`), `v_ℓ(F(m))` is a weighted count of
  invertible ideals of `O_{d₁}` of norm `m/ℓ^r`, `r > 0`. If moreover `m` is coprime to
  `f₁`:
  `v_ℓ(F(m)) = (1/e)·ρ(m)·Σ_{r ≥ 1} 𝔄(m/ℓ^r)` if `ℓ ∤ cond(d₂)`, and
  `ρ(m)·𝔄(m/ℓ^{1+v(cond(d₂))})` if `ℓ ∣ cond(d₂)`, with `e` the ramification degree of `ℓ`
  in `ℚ(√d₁)`;
  `ρ(m) = 0` if `(d₁, −m)_p = −1` for `p ∣ d₁`, `p ∤ f₁ℓ`, and
  `2^{#{p ∣ (m, d₁) : p ∤ f₂ or p = ℓ}}` otherwise;
  `𝔄(N) = #{𝔟 ⊆ O_{d₁} : N(𝔟) = N, 𝔟 invertible, p ∤ 𝔟 for all p ∣ (N, f₂) with p ∤ ℓd₁,
  𝔭³ ∤ 𝔟 for all 𝔭 ∣ p ∣ (N, f₂, d₁) with p ≠ ℓ}`.
  If `m = 0`: `v_ℓ(F(0)) = 0`, or `d₂ = d₁ℓ^{2k}` and `v_ℓ(F(0)) = (2/w₁)·#Pic(O_{d₁})`.
- **Conj 2.4.3** [LV15b, Conj 1.7]: `d₁, d₂` distinct with coprime conductors, `f` the
  product of the conductors, `d_(p) ∈ {d₁, d₂}` chosen with `p ∤ cond(d_(p))`,
  `m_x = (d₁d₂ − x²)/4`. For every prime `ℓ`:
  `v_ℓ(J(d₁,d₂)^{8/(w₁w₂)}) = H + Σ_{x² < d₁d₂, x² ≡ d₁d₂ mod 4} ε_ℓ(x)·∏_{p ∣ m_x, p ≠ ℓ} c_p`,
  where `c_p` is
  `1 + v_p(m)` if `(d_(p)/p) = 1`, `p ∤ f`;
  `2` if `(d_(p)/p) = 1`, `p ∣ f`, or if `p ∣ d_(p)`, `(d_(p), −m)_p = 1`, `p ∤ f`;
  `1` if `(d_(p)/p) = −1`, `p ∤ f`, `v_p(m)` even, or if `p ∣ d_(p)`,
  `(d_(p), −m)_p = 1`, `p ∣ f`, `v_p(m) = 2`;
  `0` otherwise.
  `H = 0` unless `d₂ = d₁ℓ^{2k}` for some `k > 0`, when `H = (2/w₁)·#Pic(O_{d₁})`.
  `ε_ℓ(x)` is `v_ℓ(m_x)` if `ℓ ∤ f`, `ℓ ∣ d_ℓ`; `½(v_ℓ(m_x) + 1)` if `ℓ ∤ f·d_(p)`,
  `v_ℓ(m)` odd; `0` if `ℓ ∤ d_(p)`, `v_ℓ(m)` even; `1` otherwise.

**What still needs the source papers** (`papers/`, not in the repository). The above is
what the thesis prints, slips included. Before any Chapter 2 blueprint node is written,
check against the originals:

- **Conj 2.4.3** as printed is not self-consistent: inside `ε_ℓ(x)` the symbols `d_ℓ` and
  `d_(p)` appear with no `p` in scope (presumably `d_(ℓ)`), and `m` appears unsubscripted
  in `v_p(m)`, `v_ℓ(m)` and `(d_(p), −m)_p` (presumably `m_x`). Whether the last "1" case
  needs `v_p(m) = 2` or `≥ 2` must come from LV15b.
- **Thm 2.4.2**: the quantifier in `ρ(m)` ("for `p ∣ d₁`": some such `p`), and the
  `p ∤ 𝔟` / `𝔭³ ∤ 𝔟` conditions in `𝔄(N)`.
- **[GZ85] vs [Dor88] normalization**: Thm 2.2.1 uses `8/(w₁w₂)`; Thm 2.3.1 uses
  `4/(w₁w₂)` with a compensating `1/(2e)`; §2.1 says `4/(w₁w₂)` suffices unless some
  `D_i = −4`.
- **Thm 2.3.1**: the meaning of `χ_{D₁/p}` and the range of the `x`-sum.

## E8–E10. Chapter 2 statements, checked against the source and against computation (2026-12-01)

[LV15b] (arXiv:1206.6942) was read in full and the thesis's transcriptions of
Theorems 2.4.1, 2.4.2 and Conjecture 2.4.3 agree with it; so the three items below are
errata of **[LV15b] as printed**, inherited by the thesis. Each was found by
`python3 scripts/audit_singular_moduli.py`, which compares the formulas with the
`ℓ`-adic valuation of the resultant of the two Hilbert class polynomials (that resultant
is `J(d₁, d₂)` exactly) for every pair of distinct discriminants up to a bound.
**They need the confirmation of the authors of [LV15b]**; the corrected forms are what
`proofs/q-3-0-1.md` proves and what WP-I should state.

### E8. Theorem 2.4.2 = [LV15b, Thm 1.5, (1.2)]: the exponent when `ℓ ∣ cond(d₂)`

Printed: `v_ℓ(F(m)) = ρ(m)·𝔄(m/ℓ^{1+v(cond(d₂))})`. Correct:
`ρ(m)·𝔄(m/ℓ^{1+2v_ℓ(cond(d₂))})` — the exponent is `1 + v_ℓ(d₂/d̃₂)`, not
`1 + v_ℓ(cond(d₂))`, where `d̃₂ := d₂·ℓ^{−2v_ℓ(cond(d₂))}` is the discriminant of the
order containing `O_{d₂}` that is maximal at `ℓ` ([LV15b, §1.4]). With the local factors
of [LV15b, Prop. 7.12] this is simply `e·∏_{p ∣ m, p ≠ ℓ}(local factor)` whenever `ℓ` is
the only finite prime `p` with `(d₁, −m)_p = −1`, where `e` is the ramification index of
`ℓ` in `ℚ(√d₁)`.

| d₁ | d₂ | ℓ | actual `v_ℓ(J^{8/(w₁w₂)})` | printed formula |
|----|----|---|------|------|
| −7 | −27 | 3 | 2 | 0 |
| −3 | −16 | 2 | 2 | 0 |
| −11 | −12 | 2 | 8 | 0 |

(For `d₁ = −7`, `d₂ = −27`: the contributions come from `x = ±9`, `m = 27`;
`m/3^{1+1} = 3` has odd valuation at the inert prime 3, so the printed term vanishes,
while `m/3^{1+2} = 1` gives 1 for each sign of `x`.)

### E9. Conjecture 2.4.3, and [LV15b, Cor 1.6, Conj 1.7]: the term `H`

Printed: `H = (2/w₁)·#Pic(O_{d₁})` when `d₂ = d₁ℓ^{2k}`. Correct: `(4/w₁)·#Pic(O_{d₁})`.
The value `v_ℓ(F(0)) = (2/w₁)·#Pic(O_{d₁})` of Theorem 1.5 is right, but in the product
(1.1) over `x² ≤ d₁d₂` the argument `m = 0` occurs twice, at `x = ±√(d₁d₂)`.

| d₁ | d₂ | ℓ | actual | with `H = 2h/w₁` | with `H = 4h/w₁` |
|----|----|---|------|------|------|
| −7 | −28 | 2 | 2 | 1 | 2 |
| −15 | −60 | 2 | 4 | 2 | 4 |
| −3 | −12 | 2 | 8/3 | 7/3 | 8/3 |

(`J(−7, −28) = −3375 − 16581375 = −2·3⁶·5³·7·13`, so `v₂(J²) = 2`; and [LV15b, Rem 1.2]
itself gives `F(0) = 2^{1/3}` for `(−3, −12)`, which must be counted twice to reach
`v₂(J^{2/3}) = 8/3`, `J(−3, −12) = 54000`.)

### E10. Conjecture 2.4.3 = [LV15b, Conj 1.7]: the factor `ε_ℓ(x)`

The local factors at `p ≠ ℓ` printed in the conjecture are correct (they are case (c) of
Theorem B in `proofs/q-3-0-1.md`). The factor at `ℓ` is not: besides the misprinted
subscripts noted in E7, its last line ("1 otherwise", i.e. for `ℓ ∣ f`) should be the
ramification index `e ∈ {1, 2}` of `ℓ` in `ℚ(√d_{(ℓ)})`, and the factor must vanish unless
`ℓ` is the only finite prime `p` with `(d_{(ℓ)}, −m_x)_p = −1`. The correct factor is `E_ℓ(m_x)`
of Theorem A. On the audit grid the conjecture with its printed `ε_ℓ` fails in a small
number of cases, all with `ℓ ∣ f`; with `E_ℓ` it holds in every case.

### What E7 asked to be checked, now answered

- `ρ(m)` in Theorem 2.4.2 is `0` if `(d₁, −m)_p = −1` for **some** `p ∣ d₁`, `p ∤ f₁ℓ`.
- In `c_p` of Conjecture 2.4.3 the condition is `v_p(m) = 2` exactly ([LV15b, Prop. 7.12]
  prints `v_p(m) ≤ 2`; `v_p(m) ≥ 2` is automatic there).
- `m` in `v_p(m)`, `v_ℓ(m)`, `(d_{(p)}, −m)_p` is `m_x`; `d_ℓ` is `d_{(ℓ)}`.
- Normalization: with `J^{8/(w₁w₂)}` the product runs over both signs of `x`
  ([LV15b, §2]: `v(F(m)) = (4/(C w₁w₂))·Σ…` with `C = 2` unless `x = 0`).
