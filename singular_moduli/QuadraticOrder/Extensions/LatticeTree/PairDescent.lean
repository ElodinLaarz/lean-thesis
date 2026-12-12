import QuadraticOrder.Extensions.LatticeTree.Invariants

/-!
# Pairs of matrices with invariants multiplied by squares: the descent

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Section 7 of `proofs/thm-local-pair.md`: from a zero of `Z² = d₁ X² - m Y²` in `ℤ_p` a pair
of matrices over `ℤ_p` with invariants `(d₁, d₂, x)` is constructed, in two parts.  First
a pair with invariants `(c₁² d₁, c₂² d₂, c₁ c₂ x)` is written down.  Then the squares are
removed, one factor `p²` at a time, by the descent step: a pair with invariants
`(p² d, d₂, p x)` gives a pair with invariants `(d, d₂, x)` if `d ≡ 0, 1 (mod 4)` and
`x ≡ d d₂ (mod 2)`.

**Human-readable companion.** `proofs/thm-local-pair.md`, (6.1) and Section 7.

**This file defines** (in the namespace `QuadraticOrder`):

* `ExistsPair d₁ d₂ x` — for `d₁, d₂, x ∈ ℤ_p`: there are two matrices over `ℤ_p` with
  discriminants `d₁`, `d₂` and invariant `x`

**and proves:**

* `pairInvariant_eq_entries`, `matrixDisc_eq_entries` — (6.1): the invariants in terms of
  the entries
* `existsPair_iff` — a pair exists exactly when there are `h, B, C, h', b, c` with
  `h² + 4BC = d₁`, `h'² + 4bc = d₂`, `h h' + 2(Bc + Cb) = x`
* `ExistsPair.symm`, `ExistsPair.of_isUnit_mul` — the symmetries used in (7.4)
* `exists_sq_sub_eq`, `existsPair_of_zero` — (7.1): from a zero, a pair with invariants
  `(c₁² d₁, c₂² d₂, c₁ c₂ x)`
* `two_dvd_of_ne_two`, `four_dvd_of_ne_two`, `two_dvd_natCast_mul`,
  `four_dvd_natCast_sq_mul`, `two_dvd_of_two_dvd_sq`, `two_dvd_sq_add_self` — (7.2): the
  congruence conditions are empty for odd `p` and stable under the scalings of (7.4)
* `exists_coords_of_isUnit` — (7.3), Case 2, in coordinates
* `ExistsPair.descent` — (7.3): the descent step
* `ExistsPair.descent_pow`, `ExistsPair.of_mul_sq` — (7.4): removing the squares

**Proof strategy.** As in the companion.  The discriminant and the invariant `x` of a
pair depend only on the six numbers `h = τ₁ 0 0 - τ₁ 1 1`, `B = τ₁ 0 1`, `C = τ₁ 1 0` and
`h', b, c` (6.1), so every construction is done on these coordinates: transposition is
the exchange `B ↔ C`, `b ↔ c`.  In Case 2 of the descent step the new coordinates are
`(-ρ, -k, C)` and `(h' - 2μc, G, pc)`; the relations (7.3.2) and (7.3.3) of the companion
are obtained by cancelling `4C` and `2C`, and each identity is checked by
`linear_combination`.  The congruence conditions are stated as divisibility by `4` and
`2` in `ℤ_p`, so that one proof covers all primes: for odd `p` the numbers `2` and `4`
are units.

**Divergence from thesis.** Not in the thesis.

**Status.** WP-N (N7d) proved.
-/

namespace QuadraticOrder

open Matrix

/-! ### The invariants in terms of the entries: (6.1) -/

/-- **(6.1), the invariant.**  For two `2 × 2` matrices over a commutative ring,
`x(τ₁, τ₂) = (α₁ - δ₁)(α₂ - δ₂) + 2 (β₁ γ₂ + γ₁ β₂)`, where `α, β, γ, δ` are the entries
`τ 0 0`, `τ 0 1`, `τ 1 0`, `τ 1 1`. -/
theorem pairInvariant_eq_entries {R : Type*} [CommRing R] (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) R) :
    pairInvariant τ₁ τ₂ = (τ₁ 0 0 - τ₁ 1 1) * (τ₂ 0 0 - τ₂ 1 1) +
      2 * (τ₁ 0 1 * τ₂ 1 0 + τ₁ 1 0 * τ₂ 0 1) := by
  simp only [pairInvariant, trace_fin_two, mul_apply, Fin.sum_univ_two]
  ring

variable {p : ℕ} [Fact p.Prime]

/-- **(6.1), the discriminant.**  For a matrix over `ℤ_p` with entries `α, β, γ, δ`,
`disc τ = (α - δ)² + 4 β γ`. -/
theorem matrixDisc_eq_entries (τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    matrixDisc τ = (τ 0 0 - τ 1 1) ^ 2 + 4 * τ 0 1 * τ 1 0 := by
  rw [matrixDisc, trace_fin_two, det_fin_two]
  ring

/-! ### Pairs with invariants in `ℤ_p` -/

/-- There is a **pair of matrices over `ℤ_p` with invariants `(d₁, d₂, x)`**, for
`d₁, d₂, x ∈ ℤ_p`: two matrices with discriminants `d₁`, `d₂` and
`2 tr(τ₁ τ₂) - tr τ₁ tr τ₂ = x`.  For integers `d₁, d₂, x` this says that some pair
satisfies `HasInvariants`. -/
def ExistsPair (d₁ d₂ x : ℤ_[p]) : Prop :=
  ∃ τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p],
    matrixDisc τ₁ = d₁ ∧ matrixDisc τ₂ = d₂ ∧ pairInvariant τ₁ τ₂ = x

variable {d₁ d₂ d x : ℤ_[p]}

/-- A pair with invariants `(d₁, d₂, x)` exists exactly when there are
`h, B, C, h', b, c ∈ ℤ_p` with `h² + 4BC = d₁`, `h'² + 4bc = d₂` and
`h h' + 2(Bc + Cb) = x`: by (6.1), with `h = α - δ`. -/
theorem existsPair_iff :
    ExistsPair d₁ d₂ x ↔ ∃ h B C h' b c : ℤ_[p], h ^ 2 + 4 * B * C = d₁ ∧
      h' ^ 2 + 4 * b * c = d₂ ∧ h * h' + 2 * (B * c + C * b) = x := by
  constructor
  · rintro ⟨τ₁, τ₂, h₁, h₂, hx⟩
    exact ⟨τ₁ 0 0 - τ₁ 1 1, τ₁ 0 1, τ₁ 1 0, τ₂ 0 0 - τ₂ 1 1, τ₂ 0 1, τ₂ 1 0,
      by rw [← h₁, matrixDisc_eq_entries], by rw [← h₂, matrixDisc_eq_entries],
      by rw [← hx, pairInvariant_eq_entries]⟩
  · rintro ⟨h, B, C, h', b, c, h₁, h₂, hx⟩
    refine ⟨!![h, B; C, 0], !![h', b; c, 0], ?_, ?_, ?_⟩
    · rw [matrixDisc_eq_entries, ← h₁]
      simp
    · rw [matrixDisc_eq_entries, ← h₂]
      simp
    · rw [pairInvariant_eq_entries, ← hx]
      simp

/-- Exchanging the two matrices exchanges `d₁` and `d₂` and keeps `x`. -/
theorem ExistsPair.symm (h : ExistsPair d₁ d₂ x) : ExistsPair d₂ d₁ x := by
  obtain ⟨τ₁, τ₂, h₁, h₂, hx⟩ := h
  exact ⟨τ₂, τ₁, h₂, h₁, by rw [pairInvariant_comm]; exact hx⟩

/-- Dividing the first matrix by a unit `u`: a pair with invariants `(u² d₁, d₂, u x)`
gives a pair with invariants `(d₁, d₂, x)`. -/
theorem ExistsPair.of_isUnit_mul {u : ℤ_[p]} (hu : IsUnit u)
    (h : ExistsPair (u ^ 2 * d₁) d₂ (u * x)) : ExistsPair d₁ d₂ x := by
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  obtain ⟨h, B, C, h', b, c, h₁, h₂, hx⟩ := existsPair_iff.mp h
  refine existsPair_iff.mpr ⟨h * u', B * u', C * u', h', b, c, ?_, h₂, ?_⟩
  · linear_combination u' ^ 2 * h₁ + d₁ * (u * u' + 1) * hu'
  · linear_combination u' * hx + x * hu'

/-! ### (7.1): a pair with invariants multiplied by squares -/

/-- **(7.1.1) of `proofs/thm-local-pair.md`.**  If `Z² = d₁ X² - m Y²` has a nonzero
solution, there are `r, s, c` with `c ≠ 0` and `r² - d₁ s² = 4 m d₁ c²`: take
`(2 d₁ X, 2 Z, Y)` if `Y ≠ 0`, and `(Z² (1 + m), X Z (m - 1), X Z)` if `Y = 0`. -/
theorem exists_sq_sub_eq {m : ℤ_[p]} (hd₁ : d₁ ≠ 0)
    (h : ∃ X Y Z : ℤ_[p], (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ Z ^ 2 = d₁ * X ^ 2 + -m * Y ^ 2) :
    ∃ r s c : ℤ_[p], c ≠ 0 ∧ r ^ 2 - d₁ * s ^ 2 = 4 * m * d₁ * c ^ 2 := by
  obtain ⟨X, Y, Z, hne, h⟩ := h
  by_cases hY : Y = 0
  · -- `Y = 0`: then `Z² = d₁ X²`, and `X ≠ 0`, `Z ≠ 0`
    subst hY
    have hz : Z ^ 2 = d₁ * X ^ 2 := by linear_combination h
    have hX : X ≠ 0 := by
      rintro rfl
      have hZ : Z = 0 := by simpa using hz
      simp [hZ] at hne
    have hZ : Z ≠ 0 := by
      rintro rfl
      have : d₁ * X ^ 2 = 0 := by linear_combination -hz
      exact mul_ne_zero hd₁ (pow_ne_zero 2 hX) this
    exact ⟨Z ^ 2 * (1 + m), X * Z * (m - 1), X * Z, mul_ne_zero hX hZ, by
      linear_combination Z ^ 2 * (1 + m) ^ 2 * hz⟩
  · exact ⟨2 * d₁ * X, 2 * Z, Y, hY, by linear_combination -4 * d₁ * h⟩

/-- **(7.1) of `proofs/thm-local-pair.md`.**  Let `4 m = d₁ d₂ - x²` and `d₁ ≠ 0` in
`ℤ_p`.  If `Z² = d₁ X² - m Y²` has a nonzero solution, there are `c₁, c₂ ≠ 0` and a pair
of matrices with invariants `(c₁² d₁, c₂² d₂, c₁ c₂ x)`: the matrices
`!![0, d₁; 1, 0]` and `!![r, d₁ (c x - s); c x + s, -r]`, with `c₁ = 2`, `c₂ = 2 c d₁`. -/
theorem existsPair_of_zero {m : ℤ_[p]} (hm : 4 * m = d₁ * d₂ - x ^ 2) (hd₁ : d₁ ≠ 0)
    (h : ∃ X Y Z : ℤ_[p], (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ Z ^ 2 = d₁ * X ^ 2 + -m * Y ^ 2) :
    ∃ c₁ c₂ : ℤ_[p], c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ ExistsPair (c₁ ^ 2 * d₁) (c₂ ^ 2 * d₂) (c₁ * c₂ * x) := by
  obtain ⟨r, s, c, hc, hrs⟩ := exists_sq_sub_eq hd₁ h
  have h2 : (2 : ℤ_[p]) ≠ 0 := two_ne_zero
  refine ⟨2, 2 * c * d₁, h2, mul_ne_zero (mul_ne_zero h2 hc) hd₁, existsPair_iff.mpr
    ⟨0, d₁, 1, 2 * r, d₁ * (c * x - s), c * x + s, by ring, ?_, by ring⟩⟩
  linear_combination 4 * hrs + 4 * d₁ * c ^ 2 * hm

/-! ### (7.2): the congruence conditions -/

/-- For odd `p`, every element of `ℤ_p` is divisible by `2`. -/
theorem two_dvd_of_ne_two (hp : p ≠ 2) (y : ℤ_[p]) : (2 : ℤ_[p]) ∣ y :=
  ((isUnit_iff_not_dvd 2).mpr (not_dvd_two hp)).dvd

/-- For odd `p`, every element of `ℤ_p` is divisible by `4`. -/
theorem four_dvd_of_ne_two (hp : p ≠ 2) (y : ℤ_[p]) : (4 : ℤ_[p]) ∣ y := by
  have h2 := (isUnit_iff_not_dvd (2 : ℤ_[p])).mpr (not_dvd_two hp)
  have h4 : IsUnit (4 : ℤ_[p]) := by
    rw [show (4 : ℤ_[p]) = 2 * 2 by norm_num]
    exact h2.mul h2
  exact h4.dvd

/-- **(7.2).**  `p y` is divisible by `2` in `ℤ_p`, for every prime `p`. -/
theorem two_dvd_natCast_mul (y : ℤ_[p]) : (2 : ℤ_[p]) ∣ (p : ℤ_[p]) * y := by
  by_cases hp : p = 2
  · rw [natCast_eq_two hp]
    exact dvd_mul_right _ _
  · exact two_dvd_of_ne_two hp _

/-- **(7.2).**  `p² y` is divisible by `4` in `ℤ_p`, for every prime `p`. -/
theorem four_dvd_natCast_sq_mul (y : ℤ_[p]) : (4 : ℤ_[p]) ∣ (p : ℤ_[p]) ^ 2 * y := by
  by_cases hp : p = 2
  · rw [natCast_eq_two hp]
    exact ⟨y, by ring⟩
  · exact four_dvd_of_ne_two hp _

/-- In `ℤ_p`, if `2` divides `y²` then `2` divides `y`: `2` is a unit or a prime. -/
theorem two_dvd_of_two_dvd_sq {y : ℤ_[p]} (h : (2 : ℤ_[p]) ∣ y ^ 2) : (2 : ℤ_[p]) ∣ y := by
  by_cases hp : p = 2
  · have h2 : Prime (2 : ℤ_[p]) := natCast_eq_two hp ▸ PadicInt.prime_p
    exact h2.dvd_of_dvd_pow h
  · exact two_dvd_of_ne_two hp _

/-- In `ℤ_p`, `y² + y` is divisible by `2`: one of `y`, `y + 1` is even when `p = 2`. -/
theorem two_dvd_sq_add_self (y : ℤ_[p]) : (2 : ℤ_[p]) ∣ y ^ 2 + y := by
  by_cases hp : p = 2
  · rcases two_dvd_or_two_dvd_sub_one hp y with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n * (y + 1), by rw [hn]; ring⟩
    · exact ⟨y * (n + 1), by linear_combination y * hn⟩
  · exact two_dvd_of_ne_two hp _

/-! ### (7.3): the descent step -/

/-- **(7.3) of `proofs/thm-local-pair.md`, Case 2, in coordinates.**  Let
`h² + 4BC = p² d` and `h h' + 2(Bc + Cb) = p x` with `C` a unit, and suppose
`d ≡ 0, 1 (mod 4)` and `x ≡ d (h'² + 4bc) (mod 2)`.  Then there are coordinates
`(H₁, B₁, C₁)`, `(H₂, b₂, c₂)` with `H₁² + 4 B₁ C₁ = d`, `H₂² + 4 b₂ c₂ = h'² + 4bc` and
`H₁ H₂ + 2 (B₁ c₂ + C₁ b₂) = x`: namely `(-ρ, -k, C)` and `(h' - 2μc, G, pc)`. -/
theorem exists_coords_of_isUnit {h B C h' b c : ℤ_[p]} (hC : IsUnit C)
    (h1 : h ^ 2 + 4 * B * C = (p : ℤ_[p]) ^ 2 * d)
    (h2 : h * h' + 2 * (B * c + C * b) = (p : ℤ_[p]) * x)
    (hd : (4 : ℤ_[p]) ∣ d ∨ (4 : ℤ_[p]) ∣ d - 1)
    (hx : (2 : ℤ_[p]) ∣ x - d * (h' ^ 2 + 4 * b * c)) :
    ∃ H₁ B₁ C₁ H₂ b₂ c₂ : ℤ_[p], H₁ ^ 2 + 4 * B₁ * C₁ = d ∧
      H₂ ^ 2 + 4 * b₂ * c₂ = h' ^ 2 + 4 * b * c ∧ H₁ * H₂ + 2 * (B₁ * c₂ + C₁ * b₂) = x := by
  have hC0 : C ≠ 0 := hC.ne_zero
  have h20 : (2 : ℤ_[p]) ≠ 0 := two_ne_zero
  have h40 : (4 : ℤ_[p]) ≠ 0 := by norm_num
  obtain ⟨C', hC'⟩ := hC.exists_right_inv
  -- `ρ ∈ {0, 1}` with `ρ² - d = 4 q`
  obtain ⟨ρ, hρ, q, hq⟩ : ∃ ρ : ℤ_[p], (ρ = 0 ∨ ρ = 1) ∧ ∃ q, ρ ^ 2 - d = 4 * q := by
    rcases hd with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨0, Or.inl rfl, -q, by rw [hq]; ring⟩
    · exact ⟨1, Or.inr rfl, -q, by linear_combination -hq⟩
  -- `μ` with `2 C μ = h + p ρ`: `h² = p² d - 4BC` makes `h + p ρ` even
  obtain ⟨μ₀, hμ₀⟩ : (2 : ℤ_[p]) ∣ h + (p : ℤ_[p]) * ρ := by
    have hsq : (2 : ℤ_[p]) ∣ (h + (p : ℤ_[p]) * ρ) ^ 2 := by
      obtain ⟨n, hn⟩ := two_dvd_natCast_mul (p := p) ((p : ℤ_[p]) * (d + ρ ^ 2) + 2 * h * ρ)
      exact ⟨n - 2 * B * C, by linear_combination h1 + hn⟩
    exact two_dvd_of_two_dvd_sq hsq
  set μ : ℤ_[p] := C' * μ₀ with hμdef
  have hμ : 2 * C * μ = h + (p : ℤ_[p]) * ρ := by
    rw [hμdef]
    linear_combination 2 * μ₀ * hC' - hμ₀
  -- `k` with `4 C k = ρ² - d`
  set k : ℤ_[p] := C' * q with hkdef
  have hk : 4 * C * k = ρ ^ 2 - d := by
    rw [hkdef]
    linear_combination 4 * q * hC' - hq
  -- `w` with `2 w = x + ρ h'`
  obtain ⟨w, hw⟩ : (2 : ℤ_[p]) ∣ x + ρ * h' := by
    obtain ⟨j, hj⟩ := hx
    rcases hρ with rfl | rfl
    · -- `ρ = 0`: `d = -4 q`, so `x ≡ d (h'² + 4bc) ≡ 0`
      exact ⟨j - 2 * q * (h' ^ 2 + 4 * b * c), by
        linear_combination hj - (h' ^ 2 + 4 * b * c) * hq⟩
    · -- `ρ = 1`: `d = 1 - 4 q`, so `x + h' ≡ h'² + h' ≡ 0`
      obtain ⟨n, hn⟩ := two_dvd_sq_add_self h'
      exact ⟨j - 2 * q * (h' ^ 2 + 4 * b * c) + 2 * b * c + n, by
        linear_combination hj - (h' ^ 2 + 4 * b * c) * hq + hn⟩
  -- `G` with `C G = w - c ρ μ + c p k`
  set G : ℤ_[p] := C' * (w - c * ρ * μ + c * (p : ℤ_[p]) * k) with hGdef
  have hG : C * G = w - c * ρ * μ + c * (p : ℤ_[p]) * k := by
    rw [hGdef]
    linear_combination (w - c * ρ * μ + c * (p : ℤ_[p]) * k) * hC'
  -- (7.3.2): `B = C μ² - h μ - p² k`
  have hB : B = C * μ ^ 2 - h * μ - (p : ℤ_[p]) ^ 2 * k := by
    apply mul_left_cancel₀ (mul_ne_zero h40 hC0)
    linear_combination h1 - (2 * C * μ - h + (p : ℤ_[p]) * ρ) * hμ + (p : ℤ_[p]) ^ 2 * hk
  -- (7.3.3): `p G = b + h' μ - c μ²`
  have hpG : (p : ℤ_[p]) * G = b + h' * μ - c * μ ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero h20 hC0)
    linear_combination 2 * (p : ℤ_[p]) * hG - h2 + (2 * c * μ - h') * hμ - (p : ℤ_[p]) * hw +
      2 * c * hB
  -- the new coordinates `(-ρ, -k, C)` and `(h' - 2 μ c, G, p c)`
  refine ⟨-ρ, -k, C, h' - 2 * μ * c, G, (p : ℤ_[p]) * c, ?_, ?_, ?_⟩
  · linear_combination -hk
  · linear_combination 4 * c * hpG
  · linear_combination 2 * hG - hw

/-- **(7.3) of `proofs/thm-local-pair.md`: the descent step.**  Let `d, d₂, x ∈ ℤ_p` with
`d ≡ 0` or `1 (mod 4)` and `x ≡ d d₂ (mod 2)` (both conditions are empty for odd `p`).
If there is a pair of matrices over `ℤ_p` with invariants `(p² d, d₂, p x)`, there is one
with invariants `(d, d₂, x)`. -/
theorem ExistsPair.descent (hd : (4 : ℤ_[p]) ∣ d ∨ (4 : ℤ_[p]) ∣ d - 1)
    (hx : (2 : ℤ_[p]) ∣ x - d * d₂)
    (hE : ExistsPair ((p : ℤ_[p]) ^ 2 * d) d₂ ((p : ℤ_[p]) * x)) : ExistsPair d d₂ x := by
  obtain ⟨h, B, C, h', b, c, h1, rfl, h2⟩ := existsPair_iff.mp hE
  have hpp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  by_cases hC : IsUnit C
  · -- Case 2: `C` is a unit
    obtain ⟨H₁, B₁, C₁, H₂, b₂, c₂, e₁, e₂, e₃⟩ := exists_coords_of_isUnit hC h1 h2 hd hx
    exact existsPair_iff.mpr ⟨H₁, B₁, C₁, H₂, b₂, c₂, e₁, e₂, e₃⟩
  by_cases hB : IsUnit B
  · -- Case 3: `B` is a unit; Case 2 for the transposed matrices, transposed back
    obtain ⟨H₁, B₁, C₁, H₂, b₂, c₂, e₁, e₂, e₃⟩ := exists_coords_of_isUnit (h := h) (B := C)
      (C := B) (h' := h') (b := c) (c := b) (x := x) hB (by linear_combination h1)
      (by linear_combination h2) hd
      (by rwa [show h' ^ 2 + 4 * c * b = h' ^ 2 + 4 * b * c by ring])
    exact existsPair_iff.mpr ⟨H₁, C₁, B₁, H₂, c₂, b₂, by linear_combination e₁,
      by linear_combination e₂, by linear_combination e₃⟩
  · -- Case 1: `p ∣ B` and `p ∣ C`; then `p ∣ h`, and the first matrix is divided by `p`
    obtain ⟨C', rfl⟩ := not_not.mp (mt (isUnit_iff_not_dvd C).mpr hC)
    obtain ⟨B', rfl⟩ := not_not.mp (mt (isUnit_iff_not_dvd B).mpr hB)
    obtain ⟨h'', rfl⟩ : (p : ℤ_[p]) ∣ h :=
      hpp.dvd_of_dvd_pow (n := 2) ⟨(p : ℤ_[p]) * (d - 4 * B' * C'), by linear_combination h1⟩
    refine existsPair_iff.mpr ⟨h'', B', C', h', b, c, ?_, rfl, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 hpp.ne_zero)
      linear_combination h1
    · apply mul_left_cancel₀ hpp.ne_zero
      linear_combination h2

/-! ### (7.4): removing the squares -/

/-- **(7.4), one matrix.**  Let `d ≡ 0, 1 (mod 4)` and `x ≡ d d₂ (mod 2)` in `ℤ_p`.  If
there is a pair with invariants `(p^(2k) d, d₂, p^k x)`, there is one with invariants
`(d, d₂, x)`: the descent step, `k` times. -/
theorem ExistsPair.descent_pow (k : ℕ) (hd : (4 : ℤ_[p]) ∣ d ∨ (4 : ℤ_[p]) ∣ d - 1)
    (hx : (2 : ℤ_[p]) ∣ x - d * d₂)
    (h : ExistsPair ((p : ℤ_[p]) ^ (2 * k) * d) d₂ ((p : ℤ_[p]) ^ k * x)) :
    ExistsPair d d₂ x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    -- (7.2): the conditions hold for `(p^(2k) d, d₂, p^k x)`
    have hd' : (4 : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (2 * k) * d ∨
        (4 : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (2 * k) * d - 1 := by
      cases k with
      | zero => simpa using hd
      | succ j =>
        refine Or.inl ?_
        rw [show (p : ℤ_[p]) ^ (2 * (j + 1)) * d = (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (2 * j) * d)
          by ring]
        exact four_dvd_natCast_sq_mul _
    have hx' : (2 : ℤ_[p]) ∣ (p : ℤ_[p]) ^ k * x - (p : ℤ_[p]) ^ (2 * k) * d * d₂ := by
      cases k with
      | zero => simpa using hx
      | succ j =>
        rw [show (p : ℤ_[p]) ^ (j + 1) * x - (p : ℤ_[p]) ^ (2 * (j + 1)) * d * d₂ =
          (p : ℤ_[p]) * ((p : ℤ_[p]) ^ j * x - (p : ℤ_[p]) ^ (2 * j + 1) * d * d₂) by ring]
        exact two_dvd_natCast_mul _
    apply ExistsPair.descent hd' hx'
    rwa [show (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (2 * k) * d) = (p : ℤ_[p]) ^ (2 * (k + 1)) * d
      by ring, show (p : ℤ_[p]) * ((p : ℤ_[p]) ^ k * x) = (p : ℤ_[p]) ^ (k + 1) * x by ring]

/-- **(7.4) of `proofs/thm-local-pair.md`: removing the squares.**  Let
`d₁, d₂ ≡ 0, 1 (mod 4)` and `x ≡ d₁ d₂ (mod 2)` in `ℤ_p`, and let `c₁, c₂ ≠ 0`.  If
there is a pair of matrices over `ℤ_p` with invariants `(c₁² d₁, c₂² d₂, c₁ c₂ x)`,
there is one with invariants `(d₁, d₂, x)`. -/
theorem ExistsPair.of_mul_sq {c₁ c₂ : ℤ_[p]} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hd₁ : (4 : ℤ_[p]) ∣ d₁ ∨ (4 : ℤ_[p]) ∣ d₁ - 1)
    (hd₂ : (4 : ℤ_[p]) ∣ d₂ ∨ (4 : ℤ_[p]) ∣ d₂ - 1) (hx : (2 : ℤ_[p]) ∣ x - d₁ * d₂)
    (h : ExistsPair (c₁ ^ 2 * d₁) (c₂ ^ 2 * d₂) (c₁ * c₂ * x)) : ExistsPair d₁ d₂ x := by
  -- `c_i = u_i p^(k_i)` with units `u_i`
  have e₁ := PadicInt.unitCoeff_spec hc₁
  have e₂ := PadicInt.unitCoeff_spec hc₂
  generalize c₁.valuation = k₁ at e₁
  generalize c₂.valuation = k₂ at e₂
  generalize PadicInt.unitCoeff hc₁ = u₁ at e₁
  generalize PadicInt.unitCoeff hc₂ = u₂ at e₂
  -- divide the two matrices by `u₁`, `u₂`
  have h' : ExistsPair ((p : ℤ_[p]) ^ (2 * k₁) * d₁) ((p : ℤ_[p]) ^ (2 * k₂) * d₂)
      ((p : ℤ_[p]) ^ k₁ * ((p : ℤ_[p]) ^ k₂ * x)) := by
    apply ExistsPair.of_isUnit_mul u₁.isUnit
    apply ExistsPair.symm
    apply ExistsPair.of_isUnit_mul u₂.isUnit
    apply ExistsPair.symm
    convert h using 1
    · rw [e₁]; ring
    · rw [e₂]; ring
    · rw [e₁, e₂]; ring
  -- (7.2): the conditions for the first descent
  have hx' : (2 : ℤ_[p]) ∣ (p : ℤ_[p]) ^ k₂ * x - d₁ * ((p : ℤ_[p]) ^ (2 * k₂) * d₂) := by
    cases k₂ with
    | zero => simpa using hx
    | succ j =>
      rw [show (p : ℤ_[p]) ^ (j + 1) * x - d₁ * ((p : ℤ_[p]) ^ (2 * (j + 1)) * d₂) =
        (p : ℤ_[p]) * ((p : ℤ_[p]) ^ j * x - (p : ℤ_[p]) ^ (2 * j + 1) * d₁ * d₂) by ring]
      exact two_dvd_natCast_mul _
  -- descend on the first matrix, exchange, descend on the second, exchange
  have h'' := (ExistsPair.descent_pow k₁ hd₁ hx' h').symm
  exact (ExistsPair.descent_pow k₂ hd₂ (by rwa [mul_comm d₂ d₁]) h'').symm

end QuadraticOrder
