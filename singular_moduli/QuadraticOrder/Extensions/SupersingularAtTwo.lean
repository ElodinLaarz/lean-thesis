import QuadraticOrder.Extensions.LocalCount

/-!
# The index condition of Theorem F: congruences and the symbol at `2`, for integers

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Proposition 6 (2) of `proofs/thm-global-count.md` says that `(d̃₁, -m̃)_ℓ = 1` when
`ℓ ∤ m̃`.  At `ℓ = 2` its proof reads the class of `-m̃` modulo `4` or `8` off the equation
`4 m̃ = d̃₁ d̃₂ - x̃²` and applies one of the two criteria (4.1), (4.2) of
`proofs/thm-local-pair.md`.  This file contains these two ingredients for integers; they
are assembled in `Extensions/SupersingularIndex.lean`.

**Human-readable companion.** `proofs/thm-global-count.md`: Proposition 6 (2), the case
`ℓ = 2`, with (6.3).

**This file proves** (in the namespace `QuadraticOrder`):

* `sq_emod_eight` — a square is `0`, `1` or `4` modulo `8`
* `exists_eq_two_mul_of_four_mul` — (6.3): if `4 m = 4 e D - x²`, then `x = 2 y` and
  `m = e D - y²`
* `emod_four_eq_three_of_odd` — for `e ≡ 3 (mod 4)`, `D ≡ 0, 1 (mod 4)` and `m = e D - y²`
  odd: `m ≡ 3 (mod 4)`
* `neg_emod_eight_of_odd` — for `D ≡ 0, 1 (mod 4)` and `m = 2 u D - y²` odd:
  `-m ≡ 1` or `-m ≡ 1 - 2 u (mod 8)`
* `four_dvd_intCast_sub_one_iff` — `w ≡ 1 (mod 4)` in `ℤ_2` exactly when `w % 4 = 1`
* `hilbertSym_two_eq_one_of_odd` — (4.1) for integers: `(u, v)_2 = 1` for odd `u`, `v`
  of which one is `≡ 1 (mod 4)`
* `hilbertSym_two_eq_one_of_two_mul` — (4.2) for integers: `(2 u, v)_2 = 1` for odd `u`,
  `v` with `v ≡ 1` or `v ≡ 1 - 2 u (mod 8)`

**Proof strategy.** The congruences are proved by writing the residues out and calling
`omega`; the squares are handled through `sq_emod_eight`.  The two statements on the
symbol translate `hasZero_iff_of_isUnit` and `hasZero_two_mul_iff`, which are stated for
units of `ℤ_2`, to integers, through `hilbertSym_eq_one_iff_hasZero`.

**Divergence from thesis.** Not in the thesis.

**Status.** WP-N (N8a) proved.
-/

namespace QuadraticOrder

/-! ### Congruences modulo `4` and `8` -/

/-- The square of an integer is `0`, `1` or `4` modulo `8`. -/
theorem sq_emod_eight (y : ℤ) : y ^ 2 % 8 = 0 ∨ y ^ 2 % 8 = 1 ∨ y ^ 2 % 8 = 4 := by
  rcases Int.emod_two_eq_zero_or_one y with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
    have h1 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · exact Or.inr (Or.inl (sq_emod_eight_of_odd h))

/-- If `4 m = 4 e D - x²`, then `x` is even, `x = 2 y`, and `m = e D - y²`: (6.3) of
`proofs/thm-global-count.md`. -/
theorem exists_eq_two_mul_of_four_mul {e D x m : ℤ} (hm : 4 * m = 4 * e * D - x ^ 2) :
    ∃ y : ℤ, x = 2 * y ∧ m = e * D - y ^ 2 := by
  obtain ⟨y, rfl | rfl⟩ := Int.even_or_odd' x
  · refine ⟨y, rfl, ?_⟩
    have h : 4 * m = 4 * (e * D - y ^ 2) := by rw [hm]; ring
    omega
  · exfalso
    have h : 4 * m = 4 * (e * D - y ^ 2 - y) - 1 := by rw [hm]; ring
    omega

/-- Let `m = e D - y²` be odd, with `e ≡ 3 (mod 4)` and `D ≡ 0, 1 (mod 4)`.  Then
`m ≡ 3 (mod 4)`: if `D ≡ 0` then `y` is odd, and if `D ≡ 1` then `y` is even. -/
theorem emod_four_eq_three_of_odd {e D y m : ℤ} (hm : m = e * D - y ^ 2) (he : e % 4 = 3)
    (hD : D % 4 = 0 ∨ D % 4 = 1) (hodd : m % 2 = 1) : m % 4 = 3 := by
  have hy := sq_emod_eight y
  obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j + 3 := ⟨e / 4, by omega⟩
  rcases hD with h | h
  · obtain ⟨i, rfl⟩ : ∃ i, D = 4 * i := ⟨D / 4, by omega⟩
    have h1 : m = 4 * (4 * (j * i) + 3 * i) - y ^ 2 := by rw [hm]; ring
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, D = 4 * i + 1 := ⟨D / 4, by omega⟩
    have h1 : m = 4 * (4 * (j * i) + j + 3 * i) + 3 - y ^ 2 := by rw [hm]; ring
    omega

/-- Let `m = 2 u D - y²` be odd, with `D ≡ 0, 1 (mod 4)`.  Then `y` is odd, so
`y² ≡ 1 (mod 8)`, and `-m ≡ 1 (mod 8)` if `D ≡ 0 (mod 4)`, `-m ≡ 1 - 2 u (mod 8)` if
`D ≡ 1 (mod 4)`. -/
theorem neg_emod_eight_of_odd {u D y m : ℤ} (hm : m = 2 * u * D - y ^ 2)
    (hD : D % 4 = 0 ∨ D % 4 = 1) (hodd : m % 2 = 1) :
    -m % 8 = 1 ∨ (-m + 2 * u) % 8 = 1 := by
  have hy := sq_emod_eight y
  rcases hD with h | h
  · obtain ⟨i, rfl⟩ : ∃ i, D = 4 * i := ⟨D / 4, by omega⟩
    have h1 : m = 8 * (u * i) - y ^ 2 := by rw [hm]; ring
    left
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, D = 4 * i + 1 := ⟨D / 4, by omega⟩
    have h1 : m = 8 * (u * i) + 2 * u - y ^ 2 := by rw [hm]; ring
    right
    omega

/-! ### The symbol at `2`, for integers -/

/-- An integer `w` is `≡ 1 (mod 4)` in `ℤ_2` exactly when `w % 4 = 1`. -/
theorem four_dvd_intCast_sub_one_iff (w : ℤ) : (4 : ℤ_[2]) ∣ (w : ℤ_[2]) - 1 ↔ w % 4 = 1 := by
  rw [← Int.cast_one, ← Int.cast_sub, four_dvd_intCast_iff]
  omega

/-- **(4.1) of `proofs/thm-local-pair.md`, for integers.**  For odd integers `u`, `v` of
which one is `≡ 1 (mod 4)`, the symbol `(u, v)_2` is `1`. -/
theorem hilbertSym_two_eq_one_of_odd {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : u % 4 = 1 ∨ v % 4 = 1) : hilbertSym 2 u v = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; omega
  have hv0 : v ≠ 0 := by rintro rfl; omega
  rw [hilbertSym_eq_one_iff_hasZero hu0 hv0,
    hasZero_iff_of_isUnit (isUnit_intCast_of_not_dvd (u := u) (by omega))
      (isUnit_intCast_of_not_dvd (u := v) (by omega)),
    four_dvd_intCast_sub_one_iff, four_dvd_intCast_sub_one_iff]
  exact h

/-- **(4.2) of `proofs/thm-local-pair.md`, for integers.**  For odd integers `u`, `v`
with `v ≡ 1 (mod 8)` or `v ≡ 1 - 2 u (mod 8)`, the symbol `(2 u, v)_2` is `1`. -/
theorem hilbertSym_two_eq_one_of_two_mul {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : v % 8 = 1 ∨ (v + 2 * u) % 8 = 1) : hilbertSym 2 (2 * u) v = 1 := by
  have hu0 : 2 * u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by rintro rfl; omega
  have hU : IsUnit (u : ℤ_[2]) := isUnit_intCast_of_not_dvd (by omega)
  have hV : IsUnit (v : ℤ_[2]) := isUnit_intCast_of_not_dvd (by omega)
  have hcast : ((2 * u : ℤ) : ℤ_[2]) = 2 * (u : ℤ_[2]) := by push_cast; rfl
  rw [hilbertSym_eq_one_iff_hasZero hu0 hv0, hcast, hasZero_two_mul_iff hU hV]
  rcases h with h | h
  · left
    rw [← Int.cast_one, ← Int.cast_sub, eight_dvd_intCast_iff]
    omega
  · right
    have h8 : (8 : ℤ) ∣ v - (1 - 2 * u) := by omega
    have h8' := (eight_dvd_intCast_iff _).mpr h8
    push_cast at h8'
    exact h8'

end QuadraticOrder
