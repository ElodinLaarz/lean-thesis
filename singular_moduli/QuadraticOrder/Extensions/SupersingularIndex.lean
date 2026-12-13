import QuadraticOrder.Extensions.LocalCount

/-!
# The index condition of Theorem F

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Theorem F of `proofs/q-3-0-1.md` sums over the integers `x̃` for which `ℓ` is the only prime
`p` with `(d̃₁, -m̃)_p = -1`, where `d̃_i = maximalDisc d_i ℓ` and
`m̃ = (d̃₁ d̃₂ - x̃²)/4`.  The predicate `IsSupersingularIndex` of `Extensions/TheoremF.lean`
adds three conditions, which the function computing the right-hand side tests: `ℓ ∣ m̃`,
and `ℓ` split in neither of the two fields.  This file proves that the three conditions
follow from the first, that the symbol `(d₁, -m)_p` is symmetric in `d₁`, `d₂`, and which
values `v_ℓ(m̃)` takes at a supersingular index.

**Human-readable companion.** `proofs/thm-global-count.md`: Proposition 6, Corollary 7 and
Corollary 8.

**This file proves** (in the namespace `QuadraticOrder`):

* `sq_emod_eight`, `exists_eq_two_mul_of_four_mul`, `emod_four_eq_three_of_odd`,
  `neg_emod_eight_of_odd`, `not_four_dvd_of_emod_four` — the congruences modulo `4` and `8`
  for `m = e D - y²`
* `four_dvd_intCast_sub_one_iff`, `hilbertSym_two_eq_one_of_odd`,
  `hilbertSym_two_eq_one_of_two_mul` — the symbol at `2` in the cases (4.1) and (4.2) of
  `proofs/thm-local-pair.md`, for integers
* `IsFundamentalAtInt.isSquare_intCast` — (6.2): an integer of type line at `p` is a
  square in `ℤ_p`
* `hilbertSym_eq_one_of_line`, `hilbertSym_eq_one_of_isSquare_of_four_mul`,
  `hilbertSym_eq_one_of_not_dvd_of_four_mul` — Proposition 6 (1) and (2) for integers
  `D₁, D₂, x, m` with `4 m = D₁ D₂ - x²`
* `ne_zero_of_maximalDisc_ne_zero`, `hilbertSym_eq_one_of_localType_eq_line_left`,
  `hilbertSym_eq_one_of_localType_eq_line_right`,
  `hilbertSym_eq_one_of_not_dvd_mInvariant` — Proposition 6 (1) and (2)
* `isSupersingularIndex_iff_hilbertNegOnlyAt` — **Proposition 6 (3)**: an index is
  supersingular if and only if `ℓ` is the only prime `p` with `(d̃₁, -m̃)_p = -1`
* `mInvariant_comm`, `mem_admissibleX_comm`, `hilbertSym_neg_mInvariant_comm` —
  **Corollary 7**: `(d₁, -m)_p = (d₂, -m)_p`
* `primeVal_odd_of_vertex`, `not_sq_dvd_of_edge_of_vertex`, `sq_dvd_of_edge_of_edge` —
  Corollary 8 for integers `D, D', x, m` with `4 m = D D' - x²`
* `dvd_mInvariant_of_hilbertSym_eq_neg_one`, `primeVal_mInvariant_odd_of_vertex`,
  `primeVal_mInvariant_eq_one`, `two_le_primeVal_mInvariant` — Corollary 8 (1), (2), (3)
* `IsSupersingularIndex.hilbertSym_eq_neg_one`, `IsSupersingularIndex.primeVal_cases` —
  **Corollary 8** at a supersingular index: the three cases for the types and `v_ℓ(m̃)`

**Proof strategy.** As in the companion.  The symbol is `1` exactly when
`Z² = a X² + b Y²` has a nonzero solution in `ℤ_p` (`hilbertSym_eq_one_iff_hasZero`), and
each part of Proposition 6 produces such a solution, or reduces to one of the criteria
(4.1), (4.2) at `p = 2`, after the congruences for `m̃` have been proved for integers by
`omega`.  The statements are first proved for integers `D₁, D₂, x, m` with
`4 m = D₁ D₂ - x²` and a type of `D₁` at `p`, then specialized to `D_i = maximalDisc d_i ℓ`
and `m = mInvariant D₁ D₂ x`, where the type is `localType d_i ℓ`
(`isFundamentalAtInt_maximalDisc`).  Corollary 7 applies
`exists_hasInvariants_iff_of_mem_admissibleX` to `(d₁, d₂, x)` and to `(d₂, d₁, x)`, with
`HasInvariants.symm`.  In Corollary 8 the valuation `v_ℓ(m̃)` is `primeVal ℓ m̃`, the form
in which `ellFactor` receives it in `intersectionTerm` and in `TheoremFInputs`.

**Divergence from thesis.** Not in the thesis.  Corollary 8 (1) is proved when one of the
two types is a vertex, and Corollary 8 (1)–(3) under the hypothesis
`(d̃₁, -m̃)_ℓ = -1` alone, which a supersingular index satisfies.

**Status.** WP-N (N8a) proved.
-/

namespace QuadraticOrder

open Matrix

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

/-- Let `m = e D - y²` with `e ≡ 2, 3 (mod 4)` and `D ≡ 1 (mod 4)`.  Then `4 ∤ m`: modulo
`4`, `m ≡ e - y²` and `y² ≡ 0, 1`. -/
theorem not_four_dvd_of_emod_four {e D y m : ℤ} (hm : m = e * D - y ^ 2)
    (he : e % 4 = 2 ∨ e % 4 = 3) (hD : D % 4 = 1) : ¬(4 : ℤ) ∣ m := by
  have hy := sq_emod_eight y
  obtain ⟨i, rfl⟩ : ∃ i, D = 4 * i + 1 := ⟨D / 4, by omega⟩
  have h1 : m = 4 * (e * i) + e - y ^ 2 := by rw [hm]; ring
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

variable {p : ℕ} [Fact p.Prime]

/-! ### Proposition 6 (1) and (2), for integers with `4 m = D₁ D₂ - x²` -/

/-- **(6.2) of `proofs/thm-global-count.md`.**  An integer of type line at `p` is a square
in `ℤ_p`: for odd `p` its class modulo `p` is a nonzero square, and for `p = 2` it is
`≡ 1 (mod 8)`. -/
theorem IsFundamentalAtInt.isSquare_intCast {D : ℤ} (h : IsFundamentalAtInt p D .line) :
    IsSquare (D : ℤ_[p]) := by
  by_cases hp : p = 2
  · subst hp
    rw [IsFundamentalAtInt, if_pos rfl] at h
    apply isSquare_of_eight_dvd_sub_one
    rw [← Int.cast_one, ← Int.cast_sub, eight_dvd_intCast_iff]
    exact Int.modEq_iff_dvd.mp h.symm
  · rw [IsFundamentalAtInt, if_neg hp] at h
    have h0 : (D : ZMod p) ≠ 0 := fun h' => by
      rw [(legendreSym.eq_zero_iff p D).mpr h'] at h
      exact absurd h (by norm_num)
    refine isSquare_of_isSquare_toZMod hp ?_ ?_
    · rwa [map_intCast]
    · rw [map_intCast]
      exact (legendreSym.eq_one_iff p h0).mp h

/-- **Proposition 6 (1) of `proofs/thm-global-count.md`, first case.**  If the nonzero
integer `D` is of type line at `p`, then `(D, b)_p = 1` for every nonzero integer `b`:
`D = t²` in `ℤ_p`, and `(1, 0, t)` is a zero. -/
theorem hilbertSym_eq_one_of_line {D b : ℤ} (hD : D ≠ 0) (hb : b ≠ 0)
    (h : IsFundamentalAtInt p D .line) : hilbertSym p D b = 1 :=
  (hilbertSym_eq_one_iff_hasZero hD hb).mpr (HasZero.of_isSquare_left _ h.isSquare_intCast)

/-- **Proposition 6 (1) of `proofs/thm-global-count.md`, second case.**  Let
`4 m = D₁ D₂ - x²` with `D₁, m ≠ 0`.  If `D₂ = t²` in `ℤ_p`, then `(D₁, -m)_p = 1`: the
triple `(t, 2, x)` is a zero of `Z² = D₁ X² - m Y²`. -/
theorem hilbertSym_eq_one_of_isSquare_of_four_mul {D₁ D₂ x m : ℤ}
    (hm : 4 * m = D₁ * D₂ - x ^ 2) (hD₁ : D₁ ≠ 0) (hm0 : m ≠ 0)
    (h : IsSquare (D₂ : ℤ_[p])) : hilbertSym p D₁ (-m) = 1 := by
  obtain ⟨t, ht⟩ := h
  have hm' : (4 : ℤ_[p]) * (m : ℤ_[p]) = (D₁ : ℤ_[p]) * D₂ - (x : ℤ_[p]) ^ 2 := by
    exact_mod_cast hm
  rw [ht] at hm'
  refine (hilbertSym_eq_one_iff_hasZero hD₁ (neg_ne_zero.mpr hm0)).mpr
    ⟨t, 2, x, Or.inr (Or.inl two_ne_zero), ?_⟩
  push_cast
  linear_combination hm'

/-- **Proposition 6 (2) of `proofs/thm-global-count.md`, for integers.**  Let
`4 m = D₁ D₂ - x²` with `D₁ ≠ 0` of some type at `p` and `D₂ ≡ 0, 1 (mod 4)`.  If
`p ∤ m`, then `(D₁, -m)_p = 1`. -/
theorem hilbertSym_eq_one_of_not_dvd_of_four_mul {D₁ D₂ x m : ℤ} {t : LocusType}
    (hF : IsFundamentalAtInt p D₁ t) (hD₂ : D₂ % 4 = 0 ∨ D₂ % 4 = 1)
    (hm : 4 * m = D₁ * D₂ - x ^ 2) (hD₁ : D₁ ≠ 0) (hpm : ¬(p : ℤ) ∣ m) :
    hilbertSym p D₁ (-m) = 1 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hpm (dvd_zero _)
  by_cases hp : p = 2
  · -- `p = 2`: `m` is odd; the residues of `D₁` one by one
    subst hp
    rw [Nat.cast_ofNat] at hpm
    have hodd : m % 2 = 1 := by omega
    cases t
    · -- `D₁ ≡ 5 (mod 8)`: two units, the first `≡ 1 (mod 4)`; (4.1)
      rw [IsFundamentalAtInt, if_pos rfl, Int.ModEq] at hF
      exact hilbertSym_two_eq_one_of_odd (by omega) (by omega) (Or.inl (by omega))
    · -- `D₁ ≡ 8, 12 (mod 16)`: `D₁ = 4 e`, `x = 2 y` and `m = e D₂ - y²`, (6.3)
      rw [IsFundamentalAtInt, if_pos rfl, Int.ModEq, Int.ModEq] at hF
      obtain ⟨e, rfl⟩ : ∃ e, D₁ = 4 * e := ⟨D₁ / 4, by omega⟩
      obtain ⟨y, -, hmy⟩ := exists_eq_two_mul_of_four_mul hm
      rcases (by omega : e % 4 = 3 ∨ e % 4 = 2) with he | he
      · -- `e ≡ 3 (mod 4)`: `(4 e, -m) = (e, -m)` by (1.2), and `-m ≡ 1 (mod 4)`; (4.1)
        have hsym : hilbertSym 2 (4 * e) (-m) = hilbertSym 2 e (-m) := by
          rw [show (4 : ℤ) * e = e * 2 ^ 2 by ring]
          exact hilbertSym_mul_sq_left (by omega) two_ne_zero _
        have hm4 := emod_four_eq_three_of_odd hmy he hD₂ hodd
        rw [hsym]
        exact hilbertSym_two_eq_one_of_odd (by omega) (by omega) (Or.inr (by omega))
      · -- `e = 2 u` with `u` odd: `(4 e, -m) = (2 u, -m)`, and (4.2)
        obtain ⟨u, rfl⟩ : ∃ u, e = 2 * u := ⟨e / 2, by omega⟩
        have hsym : hilbertSym 2 (4 * (2 * u)) (-m) = hilbertSym 2 (2 * u) (-m) := by
          rw [show (4 : ℤ) * (2 * u) = 2 * u * 2 ^ 2 by ring]
          exact hilbertSym_mul_sq_left (by omega) two_ne_zero _
        have hm8 := neg_emod_eight_of_odd hmy hD₂ hodd
        rw [hsym]
        exact hilbertSym_two_eq_one_of_two_mul (by omega) (by omega) hm8
    · -- `D₁ ≡ 1 (mod 8)`: Proposition 6 (1)
      exact hilbertSym_eq_one_of_line hD₁ (neg_ne_zero.mpr hm0) hF
  · by_cases hd : (p : ℤ) ∣ D₁
    · -- odd `p` dividing `D₁`: `-4 m ≡ x²`, so `-m` is a nonzero square modulo `p`
      have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ne_two hp
      have hD0 : (D₁ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D₁ p).mpr hd
      have hm0' : (m : ZMod p) ≠ 0 := fun h =>
        hpm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h)
      have e : (4 : ZMod p) * (m : ZMod p) = (D₁ : ZMod p) * D₂ - (x : ZMod p) ^ 2 := by
        exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hm
      rw [hD0, zero_mul, zero_sub] at e
      have hsq : IsSquare ((-m : ℤ) : ℤ_[p]) := by
        refine isSquare_of_isSquare_toZMod hp ?_ ?_
        · rw [map_intCast, Int.cast_neg]
          exact neg_ne_zero.mpr hm0'
        · rw [map_intCast, Int.cast_neg]
          refine ⟨(x : ZMod p) / 2, ?_⟩
          field_simp
          linear_combination -e
      -- (2.1) and (1.4)
      exact (hilbertSym_eq_one_iff_hasZero hD₁ (neg_ne_zero.mpr hm0)).mpr
        (HasZero.of_isSquare_right _ hsq)
    · -- odd `p` dividing neither `D₁` nor `m`: Proposition 4 (3)
      exact hilbertSym_eq_one_of_not_dvd hp hd (by rwa [dvd_neg])

/-! ### Proposition 6 -/

section Index

variable {d₁ d₂ x : ℤ} {ℓ : ℕ} [Fact ℓ.Prime]

omit [Fact p.Prime] in
/-- If `d̃ = maximalDisc d p` is not zero, then `d` is not zero. -/
theorem ne_zero_of_maximalDisc_ne_zero {d : ℤ} (h : maximalDisc d p ≠ 0) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [maximalDisc])

/-- **Proposition 6 (1) of `proofs/thm-global-count.md`, first field.**  Let
`d₁, d₂ ≡ 0, 1 (mod 4)`, `d̃_i = maximalDisc d_i ℓ`, and let `x̃` be an index:
`x̃² < d̃₁ d̃₂`, `x̃ ≡ d̃₁ d̃₂ (mod 2)`; put `m̃ = (d̃₁ d̃₂ - x̃²)/4`.  If `ℓ` splits in the first
field, then `(d̃₁, -m̃)_ℓ = 1`. -/
theorem hilbertSym_eq_one_of_localType_eq_line_left (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hl : localType d₁ ℓ = .line) :
    hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = 1 := by
  obtain ⟨hD₁, -⟩ := ne_zero_of_mem_admissibleX hx
  have hm0 : (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ) ≠ 0 := by
    exact_mod_cast mInvariant_ne_zero (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  -- `d̃₁` is of type line at `ℓ`
  have hF := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₁) hd₁
  rw [hl] at hF
  exact hilbertSym_eq_one_of_line hD₁ (neg_ne_zero.mpr hm0) hF

/-- **Proposition 6 (1) of `proofs/thm-global-count.md`, second field.**  In the situation
of `hilbertSym_eq_one_of_localType_eq_line_left`: if `ℓ` splits in the second field, then
`(d̃₁, -m̃)_ℓ = 1`. -/
theorem hilbertSym_eq_one_of_localType_eq_line_right (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hl : localType d₂ ℓ = .line) :
    hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = 1 := by
  obtain ⟨hD₁, hD₂⟩ := ne_zero_of_mem_admissibleX hx
  have hm0 : (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ) ≠ 0 := by
    exact_mod_cast mInvariant_ne_zero (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  -- `d̃₂` is of type line at `ℓ`, hence a square in `ℤ_ℓ` by (6.2)
  have hF := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₂) hd₂
  rw [hl] at hF
  exact hilbertSym_eq_one_of_isSquare_of_four_mul
    (four_mul_mInvariant (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx) hD₁ hm0
    hF.isSquare_intCast

/-- **Proposition 6 (2) of `proofs/thm-global-count.md`.**  In the situation of
`hilbertSym_eq_one_of_localType_eq_line_left`: if `ℓ ∤ m̃`, then `(d̃₁, -m̃)_ℓ = 1`. -/
theorem hilbertSym_eq_one_of_not_dvd_mInvariant (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hℓ : ¬ℓ ∣ mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) :
    hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = 1 := by
  obtain ⟨hD₁, -⟩ := ne_zero_of_mem_admissibleX hx
  exact hilbertSym_eq_one_of_not_dvd_of_four_mul
    (isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₁) hd₁)
    (maximalDisc_emod_four hd₂)
    (four_mul_mInvariant (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx) hD₁
    (fun h => hℓ (Int.natCast_dvd_natCast.mp h))

/-- **Proposition 6 (3) of `proofs/thm-global-count.md`: the index condition.**  Let
`d₁, d₂ ≡ 0, 1 (mod 4)`, let `ℓ` be a prime, `d̃_i = maximalDisc d_i ℓ`, and let `x̃` be an
index: `x̃² < d̃₁ d̃₂`, `x̃ ≡ d̃₁ d̃₂ (mod 2)`; put `m̃ = (d̃₁ d̃₂ - x̃²)/4`.  Then `x̃` is a
supersingular index if and only if `ℓ` is the only prime `p` with `(d̃₁, -m̃)_p = -1`: the
three other conditions in the definition of `IsSupersingularIndex` — `ℓ ∣ m̃`, and `ℓ`
split in neither field — follow from this one. -/
theorem isSupersingularIndex_iff_hilbertNegOnlyAt (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)) :
    IsSupersingularIndex d₁ d₂ ℓ x ↔
      HilbertNegOnlyAt ℓ (maximalDisc d₁ ℓ)
        (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) := by
  refine ⟨fun h => h.2.1, fun h => ⟨?_, h, fun hl => ?_, fun hl => ?_⟩⟩
  · -- `ℓ ∣ m̃`: otherwise the symbol at `ℓ` is `1` by (2), and it is `-1`
    by_contra hmod
    have h1 := hilbertSym_eq_one_of_not_dvd_mInvariant hd₁ hd₂ hx
      (fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd))
    rw [h.1] at h1
    exact absurd h1 (by norm_num)
  · -- `ℓ` does not split in the first field, by (1)
    have h1 := hilbertSym_eq_one_of_localType_eq_line_left hd₁ hd₂ hx hl
    rw [h.1] at h1
    exact absurd h1 (by norm_num)
  · -- `ℓ` does not split in the second field, by (1)
    have h1 := hilbertSym_eq_one_of_localType_eq_line_right hd₁ hd₂ hx hl
    rw [h.1] at h1
    exact absurd h1 (by norm_num)

end Index

/-! ### Corollary 7: the symbol is symmetric in `d₁`, `d₂` -/

section Symmetry

variable {d₁ d₂ x : ℤ}

/-- The number `m_x = (d₁ d₂ - x²)/4` is symmetric in `d₁`, `d₂`. -/
theorem mInvariant_comm (d₁ d₂ x : ℤ) : mInvariant d₂ d₁ x = mInvariant d₁ d₂ x := by
  rw [mInvariant, mInvariant, mul_comm]

/-- The index set `admissibleX d₁ d₂` is symmetric in `d₁`, `d₂`. -/
theorem mem_admissibleX_comm : x ∈ admissibleX d₂ d₁ ↔ x ∈ admissibleX d₁ d₂ := by
  rw [mem_admissibleX, mem_admissibleX, mul_comm d₂ d₁]

/-- **Corollary 7 of `proofs/thm-global-count.md`: symmetry of the symbol.**  Let
`d₁, d₂ ≡ 0, 1 (mod 4)` and let `x` be an integer with `x² < d₁ d₂`, `x ≡ d₁ d₂ (mod 2)`;
put `m = (d₁ d₂ - x²)/4`.  Then `(d₁, -m)_p = (d₂, -m)_p` at every prime `p`: each of the
two symbols is `1` exactly when a pair of matrices over `ℤ_p` with invariants
`(d₁, d₂, x)` exists. -/
theorem hilbertSym_neg_mInvariant_comm (p : ℕ) [Fact p.Prime] (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hx : x ∈ admissibleX d₁ d₂) :
    hilbertSym p d₁ (-(mInvariant d₁ d₂ x : ℤ)) =
      hilbertSym p d₂ (-(mInvariant d₁ d₂ x : ℤ)) := by
  obtain ⟨h₁, h₂⟩ := ne_zero_of_mem_admissibleX hx
  have hm0 : -(mInvariant d₁ d₂ x : ℤ) ≠ 0 :=
    neg_ne_zero.mpr (by exact_mod_cast mInvariant_ne_zero hd₁ hd₂ hx)
  -- Theorem 3 of `proofs/thm-local-pair.md` for `(d₁, d₂, x)` and for `(d₂, d₁, x)`
  have e₁ := exists_hasInvariants_iff_of_mem_admissibleX (p := p) hd₁ hd₂ hx
  have e₂ := exists_hasInvariants_iff_of_mem_admissibleX (p := p) hd₂ hd₁
    (mem_admissibleX_comm.mpr hx)
  rw [mInvariant_comm] at e₂
  -- exchanging the two matrices of a pair exchanges `d₁` and `d₂`
  have hiff : hilbertSym p d₁ (-(mInvariant d₁ d₂ x : ℤ)) = 1 ↔
      hilbertSym p d₂ (-(mInvariant d₁ d₂ x : ℤ)) = 1 :=
    e₁.symm.trans (Iff.trans
      ⟨fun ⟨τ₁, τ₂, h⟩ => ⟨τ₂, τ₁, h.symm⟩, fun ⟨τ₁, τ₂, h⟩ => ⟨τ₂, τ₁, h.symm⟩⟩ e₂)
  -- both symbols are `±1`
  rcases hilbertSym_eq_one_or_neg_one (p := p) h₁ hm0 with a₁ | a₁ <;>
    rcases hilbertSym_eq_one_or_neg_one (p := p) h₂ hm0 with a₂ | a₂
  · rw [a₁, a₂]
  · rw [hiff.mp a₁] at a₂
    exact absurd a₂ (by norm_num)
  · rw [hiff.mpr a₂] at a₁
    exact absurd a₁ (by norm_num)
  · rw [a₁, a₂]

end Symmetry

/-! ### Corollary 8, for integers with `4 m = D D' - x²` -/

/-- **Corollary 8 (1) of `proofs/thm-global-count.md`, for integers.**  Let `D` be of type
vertex at `p` and `m ≠ 0` a natural number with `(D, -m)_p = -1`.  Then `v_p(m)` is odd:
for `m = m' (p^k)²` with `p ∤ m'`, the symbol is `(D, -m')_p = 1`. -/
theorem primeVal_odd_of_vertex {D : ℤ} {m : ℕ} (hF : IsFundamentalAtInt p D .vertex)
    (hm : m ≠ 0) (hs : hilbertSym p D (-(m : ℤ)) = -1) : primeVal p m % 2 = 1 := by
  by_contra hodd
  -- `-m = p^(2k) v` with `p ∤ v`
  have hb0 : -(m : ℤ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hm)
  have hval : primeVal p (-(m : ℤ)).natAbs = primeVal p m := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hbv := eq_pow_primeVal_mul (p := p) (-(m : ℤ))
  have hv := not_dvd_div_pow_primeVal (p := p) hb0
  obtain ⟨k, hk⟩ : ∃ k, primeVal p m = 2 * k := ⟨primeVal p m / 2, by omega⟩
  rw [hval, hk] at hbv hv
  generalize -(m : ℤ) / ((p ^ (2 * k) : ℕ) : ℤ) = v at hbv hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv (dvd_zero _)
  have hp0 : (p : ℤ) ^ k ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  -- Proposition 4 (2): the symbol is `(D, v)_p`
  have hsym : hilbertSym p D (-(m : ℤ)) = hilbertSym p D v := by
    rw [hbv, show (p : ℤ) ^ (2 * k) * v = v * ((p : ℤ) ^ k) ^ 2 by ring]
    exact hilbertSym_mul_sq_right D hv0 hp0
  -- and `(D, v)_p = 1` for the units `D`, `v`
  have hone : hilbertSym p D v = 1 := by
    by_cases hp : p = 2
    · -- `p = 2`: `D ≡ 5 (mod 8)` is `≡ 1 (mod 4)`; (4.1)
      subst hp
      rw [IsFundamentalAtInt, if_pos rfl, Int.ModEq] at hF
      rw [Nat.cast_ofNat] at hv
      exact hilbertSym_two_eq_one_of_odd (by omega) (by omega) (Or.inl (by omega))
    · -- odd `p`: `p ∤ D` because `(D/p) = -1`; Proposition 4 (3)
      rw [IsFundamentalAtInt, if_neg hp] at hF
      refine hilbertSym_eq_one_of_not_dvd hp (fun hd => ?_) hv
      rw [(legendreSym.eq_zero_iff p D).mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr hd)] at hF
      exact absurd hF (by norm_num)
  rw [hsym, hone] at hs
  exact absurd hs (by norm_num)

/-- **Corollary 8 (2) of `proofs/thm-global-count.md`, for integers.**  Let
`4 m = D D' - x²` with `D` of type edge and `D'` of type vertex at `p`.  Then `p² ∤ m`. -/
theorem not_sq_dvd_of_edge_of_vertex {D D' x m : ℤ} (hE : IsFundamentalAtInt p D .edge)
    (hV : IsFundamentalAtInt p D' .vertex) (hm : 4 * m = D * D' - x ^ 2) :
    ¬(p : ℤ) ^ 2 ∣ m := by
  by_cases hp : p = 2
  · -- `p = 2`: `D = 4 e` with `e ≡ 2, 3 (mod 4)`, `D' ≡ 1 (mod 4)`, `m = e D' - y²`
    subst hp
    rw [IsFundamentalAtInt, if_pos rfl, Int.ModEq, Int.ModEq] at hE
    rw [IsFundamentalAtInt, if_pos rfl, Int.ModEq] at hV
    obtain ⟨e, rfl⟩ : ∃ e, D = 4 * e := ⟨D / 4, by omega⟩
    obtain ⟨y, -, hmy⟩ := exists_eq_two_mul_of_four_mul hm
    have h4 := not_four_dvd_of_emod_four hmy (by omega) (by omega)
    intro hd
    apply h4
    norm_num at hd
    exact hd
  · -- odd `p`: `p ∣ D`, `p² ∤ D`, `p ∤ D'`
    rw [IsFundamentalAtInt, if_neg hp] at hE
    rw [IsFundamentalAtInt, if_neg hp] at hV
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have hD' : ¬(p : ℤ) ∣ D' := fun hd => by
      rw [(legendreSym.eq_zero_iff p D').mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd D' p).mpr hd)] at hV
      exact absurd hV (by norm_num)
    obtain ⟨⟨a, rfl⟩, hE2⟩ := hE
    rintro ⟨k, rfl⟩
    -- `p` divides `x² = D D' - 4 m`, so `p ∣ x`
    have hx : (p : ℤ) ∣ x :=
      hprime.dvd_of_dvd_pow (n := 2) ⟨a * D' - 4 * p * k, by linear_combination hm⟩
    obtain ⟨z, rfl⟩ := hx
    -- then `p² ∣ D D'`, and `p ∤ D'` gives `p² ∣ D`
    have h1 : (p : ℤ) * z ^ 2 = a * D' - 4 * p * k := by
      apply mul_left_cancel₀ hprime.ne_zero
      linear_combination hm
    have h2 : (p : ℤ) ∣ a * D' := ⟨z ^ 2 + 4 * k, by linear_combination -h1⟩
    rcases hprime.dvd_or_dvd h2 with h | h
    · obtain ⟨a', rfl⟩ := h
      exact hE2 ⟨a', by ring⟩
    · exact hD' h

/-- **Corollary 8 (3) of `proofs/thm-global-count.md`, for integers.**  Let
`4 m = D D' - x²` with `D` and `D'` of type edge at `p`.  If `p ∣ m`, then `p² ∣ m`. -/
theorem sq_dvd_of_edge_of_edge {D D' x m : ℤ} (hE : IsFundamentalAtInt p D .edge)
    (hE' : IsFundamentalAtInt p D' .edge) (hm : 4 * m = D * D' - x ^ 2)
    (hpm : (p : ℤ) ∣ m) : (p : ℤ) ^ 2 ∣ m := by
  by_cases hp : p = 2
  · -- `p = 2`: `D = 4 e`, `D' = 4 e'`, `m = 4 e e' - y²` is even, so `y` is even
    subst hp
    rw [IsFundamentalAtInt, if_pos rfl, Int.ModEq, Int.ModEq] at hE hE'
    obtain ⟨e, rfl⟩ : ∃ e, D = 4 * e := ⟨D / 4, by omega⟩
    obtain ⟨e', rfl⟩ : ∃ e', D' = 4 * e' := ⟨D' / 4, by omega⟩
    obtain ⟨y, -, hmy⟩ := exists_eq_two_mul_of_four_mul hm
    have hy := sq_emod_eight y
    have h1 : m = 4 * (e * e') - y ^ 2 := by rw [hmy]; ring
    rw [Nat.cast_ofNat] at hpm ⊢
    have h4 : (4 : ℤ) ∣ m := by omega
    norm_num
    exact h4
  · -- odd `p`: `p ∣ D`, `p ∣ D'`, `p ∣ m`
    rw [IsFundamentalAtInt, if_neg hp] at hE hE'
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    obtain ⟨a, rfl⟩ := hE.1
    obtain ⟨a', rfl⟩ := hE'.1
    obtain ⟨k, rfl⟩ := hpm
    -- `p` divides `x² = D D' - 4 m`, so `p ∣ x`
    have hx : (p : ℤ) ∣ x :=
      hprime.dvd_of_dvd_pow (n := 2) ⟨p * a * a' - 4 * k, by linear_combination hm⟩
    obtain ⟨z, rfl⟩ := hx
    -- then `p² ∣ 4 m`, that is, `p ∣ 4 k`
    have h1 : 4 * k = p * (a * a' - z ^ 2) := by
      apply mul_left_cancel₀ hprime.ne_zero
      linear_combination hm
    have h4 : ¬(p : ℤ) ∣ 4 := by
      intro h
      have h' : (p : ℤ) ∣ 2 := hprime.dvd_of_dvd_pow (n := 2) (by norm_num; exact h)
      have h'' : p ∣ 2 := by exact_mod_cast h'
      exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h'')
    obtain ⟨k', rfl⟩ := (hprime.dvd_or_dvd ⟨_, h1⟩).resolve_left h4
    exact ⟨k', by ring⟩

/-! ### Corollary 8 -/

section Valuation

variable {d₁ d₂ x : ℤ} {ℓ : ℕ} [Fact ℓ.Prime]

/-- **Corollary 8 of `proofs/thm-global-count.md`, first assertion.**  In the situation of
`isSupersingularIndex_iff_hilbertNegOnlyAt`: if `(d̃₁, -m̃)_ℓ = -1`, then `ℓ ∣ m̃`. -/
theorem dvd_mInvariant_of_hilbertSym_eq_neg_one (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hs : hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = -1) :
    ℓ ∣ mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x := by
  by_contra hℓ
  rw [hilbertSym_eq_one_of_not_dvd_mInvariant hd₁ hd₂ hx hℓ] at hs
  exact absurd hs (by norm_num)

/-- **Corollary 8 (1) of `proofs/thm-global-count.md`.**  In the situation of
`isSupersingularIndex_iff_hilbertNegOnlyAt`: if `(d̃₁, -m̃)_ℓ = -1` and `ℓ` is inert in one
of the two fields, then `v_ℓ(m̃)` is odd. -/
theorem primeVal_mInvariant_odd_of_vertex (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hs : hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = -1)
    (hv : localType d₁ ℓ = .vertex ∨ localType d₂ ℓ = .vertex) :
    primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) % 2 = 1 := by
  obtain ⟨hD₁, hD₂⟩ := ne_zero_of_mem_admissibleX hx
  have hm0 := mInvariant_ne_zero (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  have hF₁ := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₁) hd₁
  have hF₂ := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₂) hd₂
  rcases hv with hv | hv
  · rw [hv] at hF₁
    exact primeVal_odd_of_vertex hF₁ hm0 hs
  · -- by Corollary 7 the symbol with `d̃₂` is `-1` as well
    rw [hv] at hF₂
    rw [hilbertSym_neg_mInvariant_comm ℓ (maximalDisc_emod_four hd₁)
      (maximalDisc_emod_four hd₂) hx] at hs
    exact primeVal_odd_of_vertex hF₂ hm0 hs

/-- **Corollary 8 (2) of `proofs/thm-global-count.md`.**  In the situation of
`isSupersingularIndex_iff_hilbertNegOnlyAt`: if `(d̃₁, -m̃)_ℓ = -1` and `ℓ` is inert in one
of the two fields and ramified in the other, then `v_ℓ(m̃) = 1`. -/
theorem primeVal_mInvariant_eq_one (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hs : hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = -1)
    (ht : (localType d₁ ℓ = .vertex ∧ localType d₂ ℓ = .edge) ∨
      (localType d₁ ℓ = .edge ∧ localType d₂ ℓ = .vertex)) :
    primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) = 1 := by
  obtain ⟨hD₁, hD₂⟩ := ne_zero_of_mem_admissibleX hx
  have hm0 := mInvariant_ne_zero (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  have h4 := four_mul_mInvariant (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  have hF₁ := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₁) hd₁
  have hF₂ := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₂) hd₂
  -- `ℓ ∣ m̃` by Proposition 6 (2)
  have hdvd := dvd_mInvariant_of_hilbertSym_eq_neg_one hd₁ hd₂ hx hs
  -- `ℓ² ∤ m̃`
  have hsq : ¬(ℓ : ℤ) ^ 2 ∣ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ) := by
    rcases ht with ⟨t₁, t₂⟩ | ⟨t₁, t₂⟩
    · rw [t₁] at hF₁
      rw [t₂] at hF₂
      exact not_sq_dvd_of_edge_of_vertex (x := x) hF₂ hF₁ (by linear_combination h4)
    · rw [t₁] at hF₁
      rw [t₂] at hF₂
      exact not_sq_dvd_of_edge_of_vertex hF₁ hF₂ h4
  have hsq' : ¬ℓ ^ 2 ∣ mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x := fun h =>
    hsq (by exact_mod_cast Int.natCast_dvd_natCast.mpr h)
  rw [padicValNat_dvd_iff_le hm0] at hsq'
  have h1 := one_le_padicValNat_of_dvd hm0 hdvd
  rw [primeVal_eq_padicValNat]
  omega

/-- **Corollary 8 (3) of `proofs/thm-global-count.md`.**  In the situation of
`isSupersingularIndex_iff_hilbertNegOnlyAt`: if `(d̃₁, -m̃)_ℓ = -1` and `ℓ` is ramified in
both fields, then `v_ℓ(m̃) ≥ 2`. -/
theorem two_le_primeVal_mInvariant (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hs : hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = -1)
    (t₁ : localType d₁ ℓ = .edge) (t₂ : localType d₂ ℓ = .edge) :
    2 ≤ primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) := by
  obtain ⟨hD₁, hD₂⟩ := ne_zero_of_mem_admissibleX hx
  have hm0 := mInvariant_ne_zero (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  have h4 := four_mul_mInvariant (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  have hF₁ := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₁) hd₁
  have hF₂ := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₂) hd₂
  rw [t₁] at hF₁
  rw [t₂] at hF₂
  -- `ℓ ∣ m̃` by Proposition 6 (2), hence `ℓ² ∣ m̃`
  have hdvd := dvd_mInvariant_of_hilbertSym_eq_neg_one hd₁ hd₂ hx hs
  have hsq := sq_dvd_of_edge_of_edge hF₁ hF₂ h4 (Int.natCast_dvd_natCast.mpr hdvd)
  have hsq' : ℓ ^ 2 ∣ mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x := by
    exact_mod_cast hsq
  rw [primeVal_eq_padicValNat]
  exact (padicValNat_dvd_iff_le hm0).mp hsq'

omit [Fact ℓ.Prime] in
/-- At a supersingular index the symbol `(d̃₁, -m̃)_ℓ` is `-1`. -/
theorem IsSupersingularIndex.hilbertSym_eq_neg_one (h : IsSupersingularIndex d₁ d₂ ℓ x) :
    hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = -1 :=
  h.2.1.1

/-- **Corollary 8 of `proofs/thm-global-count.md`: the valuation of `m̃` at a supersingular
index.**  Let `d₁, d₂ ≡ 0, 1 (mod 4)`, and let `x̃` be a supersingular index for
`(d₁, d₂, ℓ)`, with `μ = v_ℓ(m̃)`.  Then one of three cases holds: `ℓ` is inert in both
fields and `μ` is odd; `ℓ` is inert in one field and ramified in the other, and `μ = 1`;
`ℓ` is ramified in both fields and `μ ≥ 2`.  These are the arguments at which the factor
`ellFactor` is evaluated in `intersectionTerm` and in (F4). -/
theorem IsSupersingularIndex.primeVal_cases (h : IsSupersingularIndex d₁ d₂ ℓ x)
    (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)) :
    (localType d₁ ℓ = .vertex ∧ localType d₂ ℓ = .vertex ∧
        primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) % 2 = 1) ∨
      (((localType d₁ ℓ = .vertex ∧ localType d₂ ℓ = .edge) ∨
          (localType d₁ ℓ = .edge ∧ localType d₂ ℓ = .vertex)) ∧
        primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) = 1) ∨
      (localType d₁ ℓ = .edge ∧ localType d₂ ℓ = .edge ∧
        2 ≤ primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x)) := by
  have hs := h.hilbertSym_eq_neg_one
  obtain ⟨-, -, hl₁, hl₂⟩ := h
  -- neither type is a line, so each is a vertex or an edge
  have key : ∀ t : LocusType, t ≠ .line → t = .vertex ∨ t = .edge := fun t ht => by
    cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl ht
  rcases key _ hl₁ with t₁ | t₁ <;> rcases key _ hl₂ with t₂ | t₂
  · exact Or.inl ⟨t₁, t₂, primeVal_mInvariant_odd_of_vertex hd₁ hd₂ hx hs (Or.inl t₁)⟩
  · exact Or.inr (Or.inl ⟨Or.inl ⟨t₁, t₂⟩,
      primeVal_mInvariant_eq_one hd₁ hd₂ hx hs (Or.inl ⟨t₁, t₂⟩)⟩)
  · exact Or.inr (Or.inl ⟨Or.inr ⟨t₁, t₂⟩,
      primeVal_mInvariant_eq_one hd₁ hd₂ hx hs (Or.inr ⟨t₁, t₂⟩)⟩)
  · exact Or.inr (Or.inr ⟨t₁, t₂, two_le_primeVal_mInvariant hd₁ hd₂ hx hs t₁ t₂⟩)

end Valuation

end QuadraticOrder
