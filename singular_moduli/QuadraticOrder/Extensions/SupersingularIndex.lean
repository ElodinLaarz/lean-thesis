import QuadraticOrder.Extensions.LocalCount

/-!
# The index condition of Theorem F

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Theorem F of `proofs/q-3-0-1.md` sums over the integers `x̃` for which `ℓ` is the only prime
`p` with `(d̃₁, -m̃)_p = -1`, where `d̃_i = maximalDisc d_i ℓ` and
`m̃ = (d̃₁ d̃₂ - x̃²)/4`.  The predicate `IsSupersingularIndex` of `Extensions/TheoremF.lean`
adds three conditions, which the function computing the right-hand side tests: `ℓ ∣ m̃`,
and `ℓ` split in neither of the two fields.  This file proves that the three conditions
follow from the first; that the first, which `HilbertNegOnlyAt` tests at the primes dividing
`2 d̃₁ m̃`, is the condition at all primes; and that the symbol `(d₁, -m)_p` is symmetric in
`d₁`, `d₂`.  The values of `v_ℓ(m̃)` at a supersingular index are in
`Extensions/SupersingularValuation.lean`.

**Human-readable companion.** `proofs/thm-global-count.md`: Proposition 6 and Corollary 7.

**This file proves** (in the namespace `QuadraticOrder`):

* `sq_emod_eight`, `exists_eq_two_mul_of_four_mul`, `emod_four_eq_three_of_odd`,
  `neg_emod_eight_of_odd` — the congruences modulo `4` and `8` for `m = e D - y²`
* `four_dvd_intCast_sub_one_iff`, `hilbertSym_two_eq_one_of_odd`,
  `hilbertSym_two_eq_one_of_two_mul` — the symbol at `2` in the cases (4.1) and (4.2) of
  `proofs/thm-local-pair.md`, for integers
* `IsFundamentalAtInt.not_dvd`, `IsFundamentalAtInt.isSquare_intCast` — an integer of type
  vertex or line at an odd prime `p` is prime to `p`; (6.2): an integer of type line at `p`
  is a square in `ℤ_p`
* `hilbertSym_eq_one_of_line`, `hilbertSym_eq_one_of_isSquare_of_four_mul`,
  `hilbertSym_eq_one_of_vertex_of_not_dvd`, `hilbertSym_eq_one_of_not_dvd_of_four_mul` —
  Proposition 6 (1) and (2) for integers `D₁, D₂, x, m` with `4 m = D₁ D₂ - x²`
* `ne_zero_of_maximalDisc_ne_zero`, `hilbertSym_eq_one_of_localType_eq_line_left`,
  `hilbertSym_eq_one_of_localType_eq_line_right`,
  `hilbertSym_eq_one_of_not_dvd_mInvariant` — Proposition 6 (1) and (2)
* `isSupersingularIndex_iff_hilbertNegOnlyAt` — **Proposition 6 (3)**: an index is
  supersingular if and only if `ℓ` is the only prime `p` with `(d̃₁, -m̃)_p = -1`
* `hilbertNegOnlyAt_iff`, `isSupersingularIndex_iff_forall_prime` — Proposition 6 (3) with
  a quantifier over all primes: `HilbertNegOnlyAt ℓ d m` holds if and only if
  `(d, -m)_ℓ = -1` and `(d, -m)_p = 1` at every prime `p ≠ ℓ`
* `mInvariant_comm`, `mem_admissibleX_comm`, `hilbertSym_neg_mInvariant_comm` —
  **Corollary 7**: `(d₁, -m)_p = (d₂, -m)_p`

**Proof strategy.** As in the companion.  The symbol is `1` exactly when
`Z² = a X² + b Y²` has a nonzero solution in `ℤ_p` (`hilbertSym_eq_one_iff_hasZero`), and
each part of Proposition 6 produces such a solution, or reduces to one of the criteria
(4.1), (4.2) at `p = 2`, after the congruences for `m̃` have been proved for integers by
`omega`.  The statements are first proved for integers `D₁, D₂, x, m` with
`4 m = D₁ D₂ - x²` and a type of `D₁` at `p`, then specialized to `D_i = maximalDisc d_i ℓ`
and `m = mInvariant D₁ D₂ x`, where the type is `localType d_i ℓ`
(`isFundamentalAtInt_maximalDisc`).  The list of primes in `HilbertNegOnlyAt` is removed by
`mem_primeDivisors`: a prime outside the list is odd and divides neither `d` nor `m`, so
its symbol is `1` (`hilbertSym_eq_one_of_not_dvd`), and at a prime of the list the symbol
is `±1` (`hilbertSym_eq_one_or_neg_one`).  Corollary 7 applies
`exists_hasInvariants_iff_of_mem_admissibleX` to `(d₁, d₂, x)` and to `(d₂, d₁, x)`, with
`HasInvariants.symm`.

**Divergence from thesis.** Not in the thesis.  In `hilbertNegOnlyAt_iff` the number `ℓ`
need not be a prime; `d` and `m` must be nonzero, because the formula `hilbertSym` can take
the value `0` when one of its arguments is `0` (`hilbertSym 3 15 0 = 0`).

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

/-- An integer of type vertex or line at an odd prime `p` is not divisible by `p`: its
Legendre symbol at `p` is `-1` or `1`, and the symbol of a multiple of `p` is `0`. -/
theorem IsFundamentalAtInt.not_dvd {D : ℤ} {t : LocusType} (h : IsFundamentalAtInt p D t)
    (hp : p ≠ 2) (ht : t ≠ .edge) : ¬(p : ℤ) ∣ D := fun hd => by
  have h0 : legendreSym p D = 0 :=
    (legendreSym.eq_zero_iff p D).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr hd)
  cases t
  · rw [IsFundamentalAtInt, if_neg hp, h0] at h
    exact absurd h (by norm_num)
  · exact ht rfl
  · rw [IsFundamentalAtInt, if_neg hp, h0] at h
    exact absurd h (by norm_num)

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
  · have h0 : (D : ZMod p) ≠ 0 := fun h' =>
      h.not_dvd hp (by decide) ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h')
    rw [IsFundamentalAtInt, if_neg hp] at h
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

/-- If the integer `D` is of type vertex at `p` and `p ∤ v`, then `(D, v)_p = 1`.  For odd
`p` neither `D` nor `v` is divisible by `p`, which is Proposition 4 (3) of
`proofs/thm-global-count.md`; for `p = 2` both are odd and `D ≡ 5 (mod 8)` is
`≡ 1 (mod 4)`, which is (4.1). -/
theorem hilbertSym_eq_one_of_vertex_of_not_dvd {D v : ℤ}
    (hF : IsFundamentalAtInt p D .vertex) (hv : ¬(p : ℤ) ∣ v) : hilbertSym p D v = 1 := by
  by_cases hp : p = 2
  · subst hp
    rw [IsFundamentalAtInt, if_pos rfl, Int.ModEq] at hF
    rw [Nat.cast_ofNat] at hv
    exact hilbertSym_two_eq_one_of_odd (by omega) (by omega) (Or.inl (by omega))
  · exact hilbertSym_eq_one_of_not_dvd hp (hF.not_dvd hp (by decide)) hv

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
      exact hilbertSym_eq_one_of_vertex_of_not_dvd hF (by rwa [Nat.cast_ofNat, dvd_neg])
    · -- `D₁ ≡ 8, 12 (mod 16)`: `D₁ = 4 e`, `x = 2 y` and `m = e D₂ - y²`, (6.3)
      rw [IsFundamentalAtInt, if_pos rfl, Int.ModEq, Int.ModEq] at hF
      obtain ⟨e, rfl⟩ : ∃ e, D₁ = 4 * e := ⟨D₁ / 4, by omega⟩
      obtain ⟨y, -, hmy⟩ := exists_eq_two_mul_of_four_mul hm
      -- `(4 e, -m) = (e, -m)` by (1.2)
      have hsym : hilbertSym 2 (4 * e) (-m) = hilbertSym 2 e (-m) := by
        rw [show (4 : ℤ) * e = e * 2 ^ 2 by ring]
        exact hilbertSym_mul_sq_left (by omega) two_ne_zero _
      rw [hsym]
      rcases (by omega : e % 4 = 3 ∨ e % 4 = 2) with he | he
      · -- `e ≡ 3 (mod 4)`: `-m ≡ 1 (mod 4)`; (4.1)
        have hm4 := emod_four_eq_three_of_odd hmy he hD₂ hodd
        exact hilbertSym_two_eq_one_of_odd (by omega) (by omega) (Or.inr (by omega))
      · -- `e = 2 u` with `u` odd: (4.2)
        obtain ⟨u, rfl⟩ : ∃ u, e = 2 * u := ⟨e / 2, by omega⟩
        have hm8 := neg_emod_eight_of_odd hmy hD₂ hodd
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

omit [Fact ℓ.Prime] in
/-- **The condition of Theorem F, at every prime.**  Let `d ≠ 0` be an integer and `m ≠ 0` a
natural number.  The condition `HilbertNegOnlyAt ℓ d m` inspects the primes dividing
`2 d m` only; it holds if and only if `(d, -m)_ℓ = -1` and `(d, -m)_p = 1` at every prime
`p ≠ ℓ`.  At an odd prime dividing neither `d` nor `m` the symbol is `1` (Proposition 4 (3)
of `proofs/thm-global-count.md`), and a symbol that is not `-1` is `1` (Proposition 4 (1)).
The number `ℓ` need not be a prime. -/
theorem hilbertNegOnlyAt_iff {d : ℤ} {m : ℕ} (hd : d ≠ 0) (hm : m ≠ 0) :
    HilbertNegOnlyAt ℓ d m ↔
      hilbertSym ℓ d (-(m : ℤ)) = -1 ∧
        ∀ p : ℕ, p.Prime → p ≠ ℓ → hilbertSym p d (-(m : ℤ)) = 1 := by
  have hm' : -(m : ℤ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hm)
  refine and_congr_right fun _ => ⟨fun h p hp hne => ?_, fun h p hmem hne => ?_⟩
  · haveI : Fact p.Prime := ⟨hp⟩
    by_cases hmem : p ∈ primeDivisors m ++ primeDivisors d.natAbs ++ [2]
    · -- a prime dividing `2 d m`: the symbol is `±1` and not `-1`
      exact (hilbertSym_eq_one_or_neg_one hd hm').resolve_right (h p hmem hne)
    · -- an odd prime dividing neither `d` nor `m`
      simp only [List.mem_append, List.mem_singleton, not_or] at hmem
      obtain ⟨⟨h1, h2⟩, h3⟩ := hmem
      refine hilbertSym_eq_one_of_not_dvd h3 (fun hdiv => ?_) (fun hdiv => ?_)
      · exact h2 ((mem_primeDivisors (Int.natAbs_ne_zero.mpr hd)).mpr
          ⟨hp, Int.natCast_dvd.mp hdiv⟩)
      · exact h1 ((mem_primeDivisors hm).mpr
          ⟨hp, Int.natCast_dvd_natCast.mp (dvd_neg.mp hdiv)⟩)
  · -- every member of the list is a prime, so its symbol is `1`
    have hp : p.Prime := by
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (h1 | h2) | rfl
      · exact ((mem_primeDivisors hm).mp h1).1
      · exact ((mem_primeDivisors (Int.natAbs_ne_zero.mpr hd)).mp h2).1
      · exact Nat.prime_two
    rw [h p hp hne]
    norm_num

/-- **Proposition 6 (3) of `proofs/thm-global-count.md`, at every prime.**  In the situation
of `isSupersingularIndex_iff_hilbertNegOnlyAt`: `x̃` is a supersingular index if and only if
`(d̃₁, -m̃)_ℓ = -1` and `(d̃₁, -m̃)_p = 1` at every prime `p ≠ ℓ`.  This is the condition on
`x̃` in the sum of Theorem F of `proofs/q-3-0-1.md`, with no list of primes in it. -/
theorem isSupersingularIndex_iff_forall_prime (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)) :
    IsSupersingularIndex d₁ d₂ ℓ x ↔
      hilbertSym ℓ (maximalDisc d₁ ℓ)
          (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = -1 ∧
        ∀ p : ℕ, p.Prime → p ≠ ℓ → hilbertSym p (maximalDisc d₁ ℓ)
          (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = 1 :=
  (isSupersingularIndex_iff_hilbertNegOnlyAt hd₁ hd₂ hx).trans
    (hilbertNegOnlyAt_iff (ne_zero_of_mem_admissibleX hx).1
      (mInvariant_ne_zero (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx))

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

end QuadraticOrder
