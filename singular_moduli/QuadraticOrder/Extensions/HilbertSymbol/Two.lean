import QuadraticOrder.Extensions.HilbertSymbol.Zero

/-!
# The Hilbert symbol at the prime `2`

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Theorem 1 of `proofs/thm-local-pair.md` for `p = 2`: for nonzero integers `a`, `b`, the
symbol `hilbertSym 2 a b` of `Extensions/GlobalFormula.lean` is `1` if and only if
`z² = a x² + b y²` has a solution `(x, y, z) ≠ (0, 0, 0)` in `ℤ_2` ([Serre, *A Course in
Arithmetic*, Ch. III, Thm. 1]).

**Human-readable companion.** `proofs/thm-local-pair.md`, Sections 4 and 5.

**This file proves** (in the namespace `QuadraticOrder`):

* `prime_two_padicInt`, `isUnit_iff_not_two_dvd`, `four_dvd_intCast_iff`,
  `eight_dvd_intCast_iff`, `HasZero.exists_primitive_two`, `exists_sq_residue`,
  `four_dvd_add_one_of_isUnit` — arithmetic in `ℤ_2`
* `HasZero.of_four_dvd_sub_one`, `hasZero_iff_of_isUnit` — (4.1): for units `u, v` of
  `ℤ_2`, the pair `(u, v)` has a zero if and only if `u ≡ 1` or `v ≡ 1 (mod 4)`
* `hasZero_two_mul_iff` — (4.2): `(2u, v)` has a zero if and only if `v ≡ 1` or
  `v ≡ 1 - 2u (mod 8)`
* `hasZero_two_mul_two_mul_iff` — (4.3): `(2u, 2v)` has a zero if and only if
  `(2u, -uv)` has one
* `eps_even_iff`, `omega_even_iff`, `exponent_even_iff`, `hilbertSym_two` — the parity of
  the exponent `ε(u) ε(v) + α ω(v) + β ω(u)` of the symbol
* `hilbertSym_two_eq_one_iff` — Theorem 1 for `p = 2`

**Proof strategy.** As in the companion.  The congruences modulo `4` and `8` in `ℤ_2`
are divisibility statements with explicit witnesses, built on the lemmas of
`LatticeTree/LocalStep.lean` (an element of `ℤ_2` is even or odd; the square of an odd
element is `≡ 1 (mod 8)`).  In (4.1) the squares of `x, y, z` modulo `4` are recorded as
integers `0` or `1`, so that the contradiction `x² + y² + z² ≡ 0 (mod 4)` becomes a
statement about three integers.  In Theorem 1, both sides of each of the four cases are
conditions on the residues of `u` and `v` modulo `8`; they are compared by `omega`.

**Divergence from thesis.** Not in the thesis.

**Status.** WP-N (N7d) proved.
-/

namespace QuadraticOrder

/-! ### Arithmetic in `ℤ_2` -/

/-- `2` is a prime element of `ℤ_2`. -/
theorem prime_two_padicInt : Prime (2 : ℤ_[2]) := by
  have := PadicInt.prime_p (p := 2)
  rwa [Nat.cast_ofNat] at this

/-- An element of `ℤ_2` is a unit exactly when it is odd. -/
theorem isUnit_iff_not_two_dvd (x : ℤ_[2]) : IsUnit x ↔ ¬ (2 : ℤ_[2]) ∣ x := by
  rw [isUnit_iff_not_dvd, Nat.cast_ofNat]

/-- An integer is divisible by `4` in `ℤ_2` exactly when it is divisible by `4`. -/
theorem four_dvd_intCast_iff (k : ℤ) : (4 : ℤ_[2]) ∣ (k : ℤ_[2]) ↔ (4 : ℤ) ∣ k := by
  have h := PadicInt.pow_p_dvd_int_iff (p := 2) 2 k
  norm_num at h
  exact h

/-- An integer is divisible by `8` in `ℤ_2` exactly when it is divisible by `8`. -/
theorem eight_dvd_intCast_iff (k : ℤ) : (8 : ℤ_[2]) ∣ (k : ℤ_[2]) ↔ (8 : ℤ) ∣ k := by
  have h := PadicInt.pow_p_dvd_int_iff (p := 2) 3 k
  norm_num at h
  exact h

variable {a b u v : ℤ_[2]}

/-- **(1.5) for `p = 2`.**  A pair that has a zero in `ℤ_2` has a zero `(x, y, z)` in
which `x, y, z` are not all even. -/
theorem HasZero.exists_primitive_two (h : HasZero a b) :
    ∃ x y z : ℤ_[2], ¬ ((2 : ℤ_[2]) ∣ x ∧ (2 : ℤ_[2]) ∣ y ∧ (2 : ℤ_[2]) ∣ z) ∧
      z ^ 2 = a * x ^ 2 + b * y ^ 2 := by
  simpa only [Nat.cast_ofNat] using h.exists_primitive

/-- The square of an element `w` of `ℤ_2` modulo `4`: there is an integer `e ∈ {0, 1}`
with `w² ≡ e (mod 4)`, and `w` is even if `e = 0`. -/
theorem exists_sq_residue (w : ℤ_[2]) :
    ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ (4 : ℤ_[2]) ∣ w ^ 2 - (e : ℤ_[2]) ∧
      (e = 0 → (2 : ℤ_[2]) ∣ w) := by
  rcases two_dvd_or_two_dvd_sub_one (p := 2) rfl w with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨0, Or.inl rfl, ⟨y ^ 2, by rw [hy]; push_cast; ring⟩, fun _ => ⟨y, hy⟩⟩
  · exact ⟨1, Or.inr rfl, ⟨y ^ 2 + y, by push_cast; linear_combination (w + 1 + 2 * y) * hy⟩,
      fun h => absurd h one_ne_zero⟩

/-- A unit of `ℤ_2` that is not `≡ 1 (mod 4)` is `≡ 3 (mod 4)`. -/
theorem four_dvd_add_one_of_isUnit (hu : IsUnit u) (h : ¬ (4 : ℤ_[2]) ∣ u - 1) :
    (4 : ℤ_[2]) ∣ u + 1 := by
  obtain ⟨k, hk⟩ := (two_dvd_or_two_dvd_sub_one (p := 2) rfl u).resolve_left
    ((isUnit_iff_not_two_dvd u).mp hu)
  rcases two_dvd_or_two_dvd_sub_one (p := 2) rfl k with ⟨k', hk'⟩ | ⟨k', hk'⟩
  · exact absurd ⟨k', by linear_combination hk + 2 * hk'⟩ h
  · exact ⟨k' + 1, by linear_combination hk + 2 * hk'⟩

/-! ### Units of `ℤ_2`: (4.1)–(4.3) -/

/-- **(4.1), one implication.**  If `u ≡ 1 (mod 4)` and `v` is a unit of `ℤ_2`, then
`(u, v)` has a zero: `u` is a square if `u ≡ 1 (mod 8)`, and `u + 4 v` is a square if
`u ≡ 5 (mod 8)`. -/
theorem HasZero.of_four_dvd_sub_one (hv : IsUnit v) (h : (4 : ℤ_[2]) ∣ u - 1) :
    HasZero u v := by
  obtain ⟨k, hk⟩ := h
  rcases two_dvd_or_two_dvd_sub_one (p := 2) rfl k with ⟨k', hk'⟩ | ⟨k', hk'⟩
  · -- `u ≡ 1 (mod 8)`: (2.2) and (1.4)
    exact HasZero.of_isSquare_left v
      (isSquare_of_eight_dvd_sub_one ⟨k', by linear_combination hk + 4 * hk'⟩)
  · -- `u ≡ 5 (mod 8)`: `u + 4 v ≡ 1 (mod 8)` because `v` is odd
    obtain ⟨j, hj⟩ := (two_dvd_or_two_dvd_sub_one (p := 2) rfl v).resolve_left
      ((isUnit_iff_not_two_dvd v).mp hv)
    obtain ⟨t, ht⟩ := isSquare_of_eight_dvd_sub_one (u := u + 4 * v)
      ⟨1 + k' + j, by linear_combination hk + 4 * hk' + 4 * hj⟩
    exact ⟨1, 2, t, Or.inl one_ne_zero, by linear_combination -ht⟩

/-- **(4.1) of `proofs/thm-local-pair.md`.**  For units `u, v` of `ℤ_2`, the pair
`(u, v)` has a zero if and only if `u ≡ 1 (mod 4)` or `v ≡ 1 (mod 4)`. -/
theorem hasZero_iff_of_isUnit (hu : IsUnit u) (hv : IsUnit v) :
    HasZero u v ↔ (4 : ℤ_[2]) ∣ u - 1 ∨ (4 : ℤ_[2]) ∣ v - 1 := by
  constructor
  · intro h
    -- a primitive zero `z² = u x² + v y²`; suppose `u ≡ v ≡ 3 (mod 4)`
    obtain ⟨x, y, z, hprim, h⟩ := h.exists_primitive_two
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, hc⟩ := four_dvd_add_one_of_isUnit hu hcon.1
    obtain ⟨d, hd⟩ := four_dvd_add_one_of_isUnit hv hcon.2
    -- the squares modulo `4`: integers `0` or `1`
    obtain ⟨ex, hex, ⟨qx, hqx⟩, hx0⟩ := exists_sq_residue x
    obtain ⟨ey, hey, ⟨qy, hqy⟩, hy0⟩ := exists_sq_residue y
    obtain ⟨ez, hez, ⟨qz, hqz⟩, hz0⟩ := exists_sq_residue z
    -- `x² + y² + z² = (u + 1) x² + (v + 1) y² ≡ 0 (mod 4)`
    have hsum : (4 : ℤ_[2]) ∣ ((ex + ey + ez : ℤ) : ℤ_[2]) :=
      ⟨c * x ^ 2 + d * y ^ 2 - qx - qy - qz, by
        push_cast
        linear_combination h - hqx - hqy - hqz + x ^ 2 * hc + y ^ 2 * hd⟩
    rw [four_dvd_intCast_iff] at hsum
    -- so the three squares are `≡ 0`, and `x, y, z` are even
    have h0 : ex = 0 ∧ ey = 0 ∧ ez = 0 := by omega
    exact hprim ⟨hx0 h0.1, hy0 h0.2.1, hz0 h0.2.2⟩
  · rintro (h | h)
    · exact HasZero.of_four_dvd_sub_one hv h
    · exact hasZero_comm.mp (HasZero.of_four_dvd_sub_one hu h)

/-- **(4.2) of `proofs/thm-local-pair.md`.**  For units `u, v` of `ℤ_2`, the pair
`(2u, v)` has a zero if and only if `v ≡ 1 (mod 8)` or `v ≡ 1 - 2u (mod 8)`. -/
theorem hasZero_two_mul_iff (hu : IsUnit u) (hv : IsUnit v) :
    HasZero (2 * u) v ↔ (8 : ℤ_[2]) ∣ v - 1 ∨ (8 : ℤ_[2]) ∣ v - (1 - 2 * u) := by
  have h2 := prime_two_padicInt
  have hu' := (isUnit_iff_not_two_dvd u).mp hu
  have hv' := (isUnit_iff_not_two_dvd v).mp hv
  constructor
  · intro h
    -- a primitive zero `z² = 2 u x² + v y²`
    obtain ⟨x, y, z, hprim, h⟩ := h.exists_primitive_two
    -- `y` is odd: otherwise `z` is even, then `2 ∣ u x²`, so `x` is even
    have hy : ¬ (2 : ℤ_[2]) ∣ y := by
      rintro ⟨y', rfl⟩
      have hz : (2 : ℤ_[2]) ∣ z :=
        h2.dvd_of_dvd_pow (n := 2) ⟨u * x ^ 2 + 2 * v * y' ^ 2, by rw [h]; ring⟩
      obtain ⟨z', rfl⟩ := hz
      have h' : 2 * z' ^ 2 = u * x ^ 2 + 2 * v * y' ^ 2 := by
        apply mul_left_cancel₀ h2.ne_zero
        linear_combination h
      have hx2 : (2 : ℤ_[2]) ∣ u * x ^ 2 := ⟨z' ^ 2 - v * y' ^ 2, by linear_combination -h'⟩
      have hx : (2 : ℤ_[2]) ∣ x := by
        rcases h2.dvd_or_dvd hx2 with h | h
        · exact absurd h hu'
        · exact h2.dvd_of_dvd_pow h
      exact hprim ⟨hx, dvd_mul_right _ _, dvd_mul_right _ _⟩
    -- `z` is odd: otherwise `2 ∣ v y²`
    have hz : ¬ (2 : ℤ_[2]) ∣ z := by
      rintro ⟨z', rfl⟩
      have hvy : (2 : ℤ_[2]) ∣ v * y ^ 2 :=
        ⟨2 * z' ^ 2 - u * x ^ 2, by linear_combination -h⟩
      rcases h2.dvd_or_dvd hvy with h | h
      · exact hv' h
      · exact hy (h2.dvd_of_dvd_pow h)
    -- modulo `8`: `y² ≡ z² ≡ 1`, and `x² ≡ 0` or `1 (mod 4)`
    obtain ⟨s, hs⟩ := eight_dvd_sq_sub_one (p := 2) rfl hy
    obtain ⟨t, ht⟩ := eight_dvd_sq_sub_one (p := 2) rfl hz
    rcases four_dvd_sq_or (p := 2) rfl x with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨t - v * s - u * r, by linear_combination ht - v * hs - 2 * u * hr - h⟩
    · exact Or.inr ⟨t - v * s - u * r, by linear_combination ht - v * hs - 2 * u * hr - h⟩
  · rintro (h | h)
    · -- `v` is a square
      exact HasZero.of_isSquare_right _ (isSquare_of_eight_dvd_sub_one h)
    · -- `2 u + v` is a square
      obtain ⟨k, hk⟩ := h
      obtain ⟨t, ht⟩ := isSquare_of_eight_dvd_sub_one (u := 2 * u + v)
        ⟨k, by linear_combination hk⟩
      exact ⟨1, 1, t, Or.inl one_ne_zero, by linear_combination -ht⟩

/-- **(4.3) of `proofs/thm-local-pair.md`.**  For a unit `u` of `ℤ_2`, the pair
`(2u, 2v)` has a zero if and only if `(2u, -uv)` has one, by (1.3) and (1.2). -/
theorem hasZero_two_mul_two_mul_iff (hu : IsUnit u) :
    HasZero (2 * u) (2 * v) ↔ HasZero (2 * u) (-(u * v)) := by
  have h2 : (2 : ℤ_[2]) ≠ 0 := two_ne_zero
  rw [← hasZero_neg_mul_iff (mul_ne_zero h2 hu.ne_zero),
    show -(2 * u * (2 * v)) = -(u * v) * 2 ^ 2 by ring, hasZero_mul_sq_right h2]

/-! ### The exponent of the symbol -/

/-- For an odd integer `u`, `ε(u) = (u - 1)/2` is even exactly when `u ≡ 1 (mod 4)`. -/
theorem eps_even_iff {u : ℤ} (hu : u % 2 = 1) : (u - 1) / 2 % 2 = 0 ↔ u % 4 = 1 := by
  omega

/-- For an odd integer `u`, `ω(u) = (u² - 1)/8` is even exactly when
`u ≡ ±1 (mod 8)`: for `u = 8k + r`, `ω(u) = 8k² + 2kr + (r² - 1)/8`. -/
theorem omega_even_iff {u : ℤ} (hu : u % 2 = 1) :
    (u * u - 1) / 8 % 2 = 0 ↔ (u % 8 = 1 ∨ u % 8 = 7) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℤ, (r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) ∧ u = 8 * k + r :=
    ⟨u / 8, u % 8, by omega, by omega⟩
  have hsq : (8 * k + r) * (8 * k + r) = 64 * (k * k) + 16 * (k * r) + r * r := by ring
  rw [hsq]
  rcases hr with rfl | rfl | rfl | rfl <;> omega

/-- The parity of the exponent `e₁ e₂ + α w₂ + β w₁` in terms of the parities of its
entries. -/
theorem exponent_even_iff (e₁ e₂ w₁ w₂ : ℤ) (α β : ℕ) :
    (e₁ * e₂ + α * w₂ + β * w₁) % 2 = 0 ↔
      (((e₁ % 2 = 0 ∨ e₂ % 2 = 0) ↔ (α % 2 = 0 ∨ w₂ % 2 = 0)) ↔
        (β % 2 = 0 ∨ w₁ % 2 = 0)) := by
  rw [← Int.even_iff, Int.even_add, Int.even_add, Int.even_mul, Int.even_mul, Int.even_mul,
    Int.even_coe_nat, Int.even_coe_nat]
  simp only [Int.even_iff, Nat.even_iff]

/-- The value of `hilbertSym` at `2`: it is `1` exactly when the exponent
`ε(u) ε(v) + α ω(v) + β ω(u)` is even, for `a = 2^α u`, `b = 2^β v`. -/
theorem hilbertSym_two (a b : ℤ) :
    hilbertSym 2 a b = 1 ↔
      ((a / ((2 ^ primeVal 2 a.natAbs : ℕ) : ℤ) - 1) / 2 *
          ((b / ((2 ^ primeVal 2 b.natAbs : ℕ) : ℤ) - 1) / 2) +
        primeVal 2 a.natAbs *
          ((b / ((2 ^ primeVal 2 b.natAbs : ℕ) : ℤ) *
            (b / ((2 ^ primeVal 2 b.natAbs : ℕ) : ℤ)) - 1) / 8) +
        primeVal 2 b.natAbs *
          ((a / ((2 ^ primeVal 2 a.natAbs : ℕ) : ℤ) *
            (a / ((2 ^ primeVal 2 a.natAbs : ℕ) : ℤ)) - 1) / 8)) % 2 = 0 := by
  simp only [hilbertSym, if_true]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h1 => absurd h1 (by norm_num), fun h0 => absurd h0 h⟩

/-! ### Theorem 1 for `p = 2` -/

/-- **Theorem 1 of `proofs/thm-local-pair.md` for `p = 2`** ([Serre, *A Course in
Arithmetic*, Ch. III, Thm. 1]).  Let `a`, `b` be nonzero integers.  The symbol
`hilbertSym 2 a b` is `1` if and only if the equation `z² = a x² + b y²` has a solution
`(x, y, z) ≠ (0, 0, 0)` in `ℤ_2`. -/
theorem hilbertSym_two_eq_one_iff {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSym 2 a b = 1 ↔ HasZero (a : ℤ_[2]) (b : ℤ_[2]) := by
  -- `a = 2^α u`, `b = 2^β v` with `u`, `v` odd
  have hau := eq_pow_primeVal_mul (p := 2) a
  have hbv := eq_pow_primeVal_mul (p := 2) b
  have hu := not_dvd_div_pow_primeVal (p := 2) ha
  have hv := not_dvd_div_pow_primeVal (p := 2) hb
  rw [hilbertSym_two, hasZero_intCast_iff hau hbv]
  generalize primeVal 2 a.natAbs = α at *
  generalize primeVal 2 b.natAbs = β at *
  generalize a / ((2 ^ α : ℕ) : ℤ) = u at *
  generalize b / ((2 ^ β : ℕ) : ℤ) = v at *
  have hU := isUnit_intCast_of_not_dvd hu
  have hV := isUnit_intCast_of_not_dvd hv
  rw [Nat.cast_ofNat] at hu hv
  have hu2 : u % 2 = 1 := by omega
  have hv2 : v % 2 = 1 := by omega
  -- the parity of the exponent, in terms of `u`, `v` modulo `8`
  rw [exponent_even_iff, omega_even_iff hu2, omega_even_iff hv2, Nat.cast_ofNat]
  -- congruences in `ℤ_2` between integers are congruences in `ℤ`
  have c4 : ∀ w : ℤ, (4 : ℤ_[2]) ∣ (w : ℤ_[2]) - 1 ↔ (4 : ℤ) ∣ w - 1 := fun w => by
    rw [← four_dvd_intCast_iff]
    push_cast
    rfl
  have c8 : ∀ w : ℤ, (8 : ℤ_[2]) ∣ (w : ℤ_[2]) - 1 ↔ (8 : ℤ) ∣ w - 1 := fun w => by
    rw [← eight_dvd_intCast_iff]
    push_cast
    rfl
  have c8' : ∀ w t : ℤ, (8 : ℤ_[2]) ∣ (w : ℤ_[2]) - (1 - 2 * (t : ℤ_[2])) ↔
      (8 : ℤ) ∣ w - (1 - 2 * t) := fun w t => by
    rw [← eight_dvd_intCast_iff]
    push_cast
    rfl
  rcases Nat.mod_two_eq_zero_or_one α with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one β with hj | hj
  · -- `α`, `β` even: (4.1)
    rw [hi, hj, pow_zero, one_mul, one_mul, hasZero_iff_of_isUnit hU hV, c4, c4]
    omega
  · -- `α` even, `β` odd: (1.1) and (4.2)
    rw [hi, hj, pow_zero, one_mul, pow_one, hasZero_comm, hasZero_two_mul_iff hV hU, c8, c8']
    omega
  · -- `α` odd, `β` even: (4.2)
    rw [hi, hj, pow_zero, one_mul, pow_one, hasZero_two_mul_iff hU hV, c8, c8']
    omega
  · -- `α`, `β` odd: (4.3) and (4.2) for the unit `-uv`
    have hW : IsUnit (-((u : ℤ_[2]) * (v : ℤ_[2]))) := (hU.mul hV).neg
    have c : ((-(u * v) : ℤ) : ℤ_[2]) = -((u : ℤ_[2]) * (v : ℤ_[2])) := by push_cast; rfl
    rw [hi, hj, pow_one, hasZero_two_mul_two_mul_iff hU, hasZero_two_mul_iff hU hW, ← c, c8,
      c8']
    -- the residue of `u v` modulo `8`
    have huv : u * v % 8 = u % 8 * (v % 8) % 8 := Int.mul_emod u v 8
    rcases (by omega : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7) with h | h | h | h <;>
      rcases (by omega : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7) with h' | h' | h' | h' <;>
      rw [h, h'] at huv <;> omega

end QuadraticOrder
