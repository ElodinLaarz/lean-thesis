import QuadraticOrder.Domain

/-!
# Units of imaginary quadratic orders

**Thesis.** §1.2 (`w_i = #O_{d_i}^×`) and §2.1 — the unit counts
`w ∈ {2, 4, 6}` (with `w = 4` iff `d = −4`, `w = 6` iff `d = −3`) normalize
every `J(d₁,d₂)` exponent in Chapter 2.

**Human-readable companion.** `proofs/infra-units.md`.

**This file states/proves:**

* `units_eq_one_or_neg_one` — `O_d^× = {±1}` for `d < −4`
* `card_units_eq_two` — `#O_d^× = 2` for `d < −4`

**Proof strategy.** The norm form is positive definite for `d < 0`
(completed square — `four_mul_normForm` in `Domain.lean`, Lemma 1 of
`proofs/infra-units.md`), a unit has norm-form value `1`, and for `d < −4` the
only lattice points of norm `1` are `±1`.  Coordinates come from `Coords.lean`.
Mathlib's torsion-unit theory (`NumberField.Units`) applies only to maximal
orders and is not used.

**Status.** WP-A proved. Statements frozen by WP-0.  WP-A2 moved the
coordinate and positive-definiteness lemmas this file used privately into
`Coords.lean` and `Domain.lean`.
-/

namespace QuadraticOrder

variable {d : ℤ}

/-! ### The norm of a unit

This private lemma is Lemma 2 of the human-readable proof (forward direction).
Coordinates and the completed square are imported from `Coords.lean` and
`Domain.lean`. -/

private lemma normForm_eq_one_of_unit (hd : d < 0)
    (hdisc : d % 4 = 0 ∨ d % 4 = 1)
    (u : (QuadraticOrder d)ˣ) (a b : ℤ)
    (hu : (u : QuadraticOrder d) = (a : QuadraticOrder d) + b • tau) :
    normForm d a b = 1 := by
  -- Companion proof, Lemma 2: write the inverse in the same basis.
  obtain ⟨c, e, hinv⟩ := exists_eq_add_smul_tau (d := d) (↑u⁻¹)
  have hcoords :
      ((a * c - (d ^ 2 - d) / 4 * (b * e) : ℤ) : QuadraticOrder d) +
          (a * e + b * c + d * b * e) • tau =
        ((1 : ℤ) : QuadraticOrder d) + (0 : ℤ) • tau := by
    calc
      _ = ((a : QuadraticOrder d) + b • tau) * ((c : QuadraticOrder d) + e • tau) :=
        (add_smul_tau_mul a b c e).symm
      _ = (u : QuadraticOrder d) * (↑u⁻¹ : QuadraticOrder d) := by
        rw [hu, hinv]
      _ = 1 := Units.mul_inv u
      _ = ((1 : ℤ) : QuadraticOrder d) + (0 : ℤ) • tau := by simp
  obtain ⟨hconst, htau⟩ := add_smul_tau_inj.mp hcoords
  -- Coordinate uniqueness turns `u * u⁻¹ = 1` into the input needed for
  -- the already-proved multiplicativity formula.
  have hmul := normForm_mul (d := d) a b c e
  rw [hconst, htau] at hmul
  have hprod : normForm d a b * normForm d c e = 1 := by
    simpa [normForm] using hmul.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hprod with hone | hneg
  · exact hone
  · have := normForm_nonneg hd hdisc a b
    omega

/-- For `d < −4` (and `d` a genuine discriminant) the only units of `O_d` are
`±1`.  The excluded discriminants: `d = −4` has `w = 4` (the Gaussian units)
and `d = −3` has `w = 6` (the Eisenstein units). -/
theorem units_eq_one_or_neg_one (hd : d < -4) (hdisc : d % 4 = 0 ∨ d % 4 = 1)
    (u : (QuadraticOrder d)ˣ) : u = 1 ∨ u = -1 := by
  -- Companion proof, part 1: choose the unique coordinates of the unit.
  obtain ⟨a, b, hu⟩ := exists_eq_add_smul_tau (d := d) (u : QuadraticOrder d)
  have hnorm := normForm_eq_one_of_unit (by omega) hdisc u a b hu
  have hfour := four_mul_normForm hdisc a b
  rw [hnorm] at hfour
  -- If `b ≠ 0`, then `(-d)b² ≥ 5`, already larger than the total four.
  have hb : b = 0 := by
    by_contra hb
    have hb2 : 1 ≤ b ^ 2 := by nlinarith [sq_pos_of_ne_zero hb]
    have hd5 : 5 ≤ -d := by omega
    have hd0 : 0 ≤ -d := by omega
    have hprod : 5 ≤ (-d) * b ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hb2 hd0]
    nlinarith [sq_nonneg (2 * a + d * b)]
  -- With `b = 0`, norm one says `a² = 1`; lift the two possibilities
  -- back from ring elements to units.
  have ha2 : a ^ 2 = 1 := by simpa [normForm, hb] using hnorm
  rcases (sq_eq_one_iff.mp ha2) with ha | ha
  · left
    apply Units.ext
    rw [hu, hb, ha]
    simp
  · right
    apply Units.ext
    rw [hu, hb, ha]
    simp

/-- For `d < −4`: `#O_d^× = 2`. -/
theorem card_units_eq_two (hd : d < -4) (hdisc : d % 4 = 0 ∨ d % 4 = 1) :
    Nat.card (QuadraticOrder d)ˣ = 2 := by
  -- Exhibit the two units and use the classification above for exhaustivity.
  rw [Nat.card_eq_two_iff]
  refine ⟨1, -1, ?_, ?_⟩
  · intro h
    have hcoe := congrArg (fun v : (QuadraticOrder d)ˣ =>
      (v : QuadraticOrder d)) h
    have hcoords := (add_smul_tau_inj (d := d) (x := 1) (y := 0)
      (x' := -1) (y' := 0)).mp (by simpa using hcoe)
    omega
  · apply Set.eq_univ_of_forall
    intro u
    simpa using units_eq_one_or_neg_one hd hdisc u

end QuadraticOrder
