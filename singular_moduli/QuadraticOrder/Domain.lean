import QuadraticOrder.Norm
import QuadraticOrder.Coords
import QuadraticOrder.Defs.Setup

/-!
# The norm form is positive definite; `O_d` is an integral domain

**Thesis.** Used silently throughout: the thesis works inside the imaginary
quadratic field `ℚ(√d)`, where `N(α) > 0` for `α ≠ 0` and cancellation is free.
Here `O_d` is the abstract ring `ℤ[x]/(g)`, so both facts need a proof.

**Human-readable companion.** `proofs/infra-units.md`, Lemma 1 (completed
square; positive definiteness) and Lemma 3 (`O_d` is an integral domain).

**This file states/proves:**

* `four_mul_normForm` — the completed square `4·N(x + yτ) = (2x + dy)² − d·y²`
* `normForm_nonneg` — `N ≥ 0` for `d < 0`
* `normForm_eq_zero_iff` — `N(x + yτ) = 0` iff `x = y = 0`, for `d < 0`
* `isDomain_of_isDiscriminant` — `O_d` is an integral domain when `d` is an
  imaginary quadratic discriminant

**Proof strategy.** Lemma 1 is the completed square, which uses
`d ≡ 0, 1 (mod 4)` exactly once (to clear the denominator in `(d² − d)/4`).
Lemma 3: if `αβ = 0`, the product formula `add_smul_tau_mul` and uniqueness of
coordinates say both coordinates of the product vanish; the multiplicativity
of the norm form *as a polynomial identity* (`normForm_mul`) then gives
`N(α)·N(β) = 0`, and Lemma 1 finishes.  Conjugation is not needed.

**Why not a global instance.** `IsDomain (QuadraticOrder d)` is false for some
`d` (for `d = 1` the ring is `ℤ × ℤ`), so the statement carries the hypothesis
`IsDiscriminant d`; consumers write
`haveI := isDomain_of_isDiscriminant hd`.

**Status.** WP-A2 proved.  `four_mul_normForm` and `normForm_nonneg` were
private to `Units.lean` (WP-A) and are public here.
-/

namespace QuadraticOrder

variable {d : ℤ}

/-- **Completed square** (`proofs/infra-units.md`, Lemma 1):
`4·N(x + yτ) = (2x + dy)² − d·y²` when `d ≡ 0, 1 (mod 4)`. -/
theorem four_mul_normForm (hdisc : d % 4 = 0 ∨ d % 4 = 1) (a b : ℤ) :
    4 * normForm d a b = (2 * a + d * b) ^ 2 - d * b ^ 2 := by
  -- The discriminant congruence is used exactly here, to replace integer
  -- division by the equality `4 * ((d²-d)/4) = d²-d`.
  have hq := Int.ediv_mul_cancel (dvd_four_of_valid_disc hdisc)
  simp only [normForm]
  nlinarith

/-- For `d < 0` the norm form takes only nonnegative values. -/
theorem normForm_nonneg (hd : d < 0) (hdisc : d % 4 = 0 ∨ d % 4 = 1) (a b : ℤ) :
    0 ≤ normForm d a b := by
  -- Lemma 1: both terms in the completed square are nonnegative because `-d > 0`.
  have hfour := four_mul_normForm hdisc a b
  have hdneg : 0 ≤ -d := by omega
  have hprod : 0 ≤ (-d) * b ^ 2 := mul_nonneg hdneg (sq_nonneg b)
  nlinarith [sq_nonneg (2 * a + d * b)]

/-- **Positive definiteness** (`proofs/infra-units.md`, Lemma 1): for `d < 0`,
`N(x + yτ) = 0` only for `x = y = 0`. -/
theorem normForm_eq_zero_iff (hd : d < 0) (hdisc : d % 4 = 0 ∨ d % 4 = 1) {a b : ℤ} :
    normForm d a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hfour := four_mul_normForm hdisc a b
    rw [h, mul_zero] at hfour
    -- `0 = (2a + db)² + (−d)·b²` with both summands nonnegative.
    have hb : b = 0 := by
      by_contra hb
      have hb2 : 0 < b ^ 2 := by positivity
      have hprod : 0 < (-d) * b ^ 2 := mul_pos (by omega) hb2
      nlinarith [sq_nonneg (2 * a + d * b)]
    subst hb
    have ha2 : (2 * a) ^ 2 = 0 := by nlinarith
    have ha : a = 0 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.mp ha2
      omega
    exact ⟨ha, rfl⟩
  · rintro ⟨rfl, rfl⟩
    simp [normForm]

/-- **`O_d` is an integral domain** (`proofs/infra-units.md`, Lemma 3) whenever
`d` is an imaginary quadratic discriminant.  This is what allows cancelling a
nonzero element — the step every invertibility argument needs. -/
theorem isDomain_of_isDiscriminant (hd : IsDiscriminant d) :
    IsDomain (QuadraticOrder d) := by
  obtain ⟨hneg, hdisc⟩ := hd
  have hnzd : NoZeroDivisors (QuadraticOrder d) := by
    refine ⟨fun {α β} h => ?_⟩
    -- Lemma 3: write both factors in coordinates.
    obtain ⟨x, y, rfl⟩ := exists_eq_add_smul_tau α
    obtain ⟨x', y', rfl⟩ := exists_eq_add_smul_tau β
    -- Product formula (0) + uniqueness: both coordinates of the product vanish.
    rw [add_smul_tau_mul] at h
    obtain ⟨h1, h2⟩ := add_smul_tau_eq_zero_iff.mp h
    -- Multiplicativity of the norm form as a polynomial identity.
    have hmul := normForm_mul (d := d) x y x' y'
    rw [h1, h2] at hmul
    have hzero : normForm d x y * normForm d x' y' = 0 := by
      rw [← hmul]
      simp [normForm]
    -- Lemma 1: a factor of norm zero is zero.
    rcases mul_eq_zero.mp hzero with h0 | h0
    · left
      obtain ⟨rfl, rfl⟩ := (normForm_eq_zero_iff hneg hdisc).mp h0
      simp
    · right
      obtain ⟨rfl, rfl⟩ := (normForm_eq_zero_iff hneg hdisc).mp h0
      simp
  exact NoZeroDivisors.to_isDomain _

end QuadraticOrder
