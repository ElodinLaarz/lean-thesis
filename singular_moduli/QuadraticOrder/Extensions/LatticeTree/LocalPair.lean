import QuadraticOrder.Extensions.LatticeTree.Invariants

/-!
# A pair of matrices with invariants `(d₁, d₂, x)` gives a zero of `Z² = d₁ X² - m Y²`

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Theorem 2 of `proofs/thm-local-pair.md`: if two matrices `τ₁, τ₂ ∈ M₂(ℤ_p)` have
discriminants `d₁, d₂` and invariant `x = 2 tr(τ₁ τ₂) - tr τ₁ tr τ₂`, and
`4 m = d₁ d₂ - x²`, then the equation `Z² = d₁ X² - m Y²` has a solution
`(X, Y, Z) ≠ (0, 0, 0)` in `ℤ_p`.

**Human-readable companion.** `proofs/thm-local-pair.md`, Section 6.

**This file proves** (in the namespace `QuadraticOrder`):

* `matrixDisc_eq_entries`, `pairInvariant_eq_entries` — (6.1): the discriminant and the
  invariant `x` in terms of the entries
* `sq_eq_of_entries` — (6.3): the identity
  `(d₁ c - x C)² = d₁ (C h' - h c)² - m (2 C)²` over a commutative ring
* `HasInvariants.exists_zero` — Theorem 2

**Proof strategy.** As in the companion.  The identity (6.3) is a polynomial identity in
the entries of the two matrices once `d₁`, `d₂`, `x` are replaced by their expressions
(6.2), and `4 m` by `d₁ d₂ - x²`; it is checked by `linear_combination`.  The identity
(6.4) is (6.3) for the transposed matrices, that is, with the two off-diagonal entries of
each matrix exchanged.  The three cases of the proof are `τ₁ 1 0 ≠ 0`, `τ₁ 0 1 ≠ 0`, and
both zero.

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

/-- **(6.3) of `proofs/thm-local-pair.md`.**  Let `h, B, C` and `h', b, c` be elements of
a commutative ring, and put `d₁ = h² + 4 B C`, `d₂ = h'² + 4 b c`,
`x = h h' + 2 (B c + C b)`.  If `4 m = d₁ d₂ - x²`, then
`(d₁ c - x C)² = d₁ (C h' - h c)² - m (2 C)²`. -/
theorem sq_eq_of_entries {R : Type*} [CommRing R] {h B C h' b c d₁ d₂ x m : R}
    (hd₁ : h ^ 2 + 4 * B * C = d₁) (hd₂ : h' ^ 2 + 4 * b * c = d₂)
    (hx : h * h' + 2 * (B * c + C * b) = x) (hm : 4 * m = d₁ * d₂ - x ^ 2) :
    (d₁ * c - x * C) ^ 2 = d₁ * (C * h' - h * c) ^ 2 + -m * (2 * C) ^ 2 := by
  subst hd₁ hd₂ hx
  linear_combination C ^ 2 * hm

variable {p : ℕ} [Fact p.Prime]

/-- **(6.1), the discriminant.**  For a matrix over `ℤ_p` with entries `α, β, γ, δ`,
`disc τ = (α - δ)² + 4 β γ`. -/
theorem matrixDisc_eq_entries (τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    matrixDisc τ = (τ 0 0 - τ 1 1) ^ 2 + 4 * τ 0 1 * τ 1 0 := by
  rw [matrixDisc, trace_fin_two, det_fin_two]
  ring

/-! ### Theorem 2 -/

/-- **Theorem 2 of `proofs/thm-local-pair.md`: a pair gives a zero.**  Let `d₁, d₂, x, m`
be integers with `4 m = d₁ d₂ - x²`.  If a pair of matrices `τ₁, τ₂ ∈ M₂(ℤ_p)` has
invariants `(d₁, d₂, x)`, then the equation `Z² = d₁ X² - m Y²` has a solution
`(X, Y, Z) ≠ (0, 0, 0)` in `ℤ_p`. -/
theorem HasInvariants.exists_zero {τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]} {d₁ d₂ x m : ℤ}
    (h : HasInvariants τ₁ τ₂ d₁ d₂ x) (hm : 4 * m = d₁ * d₂ - x ^ 2) :
    ∃ X Y Z : ℤ_[p], (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ Z ^ 2 = d₁ * X ^ 2 + (-m : ℤ) * Y ^ 2 := by
  obtain ⟨h₁, h₂, hx⟩ := h
  -- (6.2): the invariants in terms of the entries
  rw [matrixDisc_eq_entries] at h₁ h₂
  rw [pairInvariant_eq_entries] at hx
  have hm' : (4 : ℤ_[p]) * (m : ℤ_[p]) = (d₁ : ℤ_[p]) * d₂ - (x : ℤ_[p]) ^ 2 := by
    exact_mod_cast hm
  have h2 : (2 : ℤ_[p]) ≠ 0 := two_ne_zero
  rw [Int.cast_neg]
  by_cases hC : τ₁ 1 0 = 0
  · by_cases hB : τ₁ 0 1 = 0
    · -- `B = C = 0`: then `d₁ = h²`, and `(1, 0, h)` is a zero
      refine ⟨1, 0, τ₁ 0 0 - τ₁ 1 1, Or.inl one_ne_zero, ?_⟩
      rw [hB, hC] at h₁
      linear_combination h₁
    · -- `B ≠ 0`: (6.4), which is (6.3) for the transposed matrices
      refine ⟨τ₁ 0 1 * (τ₂ 0 0 - τ₂ 1 1) - (τ₁ 0 0 - τ₁ 1 1) * τ₂ 0 1, 2 * τ₁ 0 1,
        (d₁ : ℤ_[p]) * τ₂ 0 1 - x * τ₁ 0 1, Or.inr (Or.inl (mul_ne_zero h2 hB)), ?_⟩
      exact sq_eq_of_entries (B := τ₁ 1 0) (b := τ₂ 1 0) (by linear_combination h₁)
        (by linear_combination h₂) (by linear_combination hx) hm'
  · -- `C ≠ 0`: (6.3)
    refine ⟨τ₁ 1 0 * (τ₂ 0 0 - τ₂ 1 1) - (τ₁ 0 0 - τ₁ 1 1) * τ₂ 1 0, 2 * τ₁ 1 0,
      (d₁ : ℤ_[p]) * τ₂ 1 0 - x * τ₁ 1 0, Or.inr (Or.inl (mul_ne_zero h2 hC)), ?_⟩
    exact sq_eq_of_entries h₁ h₂ hx hm'

end QuadraticOrder
