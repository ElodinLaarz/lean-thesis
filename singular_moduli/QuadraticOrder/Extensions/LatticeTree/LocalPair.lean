import QuadraticOrder.Extensions.LatticeTree.PairDescent
import QuadraticOrder.Extensions.HilbertSymbol

/-!
# When a pair of matrices with invariants `(d₁, d₂, x)` exists

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Theorems 2 and 3 of `proofs/thm-local-pair.md`.  Let `d₁, d₂, x, m` be integers with
`4 m = d₁ d₂ - x²`.  If two matrices `τ₁, τ₂ ∈ M₂(ℤ_p)` have discriminants `d₁, d₂` and
invariant `x = 2 tr(τ₁ τ₂) - tr τ₁ tr τ₂`, the equation `Z² = d₁ X² - m Y²` has a solution
`(X, Y, Z) ≠ (0, 0, 0)` in `ℤ_p` (Theorem 2).  If moreover `d₁, d₂ ≡ 0, 1 (mod 4)` and
`d₁ m ≠ 0`, such a pair exists if and only if the Hilbert symbol `(d₁, -m)_p` is `1`
(Theorem 3).  So the condition on the symbol in the local factor `N_p(m_x)` of
Definition 1 of `proofs/q-3-0-1.md` (`localFactorAt`) says exactly that there is a pair of
matrices to count for.

**Human-readable companion.** `proofs/thm-local-pair.md`, Sections 6 and 7.

**This file proves** (in the namespace `QuadraticOrder`):

* `sq_eq_of_entries` — (6.3): the identity
  `(d₁ c - x C)² = d₁ (C h' - h c)² - m (2 C)²` over a commutative ring
* `HasInvariants.exists_zero` — Theorem 2
* `hilbertSym_eq_one_of_hasInvariants` — Theorem 3, the implication from a pair to the
  symbol
* `existsPair_intCast_iff`, `exists_hasInvariants_of_exists_zero` — Theorem 3, the
  converse, from a zero of `Z² = d₁ X² - m Y²`
* `exists_hasInvariants_iff` — Theorem 3

**Proof strategy.** As in the companion.  The identity (6.3) is a polynomial identity in
the entries of the two matrices once `d₁`, `d₂`, `x` are replaced by their expressions
(6.2), and `4 m` by `d₁ d₂ - x²`; it is checked by `linear_combination`.  The identity
(6.4) is (6.3) for the transposed matrices, that is, with the two off-diagonal entries of
each matrix exchanged.  The three cases of the proof of Theorem 2 are `τ₁ 1 0 ≠ 0`,
`τ₁ 0 1 ≠ 0`, and both zero.  Theorem 3: one implication is Theorem 2 with Theorem 1
(`hilbertSym_eq_one_iff`); the converse is (7.1) and (7.4) of the companion
(`existsPair_of_zero`, `ExistsPair.of_mul_sq` in `LatticeTree/PairDescent.lean`), whose
congruence conditions hold in `ℤ_p` because they hold for the integers:
`x ≡ x² = d₁ d₂ - 4 m ≡ d₁ d₂ (mod 2)`.

**Divergence from thesis.** Not in the thesis.  Theorem 2 is proved without the
hypotheses `d₁ ≠ 0`, `m ≠ 0`.

**Status.** WP-N (N7d) proved.
-/

namespace QuadraticOrder

open Matrix

/-! ### Theorem 2 -/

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

variable {p : ℕ} [Fact p.Prime] {τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]} {d₁ d₂ x m : ℤ}

/-- **Theorem 2 of `proofs/thm-local-pair.md`: a pair gives a zero.**  Let `d₁, d₂, x, m`
be integers with `4 m = d₁ d₂ - x²`.  If a pair of matrices `τ₁, τ₂ ∈ M₂(ℤ_p)` has
invariants `(d₁, d₂, x)`, then the equation `Z² = d₁ X² - m Y²` has a solution
`(X, Y, Z) ≠ (0, 0, 0)` in `ℤ_p`. -/
theorem HasInvariants.exists_zero (h : HasInvariants τ₁ τ₂ d₁ d₂ x)
    (hm : 4 * m = d₁ * d₂ - x ^ 2) :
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

/-! ### Theorem 3 -/

/-- **Theorem 3 of `proofs/thm-local-pair.md`, from a pair to the symbol.**  Let
`d₁, d₂, x, m` be integers with `4 m = d₁ d₂ - x²`, `d₁ ≠ 0` and `m ≠ 0`.  If a pair of
matrices over `ℤ_p` has invariants `(d₁, d₂, x)`, then the Hilbert symbol
`(d₁, -m)_p` is `1`: Theorem 2 and Theorem 1. -/
theorem hilbertSym_eq_one_of_hasInvariants (h : HasInvariants τ₁ τ₂ d₁ d₂ x)
    (hm : 4 * m = d₁ * d₂ - x ^ 2) (hd₁ : d₁ ≠ 0) (hm0 : m ≠ 0) :
    hilbertSym p d₁ (-m) = 1 :=
  (hilbertSym_eq_one_iff hd₁ (neg_ne_zero.mpr hm0)).mpr (h.exists_zero hm)

/-- For integers `d₁, d₂, x`, a pair of matrices over `ℤ_p` with invariants the images of
`d₁, d₂, x` in `ℤ_p` is a pair that has invariants `(d₁, d₂, x)`. -/
theorem existsPair_intCast_iff :
    ExistsPair (d₁ : ℤ_[p]) (d₂ : ℤ_[p]) (x : ℤ_[p]) ↔
      ∃ τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p], HasInvariants τ₁ τ₂ d₁ d₂ x :=
  Iff.rfl

/-- **Theorem 3 of `proofs/thm-local-pair.md`, from a zero to a pair.**  Let
`d₁, d₂ ≡ 0, 1 (mod 4)`, `x`, `m` be integers with `4 m = d₁ d₂ - x²` and `d₁ ≠ 0`.  If
the equation `Z² = d₁ X² - m Y²` has a solution `(X, Y, Z) ≠ (0, 0, 0)` in `ℤ_p`, there is
a pair of matrices over `ℤ_p` with invariants `(d₁, d₂, x)`: (7.1) and (7.4). -/
theorem exists_hasInvariants_of_exists_zero (h₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (h₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hm : 4 * m = d₁ * d₂ - x ^ 2) (hd₁ : d₁ ≠ 0)
    (h : ∃ X Y Z : ℤ_[p], (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ Z ^ 2 = d₁ * X ^ 2 + (-m : ℤ) * Y ^ 2) :
    ∃ τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p], HasInvariants τ₁ τ₂ d₁ d₂ x := by
  rw [← existsPair_intCast_iff]
  have hm' : (4 : ℤ_[p]) * (m : ℤ_[p]) = (d₁ : ℤ_[p]) * d₂ - (x : ℤ_[p]) ^ 2 := by
    exact_mod_cast hm
  have hd₁' : (d₁ : ℤ_[p]) ≠ 0 := by exact_mod_cast hd₁
  rw [Int.cast_neg] at h
  -- (7.1): a pair with invariants `(c₁² d₁, c₂² d₂, c₁ c₂ x)`
  obtain ⟨c₁, c₂, hc₁, hc₂, hE⟩ := existsPair_of_zero hm' hd₁' h
  -- the congruence conditions hold for the integers, hence in `ℤ_p`
  have cast4 : ∀ d : ℤ, d % 4 = 0 ∨ d % 4 = 1 →
      (4 : ℤ_[p]) ∣ (d : ℤ_[p]) ∨ (4 : ℤ_[p]) ∣ (d : ℤ_[p]) - 1 := fun d hd => by
    rcases hd with hd | hd
    · left
      have h4 : (4 : ℤ) ∣ d := Int.dvd_of_emod_eq_zero hd
      exact_mod_cast (Int.castRingHom ℤ_[p]).map_dvd h4
    · right
      have h4 : (4 : ℤ) ∣ d - 1 := by omega
      exact_mod_cast (Int.castRingHom ℤ_[p]).map_dvd h4
  have hx2 : (2 : ℤ_[p]) ∣ (x : ℤ_[p]) - (d₁ : ℤ_[p]) * d₂ := by
    -- `x - d₁ d₂ = -(x - 1) x - 4 m`, and `(x - 1) x` is even
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self (x - 1)
    have h2 : (2 : ℤ) ∣ x - d₁ * d₂ := ⟨-t - 2 * m, by linear_combination -ht + hm⟩
    exact_mod_cast (Int.castRingHom ℤ_[p]).map_dvd h2
  -- (7.4): remove the squares
  exact ExistsPair.of_mul_sq hc₁ hc₂ (cast4 d₁ h₁) (cast4 d₂ h₂) hx2 hE

/-- **Theorem 3 of `proofs/thm-local-pair.md`: existence of a pair.**  Let `p` be a
prime and let `d₁, d₂, x, m` be integers with `d₁, d₂ ≡ 0` or `1 (mod 4)`,
`4 m = d₁ d₂ - x²`, `d₁ ≠ 0` and `m ≠ 0`.  There is a pair of matrices
`τ₁, τ₂ ∈ M₂(ℤ_p)` with discriminants `d₁, d₂` and `2 tr(τ₁ τ₂) - tr τ₁ tr τ₂ = x` if and
only if the Hilbert symbol `(d₁, -m)_p`, computed by `hilbertSym`, is `1`. -/
theorem exists_hasInvariants_iff (h₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (h₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hm : 4 * m = d₁ * d₂ - x ^ 2) (hd₁ : d₁ ≠ 0)
    (hm0 : m ≠ 0) :
    (∃ τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p], HasInvariants τ₁ τ₂ d₁ d₂ x) ↔
      hilbertSym p d₁ (-m) = 1 := by
  constructor
  · rintro ⟨τ₁, τ₂, h⟩
    exact hilbertSym_eq_one_of_hasInvariants h hm hd₁ hm0
  · intro h
    exact exists_hasInvariants_of_exists_zero h₁ h₂ hm hd₁
      ((hilbertSym_eq_one_iff hd₁ (neg_ne_zero.mpr hm0)).mp h)

end QuadraticOrder
