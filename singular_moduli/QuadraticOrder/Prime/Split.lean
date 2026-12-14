import QuadraticOrder.Prime.Inert
import QuadraticOrder.Prime.Ramified

/-!
# Prime classification, part 5: the split case

**Thesis.** §3.2, Proposition 3.2.1 — the *split* branch: a rational prime `p`
splits in `O_d` (factors as a product of two distinct primes) exactly when the
Legendre symbol `(d/p) = 1`. Ideal-theoretically: `(p)` is radical but not
maximal.

**This file proves:**

* `prime_split_iff` — `(p)` radical ∧ ¬ maximal ↔ `(d/p) = 1`

This is the third branch of the prime-classification trichotomy, completing
`prime_inert_iff` (`Inert.lean`) and `prime_ramified_iff` (`Ramified.lean`).

**Divergence from thesis.** No new ideal-theory work: the proof is pure logical
composition of the inert and ramified iffs with the trichotomy
`legendreSym p d ∈ {-1, 0, 1}`. The "split = radical-but-not-maximal" framing
of the quotient `O/(p) ≅ 𝔽ₚ × 𝔽ₚ` is the Lean-idiomatic restatement of the
thesis's "p factors as two distinct primes".
-/

namespace QuadraticOrder

variable {d : ℤ} {p : ℕ}

/-- **Split iff at the ideal level**: `(p)` is radical and not maximal in
`QuadraticOrder d` iff `(d/p) = 1`. -/
theorem prime_split_iff [Fact p.Prime] (hp2 : p ≠ 2)
    (hd : d % 4 = 0 ∨ d % 4 = 1) :
    ((Ideal.span {(p : QuadraticOrder d)}).IsRadical
        ∧ ¬ (Ideal.span {(p : QuadraticOrder d)}).IsMaximal)
      ↔ legendreSym p d = 1 := by
  rw [prime_inert_iff hp2 hd, (not_iff_comm.mp (prime_ramified_iff hp2 hd)).symm,
    ← legendreSym_eq_zero_iff_dvd (p := p)]
  by_cases h0 : (d : ZMod p) = 0
  · simp [(legendreSym.eq_zero_iff p d).mpr h0]
  · rcases legendreSym.eq_one_or_neg_one (p := p) h0 with h | h <;> simp [h]

end QuadraticOrder
