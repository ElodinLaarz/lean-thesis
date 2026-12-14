import QuadraticOrder.Prime.QuotientIso

/-!
# Prime classification, part 3: the inert case

**Thesis.** §3.2, Proposition 3.2.1 — the *inert* branch: a rational prime `p`
remains prime in `O_d` exactly when the Legendre symbol `(d/p) = -1`.

**This file proves:**

* `span_p_isMaximal_iff_irreducible_polyMod` — `(p)` maximal ↔ `polyMod d p`
  irreducible (the ideal ↔ polynomial transport)
* `prime_inert_iff` — `(p)` maximal ↔ `(d/p) = -1`

**Divergence from thesis.** Maximality of `(p)` is obtained by transporting
`IsField` across `quadraticOrderModP_equiv_polyModQuot` (see `QuotientIso.lean`)
rather than via the thesis's direct index computation in `ℤ/pᵏ[x]/g(x)`.
-/

open Polynomial

namespace QuadraticOrder

/-- The ideal `(p)` in `QuadraticOrder d` is maximal iff `polyMod d p` is
irreducible in `(ZMod p)[X]`. -/
theorem span_p_isMaximal_iff_irreducible_polyMod
    (d : ℤ) (p : ℕ) [Fact p.Prime] :
    (Ideal.span {(p : QuadraticOrder d)}).IsMaximal ↔ Irreducible (polyMod d p) := by
  let e := quadraticOrderModP_equiv_polyModQuot d p
  have hmax : (Ideal.span {(p : QuadraticOrder d)}).IsMaximal ↔
      (Ideal.span {polyMod d p}).IsMaximal := by
    simp only [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact ⟨fun h => e.symm.toMulEquiv.isField h, fun h => e.toMulEquiv.isField h⟩
  rw [hmax]
  exact ⟨fun h =>
      ((Ideal.span_singleton_prime (polyMod_monic d p).ne_zero).mp h.isPrime).irreducible,
    PrincipalIdealRing.isMaximal_of_irreducible⟩

variable {d : ℤ} {p : ℕ}

/-- **Inert iff at the ideal level**: `(p)` is maximal in `QuadraticOrder d` iff
`(d/p) = -1`. -/
theorem prime_inert_iff
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (Ideal.span {(p : QuadraticOrder d)}).IsMaximal ↔ legendreSym p d = -1 := by
  rw [span_p_isMaximal_iff_irreducible_polyMod,
    polyMod_irreducible_iff_legendreSym_eq_neg_one hp2 hd]

end QuadraticOrder
