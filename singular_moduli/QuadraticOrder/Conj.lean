import QuadraticOrder.Norm
import QuadraticOrder.Coords

/-!
# Conjugation on `O_d`

**Thesis.** §1.2 and the proofs of Lemmas 3.2.2 and 3.2.7 use the conjugate
`ᾱ` of an element of `O_d` (`β·β̄ = N(β)`, "the conjugate of `β`", `τ̄ − s`)
without introducing it.  This file constructs conjugation as a ring
automorphism.

**Human-readable companion.** `proofs/infra-units.md`, "Preliminaries:
conjugation and multiplicativity of the norm" (the involution `σ`), and
`proofs/notation.md` (N4).

**This file states/proves:**

* `conj` — the ring automorphism of `O_d` with `τ ↦ τ̄ = d − τ`
* `conj_tau`, `conj_tauConj` — its values on the two roots of `g`
* `conj_conj`, `conj_involutive`, `conj_symm` — it is an involution
* `conj_add_smul_tau` — in coordinates, `conj (x + yτ) = (x + dy) − yτ`
* `mul_conj_add_smul_tau` — `α·ᾱ = N(α)`, the norm form of `Norm.lean`

**Proof strategy.** `τ̄` is a root of the defining polynomial
(`poly_aeval_tauConj`), so the universal property of `ℤ[x]/(g)` gives a ring
endomorphism sending `τ` to `τ̄`; it squares to the identity because
`d − τ̄ = τ`, checked in the coordinates of `Coords.lean`.  The norm identity
is `normForm_eq_mul_conj`.

**Divergence from thesis.** None in content; the thesis treats conjugation as
complex conjugation under an embedding `O_d ↪ ℂ`, which this development never
chooses.

**Status.** WP-A2 proved.  Needed by WP-G (the conjugate ideal in the
invertibility criterion) and WP-D (Lemma 3.2.2).
-/

namespace QuadraticOrder

variable {d : ℤ}

/-! ### Construction -/

/-- `τ̄` is a root of the defining polynomial, in the `eval₂` form that the
universal property of `ℤ[x]/(g)` asks for. -/
private lemma eval₂_poly_tauConj :
    (poly d).eval₂ (Int.castRingHom (QuadraticOrder d)) tauConj = 0 := by
  rw [← algebraMap_int_eq, ← Polynomial.aeval_def]
  exact poly_aeval_tauConj

/-- Conjugation as a ring endomorphism: the lift of `τ ↦ τ̄` through the
universal property of `ℤ[x]/(g)`. -/
private noncomputable def conjHom : QuadraticOrder d →+* QuadraticOrder d :=
  AdjoinRoot.lift (Int.castRingHom (QuadraticOrder d)) tauConj eval₂_poly_tauConj

private lemma conjHom_tau : conjHom (tau (d := d)) = tauConj :=
  AdjoinRoot.lift_root eval₂_poly_tauConj

private lemma conjHom_tauConj : conjHom (tauConj (d := d)) = tau := by
  -- `τ̄ = d − τ`, so its image is `d − τ̄ = τ`.
  rw [tauConj, map_sub, map_zsmul, map_one, conjHom_tau, tauConj]
  abel

/-- Conjugation is its own inverse: in coordinates, `x + yτ ↦ x + yτ̄ ↦ x + yτ`. -/
private lemma conjHom_conjHom (z : QuadraticOrder d) : conjHom (conjHom z) = z := by
  obtain ⟨x, y, rfl⟩ := exists_eq_add_smul_tau z
  rw [map_add, map_intCast, map_zsmul, conjHom_tau, map_add, map_intCast, map_zsmul,
    conjHom_tauConj]

/-- **Conjugation** `α ↦ ᾱ`: the ring automorphism of `O_d` that fixes `ℤ` and
sends `τ` to `τ̄ = d − τ`. -/
noncomputable def conj : QuadraticOrder d ≃+* QuadraticOrder d :=
  RingEquiv.ofRingHom conjHom conjHom (RingHom.ext conjHom_conjHom)
    (RingHom.ext conjHom_conjHom)

/-! ### Basic properties -/

/-- Conjugation sends `τ` to `τ̄`. -/
@[simp] theorem conj_tau : conj (tau (d := d)) = tauConj := conjHom_tau

/-- Conjugation sends `τ̄` back to `τ`. -/
@[simp] theorem conj_tauConj : conj (tauConj (d := d)) = tau := conjHom_tauConj

/-- Conjugation is an involution. -/
@[simp] theorem conj_conj (z : QuadraticOrder d) : conj (conj z) = z :=
  conjHom_conjHom z

/-- Conjugation is an involution (bundled form). -/
theorem conj_involutive : Function.Involutive (conj (d := d)) := conj_conj

/-- Conjugation is its own inverse. -/
@[simp] theorem conj_symm : (conj (d := d)).symm = conj :=
  RingEquiv.ext fun z => by
    rw [RingEquiv.symm_apply_eq, conj_conj]

/-- **Conjugation in coordinates**: `conj (x + yτ) = (x + dy) − yτ`, because
`τ̄ = d − τ`. -/
theorem conj_add_smul_tau (x y : ℤ) :
    conj ((x : QuadraticOrder d) + y • tau) =
      ((x + d * y : ℤ) : QuadraticOrder d) + (-y) • tau := by
  rw [map_add, map_intCast, map_zsmul, conj_tau, tauConj]
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- **The norm is `α·ᾱ`**: `(x + yτ)·conj (x + yτ) = N(x + yτ)`, the integer
`normForm d x y = x² + d·xy + ((d² − d)/4)·y²`. -/
theorem mul_conj_add_smul_tau (x y : ℤ) :
    ((x : QuadraticOrder d) + y • tau) * conj ((x : QuadraticOrder d) + y • tau) =
      ((normForm d x y : ℤ) : QuadraticOrder d) := by
  have h := normForm_eq_mul_conj (d := d) x y
  rw [map_add, map_intCast, map_zsmul, conj_tau]
  simpa only [zsmul_one] using h

end QuadraticOrder
