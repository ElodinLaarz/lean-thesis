import QuadraticOrder.Prime.PolyMod

/-!
# Prime classification, part 2: the quotient ring isomorphism

**Thesis.** §3.2, the proof of Proposition 3.2.1 reasons about the quotient
`O/(p)` directly (in the thesis, via the presentation `ℤ/pᵏ[x]/g(x)` and
explicit index computations).

**This file proves the structural bridge:**

* `quadraticOrderModP_equiv_polyModQuot` — `O/(p) ≅ 𝔽ₚ[X]/(polyMod d p)`
* `quadraticOrderModP_equiv_X_sq_quot`   — in the ramified case (`p ∣ d`),
  `O/(p) ≅ 𝔽ₚ[X]/(X²)` (the dual numbers)

**Divergence from thesis.** This ring isomorphism is the central
reorganisation of the argument. The thesis manipulates `O/(p)` through the
concrete polynomial-quotient presentation and computes ideal indices by hand.
Here we instead transport *every* ideal-theoretic property of `(p) ⊆ O`
(maximality → inert, radicality → split, non-radicality → ramified) across this
single iso to the corresponding property of `(polyMod d p) ⊆ 𝔽ₚ[X]`, where the
field/PID structure of `𝔽ₚ[X]` does the work. The downstream files
(`Inert`, `Split`, `Ramified`) are thin wrappers over this transport. This is a
Lean-idiomatic route; the mathematical content matches Prop 3.2.1.
-/

open Polynomial

namespace QuadraticOrder

/-- The structural bridge: `QuadraticOrder d / (p)` is ring-equivalent to
`(ZMod p)[X] / (polyMod d p)`. -/
noncomputable def quadraticOrderModP_equiv_polyModQuot
    (d : ℤ) (p : ℕ) [Fact p.Prime] :
    (QuadraticOrder d ⧸ Ideal.span {(p : QuadraticOrder d)}) ≃+*
      ((ZMod p)[X] ⧸ Ideal.span {polyMod d p}) :=
  (Ideal.quotEquivOfEq (I := Ideal.span {(p : QuadraticOrder d)})
    (J := Ideal.map (AdjoinRoot.of (poly d)) (Ideal.span {(p : ℤ)}))
    (by rw [Ideal.map_span, Set.image_singleton]; simp)).trans <|
    (AdjoinRoot.quotEquivQuotMap (poly d) (Ideal.span {(p : ℤ)})).toRingEquiv.trans <|
      Ideal.quotientEquiv _ (Ideal.span {polyMod d p})
        (Polynomial.mapEquiv (Int.quotientSpanNatEquivZMod p)) <| by
          have h : (Polynomial.mapEquiv (Int.quotientSpanNatEquivZMod p))
              ((poly d).map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}))) = polyMod d p := by
            rw [Polynomial.mapEquiv_apply, Polynomial.map_map,
              Int.quotientSpanNatEquivZMod_comp_Quotient_mk]
            rfl
          rw [Ideal.map_span, Set.image_singleton]
          exact congrArg (fun q => Ideal.span {q}) h.symm

/-- **Ramified-case quotient isomorphism**: when `p ∣ d` (with `d ≡ 0 ∨ 1 (mod 4)`
and `p ≠ 2`), `QuadraticOrder d / (p) ≃+* (ZMod p)[X] / (X²)`. -/
noncomputable def quadraticOrderModP_equiv_X_sq_quot
    (d : ℤ) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1)
    (hpd : (p : ℤ) ∣ d) :
    (QuadraticOrder d ⧸ Ideal.span {(p : QuadraticOrder d)}) ≃+*
      ((ZMod p)[X] ⧸ Ideal.span {(X ^ 2 : (ZMod p)[X])}) :=
  (quadraticOrderModP_equiv_polyModQuot d p).trans <|
    Ideal.quotEquivOfEq <| by rw [polyMod_eq_X_sq_of_p_dvd_d hp2 hd hpd]

end QuadraticOrder
