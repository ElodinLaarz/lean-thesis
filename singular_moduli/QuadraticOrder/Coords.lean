import QuadraticOrder.Basic

/-!
# Coordinates on `O_d`: every element is `x + y·τ`, uniquely

**Thesis.** §1.2 and §3.2 use silently that `O_d = ℤ ⊕ ℤτ`: every element is
`x + y·τ` for a unique pair of integers, and products are computed with
`τ² = dτ − (d² − d)/4`.  Every lattice argument of Chapter 3 (the normal form
of Lemma 3.2.4 above all) is a computation in these coordinates.

**Human-readable companion.** `proofs/infra-units.md`, "Preliminaries:
Coordinates" (existence, uniqueness, the product formula `(0)`, divisibility by
an integer); the notation is fixed in `proofs/notation.md` (N3).

**This file states/proves:**

* `exists_eq_add_smul_tau` — every element is `x + y·τ`
* `add_smul_tau_inj` — the pair `(x, y)` is unique
* `add_smul_tau_eq_zero_iff` — `x + y·τ = 0` iff `x = y = 0`
* `add_smul_tau_mul` — the product formula `(0)`
* `intCast_dvd_add_smul_tau_iff` — an integer divides `x + y·τ` iff it divides
  both coordinates
* `coordEquiv` — the `ℤ`-linear isomorphism `O_d ≃ ℤ × ℤ`, `x + y·τ ↦ (x, y)`
* the `CharZero` instance (the integers embed in `O_d`)

**Proof strategy.** Existence and uniqueness are read off the power basis
`{1, τ}` of `Basic.lean`; the product formula is the defining relation
`tau_minimal_poly`; divisibility compares coordinates in `n·(a + bτ)`.
Nothing here needs `d` to be a discriminant: the statements hold in
`ℤ[x]/(x² − dx + ⌊(d² − d)/4⌋)` for every integer `d`.

**Status.** WP-A2 proved.  These lemmas were private to `Units.lean` (WP-A);
they are public here because WP-C, WP-D and WP-G all compute in coordinates.
-/

namespace QuadraticOrder

variable {d : ℤ}

/-! ### Existence and uniqueness, in power-basis form

The two private lemmas below are stated with `a • 1` rather than the cast
`(a : O_d)` because that is the shape the power basis produces.  The public
statements that follow use the cast. -/

private lemma exists_coords (z : QuadraticOrder d) :
    ∃ a b : ℤ, z = a • (1 : QuadraticOrder d) + b • tau := by
  -- The power basis says that every element is represented by a polynomial
  -- of degree below two.
  obtain ⟨f, hf, rfl⟩ := (basis (d := d)).exists_eq_aeval z
  have hf' : f.natDegree ≤ 1 := by
    rw [basis_dim] at hf
    omega
  refine ⟨f.coeff 0, f.coeff 1, ?_⟩
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hf']
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  simp only [if_neg (by omega : (0 : ℕ) ≠ 1),
    if_neg (by omega : (1 : ℕ) ≠ 0), if_pos trivial,
    show (basis (d := d)).gen = tau from rfl]
  simp only [algebraMap_int_eq, zsmul_eq_mul, zero_add, add_zero]
  have hcast (z : ℤ) :
      (Int.castRingHom (QuadraticOrder d)) z = (z : QuadraticOrder d) := rfl
  rw [hcast, hcast]
  ring

private lemma coords_eq {a b c e : ℤ}
    (h : a • (1 : QuadraticOrder d) + b • tau = c • 1 + e • tau) :
    a = c ∧ b = e := by
  -- Rewrite both sides in the actual power basis before applying its
  -- coordinate map.  The coefficients at indices zero and one are unique.
  have h' :
      a • (basis (d := d)).basis ⟨0, by simp⟩ +
          b • (basis (d := d)).basis ⟨1, by simp⟩ =
        c • (basis (d := d)).basis ⟨0, by simp⟩ +
          e • (basis (d := d)).basis ⟨1, by simp⟩ := by
    simpa [PowerBasis.coe_basis] using h
  constructor
  · have hzero := congrArg
      (fun x => ((basis (d := d)).basis.repr x) ⟨0, by simp⟩) h'
    simp only [map_add, LinearEquiv.map_smul] at hzero
    rw [(basis (d := d)).basis.repr_self,
      (basis (d := d)).basis.repr_self] at hzero
    simpa using hzero
  · have hone := congrArg
      (fun x => ((basis (d := d)).basis.repr x) ⟨1, by simp⟩) h'
    simp only [map_add, LinearEquiv.map_smul] at hone
    rw [(basis (d := d)).basis.repr_self,
      (basis (d := d)).basis.repr_self] at hone
    simpa using hone

/-! ### The public coordinate interface -/

/-- **Existence of coordinates.**  Every element of `O_d` is `x + y·τ` for some
integers `x, y`. -/
theorem exists_eq_add_smul_tau (z : QuadraticOrder d) :
    ∃ x y : ℤ, z = (x : QuadraticOrder d) + y • tau := by
  obtain ⟨a, b, h⟩ := exists_coords z
  exact ⟨a, b, by rw [h, zsmul_one]⟩

/-- **Uniqueness of coordinates.**  `x + y·τ = x' + y'·τ` exactly when `x = x'`
and `y = y'`: the elements `1, τ` are `ℤ`-linearly independent. -/
theorem add_smul_tau_inj {x y x' y' : ℤ} :
    (x : QuadraticOrder d) + y • tau = (x' : QuadraticOrder d) + y' • tau ↔
      x = x' ∧ y = y' := by
  constructor
  · intro h
    refine coords_eq (d := d) ?_
    rw [zsmul_one, zsmul_one]
    exact h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `x + y·τ = 0` exactly when both coordinates vanish. -/
theorem add_smul_tau_eq_zero_iff {x y : ℤ} :
    (x : QuadraticOrder d) + y • tau = 0 ↔ x = 0 ∧ y = 0 := by
  have h := add_smul_tau_inj (d := d) (x := x) (y := y) (x' := 0) (y' := 0)
  simpa using h

/-- **The product formula** (`proofs/infra-units.md`, formula (0)): with
`q = (d² − d)/4`,
`(x + yτ)(x' + y'τ) = (xx' − q·yy') + (xy' + yx' + d·yy')τ`. -/
theorem add_smul_tau_mul (x y x' y' : ℤ) :
    ((x : QuadraticOrder d) + y • tau) * ((x' : QuadraticOrder d) + y' • tau) =
      ((x * x' - (d ^ 2 - d) / 4 * (y * y') : ℤ) : QuadraticOrder d) +
        (x * y' + y * x' + d * y * y') • tau := by
  -- Reduce the product with the defining relation `τ² − dτ + q = 0`.
  have htau := tau_minimal_poly (d := d)
  simp only [zsmul_eq_mul] at htau ⊢
  push_cast at htau ⊢
  linear_combination ((y : QuadraticOrder d) * y') * htau

/-- An integer `n` divides `x + y·τ` in `O_d` exactly when it divides both
coordinates: compare coordinates in `n·(a + bτ) = na + nb·τ`. -/
theorem intCast_dvd_add_smul_tau_iff (n x y : ℤ) :
    (n : QuadraticOrder d) ∣ (x : QuadraticOrder d) + y • tau ↔ n ∣ x ∧ n ∣ y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨a, b, rfl⟩ := exists_eq_add_smul_tau z
    have h : (x : QuadraticOrder d) + y • tau =
        ((n * a : ℤ) : QuadraticOrder d) + (n * b) • tau := by
      rw [hz]
      simp only [zsmul_eq_mul]
      push_cast
      ring
    obtain ⟨hx, hy⟩ := add_smul_tau_inj.mp h
    exact ⟨⟨a, hx⟩, ⟨b, hy⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    refine ⟨(a : QuadraticOrder d) + b • tau, ?_⟩
    simp only [zsmul_eq_mul]
    push_cast
    ring

/-- The integers embed in `O_d`: the order has characteristic zero. -/
instance : CharZero (QuadraticOrder d) where
  cast_injective m n h := by
    have h' : ((m : ℤ) : QuadraticOrder d) + (0 : ℤ) • tau =
        ((n : ℤ) : QuadraticOrder d) + (0 : ℤ) • tau := by
      simpa using h
    exact_mod_cast (add_smul_tau_inj.mp h').1

/-! ### The coordinate isomorphism -/

/-- The `ℤ`-linear map `(x, y) ↦ x + y·τ`, whose bijectivity is the content of
`exists_eq_add_smul_tau` and `add_smul_tau_inj`. -/
private noncomputable def ofCoords : ℤ × ℤ →ₗ[ℤ] QuadraticOrder d :=
  (LinearMap.fst ℤ ℤ ℤ).smulRight (1 : QuadraticOrder d) +
    (LinearMap.snd ℤ ℤ ℤ).smulRight (tau (d := d))

private lemma ofCoords_apply (v : ℤ × ℤ) :
    ofCoords (d := d) v = (v.1 : QuadraticOrder d) + v.2 • tau := by
  simp [ofCoords]

private lemma ofCoords_bijective : Function.Bijective (ofCoords (d := d)) := by
  constructor
  · intro v w h
    rw [ofCoords_apply, ofCoords_apply] at h
    exact Prod.ext (add_smul_tau_inj.mp h).1 (add_smul_tau_inj.mp h).2
  · intro z
    obtain ⟨x, y, rfl⟩ := exists_eq_add_smul_tau z
    exact ⟨(x, y), ofCoords_apply _⟩

/-- **The coordinate isomorphism** `O_d ≃ ℤ × ℤ`, sending `x + y·τ` to `(x, y)`.
It is `ℤ`-linear; multiplication is described by `add_smul_tau_mul`. -/
noncomputable def coordEquiv : QuadraticOrder d ≃ₗ[ℤ] ℤ × ℤ :=
  (LinearEquiv.ofBijective ofCoords ofCoords_bijective).symm

/-- The inverse of the coordinate isomorphism is `(x, y) ↦ x + y·τ`. -/
@[simp] theorem coordEquiv_symm_apply (v : ℤ × ℤ) :
    (coordEquiv (d := d)).symm v = (v.1 : QuadraticOrder d) + v.2 • tau := by
  rw [coordEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply, ofCoords_apply]

/-- The coordinates of `x + y·τ` are `(x, y)`. -/
@[simp] theorem coordEquiv_add_smul_tau (x y : ℤ) :
    coordEquiv ((x : QuadraticOrder d) + y • tau) = (x, y) := by
  rw [← LinearEquiv.eq_symm_apply, coordEquiv_symm_apply]

end QuadraticOrder
