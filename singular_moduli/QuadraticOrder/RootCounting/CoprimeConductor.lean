import QuadraticOrder.RootCounting.IntegerRoots

/-!
# Root counts away from the conductor: the root bijection (glue, H3)

**Thesis.** Not stated — infrastructure for the transfer of ideal counts from
the order `O_d`, `d = D·f²`, to the maximal order `O_D` at norms prime to the
conductor `f` (the completion of §3.1; `WORKPLAN.md`, route R4).

**Human-readable companion.** `proofs/infra-glue.md`, Part 2 (Lemmas 2.1
and 2.2).

**This file states/proves:**

* `emod_four_mul_sq` — if `D ≡ 0, 1 (mod 4)` then `D·f² ≡ 0, 1 (mod 4)`
* `normEval_mul_sq_conductor` — Lemma 2.1, the substitution `x = f·y + c₀`:
  `g_d(f·y + c₀) = f²·g_D(y)` for `d = D·f²` and `c₀ = D·f(f − 1)/2`
* `rootCountMod_eq_of_coprime_conductor` — Lemma 2.2, the root bijection: for
  `gcd(N, f) = 1` the polynomials `g_d` and `g_D` have the same number of
  roots modulo `N`

**Proof strategy.** As in the companion.  Lemma 2.1 is completing the square
(`four_mul_normEval`) for `d` and for `D`, together with
`2(f·y + c₀) − d = f·(2y − D)`.  For Lemma 2.2 the affine map
`φ(y) = f·y + c₀` is a permutation of `ℤ/N` because `f` is a unit modulo `N`
(`ZMod.unitOfCoprime`); a class `y` is a root of `g_D` exactly when `φ(y)` is a
root of `g_d`, by Lemma 2.1 applied to the standard representative of `y` and
`gcd(N, f²) = 1`; so `φ` restricts to an equivalence of the two root sets
(`Equiv.subtypeEquiv`).

**Divergence from thesis.** None (the result is beyond the thesis).  The
companion's earlier route — the extension–contraction correspondence between
ideals of `O_d` and `O_D` — is not formalized (companion, Remark 8).  The
hypothesis `D ≡ 0, 1 (mod 4)` cannot be dropped: the constant term of `poly d`
is a floor, and e.g. `rootCountMod 18 5 = 1` while `rootCountMod 2 5 = 2`
(`D = 2`, `f = 3`).

**Status.** WP-H (H3) proved.  New general lemmas; no frozen statement lives in
this file.
-/

namespace QuadraticOrder

variable {d D : ℤ}

/-- If `D ≡ 0, 1 (mod 4)`, then `D·f² ≡ 0, 1 (mod 4)` for every integer `f`:
discriminants are stable under multiplication by squares. -/
theorem emod_four_mul_sq (hD : D % 4 = 0 ∨ D % 4 = 1) (f : ℤ) :
    D * f ^ 2 % 4 = 0 ∨ D * f ^ 2 % 4 = 1 := by
  -- a square is `≡ 0` or `1 (mod 4)`: split on the parity of `f`
  obtain ⟨g, rfl | rfl⟩ := Int.even_or_odd' f
  · have h : D * (2 * g) ^ 2 = 4 * (D * g ^ 2) := by ring
    omega
  · have h : D * (2 * g + 1) ^ 2 = D + 4 * (D * (g ^ 2 + g)) := by ring
    omega

/-- **Lemma 2.1 (the substitution `x = f·y + c₀`).** Let `D ≡ 0, 1 (mod 4)`,
`d = D·f²` and `c₀ = D·f(f − 1)/2`.  Then `g_d(f·y + c₀) = f²·g_D(y)` for every
integer `y`.  (Conceptually: `τ_d = f·τ_D + c₀`, and the norm is
multiplicative.) -/
theorem normEval_mul_sq_conductor (hD : D % 4 = 0 ∨ D % 4 = 1) (f y : ℤ) :
    normEval (D * f ^ 2) (f * y + D * (f * (f - 1) / 2)) = f ^ 2 * normEval D y := by
  -- `f(f − 1) = 2e`, so `c₀ = D·e`
  obtain ⟨e, he⟩ := (Int.even_mul_pred_self f).two_dvd
  rw [he, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  -- completing the square for `d = D·f²` and for `D`
  have h1 := four_mul_normEval (emod_four_mul_sq hD f) (f * y + D * e)
  have h2 := four_mul_normEval hD y
  -- `2(f·y + c₀) − d = f·(2y − D)`
  have h3 : 2 * (f * y + D * e) - D * f ^ 2 = f * (2 * y - D) := by
    linear_combination (-D) * he
  rw [h3] at h1
  -- `4·g_d(f·y + c₀) = f²(2y − D)² − D·f² = 4·f²·g_D(y)`; cancel `4`
  refine mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) ?_
  linear_combination h1 - f ^ 2 * h2

/-- **Lemma 2.2 (the root bijection).** Let `d = D·f²` with `D ≡ 0, 1 (mod 4)`
and let `N` be coprime to `f`.  Then `y ↦ f·y + c₀` is a bijection of `ℤ/N`
carrying the roots of `g_D` onto the roots of `g_d`; in particular the two
polynomials have the same number of roots modulo `N`. -/
theorem rootCountMod_eq_of_coprime_conductor {f : ℕ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hdf : d = D * (f : ℤ) ^ 2) {N : ℕ} (hcop : N.Coprime f) :
    rootCountMod d N = rootCountMod D N := by
  subst hdf
  -- the affine permutation `φ(y) = f·y + c₀` of `ℤ/N`; `f` is a unit modulo `N`
  let φ : ZMod N ≃ ZMod N := (Units.mulLeft (ZMod.unitOfCoprime f hcop.symm)).trans
    (Equiv.addRight ((D * ((f : ℤ) * (f - 1) / 2) : ℤ) : ZMod N))
  -- `φ(y)` is the class of the integer `f·ỹ + c₀`, `ỹ` the standard representative of `y`
  have hφ : ∀ y : ZMod N,
      φ y = ((f * (ZMod.cast y : ℤ) + D * ((f : ℤ) * (f - 1) / 2) : ℤ) : ZMod N) := fun y => by
    rw [Int.cast_add, Int.cast_mul, ZMod.intCast_zmod_cast, Int.cast_natCast]
    simp [φ, ZMod.coe_unitOfCoprime]
  -- `φ` matches the two root sets: `y` is a root of `g_D` iff `φ(y)` is a root of `g_d`
  unfold rootCountMod
  refine (Nat.card_congr (φ.subtypeEquiv fun y => ?_)).symm
  rw [hφ, eval_map_poly_eq_zero_iff_dvd_normEval, eval_map_poly_intCast_eq_zero_iff]
  change (N : ℤ) ∣ normEval D (ZMod.cast y : ℤ) ↔ (N : ℤ) ∣ normEval (D * (f : ℤ) ^ 2)
    (f * (ZMod.cast y : ℤ) + D * ((f : ℤ) * (f - 1) / 2))
  -- Lemma 2.1, and `gcd(N, f²) = 1`
  rw [normEval_mul_sq_conductor hD]
  have hcop' : IsCoprime (N : ℤ) ((f : ℤ) ^ 2) := (Nat.isCoprime_iff_coprime.mpr hcop).pow_right
  exact ⟨fun h => Dvd.dvd.mul_left h _, fun h => hcop'.dvd_of_dvd_mul_left h⟩

end QuadraticOrder
