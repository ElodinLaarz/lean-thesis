import QuadraticOrder.CanonicalForm.Count
import Mathlib.Data.Set.Card

/-!
# Roots of `g` modulo `N` through integer representatives

**Thesis.** Not stated — bookkeeping behind every root count of §3.1–§3.3: the
number `ρ(N)` of roots of `g(x) = x² − D·x + (D² − D)/4` in `ℤ/N` is read off
divisibility statements about the integers `g(a)`, and `g` satisfies three
polynomial identities.  Used by Proposition 3.1.1 (route R2 of `WORKPLAN.md`)
and by the transfer to the maximal order (route R4).

**Human-readable companion.** `proofs/prop-3-1-1.md`: the paragraph introducing
`ρ(N)` at the start of the proof ((R0), (R1), (R2)) and Step 0 ((I1), (I2),
(I3)).

**This file states/proves:**

* `eval_map_poly_eq_zero_iff_dvd_normEval` — a class of `ℤ/N` is a root of `g`
  iff `N` divides `g` of its standard representative
* `rootCountMod_eq_zero`, `rootCountMod_eq_one`, `rootCountMod_eq_two` — (R0),
  (R1), (R2): `ρ(N)` is `0`, `1`, `2` when the integer roots modulo `N` form
  no class, one class, two distinct classes
* `rootCountMod_pow_zero` — `ρ(p^0) = ρ(1) = 1`
* `emod_four_of_isFundamentalDiscriminant` — a fundamental discriminant is
  `≡ 0, 1 (mod 4)`
* `four_mul_normEval`, `normEval_eq_mul_add`, `normEval_add` — the identities
  (I1) `4·g(a) = (2a − D)² − D`, (I2) `g(x) = (x − a)(x − (D − a)) + g(a)`,
  (I3) `g(a + t) = g(a) + (2a − D)·t + t²`

**Proof strategy.** As in the companion.  A class `x` of `ℤ/N` is the class of
its standard representative `x̃` (`ZMod.intCast_zmod_cast`), and the class of
an integer `A` is a root iff `N ∣ g(A)` (`eval_map_poly_intCast_eq_zero_iff`);
two integers have the same class iff `N` divides their difference.  (R1) is
then "the root type is a singleton" and (R2) "the root set is a pair of
distinct classes".  The identities are `ring` computations; (I1) uses that the
constant term `(D² − D)/4` is an exact quotient for `D ≡ 0, 1 (mod 4)`.

**Divergence from thesis.** None; the thesis uses these facts silently.

**Status.** WP-E (E1) proved.  New general lemmas; no frozen statement lives
in this file.
-/

namespace QuadraticOrder

variable {D : ℤ} {N : ℕ}

/-! ### Counting roots modulo `N` through integer representatives -/

/-- A class `x` of `ℤ/N` is a root of the defining polynomial `g` reduced
modulo `N` exactly when `N` divides `g(x̃)`, where `x̃` is the standard
representative of `x`. -/
theorem eval_map_poly_eq_zero_iff_dvd_normEval (D : ℤ) (N : ℕ) (x : ZMod N) :
    ((poly D).map (Int.castRingHom (ZMod N))).eval x = 0 ↔
      (N : ℤ) ∣ normEval D (ZMod.cast x : ℤ) := by
  rw [normEval, ← eval_map_poly_intCast_eq_zero_iff, ZMod.intCast_zmod_cast]

/-- **(R0)** If no integer is a root of `g` modulo `N`, then `g` has no root in
`ℤ/N`. -/
theorem rootCountMod_eq_zero (h : ∀ a : ℤ, ¬ (N : ℤ) ∣ normEval D a) :
    rootCountMod D N = 0 := by
  haveI : IsEmpty {A : ZMod N //
      ((poly D).map (Int.castRingHom (ZMod N))).eval A = 0} :=
    ⟨fun x => h _ ((eval_map_poly_eq_zero_iff_dvd_normEval D N x.1).mp x.2)⟩
  exact Nat.card_of_isEmpty

/-- **(R1)** If the integer `a` is a root of `g` modulo `N` and every integer
root modulo `N` is congruent to `a`, then `g` has exactly one root in `ℤ/N`. -/
theorem rootCountMod_eq_one {a : ℤ} (ha : (N : ℤ) ∣ normEval D a)
    (h : ∀ x : ℤ, (N : ℤ) ∣ normEval D x → (N : ℤ) ∣ x - a) :
    rootCountMod D N = 1 := by
  rw [rootCountMod, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => Subtype.ext ?_⟩,
    ⟨⟨(a : ZMod N), (eval_map_poly_intCast_eq_zero_iff D N a).mpr ha⟩⟩⟩
  -- every root is the class of `a`
  have key : ∀ z : {A : ZMod N //
      ((poly D).map (Int.castRingHom (ZMod N))).eval A = 0}, (a : ZMod N) = z.1 := fun z => by
    rw [← ZMod.intCast_zmod_cast z.1, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact h _ ((eval_map_poly_eq_zero_iff_dvd_normEval D N z.1).mp z.2)
  rw [← key x, ← key y]

/-- **(R2)** If `a ≢ b (mod N)` and an integer is a root of `g` modulo `N`
exactly when it is congruent to `a` or to `b`, then `g` has exactly two roots
in `ℤ/N`. -/
theorem rootCountMod_eq_two {a b : ℤ} (hab : ¬ (N : ℤ) ∣ a - b)
    (h : ∀ x : ℤ, (N : ℤ) ∣ normEval D x ↔ (N : ℤ) ∣ x - a ∨ (N : ℤ) ∣ x - b) :
    rootCountMod D N = 2 := by
  -- the root set is the pair `{[a], [b]}` of distinct classes
  have hset : {A : ZMod N | ((poly D).map (Int.castRingHom (ZMod N))).eval A = 0} =
      {(a : ZMod N), (b : ZMod N)} := by
    ext x
    rw [Set.mem_setOf_eq, eval_map_poly_eq_zero_iff_dvd_normEval, h, Set.mem_insert_iff,
      Set.mem_singleton_iff, eq_comm (a := x), eq_comm (a := x)]
    nth_rewrite 3 [← ZMod.intCast_zmod_cast x]
    nth_rewrite 4 [← ZMod.intCast_zmod_cast x]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hne : (a : ZMod N) ≠ (b : ZMod N) := fun hEq =>
    hab ((ZMod.intCast_eq_intCast_iff_dvd_sub b a N).mp hEq.symm)
  rw [rootCountMod, ← Set.ncard_pair hne, ← hset]
  exact Nat.card_coe_set_eq _

/-- `ρ(p^0) = ρ(1) = 1`: the ring `ℤ/1` has a single element, and it is a root. -/
theorem rootCountMod_pow_zero (D : ℤ) (p : ℕ) : rootCountMod D (p ^ 0) = 1 :=
  rootCountMod_eq_one (a := 0) (by simp) (fun _ _ => by simp)

/-! ### Step 0: three identities for `g` -/

/-- A fundamental discriminant is `≡ 0` or `1` modulo `4`. -/
theorem emod_four_of_isFundamentalDiscriminant (hD : IsFundamentalDiscriminant D) :
    D % 4 = 0 ∨ D % 4 = 1 :=
  hD.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)

/-- **(I1), completing the square.** For `D ≡ 0, 1 (mod 4)` and every integer
`a`: `4·g(a) = (2a − D)² − D`. -/
theorem four_mul_normEval (hD : D % 4 = 0 ∨ D % 4 = 1) (a : ℤ) :
    4 * normEval D a = (2 * a - D) ^ 2 - D := by
  -- the constant term `(D² − D)/4` is an exact quotient
  have h4 : 4 * ((D ^ 2 - D) / 4) = D ^ 2 - D := Int.mul_ediv_cancel' (dvd_four_of_valid_disc hD)
  rw [normEval]
  linear_combination h4

/-- **(I2), factorization at an approximate root.** For all integers `a`, `x`:
`g(x) = (x − a)·(x − (D − a)) + g(a)`. -/
theorem normEval_eq_mul_add (D a x : ℤ) :
    normEval D x = (x - a) * (x - (D - a)) + normEval D a := by
  simp only [normEval]
  ring

/-- **(I3), Taylor expansion.** For all integers `a`, `t`:
`g(a + t) = g(a) + (2a − D)·t + t²`. -/
theorem normEval_add (D a t : ℤ) :
    normEval D (a + t) = normEval D a + (2 * a - D) * t + t ^ 2 := by
  simp only [normEval]
  ring

end QuadraticOrder
