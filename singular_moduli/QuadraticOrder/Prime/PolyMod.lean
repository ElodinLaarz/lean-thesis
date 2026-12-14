import QuadraticOrder.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Prime classification, part 1: the reduced polynomial `polyMod d p`

**Thesis.** §3.2, Proposition 3.2.1 and Remark 3.2.3 — the splitting behaviour
of a rational prime `p` in `O_d` is governed by the factorisation of the
defining polynomial mod `p`, i.e. by the Kronecker/Legendre symbol `(d/p)`.

**This file is the polynomial-level scaffolding** for that classification:
reduction of `poly d` mod `p`, its degree/coefficients, the discriminant
identity `disc = d (mod p)`, and the bridge from *roots of `polyMod`* to the
*Legendre symbol*:

* `polyMod`, `polyMod_eq`, `polyMod_monic`, `polyMod_natDegree`, `polyMod_coeff_*`
* `polyMod_discrim_eq` — `disc(polyMod) = d` in `ZMod p` (needs `d ≡ 0,1 mod 4`)
* `polyMod_exists_root_iff_isSquare_d` / `…_legendreSym_ne_neg_one`
* `polyMod_no_root_iff_legendreSym_eq_neg_one`  (inert criterion)
* `legendreSym_eq_zero_iff_dvd`                  (ramified criterion)
* `polyMod_splits_iff_legendreSym_ne_neg_one`
* `polyMod_eq_X_sq_of_p_dvd_d`                   (ramified: `polyMod = X²`)
* `polyMod_exists_two_distinct_roots_of_legendreSym_eq_one` (split)
* `polyMod_irreducible_iff_legendreSym_eq_neg_one`         (inert)

The *ideal-level* consequences are split across `QuotientIso.lean` (the ring
iso), `Inert.lean`, `Split.lean`, and `Ramified.lean`.

**Note.** This file also carries the shared Mathlib import block for the whole
`Prime/` directory; the other `Prime/*` files import this one and inherit it.
-/

open Polynomial

namespace QuadraticOrder

variable (d : ℤ) (p : ℕ)

/-- Reduction of the defining polynomial `poly d` modulo `p` in `(ZMod p)[X]`. -/
noncomputable def polyMod : (ZMod p)[X] :=
  (poly d).map (Int.castRingHom (ZMod p))

/-- Explicit form: `polyMod d p = X² - d·X + ((d² - d)/4)` over `ZMod p`. -/
lemma polyMod_eq :
    polyMod d p = X ^ 2 - C (d : ZMod p) * X + C (((d ^ 2 - d) / 4 : ℤ) : ZMod p) := by
  unfold polyMod poly
  simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X]

/-- The mod-`p` reduction is monic. -/
lemma polyMod_monic : (polyMod d p).Monic :=
  (poly_monic d).map _

variable {d p}

/-- The mod-`p` reduction has degree 2 when `p` is prime. -/
lemma polyMod_natDegree [Fact p.Prime] : (polyMod d p).natDegree = 2 := by
  rw [polyMod, (poly_monic d).natDegree_map]
  exact poly_natDegree d

/-- Coefficient of `X²` in `polyMod d p` is `1`. -/
@[simp] lemma polyMod_coeff_two : (polyMod d p).coeff 2 = 1 := by
  rw [polyMod, Polynomial.coeff_map, poly]
  simp [Polynomial.coeff_X_pow, Mathlib.Tactic.ComputeDegree.coeff_intCast_ite]

/-- Coefficient of `X` in `polyMod d p` is `-d (mod p)`. -/
@[simp] lemma polyMod_coeff_one : (polyMod d p).coeff 1 = -(d : ZMod p) := by
  rw [polyMod, Polynomial.coeff_map, poly]
  simp [Polynomial.coeff_X_pow, Mathlib.Tactic.ComputeDegree.coeff_intCast_ite]

/-- Constant coefficient of `polyMod d p` is `(d² - d)/4 (mod p)`. -/
@[simp] lemma polyMod_coeff_zero :
    (polyMod d p).coeff 0 = (((d ^ 2 - d) / 4 : ℤ) : ZMod p) := by
  rw [polyMod, Polynomial.coeff_map, poly]
  simp [Polynomial.coeff_X_pow, Mathlib.Tactic.ComputeDegree.coeff_intCast_ite]

private lemma four_mul_q_zmod (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (4 : ZMod p) * (((d ^ 2 - d) / 4 : ℤ) : ZMod p) = (d : ZMod p) ^ 2 - (d : ZMod p) := by
  have h := congrArg (Int.cast (R := ZMod p)) (Int.mul_ediv_cancel' (dvd_four_of_valid_disc hd))
  push_cast at h
  exact h

/-- Discriminant identity: when `d ≡ 0 ∨ 1 (mod 4)`, `disc(polyMod d p) = d` in `ZMod p`. -/
lemma polyMod_discrim_eq (hd : d % 4 = 0 ∨ d % 4 = 1) :
    discrim (1 : ZMod p) (-(d : ZMod p)) (((d ^ 2 - d) / 4 : ℤ) : ZMod p) = (d : ZMod p) := by
  unfold discrim
  linear_combination -four_mul_q_zmod (p := p) hd

/-- Closed-form evaluation of `polyMod d p` at `x ∈ ZMod p`. -/
lemma polyMod_eval (x : ZMod p) :
    (polyMod d p).eval x = x ^ 2 - (d : ZMod p) * x + (((d ^ 2 - d) / 4 : ℤ) : ZMod p) := by
  rw [polyMod_eq]
  simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]

private lemma two_ne_zero_zmod [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hp2 (le_antisymm (Nat.le_of_dvd (by decide) h) (Fact.out (p := p.Prime)).two_le)

private lemma polyMod_eval_eq_zero_iff [Fact p.Prime] (hp2 : p ≠ 2)
    (hd : d % 4 = 0 ∨ d % 4 = 1) (x : ZMod p) :
    (polyMod d p).eval x = 0 ↔ (2 * x - (d : ZMod p)) ^ 2 = (d : ZMod p) := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero (two_ne_zero_zmod hp2) (two_ne_zero_zmod hp2)
  have heq : 4 * (polyMod d p).eval x = (2 * x - (d : ZMod p)) ^ 2 - (d : ZMod p) := by
    rw [polyMod_eval]
    linear_combination four_mul_q_zmod (p := p) hd
  rw [← mul_eq_zero_iff_left h4, heq, sub_eq_zero]

/-- For odd prime `p` and `d ≡ 0 ∨ 1 (mod 4)`, `polyMod d p` has a root iff `d` is a square. -/
theorem polyMod_exists_root_iff_isSquare_d
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (∃ x : ZMod p, (polyMod d p).eval x = 0) ↔ IsSquare (d : ZMod p) := by
  simp_rw [polyMod_eval_eq_zero_iff hp2 hd]
  refine ⟨fun ⟨x, hx⟩ => ⟨2 * x - d, by linear_combination -hx⟩, fun ⟨s, hs⟩ => ?_⟩
  refine ⟨(s + d) / 2, ?_⟩
  rw [mul_div_cancel₀ _ (two_ne_zero_zmod hp2)]
  linear_combination -hs

/-- `polyMod d p` has a root in `ZMod p` iff `(d/p) ≠ -1`. -/
theorem polyMod_exists_root_iff_legendreSym_ne_neg_one
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (∃ x : ZMod p, (polyMod d p).eval x = 0) ↔ legendreSym p d ≠ -1 := by
  rw [polyMod_exists_root_iff_isSquare_d hp2 hd, Ne, legendreSym.eq_neg_one_iff, not_not]

/-- `polyMod d p` has no root in `ZMod p` iff `(d/p) = -1` — the inert case. -/
theorem polyMod_no_root_iff_legendreSym_eq_neg_one
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (¬ ∃ x : ZMod p, (polyMod d p).eval x = 0) ↔ legendreSym p d = -1 := by
  rw [polyMod_exists_root_iff_legendreSym_ne_neg_one hp2 hd, not_not]

/-- The ramified case: `(d/p) = 0 ↔ p ∣ d`. -/
theorem legendreSym_eq_zero_iff_dvd [Fact p.Prime] :
    legendreSym p d = 0 ↔ (p : ℤ) ∣ d := by
  rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- A monic quadratic in `(ZMod p)[X]` splits iff it has a root. -/
theorem polyMod_splits_iff_exists_root [Fact p.Prime] :
    (polyMod d p).Splits ↔ ∃ x : ZMod p, (polyMod d p).eval x = 0 := by
  refine ⟨fun hs => hs.exists_eval_eq_zero ?_,
    fun ⟨x, hx⟩ => Polynomial.Splits.of_natDegree_eq_two polyMod_natDegree hx⟩
  rw [Polynomial.degree_eq_natDegree (polyMod_monic d p).ne_zero, polyMod_natDegree]
  decide

/-- `polyMod d p` splits in `(ZMod p)[X]` iff `(d/p) ≠ -1`. -/
theorem polyMod_splits_iff_legendreSym_ne_neg_one
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (polyMod d p).Splits ↔ legendreSym p d ≠ -1 := by
  rw [polyMod_splits_iff_exists_root, polyMod_exists_root_iff_legendreSym_ne_neg_one hp2 hd]

/-- Ramified polynomial reduction: `p ∣ d` implies `polyMod d p = X ^ 2`. -/
theorem polyMod_eq_X_sq_of_p_dvd_d
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) (hpd : (p : ℤ) ∣ d) :
    polyMod d p = X ^ 2 := by
  have hd0 : (d : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hpd
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero (two_ne_zero_zmod hp2) (two_ne_zero_zmod hp2)
  have hq0 : (((d ^ 2 - d) / 4 : ℤ) : ZMod p) = 0 := by
    have h4q : (4 : ZMod p) * (((d ^ 2 - d) / 4 : ℤ) : ZMod p) = 0 := by
      rw [four_mul_q_zmod (p := p) hd, hd0]; ring
    exact (mul_eq_zero.mp h4q).resolve_left h4
  rw [polyMod_eq, hd0, hq0]
  simp

/-- Split polynomial reduction: `(d/p) = 1` gives two distinct roots in `ZMod p`. -/
theorem polyMod_exists_two_distinct_roots_of_legendreSym_eq_one
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1)
    (h_split : legendreSym p d = 1) :
    ∃ r s : ZMod p, r ≠ s ∧ (polyMod d p).eval r = 0 ∧ (polyMod d p).eval s = 0 := by
  have hd0 : (d : ZMod p) ≠ 0 := fun h => by
    rw [(legendreSym.eq_zero_iff p d).mpr h] at h_split; exact absurd h_split (by decide)
  obtain ⟨t, ht⟩ := (legendreSym.eq_one_iff p hd0).mp h_split
  have ht0 : t ≠ 0 := fun h => hd0 (by rw [ht, h, mul_zero])
  have h2 := two_ne_zero_zmod hp2
  refine ⟨((d : ZMod p) + t) / 2, ((d : ZMod p) - t) / 2, fun hrs => ht0 ?_, ?_, ?_⟩
  · have hmul : 2 * (((d : ZMod p) + t) / 2) = 2 * (((d : ZMod p) - t) / 2) := congrArg (2 * ·) hrs
    rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2] at hmul
    exact (mul_eq_zero.mp (show (2 : ZMod p) * t = 0 by linear_combination hmul)).resolve_left h2
  · rw [polyMod_eval_eq_zero_iff hp2 hd, mul_div_cancel₀ _ h2]
    linear_combination -ht
  · rw [polyMod_eval_eq_zero_iff hp2 hd, mul_div_cancel₀ _ h2]
    linear_combination -ht

/-- `polyMod d p` is irreducible in `(ZMod p)[X]` iff `(d/p) = -1`. -/
theorem polyMod_irreducible_iff_legendreSym_eq_neg_one
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) :
    Irreducible (polyMod d p) ↔ legendreSym p d = -1 := by
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three (polyMod_monic d p)
    (by rw [polyMod_natDegree]) (by rw [polyMod_natDegree]; decide),
    Multiset.eq_zero_iff_forall_notMem]
  simp_rw [Polynomial.mem_roots (polyMod_monic d p).ne_zero, Polynomial.IsRoot.def, ← not_exists]
  exact polyMod_no_root_iff_legendreSym_eq_neg_one hp2 hd

end QuadraticOrder
