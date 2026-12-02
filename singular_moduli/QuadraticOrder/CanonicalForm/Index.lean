import QuadraticOrder.CanonicalForm.Membership
import QuadraticOrder.Defs.Counting
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The index of the canonical ideal (Lemma 3.2.4, part (ii))

**Thesis.** §3.2, Lemma 3.2.4: the ideal `(p^k, p^{m−k}(τ − A))` has norm
(= index) `p^m`.  The thesis asserts this for `p ∣ f` as part of the converse
direction; it holds for every `p` and every `d` (route R1 of `WORKPLAN.md`).

**Human-readable companion.** `proofs/lem-3-2-4.md`, Lemma B.

**This file states/proves:**

* `idealIndex_canonicalIdeal_eq_pow` — `[O_d : (p^k, p^{m−k}(τ − A))] = p^m`
  for `k ≤ m ≤ 2k` and `p^{2k−m} ∣ g(A)`; the frozen
  `idealIndex_canonicalIdeal` is its specialization

**Proof strategy.** Exactly Lemma B of the companion.  The additive map
`φ : O_d → ℤ/p^k × ℤ/p^{m−k}`, `x + y·τ ↦ (x + A·y, y)` (private
`coordReduction`) is surjective (`coordReduction_surjective`: the pair
`(u, v)` is the image of `(u − A·v) + v·τ`) and its kernel is the canonical
ideal (`toAddSubgroup_canonicalIdeal`: this is the membership criterion, Lemma
M).  The first isomorphism theorem then identifies the quotient with
`ℤ/p^k × ℤ/p^{m−k}`, of cardinality `p^k · p^{m−k} = p^m`.

**Divergence from thesis.** None in substance; the thesis does not spell the
index computation out.  The companion's determinant remark is the same
computation for the triangular basis.  The statement needs no hypothesis on
`p` at all — for `p = 0` both sides are computed with the `Nat.card`
convention — so, unlike `WORKPLAN.md`'s suggested
`idealIndex_canonicalIdeal_of_prime`, it carries no primality hypothesis.

**Status.** WP-C (C2) proved.  New general lemma; no frozen statement lives in
this file.
-/

namespace QuadraticOrder

variable {d : ℤ} {p k m : ℕ} {A : ℤ}

/-- The additive map `φ : O_d → ℤ/p^k × ℤ/p^{m−k}`, `x + y·τ ↦ (x + A·y, y)`,
of Lemma B.  Its kernel is the canonical ideal. -/
private noncomputable def coordReduction (d : ℤ) (p k m : ℕ) (A : ℤ) :
    QuadraticOrder d →+ ZMod (p ^ k) × ZMod (p ^ (m - k)) :=
  AddMonoidHom.mk'
    (fun z => (((coordEquiv z).1 + A * (coordEquiv z).2 : ℤ), ((coordEquiv z).2 : ℤ)))
    (fun z w => by
      -- Coordinates of a sum are sums of coordinates; `(x, y) ↦ (x + A·y, y)`
      -- is additive.
      simp only [map_add, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Int.cast_add,
        Int.cast_mul]
      ring_nf)

/-- The defining formula of `φ` in coordinates: `φ(x + y·τ) = (x + A·y, y)`. -/
private lemma coordReduction_add_smul_tau (x y : ℤ) :
    coordReduction d p k m A ((x : QuadraticOrder d) + y • tau) =
      (((x + A * y : ℤ) : ZMod (p ^ k)), ((y : ℤ) : ZMod (p ^ (m - k)))) := by
  simp only [coordReduction, AddMonoidHom.mk'_apply, coordEquiv_add_smul_tau]

/-- Lemma B, surjectivity: `(u, v)` is the image of `(u − A·v) + v·τ`. -/
private lemma coordReduction_surjective :
    Function.Surjective (coordReduction d p k m A) := by
  rintro ⟨u, v⟩
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective v
  refine ⟨((u - A * v : ℤ) : QuadraticOrder d) + v • tau, ?_⟩
  rw [coordReduction_add_smul_tau]
  simp only [sub_add_cancel]

/-- Lemma B, kernel: `φ(x + y·τ) = 0` iff `p^k ∣ x + A·y` and `p^{m−k} ∣ y`,
which is membership in the canonical ideal by Lemma M. -/
private lemma toAddSubgroup_canonicalIdeal (h1 : m ≤ 2 * k) (h2 : k ≤ m)
    (hA : CanonicalAdmissible d p k m A) :
    (canonicalIdeal d p k m A).toAddSubgroup = (coordReduction d p k m A).ker := by
  ext z
  obtain ⟨x, y, rfl⟩ := exists_eq_add_smul_tau z
  rw [Submodule.mem_toAddSubgroup, add_smul_tau_mem_canonicalIdeal_iff h1 h2 hA,
    AddMonoidHom.mem_ker, coordReduction_add_smul_tau, Prod.mk_eq_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow,
    Nat.cast_pow, and_comm]

/-- **Index of the canonical ideal** (Lemma 3.2.4 (ii); Lemma B of
`proofs/lem-3-2-4.md`): for `k ≤ m ≤ 2k` and `p^{2k−m} ∣ g(A)`, the ideal
`(p^k, p^{m−k}(τ − A))` has index `p^m` in `O_d`.  This holds for every `p`
(no primality is needed) and every `d`; the frozen `idealIndex_canonicalIdeal`
is the specialization to a prime dividing the conductor. -/
theorem idealIndex_canonicalIdeal_eq_pow (h1 : m ≤ 2 * k) (h2 : k ≤ m)
    (hA : CanonicalAdmissible d p k m A) :
    idealIndex (canonicalIdeal d p k m A) = p ^ m := by
  -- The quotient by the ideal is the quotient by its additive subgroup, which
  -- is `ker φ`; the first isomorphism theorem identifies it with the target.
  change Nat.card (QuadraticOrder d ⧸ (canonicalIdeal d p k m A).toAddSubgroup) = p ^ m
  rw [Nat.card_congr (AddSubgroup.quotientEquivOfEq
      (toAddSubgroup_canonicalIdeal h1 h2 hA)),
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
      (coordReduction d p k m A) coordReduction_surjective).toEquiv,
    Nat.card_prod, Nat.card_zmod, Nat.card_zmod, ← pow_add]
  -- `#(ℤ/p^k × ℤ/p^{m−k}) = p^k · p^{m−k} = p^m` since `k ≤ m`.
  congr 1
  omega

end QuadraticOrder
