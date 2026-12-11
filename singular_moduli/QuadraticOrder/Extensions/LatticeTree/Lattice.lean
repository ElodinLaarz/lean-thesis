import QuadraticOrder.Extensions.LatticeTree.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The lattice of a vertex of the lattice tree

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
The sublattice of `ℤ_p²` that a vertex of the lattice tree stands for; the dictionary
between the tree and `2 × 2` matrices over `ℤ_p` is written through it.

**Human-readable companion.** `proofs/infra-lattice-tree.md`: the definition of `L(v)`
and statement (3).

**This file defines** (in the namespace `QuadraticOrder`):

* `LatticeVertex.lattice v : Submodule ℤ_[p] (Fin 2 → ℤ_[p])` — for `fin n a` the pairs
  `(x, y)` with `x ≡ a y mod p^n`, for `inf n b` those with `y ≡ p b x mod p^(n+1)`

**and proves:**

* `natCast_mul_eq_zero_of_zmodPowReduce_eq_zero`, `natCast_mul_eq_of_zmodPowReduce_eq`,
  `zmodPowReduce_cast`, `natCast_mul_cast_zmodPowReduce` — fact (R): multiplication by `p`
  on `ℤ/p^(n+1)` factors through the reduction to `ℤ/p^n`
* `zmodPowReduce_toZModPow`, `toZModPow_eq_zero_iff_dvd` — the reductions of `ℤ_p` are
  compatible, and their kernels are the multiples of `p^n`
* `LatticeVertex.mem_lattice_fin`, `LatticeVertex.mem_lattice_inf` — membership, as an
  equation in `ZMod (p ^ n)`; `LatticeVertex.mem_lattice_fin_iff_dvd`,
  `LatticeVertex.mem_lattice_inf_iff_dvd` — the same as a divisibility in `ℤ_[p]`
* `LatticeVertex.lattice_root` — the lattice of the root is `ℤ_p²`
* `LatticeVertex.lattice_le_lattice_parent`,
  `LatticeVertex.smul_mem_lattice_of_mem_lattice_parent` — (3):
  `p L(parent v) ⊆ L(v) ⊆ L(parent v)`
* `LatticeVertex.pow_level_smul_mem_lattice`, `LatticeVertex.vec_mem_lattice_fin`,
  `LatticeVertex.vec_mem_lattice_inf` — `p^n ℤ_p² ⊆ L(v)` for `v` of level `n`;
  `(a, 1) ∈ L(fin n a)` and `(1, p b) ∈ L(inf n b)`

**Proof strategy.** As in the companion.  Every congruence is an equation in `ZMod (p ^ n)`
between images under `PadicInt.toZModPow n`; passing from level `n + 1` to level `n` is
applying `zmodPowReduce p n`, and passing from level `n` to level `n + 1` after
multiplication by `p` is fact (R).

**Divergence from thesis.** Not in the thesis.  The pair `(x, y)` is a vector
`z : Fin 2 → ℤ_[p]` with `x = z 0`, `y = z 1`, so that a matrix acts by `Matrix.mulVec`.
In the lattice of `inf n b` the class `b` is lifted to `ZMod (p ^ (n + 1))` by
`ZMod.cast`; by (R) the lattice does not depend on the lift.  That `ℤ_p² / L(v)` is
cyclic of order `p^level`, and that `v ↦ L(v)` is injective, is not proved here.

**Status.** WP-N (N5) proved.
-/

namespace QuadraticOrder

open LatticeVertex

variable {p : ℕ}

/-! ### Fact (R): multiplication by `p` and the reduction -/

/-- **Fact (R) of `proofs/infra-lattice-tree.md`.**  If `z ∈ ℤ/p^(n+1)` reduces to `0`
modulo `p^n`, then `p z = 0`. -/
theorem natCast_mul_eq_zero_of_zmodPowReduce_eq_zero [NeZero p] {n : ℕ}
    {z : ZMod (p ^ (n + 1))} (hz : zmodPowReduce p n z = 0) :
    (p : ZMod (p ^ (n + 1))) * z = 0 := by
  -- `z` is the class of an integer `k`; `p^n ∣ k` gives `p^(n+1) ∣ p k`
  have hk : ((z.val : ℕ) : ZMod (p ^ (n + 1))) = z := ZMod.natCast_zmod_val z
  rw [← hk, map_natCast, ZMod.natCast_eq_zero_iff] at hz
  rw [← hk, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact (dvd_of_eq (pow_succ' p n)).trans (Nat.mul_dvd_mul_left p hz)

/-- **Fact (R) of `proofs/infra-lattice-tree.md`.**  If `z, z' ∈ ℤ/p^(n+1)` have the same
reduction modulo `p^n`, then `p z = p z'`. -/
theorem natCast_mul_eq_of_zmodPowReduce_eq [NeZero p] {n : ℕ} {z z' : ZMod (p ^ (n + 1))}
    (h : zmodPowReduce p n z = zmodPowReduce p n z') :
    (p : ZMod (p ^ (n + 1))) * z = p * z' := by
  rw [← sub_eq_zero, ← mul_sub]
  exact natCast_mul_eq_zero_of_zmodPowReduce_eq_zero (by rw [map_sub, h, sub_self])

/-- The lift `ZMod.cast : ℤ/p^n → ℤ/p^(n+1)` is a section of the reduction. -/
theorem zmodPowReduce_cast [NeZero p] (n : ℕ) (b : ZMod (p ^ n)) :
    zmodPowReduce p n (b.cast : ZMod (p ^ (n + 1))) = b := by
  rw [← ZMod.natCast_val, map_natCast, ZMod.natCast_zmod_val]

/-- **Fact (R) of `proofs/infra-lattice-tree.md`**, as it is used: for `c ∈ ℤ/p^(n+1)`,
`p` times the lift of the reduction of `c` is `p c`. -/
theorem natCast_mul_cast_zmodPowReduce [NeZero p] (n : ℕ) (c : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * ((zmodPowReduce p n c).cast : ZMod (p ^ (n + 1))) = p * c :=
  natCast_mul_eq_of_zmodPowReduce_eq (zmodPowReduce_cast n _)

/-- The reductions `ℤ_p → ℤ/p^n` are compatible with `ℤ/p^(n+1) → ℤ/p^n`. -/
theorem zmodPowReduce_toZModPow [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) :
    zmodPowReduce p n (PadicInt.toZModPow (n + 1) x) = PadicInt.toZModPow n x :=
  DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n + 1) n.le_succ) x

/-- An element of `ℤ_p` reduces to `0` modulo `p^n` exactly when `p^n` divides it. -/
theorem toZModPow_eq_zero_iff_dvd [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow n x = 0 ↔ (p : ℤ_[p]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

namespace LatticeVertex

variable [Fact p.Prime]

/-! ### The lattice of a vertex -/

/-- The **lattice of a vertex** (`proofs/infra-lattice-tree.md`, Definition): the
sublattice of `ℤ_p²` of the pairs `(x, y) = (z 0, z 1)` with `x ≡ a y mod p^n` for the
vertex `fin n a`, and with `y ≡ p b x mod p^(n+1)` for the vertex `inf n b`.  Its
quotient in `ℤ_p²` is cyclic of order `p ^ level`. -/
def lattice : LatticeVertex p → Submodule ℤ_[p] (Fin 2 → ℤ_[p])
  | fin n a =>
    { carrier := {z | PadicInt.toZModPow n (z 0) = a * PadicInt.toZModPow n (z 1)}
      add_mem' := by
        intro z z' hz hz'
        simp only [Set.mem_setOf_eq, Pi.add_apply, map_add] at *
        rw [hz, hz', mul_add]
      zero_mem' := by simp
      smul_mem' := by
        intro c z hz
        simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, map_mul] at *
        rw [hz]
        ring }
  | inf n b =>
    { carrier := {z | PadicInt.toZModPow (n + 1) (z 1) =
        p * (b.cast : ZMod (p ^ (n + 1))) * PadicInt.toZModPow (n + 1) (z 0)}
      add_mem' := by
        intro z z' hz hz'
        simp only [Set.mem_setOf_eq, Pi.add_apply, map_add] at *
        rw [hz, hz', mul_add]
      zero_mem' := by simp
      smul_mem' := by
        intro c z hz
        simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, map_mul] at *
        rw [hz]
        ring }

/-- Membership in the lattice of `fin n a`: `x ≡ a y mod p^n`. -/
theorem mem_lattice_fin {n : ℕ} {a : ZMod (p ^ n)} {z : Fin 2 → ℤ_[p]} :
    z ∈ (fin n a).lattice ↔
      PadicInt.toZModPow n (z 0) = a * PadicInt.toZModPow n (z 1) :=
  Iff.rfl

/-- Membership in the lattice of `inf n b`: `y ≡ p b x mod p^(n+1)`. -/
theorem mem_lattice_inf {n : ℕ} {b : ZMod (p ^ n)} {z : Fin 2 → ℤ_[p]} :
    z ∈ (inf n b).lattice ↔
      PadicInt.toZModPow (n + 1) (z 1) =
        p * (b.cast : ZMod (p ^ (n + 1))) * PadicInt.toZModPow (n + 1) (z 0) :=
  Iff.rfl

/-- Membership in the lattice of `fin n a` as a divisibility in `ℤ_p`:
`p^n ∣ x - a y`, with the lift `a.val` of `a`. -/
theorem mem_lattice_fin_iff_dvd {n : ℕ} {a : ZMod (p ^ n)} {z : Fin 2 → ℤ_[p]} :
    z ∈ (fin n a).lattice ↔ (p : ℤ_[p]) ^ n ∣ z 0 - ((a.val : ℕ) : ℤ_[p]) * z 1 := by
  rw [mem_lattice_fin, ← toZModPow_eq_zero_iff_dvd, map_sub, map_mul, map_natCast,
    ZMod.natCast_zmod_val, sub_eq_zero]

/-- Membership in the lattice of `inf n b` as a divisibility in `ℤ_p`:
`p^(n+1) ∣ y - p b x`, with the lift `b.val` of `b`. -/
theorem mem_lattice_inf_iff_dvd {n : ℕ} {b : ZMod (p ^ n)} {z : Fin 2 → ℤ_[p]} :
    z ∈ (inf n b).lattice ↔
      (p : ℤ_[p]) ^ (n + 1) ∣ z 1 - (p : ℤ_[p]) * ((b.val : ℕ) : ℤ_[p]) * z 0 := by
  rw [mem_lattice_inf, ← toZModPow_eq_zero_iff_dvd, map_sub, map_mul, map_mul, map_natCast,
    map_natCast, ZMod.natCast_val, sub_eq_zero]

/-- **Statement (3) of `proofs/infra-lattice-tree.md`.**  The lattice of the root is
`ℤ_p²`: a congruence modulo `p^0` is empty. -/
theorem lattice_root : (root : LatticeVertex p).lattice = ⊤ := by
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
  ext z
  simp only [Submodule.mem_top, iff_true]
  exact mem_lattice_fin.mpr (Subsingleton.elim _ _)

/-! ### (3): the lattice of a vertex and the lattice of its parent -/

/-- **Statement (3) of `proofs/infra-lattice-tree.md`, `L(v) ⊆ L(π(v))`.**  The lattice of
a vertex is contained in the lattice of its parent. -/
theorem lattice_le_lattice_parent (v : LatticeVertex p) : v.lattice ≤ v.parent.lattice := by
  rcases v with ⟨_ | n, a⟩ | ⟨_ | n, b⟩
  · exact le_rfl
  · -- reduce `x ≡ a y mod p^(n+1)` modulo `p^n`
    intro z hz
    rw [mem_lattice_fin] at hz
    change z ∈ (fin n (zmodPowReduce p n a)).lattice
    rw [mem_lattice_fin, ← zmodPowReduce_toZModPow, hz, map_mul, zmodPowReduce_toZModPow]
  · -- the parent is the root
    change (inf 0 b).lattice ≤ (root : LatticeVertex p).lattice
    rw [lattice_root]
    exact le_top
  · -- reduce `y ≡ p b x mod p^(n+2)` modulo `p^(n+1)`, and use (R) for `p b`
    intro z hz
    rw [mem_lattice_inf] at hz
    change z ∈ (inf n (zmodPowReduce p n b)).lattice
    rw [mem_lattice_inf, ← zmodPowReduce_toZModPow, hz, map_mul, map_mul, map_natCast,
      zmodPowReduce_toZModPow, zmodPowReduce_cast, natCast_mul_cast_zmodPowReduce]

/-- **Statement (3) of `proofs/infra-lattice-tree.md`, `p L(π(v)) ⊆ L(v)`.**  `p` times a
vector of the lattice of the parent of `v` is in the lattice of `v`. -/
theorem smul_mem_lattice_of_mem_lattice_parent (v : LatticeVertex p) {z : Fin 2 → ℤ_[p]}
    (hz : z ∈ v.parent.lattice) : (p : ℤ_[p]) • z ∈ v.lattice := by
  rcases v with ⟨_ | n, a⟩ | ⟨_ | n, b⟩
  · exact Submodule.smul_mem _ _ hz
  · -- `x - a y` reduces to `0` modulo `p^n`, so `p (x - a y) = 0` modulo `p^(n+1)` by (R)
    change z ∈ (fin n (zmodPowReduce p n a)).lattice at hz
    rw [mem_lattice_fin] at hz ⊢
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_natCast]
    rw [← sub_eq_zero, mul_left_comm, ← mul_sub]
    refine natCast_mul_eq_zero_of_zmodPowReduce_eq_zero ?_
    rw [map_sub, map_mul, zmodPowReduce_toZModPow, zmodPowReduce_toZModPow, hz, sub_self]
  · -- level one: the congruence is modulo `p` and both sides are multiples of `p`
    rw [mem_lattice_inf]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_natCast]
    have h0 : ∀ y : ZMod (p ^ (0 + 1)), (p : ZMod (p ^ (0 + 1))) * y = 0 := fun y =>
      natCast_mul_eq_zero_of_zmodPowReduce_eq_zero
        (@Subsingleton.elim _ (ZMod.subsingleton_iff.mpr (pow_zero p)) _ _)
    rw [h0, mul_assoc, h0]
  · -- `y - p b x` reduces to `0` modulo `p^(n+1)`, so `p (y - p b x) = 0` modulo `p^(n+2)`
    change z ∈ (inf n (zmodPowReduce p n b)).lattice at hz
    rw [mem_lattice_inf] at hz ⊢
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_natCast]
    rw [← sub_eq_zero, show (p : ZMod (p ^ (n + 1 + 1))) * (b.cast : ZMod (p ^ (n + 1 + 1))) *
        (p * PadicInt.toZModPow (n + 1 + 1) (z 0)) =
        p * (p * b.cast * PadicInt.toZModPow (n + 1 + 1) (z 0)) by ring, ← mul_sub]
    refine natCast_mul_eq_zero_of_zmodPowReduce_eq_zero ?_
    rw [map_sub, map_mul, map_mul, map_natCast, zmodPowReduce_toZModPow,
      zmodPowReduce_toZModPow, zmodPowReduce_cast, hz, natCast_mul_cast_zmodPowReduce,
      sub_self]

/-! ### Vectors of the lattice -/

/-- **Statement (3) of `proofs/infra-lattice-tree.md`.**  The lattice of a vertex of level
`n` contains `p^n ℤ_p²`. -/
theorem pow_level_smul_mem_lattice (v : LatticeVertex p) (z : Fin 2 → ℤ_[p]) :
    (p : ℤ_[p]) ^ v.level • z ∈ v.lattice := by
  -- `p^m = 0` in `ℤ/p^m`
  have h0 : ∀ m : ℕ, ((p : ZMod (p ^ m)) ^ m) = 0 := fun m => by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rcases v with ⟨n, a⟩ | ⟨n, b⟩
  · rw [mem_lattice_fin]
    simp only [level, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast, h0, zero_mul,
      mul_zero]
  · rw [mem_lattice_inf]
    simp only [level, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast, h0, zero_mul,
      mul_zero]

/-- **Statement (3) of `proofs/infra-lattice-tree.md`.**  The vector `(a, 1)`, with any
lift of `a` to `ℤ_p` (here the natural number `a.val`), is in the lattice of `fin n a`. -/
theorem vec_mem_lattice_fin (n : ℕ) (a : ZMod (p ^ n)) :
    ![((a.val : ℕ) : ℤ_[p]), 1] ∈ (fin n a).lattice := by
  rw [mem_lattice_fin]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_natCast, map_one, mul_one]
  exact ZMod.natCast_zmod_val a

/-- **Statement (3) of `proofs/infra-lattice-tree.md`.**  The vector `(1, p b)`, with the
lift `b.val` of `b`, is in the lattice of `inf n b`. -/
theorem vec_mem_lattice_inf (n : ℕ) (b : ZMod (p ^ n)) :
    ![1, ((p * b.val : ℕ) : ℤ_[p])] ∈ (inf n b).lattice := by
  rw [mem_lattice_inf]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_natCast, map_one, mul_one]
  rw [Nat.cast_mul, ZMod.natCast_val]

end LatticeVertex

end QuadraticOrder
