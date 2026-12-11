import QuadraticOrder.Extensions.LatticeTree.Lattice
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Bases of the lattices of the lattice tree, and the neighbours of a vertex by direction

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Step 1 of the proof of the dictionary between optimal embeddings and distances: an
explicit basis of the lattice of every vertex, and the `p + 1` neighbours of a vertex
indexed by the points of the projective line over `𝔽_p`.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`, Step 1: (1.1)–(1.4).

**This file defines** (in the namespace `QuadraticOrder`):

* `LatticeVertex.basis v` — the matrix `g_v`: `!![ã, p^n; 1, 0]` for `fin n a` and
  `!![1, 0; p b̃, p^(n+1)]` for `inf n b`, with `ã = a.val`, `b̃ = b.val`
* `dirMatrix P` — the matrix `E_P` of a direction `P : Option (ZMod p)`:
  `!![1, 0; ξ̃, p]` for `some ξ` and `!![p, 0; 0, 1]` for `none` (the point `∞`)
* `LatticeVertex.child v ξ`, `LatticeVertex.nbr v P` — the child of `v` in the direction
  `ξ`, and the neighbour `ν_P(v)` of `v` in the direction `P`

**and proves:**

* `toZMod_eq_zero_iff_dvd` — an element of `ℤ_p` reduces to `0` modulo `p` exactly when
  `p` divides it
* `LatticeVertex.det_basis_fin`, `LatticeVertex.det_basis_inf`,
  `LatticeVertex.exists_det_basis`, `LatticeVertex.det_basis_sq`,
  `LatticeVertex.det_basis_ne_zero` — (1.1): `det g_v = ± p^level`
* `LatticeVertex.mem_lattice_iff` — (1.1): `L(v) = g_v ℤ_p²`
* `LatticeVertex.level_child`, `LatticeVertex.parent_child`,
  `LatticeVertex.child_injective`, `LatticeVertex.adj_nbr`, `LatticeVertex.nbr_injective`,
  `LatticeVertex.range_nbr`, `LatticeVertex.adj_iff_exists_nbr` — (1.2): `P ↦ ν_P(v)` is
  a bijection from the directions onto the neighbours of `v`
* `LatticeVertex.basis_child`, `LatticeVertex.basis_mul_dirMatrix` — (1.3): the
  transition `g_v E_P = p^e g_{ν_P(v)} U` with `U` unimodular and
  `level (ν_P(v)) + 2 e = level v + 1`
* `exists_dirMatrix_mul_eq`, `LatticeVertex.exists_nbr_basis_eq` — (1.4): for a unimodular
  `k` there are `P` and a unimodular `k'` with `k E_∞ = E_P k'`; so a basis
  `B = p^e g_v k` of a multiple of `L(v)` has `B E_∞ = p^e' g_u k'` for a neighbour `u`

**Proof strategy.** As in the companion.  The matrix identities are checked entry by
entry.  Surjectivity in (1.2) is a count: the `p + 1` vertices `ν_P(v)` are distinct
neighbours of `v`, and `v` has `p + 1` neighbours (`ncard_neighborSet_latticeTree`).

**Divergence from thesis.** Not in the thesis.  A direction is an element of
`Option (ZMod p)`, with `none` for the point `∞`.  The index of `inf` is the level minus
one, as in `LatticeTree/Basic.lean`.

**Status.** WP-N (N6a) proved.
-/

namespace QuadraticOrder

open Matrix LatticeVertex

variable {p : ℕ} [Fact p.Prime]

/-- An element of `ℤ_p` reduces to `0` modulo `p` exactly when `p` divides it. -/
theorem toZMod_eq_zero_iff_dvd (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

/-- The reduction modulo `p` of the representative `ξ.val` of a class `ξ` is `ξ`. -/
theorem toZMod_val (ξ : ZMod p) : PadicInt.toZMod ((ξ.val : ℕ) : ℤ_[p]) = ξ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

/-! ### Directions -/

/-- The **matrix of a direction** (`proofs/thm-tree-dictionary.md`, Step 1): `E_ξ`, with
columns `(1, ξ̃)` and `(0, p)`, for a point `ξ` of `𝔽_p`, and `E_∞ = diag(p, 1)` for the
point `∞` (`none`).  Multiplying a basis of a lattice on the right by `E_P` gives a basis
of its sublattice of index `p` in the direction `P`. -/
noncomputable def dirMatrix : Option (ZMod p) → Matrix (Fin 2) (Fin 2) ℤ_[p]
  | some ξ => !![1, 0; ((ξ.val : ℕ) : ℤ_[p]), (p : ℤ_[p])]
  | none => !![(p : ℤ_[p]), 0; 0, 1]

/-- The matrix of a finite direction. -/
theorem dirMatrix_some (ξ : ZMod p) :
    dirMatrix (some ξ) = !![1, 0; ((ξ.val : ℕ) : ℤ_[p]), (p : ℤ_[p])] :=
  rfl

/-- The matrix of the direction `∞`. -/
theorem dirMatrix_none : dirMatrix (none : Option (ZMod p)) = !![(p : ℤ_[p]), 0; 0, 1] :=
  rfl

namespace LatticeVertex

/-! ### (1.1): the basis of the lattice of a vertex -/

/-- The **basis matrix** `g_v` of the lattice of a vertex (`proofs/thm-tree-dictionary.md`,
Step 1): its columns `(ã, 1)`, `(p^n, 0)` for `fin n a`, and `(1, p b̃)`, `(0, p^(n+1))`
for `inf n b`, are a basis of `v.lattice`.  Here `ã`, `b̃` are the representatives
`a.val`, `b.val`. -/
noncomputable def basis : LatticeVertex p → Matrix (Fin 2) (Fin 2) ℤ_[p]
  | fin n a => !![((a.val : ℕ) : ℤ_[p]), (p : ℤ_[p]) ^ n; 1, 0]
  | inf n b => !![1, 0; (p : ℤ_[p]) * ((b.val : ℕ) : ℤ_[p]), (p : ℤ_[p]) ^ (n + 1)]

/-- The basis matrix of `fin n a`. -/
theorem basis_fin (n : ℕ) (a : ZMod (p ^ n)) :
    (fin n a).basis = !![((a.val : ℕ) : ℤ_[p]), (p : ℤ_[p]) ^ n; 1, 0] :=
  rfl

/-- The basis matrix of `inf n b`. -/
theorem basis_inf (n : ℕ) (b : ZMod (p ^ n)) :
    (inf n b).basis =
      !![1, 0; (p : ℤ_[p]) * ((b.val : ℕ) : ℤ_[p]), (p : ℤ_[p]) ^ (n + 1)] :=
  rfl

/-- **(1.1).**  `det g_v = -p^n` for `v = fin n a`. -/
theorem det_basis_fin (n : ℕ) (a : ZMod (p ^ n)) :
    (fin n a).basis.det = -(p : ℤ_[p]) ^ n := by
  simp [basis, det_fin_two]

/-- **(1.1).**  `det g_v = p^(n+1)` for `v = inf n b`. -/
theorem det_basis_inf (n : ℕ) (b : ZMod (p ^ n)) :
    (inf n b).basis.det = (p : ℤ_[p]) ^ (n + 1) := by
  simp [basis, det_fin_two]

/-- **(1.1).**  `det g_v = ε p^level` with `ε = ± 1`. -/
theorem exists_det_basis (v : LatticeVertex p) :
    ∃ ε : ℤ_[p], ε * ε = 1 ∧ v.basis.det = ε * (p : ℤ_[p]) ^ v.level := by
  rcases v with ⟨n, a⟩ | ⟨n, b⟩
  · exact ⟨-1, by ring, by rw [det_basis_fin]; simp [level]⟩
  · exact ⟨1, by ring, by rw [det_basis_inf]; simp [level]⟩

/-- **(1.1).**  `(det g_v)² = p^(2 level)`. -/
theorem det_basis_sq (v : LatticeVertex p) :
    v.basis.det ^ 2 = (p : ℤ_[p]) ^ (2 * v.level) := by
  obtain ⟨ε, hε, h⟩ := v.exists_det_basis
  rw [h, mul_pow, pow_two ε, hε, one_mul, ← pow_mul, mul_comm]

/-- **(1.1).**  `det g_v ≠ 0`. -/
theorem det_basis_ne_zero (v : LatticeVertex p) : v.basis.det ≠ 0 := by
  intro h
  have h2 := v.det_basis_sq
  rw [h, zero_pow two_ne_zero] at h2
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h2.symm

/-- **(1.1) of `proofs/thm-tree-dictionary.md`.**  The lattice of a vertex is the image
of `ℤ_p²` under its basis matrix: `L(v) = g_v ℤ_p²`. -/
theorem mem_lattice_iff (v : LatticeVertex p) (z : Fin 2 → ℤ_[p]) :
    z ∈ v.lattice ↔ ∃ u : Fin 2 → ℤ_[p], z = v.basis *ᵥ u := by
  rcases v with ⟨n, a⟩ | ⟨n, b⟩
  · -- `g (u₀, u₁) = (ã u₀ + p^n u₁, u₀)`, and `(x, y) ∈ L` means `p^n ∣ x - ã y`
    rw [mem_lattice_fin_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨![z 1, c], ?_⟩
      ext i
      fin_cases i
      · simp only [basis, mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, of_apply,
          cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
        linear_combination hc
      · simp [basis, mulVec, dotProduct, Fin.sum_univ_two]
    · rintro ⟨u, rfl⟩
      refine ⟨u 1, ?_⟩
      simp only [basis, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
        cons_val_zero, cons_val_one, cons_val_fin_one]
      ring
  · -- `g (u₀, u₁) = (u₀, p b̃ u₀ + p^(n+1) u₁)`; `(x, y) ∈ L` means `p^(n+1) ∣ y - p b̃ x`
    rw [mem_lattice_inf_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨![z 0, c], ?_⟩
      ext i
      fin_cases i
      · simp [basis, mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [basis, mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, of_apply,
          cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
        linear_combination hc
    · rintro ⟨u, rfl⟩
      refine ⟨u 1, ?_⟩
      simp only [basis, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
        cons_val_zero, cons_val_one, cons_val_fin_one]
      ring

/-! ### (1.2): the neighbours of a vertex, by direction -/

/-- The representative `ã + p^n ξ̃` of a class modulo `p^(n+1)` built from a class `a`
modulo `p^n` and a digit `ξ` is less than `p^(n+1)`. -/
theorem val_add_mul_val_lt {n : ℕ} (a : ZMod (p ^ n)) (ξ : ZMod p) :
    a.val + p ^ n * ξ.val < p ^ (n + 1) := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have ha : a.val < p ^ n := ZMod.val_lt a
  have hξ : ξ.val + 1 ≤ p := ZMod.val_lt ξ
  calc a.val + p ^ n * ξ.val < p ^ n * (ξ.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hξ
    _ = p ^ (n + 1) := (pow_succ p n).symm

/-- The **child** of a vertex in the direction `ξ ∈ 𝔽_p`: the label `a` modulo `p^n` is
replaced by `ã + p^n ξ̃` modulo `p^(n+1)`. -/
def child : LatticeVertex p → ZMod p → LatticeVertex p
  | fin n a, ξ => fin (n + 1) ((a.val + p ^ n * ξ.val : ℕ) : ZMod (p ^ (n + 1)))
  | inf n b, ξ => inf (n + 1) ((b.val + p ^ n * ξ.val : ℕ) : ZMod (p ^ (n + 1)))

/-- The **neighbour of `v` in the direction `P`** (`proofs/thm-tree-dictionary.md`,
Step 1), `ν_P(v)`: the child `v.child ξ` for `P = some ξ`; for `P = none` (the point
`∞`) the parent of `v`, or the child `inf 0 0` when `v` is the root. -/
def nbr (v : LatticeVertex p) : Option (ZMod p) → LatticeVertex p
  | some ξ => v.child ξ
  | none => if v.level = 0 then inf 0 0 else v.parent

omit [Fact p.Prime] in
/-- The neighbour in a finite direction is a child. -/
theorem nbr_some (v : LatticeVertex p) (ξ : ZMod p) : v.nbr (some ξ) = v.child ξ :=
  rfl

omit [Fact p.Prime] in
/-- The neighbour in the direction `∞` is the parent, or `inf 0 0` for the root. -/
theorem nbr_none (v : LatticeVertex p) :
    v.nbr none = if v.level = 0 then inf 0 0 else v.parent :=
  rfl

omit [Fact p.Prime] in
/-- The level of a child is one more than the level of the vertex. -/
theorem level_child (v : LatticeVertex p) (ξ : ZMod p) :
    (v.child ξ).level = v.level + 1 := by
  rcases v with ⟨n, a⟩ | ⟨n, b⟩ <;> rfl

/-- The representative of the label of a child of `fin n a` or `inf n b`. -/
theorem val_natCast_add_mul {n : ℕ} (a : ZMod (p ^ n)) (ξ : ZMod p) :
    ((a.val + p ^ n * ξ.val : ℕ) : ZMod (p ^ (n + 1))).val = a.val + p ^ n * ξ.val :=
  ZMod.val_natCast_of_lt (val_add_mul_val_lt a ξ)

/-- The label of a child reduces to the label of the vertex. -/
theorem zmodPowReduce_natCast_add_mul {n : ℕ} (a : ZMod (p ^ n)) (ξ : ZMod p) :
    zmodPowReduce p n ((a.val + p ^ n * ξ.val : ℕ) : ZMod (p ^ (n + 1))) = a := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

/-- The parent of a child of `v` is `v`. -/
theorem parent_child (v : LatticeVertex p) (ξ : ZMod p) : (v.child ξ).parent = v := by
  rcases v with ⟨n, a⟩ | ⟨n, b⟩
  · exact congrArg (fin n) (zmodPowReduce_natCast_add_mul a ξ)
  · exact congrArg (inf n) (zmodPowReduce_natCast_add_mul b ξ)

/-- Distinct directions `ξ` give distinct children. -/
theorem child_injective (v : LatticeVertex p) : Function.Injective v.child := by
  have key : ∀ {n : ℕ} (a : ZMod (p ^ n)) {ξ ξ' : ZMod p},
      ((a.val + p ^ n * ξ.val : ℕ) : ZMod (p ^ (n + 1))) =
        ((a.val + p ^ n * ξ'.val : ℕ) : ZMod (p ^ (n + 1))) → ξ = ξ' := by
    intro n a ξ ξ' h
    -- the representatives `ã + p^n ξ̃ < p^(n+1)` are equal
    have h' := congrArg ZMod.val h
    rw [val_natCast_add_mul, val_natCast_add_mul] at h'
    have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos p) n)
      (Nat.add_left_cancel h'))
  intro ξ ξ' h
  rcases v with ⟨n, a⟩ | ⟨n, b⟩
  · exact key a (fin_injective _ h)
  · exact key b (inf_injective _ h)

/-- **(1.2).**  The vertex `ν_P(v)` is a neighbour of `v`. -/
theorem adj_nbr (v : LatticeVertex p) (P : Option (ZMod p)) :
    (latticeTree p).Adj v (v.nbr P) := by
  rw [latticeTree_adj_iff]
  rcases P with _ | ξ
  · by_cases h : v.level = 0
    · -- the root: `ν_∞` is the child `inf 0 0`
      rw [nbr_none, if_pos h]
      exact Or.inr ⟨Nat.succ_ne_zero 0, (eq_root_of_level_eq_zero v h).symm⟩
    · rw [nbr_none, if_neg h]
      exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by rw [nbr_some, level_child]; omega, parent_child v ξ⟩

/-- **(1.2).**  Distinct directions give distinct neighbours. -/
theorem nbr_injective (v : LatticeVertex p) : Function.Injective v.nbr := by
  -- `ν_∞(v)` is not a child `ν_ξ(v)`
  have key : ∀ ξ : ZMod p, v.child ξ ≠ v.nbr none := by
    intro ξ h
    by_cases hv : v.level = 0
    · -- the root: `fin 1 _` is not `inf 0 0`
      rw [nbr_none, if_pos hv] at h
      rcases v with ⟨n, a⟩ | ⟨n, b⟩
      · cases h
      · exact absurd hv (Nat.succ_ne_zero n)
    · -- otherwise the levels differ by two
      rw [nbr_none, if_neg hv] at h
      have h1 := congrArg level h
      have h2 := level_parent v hv
      rw [level_child] at h1
      omega
  rintro (_ | ξ) (_ | ξ') h
  · rfl
  · exact absurd h.symm (key ξ')
  · exact absurd h (key ξ)
  · exact congrArg some (child_injective v h)

/-- **(1.2) of `proofs/thm-tree-dictionary.md`.**  The neighbours of `v` are exactly the
`p + 1` vertices `ν_P(v)`. -/
theorem range_nbr (v : LatticeVertex p) :
    Set.range v.nbr = (latticeTree p).neighborSet v := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hsub : Set.range v.nbr ⊆ (latticeTree p).neighborSet v := by
    rintro _ ⟨P, rfl⟩
    exact v.adj_nbr P
  -- `p + 1` distinct neighbours among `p + 1`
  have hfin : ((latticeTree p).neighborSet v).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [ncard_neighborSet_latticeTree]; omega)
  refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin
  rw [ncard_neighborSet_latticeTree, Set.ncard_range_of_injective v.nbr_injective,
    Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]

/-- **(1.2).**  A vertex is adjacent to `v` if and only if it is `ν_P(v)` for a
direction `P`. -/
theorem adj_iff_exists_nbr (v u : LatticeVertex p) :
    (latticeTree p).Adj v u ↔ ∃ P, v.nbr P = u := by
  rw [← SimpleGraph.mem_neighborSet, ← range_nbr, Set.mem_range]

/-! ### (1.3): the transition between the bases of adjacent vertices -/

/-- **(1.3), finite directions.**  The basis of the child in the direction `ξ` is
`g_v E_ξ`. -/
theorem basis_child (v : LatticeVertex p) (ξ : ZMod p) :
    (v.child ξ).basis = v.basis * dirMatrix (some ξ) := by
  rcases v with ⟨n, a⟩ | ⟨n, b⟩
  · simp only [child, basis, dirMatrix, val_natCast_add_mul, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ]
  · simp only [child, basis, dirMatrix, val_natCast_add_mul, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ, mul_add, mul_assoc, mul_left_comm]

omit [Fact p.Prime] in
/-- A class modulo `p^0` has representative `0`. -/
theorem val_eq_zero_of_pow_zero (a : ZMod (p ^ 0)) : a.val = 0 := by
  have h : a.val < p ^ 0 := ZMod.val_lt a
  simpa using h

/-- The representative of the reduction modulo `p^n` of a class `a` modulo `p^(n+1)` is
the remainder of the representative of `a`. -/
theorem val_zmodPowReduce (n : ℕ) (a : ZMod (p ^ (n + 1))) :
    (zmodPowReduce p n a).val = a.val % p ^ n := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [zmodPowReduce_apply, ← ZMod.natCast_val, ZMod.val_natCast]

/-- The representative of a class modulo `p^(n+1)` is the representative of its
reduction modulo `p^n` plus `p^n` times its last digit, in `ℤ_p`. -/
theorem natCast_val_eq_add_mul (n : ℕ) (a : ZMod (p ^ (n + 1))) :
    ((a.val : ℕ) : ℤ_[p]) = (((zmodPowReduce p n a).val : ℕ) : ℤ_[p]) +
      (p : ℤ_[p]) ^ n * ((a.val / p ^ n : ℕ) : ℤ_[p]) := by
  rw [val_zmodPowReduce]
  exact_mod_cast congrArg (Nat.cast : ℕ → ℤ_[p]) (Nat.mod_add_div a.val (p ^ n)).symm

/-- **(1.3) of `proofs/thm-tree-dictionary.md`: the transition.**  For every vertex `v`
and direction `P` there are `e` and a unimodular matrix `U` with
`g_v E_P = p^e g_{ν_P(v)} U` and `level (ν_P(v)) + 2 e = level v + 1`.  For a finite
direction `e = 0`, `U = 1`; for `∞` at the root `e = 0` and `U` exchanges the two basis
vectors; for `∞` elsewhere `e = 1` and `U = !![1, 0; ξ, 1]`, `ξ` the last digit of the
label of `v`. -/
theorem basis_mul_dirMatrix (v : LatticeVertex p) (P : Option (ZMod p)) :
    ∃ (e : ℕ) (U : Matrix (Fin 2) (Fin 2) ℤ_[p]), IsUnit U.det ∧
      (v.nbr P).level + 2 * e = v.level + 1 ∧
      v.basis * dirMatrix P = (p : ℤ_[p]) ^ e • ((v.nbr P).basis * U) := by
  rcases P with _ | ξ
  · rcases v with ⟨_ | n, a⟩ | ⟨_ | n, b⟩
    · -- the root: `g_r E_∞ = g_{inf 0 0} · !![0, 1; 1, 0]`
      refine ⟨0, !![0, 1; 1, 0], by simp [det_fin_two_of], rfl, ?_⟩
      change (fin 0 a).basis * dirMatrix none =
        (p : ℤ_[p]) ^ 0 • ((inf 0 0).basis * !![0, 1; 1, 0])
      simp only [basis, dirMatrix, val_eq_zero_of_pow_zero, mul_fin_two, pow_zero, one_smul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · -- `fin (n + 1) a`: `g_v E_∞ = p · g_{π(v)} · !![1, 0; ξ, 1]`
      refine ⟨1, !![1, 0; ((a.val / p ^ n : ℕ) : ℤ_[p]), 1], by simp [det_fin_two_of], rfl,
        ?_⟩
      change (fin (n + 1) a).basis * dirMatrix none = (p : ℤ_[p]) ^ 1 •
        ((fin n (zmodPowReduce p n a)).basis * !![1, 0; ((a.val / p ^ n : ℕ) : ℤ_[p]), 1])
      simp only [basis, dirMatrix, mul_fin_two, natCast_val_eq_add_mul n a, pow_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, -ZMod.natCast_val] <;> ring
    · -- `inf 0 b`: `g_v E_∞ = p · g_r · !![0, 1; 1, 0]`
      refine ⟨1, !![0, 1; 1, 0], by simp [det_fin_two_of], rfl, ?_⟩
      change (inf 0 b).basis * dirMatrix none =
        (p : ℤ_[p]) ^ 1 • ((fin 0 0).basis * !![0, 1; 1, 0])
      simp only [basis, dirMatrix, val_eq_zero_of_pow_zero, mul_fin_two, pow_zero, pow_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · -- `inf (n + 1) b`: `g_v E_∞ = p · g_{π(v)} · !![1, 0; ξ, 1]`
      refine ⟨1, !![1, 0; ((b.val / p ^ n : ℕ) : ℤ_[p]), 1], by simp [det_fin_two_of], rfl,
        ?_⟩
      change (inf (n + 1) b).basis * dirMatrix none = (p : ℤ_[p]) ^ 1 •
        ((inf n (zmodPowReduce p n b)).basis * !![1, 0; ((b.val / p ^ n : ℕ) : ℤ_[p]), 1])
      simp only [basis, dirMatrix, mul_fin_two, natCast_val_eq_add_mul n b, pow_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, -ZMod.natCast_val] <;> ring
  · -- a finite direction: `g_v E_ξ = g_{ν_ξ(v)}`
    exact ⟨0, 1, by simp, by rw [nbr_some, level_child],
      by rw [nbr_some, basis_child, pow_zero, one_smul, mul_one]⟩

end LatticeVertex

/-! ### (1.4): other bases -/

/-- **(1.4) of `proofs/thm-tree-dictionary.md`.**  For a unimodular matrix `k` there are
a direction `P` and a unimodular matrix `k'` with `k E_∞ = E_P k'`: for
`k = !![a, b; c, d]`, the direction is `∞` if `p ∣ b` and `ξ ≡ d / b` otherwise. -/
theorem exists_dirMatrix_mul_eq (k : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hk : IsUnit k.det) :
    ∃ (P : Option (ZMod p)) (k' : Matrix (Fin 2) (Fin 2) ℤ_[p]), IsUnit k'.det ∧
      k * dirMatrix none = dirMatrix P * k' := by
  by_cases hb : (p : ℤ_[p]) ∣ k 0 1
  · -- `p ∣ b`: the direction `∞`, `k' = !![a, b / p; p c, d]`
    obtain ⟨b', hb'⟩ := hb
    refine ⟨none, !![k 0 0, b'; (p : ℤ_[p]) * k 1 0, k 1 1], ?_, ?_⟩
    · have h : (!![k 0 0, b'; (p : ℤ_[p]) * k 1 0, k 1 1]).det = k.det := by
        rw [det_fin_two_of, det_fin_two, hb']
        ring
      rwa [h]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dirMatrix, Matrix.mul_apply, Fin.sum_univ_two, hb', mul_comm]
  · -- `b` is a unit: the direction `ξ ≡ d / b`
    have hb0 : PadicInt.toZMod (k 0 1) ≠ 0 := fun h => hb ((toZMod_eq_zero_iff_dvd _).mp h)
    set ξ : ZMod p := PadicInt.toZMod (k 1 1) / PadicInt.toZMod (k 0 1) with hξ
    have hdvd : (p : ℤ_[p]) ∣ k 1 1 - ((ξ.val : ℕ) : ℤ_[p]) * k 0 1 := by
      rw [← toZMod_eq_zero_iff_dvd, map_sub, map_mul, toZMod_val, hξ, div_mul_cancel₀ _ hb0,
        sub_self]
    obtain ⟨d', hd'⟩ := hdvd
    refine ⟨some ξ, !![(p : ℤ_[p]) * k 0 0, k 0 1;
      k 1 0 - ((ξ.val : ℕ) : ℤ_[p]) * k 0 0, d'], ?_, ?_⟩
    · have h : (!![(p : ℤ_[p]) * k 0 0, k 0 1;
          k 1 0 - ((ξ.val : ℕ) : ℤ_[p]) * k 0 0, d']).det = k.det := by
        rw [det_fin_two_of, det_fin_two]
        linear_combination (-(k 0 0)) * hd'
      rwa [h]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dirMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, -ZMod.natCast_val]
      · ring
      · linear_combination hd'

/-- **(1.4) of `proofs/thm-tree-dictionary.md`.**  Let `B = p^e g_v k` with `k`
unimodular: a basis of the lattice `p^e L(v)`.  Then `B E_∞ = p^e' g_u k'` for a
neighbour `u = ν_P(v)` of `v`, a unimodular `k'`, and `e'` with
`level u + 2 e' = level v + 2 e + 1`. -/
theorem LatticeVertex.exists_nbr_basis_eq (v : LatticeVertex p)
    {B k : Matrix (Fin 2) (Fin 2) ℤ_[p]} {e : ℕ}
    (hB : B = (p : ℤ_[p]) ^ e • (v.basis * k)) (hk : IsUnit k.det) :
    ∃ (P : Option (ZMod p)) (e' : ℕ) (k' : Matrix (Fin 2) (Fin 2) ℤ_[p]), IsUnit k'.det ∧
      (v.nbr P).level + 2 * e' = v.level + 2 * e + 1 ∧
      B * dirMatrix none = (p : ℤ_[p]) ^ e' • ((v.nbr P).basis * k') := by
  obtain ⟨P, k₁, hk₁, h₁⟩ := exists_dirMatrix_mul_eq k hk
  obtain ⟨e₀, U, hU, hlev, h₂⟩ := v.basis_mul_dirMatrix P
  refine ⟨P, e + e₀, U * k₁, ?_, by omega, ?_⟩
  · rw [det_mul]
    exact hU.mul hk₁
  · rw [hB, smul_mul_assoc, mul_assoc, h₁, ← mul_assoc, h₂, smul_mul_assoc, smul_smul,
      ← pow_add, mul_assoc]

end QuadraticOrder
