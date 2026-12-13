import QuadraticOrder.Extensions.LatticeTree.Lattice
import QuadraticOrder.Extensions.Tree.TreeCount
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Optimal embeddings in the lattice tree, and the count they are meant to satisfy

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Corollary 2 of `proofs/q-3-0-1.md` (the dictionary between optimal embeddings and
distances), stated in the rooted lattice tree of `LatticeTree/Basic.lean`.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`.

**This file states/proves:**

* `IsOptimalAt τ v` — the order `ℤ_p[τ]` of a matrix `τ ∈ M₂(ℤ_p)` is optimally embedded
  in the endomorphism ring of the lattice of the vertex `v`: `τ` preserves the lattice
  and no `(τ − s)/p`, `s ∈ ℤ_p`, does
* `matrixDisc τ` — the discriminant `(tr τ)² − 4 det τ`
* `IsFundamentalAt p D t` — the `p`-adic integer `D` is a fundamental discriminant at
  `p` of type `t`: inert (vertex), ramified (edge) or split (line)
* `HasLocus τ t w A` — the dictionary for one matrix: `A` is a locus of type `t` of the
  lattice tree, and `τ` is optimally embedded at exactly the vertices at distance `w`
  from `A`
* `ncard_setOf_isOptimalAt_eq_localFactor_of_inPosition` — given the dictionary for two
  matrices and the relative position of their loci, the number of vertices at which
  both are optimally embedded is `localFactor`.  This is Theorem B
  (`ncard_setOf_distTo_eq_localFactor`) read through the dictionary
* `TreeDictionary p` — the statement that the dictionary and the position hold for
  every pair of matrices with non-zero commutator determinant; a `Prop`, proved as
  `treeDictionary` in `LatticeTree/Dictionary.lean`
* `ncard_setOf_isOptimalAt_eq_localFactor_of_treeDictionary` — the count, given
  `TreeDictionary p`

**Proof strategy.** Nothing deep: the two theorems are Theorem B after rewriting
"optimally embedded" as "at distance `w` from the locus".  The content is in
`TreeDictionary p`, which is proved in `LatticeTree/Dictionary.lean` (`treeDictionary`);
the count with no hypothesis is `ncard_setOf_isOptimalAt_eq_localFactor` there.

**Divergence from thesis.** Not in the thesis.  The matrices are taken with entries in
`ℤ_p`, that is, the root of the tree is a vertex whose order contains both `ℤ_p[τ₁]` and
`ℤ_p[τ₂]`; the companion explains why this loses nothing.  The integer
`m = (d₁d₂ − x²)/4` of the companion is `det (τ₁ τ₂ − τ₂ τ₁)`.

**Status.** WP-N, N6: definitions and the conditional count, proved.  `TreeDictionary p`
is proved in `LatticeTree/Dictionary.lean`.
-/

namespace QuadraticOrder

open SimpleGraph LatticeVertex Matrix

variable {p : ℕ} [Fact p.Prime]

/-- The order `ℤ_p[τ]` is **optimally embedded** at the vertex `v`: the matrix `τ`
preserves the lattice `L` of `v`, and there is no `s ∈ ℤ_p` with `(τ − s) L ⊆ p L`.  For a
non-scalar `τ` this says `End(L) ∩ ℚ_p[τ] = ℤ_p[τ]`: the order `ℤ_p[τ]` lies in the maximal
order `End(L)`, and no larger order of `ℚ_p[τ]` does.  A scalar matrix `τ = s` is optimally
embedded at no vertex (take that `s`), although `End(L) ∩ ℚ_p = ℤ_p` for it. -/
def IsOptimalAt (τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (v : LatticeVertex p) : Prop :=
  (∀ z ∈ v.lattice, τ *ᵥ z ∈ v.lattice) ∧
    ¬ ∃ s : ℤ_[p], ∀ z ∈ v.lattice, ∃ y ∈ v.lattice, (τ - s • 1) *ᵥ z = (p : ℤ_[p]) • y

/-- The **discriminant** `(tr τ)² − 4 det τ` of a `2 × 2` matrix: the discriminant of its
characteristic polynomial, hence of the order `ℤ_p[τ]` when `τ` is not a scalar. -/
noncomputable def matrixDisc (τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) : ℤ_[p] :=
  τ.trace ^ 2 - 4 * τ.det

/-- `D ∈ ℤ_p` is a **fundamental discriminant at `p`** of type `t`.

For odd `p`: `D` is a unit and a non-square modulo `p` (vertex: `p` is inert), a unit and
a square modulo `p` (line: `p` splits), or `p` divides `D` exactly once (edge: `p`
ramifies).  For `p = 2`: `D ≡ 5 (mod 8)` (vertex), `D ≡ 1 (mod 8)` (line), or
`D ≡ 8, 12 (mod 16)` (edge).  Every non-zero discriminant `d ∈ ℤ_p` of an integral matrix
is `p^(2w) D` for a unique `w` and a `D` of exactly one of these types. -/
def IsFundamentalAt (p : ℕ) [Fact p.Prime] (D : ℤ_[p]) : LocusType → Prop
  | .vertex =>
    if p = 2 then (8 : ℤ_[p]) ∣ D - 5 else ¬ (p : ℤ_[p]) ∣ D ∧ ¬ IsSquare (PadicInt.toZMod D)
  | .line =>
    if p = 2 then (8 : ℤ_[p]) ∣ D - 1 else ¬ (p : ℤ_[p]) ∣ D ∧ IsSquare (PadicInt.toZMod D)
  | .edge =>
    if p = 2 then (16 : ℤ_[p]) ∣ D - 8 ∨ (16 : ℤ_[p]) ∣ D - 12
    else (p : ℤ_[p]) ∣ D ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ D

/-- **The dictionary for one matrix** (Part 0, (T3), of `proofs/q-3-0-1.md`): the set `A`
is a locus of type `t` of the lattice tree, and the order `ℤ_p[τ]` is optimally embedded
at exactly the vertices at distance `w` from `A`.  For `τ` of discriminant `p^(2w) D`
with `D` fundamental of type `t`, `A` is the set of vertices whose lattice is preserved
by the maximal order of `ℚ_p[τ]`. -/
structure HasLocus (τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (t : LocusType) (w : ℕ)
    (A : Set (LatticeVertex p)) : Prop where
  /-- `A` is a vertex, an edge or a line of the lattice tree. -/
  isLocus : IsLocus (latticeTree p) t A
  /-- Optimal embedding of `ℤ_p[τ]` is distance `w` from `A`. -/
  isOptimalAt_iff : ∀ v, IsOptimalAt τ v ↔ (latticeTree p).distTo A v = w

variable {τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]} {t₁ t₂ : LocusType} {w₁ w₂ μ : ℕ}
  {A₁ A₂ : Set (LatticeVertex p)}

/-- **The count of simultaneous optimal embeddings, given the dictionary**: if the two
matrices have loci `A₁`, `A₂` in the position prescribed by `μ`, the number of vertices
at which both orders are optimally embedded is `localFactor p t₁ w₁ t₂ w₂ μ`. -/
theorem ncard_setOf_isOptimalAt_eq_localFactor_of_inPosition (h₁ : HasLocus τ₁ t₁ w₁ A₁)
    (h₂ : HasLocus τ₂ t₂ w₂ A₂) (hpos : InPosition (latticeTree p) t₁ A₁ w₁ t₂ A₂ w₂ μ) :
    {v | IsOptimalAt τ₁ v ∧ IsOptimalAt τ₂ v}.ncard = localFactor p t₁ w₁ t₂ w₂ μ := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← ncard_setOf_distTo_eq_localFactor latticeTree_isTree ncard_neighborSet_latticeTree
    h₁.isLocus h₂.isLocus hpos]
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, h₁.isOptimalAt_iff, h₂.isOptimalAt_iff]

/-- **The dictionary between optimal embeddings and distances** (Lemma 1 and Corollary 2
of `proofs/q-3-0-1.md`), as a statement about the lattice tree at `p`: two matrices
`τ₁, τ₂ ∈ M₂(ℤ_p)` of discriminants `p^(2 w_i) D_i`, with `D_i` fundamental at `p` of
type `t_i`, and with `m = det (τ₁ τ₂ − τ₂ τ₁) ≠ 0`, have loci of types `t₁`, `t₂` in the
relative position prescribed by `v_p(m)`.

This `Prop` is internal packaging, kept from the stage at which the statement was a
target: its proof is `treeDictionary` in `LatticeTree/Dictionary.lean`, and the result to
cite is `ncard_setOf_isOptimalAt_eq_localFactor` there, which has no hypothesis. -/
def TreeDictionary (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (t₁ t₂ : LocusType) (w₁ w₂ : ℕ) (D₁ D₂ : ℤ_[p]),
    matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁ → IsFundamentalAt p D₁ t₁ →
    matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂ → IsFundamentalAt p D₂ t₂ →
    (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0 →
    ∃ A₁ A₂ : Set (LatticeVertex p), HasLocus τ₁ t₁ w₁ A₁ ∧ HasLocus τ₂ t₂ w₂ A₂ ∧
      InPosition (latticeTree p) t₁ A₁ w₁ t₂ A₂ w₂ (τ₁ * τ₂ - τ₂ * τ₁).det.valuation

/-- **The count of simultaneous optimal embeddings, given the dictionary at `p`**
(Corollary 2 with Theorem B): the number of vertices of the lattice tree at which
`ℤ_p[τ₁]` and `ℤ_p[τ₂]` are both optimally embedded is
`localFactor p t₁ w₁ t₂ w₂ (v_p(m))`, where `m = det (τ₁ τ₂ − τ₂ τ₁)`. -/
theorem ncard_setOf_isOptimalAt_eq_localFactor_of_treeDictionary (h : TreeDictionary p)
    {D₁ D₂ : ℤ_[p]} (hd₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁)
    (hD₁ : IsFundamentalAt p D₁ t₁) (hd₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂)
    (hD₂ : IsFundamentalAt p D₂ t₂) (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0) :
    {v | IsOptimalAt τ₁ v ∧ IsOptimalAt τ₂ v}.ncard =
      localFactor p t₁ w₁ t₂ w₂ (τ₁ * τ₂ - τ₂ * τ₁).det.valuation := by
  obtain ⟨A₁, A₂, h₁, h₂, hpos⟩ := h τ₁ τ₂ t₁ t₂ w₁ w₂ D₁ D₂ hd₁ hD₁ hd₂ hD₂ hm
  exact ncard_setOf_isOptimalAt_eq_localFactor_of_inPosition h₁ h₂ hpos

end QuadraticOrder
