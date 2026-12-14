import QuadraticOrder.Extensions.LatticeTree.LineLine
import QuadraticOrder.Extensions.LatticeTree.Position

/-!
# The dictionary between optimal embeddings and distances, and the count

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Corollary 2 of `proofs/q-3-0-1.md` in the rooted lattice tree: for two matrices
`τ₁, τ₂ ∈ M₂(ℤ_p)` of discriminants `p^(2 w_i) D_i`, with `D_i` fundamental at `p` of type
`t_i`, and with `m = det (τ₁ τ₂ - τ₂ τ₁) ≠ 0`, the number of vertices of the lattice tree
at which both `ℤ_p[τ₁]` and `ℤ_p[τ₂]` are optimally embedded is
`localFactor p t₁ w₁ t₂ w₂ (v_p(m))`.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`, Theorem 3 (the conclusion
of Step 6).

**This file proves** (in the namespace `QuadraticOrder`):

* `inPosition_heightLocus_valuation` — the loci `heightLocus τ₁ w₁`, `heightLocus τ₂ w₂`
  are in the position prescribed by `v_p(m)`, in every case
* `treeDictionary` — the statement `TreeDictionary p`, for every prime `p`
* `ncard_setOf_isOptimalAt_eq_localFactor` — the count of the simultaneous optimal
  embeddings, with no hypothesis left

**Proof strategy.** Assembly only.  The position is `inPosition_heightLocus`
(`LatticeTree/Position.lean`), whose one hypothesis — the number of common vertices of
two lines that meet — is `ncard_heightLocus_inter_of_line_line`
(`LatticeTree/LineLine.lean`).  The dictionary for one matrix is `hasLocus_heightLocus`
(`LatticeTree/HeightLocus.lean`), and the count given the dictionary is
`ncard_setOf_isOptimalAt_eq_localFactor_of_treeDictionary` (`LatticeTree/Optimal.lean`).

**Divergence from thesis.** Not in the thesis.

**Status.** WP-N (N6c) proved.
-/

namespace QuadraticOrder

open SimpleGraph LatticeVertex Matrix

variable {p : ℕ} [Fact p.Prime] {τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]} {D₁ D₂ : ℤ_[p]}
  {t₁ t₂ : LocusType} {w₁ w₂ : ℕ}

/-- **The position of the loci of two matrices** (`proofs/thm-tree-dictionary.md`,
Theorem 3).  Let `τ₁, τ₂ ∈ M₂(ℤ_p)` have discriminants `p^(2 w_i) D_i`, with `D_i`
fundamental at `p` of type `t_i`, and let `m = det (τ₁ τ₂ - τ₂ τ₁) ≠ 0`.  Then the loci
`{h_{τ₁} = w₁}` and `{h_{τ₂} = w₂}` of the lattice tree are in the position prescribed by
`v_p(m)`: disjoint at distance `w₁ + w₂ - v_p(m)/2` when `v_p(m) < 2 (w₁ + w₂)`, with
exactly one common vertex when `v_p(m) = 2 (w₁ + w₂)`, and otherwise equal, nested, or
two lines with `v_p(m) - 2 (w₁ + w₂) + 1` common vertices, according to the types. -/
theorem inPosition_heightLocus_valuation
    (hd₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁) (hD₁ : IsFundamentalAt p D₁ t₁)
    (hd₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂) (hD₂ : IsFundamentalAt p D₂ t₂)
    (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0) :
    InPosition (latticeTree p) t₁ (heightLocus τ₁ w₁) w₁ t₂ (heightLocus τ₂ w₂) w₂
      (τ₁ * τ₂ - τ₂ * τ₁).det.valuation := by
  refine inPosition_heightLocus hd₁ hD₁ hd₂ hD₂ hm fun h₁ h₂ hne => ?_
  subst h₁ h₂
  exact (ncard_heightLocus_inter_of_line_line hd₁ hD₁ hd₂ hD₂ hm hne).2

/-- **The dictionary between optimal embeddings and distances**
(`proofs/thm-tree-dictionary.md`, Theorems 2 and 3): the statement `TreeDictionary p`
holds for every prime `p`.  The locus of a matrix `τ` of discriminant `p^(2w) D` is the
set `heightLocus τ w` of the vertices at which its height is `w`. -/
theorem treeDictionary (p : ℕ) [Fact p.Prime] : TreeDictionary p :=
  fun τ₁ τ₂ _ _ w₁ w₂ _ _ hd₁ hD₁ hd₂ hD₂ hm =>
    ⟨heightLocus τ₁ w₁, heightLocus τ₂ w₂, hasLocus_heightLocus hd₁ hD₁,
      hasLocus_heightLocus hd₂ hD₂, inPosition_heightLocus_valuation hd₁ hD₁ hd₂ hD₂ hm⟩

/-- **The count of simultaneous optimal embeddings** (`proofs/thm-tree-dictionary.md`,
Theorem 3; Corollary 2 of `proofs/q-3-0-1.md` with Theorem B).  Let `τ₁, τ₂ ∈ M₂(ℤ_p)`
have discriminants `p^(2 w_i) D_i`, with `D_i` fundamental at `p` of type `t_i`, and let
`m = det (τ₁ τ₂ - τ₂ τ₁) ≠ 0`.  Then the number of vertices of the lattice tree at which
`ℤ_p[τ₁]` and `ℤ_p[τ₂]` are both optimally embedded is
`localFactor p t₁ w₁ t₂ w₂ (v_p(m))`. -/
theorem ncard_setOf_isOptimalAt_eq_localFactor
    (hd₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁) (hD₁ : IsFundamentalAt p D₁ t₁)
    (hd₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂) (hD₂ : IsFundamentalAt p D₂ t₂)
    (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0) :
    {v | IsOptimalAt τ₁ v ∧ IsOptimalAt τ₂ v}.ncard =
      localFactor p t₁ w₁ t₂ w₂ (τ₁ * τ₂ - τ₂ * τ₁).det.valuation :=
  ncard_setOf_isOptimalAt_eq_localFactor_of_treeDictionary (treeDictionary p) hd₁ hD₁ hd₂ hD₂ hm

end QuadraticOrder
