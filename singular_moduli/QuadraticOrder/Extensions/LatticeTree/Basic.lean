import ForMathlib.Combinatorics.SimpleGraph.Tree.Rooted
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-!
# The lattice tree: sublattices of `ℤ_p²` with cyclic quotient

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
The tree of `PGL₂(ℚ_p)` in which Theorem B of `proofs/q-3-0-1.md` counts, in the rooted
model: the vertices at distance `n` from `ℤ_p²` are the points of `ℙ¹(ℤ/p^n)`.

**Human-readable companion.** `proofs/infra-lattice-tree.md`: the definition of the
lattice tree and statement (2).

**This file defines** (in the namespace `QuadraticOrder`):

* `LatticeVertex p` — the vertices: `fin n a` with `a : ZMod (p ^ n)`, of level `n`, the
  point `[a : 1]` of `ℙ¹(ℤ/p^n)`; `inf n b` with `b : ZMod (p ^ n)`, of level `n + 1`,
  the point `[1 : p b]` of `ℙ¹(ℤ/p^(n+1))`
* `LatticeVertex.level`, `LatticeVertex.root` (`fin 0 0`), `LatticeVertex.parent`
* `zmodPowReduce p n` — the reduction `ℤ/p^(n+1) → ℤ/p^n`
* `latticeTree p` — the graph of the parent map

**and proves:**

* `isRooted_latticeTree`, `latticeTree_isTree`, `latticeTree_dist_root` — it is a tree,
  and the distance from the root is the level
* `ncard_zmodPowReduce_fibre` — the fibres of the reduction have `p` elements
* `LatticeVertex.children_root`, `LatticeVertex.children_fin_succ`,
  `LatticeVertex.children_inf` — the children of each vertex
* `ncard_neighborSet_latticeTree` — every vertex has `p + 1` neighbours
* `LatticeVertex.setOf_level_eq_zero`, `LatticeVertex.ncard_setOf_level_eq` — there are
  `p ^ (n + 1) + p ^ n` vertices of level `n + 1`, and one of level `0`

**Proof strategy.** As in the companion: the data `level`, `parent`, `root` satisfy
`SimpleGraph.IsRooted`, which gives the tree and the distance to the root
(`ForMathlib/Combinatorics/SimpleGraph/Tree/Rooted.lean`); the neighbours of a vertex are
its parent and its children, and the children are the images of a fibre of the reduction
(`p` elements, a coset of the kernel) or, for the root, all `fin 1 a` and `inf 0 b`.

**Divergence from thesis.** Not in the thesis.  There is no constructor for the root: it
is `fin 0 0`, the only vertex `fin 0 a`, because `ZMod (p ^ 0)` has one element.  The
index of `inf` is the level minus one.  The value of `parent` on the root is the root
and is never used.  The statements about counts ask for `p ≠ 0` only, not for a prime.

**Status.** WP-N (N5) proved.
-/

namespace QuadraticOrder

open SimpleGraph

/-! ### Vertices and the reduction map -/

/-- The **vertices of the lattice tree** (`proofs/infra-lattice-tree.md`, Definition):
the points of the projective lines over the rings `ℤ/p^n`, `n ≥ 0`.  `fin n a` is the
point `[a : 1]` over `ℤ/p^n`; `inf n b` is the point `[1 : p b]` over `ℤ/p^(n+1)`, where
`p b` depends only on `b` modulo `p^n`.  They stand for the sublattices
`{(x, y) : x ≡ a y mod p^n}` and `{(x, y) : y ≡ p b x mod p^(n+1)}` of `ℤ_p²`
(`LatticeVertex.lattice`). -/
inductive LatticeVertex (p : ℕ) : Type
  /-- The point `[a : 1]` of the projective line over `ℤ/p^n`. -/
  | fin (n : ℕ) (a : ZMod (p ^ n)) : LatticeVertex p
  /-- The point `[1 : p b]` of the projective line over `ℤ/p^(n+1)`. -/
  | inf (n : ℕ) (b : ZMod (p ^ n)) : LatticeVertex p

/-- The **reduction** `ℤ/p^(n+1) → ℤ/p^n`, a ring homomorphism. -/
def zmodPowReduce (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod (p ^ n) :=
  ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))

/-- The reduction `ℤ/p^(n+1) → ℤ/p^n` is `ZMod.cast`. -/
theorem zmodPowReduce_apply (p n : ℕ) (a : ZMod (p ^ (n + 1))) :
    zmodPowReduce p n a = a.cast :=
  rfl

/-- The reduction `ℤ/p^(n+1) → ℤ/p^n` is surjective. -/
theorem zmodPowReduce_surjective (p n : ℕ) : Function.Surjective (zmodPowReduce p n) :=
  ZMod.castHom_surjective _

/-- **Statement (2) of `proofs/infra-lattice-tree.md`, the fibres.**  Every fibre of the
reduction `ℤ/p^(n+1) → ℤ/p^n` has `p` elements: it is a coset of the kernel, and the
kernel has `p^(n+1) / p^n` elements. -/
theorem ncard_zmodPowReduce_fibre {p : ℕ} [NeZero p] (n : ℕ) (a : ZMod (p ^ n)) :
    {a' | zmodPowReduce p n a' = a}.ncard = p := by
  set f : ZMod (p ^ (n + 1)) →+ ZMod (p ^ n) := (zmodPowReduce p n).toAddMonoidHom with hf
  have hsurj : Function.Surjective f := zmodPowReduce_surjective p n
  -- the kernel has `p` elements: `#ker · #image = #(ℤ/p^(n+1))`
  have hker : Nat.card f.ker = p := by
    have h1 := f.ker.card_mul_index
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
      Nat.card_zmod, Nat.card_zmod] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (NeZero.pos p) n) (h1.trans (pow_succ' p n))
  -- the fibre over the image of `a₀` is `a₀ + ker`
  obtain ⟨a₀, rfl⟩ := hsurj a
  have : {a' | zmodPowReduce p n a' = f a₀} = (fun k => a₀ + k) '' (f.ker : Set _) := by
    ext a'
    simp only [Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe, AddMonoidHom.mem_ker]
    constructor
    · intro h
      exact ⟨a' - a₀, by rw [map_sub, sub_eq_zero]; exact h, by ring⟩
    · rintro ⟨k, hk, rfl⟩
      change f (a₀ + k) = f a₀
      rw [map_add, hk, add_zero]
  rw [this, Set.ncard_image_of_injective _ (add_right_injective a₀)]
  exact hker

namespace LatticeVertex

variable {p : ℕ}

/-! ### Level, root, parent -/

/-- The **level** of a vertex: `n` for `fin n a`, and `n + 1` for `inf n b`.  It is the
exponent `n` for which the quotient of `ℤ_p²` by the lattice is `ℤ/p^n`. -/
def level : LatticeVertex p → ℕ
  | fin n _ => n
  | inf n _ => n + 1

/-- The **root**: the only vertex of level `0`.  It stands for the lattice `ℤ_p²`. -/
def root : LatticeVertex p := fin 0 0

/-- The **parent** of a vertex: its reduction modulo `p^(level - 1)`.  The parent of
`inf 0 b` is the root; the value at the root is the root and is not used. -/
def parent : LatticeVertex p → LatticeVertex p
  | fin 0 a => fin 0 a
  | fin (n + 1) a => fin n (zmodPowReduce p n a)
  | inf 0 _ => root
  | inf (n + 1) b => inf n (zmodPowReduce p n b)

/-- The level drops by one under the parent map. -/
theorem level_parent (v : LatticeVertex p) (hv : v.level ≠ 0) :
    v.parent.level + 1 = v.level := by
  rcases v with ⟨_ | n, a⟩ | ⟨_ | n, b⟩
  · exact absurd rfl hv
  · rfl
  · rfl
  · rfl

/-- Every vertex `fin 0 a` is the root: `ℤ/p^0` is the zero ring. -/
theorem fin_zero_eq_root (a : ZMod (p ^ 0)) : fin 0 a = root := by
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
  exact congrArg (fin 0) (Subsingleton.elim _ _)

/-- The root is the only vertex of level `0`. -/
theorem eq_root_of_level_eq_zero (v : LatticeVertex p) (hv : v.level = 0) : v = root := by
  rcases v with ⟨n, a⟩ | ⟨n, b⟩
  · obtain rfl : n = 0 := hv
    exact fin_zero_eq_root a
  · exact absurd hv (Nat.succ_ne_zero n)

/-- `a ↦ fin n a` is injective. -/
theorem fin_injective (n : ℕ) : Function.Injective (fin (p := p) n) := fun a a' h => by
  simpa using h

/-- `b ↦ inf n b` is injective. -/
theorem inf_injective (n : ℕ) : Function.Injective (inf (p := p) n) := fun a a' h => by
  simpa using h

end LatticeVertex

open LatticeVertex

variable {p : ℕ}

/-! ### The tree -/

/-- The **lattice tree** `T_p` (`proofs/infra-lattice-tree.md`, Definition): two vertices
are adjacent when one is the parent of the other.  It is the tree of `PGL₂(ℚ_p)`, seen
from the vertex `ℤ_p²`. -/
def latticeTree (p : ℕ) : SimpleGraph (LatticeVertex p) :=
  SimpleGraph.ofParent level parent level_parent

/-- The lattice tree is the graph of the parent map, with root `fin 0 0`. -/
theorem isRooted_latticeTree : (latticeTree p).IsRooted level parent root :=
  isRooted_ofParent _ rfl eq_root_of_level_eq_zero

/-- Adjacency in the lattice tree: one of the two vertices has positive level and the
other is its parent. -/
theorem latticeTree_adj_iff (v w : LatticeVertex p) :
    (latticeTree p).Adj v w ↔
      (v.level ≠ 0 ∧ v.parent = w) ∨ (w.level ≠ 0 ∧ w.parent = v) :=
  Iff.rfl

/-- **Statement (2) of `proofs/infra-lattice-tree.md`.**  The lattice tree is a tree. -/
theorem latticeTree_isTree : (latticeTree p).IsTree :=
  isRooted_latticeTree.isTree

/-- **Statement (2) of `proofs/infra-lattice-tree.md`.**  In the lattice tree the
distance from the root to a vertex is the level of the vertex. -/
theorem latticeTree_dist_root (v : LatticeVertex p) :
    (latticeTree p).dist root v = v.level :=
  isRooted_latticeTree.dist_root v

namespace LatticeVertex

/-! ### Children -/

/-- The children of the root are the `p` vertices `fin 1 a` and the vertex `inf 0 0`. -/
theorem children_root :
    {w : LatticeVertex p | w.level ≠ 0 ∧ w.parent = root} =
      Set.range (fin 1) ∪ Set.range (inf 0) := by
  ext w
  constructor
  · rintro ⟨hw, hp⟩
    rcases w with ⟨_ | m, a'⟩ | ⟨_ | m, b⟩
    · exact absurd rfl hw
    · -- `fin (m + 1) a'` has parent `fin m _`: so `m = 0`
      simp only [parent, root, fin.injEq] at hp
      obtain ⟨rfl, -⟩ := hp
      exact Or.inl ⟨a', rfl⟩
    · exact Or.inr ⟨b, rfl⟩
    · -- the parent of `inf (m + 1) b` is not of the form `fin _ _`
      simp [parent, root] at hp
  · rintro (⟨a', rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨Nat.succ_ne_zero _, fin_zero_eq_root _⟩
    · exact ⟨Nat.succ_ne_zero _, rfl⟩

/-- The children of `fin (n + 1) a` are the `fin (n + 2) a'` with `a'` reducing to `a`. -/
theorem children_fin_succ (n : ℕ) (a : ZMod (p ^ (n + 1))) :
    {w : LatticeVertex p | w.level ≠ 0 ∧ w.parent = fin (n + 1) a} =
      fin (n + 2) '' {a' | zmodPowReduce p (n + 1) a' = a} := by
  ext w
  constructor
  · rintro ⟨hw, hp⟩
    rcases w with ⟨_ | m, a'⟩ | ⟨_ | m, b⟩
    · exact absurd rfl hw
    · simp only [parent, fin.injEq] at hp
      obtain ⟨rfl, hp⟩ := hp
      exact ⟨a', eq_of_heq hp, rfl⟩
    · simp [parent, root] at hp
    · simp [parent] at hp
  · rintro ⟨a', ha', rfl⟩
    exact ⟨Nat.succ_ne_zero _, congrArg (fin (n + 1)) ha'⟩

/-- The children of `inf n b` are the `inf (n + 1) b'` with `b'` reducing to `b`. -/
theorem children_inf (n : ℕ) (b : ZMod (p ^ n)) :
    {w : LatticeVertex p | w.level ≠ 0 ∧ w.parent = inf n b} =
      inf (n + 1) '' {b' | zmodPowReduce p n b' = b} := by
  ext w
  constructor
  · rintro ⟨hw, hp⟩
    rcases w with ⟨_ | m, a'⟩ | ⟨_ | m, b'⟩
    · exact absurd rfl hw
    · simp [parent] at hp
    · simp [parent, root] at hp
    · simp only [parent, inf.injEq] at hp
      obtain ⟨rfl, hp⟩ := hp
      exact ⟨b', eq_of_heq hp, rfl⟩
  · rintro ⟨b', hb', rfl⟩
    exact ⟨Nat.succ_ne_zero _, congrArg (inf n) hb'⟩

/-! ### The number of vertices of a given level -/

/-- The root is the only vertex of level `0`, as an equality of sets. -/
theorem setOf_level_eq_zero : {v : LatticeVertex p | v.level = 0} = {root} := by
  ext v
  exact ⟨eq_root_of_level_eq_zero v, fun h => h ▸ rfl⟩

/-- The vertices of level `n + 1` are the `fin (n + 1) a` and the `inf n b`. -/
theorem setOf_level_eq_succ (n : ℕ) :
    {v : LatticeVertex p | v.level = n + 1} =
      Set.range (fin (n + 1)) ∪ Set.range (inf n) := by
  ext v
  constructor
  · intro hv
    rcases v with ⟨m, a⟩ | ⟨m, b⟩
    · obtain rfl : m = n + 1 := hv
      exact Or.inl ⟨a, rfl⟩
    · obtain rfl : m = n := Nat.succ_injective hv
      exact Or.inr ⟨b, rfl⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩) <;> rfl

/-- A vertex `fin n a` is never a vertex `inf m b`. -/
theorem disjoint_range_fin_range_inf (n m : ℕ) :
    Disjoint (Set.range (fin (p := p) n)) (Set.range (inf m)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  cases hb

/-- **Statement (2) of `proofs/infra-lattice-tree.md`, the levels.**  There are
`p ^ (n + 1) + p ^ n` vertices of level `n + 1`: the cardinality of the projective line
over `ℤ/p^(n+1)`. -/
theorem ncard_setOf_level_eq [NeZero p] (n : ℕ) :
    {v : LatticeVertex p | v.level = n + 1}.ncard = p ^ (n + 1) + p ^ n := by
  rw [setOf_level_eq_succ, Set.ncard_union_eq (disjoint_range_fin_range_inf _ _)
      (Set.finite_range _) (Set.finite_range _),
    Set.ncard_range_of_injective (fin_injective _),
    Set.ncard_range_of_injective (inf_injective _), Nat.card_zmod, Nat.card_zmod]

end LatticeVertex

/-! ### Regularity -/

/-- **Statement (2) of `proofs/infra-lattice-tree.md`, regularity.**  Every vertex of the
lattice tree has exactly `p + 1` neighbours: the root has `p + 1` children, and every
other vertex has a parent and `p` children.  This is the hypothesis of Theorem B
(`ncard_setOf_distTo_eq_localFactor`). -/
theorem ncard_neighborSet_latticeTree [NeZero p] (v : LatticeVertex p) :
    ((latticeTree p).neighborSet v).ncard = p + 1 := by
  rcases v with ⟨_ | n, a⟩ | ⟨n, b⟩
  · -- the root: no parent, children `fin 1 a` (`p` of them) and `inf 0 b` (one)
    rw [fin_zero_eq_root, isRooted_latticeTree.ncard_neighborSet
        (by rw [children_root]; exact (Set.finite_range _).union (Set.finite_range _)),
      children_root, Set.ncard_union_eq (disjoint_range_fin_range_inf _ _)
        (Set.finite_range _) (Set.finite_range _),
      Set.ncard_range_of_injective (fin_injective _),
      Set.ncard_range_of_injective (inf_injective _), Nat.card_zmod, Nat.card_zmod,
      if_pos (show (root (p := p)).level = 0 from rfl)]
    ring
  · -- `fin (n + 1) a`: a parent, and a fibre of the reduction as children
    have hfin : {a' | zmodPowReduce p (n + 1) a' = a}.Finite := Set.toFinite _
    rw [isRooted_latticeTree.ncard_neighborSet
        (by rw [children_fin_succ]; exact hfin.image _),
      children_fin_succ, Set.ncard_image_of_injective _ (fin_injective _),
      ncard_zmodPowReduce_fibre,
      if_neg (show (fin (n + 1) a).level ≠ 0 from Nat.succ_ne_zero _)]
    ring
  · -- `inf n b`: the same
    have hfin : {b' | zmodPowReduce p n b' = b}.Finite := Set.toFinite _
    rw [isRooted_latticeTree.ncard_neighborSet
        (by rw [children_inf]; exact hfin.image _),
      children_inf, Set.ncard_image_of_injective _ (inf_injective _),
      ncard_zmodPowReduce_fibre, if_neg (show (inf n b).level ≠ 0 from Nat.succ_ne_zero _)]
    ring

end QuadraticOrder
