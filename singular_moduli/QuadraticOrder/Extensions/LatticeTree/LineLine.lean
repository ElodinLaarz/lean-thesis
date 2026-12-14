import QuadraticOrder.Extensions.LatticeTree.Diagonal
import QuadraticOrder.Extensions.LatticeTree.HeightLocus
import QuadraticOrder.Extensions.Tree.LocusCriterion

/-!
# Two lines of the lattice tree that meet: the number of their common vertices

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
The last case of the relative position of the loci of two matrices `τ₁, τ₂ ∈ M₂(ℤ_p)`
(Definition 1 of `proofs/q-3-0-1.md`): both discriminants are split at `p`, so both loci
are lines of the lattice tree.  If the lines meet, they have exactly
`v_p(m) - 2 (w₁ + w₂) + 1` common vertices, where `m = det (τ₁ τ₂ - τ₂ τ₁)`.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`, section "Two lines":
(7.1)–(7.6), (7.9) and the proof of the proposition.

**This file defines** (in the namespace `QuadraticOrder`):

* `IsBasisAt G u n` — the matrix `G` is a basis at the vertex `u`, of exponent `n`:
  `G = p^e g_u U` with `U` unimodular and `n = level u + 2 e`
* `rayMatrix p j`, `swapMatrix p` — the matrices `Δ_j = diag(p^j, 1)` and
  `S = !![0, 1; 1, 0]`

**and proves:**

* `isBasisAt_basis_mul`, `IsBasisAt.mul_right`, `IsBasisAt.exists_nbr`,
  `IsBasisAt.height_eq` — (7.1), (7.2), (7.3)
* `IsBasisAt.exists_ray` — (7.4): the ray of vertices with bases `G Δ_j`
* `HasForm.isScalarMod_conj_rayMatrix` — (7.5); `HasForm.content_conj_rayMatrix`,
  `HasForm.content_conj_rayMatrix_of_right`, `HasForm.content_conj_rayMatrix_of_left` —
  the content in the three cases of (7.4)
* `HasForm.conj_swapMatrix` — (7.6)
* `IsBasisAt.height_eq_of_ray`, `IsBasisAt.height_eq_of_ray_of_right`,
  `IsBasisAt.height_eq_of_ray_of_left`, `IsBasisAt.height_eq_iff_of_ray` — the heights
  along a ray, in the three cases of (7.4)
* `exists_int_seq_of_rays` — two rays from one vertex make a bi-infinite sequence
* `exists_hasForm_localMatrix_of_height_eq`, `HasForm.exists_conj_of_isUnit_det` — the
  primitive form at a vertex of the locus, and after a unimodular change of basis
* `ncard_heightLocus_inter_of_line_line` — the proposition

**Proof strategy.** As in the companion.  At a common vertex `v` the matrix `τ₁` is
diagonalized (`HasForm.exists_conj_diagonal`, `LatticeTree/Diagonal.lean`), which gives a
basis `G` at `v`.  The vertices `z_j` with bases `G Δ_j` and `G S Δ_j` are not built from
their lattices: `IsBasisAt.exists_ray` chooses step by step a neighbour at which
`G Δ_{j+1}` is a basis (`LatticeVertex.exists_nbr_basis_eq`).  That the `z_j` are
pairwise distinct is read off the heights of the auxiliary matrix `σ` of the companion,
so the statement "a lattice determines its vertex" is not needed.  The line of `τ₁` is
then `{z_j}` by `IsLocus.range_eq_of_line`, the heights of `τ₂` at the `z_j` come from
(7.4), and `v_p(m)` from (7.8) (`det_conj_mul_conj_sub`, `det_mul_sub_mul_of_diagonal`).

**Divergence from thesis.** Not in the thesis.  The exponent `n` of a basis is carried
as an argument of `IsBasisAt` instead of being defined as `v_p(det G)`.

**Status.** WP-N (N6b) proved.
-/

namespace QuadraticOrder

open Matrix LatticeVertex SimpleGraph

/-! ### Two rays make a bi-infinite sequence -/

/-- Two sequences `r`, `r'` of vertices of a graph, indexed by `ℕ`, with `r 0 = r' 0` and
consecutive terms adjacent, are the two halves of a sequence `z` indexed by `ℤ` with
consecutive terms adjacent: `z j = r j` and `z (-j) = r' j` for `j ≥ 0`. -/
theorem exists_int_seq_of_rays {V : Type*} {G : SimpleGraph V} {r r' : ℕ → V}
    (h0 : r 0 = r' 0) (hadj : ∀ j, G.Adj (r j) (r (j + 1)))
    (hadj' : ∀ j, G.Adj (r' j) (r' (j + 1))) :
    ∃ z : ℤ → V, (∀ j : ℕ, z j = r j) ∧ (∀ j : ℕ, z (-(j : ℤ)) = r' j) ∧
      ∀ i, G.Adj (z i) (z (i + 1)) := by
  obtain ⟨z, hz, hz'⟩ : ∃ z : ℤ → V, (∀ n : ℕ, z n = r n) ∧ ∀ n : ℕ, z (-(n : ℤ)) = r' n := by
    refine ⟨fun i => if 0 ≤ i then r i.toNat else r' i.natAbs, fun n => by simp, fun n => ?_⟩
    rcases n with _ | n
    · simp [h0]
    · have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      simp only [hneg, if_false, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨z, hz, hz', fun i => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · -- `i = n ≥ 0`: a step of `r`
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, hz, hz]
    exact hadj n
  · rcases n with _ | n
    · -- `i = 0`: the first step of `r`
      rw [show -((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by omega,
        show -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by omega, hz, hz]
      exact hadj 0
    · -- `i = -(n + 1)`: a step of `r'`, backwards
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -((n : ℕ) : ℤ) by omega, hz', hz']
      exact (hadj' n).symm

variable {p : ℕ} [Fact p.Prime]

/-! ### (7.1)–(7.3): bases at a vertex -/

/-- The matrix `G` is a **basis at the vertex `u`, of exponent `n`**
(`proofs/thm-tree-dictionary.md`, section "Two lines"): `G = p^e g_u U` with `U`
unimodular and `n = level u + 2 e`.  Its columns are then a basis of the lattice
`p^e L(u)`, and `n = v_p(det G)`. -/
def IsBasisAt (G : Matrix (Fin 2) (Fin 2) ℤ_[p]) (u : LatticeVertex p) (n : ℕ) : Prop :=
  ∃ (e : ℕ) (U : Matrix (Fin 2) (Fin 2) ℤ_[p]), IsUnit U.det ∧ u.level + 2 * e = n ∧
    G = (p : ℤ_[p]) ^ e • (u.basis * U)

variable {G κ τ N : Matrix (Fin 2) (Fin 2) ℤ_[p]} {u : LatticeVertex p} {n c : ℕ}
  {A B C : ℤ_[p]}

/-- For a unimodular `κ`, the matrix `g_v κ` is a basis at `v` of exponent `level v`. -/
theorem isBasisAt_basis_mul (v : LatticeVertex p) (hκ : IsUnit κ.det) :
    IsBasisAt (v.basis * κ) v v.level :=
  ⟨0, κ, hκ, rfl, by rw [pow_zero, one_smul]⟩

/-- **(7.1) of `proofs/thm-tree-dictionary.md`.**  If `G` is a basis at `u` of exponent
`n` and `κ` is unimodular, then `G κ` is a basis at `u` of exponent `n`. -/
theorem IsBasisAt.mul_right (h : IsBasisAt G u n) (hκ : IsUnit κ.det) :
    IsBasisAt (G * κ) u n := by
  obtain ⟨e, U, hU, hn, rfl⟩ := h
  exact ⟨e, U * κ, by rw [det_mul]; exact hU.mul hκ, hn,
    by rw [smul_mul_assoc, Matrix.mul_assoc]⟩

/-- **(7.2) of `proofs/thm-tree-dictionary.md`.**  If `G` is a basis at `u` of exponent
`n`, then `G E_∞` is a basis, of exponent `n + 1`, at a neighbour `ν_P(u)` of `u`.  This
is (1.4). -/
theorem IsBasisAt.exists_nbr (h : IsBasisAt G u n) :
    ∃ P, IsBasisAt (G * dirMatrix none) (u.nbr P) (n + 1) := by
  obtain ⟨e, U, hU, hn, hG⟩ := h
  obtain ⟨P, e', k', hk', hlev, h'⟩ := u.exists_nbr_basis_eq hG hU
  exact ⟨P, e', k', hk', by omega, h'⟩

/-- **(7.3) of `proofs/thm-tree-dictionary.md`.**  If `G` is a basis at `u` of exponent
`n` and `τ` is not scalar, then `h_τ(u) = cont(adj(G) τ G) - n`.  This is (2.2). -/
theorem IsBasisAt.height_eq (hτ : ∃ k, ¬ IsScalarMod τ k) (h : IsBasisAt G u n) :
    height τ u = (content (G.adjugate * τ * G) : ℤ) - n := by
  obtain ⟨e, U, hU, hn, hG⟩ := h
  rw [height_eq_of_basis hτ u hG hU, ← hn]
  push_cast
  ring

/-! ### The matrices `Δ_j` and `S` -/

/-- The matrix `Δ_j = diag(p^j, 1)` (`proofs/thm-tree-dictionary.md`, section "Two
lines"): multiplying a basis `(b₁, b₂)` on the right by it gives `(p^j b₁, b₂)`. -/
noncomputable def rayMatrix (p : ℕ) [Fact p.Prime] (j : ℕ) : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![(p : ℤ_[p]) ^ j, 0; 0, 1]

/-- The matrix `S` that exchanges the two basis vectors. -/
noncomputable def swapMatrix (p : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![0, 1; 1, 0]

/-- `Δ_0 = 1`. -/
theorem rayMatrix_zero : rayMatrix p 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rayMatrix]

/-- `Δ_{j+1} = Δ_j E_∞`. -/
theorem rayMatrix_succ (j : ℕ) : rayMatrix p (j + 1) = rayMatrix p j * dirMatrix none := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [rayMatrix, dirMatrix, pow_succ]

/-- `S` is unimodular: `det S = -1`. -/
theorem isUnit_det_swapMatrix : IsUnit (swapMatrix p).det := by
  simp [swapMatrix, det_fin_two_of]

/-- Substituting a product: `adj(g k) τ (g k) = adj(k) (adj(g) τ g) k`. -/
theorem conj_mul_eq_conj_conj (g k τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    (g * k).adjugate * τ * (g * k) = k.adjugate * (g.adjugate * τ * g) * k := by
  rw [adjugate_mul_distrib]
  simp only [Matrix.mul_assoc]

/-! ### (7.4): rays -/

/-- **(7.4) of `proofs/thm-tree-dictionary.md`: the ray.**  Let `G` be a basis at `u` of
exponent `n`.  There are vertices `r 0 = u`, `r 1`, `r 2`, … such that `G Δ_j` is a basis
at `r j` of exponent `n + j`, and `r j`, `r (j + 1)` are adjacent, for every `j`. -/
theorem IsBasisAt.exists_ray (h : IsBasisAt G u n) :
    ∃ r : ℕ → LatticeVertex p, r 0 = u ∧
      (∀ j, IsBasisAt (G * rayMatrix p j) (r j) (n + j)) ∧
      ∀ j, (latticeTree p).Adj (r j) (r (j + 1)) := by
  -- the step, by (7.2): `G Δ_{j+1} = (G Δ_j) E_∞` is a basis at a neighbour
  have step : ∀ (j : ℕ) (x : {x : LatticeVertex p // IsBasisAt (G * rayMatrix p j) x (n + j)}),
      ∃ y : {y : LatticeVertex p // IsBasisAt (G * rayMatrix p (j + 1)) y (n + (j + 1))},
        (latticeTree p).Adj x.1 y.1 := by
    rintro j ⟨x, hx⟩
    obtain ⟨P, hP⟩ := hx.exists_nbr
    exact ⟨⟨x.nbr P, by rwa [rayMatrix_succ, ← Matrix.mul_assoc, ← add_assoc]⟩, x.adj_nbr P⟩
  choose f hf using step
  have base : IsBasisAt (G * rayMatrix p 0) u (n + 0) := by
    rw [rayMatrix_zero, Matrix.mul_one]
    exact h
  -- the recursion: each vertex is carried with the proof that `G Δ_j` is a basis at it
  let r : ∀ j, {x : LatticeVertex p // IsBasisAt (G * rayMatrix p j) x (n + j)} := fun j =>
    Nat.rec ⟨u, base⟩ (fun j x => f j x) j
  exact ⟨fun j => (r j).1, rfl, fun j => (r j).2, fun j => hf j (r j)⟩

/-! ### (7.5), (7.6): the form in the bases `G Δ_j` and `G S` -/

/-- **(7.5) of `proofs/thm-tree-dictionary.md`.**  If the form of `N` is `p^c (A, B, C)`,
the form of `adj(Δ_j) N Δ_j` is `p^c (p^(2j) A, p^j B, C)`; so this matrix is scalar
modulo `p^(c+i)` if and only if `p^i` divides `p^(2j) A`, `p^j B` and `C`. -/
theorem HasForm.isScalarMod_conj_rayMatrix (h : HasForm N c A B C) (j i : ℕ) :
    IsScalarMod ((rayMatrix p j).adjugate * N * rayMatrix p j) (c + i) ↔
      (p : ℤ_[p]) ^ i ∣ (p : ℤ_[p]) ^ (2 * j) * A ∧ (p : ℤ_[p]) ^ i ∣ (p : ℤ_[p]) ^ j * B ∧
        (p : ℤ_[p]) ^ i ∣ C := by
  have e10 : ((rayMatrix p j).adjugate * N * rayMatrix p j) 1 0 =
      (p : ℤ_[p]) ^ c * ((p : ℤ_[p]) ^ (2 * j) * A) := by
    rw [conj_apply_one_zero, h.apply_one_zero, h.apply_diag, h.apply_zero_one]
    simp only [rayMatrix, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have ed : ((rayMatrix p j).adjugate * N * rayMatrix p j) 1 1 -
      ((rayMatrix p j).adjugate * N * rayMatrix p j) 0 0 =
      (p : ℤ_[p]) ^ c * ((p : ℤ_[p]) ^ j * B) := by
    rw [conj_apply_diag, h.apply_one_zero, h.apply_diag, h.apply_zero_one]
    simp only [rayMatrix, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have e01 : ((rayMatrix p j).adjugate * N * rayMatrix p j) 0 1 = -((p : ℤ_[p]) ^ c * C) := by
    rw [conj_apply_zero_one, h.apply_one_zero, h.apply_diag, h.apply_zero_one]
    simp only [rayMatrix, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  rw [IsScalarMod, e10, ed, e01, dvd_neg, pow_add_dvd_pow_mul_iff, pow_add_dvd_pow_mul_iff,
    pow_add_dvd_pow_mul_iff]

/-- **(7.6) of `proofs/thm-tree-dictionary.md`.**  If `(A, B, C)` is the primitive form
of `N`, with content `c`, then `(C, B, A)` is the primitive form of `adj(S) N S`, with the
same content: exchanging the basis vectors exchanges `x` and `y` in the form. -/
theorem HasForm.conj_swapMatrix (h : HasForm N c A B C) :
    HasForm ((swapMatrix p).adjugate * N * swapMatrix p) c C B A := by
  refine ⟨?_, ?_, ?_, fun ⟨h1, h2, h3⟩ => h.primitive ⟨h3, h2, h1⟩⟩
  · rw [conj_apply_one_zero, h.apply_zero_one]
    simp only [swapMatrix, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  · rw [conj_apply_diag, h.apply_diag]
    simp only [swapMatrix, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  · rw [conj_apply_zero_one, h.apply_one_zero]
    simp only [swapMatrix, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    ring

/-- **(7.4), first case: the content.**  Let `(A, B, C)` be the primitive form of `N`,
with content `c` and `p ∤ B² - 4 A C`.  If `i ≤ j`, `p^i ∣ C`, and `i = j` or
`p^(i+1) ∤ C`, then `adj(Δ_j) N Δ_j` has content `c + i`. -/
theorem HasForm.content_conj_rayMatrix (h : HasForm N c A B C)
    (hΔ : ¬ (p : ℤ_[p]) ∣ B ^ 2 - 4 * A * C) {i j : ℕ} (hij : i ≤ j)
    (hC : (p : ℤ_[p]) ^ i ∣ C) (hC' : i < j → ¬ (p : ℤ_[p]) ^ (i + 1) ∣ C) :
    content ((rayMatrix p j).adjugate * N * rayMatrix p j) = c + i := by
  -- `p^i` divides `p^(2j) A`, `p^j B` and `C`
  refine content_eq_of ((h.isScalarMod_conj_rayMatrix j i).mpr ⟨?_, ?_, hC⟩) ?_
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hij) _
  · -- if `p^(i+1)` divided them, then `i = j`, so `p ∣ B`, and `p ∣ C`: `p ∣ B² - 4AC`
    rw [add_assoc, h.isScalarMod_conj_rayMatrix]
    rintro ⟨-, h2, h3⟩
    rcases hij.lt_or_eq with hlt | rfl
    · exact hC' hlt h3
    · have hB : (p : ℤ_[p]) ∣ B := by
        rwa [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ natCast_prime_ne_zero)] at h2
      have hC1 : (p : ℤ_[p]) ∣ C := (dvd_pow_self _ (Nat.succ_ne_zero i)).trans h3
      exact hΔ (dvd_sub (dvd_pow hB two_ne_zero) (hC1.mul_left _))

/-- **(7.4), second case: the content.**  If the primitive form of `N` is `(0, 0, C)`,
with content `c`, then `adj(Δ_j) N Δ_j` has content `c`: its form is `p^c (0, 0, C)`,
and `C` is a unit. -/
theorem HasForm.content_conj_rayMatrix_of_right (h : HasForm N c 0 0 C) (j : ℕ) :
    content ((rayMatrix p j).adjugate * N * rayMatrix p j) = c := by
  refine content_eq_of (k := c + 0) ((h.isScalarMod_conj_rayMatrix j 0).mpr ?_) ?_
  · simp
  · rw [add_assoc, h.isScalarMod_conj_rayMatrix]
    rintro ⟨-, -, h3⟩
    exact h.primitive ⟨dvd_zero _, dvd_zero _, by simpa using h3⟩

/-- **(7.4), third case: the content.**  If the primitive form of `N` is `(A, 0, 0)`,
with content `c`, then `adj(Δ_j) N Δ_j` has content `c + 2 j`: its form is
`p^c (p^(2j) A, 0, 0)`, and `A` is a unit. -/
theorem HasForm.content_conj_rayMatrix_of_left (h : HasForm N c A 0 0) (j : ℕ) :
    content ((rayMatrix p j).adjugate * N * rayMatrix p j) = c + 2 * j := by
  refine content_eq_of ((h.isScalarMod_conj_rayMatrix j (2 * j)).mpr ?_) ?_
  · simp
  · rw [add_assoc, h.isScalarMod_conj_rayMatrix]
    rintro ⟨h1, -, -⟩
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ natCast_prime_ne_zero)] at h1
    exact h.primitive ⟨h1, dvd_zero _, dvd_zero _⟩

/-! ### (7.4): the heights along a ray -/

/-- **(7.4) of `proofs/thm-tree-dictionary.md`, first case.**  Let `G Δ_j` be a basis at
`r` of exponent `n + j`, and let the form of `τ` in the basis `G` be `p^c (A, B, C)` with
`(A, B, C)` primitive and `p ∤ B² - 4 A C`.  If `i ≤ j`, `p^i ∣ C`, and `i = j` or
`p^(i+1) ∤ C`, then `h_τ(r) = c - n - (j - i)`. -/
theorem IsBasisAt.height_eq_of_ray (hτ : ∃ k, ¬ IsScalarMod τ k) {r : LatticeVertex p}
    {j : ℕ} (hr : IsBasisAt (G * rayMatrix p j) r (n + j))
    (h : HasForm (G.adjugate * τ * G) c A B C) (hΔ : ¬ (p : ℤ_[p]) ∣ B ^ 2 - 4 * A * C)
    {i : ℕ} (hij : i ≤ j) (hC : (p : ℤ_[p]) ^ i ∣ C)
    (hC' : i < j → ¬ (p : ℤ_[p]) ^ (i + 1) ∣ C) :
    height τ r = (c : ℤ) + i - (n + j) := by
  rw [hr.height_eq hτ, conj_mul_eq_conj_conj, h.content_conj_rayMatrix hΔ hij hC hC']
  push_cast
  ring

/-- **(7.4) of `proofs/thm-tree-dictionary.md`, second case.**  Let `G Δ_j` be a basis at
`r` of exponent `n + j`.  If the form of `τ` in the basis `G` is `p^c (0, 0, C)` with `C`
a unit, then `h_τ(r) = c - n - j`. -/
theorem IsBasisAt.height_eq_of_ray_of_right (hτ : ∃ k, ¬ IsScalarMod τ k)
    {r : LatticeVertex p} {j : ℕ} (hr : IsBasisAt (G * rayMatrix p j) r (n + j))
    (h : HasForm (G.adjugate * τ * G) c 0 0 C) : height τ r = (c : ℤ) - (n + j) := by
  rw [hr.height_eq hτ, conj_mul_eq_conj_conj, h.content_conj_rayMatrix_of_right]
  push_cast
  ring

/-- **(7.4) of `proofs/thm-tree-dictionary.md`, third case.**  Let `G Δ_j` be a basis at
`r` of exponent `n + j`.  If the form of `τ` in the basis `G` is `p^c (A, 0, 0)` with `A`
a unit, then `h_τ(r) = c - n + j`. -/
theorem IsBasisAt.height_eq_of_ray_of_left (hτ : ∃ k, ¬ IsScalarMod τ k)
    {r : LatticeVertex p} {j : ℕ} (hr : IsBasisAt (G * rayMatrix p j) r (n + j))
    (h : HasForm (G.adjugate * τ * G) c A 0 0) : height τ r = (c : ℤ) + j - n := by
  rw [hr.height_eq hτ, conj_mul_eq_conj_conj, h.content_conj_rayMatrix_of_left]
  push_cast
  ring

/-- **The vertices of a ray at the height of its origin**
(`proofs/thm-tree-dictionary.md`, "Two lines", the heights of `τ₂`).  Let `G Δ_j` be a
basis at `r` of exponent `n + j`, and let the form of `τ` in the basis `G` be
`p^c (A, B, C)` with `(A, B, C)` primitive, `p ∤ B² - 4 A C` and `C ≠ 0`.  Then
`h_τ(r) = c - n - (j - min(j, v_p(C)))`; so `h_τ(r) = c - n` if and only if
`j ≤ v_p(C)`. -/
theorem IsBasisAt.height_eq_iff_of_ray (hτ : ∃ k, ¬ IsScalarMod τ k) {r : LatticeVertex p}
    {j : ℕ} (hr : IsBasisAt (G * rayMatrix p j) r (n + j))
    (h : HasForm (G.adjugate * τ * G) c A B C) (hΔ : ¬ (p : ℤ_[p]) ∣ B ^ 2 - 4 * A * C)
    (hC0 : C ≠ 0) : height τ r = (c : ℤ) - n ↔ j ≤ C.valuation := by
  -- the first case of (7.4) with `i = min(j, v_p(C))`
  have key := hr.height_eq_of_ray hτ h hΔ (i := min j C.valuation) (min_le_left _ _)
    ((pow_dvd_iff_le_valuation hC0 _).mpr (min_le_right _ _))
    (fun hlt => by rw [pow_dvd_iff_le_valuation hC0]; omega)
  rw [key]
  omega

/-! ### The forms at a vertex of the locus -/

variable {D : ℤ_[p]} {t : LocusType} {w : ℕ} {v : LatticeVertex p}

/-- **The primitive form at a vertex of the locus.**  Let `τ` have discriminant
`p^(2w) D`, with `D` fundamental at `p`, and let `h_τ(v) = w`.  Then the content of `N_v`
is `level v + w`, and the discriminant of the primitive form of `τ` at `v` is `D`, by
(2.3). -/
theorem exists_hasForm_localMatrix_of_height_eq
    (hd : matrixDisc τ = (p : ℤ_[p]) ^ (2 * w) * D) (hD : IsFundamentalAt p D t)
    (hv : height τ v = w) :
    ∃ A B C : ℤ_[p], HasForm (localMatrix τ v) (v.level + w) A B C ∧
      B ^ 2 - 4 * A * C = D := by
  obtain ⟨k, A, B, C, h⟩ :=
    exists_hasForm_localMatrix (exists_not_isScalarMod_of_isFundamentalAt hd hD) v
  obtain rfl : k = v.level + w := by
    have := h.height_eq
    omega
  refine ⟨A, B, C, h, ?_⟩
  -- (2.3): `p^(2 level) p^(2w) D = p^(2 (level + w)) (B² - 4AC)`
  have key := h.disc_localMatrix
  rw [hd] at key
  refine mul_left_cancel₀ (pow_ne_zero (2 * (v.level + w)) natCast_prime_ne_zero) ?_
  rw [← key, ← mul_assoc, ← pow_add, mul_add]

/-- **A unimodular change of basis.**  Let `(A, B, C)` be the primitive form of `N`, with
content `c`, and let `κ` be unimodular.  Then `adj(κ) N κ` has a primitive form
`(A', B', C')` with the same content `c`, and `B'² - 4 A' C' = (det κ)² (B² - 4 A C)`, by
(2.1). -/
theorem HasForm.exists_conj_of_isUnit_det (h : HasForm N c A B C) (hκ : IsUnit κ.det) :
    ∃ A' B' C' : ℤ_[p], HasForm (κ.adjugate * N * κ) c A' B' C' ∧
      B' ^ 2 - 4 * A' * C' = κ.det ^ 2 * (B ^ 2 - 4 * A * C) := by
  -- the content is the same
  have hs : IsScalarMod (κ.adjugate * N * κ) c :=
    (isScalarMod_conj_iff hκ N c).mpr h.isScalarMod
  have hns : ¬ IsScalarMod (κ.adjugate * N * κ) (c + 1) := fun h' =>
    h.not_isScalarMod_succ ((isScalarMod_conj_iff hκ N _).mp h')
  obtain ⟨A', B', C', h'⟩ := exists_hasForm ⟨c + 1, hns⟩
  rw [content_eq_of hs hns] at h'
  refine ⟨A', B', C', h', ?_⟩
  -- the discriminant is multiplied by `(det κ)²`
  have e := h'.matrixDisc_eq
  rw [matrixDisc_conj, h.matrixDisc_eq] at e
  refine mul_left_cancel₀ (pow_ne_zero (2 * c) natCast_prime_ne_zero) ?_
  linear_combination (-1 : ℤ_[p]) * e

/-! ### The proposition -/

variable {τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]} {w₁ w₂ : ℕ} {D₁ D₂ : ℤ_[p]}

/-- **Two lines that meet** (`proofs/thm-tree-dictionary.md`, section "Two lines").  Let
`τ₁, τ₂ ∈ M₂(ℤ_p)` have discriminants `p^(2 w_i) D_i` with `D_i` fundamental at `p` of
type `L`, and let `m = det (τ₁ τ₂ - τ₂ τ₁) ≠ 0`.  If the lines `{h_{τ₁} = w₁}` and
`{h_{τ₂} = w₂}` of the lattice tree have a common vertex, then `v_p(m) ≥ 2 (w₁ + w₂)` and
they have exactly `v_p(m) - 2 (w₁ + w₂) + 1` common vertices. -/
theorem ncard_heightLocus_inter_of_line_line
    (hd₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁) (hD₁ : IsFundamentalAt p D₁ .line)
    (hd₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂) (hD₂ : IsFundamentalAt p D₂ .line)
    (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0)
    (hne : (heightLocus τ₁ w₁ ∩ heightLocus τ₂ w₂).Nonempty) :
    2 * (w₁ + w₂) ≤ (τ₁ * τ₂ - τ₂ * τ₁).det.valuation ∧
      (heightLocus τ₁ w₁ ∩ heightLocus τ₂ w₂).ncard =
        (τ₁ * τ₂ - τ₂ * τ₁).det.valuation - 2 * (w₁ + w₂) + 1 := by
  -- a common vertex `v`, of level `n`; `N_i = adj(g_v) τ_i g_v` has content `n + w_i`
  -- and its primitive form has discriminant `D_i`
  obtain ⟨v, hv₁, hv₂⟩ := hne
  rw [mem_heightLocus] at hv₁ hv₂
  have hτ₁ := exists_not_isScalarMod_of_isFundamentalAt hd₁ hD₁
  have hτ₂ := exists_not_isScalarMod_of_isFundamentalAt hd₂ hD₂
  obtain ⟨A₁, B₁, C₁, hf₁, hΔ₁⟩ := exists_hasForm_localMatrix_of_height_eq hd₁ hD₁ hv₁
  obtain ⟨A₂, B₂, C₂, hf₂, hΔ₂⟩ := exists_hasForm_localMatrix_of_height_eq hd₂ hD₂ hv₂
  -- the basis: `κ` diagonalizes `N₁` by (7.7), `G = g_v κ`, and `M_i = adj(G) τ_i G` has
  -- the form `p^(n + w₁) (0, β, 0)`, resp. `p^(n + w₂) (A, B, C)`
  obtain ⟨κ, β, hκ, hM₁⟩ := hf₁.exists_conj_diagonal (hΔ₁ ▸ hD₁)
  obtain ⟨A, B, C, hM₂, hΔ⟩ := hf₂.exists_conj_of_isUnit_det hκ
  set G : Matrix (Fin 2) (Fin 2) ℤ_[p] := v.basis * κ with hG
  have hGb : IsBasisAt G v v.level := isBasisAt_basis_mul v hκ
  have hGS : IsBasisAt (G * swapMatrix p) v v.level := hGb.mul_right isUnit_det_swapMatrix
  have e₁ : G.adjugate * τ₁ * G = κ.adjugate * localMatrix τ₁ v * κ :=
    conj_mul_eq_conj_conj _ _ _
  have e₂ : G.adjugate * τ₂ * G = κ.adjugate * localMatrix τ₂ v * κ :=
    conj_mul_eq_conj_conj _ _ _
  rw [← e₁] at hM₁
  rw [← e₂] at hM₂
  have hβ : ¬ (p : ℤ_[p]) ∣ β := fun h => hM₁.primitive ⟨dvd_zero _, h, dvd_zero _⟩
  have hβ0 : β ≠ 0 := fun h => hβ (h ▸ dvd_zero _)
  have hκ0 : κ.det ≠ 0 := hκ.ne_zero
  -- `B² - 4AC = (det κ)² D₂` is a unit
  have hΔu : ¬ (p : ℤ_[p]) ∣ B ^ 2 - 4 * A * C := by
    rw [hΔ, hΔ₂]
    intro h
    rcases PadicInt.prime_p.dvd_mul.mp h with h | h
    · exact (isUnit_iff_not_dvd _).mp (hκ.pow 2) h
    · exact hD₂.not_dvd_of_line h
  -- the valuation of `m`, by (7.8): `(det G)⁴ m = -p^(2c₁ + 2c₂) β² A C`
  have h10 : (G.adjugate * τ₁ * G) 1 0 = 0 := by rw [hM₁.apply_one_zero, mul_zero]
  have h01 : (G.adjugate * τ₁ * G) 0 1 = 0 := by rw [hM₁.apply_zero_one, mul_zero, neg_zero]
  have hdet : G.det ^ 4 * (τ₁ * τ₂ - τ₂ * τ₁).det =
      ((p : ℤ_[p]) ^ (v.level + w₁) * β) ^ 2 * (-((p : ℤ_[p]) ^ (v.level + w₂) * C)) *
        ((p : ℤ_[p]) ^ (v.level + w₂) * A) := by
    rw [← det_conj_mul_conj_sub, det_mul_sub_mul_of_diagonal h10 h01, hM₁.apply_diag,
      hM₂.apply_zero_one, hM₂.apply_one_zero]
  have hGdet2 : G.det ^ 2 = (p : ℤ_[p]) ^ (2 * v.level) * κ.det ^ 2 := by
    rw [hG, det_mul, mul_pow, det_basis_sq]
  -- cancel `p^(4n)`: `-(det κ)⁴ m = p^(2 (w₁ + w₂)) β² A C`
  have key : (-(κ.det ^ 4)) * (τ₁ * τ₂ - τ₂ * τ₁).det =
      (p : ℤ_[p]) ^ (2 * (w₁ + w₂)) * (β ^ 2 * (A * C)) := by
    refine mul_left_cancel₀ (pow_ne_zero (4 * v.level) natCast_prime_ne_zero) ?_
    rw [show G.det ^ 4 = (G.det ^ 2) ^ 2 by ring, hGdet2] at hdet
    linear_combination (-1 : ℤ_[p]) * hdet
  have hu0 : -(κ.det ^ 4) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 4 hκ0)
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [zero_mul, mul_zero, mul_zero] at key
    exact hm ((mul_eq_zero.mp key).resolve_left hu0)
  have hC0 : C ≠ 0 := by
    rintro rfl
    rw [mul_zero, mul_zero, mul_zero] at key
    exact hm ((mul_eq_zero.mp key).resolve_left hu0)
  -- (7.9): `v_p(m) = 2 (w₁ + w₂) + v_p(A) + v_p(C)`, since `det κ` and `β` are units
  have hval : (τ₁ * τ₂ - τ₂ * τ₁).det.valuation =
      2 * (w₁ + w₂) + (A.valuation + C.valuation) := by
    have hu : ¬ (p : ℤ_[p]) ∣ -(κ.det ^ 4) := by
      rw [dvd_neg]
      exact (isUnit_iff_not_dvd _).mp (hκ.pow 4)
    have h1 := congrArg PadicInt.valuation key
    rwa [PadicInt.valuation_mul hu0 hm, valuation_eq_zero_of_not_dvd hu, zero_add,
      PadicInt.valuation_p_pow_mul _ _ (mul_ne_zero (pow_ne_zero 2 hβ0) (mul_ne_zero hA0 hC0)),
      PadicInt.valuation_mul (pow_ne_zero 2 hβ0) (mul_ne_zero hA0 hC0), PadicInt.valuation_pow,
      valuation_eq_zero_of_not_dvd hβ, mul_zero, zero_add, PadicInt.valuation_mul hA0 hC0]
      at h1
  -- the line: a ray `r` for `G` and a ray `r'` for `G S`, glued at `v`
  obtain ⟨r, hr0, hrB, hrA⟩ := hGb.exists_ray
  obtain ⟨r', hr'0, hr'B, hr'A⟩ := hGS.exists_ray
  obtain ⟨z, hz, hz', hzadj⟩ := exists_int_seq_of_rays (hr0.trans hr'0.symm) hrA hr'A
  -- the forms in the basis `G S`, by (7.6)
  have hM₁' : HasForm ((G * swapMatrix p).adjugate * τ₁ * (G * swapMatrix p))
      (v.level + w₁) 0 β 0 := by
    rw [conj_mul_eq_conj_conj]
    exact hM₁.conj_swapMatrix
  have hM₂' : HasForm ((G * swapMatrix p).adjugate * τ₂ * (G * swapMatrix p))
      (v.level + w₂) C B A := by
    rw [conj_mul_eq_conj_conj]
    exact hM₂.conj_swapMatrix
  -- the heights of `τ₁`: the first case of (7.4) with `i = j`; every `z_j` is on `A₁`
  have hβΔ : ¬ (p : ℤ_[p]) ∣ β ^ 2 - 4 * 0 * 0 := by
    intro h
    rw [mul_zero, sub_zero] at h
    exact hβ (PadicInt.prime_p.dvd_of_dvd_pow h)
  have h1 : ∀ i, height τ₁ (z i) = w₁ := by
    intro i
    obtain ⟨j, rfl | rfl⟩ := i.eq_nat_or_neg
    · rw [hz, (hrB j).height_eq_of_ray hτ₁ hM₁ hβΔ le_rfl (dvd_zero _)
        (fun h => absurd h (lt_irrefl _))]
      push_cast
      ring
    · rw [hz', (hr'B j).height_eq_of_ray hτ₁ hM₁' hβΔ le_rfl (dvd_zero _)
        (fun h => absurd h (lt_irrefl _))]
      push_cast
      ring
  -- the `z_j` are distinct: the matrix `σ = G E adj(G)`, `E = !![0, 1; 0, 0]`, has the
  -- form `p^(2n) (0, 0, -(det κ)²)` in the basis `G`, and `h_σ(z_j) = n - j`
  set E : Matrix (Fin 2) (Fin 2) ℤ_[p] := !![0, 1; 0, 0] with hE
  set σ : Matrix (Fin 2) (Fin 2) ℤ_[p] := G * E * G.adjugate
  have hσG : G.adjugate * σ * G = G.det ^ 2 • E := by
    calc G.adjugate * (G * E * G.adjugate) * G
        = (G.adjugate * G) * E * (G.adjugate * G) := by simp only [Matrix.mul_assoc]
      _ = G.det ^ 2 • E := by
        rw [adjugate_mul]
        simp [smul_smul, pow_two]
  have hκ2 : ¬ (p : ℤ_[p]) ∣ -(κ.det ^ 2) := by
    rw [dvd_neg]
    exact (isUnit_iff_not_dvd _).mp (hκ.pow 2)
  have hσf : HasForm (G.adjugate * σ * G) (2 * v.level) 0 0 (-(κ.det ^ 2)) := by
    refine ⟨?_, ?_, ?_, fun ⟨_, _, h⟩ => hκ2 h⟩
    · rw [hσG]
      simp [hE]
    · rw [hσG]
      simp [hE]
    · rw [hσG, hGdet2]
      simp [hE]
  have hσns : ∃ k, ¬ IsScalarMod σ k :=
    ⟨2 * v.level + 1, fun h => hσf.not_isScalarMod_succ (h.conj G)⟩
  have hσf' : HasForm ((G * swapMatrix p).adjugate * σ * (G * swapMatrix p))
      (2 * v.level) (-(κ.det ^ 2)) 0 0 := by
    rw [conj_mul_eq_conj_conj]
    exact hσf.conj_swapMatrix
  have hσz : ∀ i, height σ (z i) = (v.level : ℤ) - i := by
    intro i
    obtain ⟨j, rfl | rfl⟩ := i.eq_nat_or_neg
    · -- the second case of (7.4)
      rw [hz, (hrB j).height_eq_of_ray_of_right hσns hσf]
      push_cast
      ring
    · -- the third case of (7.4)
      rw [hz', (hr'B j).height_eq_of_ray_of_left hσns hσf']
      push_cast
      ring
  have hinj : Function.Injective z := by
    intro i i' h
    have h' := hσz i
    rw [h, hσz i'] at h'
    omega
  -- the line is `A₁`: a bi-infinite path inside a line is the whole line
  have hrange : Set.range z = heightLocus τ₁ w₁ :=
    IsLocus.range_eq_of_line latticeTree_isTree (isLocus_heightLocus hd₁ hD₁) z hinj hzadj
      (by rintro _ ⟨i, rfl⟩; exact h1 i)
  -- the heights of `τ₂`: `z_j ∈ A₂` if and only if `-v_p(A) ≤ j ≤ v_p(C)`
  have hΔu' : ¬ (p : ℤ_[p]) ∣ B ^ 2 - 4 * C * A := by
    rwa [show B ^ 2 - 4 * C * A = B ^ 2 - 4 * A * C by ring]
  have h2 : ∀ i, height τ₂ (z i) = w₂ ↔ -(A.valuation : ℤ) ≤ i ∧ i ≤ C.valuation := by
    intro i
    have hw : (w₂ : ℤ) = ((v.level + w₂ : ℕ) : ℤ) - v.level := by
      push_cast
      ring
    obtain ⟨j, rfl | rfl⟩ := i.eq_nat_or_neg
    · rw [hz, hw, (hrB j).height_eq_iff_of_ray hτ₂ hM₂ hΔu hC0]
      omega
    · rw [hz', hw, (hr'B j).height_eq_iff_of_ray hτ₂ hM₂' hΔu' hA0]
      omega
  -- conclusion: `A₁ ∩ A₂ = {z_j : -v_p(A) ≤ j ≤ v_p(C)}`, and the `z_j` are distinct
  have hset : heightLocus τ₁ w₁ ∩ heightLocus τ₂ w₂ =
      z '' Set.Icc (-(A.valuation : ℤ)) C.valuation := by
    ext x
    constructor
    · rintro ⟨hx₁, hx₂⟩
      rw [← hrange] at hx₁
      obtain ⟨i, rfl⟩ := hx₁
      exact ⟨i, (h2 i).mp hx₂, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨h1 i, (h2 i).mpr hi⟩
  refine ⟨by omega, ?_⟩
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_eq_toFinset_card',
    Set.toFinset_Icc, Int.card_Icc, hval]
  omega

end QuadraticOrder
