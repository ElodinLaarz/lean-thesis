import QuadraticOrder.Extensions.LatticeTree.Basis
import QuadraticOrder.Extensions.LatticeTree.Optimal

/-!
# The height of a matrix at a vertex of the lattice tree, and the step formula

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Step 2 of the proof of the dictionary between optimal embeddings and distances: the
height `h_τ(v)` of a matrix `τ ∈ M₂(ℤ_p)` at a vertex `v`, and its value at the
neighbours of `v` in terms of the primitive binary form of `τ` at `v`.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`, Step 2: (2.1)–(2.5).

**This file defines** (in the namespace `QuadraticOrder`):

* `IsScalarMod N k` — the matrix `N` is scalar modulo `p^k`: `p^k` divides the
  coefficients `N 1 0`, `N 1 1 - N 0 0`, `-N 0 1` of the form `z ↦ det (z | N z)`
* `content N` — the largest such `k`, for a non-scalar `N`
* `localMatrix τ v` — the matrix `N_v = adj(g_v) τ g_v`
* `height τ v : ℤ` — the height `cont(N_v) - level v`
* `HasForm N k A B C` — `(A, B, C)` is the primitive form of `N` and `k` its content
* `dirVal A B C P`, `dirDer A B C P`, `dirThd A B C P` — the value of the form `(A, B, C)`
  at a direction `P`, its derivative there, and the third coefficient

**and proves:**

* `conj_apply_one_zero`, `conj_apply_diag`, `conj_apply_zero_one`, `IsScalarMod.conj`,
  `isScalarMod_conj_iff`, `isScalarMod_pow_smul`, `matrixDisc_conj` — (2.1): the form of
  `adj(g) N g`, and what follows for "scalar modulo `p^k`" and for the discriminant
* `content_eq_of`, `isScalarMod_content`, `eq_zero_of_forall_pow_dvd`,
  `exists_not_isScalarMod_of_ne_smul_one`, `exists_not_isScalarMod_of_matrixDisc_ne_zero`,
  `exists_not_isScalarMod_localMatrix` — the content exists for a non-scalar matrix, and
  `N_v` is not scalar when `τ` is not
* `height_eq_of_basis` — (2.2): the height computed in another basis of a multiple of
  the lattice
* `exists_hasForm`, `HasForm.content_eq`, `HasForm.matrixDisc_eq`,
  `exists_hasForm_localMatrix`, `matrixDisc_localMatrix`, `HasForm.disc_localMatrix` —
  the primitive form at `v` and (2.3)
* `dirDer_sq_sub`, `dvd_of_dvd_dir` — (2.4), and primitivity at a direction
* `height_nbr_eq`, `height_nbr_of_not_dvd`, `height_nbr_of_dvd`, `height_nbr_of_sq_dvd` —
  (2.5): the step formula `h(ν_P(v)) = h(v) + e_P - 1`

**Proof strategy.** As in the companion.  Matrices are used instead of forms, so that
composition of substitutions is multiplication of matrices: the form of `N` is read off
its entries, and substituting `g` is `N ↦ adj(g) N g`.  The content is not computed with
valuations; it is characterized by "`N` is scalar modulo `p^k` and not modulo
`p^(k+1)`" (`content_eq_of`).

**Divergence from thesis.** Not in the thesis.  `content N` is `0` for a scalar matrix
`N`; every statement that uses it assumes that `N` is not scalar, in the form
`∃ k, ¬ IsScalarMod N k`.

**Status.** WP-N (N6a) proved.
-/

namespace QuadraticOrder

open Matrix LatticeVertex

variable {p : ℕ} [Fact p.Prime]

/-- `p ≠ 0` in `ℤ_p`. -/
theorem natCast_prime_ne_zero : (p : ℤ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

/-- `p^(k+j) ∣ p^k x` if and only if `p^j ∣ x`. -/
theorem pow_add_dvd_pow_mul_iff (k j : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ (k + j) ∣ (p : ℤ_[p]) ^ k * x ↔ (p : ℤ_[p]) ^ j ∣ x := by
  rw [pow_add]
  exact mul_dvd_mul_iff_left (pow_ne_zero k natCast_prime_ne_zero)

/-- An element of `ℤ_p` divisible by every power of `p` is zero. -/
theorem eq_zero_of_forall_pow_dvd {x : ℤ_[p]} (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ x) : x = 0 := by
  by_contra hx
  have h1 := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).mp
    (Ideal.mem_span_singleton.mpr (h _))
  omega

/-! ### (2.1): scalar modulo `p^k`, and change of basis -/

/-- The matrix `N` is **scalar modulo `p^k`**: `N ∈ ℤ_p + p^k M₂(ℤ_p)`.  Equivalently
`p^k` divides the three coefficients `(A, B, C) = (N 1 0, N 1 1 - N 0 0, -N 0 1)` of the
binary form `q_N(z) = det (z | N z)` (`proofs/thm-tree-dictionary.md`, Step 2). -/
def IsScalarMod (N : Matrix (Fin 2) (Fin 2) ℤ_[p]) (k : ℕ) : Prop :=
  (p : ℤ_[p]) ^ k ∣ N 1 0 ∧ (p : ℤ_[p]) ^ k ∣ N 1 1 - N 0 0 ∧ (p : ℤ_[p]) ^ k ∣ N 0 1

variable {N : Matrix (Fin 2) (Fin 2) ℤ_[p]} {k j : ℕ}

/-- Every matrix is scalar modulo `p^0`. -/
theorem isScalarMod_zero (N : Matrix (Fin 2) (Fin 2) ℤ_[p]) : IsScalarMod N 0 := by
  simp [IsScalarMod]

/-- A matrix that is scalar modulo `p^k` is scalar modulo `p^j` for `j ≤ k`. -/
theorem IsScalarMod.mono (h : IsScalarMod N k) (hjk : j ≤ k) : IsScalarMod N j :=
  ⟨(pow_dvd_pow _ hjk).trans h.1, (pow_dvd_pow _ hjk).trans h.2.1,
    (pow_dvd_pow _ hjk).trans h.2.2⟩

/-- **(2.1), the coefficient `A`.**  The form of `adj(g) N g` is `q_N ∘ g`: its first
coefficient is `q_N` at the first column of `g`. -/
theorem conj_apply_one_zero (g N : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    (g.adjugate * N * g) 1 0 =
      g 0 0 ^ 2 * N 1 0 + g 0 0 * g 1 0 * (N 1 1 - N 0 0) - g 1 0 ^ 2 * N 0 1 := by
  simp only [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one]
  ring

/-- **(2.1), the coefficient `B`.**  The middle coefficient of `q_N ∘ g`. -/
theorem conj_apply_diag (g N : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    (g.adjugate * N * g) 1 1 - (g.adjugate * N * g) 0 0 =
      2 * g 0 0 * g 0 1 * N 1 0 + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * (N 1 1 - N 0 0) -
        2 * g 1 0 * g 1 1 * N 0 1 := by
  simp only [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one]
  ring

/-- **(2.1), the coefficient `C`.**  The last coefficient of `q_N ∘ g` is `q_N` at the
second column of `g`; the entry `0 1` is its negative. -/
theorem conj_apply_zero_one (g N : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    (g.adjugate * N * g) 0 1 =
      -(g 0 1 ^ 2 * N 1 0) - g 0 1 * g 1 1 * (N 1 1 - N 0 0) + g 1 1 ^ 2 * N 0 1 := by
  simp only [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one]
  ring

/-- **(2.1).**  If `N` is scalar modulo `p^k`, so is `adj(g) N g`, for every matrix `g`. -/
theorem IsScalarMod.conj (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) (h : IsScalarMod N k) :
    IsScalarMod (g.adjugate * N * g) k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [conj_apply_one_zero]
    exact dvd_sub (dvd_add (h1.mul_left _) (h2.mul_left _)) (h3.mul_left _)
  · rw [conj_apply_diag]
    exact dvd_sub (dvd_add (h1.mul_left _) (h2.mul_left _)) (h3.mul_left _)
  · rw [conj_apply_zero_one]
    exact dvd_add (dvd_sub (dvd_neg.mpr (h1.mul_left _)) (h2.mul_left _)) (h3.mul_left _)

/-- A unit multiple of `N` is scalar modulo `p^k` exactly when `N` is. -/
theorem isScalarMod_unit_smul {u : ℤ_[p]} (hu : IsUnit u) (N : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (k : ℕ) : IsScalarMod (u • N) k ↔ IsScalarMod N k := by
  simp only [IsScalarMod, smul_apply, smul_eq_mul, ← mul_sub, hu.dvd_mul_left]

/-- **(2.1).**  `p^j N` is scalar modulo `p^(k+j)` if and only if `N` is scalar modulo
`p^k`. -/
theorem isScalarMod_pow_smul (N : Matrix (Fin 2) (Fin 2) ℤ_[p]) (j k : ℕ) :
    IsScalarMod ((p : ℤ_[p]) ^ j • N) (k + j) ↔ IsScalarMod N k := by
  simp only [IsScalarMod, smul_apply, smul_eq_mul, ← mul_sub, add_comm k j,
    pow_add_dvd_pow_mul_iff]

/-- `g (adj(g) N g) adj(g) = (det g)² N`, written with `adj(adj(g)) = g`: conjugating
back. -/
theorem conj_adjugate_conj (g N : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    g.adjugate.adjugate * (g.adjugate * N * g) * g.adjugate = g.det ^ 2 • N := by
  have h : g.adjugate.adjugate = g := by
    rw [adjugate_adjugate _ (by simp)]
    simp
  rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc,
    mul_adjugate]
  simp [smul_smul, pow_two]

/-- **(2.1).**  For a unimodular `g`, the matrix `adj(g) N g` is scalar modulo `p^k` if
and only if `N` is. -/
theorem isScalarMod_conj_iff {g : Matrix (Fin 2) (Fin 2) ℤ_[p]} (hg : IsUnit g.det)
    (N : Matrix (Fin 2) (Fin 2) ℤ_[p]) (k : ℕ) :
    IsScalarMod (g.adjugate * N * g) k ↔ IsScalarMod N k := by
  refine ⟨fun h => ?_, IsScalarMod.conj g⟩
  -- apply the easy direction with `adj(g)`, and cancel the unit `(det g)²`
  have h' := h.conj g.adjugate
  rwa [conj_adjugate_conj, isScalarMod_unit_smul (hg.pow 2)] at h'

/-- The discriminant in terms of the form: `disc N = B² - 4 A C` with
`(A, B, C) = (N 1 0, N 1 1 - N 0 0, -N 0 1)`. -/
theorem matrixDisc_eq (N : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    matrixDisc N = (N 1 1 - N 0 0) ^ 2 + 4 * N 1 0 * N 0 1 := by
  rw [matrixDisc, trace_fin_two, det_fin_two]
  ring

/-- **(2.1).**  `disc (adj(g) N g) = (det g)² disc N`. -/
theorem matrixDisc_conj (g N : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    matrixDisc (g.adjugate * N * g) = g.det ^ 2 * matrixDisc N := by
  rw [matrixDisc_eq, matrixDisc_eq, conj_apply_diag, conj_apply_one_zero,
    conj_apply_zero_one, det_fin_two]
  ring

/-- Substituting `c • (g k)`: `adj(c g k) τ (c g k) = c² adj(k) (adj(g) τ g) k`. -/
theorem conj_smul_mul (c : ℤ_[p]) (g k τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    (c • (g * k)).adjugate * τ * (c • (g * k)) =
      c ^ 2 • (k.adjugate * (g.adjugate * τ * g) * k) := by
  simp [adjugate_smul, adjugate_mul_distrib, Matrix.mul_assoc, smul_smul, pow_two]

/-- **(2.1), combined.**  For a unimodular `U`, the matrix `(p^e)² adj(U) N U` is scalar
modulo `p^(m + 2e)` if and only if `N` is scalar modulo `p^m`. -/
theorem isScalarMod_smul_conj_iff {U : Matrix (Fin 2) (Fin 2) ℤ_[p]} (hU : IsUnit U.det)
    (N : Matrix (Fin 2) (Fin 2) ℤ_[p]) (e m : ℕ) :
    IsScalarMod (((p : ℤ_[p]) ^ e) ^ 2 • (U.adjugate * N * U)) (m + 2 * e) ↔
      IsScalarMod N m := by
  rw [← pow_mul, mul_comm e 2, isScalarMod_pow_smul, isScalarMod_conj_iff hU]

/-! ### Content -/

open Classical in
/-- The **content** of a non-scalar matrix `N` (`proofs/thm-tree-dictionary.md`, Step 2):
the largest `k` such that `N` is scalar modulo `p^k`, that is, the largest power of `p`
dividing the form of `N`.  For a scalar matrix the value is `0`. -/
noncomputable def content (N : Matrix (Fin 2) (Fin 2) ℤ_[p]) : ℕ :=
  if h : ∃ k, ¬ IsScalarMod N (k + 1) then Nat.find h else 0

/-- The content is characterized by: `N` is scalar modulo `p^k` and not modulo
`p^(k+1)`. -/
theorem content_eq_of (h : IsScalarMod N k) (h' : ¬ IsScalarMod N (k + 1)) :
    content N = k := by
  classical
  have hex : ∃ k, ¬ IsScalarMod N (k + 1) := ⟨k, h'⟩
  rw [content, dif_pos hex, Nat.find_eq_iff]
  exact ⟨h', fun j hj => not_not.mpr (h.mono hj)⟩

/-- A non-scalar matrix `N` is scalar modulo `p^(content N)` and not modulo the next
power. -/
theorem isScalarMod_content (hN : ∃ k, ¬ IsScalarMod N k) :
    IsScalarMod N (content N) ∧ ¬ IsScalarMod N (content N + 1) := by
  classical
  have hex : ∃ k, ¬ IsScalarMod N (k + 1) := by
    obtain ⟨k, hk⟩ := hN
    rcases k with _ | k
    · exact absurd (isScalarMod_zero N) hk
    · exact ⟨k, hk⟩
  have hc : content N = Nat.find hex := by rw [content, dif_pos hex]
  rw [hc]
  refine ⟨?_, Nat.find_spec hex⟩
  rcases hfind : Nat.find hex with _ | c
  · exact isScalarMod_zero N
  · exact not_not.mp (Nat.find_min hex (hfind ▸ Nat.lt_succ_self c))

/-- A matrix that is not of the form `c • 1` is not scalar modulo some power of `p`. -/
theorem exists_not_isScalarMod_of_ne_smul_one {τ : Matrix (Fin 2) (Fin 2) ℤ_[p]}
    (hτ : ∀ c : ℤ_[p], τ ≠ c • 1) : ∃ k, ¬ IsScalarMod τ k := by
  by_contra h
  push_neg at h
  -- the three coefficients of the form are divisible by every power of `p`
  have h10 : τ 1 0 = 0 := eq_zero_of_forall_pow_dvd fun k => (h k).1
  have hd : τ 1 1 - τ 0 0 = 0 := eq_zero_of_forall_pow_dvd fun k => (h k).2.1
  have h01 : τ 0 1 = 0 := eq_zero_of_forall_pow_dvd fun k => (h k).2.2
  refine hτ (τ 0 0) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h01, sub_eq_zero.mp hd]

/-- A matrix of non-zero discriminant is not scalar modulo some power of `p`. -/
theorem exists_not_isScalarMod_of_matrixDisc_ne_zero {τ : Matrix (Fin 2) (Fin 2) ℤ_[p]}
    (hτ : matrixDisc τ ≠ 0) : ∃ k, ¬ IsScalarMod τ k := by
  by_contra h
  push_neg at h
  refine hτ (eq_zero_of_forall_pow_dvd fun k => ?_)
  obtain ⟨h1, h2, -⟩ := h k
  rw [matrixDisc_eq]
  exact dvd_add ((dvd_pow_self _ two_ne_zero).trans (pow_dvd_pow_of_dvd h2 2))
    ((h1.mul_left 4).mul_right _)

/-! ### The height -/

/-- The matrix `N_v = adj(g_v) τ g_v` (`proofs/thm-tree-dictionary.md`, Step 2):
`det g_v` times the matrix of `τ` in the basis `g_v` of the lattice of `v`. -/
noncomputable def localMatrix (τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (v : LatticeVertex p) :
    Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  v.basis.adjugate * τ * v.basis

/-- The **height** of the matrix `τ` at the vertex `v` (`proofs/thm-tree-dictionary.md`,
Step 2): `h_τ(v) = cont(N_v) - level v`, the largest `h` such that `τ` acts on the
lattice of `v` as a scalar plus `p^h` times an endomorphism.  It may be negative. -/
noncomputable def height (τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (v : LatticeVertex p) : ℤ :=
  (content (localMatrix τ v) : ℤ) - v.level

variable {τ : Matrix (Fin 2) (Fin 2) ℤ_[p]} {v : LatticeVertex p}

/-- If `τ` is not scalar, neither is `N_v`: `g_v N_v adj(g_v) = p^(2 level) τ`. -/
theorem exists_not_isScalarMod_localMatrix (hτ : ∃ k, ¬ IsScalarMod τ k)
    (v : LatticeVertex p) : ∃ k, ¬ IsScalarMod (localMatrix τ v) k := by
  obtain ⟨k, hk⟩ := hτ
  refine ⟨k + 2 * v.level, fun h => hk ?_⟩
  have h' := h.conj v.basis.adjugate
  rwa [localMatrix, conj_adjugate_conj, det_basis_sq, isScalarMod_pow_smul] at h'

/-- The height from the content: if `N_v` is scalar modulo `p^k` and not modulo
`p^(k+1)`, then `h_τ(v) = k - level v`. -/
theorem height_eq_of_isScalarMod (h : IsScalarMod (localMatrix τ v) k)
    (h' : ¬ IsScalarMod (localMatrix τ v) (k + 1)) : height τ v = (k : ℤ) - v.level := by
  rw [height, content_eq_of h h']

/-- **(2.2) of `proofs/thm-tree-dictionary.md`: the height in another basis.**  Let
`B = p^e g_v k` with `k` unimodular, a basis of the lattice `p^e L(v)`.  Then
`h_τ(v) = cont(adj(B) τ B) - (level v + 2 e)`; here `level v + 2 e = v_p(det B)`. -/
theorem height_eq_of_basis (hτ : ∃ k, ¬ IsScalarMod τ k) (v : LatticeVertex p)
    {B k : Matrix (Fin 2) (Fin 2) ℤ_[p]} {e : ℕ}
    (hB : B = (p : ℤ_[p]) ^ e • (v.basis * k)) (hk : IsUnit k.det) :
    height τ v = (content (B.adjugate * τ * B) : ℤ) - (v.level + 2 * e) := by
  obtain ⟨h1, h2⟩ := isScalarMod_content (exists_not_isScalarMod_localMatrix hτ v)
  have hc : content (B.adjugate * τ * B) = content (localMatrix τ v) + 2 * e := by
    rw [hB, conj_smul_mul]
    refine content_eq_of ((isScalarMod_smul_conj_iff hk _ e _).mpr h1) ?_
    rw [show content (localMatrix τ v) + 2 * e + 1 = content (localMatrix τ v) + 1 + 2 * e
      by ring, isScalarMod_smul_conj_iff hk]
    exact h2
  rw [hc, height]
  push_cast
  ring

/-- **(2.1) for `N_v`.**  `disc N_v = p^(2 level) disc τ`. -/
theorem matrixDisc_localMatrix (τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (v : LatticeVertex p) :
    matrixDisc (localMatrix τ v) = (p : ℤ_[p]) ^ (2 * v.level) * matrixDisc τ := by
  rw [localMatrix, matrixDisc_conj, det_basis_sq]

/-! ### The primitive form of a matrix -/

/-- **The primitive form** (`proofs/thm-tree-dictionary.md`, Step 2): the form of `N` is
`p^k (A, B, C)`, and `p` does not divide all of `A`, `B`, `C`.  Then `k` is the content
of `N`. -/
structure HasForm (N : Matrix (Fin 2) (Fin 2) ℤ_[p]) (k : ℕ) (A B C : ℤ_[p]) : Prop where
  /-- The coefficient of `x²`. -/
  apply_one_zero : N 1 0 = (p : ℤ_[p]) ^ k * A
  /-- The coefficient of `x y`. -/
  apply_diag : N 1 1 - N 0 0 = (p : ℤ_[p]) ^ k * B
  /-- The coefficient of `y²`. -/
  apply_zero_one : N 0 1 = -((p : ℤ_[p]) ^ k * C)
  /-- The form `(A, B, C)` is primitive. -/
  primitive : ¬ ((p : ℤ_[p]) ∣ A ∧ (p : ℤ_[p]) ∣ B ∧ (p : ℤ_[p]) ∣ C)

variable {A B C : ℤ_[p]}

/-- A matrix with form `p^k (A, B, C)` is scalar modulo `p^k`. -/
theorem HasForm.isScalarMod (h : HasForm N k A B C) : IsScalarMod N k :=
  ⟨⟨A, h.apply_one_zero⟩, ⟨B, h.apply_diag⟩, ⟨-C, by rw [h.apply_zero_one, mul_neg]⟩⟩

/-- A matrix with primitive form `(A, B, C)` and content `k` is not scalar modulo
`p^(k+1)`. -/
theorem HasForm.not_isScalarMod_succ (h : HasForm N k A B C) : ¬ IsScalarMod N (k + 1) := by
  rintro ⟨h1, h2, h3⟩
  rw [h.apply_one_zero, pow_add_dvd_pow_mul_iff, pow_one] at h1
  rw [h.apply_diag, pow_add_dvd_pow_mul_iff, pow_one] at h2
  rw [h.apply_zero_one, dvd_neg, pow_add_dvd_pow_mul_iff, pow_one] at h3
  exact h.primitive ⟨h1, h2, h3⟩

/-- The exponent `k` of `HasForm N k A B C` is the content of `N`. -/
theorem HasForm.content_eq (h : HasForm N k A B C) : content N = k :=
  content_eq_of h.isScalarMod h.not_isScalarMod_succ

/-- A non-scalar matrix has a primitive form. -/
theorem exists_hasForm (hN : ∃ k, ¬ IsScalarMod N k) :
    ∃ A B C : ℤ_[p], HasForm N (content N) A B C := by
  obtain ⟨⟨⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩⟩, hnot⟩ := isScalarMod_content hN
  refine ⟨A, B, -C, hA, hB, by rw [hC]; ring, fun ⟨h1, h2, h3⟩ => hnot ?_⟩
  -- if `p` divided `A`, `B`, `C`, the matrix would be scalar modulo the next power
  rw [dvd_neg] at h3
  refine ⟨?_, ?_, ?_⟩
  · rw [hA, pow_succ]
    exact mul_dvd_mul_left _ h1
  · rw [hB, pow_succ]
    exact mul_dvd_mul_left _ h2
  · rw [hC, pow_succ]
    exact mul_dvd_mul_left _ h3

/-- **(2.3), first half.**  `disc N = p^(2k) (B² - 4 A C)` for the primitive form
`(A, B, C)` of `N`. -/
theorem HasForm.matrixDisc_eq (h : HasForm N k A B C) :
    matrixDisc N = (p : ℤ_[p]) ^ (2 * k) * (B ^ 2 - 4 * A * C) := by
  rw [QuadraticOrder.matrixDisc_eq, h.apply_one_zero, h.apply_diag, h.apply_zero_one]
  ring

/-- If `τ` is not scalar, it has a primitive form at every vertex. -/
theorem exists_hasForm_localMatrix (hτ : ∃ k, ¬ IsScalarMod τ k) (v : LatticeVertex p) :
    ∃ (k : ℕ) (A B C : ℤ_[p]), HasForm (localMatrix τ v) k A B C :=
  ⟨_, exists_hasForm (exists_not_isScalarMod_localMatrix hτ v)⟩

/-- The height in terms of the content of the primitive form at `v`. -/
theorem HasForm.height_eq (h : HasForm (localMatrix τ v) k A B C) :
    height τ v = (k : ℤ) - v.level :=
  height_eq_of_isScalarMod h.isScalarMod h.not_isScalarMod_succ

/-- **(2.3) of `proofs/thm-tree-dictionary.md`.**  For the primitive form `(A, B, C)` of
`τ` at `v`, of content `k`: `p^(2 level) disc τ = p^(2k) (B² - 4 A C)`. -/
theorem HasForm.disc_localMatrix (h : HasForm (localMatrix τ v) k A B C) :
    (p : ℤ_[p]) ^ (2 * v.level) * matrixDisc τ =
      (p : ℤ_[p]) ^ (2 * k) * (B ^ 2 - 4 * A * C) := by
  rw [← matrixDisc_localMatrix, h.matrixDisc_eq]

/-! ### (2.4): a form at a direction -/

/-- The **value of the form** `(A, B, C)` **at a direction** (`proofs/thm-tree-dictionary.md`,
Step 2): `f(ξ̃) = A + B ξ̃ + C ξ̃²` at a point `ξ` of `𝔽_p`, and `C` at `∞`.  The
direction is a root of the form modulo `p` when `p` divides this value. -/
noncomputable def dirVal (A B C : ℤ_[p]) : Option (ZMod p) → ℤ_[p]
  | some ξ => A + B * ((ξ.val : ℕ) : ℤ_[p]) + C * ((ξ.val : ℕ) : ℤ_[p]) ^ 2
  | none => C

/-- The **derivative of the form** `(A, B, C)` **at a direction**: `f'(ξ̃) = B + 2 C ξ̃` at
a point `ξ` of `𝔽_p`, and `B` at `∞`.  The first argument is not used; it is there so
that the three functions `dirVal`, `dirDer`, `dirThd` take the same arguments. -/
noncomputable def dirDer (_A B C : ℤ_[p]) : Option (ZMod p) → ℤ_[p]
  | some ξ => B + 2 * C * ((ξ.val : ℕ) : ℤ_[p])
  | none => B

/-- The **third coefficient of the form** `(A, B, C)` **at a direction**: after a
unimodular substitution that moves the direction to the origin the form is
`(dirVal, dirDer, dirThd)`; it is `C` at a point of `𝔽_p` and `A` at `∞`. -/
noncomputable def dirThd (A _B C : ℤ_[p]) : Option (ZMod p) → ℤ_[p]
  | some _ => C
  | none => A

/-- **(2.4) of `proofs/thm-tree-dictionary.md`.**  At every direction,
`der² - 4 val thd` is the discriminant `B² - 4 A C` of the form. -/
theorem dirDer_sq_sub (A B C : ℤ_[p]) (P : Option (ZMod p)) :
    dirDer A B C P ^ 2 - 4 * dirVal A B C P * dirThd A B C P = B ^ 2 - 4 * A * C := by
  rcases P with _ | ξ
  · simp only [dirDer, dirVal, dirThd]
    ring
  · simp only [dirDer, dirVal, dirThd]
    ring

/-- **(2.4), primitivity.**  If `p` divides the value, the derivative and the third
coefficient at a direction, it divides `A`, `B` and `C`. -/
theorem dvd_of_dvd_dir {P : Option (ZMod p)} (h1 : (p : ℤ_[p]) ∣ dirVal A B C P)
    (h2 : (p : ℤ_[p]) ∣ dirDer A B C P) (h3 : (p : ℤ_[p]) ∣ dirThd A B C P) :
    (p : ℤ_[p]) ∣ A ∧ (p : ℤ_[p]) ∣ B ∧ (p : ℤ_[p]) ∣ C := by
  rcases P with _ | ξ
  · exact ⟨h3, h2, h1⟩
  · simp only [dirVal, dirDer, dirThd] at h1 h2 h3
    -- `B = f'(ξ̃) - 2 C ξ̃` and `A = f(ξ̃) - B ξ̃ - C ξ̃²`
    have hB : (p : ℤ_[p]) ∣ B := by
      have h := dvd_sub h2 (h3.mul_left (2 * ((ξ.val : ℕ) : ℤ_[p])))
      rwa [show B + 2 * C * ((ξ.val : ℕ) : ℤ_[p]) - 2 * ((ξ.val : ℕ) : ℤ_[p]) * C = B
        by ring] at h
    have hA : (p : ℤ_[p]) ∣ A := by
      have h := dvd_sub (dvd_sub h1 (hB.mul_right ((ξ.val : ℕ) : ℤ_[p])))
        (h3.mul_right (((ξ.val : ℕ) : ℤ_[p]) ^ 2))
      rwa [show A + B * ((ξ.val : ℕ) : ℤ_[p]) + C * ((ξ.val : ℕ) : ℤ_[p]) ^ 2 -
        B * ((ξ.val : ℕ) : ℤ_[p]) - C * ((ξ.val : ℕ) : ℤ_[p]) ^ 2 = A by ring] at h
    exact ⟨hA, hB, h3⟩

/-! ### (2.5): the step formula -/

/-- **(2.5), the substituted form.**  Let `N` have the primitive form `(A, B, C)` and
content `k`.  The form of `adj(E_P) N E_P` is `p^k` times `(val, p der, p² thd)`, in some
order; so this matrix is scalar modulo `p^(k+j)` if and only if `p^j` divides `val`,
`p der` and `p² thd`. -/
theorem HasForm.isScalarMod_conj_dirMatrix (h : HasForm N k A B C) (P : Option (ZMod p))
    (j : ℕ) :
    IsScalarMod ((dirMatrix P).adjugate * N * dirMatrix P) (k + j) ↔
      (p : ℤ_[p]) ^ j ∣ dirVal A B C P ∧ (p : ℤ_[p]) ^ j ∣ (p : ℤ_[p]) * dirDer A B C P ∧
        (p : ℤ_[p]) ^ j ∣ (p : ℤ_[p]) ^ 2 * dirThd A B C P := by
  have e10 := conj_apply_one_zero (dirMatrix P) N
  have ed := conj_apply_diag (dirMatrix P) N
  have e01 := conj_apply_zero_one (dirMatrix P) N
  rw [h.apply_one_zero, h.apply_diag, h.apply_zero_one] at e10 ed e01
  rcases P with _ | ξ
  · -- `E_∞`: the form is `p^k (p² A, p B, C)`
    set E : Matrix (Fin 2) (Fin 2) ℤ_[p] := dirMatrix none with hE
    have e10' : (E.adjugate * N * E) 1 0 = (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) ^ 2 * A) := by
      rw [e10]
      simp only [hE, dirMatrix, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one]
      ring
    have ed' : (E.adjugate * N * E) 1 1 - (E.adjugate * N * E) 0 0 =
        (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) * B) := by
      rw [ed]
      simp only [hE, dirMatrix, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one]
      ring
    have e01' : (E.adjugate * N * E) 0 1 = -((p : ℤ_[p]) ^ k * C) := by
      rw [e01]
      simp only [hE, dirMatrix, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one]
      ring
    rw [IsScalarMod, e10', ed', e01', dvd_neg, pow_add_dvd_pow_mul_iff,
      pow_add_dvd_pow_mul_iff, pow_add_dvd_pow_mul_iff]
    simp only [dirVal, dirDer, dirThd]
    tauto
  · -- `E_ξ`: the form is `p^k (f(ξ̃), p f'(ξ̃), p² C)`
    have e10' : ((dirMatrix (some ξ)).adjugate * N * dirMatrix (some ξ)) 1 0 =
        (p : ℤ_[p]) ^ k * dirVal A B C (some ξ) := by
      rw [e10]
      simp only [dirMatrix, dirVal, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one]
      ring
    have ed' : ((dirMatrix (some ξ)).adjugate * N * dirMatrix (some ξ)) 1 1 -
        ((dirMatrix (some ξ)).adjugate * N * dirMatrix (some ξ)) 0 0 =
        (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) * dirDer A B C (some ξ)) := by
      rw [ed]
      simp only [dirMatrix, dirDer, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one]
      ring
    have e01' : ((dirMatrix (some ξ)).adjugate * N * dirMatrix (some ξ)) 0 1 =
        -((p : ℤ_[p]) ^ k * ((p : ℤ_[p]) ^ 2 * dirThd A B C (some ξ))) := by
      rw [e01]
      simp only [dirMatrix, dirThd, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one]
      ring
    rw [IsScalarMod, e10', ed', e01', dvd_neg, pow_add_dvd_pow_mul_iff,
      pow_add_dvd_pow_mul_iff, pow_add_dvd_pow_mul_iff]

/-- **(2.5), the two bases.**  With `e` and `U` as in the transition (1.3) for `v` and
`P`: `adj(E_P) N_v E_P = (p^e)² adj(U) N_{ν_P(v)} U`. -/
theorem conj_dirMatrix_localMatrix (τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) {v : LatticeVertex p}
    {P : Option (ZMod p)} {e : ℕ} {U : Matrix (Fin 2) (Fin 2) ℤ_[p]}
    (hg : v.basis * dirMatrix P = (p : ℤ_[p]) ^ e • ((v.nbr P).basis * U)) :
    (dirMatrix P).adjugate * localMatrix τ v * dirMatrix P =
      ((p : ℤ_[p]) ^ e) ^ 2 • (U.adjugate * localMatrix τ (v.nbr P) * U) := by
  rw [localMatrix, localMatrix, ← conj_smul_mul, ← hg, adjugate_mul_distrib]
  simp only [Matrix.mul_assoc]

/-- **(2.5) of `proofs/thm-tree-dictionary.md`: the step formula.**  Let `k` be the
content of `N_v`, and let `adj(E_P) N_v E_P` have content `k + j`.  Then
`h_τ(ν_P(v)) = h_τ(v) + j - 1`. -/
theorem height_nbr_eq (τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (v : LatticeVertex p)
    (P : Option (ZMod p)) (hk : content (localMatrix τ v) = k)
    (h1 : IsScalarMod ((dirMatrix P).adjugate * localMatrix τ v * dirMatrix P) (k + j))
    (h2 : ¬ IsScalarMod ((dirMatrix P).adjugate * localMatrix τ v * dirMatrix P)
      (k + j + 1)) :
    height τ (v.nbr P) = height τ v + j - 1 := by
  obtain ⟨e, U, hU, hlev, hg⟩ := v.basis_mul_dirMatrix P
  rw [conj_dirMatrix_localMatrix τ hg] at h1 h2
  -- the matrix is `p^(2e)` times a matrix, so its content `k + j` is at least `2 e`
  have h2e : 2 * e ≤ k + j := by
    by_contra hlt
    refine h2 (IsScalarMod.mono (k := 0 + 2 * e) ?_ (by omega))
    exact (isScalarMod_smul_conj_iff hU _ e 0).mpr (isScalarMod_zero _)
  obtain ⟨m, hm⟩ : ∃ m, k + j = m + 2 * e := ⟨k + j - 2 * e, by omega⟩
  rw [hm, isScalarMod_smul_conj_iff hU] at h1
  rw [show k + j + 1 = m + 1 + 2 * e by omega, isScalarMod_smul_conj_iff hU] at h2
  -- so the content of `N_{ν_P(v)}` is `k + j - 2 e`
  rw [height, height, content_eq_of h1 h2, hk]
  omega

variable {P : Option (ZMod p)}

/-- **(2.5), `e_P = 0`.**  If the direction `P` is not a root of the primitive form of
`τ` at `v` modulo `p`, the neighbour of `v` in the direction `P` is one lower. -/
theorem height_nbr_of_not_dvd (h : HasForm (localMatrix τ v) k A B C)
    (hP : ¬ (p : ℤ_[p]) ∣ dirVal A B C P) : height τ (v.nbr P) = height τ v - 1 := by
  have h1 : IsScalarMod ((dirMatrix P).adjugate * localMatrix τ v * dirMatrix P) (k + 0) :=
    h.isScalarMod.conj _
  have h2 : ¬ IsScalarMod ((dirMatrix P).adjugate * localMatrix τ v * dirMatrix P)
      (k + 0 + 1) := by
    rw [add_assoc, h.isScalarMod_conj_dirMatrix]
    exact fun h' => hP (by simpa using h'.1)
  simpa using height_nbr_eq τ v P h.content_eq h1 h2

/-- **(2.5), `e_P = 1`.**  If the direction `P` is a root of the primitive form of `τ` at
`v` modulo `p`, but not a double root with value divisible by `p²`, the neighbour of `v`
in the direction `P` has the same height. -/
theorem height_nbr_of_dvd (h : HasForm (localMatrix τ v) k A B C)
    (hP : (p : ℤ_[p]) ∣ dirVal A B C P)
    (hP' : ¬ ((p : ℤ_[p]) ^ 2 ∣ dirVal A B C P ∧ (p : ℤ_[p]) ∣ dirDer A B C P)) :
    height τ (v.nbr P) = height τ v := by
  have h1 : IsScalarMod ((dirMatrix P).adjugate * localMatrix τ v * dirMatrix P) (k + 1) := by
    rw [h.isScalarMod_conj_dirMatrix]
    exact ⟨by simpa using hP, by simp, by simp [pow_two, mul_assoc]⟩
  have h2 : ¬ IsScalarMod ((dirMatrix P).adjugate * localMatrix τ v * dirMatrix P)
      (k + 1 + 1) := by
    rw [add_assoc, h.isScalarMod_conj_dirMatrix]
    refine fun h' => hP' ⟨h'.1, ?_⟩
    have h'' := h'.2.1
    rwa [show (1 + 1 : ℕ) = 1 + 1 from rfl, pow_succ, pow_one,
      mul_dvd_mul_iff_left natCast_prime_ne_zero] at h''
  simpa using height_nbr_eq τ v P h.content_eq h1 h2

/-- **(2.5), `e_P = 2`.**  If the direction `P` is a double root of the primitive form of
`τ` at `v` modulo `p`, with value divisible by `p²`, the neighbour of `v` in the direction
`P` is one higher. -/
theorem height_nbr_of_sq_dvd (h : HasForm (localMatrix τ v) k A B C)
    (hP : (p : ℤ_[p]) ^ 2 ∣ dirVal A B C P) (hP' : (p : ℤ_[p]) ∣ dirDer A B C P) :
    height τ (v.nbr P) = height τ v + 1 := by
  have h1 : IsScalarMod ((dirMatrix P).adjugate * localMatrix τ v * dirMatrix P) (k + 2) := by
    rw [h.isScalarMod_conj_dirMatrix]
    exact ⟨hP, by rw [pow_two]; exact mul_dvd_mul_left _ hP', dvd_mul_right _ _⟩
  have h2 : ¬ IsScalarMod ((dirMatrix P).adjugate * localMatrix τ v * dirMatrix P)
      (k + 2 + 1) := by
    rw [add_assoc, h.isScalarMod_conj_dirMatrix]
    rintro ⟨h3, h4, h5⟩
    -- `p³` divides `val`, `p der`, `p² thd`: so `p` divides `val`, `der`, `thd`
    refine h.primitive (dvd_of_dvd_dir ((dvd_pow_self _ (by norm_num)).trans h3) hP' ?_)
    rwa [show (2 + 1 : ℕ) = 2 + 1 from rfl, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero 2 natCast_prime_ne_zero)] at h5
  have := height_nbr_eq τ v P h.content_eq h1 h2
  push_cast at this
  linarith

end QuadraticOrder
