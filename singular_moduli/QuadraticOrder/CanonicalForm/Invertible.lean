import QuadraticOrder.CanonicalForm.Membership
import QuadraticOrder.Domain
import QuadraticOrder.Index.InvertibleBasic
import QuadraticOrder.RootCounting.Maximal

/-!
# The invertibility criterion for normal-form ideals

**Thesis.** §3.3, proof of Corollary 3.1.3 (p. 22): a normal-form ideal
`(p^k, p^{m−k}(τ − A))` with `s = 2k − m ≥ 1` is invertible exactly when
`v_p(g(A)) = s`.  The thesis derives this, for `p ∣ f`, from the localization
Lemmas 3.2.2, 3.2.7 and 3.2.8; here it is proved for **every** prime by an
elementary argument (route R3 of `WORKPLAN.md`), in the general form
"not (`p ∣ 2A − d` and `p^{s+1} ∣ g(A)`)".

**Human-readable companion.** `proofs/infra-invertibility.md`, Theorem 10
(identity (N), parts (a), (b), (c) and the two consequences);
`proofs/cor-3-1-3.md`, Step 1, recalls the argument.

**This file states/proves:**

* `tau_sub_mul_tauConj_sub` — identity (N): `(τ − A)(τ̄ − A) = g(A)`
* `canonicalIdeal_eq_span_pow_of_eq_two_mul`,
  `isInvertibleIdeal_canonicalIdeal_of_eq_two_mul` — Theorem 10 (a): for
  `m = 2k` the ideal is `(p^k)`, hence invertible
* `canonicalIdeal_mul_span_eq_span_pow`,
  `isInvertibleIdeal_canonicalIdeal_of_not` — Theorem 10 (b), the direction
  (⇐): the product with the conjugate ideal `(p^s, τ̄ − A)` is `(p^k)`
* `exists_mem_canonicalIdeal_tau_sub_mul_eq`,
  `not_isInvertibleIdeal_canonicalIdeal` — Theorem 10 (c), the direction (⇒):
  `(τ − A)·I ⊆ p·I`, and cancellation
* `isInvertibleIdeal_canonicalIdeal_iff` — the criterion, for an imaginary
  quadratic discriminant `d`
* `isInvertibleIdeal_canonicalIdeal_iff_of_dvd` — for `p ∣ d` the criterion
  reads `¬ p^{s+1} ∣ g(A)` (the form stated in the thesis; no caller yet)

**Proof strategy.** As in the companion.  (b): `Ideal.span_pair_mul_span_pair`
lists the four products of generators; each is a multiple of `p^k`, and `p^k`
is recovered from them by a Bézout relation between `p^s` and `d − 2A`, or
between `p^s` and `g(A)/p^s`.  (c): Step 1 is an induction over the ideal span,
Step 2 an induction over the product of ideals, Step 3 cancels the generator
`x` of `I·J` and reads off the coefficient of `τ` with
`intCast_dvd_add_smul_tau_iff`.

**Divergence from thesis.** The thesis's route through localization is not
used (it is recorded in `proofs/cor-3-1-3.md`, Remark 2).  Direction (b) holds
for every integer `d` — no domain, no sign hypothesis — which is what
`isInvertibleIdeal_of_coprime_conductor` needs; only direction (c) uses that
`O_d` is a domain.

**Status.** WP-G (G1, G2) proved.  New general lemmas; no frozen statement
lives in this file.
-/

namespace QuadraticOrder

variable {d : ℤ} {p k m : ℕ} {A : ℤ}

/-! ### Identity (N) and the case `m = 2k` -/

/-- The Vieta relation `τ + τ̄ = d`, with `d` written as an element of `O_d`
(the frozen `tau_add_tauConj` writes the right-hand side as `d • 1`). -/
private lemma tau_add_tauConj_eq_intCast (d : ℤ) :
    (tau + tauConj : QuadraticOrder d) = (d : QuadraticOrder d) := by
  simpa only [zsmul_eq_mul, mul_one] using tau_add_tauConj (d := d)

/-- **Identity (N)**: `(τ − A)·(τ̄ − A) = g(A)` for every integer `A`, because
`τ + τ̄ = d` and `τ·τ̄ = (d² − d)/4`. -/
theorem tau_sub_mul_tauConj_sub (d A : ℤ) :
    (tau - (A : QuadraticOrder d)) * (tauConj - (A : QuadraticOrder d)) =
      ((normEval d A : ℤ) : QuadraticOrder d) := by
  have hsum := tau_add_tauConj_eq_intCast d
  have hprod := tau_mul_tauConj (d := d)
  simp only [zsmul_eq_mul, mul_one] at hprod
  rw [normEval]
  push_cast
  linear_combination hprod - (A : QuadraticOrder d) * hsum

/-- **Theorem 10 (a).** For `m = 2k` the normal-form ideal
`(p^k, p^k(τ − A))` is the principal ideal `(p^k)`. -/
theorem canonicalIdeal_eq_span_pow_of_eq_two_mul (h : m = 2 * k) (A : ℤ) :
    canonicalIdeal d p k m A = Ideal.span {(p : QuadraticOrder d) ^ k} := by
  subst h
  rw [canonicalIdeal, show 2 * k - k = k by omega]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (by simp))
  -- both generators are multiples of `p^k`
  rintro x (rfl | rfl)
  · exact Ideal.subset_span rfl
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- **Theorem 10 (a).** For `m = 2k` (and `p ≠ 0`) the normal-form ideal is
invertible, being principal with the nonzero generator `p^k`. -/
theorem isInvertibleIdeal_canonicalIdeal_of_eq_two_mul (hp : p ≠ 0) (h : m = 2 * k) (A : ℤ) :
    IsInvertibleIdeal (canonicalIdeal d p k m A) := by
  rw [canonicalIdeal_eq_span_pow_of_eq_two_mul h, ← Nat.cast_pow]
  -- `p^k ≠ 0` in `O_d`, which has characteristic zero (no domain property is used)
  exact isInvertibleIdeal_span_singleton (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp))

/-! ### Theorem 10 (b): the direction (⇐), for every `d` -/

/-- **Theorem 10 (b).** Let `p` be prime, `k ≤ m < 2k`, `s = 2k − m`, and
`p^s ∣ g(A)`.  If it is not the case that both `p ∣ 2A − d` and
`p^{s+1} ∣ g(A)`, then the product of the normal-form ideal
`(p^k, p^{m−k}(τ − A))` with the conjugate ideal `(p^s, τ̄ − A)` is `(p^k)`.
No hypothesis on `d`. -/
theorem canonicalIdeal_mul_span_eq_span_pow (hp : p.Prime) (h1 : m < 2 * k) (h2 : k ≤ m)
    (hA : CanonicalAdmissible d p k m A)
    (h : ¬ ((p : ℤ) ∣ 2 * A - d ∧ (p : ℤ) ^ (2 * k - m + 1) ∣ normEval d A)) :
    canonicalIdeal d p k m A *
        Ideal.span {(p : QuadraticOrder d) ^ (2 * k - m), tauConj - (A : QuadraticOrder d)} =
      Ideal.span {(p : QuadraticOrder d) ^ k} := by
  -- `g(A) = p^s·c`
  obtain ⟨c, hc⟩ : ∃ c : ℤ, normEval d A = (p : ℤ) ^ (2 * k - m) * c := hA
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  -- `p^k = p^{m−k}·p^s`
  have hpk : (p : QuadraticOrder d) ^ k =
      (p : QuadraticOrder d) ^ (m - k) * (p : QuadraticOrder d) ^ (2 * k - m) :=
    pow_eq_pow_mul_pow_of_add_eq _ (by omega)
  have hsum := tau_add_tauConj_eq_intCast d
  -- (N) with `g(A) = p^s·c`: `(τ − A)(τ̄ − A) = p^s·c`
  have hN : (tau - (A : QuadraticOrder d)) * (tauConj - (A : QuadraticOrder d)) =
      (p : QuadraticOrder d) ^ (2 * k - m) * (c : QuadraticOrder d) := by
    rw [tau_sub_mul_tauConj_sub, hc]
    push_cast
    rfl
  -- the product is generated by the four products `π₁, π₂, π₃, π₄` of generators
  rw [canonicalIdeal, Ideal.span_pair_mul_span_pair]
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · -- each `πᵢ` is a multiple of `p^k`
    rintro x (rfl | rfl | rfl | rfl)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · -- `π₃ = p^{m−k}(τ − A)·p^s = p^k·(τ − A)`
      refine Ideal.mem_span_singleton.mpr ⟨tau - (A : QuadraticOrder d), ?_⟩
      rw [hpk]
      ring
    · -- `π₄ = p^{m−k}(τ − A)(τ̄ − A) = p^{m−k}·g(A) = p^k·c`
      refine Ideal.mem_span_singleton.mpr ⟨(c : QuadraticOrder d), ?_⟩
      rw [mul_assoc, hN, hpk]
      ring
  · -- conversely `p^k` lies in the product
    rw [Ideal.span_singleton_le_iff_mem]
    set S : Ideal (QuadraticOrder d) := Ideal.span
      {(p : QuadraticOrder d) ^ k * (p : QuadraticOrder d) ^ (2 * k - m),
        (p : QuadraticOrder d) ^ k * (tauConj - (A : QuadraticOrder d)),
        (p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d)) *
          (p : QuadraticOrder d) ^ (2 * k - m),
        (p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d)) *
          (tauConj - (A : QuadraticOrder d))} with hS
    have h₁ : (p : QuadraticOrder d) ^ k * (p : QuadraticOrder d) ^ (2 * k - m) ∈ S :=
      Ideal.subset_span (by simp)
    have h₂ : (p : QuadraticOrder d) ^ k * (tauConj - (A : QuadraticOrder d)) ∈ S :=
      Ideal.subset_span (by simp)
    have h₃ : (p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d)) *
        (p : QuadraticOrder d) ^ (2 * k - m) ∈ S := Ideal.subset_span (by simp)
    have h₄ : (p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d)) *
        (tauConj - (A : QuadraticOrder d)) ∈ S := Ideal.subset_span (by simp)
    by_cases hpA : (p : ℤ) ∣ 2 * A - d
    · -- `p ∤ c`: Bézout `u·p^s + v·c = 1`, and `p^k = u·π₁ + v·π₄`
      have hpc : ¬ (p : ℤ) ∣ c := fun hdvd => h ⟨hpA, by
        rw [hc, pow_succ]
        exact mul_dvd_mul_left _ hdvd⟩
      obtain ⟨u, v, huv⟩ : IsCoprime ((p : ℤ) ^ (2 * k - m)) c :=
        (hpZ.coprime_iff_not_dvd.mpr hpc).pow_left
      have huv' := congrArg (Int.cast : ℤ → QuadraticOrder d) huv
      push_cast at huv'
      have e : (p : QuadraticOrder d) ^ k =
          (u : QuadraticOrder d) *
              ((p : QuadraticOrder d) ^ k * (p : QuadraticOrder d) ^ (2 * k - m)) +
            (v : QuadraticOrder d) *
              ((p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d)) *
                (tauConj - (A : QuadraticOrder d))) := by
        rw [hpk]
        linear_combination
          (-((p : QuadraticOrder d) ^ (m - k) * (p : QuadraticOrder d) ^ (2 * k - m))) * huv' -
            ((v : QuadraticOrder d) * (p : QuadraticOrder d) ^ (m - k)) * hN
      rw [e]
      exact S.add_mem (S.mul_mem_left _ h₁) (S.mul_mem_left _ h₄)
    · -- `p ∤ d − 2A`: Bézout `u·p^s + v·(d − 2A) = 1`, and `p^k = u·π₁ + v·(π₂ + π₃)`
      have hpA' : ¬ (p : ℤ) ∣ d - 2 * A := fun hdvd => hpA (dvd_sub_comm.mp hdvd)
      obtain ⟨u, v, huv⟩ : IsCoprime ((p : ℤ) ^ (2 * k - m)) (d - 2 * A) :=
        (hpZ.coprime_iff_not_dvd.mpr hpA').pow_left
      have huv' := congrArg (Int.cast : ℤ → QuadraticOrder d) huv
      push_cast at huv'
      have e : (p : QuadraticOrder d) ^ k =
          (u : QuadraticOrder d) *
              ((p : QuadraticOrder d) ^ k * (p : QuadraticOrder d) ^ (2 * k - m)) +
            (v : QuadraticOrder d) *
              ((p : QuadraticOrder d) ^ k * (tauConj - (A : QuadraticOrder d)) +
                (p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d)) *
                  (p : QuadraticOrder d) ^ (2 * k - m)) := by
        rw [hpk]
        linear_combination
          (-((p : QuadraticOrder d) ^ (m - k) * (p : QuadraticOrder d) ^ (2 * k - m))) * huv' -
            ((p : QuadraticOrder d) ^ (m - k) * (p : QuadraticOrder d) ^ (2 * k - m) *
              (v : QuadraticOrder d)) * hsum
      rw [e]
      exact S.add_mem (S.mul_mem_left _ h₁) (S.mul_mem_left _ (S.add_mem h₂ h₃))

/-- **Theorem 10 (b), the direction (⇐) of the criterion.** Under the
hypotheses of `canonicalIdeal_mul_span_eq_span_pow` the normal-form ideal is
invertible: it divides the nonzero integer `p^k`.  No hypothesis on `d`. -/
theorem isInvertibleIdeal_canonicalIdeal_of_not (hp : p.Prime) (h1 : m < 2 * k) (h2 : k ≤ m)
    (hA : CanonicalAdmissible d p k m A)
    (h : ¬ ((p : ℤ) ∣ 2 * A - d ∧ (p : ℤ) ^ (2 * k - m + 1) ∣ normEval d A)) :
    IsInvertibleIdeal (canonicalIdeal d p k m A) :=
  isInvertibleIdeal_of_mul_eq_span_natCast (n := p ^ k) (pow_ne_zero _ hp.ne_zero)
    (by rw [canonicalIdeal_mul_span_eq_span_pow hp h1 h2 hA h, Nat.cast_pow])

/-! ### Theorem 10 (c): the direction (⇒), in a domain -/

/-- **Theorem 10 (c), Step 1.** Let `k ≤ m < 2k`, `s = 2k − m`, and suppose
`p ∣ 2A − d` and `p^{s+1} ∣ g(A)`.  Then multiplication by `τ − A` maps the
normal-form ideal `I = (p^k, p^{m−k}(τ − A))` into `p·I`: for every `α ∈ I`
there is `α' ∈ I` with `(τ − A)·α = p·α'`. -/
theorem exists_mem_canonicalIdeal_tau_sub_mul_eq (h1 : m < 2 * k) (h2 : k ≤ m)
    (hpA : (p : ℤ) ∣ 2 * A - d) (hg : (p : ℤ) ^ (2 * k - m + 1) ∣ normEval d A)
    {α : QuadraticOrder d} (hα : α ∈ canonicalIdeal d p k m A) :
    ∃ α' ∈ canonicalIdeal d p k m A,
      (tau - (A : QuadraticOrder d)) * α = (p : QuadraticOrder d) * α' := by
  -- `2A − d = p·e` and `g(A) = p^{s+1}·c`
  obtain ⟨e, he⟩ := hpA
  obtain ⟨c, hc⟩ := hg
  have he' := congrArg (Int.cast : ℤ → QuadraticOrder d) he
  have hc' := congrArg (Int.cast : ℤ → QuadraticOrder d) hc
  push_cast at he' hc'
  have hγ₁ : (p : QuadraticOrder d) ^ k ∈ canonicalIdeal d p k m A :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hγ₂ : (p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d)) ∈
      canonicalIdeal d p k m A := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hpk : (p : QuadraticOrder d) ^ k =
      (p : QuadraticOrder d) ^ (m - k) * (p : QuadraticOrder d) ^ (2 * k - m) :=
    pow_eq_pow_mul_pow_of_add_eq _ (by omega)
  have hsum := tau_add_tauConj_eq_intCast d
  have hN := tau_sub_mul_tauConj_sub d A
  -- the elements with the property form an ideal: check the two generators
  rw [canonicalIdeal] at hα
  induction hα using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · -- `(τ − A)·p^k = p·(p^{s−1}·p^{m−k}(τ − A))`, using `s ≥ 1`
      refine ⟨(p : QuadraticOrder d) ^ (2 * k - m - 1) *
        ((p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d))),
        Ideal.mul_mem_left _ _ hγ₂, ?_⟩
      have hs : (p : QuadraticOrder d) ^ (2 * k - m) =
          (p : QuadraticOrder d) * (p : QuadraticOrder d) ^ (2 * k - m - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hpk, hs]
      ring
    · -- `(τ − A)² = (d − 2A)(τ − A) − g(A)`, so
      -- `(τ − A)·p^{m−k}(τ − A) = p·(−e·p^{m−k}(τ − A) − c·p^k)`
      refine ⟨(-e : QuadraticOrder d) *
          ((p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d))) -
        (c : QuadraticOrder d) * (p : QuadraticOrder d) ^ k,
        sub_mem (Ideal.mul_mem_left _ _ hγ₂) (Ideal.mul_mem_left _ _ hγ₁), ?_⟩
      rw [hpk]
      linear_combination
        (-((p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d)))) * he' -
          (p : QuadraticOrder d) ^ (m - k) * hc' - (p : QuadraticOrder d) ^ (m - k) * hN +
          ((p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d))) * hsum
  | zero => exact ⟨0, zero_mem _, by rw [mul_zero, mul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha', ea⟩ := ha
    obtain ⟨b', hb', eb⟩ := hb
    exact ⟨a' + b', add_mem ha' hb', by rw [mul_add, ea, eb, mul_add]⟩
  | smul r y _ hy =>
    obtain ⟨y', hy', ey⟩ := hy
    exact ⟨r * y', Ideal.mul_mem_left _ _ hy', by
      rw [smul_eq_mul, mul_left_comm, ey, mul_left_comm]⟩

/-- **Theorem 10 (c), the direction (⇒) of the criterion.** Let `O_d` be a
domain, `p` prime, `k ≤ m < 2k`, `s = 2k − m`.  If `p ∣ 2A − d` and
`p^{s+1} ∣ g(A)`, then the normal-form ideal `(p^k, p^{m−k}(τ − A))` is not
invertible. -/
theorem not_isInvertibleIdeal_canonicalIdeal [IsDomain (QuadraticOrder d)] (hp : p.Prime)
    (h1 : m < 2 * k) (h2 : k ≤ m) (hpA : (p : ℤ) ∣ 2 * A - d)
    (hg : (p : ℤ) ^ (2 * k - m + 1) ∣ normEval d A) :
    ¬ IsInvertibleIdeal (canonicalIdeal d p k m A) := by
  rintro ⟨J, x, hx, hJ⟩
  -- Step 2: `(τ − A)·ζ ∈ p·(I·J)` for every `ζ ∈ I·J`
  have step2 : ∀ ζ ∈ canonicalIdeal d p k m A * J, ∃ ζ' ∈ canonicalIdeal d p k m A * J,
      (tau - (A : QuadraticOrder d)) * ζ = (p : QuadraticOrder d) * ζ' := by
    intro ζ hζ
    refine Submodule.mul_induction_on hζ (fun α hα β hβ => ?_) (fun a b ha hb => ?_)
    · obtain ⟨α', hα', e⟩ := exists_mem_canonicalIdeal_tau_sub_mul_eq h1 h2 hpA hg hα
      exact ⟨α' * β, Ideal.mul_mem_mul hα' hβ, by rw [← mul_assoc, e, mul_assoc]⟩
    · obtain ⟨a', ha', ea⟩ := ha
      obtain ⟨b', hb', eb⟩ := hb
      exact ⟨a' + b', add_mem ha' hb', by rw [mul_add, ea, eb, mul_add]⟩
  -- Step 3: apply it to the generator `x` of `I·J = (x)` and cancel `x`
  obtain ⟨ζ', hζ', e⟩ := step2 x (by rw [hJ]; exact Ideal.mem_span_singleton_self x)
  rw [hJ, Ideal.mem_span_singleton] at hζ'
  obtain ⟨y, rfl⟩ := hζ'
  have hτ : tau - (A : QuadraticOrder d) = (p : QuadraticOrder d) * y :=
    mul_left_cancel₀ hx (by rw [mul_comm x, e]; ring)
  -- `τ − A = p·y` says `p` divides the coefficient `1` of `τ`: impossible
  have hdvd : ((p : ℤ) : QuadraticOrder d) ∣ ((-A : ℤ) : QuadraticOrder d) + (1 : ℤ) • tau :=
    ⟨y, by rw [Int.cast_natCast, ← hτ, one_zsmul, Int.cast_neg]; ring⟩
  have h1' : (p : ℤ) ∣ 1 := ((intCast_dvd_add_smul_tau_iff (p : ℤ) (-A) 1).mp hdvd).2
  exact hp.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1')

/-! ### The criterion -/

/-- **The invertibility criterion** (Theorem 10; route R3 of `WORKPLAN.md`).
Let `d` be an imaginary quadratic discriminant, `p` a prime, `k ≤ m < 2k`,
`s = 2k − m`, and `p^s ∣ g(A)`.  The normal-form ideal
`(p^k, p^{m−k}(τ − A))` is invertible if and only if it is not the case that
both `p ∣ 2A − d` and `p^{s+1} ∣ g(A)`. -/
theorem isInvertibleIdeal_canonicalIdeal_iff (hd : IsDiscriminant d) (hp : p.Prime)
    (h1 : m < 2 * k) (h2 : k ≤ m) (hA : CanonicalAdmissible d p k m A) :
    IsInvertibleIdeal (canonicalIdeal d p k m A) ↔
      ¬ ((p : ℤ) ∣ 2 * A - d ∧ (p : ℤ) ^ (2 * k - m + 1) ∣ normEval d A) := by
  haveI := isDomain_of_isDiscriminant hd
  exact ⟨fun hinv h => not_isInvertibleIdeal_canonicalIdeal hp h1 h2 h.1 h.2 hinv,
    isInvertibleIdeal_canonicalIdeal_of_not hp h1 h2 hA⟩

/-- **The criterion at a prime dividing `d`** (Theorem 10, last consequence;
`proofs/cor-3-1-3.md`, (3)).  If moreover `p ∣ d`, then `p ∣ g(A)` forces
`p ∣ 2A − d`, and the normal-form ideal `(p^k, p^{m−k}(τ − A))` with
`s = 2k − m ≥ 1` is invertible if and only if `p^{s+1} ∤ g(A)`, i.e.
`v_p(g(A)) = s`.

This is the conductor-prime form of the criterion, as stated in
`proofs/infra-invertibility.md` and in the thesis.  It is recorded for the
record and for WP-I and has no caller in the development yet: the count
(`InvertibleCount/Summation.lean`) is proved for every prime and uses the
general criterion `isInvertibleIdeal_canonicalIdeal_iff`, and Lemma L
(`InvertibleCount/RootLift.lean`) uses `dvd_two_mul_sub_of_dvd_normEval`
directly. -/
theorem isInvertibleIdeal_canonicalIdeal_iff_of_dvd (hd : IsDiscriminant d) (hp : p.Prime)
    (hpd : (p : ℤ) ∣ d) (h1 : m < 2 * k) (h2 : k ≤ m) (hA : CanonicalAdmissible d p k m A) :
    IsInvertibleIdeal (canonicalIdeal d p k m A) ↔
      ¬ (p : ℤ) ^ (2 * k - m + 1) ∣ normEval d A := by
  -- `s ≥ 1` gives `p ∣ g(A)`, hence `p ∣ 2A − d` since `(2A − d)² = 4g(A) + d`
  have hpg : (p : ℤ) ∣ normEval d A := (dvd_pow_self (p : ℤ) (by omega)).trans hA
  have hpA : (p : ℤ) ∣ 2 * A - d := dvd_two_mul_sub_of_dvd_normEval hp hd.2 hpd hpg
  rw [isInvertibleIdeal_canonicalIdeal_iff hd hp h1 h2 hA, not_and]
  exact ⟨fun h => h hpA, fun h _ => h⟩

end QuadraticOrder
