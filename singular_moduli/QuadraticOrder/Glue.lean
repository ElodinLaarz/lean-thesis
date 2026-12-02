import QuadraticOrder.MaximalCase
import QuadraticOrder.Domain
import QuadraticOrder.Index.Basic
import QuadraticOrder.Index.InvertibleBasic
import QuadraticOrder.RootCounting.CoprimeConductor
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Glue: counts for arbitrary norm `n` (beyond the thesis)

**Thesis.** Not stated — the natural completion of §3.1 (see PLAN §5, WP-H):
assemble the prime-power counts (Theorem 3.1.2* for `p ∣ f`,
Proposition 3.1.1 for `p ∤ f`) into a count for arbitrary `n`, and transfer
counts to the maximal order away from the conductor.

**Human-readable companion.** `proofs/infra-glue.md`.

**This file states/proves:**

* `idealCount_one` — the only ideal of index `1` is the whole ring
* `idealCount_eq_prod_primeFactors_of_pos`, `idealCount_eq_prod_primeFactors`
  (frozen) — `idealCount d n = Π_p idealCount d (p^{v_p(n)})`; proved for
  every integer `d`
* `idealCount_eq_of_coprime_of_eq_mul_sq`, `idealCount_eq_of_coprime_conductor`
  (frozen) — for `gcd(n, f) = 1`, `idealCount d n = idealCount D n` (the
  maximal-order transfer); proved for `d = D·f²` with `D ≡ 0, 1 (mod 4)`
* `invertibleIdealCount_one` — the whole ring is the only invertible ideal of
  index `1`
* `isInvertibleIdeal_iff_sup_span_natCast` — an ideal of index `m·n` (`m, n`
  coprime) is invertible iff its two parts `I + m·O`, `I + n·O` are
* `invertibleIdealCount_multiplicative` — the invertible count is multiplicative
  on coprime arguments
* `invertibleIdealCount_eq_prod_primeFactors_of_pos`,
  `invertibleIdealCount_eq_prod_primeFactors` (frozen) — the invertible analogue
  of the prime-power factorization; proved whenever `O_d` is a domain

**Proof strategy** (WP-H).  *H1*, Step 1.5 of the companion: the count is
multiplicative on coprime arguments (`idealCount_multiplicative`, WP-A) and
takes the value `1` at `1`, so `Nat.multiplicative_factorization` gives the
product over the prime factors.  *H3*, Part 2 of the companion (route R4 of
`WORKPLAN.md`): by H1 on both sides it suffices to compare the counts at a
prime power `q^m` with `q ∤ f`; by the counting formula of Lemma 3.2.4 for
every prime (`idealCount_prime_pow_eq_sum_rootCount_of_prime`) these are sums
of root counts of `g_d` and `g_D` modulo powers of `q`, and those agree by the
root bijection `y ↦ f·y + c₀` (`rootCountMod_eq_of_coprime_conductor`).
*H2*, Step 1.6 of the companion: the two-factor CRT bijection
`idealSplitEquiv` of the index layer (`I ↦ (I + m·O, I + n·O)`, inverse the
product) restricts to invertible ideals, because `I = (I + m·O)·(I + n·O)` and a
product of ideals of a domain is invertible iff its factors are
(`isInvertibleIdeal_mul_iff`, WP-G task G0); this gives multiplicativity of the
invertible count, and `Nat.multiplicative_factorization` applies as in H1.

**Divergence from thesis.** None (the results are beyond the thesis).  The
transfer is proved by a bijection of roots, not by the classical
extension–contraction correspondence of ideals, which the companion records in
its Remark 8.  Two frozen statements carry hypotheses their proofs do not use
(`IsDiscriminant d` in `idealCount_eq_prod_primeFactors`; fundamentality beyond
`D ≡ 0, 1 (mod 4)`, and `0 < f`, in `idealCount_eq_of_coprime_conductor`); the
general forms are the `_of_pos` and `_of_eq_mul_sq` declarations.  The frozen
`invertibleIdealCount_eq_prod_primeFactors` uses `IsDiscriminant d` only to
know that `O_d` is a domain; its general form takes the domain property as an
instance argument.

**Status.** WP-H: H1, H2 and H3 proved (no `sorry`).  Statements frozen by WP-0,
unchanged.
-/

namespace QuadraticOrder

variable {d : ℤ}

/-! ### H1: the prime-power factorization of the count -/

/-- The whole ring is the only ideal of index `1`: `idealCount d 1 = 1`. -/
theorem idealCount_one (d : ℤ) : idealCount d 1 = 1 := by
  rw [idealCount, Nat.card_eq_one_iff_unique]
  -- an ideal has index `1` iff its quotient is a singleton, i.e. iff it is `⊤`
  have key : ∀ K : {I : Ideal (QuadraticOrder d) // idealIndex I = 1}, K.1 = ⊤ := fun K =>
    Ideal.Quotient.subsingleton_iff.mp (Nat.card_eq_one_iff_unique.mp K.2).1
  refine ⟨⟨fun I J => Subtype.ext ?_⟩, ⟨⟨⊤, ?_⟩⟩⟩
  · rw [key I, key J]
  · exact Nat.card_eq_one_iff_unique.mpr ⟨Ideal.Quotient.subsingleton_iff.mpr rfl, ⟨0⟩⟩

/-- **The ideal count is determined by its prime-power values**, for every
integer `d`: `idealCount d n = Π_{p ∣ n} idealCount d (p^{v_p(n)})` for
`n ≥ 1`. -/
theorem idealCount_eq_prod_primeFactors_of_pos (d : ℤ) {n : ℕ} (hn : 0 < n) :
    idealCount d n = ∏ q ∈ n.primeFactors, idealCount d (q ^ n.factorization q) := by
  -- (M): multiplicativity on coprime arguments.  `Nat.multiplicative_factorization`
  -- quantifies over all naturals; `gcd(0, y) = 1` forces `y = 1`.
  have hmul : ∀ x y : ℕ, x.Coprime y →
      idealCount d (x * y) = idealCount d x * idealCount d y := by
    intro x y hxy
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [Nat.coprime_zero_left] at hxy
      subst hxy
      rw [idealCount_one, Nat.mul_one, Nat.mul_one]
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [Nat.coprime_zero_right] at hxy
      subst hxy
      rw [idealCount_one, Nat.one_mul, Nat.one_mul]
    exact idealCount_multiplicative d hxy hx hy
  -- (U) `idealCount d 1 = 1`, and induction on the prime factorization
  rw [Nat.multiplicative_factorization (idealCount d) hmul (idealCount_one d) hn.ne',
    Nat.prod_factorization_eq_prod_primeFactors]

set_option linter.unusedVariables false in
-- The frozen statement assumes `hd : IsDiscriminant d`, which the proof does not need
-- (WORKPLAN §9, O3): the identity holds for every integer `d`, and this is the
-- specialization of `idealCount_eq_prod_primeFactors_of_pos`.
/-- The ideal count is determined by its prime-power values:
`idealCount d n = Π_{p ∣ n} idealCount d (p^{v_p(n)})`. -/
theorem idealCount_eq_prod_primeFactors (hd : IsDiscriminant d)
    {n : ℕ} (hn : 0 < n) :
    idealCount d n = ∏ q ∈ n.primeFactors, idealCount d (q ^ n.factorization q) :=
  idealCount_eq_prod_primeFactors_of_pos d hn

/-! ### H3: transfer to the maximal order away from the conductor -/

/-- **Transfer away from the conductor**, in the generality of the proof: if
`d = D·f²` with `D ≡ 0, 1 (mod 4)` and `gcd(n, f) = 1`, then `O_d` and `O_D`
have the same number of ideals of index `n`. -/
theorem idealCount_eq_of_coprime_of_eq_mul_sq {D : ℤ} {f : ℕ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) (hdf : d = D * (f : ℤ) ^ 2)
    {n : ℕ} (hn : 0 < n) (hcop : n.Coprime f) :
    idealCount d n = idealCount D n := by
  -- H1 on both sides: compare the factors at each prime `q ∣ n`
  rw [idealCount_eq_prod_primeFactors_of_pos d hn, idealCount_eq_prod_primeFactors_of_pos D hn]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
  -- the counting formula of Lemma 3.2.4 (every prime) on both sides
  rw [idealCount_prime_pow_eq_sum_rootCount_of_prime d hq',
    idealCount_prime_pow_eq_sum_rootCount_of_prime D hq']
  -- `q ∣ n` and `gcd(n, f) = 1`, so every power of `q` is coprime to `f`: root bijection
  refine Finset.sum_congr rfl fun k _ => rootCountMod_eq_of_coprime_conductor hD hdf ?_
  exact Nat.Coprime.pow_left _ (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq))

set_option linter.unusedVariables false in
-- The frozen statement assumes `hf : 0 < f`, which the proof does not need; of the
-- fundamentality of `D` only `D ≡ 0, 1 (mod 4)` is used.  This is the specialization
-- of `idealCount_eq_of_coprime_of_eq_mul_sq`.
/-- Away from the conductor the order and the maximal order count alike:
for `gcd(n, f) = 1`, `idealCount d n = idealCount D n` (where `d = D·f²`,
`D` fundamental).  Together with Proposition 3.1.1 this evaluates the count
at every prime not dividing `f`. -/
theorem idealCount_eq_of_coprime_conductor
    {D : ℤ} {f : ℕ} (hD : IsFundamentalDiscriminant D)
    (hdf : d = D * (f : ℤ) ^ 2) (hf : 0 < f)
    {n : ℕ} (hn : 0 < n) (hcop : n.Coprime f) :
    idealCount d n = idealCount D n :=
  idealCount_eq_of_coprime_of_eq_mul_sq (emod_four_of_isFundamentalDiscriminant hD) hdf hn hcop

/-! ### H2: the invertible analogue -/

/-- **(U×)** The whole ring is the only invertible ideal of index `1`:
`invertibleIdealCount d 1 = 1`. -/
theorem invertibleIdealCount_one (d : ℤ) : invertibleIdealCount d 1 = 1 := by
  rw [invertibleIdealCount, Nat.card_eq_one_iff_unique]
  -- an ideal of index `1` is `⊤` (as in `idealCount_one`), and `⊤ = (1)` is invertible
  have key : ∀ K : {I : Ideal (QuadraticOrder d) // idealIndex I = 1 ∧ IsInvertibleIdeal I},
      K.1 = ⊤ := fun K =>
    Ideal.Quotient.subsingleton_iff.mp (Nat.card_eq_one_iff_unique.mp K.2.1).1
  refine ⟨⟨fun I J => Subtype.ext ?_⟩, ⟨⟨⊤, ?_, isInvertibleIdeal_top⟩⟩⟩
  · rw [key I, key J]
  · exact Nat.card_eq_one_iff_unique.mpr ⟨Ideal.Quotient.subsingleton_iff.mpr rfl, ⟨0⟩⟩

/-- **(I) Invertibility passes through the two-factor decomposition.**  Let
`O_d` be a domain and let `I` have index `m·n` with `m, n` coprime.  Then `I` is
invertible if and only if both of its parts `I + m·O` and `I + n·O` are:
indeed `I = (I + m·O)·(I + n·O)`. -/
theorem isInvertibleIdeal_iff_sup_span_natCast [IsDomain (QuadraticOrder d)] {m n : ℕ}
    (h : m.Coprime n) {I : Ideal (QuadraticOrder d)} (hI : idealIndex I = m * n) :
    IsInvertibleIdeal I ↔
      IsInvertibleIdeal (I ⊔ Ideal.span {(m : QuadraticOrder d)}) ∧
        IsInvertibleIdeal (I ⊔ Ideal.span {(n : QuadraticOrder d)}) := by
  rw [← isInvertibleIdeal_mul_iff, sup_span_natCast_mul_sup_span_natCast I h hI]

/-- **(M×) The invertible count is multiplicative** on coprime arguments, when
`O_d` is a domain: `invertibleIdealCount d (m·n) = invertibleIdealCount d m ·
invertibleIdealCount d n` for `gcd(m, n) = 1`, `m, n ≥ 1`. -/
theorem invertibleIdealCount_multiplicative (d : ℤ) [IsDomain (QuadraticOrder d)] {m n : ℕ}
    (h : m.Coprime n) (hm : 0 < m) (hn : 0 < n) :
    invertibleIdealCount d (m * n) = invertibleIdealCount d m * invertibleIdealCount d n := by
  unfold invertibleIdealCount
  rw [← Nat.card_prod]
  -- Restrict the two-factor CRT bijection (B) to the invertible ideals, by (I).
  -- The invertible ideals of index `m·n`, as a subtype of the ideals of index `m·n`:
  have e₁ : {I : Ideal (QuadraticOrder d) // idealIndex I = m * n ∧ IsInvertibleIdeal I} ≃
      {I : {I : Ideal (QuadraticOrder d) // idealIndex I = m * n} // IsInvertibleIdeal I.1} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : Ideal (QuadraticOrder d) =>
      idealIndex I = m * n) IsInvertibleIdeal).symm
  -- (B) carries them onto the pairs both of whose components are invertible:
  have e₂ : {I : {I : Ideal (QuadraticOrder d) // idealIndex I = m * n} //
        IsInvertibleIdeal I.1} ≃
      {AB : {I : Ideal (QuadraticOrder d) // idealIndex I = m} ×
          {I : Ideal (QuadraticOrder d) // idealIndex I = n} //
        IsInvertibleIdeal AB.1.1 ∧ IsInvertibleIdeal AB.2.1} :=
    (idealSplitEquiv d h hm hn).subtypeEquiv fun I => by
      rw [coe_idealSplitEquiv_fst, coe_idealSplitEquiv_snd]
      exact isInvertibleIdeal_iff_sup_span_natCast h I.2
  -- a subtype of a product cut out componentwise is the product of the subtypes:
  have e₃ : {AB : {I : Ideal (QuadraticOrder d) // idealIndex I = m} ×
          {I : Ideal (QuadraticOrder d) // idealIndex I = n} //
        IsInvertibleIdeal AB.1.1 ∧ IsInvertibleIdeal AB.2.1} ≃
      {A : {I : Ideal (QuadraticOrder d) // idealIndex I = m} // IsInvertibleIdeal A.1} ×
        {B : {I : Ideal (QuadraticOrder d) // idealIndex I = n} // IsInvertibleIdeal B.1} :=
    Equiv.subtypeProdEquivProd
      (p := fun A : {I : Ideal (QuadraticOrder d) // idealIndex I = m} => IsInvertibleIdeal A.1)
      (q := fun B : {I : Ideal (QuadraticOrder d) // idealIndex I = n} => IsInvertibleIdeal B.1)
  -- and each factor is the set of invertible ideals of index `m`, resp. `n`:
  have e₄ : {A : {I : Ideal (QuadraticOrder d) // idealIndex I = m} // IsInvertibleIdeal A.1} ≃
      {I : Ideal (QuadraticOrder d) // idealIndex I = m ∧ IsInvertibleIdeal I} :=
    Equiv.subtypeSubtypeEquivSubtypeInter (fun I : Ideal (QuadraticOrder d) =>
      idealIndex I = m) IsInvertibleIdeal
  have e₅ : {B : {I : Ideal (QuadraticOrder d) // idealIndex I = n} // IsInvertibleIdeal B.1} ≃
      {I : Ideal (QuadraticOrder d) // idealIndex I = n ∧ IsInvertibleIdeal I} :=
    Equiv.subtypeSubtypeEquivSubtypeInter (fun I : Ideal (QuadraticOrder d) =>
      idealIndex I = n) IsInvertibleIdeal
  exact Nat.card_congr (e₁.trans (e₂.trans (e₃.trans (e₄.prodCongr e₅))))

/-- **The invertible count is determined by its prime-power values**, whenever
`O_d` is a domain: `invertibleIdealCount d n = Π_{p ∣ n} invertibleIdealCount d
(p^{v_p(n)})` for `n ≥ 1`. -/
theorem invertibleIdealCount_eq_prod_primeFactors_of_pos (d : ℤ)
    [IsDomain (QuadraticOrder d)] {n : ℕ} (hn : 0 < n) :
    invertibleIdealCount d n =
      ∏ q ∈ n.primeFactors, invertibleIdealCount d (q ^ n.factorization q) := by
  -- (M×): multiplicativity on coprime arguments; `gcd(0, y) = 1` forces `y = 1`.
  have hmul : ∀ x y : ℕ, x.Coprime y →
      invertibleIdealCount d (x * y) = invertibleIdealCount d x * invertibleIdealCount d y := by
    intro x y hxy
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [Nat.coprime_zero_left] at hxy
      subst hxy
      rw [invertibleIdealCount_one, Nat.mul_one, Nat.mul_one]
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [Nat.coprime_zero_right] at hxy
      subst hxy
      rw [invertibleIdealCount_one, Nat.one_mul, Nat.one_mul]
    exact invertibleIdealCount_multiplicative d hxy hx hy
  -- (U×) `invertibleIdealCount d 1 = 1`, and induction on the prime factorization
  rw [Nat.multiplicative_factorization (invertibleIdealCount d) hmul
      (invertibleIdealCount_one d) hn.ne',
    Nat.prod_factorization_eq_prod_primeFactors]

/-- Invertible analogue of `idealCount_eq_prod_primeFactors`. -/
theorem invertibleIdealCount_eq_prod_primeFactors (hd : IsDiscriminant d)
    {n : ℕ} (hn : 0 < n) :
    invertibleIdealCount d n =
      ∏ q ∈ n.primeFactors, invertibleIdealCount d (q ^ n.factorization q) := by
  -- `O_d` is a domain for an imaginary quadratic discriminant; Step 1.6 of the companion
  haveI := isDomain_of_isDiscriminant hd
  exact invertibleIdealCount_eq_prod_primeFactors_of_pos d hn

end QuadraticOrder
