# Thesis ↔ Lean coverage ledger

The durable index tying each numbered statement of *Singular Moduli and the Ideal Class
Group* (C. Geiger, University of Washington, 2020; `thesis.pdf`, gitignored) to its Lean
declarations under `singular_moduli/QuadraticOrder/`, with an honest note wherever the
Lean form is narrower, wider, or corrected.

What to build next lives in [WORKPLAN.md](WORKPLAN.md); the binding write-up and
file-header rules live in [AGENTS.md](AGENTS.md) §3. This file is the *reference*.

Last synchronized with the tree: 2026-12-02, after WP-D (no `sorry` left: every frozen
statement of Chapter 3 is proved).

Legend: ✅ proved · 🧊 statement frozen, proof is a `sorry` stub · ⚠️ partially covered ·
⛔ no Lean declaration yet. "WP-x" names the owning work package.

---

## Chapter 1 — Introduction

| Thesis | Lean | File | Status |
|--------|------|------|:--:|
| Def 1.1.1 `J(d₁,d₂)` | — | — | ⛔ WP-I |
| §1.2 order `O_d = ℤ[τ]`, `τ = (d+√d)/2` | `QuadraticOrder d`, `poly`, `tau`, `tau_minimal_poly`, `basis`; coordinates `exists_eq_add_smul_tau`, `add_smul_tau_inj`, `add_smul_tau_mul`, `coordEquiv` | `Basic.lean`, `Coords.lean` | ✅ |
| §1.2 norm, conjugate | `normForm`, `normForm_mul`, `tauConj`, `tau_add_tauConj`, `tau_mul_tauConj`, `normForm_eq_mul_conj`; the automorphism `conj` with `conj_conj`, `conj_add_smul_tau`, `mul_conj_add_smul_tau` | `Norm.lean`, `Conj.lean` | ✅ |
| §1.2 `(τ − τ̄)² = d` | `tau_sub_tauConj_sq_of_valid_disc` | `Discriminant.lean` | ✅ |
| §1.2 `d = Df²`, conductor, `w = v_p(f)` | `IsDiscriminant`, `IsFundamentalDiscriminant`, `ConductorPrimeSetup` | `Defs/Setup.lean` | ✅ (hypothesis bundle) |
| §1.2 `O_d = ℤ[f·(D+√D)/2] ⊆ O_D` | — | — | ⛔ no embedding `O_d ↪ O_D` (not needed before WP-K; WORKPLAN R4) |
| §1.2 ideal norm `= [O : 𝔞]` | `idealIndex`, `idealCount`, `invertibleIdealCount` | `Defs/Counting.lean` | ✅ (definitions) |
| §1.2 `Cl(O_d)`, `h_d` | — | — | ⛔ WP-K |
| §1.2 units `w_i = #O^×` | `units_eq_one_or_neg_one`, `card_units_eq_two` | `Units.lean` | ⚠️ `d < −4` only; `w(−4) = 4`, `w(−3) = 6` not formalized |

## Chapter 2 — Previous results (state, don't prove)

| Thesis | Lean | Status |
|--------|------|:--:|
| §2.1 `j`, singular moduli, CM facts, integrality of `J` | — | ⛔ WP-I (axiom layer), WP-J (honest `j`) |
| Thm 2.2.1 (Gross–Zagier) | — | ⛔ WP-I |
| Cor 2.2.2 (prime bounds) | — | ⛔ WP-I (to be *proved* from 2.2.1) |
| Thm 2.3.1 (Dorman), genus characters `ε_p` | — | ⛔ WP-I |
| Thm 2.4.1, Thm 2.4.2, `𝔄(N)`, `ρ` (Lauter–Viray) | — | ⛔ WP-I |
| Conj 2.4.3 (LV Conj 1.7) | — | ⛔ WP-I |

The thesis's statements are transcribed in [ERRATA.md](ERRATA.md) E7, with the places
that must be checked against the source papers.

## Chapter 3 — Results

### §3.1 Ideal counting

| Thesis | Lean | File | Status |
|--------|------|------|:--:|
| Question 3.0.1 | `LocusType`, `sphere`, `localFactor` (the closed form of the factor at `p ≠ ℓ`); `quasiCanonicalDeg`, `grossKeatingLength`, `ellFactorGK`, `ellFactor` (the factor at `ℓ`) — definitions with `decide` rows | `Extensions/LocalFactor.lean`, `Extensions/EllFactor.lean` | ⚠️ **Answered in prose; the counting problem is in Lean.** In Lean, for every prime including 2: Theorem B in any `(p+1)`-regular tree (`ncard_setOf_distTo_eq_localFactor`, `Extensions/Tree/`, on `ForMathlib/Combinatorics/SimpleGraph/Tree/`); the tree of lattices of `ℚ_p²` and the dictionary with pairs of matrices (`ncard_setOf_isOptimalAt_eq_localFactor`, `LatticeTree/Dictionary.lean`); the Hilbert symbol is `1` iff the form has a zero (`hilbertSym_eq_one_iff`, `Extensions/HilbertSymbol.lean`), and a pair of matrices with given invariants exists iff the symbol is `1` (`exists_hasInvariants_iff`, `LatticeTree/LocalPair.lean`); for two discriminants and an admissible `x`, the count, the existence criterion and "the local factor is the count" (`HasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt_of_mem_admissibleX`, `nonempty_localPair_iff`, `localCount_eq_localFactorAt`, all in `Extensions/LocalCount.lean`); Theorem F from its four cited inputs (F1)–(F4), which are hypotheses, never axioms (`TheoremFInputs.valuation_eq_valuationFormulaRat`, `TheoremFInputs.nonempty`, `Extensions/TheoremF.lean`), with the index condition of the prose theorem (`isSupersingularIndex_iff_hilbertNegOnlyAt`, `isSupersingularIndex_iff_forall_prime`, `Extensions/SupersingularIndex.lean`). Not in Lean: the cited inputs themselves (the geometry of [LV15b], quasi-canonical liftings, the Gross–Keating formula), so Theorems A and F as statements about `J(d₁, d₂)`; that the vertices of the tree are all the maximal orders; the derivation of the factor at `ℓ` (Lemma G). Prose: [proofs/q-3-0-1.md](proofs/q-3-0-1.md), [proofs/thm-local-pair.md](proofs/thm-local-pair.md), [proofs/thm-global-count.md](proofs/thm-global-count.md), Theorems A, B and F — every prime `ℓ` and every pair of conductors — audited by `scripts/audit_singular_moduli.py` (WP-L) |
| Prop 3.1.1 (maximal order) | `maximalIdealCount_split`, `_inert`, `_ramified` | `MaximalCase.lean`, `RootCounting/{IntegerRoots,Maximal,Symbol}.lean` | ✅ WP-E, by root counts (route R2). Stated for any fundamental `D` (no `D < 0`), `p`-uniformly via `kroneckerAtPrime` |
| **Thm 3.1.2** (all ideals of norm `p^m`) | `idealCount_prime_pow_of_le`, `_ramified`, `_inert`, `_split` | `IdealCount.lean` | ✅ WP-F. **Corrected** `p`-uniform statement (ERRATA E1, E2, E4) |
| **Cor 3.1.3** (invertible ideals) | `invertibleIdealCount_prime_pow_trivial`, `_ramified`, `_inert`, `_split` | `InvertibleCount.lean`; `p`-uniform forms `invertibleIdealCount_prime_pow_of_lt_two_mul`, `_of_ramified`, `_of_inert`, `_of_split` in `InvertibleCount/Uniform.lean` | ✅ WP-G. **Corrected** regime, inert-odd case added (ERRATA E5, E6.1) |

### §3.2 Preliminary results

| Thesis | Lean | File | Status |
|--------|------|------|:--:|
| Prop 3.2.1 (primes of `O` over `p` ↔ irreducible factors of `ḡ`) | `polyMod*`, `quadraticOrderModP_equiv_polyModQuot`, `prime_inert_iff`, `prime_ramified_iff`, `prime_split_iff`, `existsUnique_isPrime_mem_of_dvd_conductor` | `Prime/*` | ⚠️ The quotient isomorphism `O/(p) ≅ 𝔽_p[X]/(ḡ)` is proved for every `p`; the inert/ramified/split criteria only for **odd** `p`; uniqueness of the prime over `p ∣ f` for every `p`. The proposition *as stated* (explicit list of primes over `p`) has no declaration |
| Lemma 3.2.2 (`O_𝔭 = ℤ_(p)[τ]`, unit criterion) | `exists_int_denominator`, `isUnit_algebraMap_atPrime_iff_not_dvd_norm` | `Localization/Basic.lean` | ✅ WP-D (with `add_smul_tau_mem_iff_dvd_normForm`: `x + yτ ∈ P ⟺ p ∣ N(x + yτ)`). **Narrower than the thesis**: frozen for `p ∣ f`; the thesis states it for every non-split prime (ERRATA E6.10) |
| Remark 3.2.3 (split in `O` ⇔ split in `O_K` and `p ∤ f`) | — | — | ⛔ Only its consequence used in Ch. 3 (unique prime over `p ∣ f`) is proved |
| Lemma 3.2.4 (normal form) | `canonicalIdeal`, `CanonicalAdmissible`; `idealIndex_canonicalIdeal`, `canonicalIdeal_minimal_pow`, `exists_canonicalIdeal_eq`, `canonicalIdeal_inj`, `idealCount_prime_pow_eq_sum_rootCount` | `CanonicalForm.lean`, `CanonicalForm/{Membership,Index,Uniqueness,Existence,Count,Bijection}.lean` | ✅ WP-C. **Stronger than the thesis**: proved for every prime `p` and every `d` (`…_of_prime` forms), with the minimality clause (ERRATA E6.4b) and the summation formula |
| Remark 3.2.5 (ℤ-spans suffice) | `canonicalZSpan`, `canonicalIdeal_eq_zSpan` | `CanonicalForm.lean` | ✅ |
| Lemma 3.2.6 (roots of `x² ≡ p^{2r}u mod p^s`) | `cardSqrts`, `cardSqrts_prime`, `cardSqrts_prime_pow_coprime`, `cardSqrts_prime_pow_even_val_reduction`, `cardSqrts_prime_pow_even_val`, `cardSqrts_odd_val_eq_zero`, `cardSqrts_zero`, `cardSqrts_two`, `cardSqrts_four_odd`, `cardSqrts_eight`, `cardSqrts_two_pow_even_val`; `ZMod.sqrtCard_two_pow_unit` | `RootCounting/*`, `ForMathlib/Data/ZMod/SqrtCard.lean` | ✅ every `p`. States the count directly; the `p = 2` condition is on `s − 2r` (ERRATA E3, E6.5) |
| Lemma 3.2.7 (minimal `p`-power in `(p^r(τ − s))O_𝔭`) | `comap_map_span_tau_sub_eq_canonicalIdeal`; the thesis's literal statement is `algebraMap_natCast_pow_mem_map_span_tau_sub_iff`; `comap_map_eq_self_of_natCast_pow_mem` | `Localization/PrincipalMin.lean` | ✅ WP-D. Stated as the full contraction identity; shift variable renamed `a` (ERRATA E6.7). Proved by a direct contraction lemma, not by the thesis's determinant computation |
| Lemma 3.2.8 (equality of principal local ideals) | `map_span_tau_sub_eq_iff`, `map_span_tau_sub_eq_iff_canonicalIdeal_eq` | `Localization/PrincipalEq.lean` | ✅ WP-D |

### §3.3 Proofs, §3.4 Conclusion

| Thesis | Lean | Status |
|--------|------|:--:|
| §3.3 `𝔯(p^m) = Σ_k 𝔯_k(p^m)` | `idealCount_prime_pow_eq_sum_rootCount`, `idealCount_prime_pow_eq_sum_range` | ✅ WP-C, WP-F |
| §3.3 completing the square, the `κ` split | `rootCountMod_eq_cardSqrts_of_odd`, `rootCountMod_eq_cardSqrts_of_four_dvd`; the root-count table and its `p`-uniform form (namespace `RootTable`) in `RootCounting/Order.lean` | ✅ WP-F. The Lean sums run over `j` with the `p`-uniform table instead of the thesis's `κ` split |
| §3.3 `ℜ(p^m)`, exact-valuation count | `isInvertibleIdeal_canonicalIdeal_iff` (criterion), `invertibleRootCount`, `invertibleIdealCount_prime_pow_eq_sum_range`, `mul_invertibleRootCount_add_rootCountMod` | ✅ WP-G (`CanonicalForm/Invertible.lean`, `InvertibleCount/{Summation,RootLift,Levels}.lean`). By an elementary criterion instead of Lemmas 3.2.7/3.2.8 (route R3) |
| §3.4 `G_a`, `G_m`, `P¹(ℤ/p^r)` observation | `torusCard`, `invertibleIdealCount_prime_pow_eq_torusCard_mul` (`InvertibleCount/Torus.lean`) | ✅ as a counting statement: for `m ≥ 2w`, `R_d(p^m) = #T(ℤ/p^w)·r_D(p^{m−2w})`, every prime. The explanation — the factor is `[𝒪_{K,p}^× : 𝒪_p^×]`, the fibres of `𝔟 ↦ p^{−w}𝔟𝒪_K` — is Proposition E of [proofs/q-3-0-1.md](proofs/q-3-0-1.md), in prose |
| §3.4 genus class of invertible ideals meeting the conductor | — | ⚠️ Proposition D of [proofs/q-3-0-1.md](proofs/q-3-0-1.md) (odd `p`), prose + audit |

## Infrastructure not in the thesis

| What | Lean | File | Status |
|------|------|------|:--:|
| Positive definiteness of the norm; `O_d` is an integral domain | `four_mul_normForm`, `normForm_nonneg`, `normForm_eq_zero_iff`, `isDomain_of_isDiscriminant` | `Domain.lean` | ✅ |
| CRT multiplicativity of the index; finiteness; multiplicativity of the count | `idealIndex_mul_of_codisjoint`, `finite_setOf_idealIndex_eq`, `idealCount_multiplicative` | `Index/Basic.lean` | ✅ |
| Bridge: index `p^m` ⇒ primary, for `p ∣ f` (ERRATA E6.4a) | `isPrimary_of_idealIndex_prime_pow` | `Index/Primary.lean` | ✅ |
| Invertible ⇔ locally principal; coprime to conductor ⇒ invertible; calculus of invertible ideals | `IsLocallyPrincipal`, `isInvertibleIdeal_iff_isLocallyPrincipal` (instance of `Ideal.exists_mul_eq_span_singleton_iff_isPrincipal_map`); `isInvertibleIdeal_of_coprime_conductor`; `IsInvertibleIdeal.ne_bot`, `.of_mul_left`, `.of_mul_right`, `.mul` | `Index/Invertible.lean`, `Index/{InvertibleBasic,InvertibleCoprime}.lean`, `ForMathlib/RingTheory/Ideal/LocallyPrincipal.lean` | ✅ WP-G (coprime to the conductor, the calculus) and WP-D (the locally-principal equivalence, by an elementary colon-ideal argument for general rings) |
| Counts for arbitrary `n`; transfer to the maximal order | `idealCount_eq_prod_primeFactors`, `idealCount_eq_of_coprime_conductor`, `invertibleIdealCount_eq_prod_primeFactors` (general forms `idealCount_eq_prod_primeFactors_of_pos`, `rootCountMod_eq_of_coprime_conductor`, `idealCount_eq_of_coprime_of_eq_mul_sq`, `invertibleIdealCount_multiplicative`, `invertibleIdealCount_eq_prod_primeFactors_of_pos`) | `Glue.lean`, `RootCounting/CoprimeConductor.lean` | ✅ WP-H |
| Brute-force enumerator and regression vectors | `Harness.idealCountBrute`, `Harness.invertibleIdealCountBrute`, `Harness.rootCountBrute` | `Harness/*` | ✅ (test oracle, `native_decide`) |
| Independent audit of every frozen statement | — | `scripts/audit_counts.py` | ✅ (Python oracle, outside Lean) |
| Audit of the Chapter 2 formulas and of the answer to Question 3.0.1 against class-polynomial resultants | — | `scripts/audit_singular_moduli.py` | ✅ (Python + PARI oracle, outside Lean) |

## Where the Lean route diverges from the thesis

| Lean | Divergence |
|------|-----------|
| `Basic.lean` | `O_d` is defined for **all** `d ∈ ℤ` as `ℤ[x]/(x² − dx + ⌊(d² − d)/4⌋)`; the congruence `d ≡ 0, 1 (mod 4)` is introduced only where needed. |
| `Norm.lean` | The norm form is *derived* from the conjugate and Vieta, and shown multiplicative. |
| `Prime/QuotientIso.lean` | The split/inert/ramified trichotomy is transported across one ring isomorphism `O/(p) ≅ 𝔽_p[X]/(ḡ)`, replacing the thesis's index computations. |
| `IdealCount.lean`, `InvertibleCount.lean` | Statements follow ERRATA, not the thesis: one `p`-uniform theorem, corrected 2-adic values, corrected boundary regime. |
| WP-C, WP-E, WP-G, WP-H | Proof routes R1–R4 of WORKPLAN §3: coordinates instead of `ℤ/p^k[x]/(g)`; root counts instead of unique factorization; an elementary invertibility criterion instead of localization; a root bijection instead of an ideal correspondence. |
