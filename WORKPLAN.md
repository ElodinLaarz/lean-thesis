# Work plan — theorem-sized work packages

How the formalization gets built. Each **work package (WP)** is a self-contained chunk —
a whole theorem plus every lemma on the way to it — sized so one engineer owns it end to
end. Packages communicate only through **frozen statement interfaces** (see Working
agreements), so they parallelize.

Companions: [PLAN.md](PLAN.md) (architecture, Mathlib audit), [ERRATA.md](ERRATA.md)
(corrected statements — **blueprint ground truth**), [THESIS_MAP.md](THESIS_MAP.md)
(thesis statement ↔ Lean coverage ledger), [docs/proof-map.html](docs/proof-map.html)
(interactive dependency graph), [AGENTS.md](AGENTS.md) (binding write-up rules).

**This revision (2026-12-01)** re-reads the thesis end to end, audits every frozen
statement by independent enumeration, verifies the cited Mathlib API on the pin, and
replaces three proof routes with strictly simpler ones (§3). Nothing frozen changes.

**Later the same day:** WP-C, WP-F, WP-E and H1/H3 of WP-H landed — **headline #1,
Theorem 3.1.2\*, is proved** — and Question 3.0.1 has an answer with a prose proof and a
numerical audit ([proofs/q-3-0-1.md](proofs/q-3-0-1.md), §6 "WP-L").

**2026-12-02:** WP-G and H2 landed — **headline #2, Corollary 3.1.3\*, is proved**, and
with it every counting statement of Chapter 3 (milestone M2). Later the same day WP-D
landed as well: **the library contains no `sorry`.** Every statement frozen by WP-0 —
all of the thesis's Chapter 3, in its corrected form — is machine-checked on the three
standard axioms. Question 3.0.1 is answered in prose for every prime and every pair of
conductors (Theorem F).

---

## 1. Status board

Build: `cd singular_moduli && lake exe cache get && lake build` — green on Lean 4.28.0 /
Mathlib `v4.28.0`, 2379 jobs, **no warnings** (there is no `sorry` left).

| WP | Milestone | State | `sorry`s left | Where |
|----|-----------|-------|:---:|-------|
| WP-0 scaffold, statement freeze, harness | M0 | ✅ merged | — | `Defs/`, `Harness/`, blueprint, CI |
| WP-A index layer, primary bridge, units | M1 | ✅ merged | — | `Index/{Basic,Primary}`, `Prime/ConductorPrime`, `Units` |
| WP-B root counting, all `p` | M1 | ✅ merged | — | `RootCounting/*`, `ForMathlib/Data/ZMod/SqrtCard` |
| WP-A2 coordinates, conjugation, domain | M1 | ✅ done (2026-12-01) | — | `Coords.lean`, `Conj.lean`, `Domain.lean` |
| WP-C normal form (Lem 3.2.4), every prime | M1 | ✅ done (2026-12-01) | — | `CanonicalForm/{Membership,Index,Uniqueness,Existence,Count,Bijection}.lean` |
| F0–F2 root-count table | M2 | ✅ done (2026-12-01) | — | `RootCounting/{CompleteSquare,Symbol,ConductorValuation,Order}.lean` |
| **WP-F Theorem 3.1.2\*** (headline #1) | M2 | ✅ done (2026-12-01) | — | `IdealCount.lean` |
| WP-E Proposition 3.1.1 | M1 | ✅ done (2026-12-01) | — | `MaximalCase.lean`, `RootCounting/{IntegerRoots,Maximal,Symbol}.lean` |
| WP-H glue for arbitrary `n` | M2 | ✅ done (2026-12-02) | — | `Glue.lean`, `RootCounting/CoprimeConductor.lean` |
| **WP-G Corollary 3.1.3\*** (headline #2) + invertibility | M2 | ✅ done (2026-12-02) | — | `InvertibleCount.lean`, `InvertibleCount/{Summation,RootLift,Levels,Uniform}.lean`, `CanonicalForm/Invertible.lean`, `Index/{InvertibleBasic,InvertibleCoprime}.lean` |
| WP-D localization (Lem 3.2.2/7/8), invertible ⟺ locally principal | M1 | ✅ done (2026-12-02) | — | `Localization/{Basic,PrincipalMin,PrincipalEq}.lean`, `Index/Invertible.lean`, `ForMathlib/RingTheory/Ideal/LocallyPrincipal.lean` |
| WP-L Question 3.0.1 | M4 | answered in prose + audited, for every prime and every pair of conductors (Theorem F, 2026-12-02); closed forms defined in Lean | — | `proofs/q-3-0-1.md`, `Extensions/{LocalFactor,EllFactor}.lean`, `scripts/audit_singular_moduli.py` |
| WP-I, WP-J, WP-K | M3–M4 | not started | — | — |
| **WP-N** the answer to Question 3.0.1 in Lean | M5 | ⏭ **current**: N1–N6 ✅ (Theorem B in any `(p+1)`-regular tree, 2026-12-03; the concrete lattice tree, 2026-12-10; the dictionary with matrices and the unconditional count `ncard_setOf_isOptimalAt_eq_localFactor`, 2026-12-12), N7 ✅ (2026-12-12: the count for integer invariants `(d₁, d₂, x)` and for two discriminants; the right-hand side of Theorem F as a function pinned to class-polynomial resultants; the Hilbert symbol criterion at every prime; a local pair exists iff the symbol is `1`; `localCount_eq_localFactorAt`: the factor `N_p(m_x)` is the number of common optimal vertices; Theorem F over its cited inputs, which are hypotheses and are shown consistent); N8a ✅ (2026-12-13: the index condition of the Lean statement of Theorem F is the Hilbert condition alone, `isSupersingularIndex_iff_hilbertNegOnlyAt`, `isSupersingularIndex_iff_forall_prime`); next N8b–d (the factor at `ℓ`: the second difference, Gross–Keating invariants of anisotropic ternary forms, Lemma G) | — | `ForMathlib/Combinatorics/SimpleGraph/Tree/`, `QuadraticOrder/Extensions/` |
| WP-M `𝔾_a`/`𝔾_m`/`ℙ¹` observation | M4 | counting statement proved (2026-12-02, item L3 of WP-L); the torsor structure is prose only | — | `InvertibleCount/Torus.lean` |

Total: **0 `sorry`s.** The 25 frozen stubs of WP-0 are all proved; `check_frozen`-style
comparison with the base shows no statement changed. What is not formalized is outside
WP-0: Chapter 2 (WP-I, WP-J), the embedding `𝒪_d ↪ 𝒪_D` (WP-K), and the theorems of the
research layer WP-L (only their closed forms are Lean definitions).

## 2. Statement audit (2026-12-01)

Before spending proof effort, every frozen statement was checked against explicit
enumeration by an oracle written independently of the Lean harness:
[`scripts/audit_counts.py`](scripts/audit_counts.py) (pure Python, no dependencies;
`python3 scripts/audit_counts.py`, ~30 s; `--quick`, ~1 s). It enumerates ideals as
Hermite sublattices of ℤ² closed under τ and tests invertibility three ways
(`I·Ī = N(I)·𝒪`, form primitivity, multiplier ring), which must agree.

Grid: every fundamental `D` with `−120 ≤ D < 0`, every conductor `f ≤ 18`, every prime
`p ≤ 13`, every `m` with `p^m ≤ 4200` — **7,839** `(d, p, m)` cases under
`ConductorPrimeSetup` — plus positive fundamental `D` (including the degenerate `D = 1`)
for the statements frozen without a sign hypothesis.

| Frozen statements | Result |
|---|---|
| `IdealCount.lean` (4) — Theorem 3.1.2\* | all 7,839 cases agree |
| `InvertibleCount.lean` (4) — Corollary 3.1.3\* | all 7,839 agree; the two regimes cover every case exactly once |
| `CanonicalForm/Bijection.lean` (5) — Lemma 3.2.4 | agree, **for every prime `p` and every `d`**, not only `p ∣ f` |
| `MaximalCase.lean` (3) — Proposition 3.1.1 | agree, including `D > 0` and `D = 1` |
| `Glue.lean` (3) | agree |
| `Localization/PrincipalMin`, `PrincipalEq` — Lemmas 3.2.7, 3.2.8 | agree (≈14.8 M pairs for 3.2.8) |
| `Localization/Basic` — unit criterion of Lemma 3.2.2 | agrees |
| `Index/Invertible` — `isInvertibleIdeal_of_coprime_conductor` | agrees |

Not covered by enumeration (2 of 25): `exists_int_denominator` and
`isInvertibleIdeal_iff_isLocallyPrincipal` — both standard commutative algebra.

**The thesis as printed** fails on the grid only where ERRATA says it does: Theorem 3.1.2
at 636 points, all `p = 2` with `D ≡ 4 (mod 8)` (E2) or `D ≡ 5 (mod 8)` (E1); Corollary
3.1.3 at 234 points, all `p = 2` with `D` odd (E5). No odd-`p` failure, none for
`D ≡ 0 (mod 8)`. So ERRATA E1/E2/E5 is complete on this grid.
**Still open:** the author's own confirmation of E1–E5 (PLAN §7, Phase 0).

**A second oracle, for Chapter 2.** [`scripts/audit_singular_moduli.py`](scripts/audit_singular_moduli.py)
(~8 min; `--quick` ~15 s; needs `cypari2` for its global part) computes `J(d₁, d₂)` as
the resultant of two Hilbert class polynomials and compares its `ℓ`-adic valuations with
the Lauter–Viray formulas, for every pair of distinct discriminants up to a bound. It
found three errata in the printed statements of [LV15b] (ERRATA E8–E10) and audits the
answer to Question 3.0.1 (277,655 checks at bound 100, no failure).

**Mathlib names on the pin.** PLAN §3.1's names were verified against Mathlib *master*
(2026-07-14). On the pin `v4.28.0` six do not resolve; see PLAN §3.1 "Pin check". None is
on the critical path. Present on the pin and used below:
`AddSubgroup.index_eq_natAbs_det`, `cardQuot_mul_of_coprime`,
`Nat.multiplicative_factorization`, `ClassGroup.isPrincipal_of_isUnit_coeIdeal`,
`ClassGroup.equivPic` + the `Subsingleton (CommRing.Pic R)` instance for local rings,
`IsLocalization.comap_map_of_isPrime_disjoint`.

**Gaps found in the existing code** (drive WP-A2):
the coordinate lemmas (`exists_coords`, `coords_eq`, `mul_coords`) are `private` in
`Units.lean`; there is no conjugation ring automorphism (only the element `tauConj`); there
is no `IsDomain (QuadraticOrder d)` — and every invertibility argument cancels a nonzero
element. (All three closed by WP-A2.)

## 3. Route decisions (R1–R5)

The audit exposed structure that makes three planned routes unnecessary. Each decision
below **adds** lemmas; no frozen statement changes. Because the prose proofs change,
each needed driver sign-off (working agreement 1) — **given on 2026-12-01** — and needs a
doc-first rewrite, listed per package in §6. Every signature in §6 has been typechecked
against the current tree.

**R1 — Prove the normal form for every prime, by coordinates.**
An ideal `I` of index `n` in `𝒪 = ℤ ⊕ ℤτ` has Hermite basis `(a, 0), (b, c)`. Closure
under `τ` forces `c ∣ a` and `c ∣ b`, so `I = c·(ℤa′ + ℤ(τ − A))` with `c²a′ = n` and
`a′ ∣ g(A)`. Nothing here uses `p ∣ f`, primality of the ideal, or the quotient ring
`(ℤ/p^k)[x]/(ḡ)`. So Lemma 3.2.4 and its summation formula hold for *every* prime `p` and
*every* `d`, and the five frozen WP-C statements are one-line specializations.
*Replaces:* the two-generator reduction in `ℤ/p^k[x]/(g)` (Lemma D of
`proofs/lem-3-2-4.md`), which stays as a remark recording the thesis's argument.
*Buys:* WP-E and WP-H (R2, R4) for free.

**R2 — Proposition 3.1.1 from root counts, not from Dedekind theory.**
With R1, `#{I : [𝒪_D : I] = p^m} = Σ_k #roots(g_D mod p^{2k−m})`, and for fundamental `D`
the roots are: 2 at every level if `(D/p) = 1`, none if `−1`, one at level 1 only if `0`.
The sums are `m + 1`, `[m even]`, `1`.
*Replaces:* identifying `QuadraticOrder D` with a ring of integers, unique factorization
of ideals, `Ideal.absNorm`, and the `p = 2` splitting trichotomy (still unproved).
*Also:* the frozen statement has no `D < 0` and admits `D = 1`, where `𝒪_D ≅ ℤ × ℤ` is not
a domain — the Dedekind route could not have proved it as frozen.

**R3 — Invertibility by an elementary criterion, not by localization.**
For admissible `(k, A)` with `s = 2k − m ≥ 1`:
`(p^k, p^{m−k}(τ − A))` is invertible ⟺ not (`p ∣ 2A − d` and `p^{s+1} ∣ g(A)`).
(⇐) multiply by the conjugate of `(p^s, τ − A)`: the product is `p^k` times an ideal
containing the coprime integers `p^s`, `d − 2A`, `g(A)/p^s`. (⇒) otherwise
`(τ − A)·I ⊆ p·I`; if `I·J = (x)` then `(τ − A)x ∈ p·(x)`, and cancelling `x` puts
`τ − A` in `p𝒪`, absurd. For `p ∣ f` the first conjunct is automatic
(`(2A − d)² = 4g(A) + d`), giving exactly criterion (3) of `proofs/cor-3-1-3.md`.
*Replaces:* the dependence of Corollary 3.1.3\* on Lemmas 3.2.2/3.2.7/3.2.8 and on
"invertible ⟺ locally principal". The frozen fraction-free `IsInvertibleIdeal` is exactly
the shape this argument needs.

**R4 — Transfer to the maximal order by a root bijection, not an ideal correspondence.**
`τ_d = f·τ_D + c₀` with `c₀ = Df(f − 1)/2 ∈ ℤ`, hence `g_d(f·y + c₀) = f²·g_D(y)`. For
`gcd(N, f) = 1`, `y ↦ f·y + c₀` is a bijection of `ℤ/N` matching roots of `g_D` with
roots of `g_d`. With R1 this gives `idealCount d n = idealCount D n` for `gcd(n, f) = 1`.
*Replaces:* the conductor-avoiding localization isomorphism and its norm-preserving ideal
correspondence (`proofs/infra-glue.md`, Part 2).

**R5 — Localization becomes a thesis-faithfulness track.**
Lemmas 3.2.2, 3.2.7, 3.2.8 are thesis results and stay in scope, but nothing on the way
to M2 consumes them. They also get short proofs: 3.2.2 from conjugation-stability of the
unique prime; 3.2.7 because the canonical ideal is primary (WP-A bridge) with the right
index (WP-C); 3.2.8 from 3.2.7 plus uniqueness of normal forms.

## 4. Milestones and critical path

| | Milestone | Packages | Meaning |
|--|-----------|----------|---------|
| M0 | Scaffold | WP-0 ✅ | Blueprint + CI + harness; statements frozen |
| M1 | Chapter 3 preliminaries ✅ | WP-A ✅, WP-B ✅, WP-A2 ✅, WP-C ✅, WP-E ✅, WP-D ✅ | Every §3.2 lemma + Prop 3.1.1 sorry-free; reached 2026-12-02 |
| M2 | **Headline counting theorems** ✅ | WP-F ✅, WP-G ✅, WP-H ✅ | Thesis Ch. 3 counting statements fully formal (corrected statements); reached 2026-12-02 |
| M3 | Conjecture stated | WP-I (+WP-J stretch) | LV Conj 1.7 stated over audited axioms |
| M4 | Research | WP-K, WP-L, WP-M | Question 3.0.1 instrumentation + extensions |

```mermaid
flowchart LR
  WPA2[WP-A2 coords, conj, domain] --> WPC[WP-C normal form, every p]
  WPC --> RT[F1-F2 root-count table]
  RT --> WPF[WP-F Thm 3.1.2*]
  WPA2 --> G1[G1-G3 invertibility criterion]
  WPC --> G1
  G1 --> WPG[WP-G Cor 3.1.3*]
  RT --> WPG
  WPC --> WPE[WP-E Prop 3.1.1]
  WPC --> WPH[WP-H glue]
  G1 --> WPH
  WPA2 -.-> WPD[WP-D localization]
  WPC -.-> WPD
  WPG -. A_N interface .-> WPI[WP-I Ch.2 statements]
  WPH --> WPL[WP-L genus + Q3.0.1]
  WPI --> WPL
  WPH --> WPM[WP-M Ga/Gm/P1]
```

**Order of attack** (one owner): WP-A2 ✅ → WP-C ✅ → F1–F2 ✅ → WP-F ✅ → WP-E ✅ →
H1, H3 ✅ → G0–G5 ✅ → H2 ✅ → WP-D ✅. Chapter 3 is complete. The next packages are
the Chapter 2 statement layer (WP-I), which needs the source papers in `papers/`
(decision O5), and the open items of WP-L.

## 5. Working agreements (every package)

1. **Statements are frozen before proofs start.** A package removes `sorry`s under its
   frozen statements *without changing them*. New general lemmas (§6) may be added
   freely; a change to a frozen statement needs a PR touching proof doc + blueprint,
   flagged as a statement change, with driver sign-off (Caleb/Claude).
2. **One PR train per package** into `main` (PR-gated, CI green). Small stacked PRs are
   encouraged.
3. **Definition of done** — AGENTS.md §5, uniformly: zero sorries in the package's files ·
   `#print axioms` on each headline = `[propext, Classical.choice, Quot.sound]` ·
   regression vectors pass (`Harness/Regression.lean`) · `python3 scripts/audit_counts.py`
   passes · proof docs and blueprint fragments updated, `\leanok` flipped ·
   `leanblueprint checkdecls` passes.
4. **Doc-first.** Each package's first PR is the prose: update `proofs/<id>.md` and
   `blueprint/src/results/<id>.tex` to the route in §6, *then* write Lean.
5. **Don't trust the thesis text** where ERRATA overrides it. Chapter 2 statements are
   checked against the source papers (ERRATA E7).
6. **Mathlib style**: module docstrings per AGENTS §3, 100 columns, one result per file,
   case analyses over ~400 lines split into case files.
7. **No automated upstream PRs** (AGENTS §6). Upstream candidates get a `TODO(upstream):`
   line; the human opens the PR.

## 6. Packages

Sizes: S ≈ days, M ≈ 1–2 weeks, L ≈ 2–4 weeks. Names of *new* lemmas are suggestions;
frozen names are marked ❄.

### WP-A2 — Coordinates, conjugation, domain (S) ✅

**Goal:** the public coordinate API every lattice argument below stands on.
**Done 2026-12-01.** Prose: `proofs/infra-units.md` (Preliminaries "Coordinates",
Lemma 3) and `proofs/notation.md` (N3, N4). What landed, all axiom-audited:

- [x] `Coords.lean` — `exists_eq_add_smul_tau`, `add_smul_tau_inj`,
  `add_smul_tau_eq_zero_iff`, the product formula `add_smul_tau_mul`,
  `intCast_dvd_add_smul_tau_iff`, the isomorphism `coordEquiv : O_d ≃ₗ[ℤ] ℤ × ℤ`, and a
  `CharZero` instance. Elements are written `(x : O_d) + y • tau`.
- [x] `Conj.lean` — `conj : QuadraticOrder d ≃+* QuadraticOrder d` with `conj_tau`,
  `conj_tauConj`, `conj_conj`, `conj_symm`, `conj_add_smul_tau`
  (`conj (x + yτ) = (x + dy) − yτ`) and `mul_conj_add_smul_tau` (`α·ᾱ = N(α)`).
- [x] `Domain.lean` — `four_mul_normForm`, `normForm_nonneg`, `normForm_eq_zero_iff`,
  and `isDomain_of_isDiscriminant (hd : IsDiscriminant d) : IsDomain (QuadraticOrder d)`.
  Not a global instance (false for `d = 1`); consumers write
  `haveI := isDomain_of_isDiscriminant hd`.
- [x] `Index/Basic.lean` — `span_nat_le_of_idealIndex_eq` is public, with the corollary
  `natCast_mem_of_idealIndex_eq : idealIndex I = n → (n : O_d) ∈ I`.
- [x] `Units.lean` uses the public lemmas; its private copies are gone.

### WP-C — The normal form keystone (Lemma 3.2.4), for every prime (M) ✅

**Goal:** the bijection `{I : [𝒪 : I] = p^m} ↔ {(k, [A])}` and the summation formula, for
every prime `p` and every `d` (R1).
**Depends on:** WP-A2 ✅. **Unblocks:** WP-F, WP-G, WP-E, WP-H, WP-D.
**Done 2026-12-01.** C1 `add_smul_tau_mem_canonicalIdeal_iff`; C2
`idealIndex_canonicalIdeal_eq_pow` (no primality hypothesis — the proof uses none); C3
`intCast_mem_canonicalIdeal_iff`, `canonicalIdeal_minimal_pow_of_prime`; C4
`canonicalIdeal_eq_iff_of_prime`, with the (⇐) direction also as
`canonicalIdeal_eq_of_modEq`; C5 `exists_canonicalIdeal_eq_of_prime`; C6
`canonicalIdealEquiv`, `idealCount_prime_pow_eq_sum_rootCount_of_prime`. C6 went through
as a bundled `Equiv` to the sigma type; the fallback was not needed.

Already proved: `canonicalIdeal`, `CanonicalAdmissible`, `canonicalZSpan`,
`canonicalIdeal_eq_zSpan` (none needs `p` prime); the coordinate lemmas of WP-A2.

- [x] **C1 membership.** For `k ≤ m ≤ 2k`, admissible `A`:
  `x + y•τ ∈ canonicalIdeal d p k m A ↔ p^(m−k) ∣ y ∧ p^k ∣ x + A·y`.
  From `canonicalIdeal_eq_zSpan` and coordinates.
- [x] **C2 index.** The map `x + y•τ ↦ (x + A·y, y)` is a surjection
  `𝒪 → ZMod (p^k) × ZMod (p^(m−k))` with kernel the ideal (C1); so the index is `p^m`.
  (Alternative: `AddSubgroup.index_eq_natAbs_det` with the triangular basis.)
  ```lean
  theorem idealIndex_canonicalIdeal_of_prime {p : ℕ} (hp : p.Prime) {k m : ℕ} {A : ℤ}
      (h1 : m ≤ 2 * k) (h2 : k ≤ m) (hA : CanonicalAdmissible d p k m A) :
      idealIndex (canonicalIdeal d p k m A) = p ^ m
  ```
  ⇒ ❄ `idealIndex_canonicalIdeal`.
- [x] **C3 integers in the ideal.** `(n : 𝒪) ∈ canonicalIdeal … ↔ p^k ∣ n` (C1 at `y = 0`)
  ⇒ ❄ `canonicalIdeal_minimal_pow`.
- [x] **C4 uniqueness, both directions.**
  ```lean
  theorem canonicalIdeal_eq_iff_of_prime {p : ℕ} (hp : p.Prime) {k k' m : ℕ} {A B : ℤ}
      (h1 : m ≤ 2 * k) (h2 : k ≤ m) (h1' : m ≤ 2 * k') (h2' : k' ≤ m)
      (hA : CanonicalAdmissible d p k m A) (hB : CanonicalAdmissible d p k' m B) :
      canonicalIdeal d p k m A = canonicalIdeal d p k' m B ↔
        k = k' ∧ A ≡ B [ZMOD (p : ℤ) ^ (2 * k - m)]
  ```
  (⇒): `k = k'` by C3; then C1 applied to the generator `p^(m−k)(τ − B)`. ⇒ ❄ `canonicalIdeal_inj`.
  The (⇐) direction is not frozen anywhere but is needed by C6 and by Lemma 3.2.8.
- [x] **C5 existence** — the one real argument:
  ```lean
  theorem exists_canonicalIdeal_eq_of_prime {p : ℕ} (hp : p.Prime) {m : ℕ}
      (I : Ideal (QuadraticOrder d)) (hI : idealIndex I = p ^ m) :
      ∃ (k : ℕ) (A : ℤ), m ≤ 2 * k ∧ k ≤ m ∧ CanonicalAdmissible d p k m A ∧
        I = canonicalIdeal d p k m A
  ```
  1. `p^m ∈ I` (Lagrange). `I ∩ ℤ = aℤ` with `a ∣ p^m`, so `a = p^k`, `k ≤ m`.
  2. The τ-coordinates of `I` form a subgroup `cℤ` containing `a` (as `aτ ∈ I`), so
     `c = p^j`, `j ≤ k`. Pick `b` with `b + cτ ∈ I`.
  3. `aτ − (a/c)(b + cτ) = −(a/c)b ∈ I ∩ ℤ`, so `c ∣ b`; set `A := −b/c`. Now `c(τ − A) ∈ I`.
  4. `I = ℤa + ℤc(τ − A)`: subtract the right multiple of `c(τ − A)` to land in `I ∩ ℤ`.
  5. `τ·c(τ − A) = (d − A)·c(τ − A) − c·g(A)`, so `c·g(A) ∈ aℤ`, i.e. `p^(k−j) ∣ g(A)`.
  6. By C2 (with `m' = k + j`) the index is `p^(k+j)`; hence `j = m − k` and `m ≤ 2k`.

  ⇒ ❄ `exists_canonicalIdeal_eq`.
- [x] **C6 bijection and count.** An `Equiv` between `{I // idealIndex I = p^m}` and
  `Σ k ∈ Icc ⌈m/2⌉ m, {A : ZMod (p^(2k−m)) // g(A) = 0}` (well defined by C4 ⇐, injective
  by C4 ⇒, surjective by C5), then `Nat.card_sigma`:
  ```lean
  theorem idealCount_prime_pow_eq_sum_rootCount_of_prime (d : ℤ) {p : ℕ} (hp : p.Prime)
      (m : ℕ) :
      idealCount d (p ^ m) =
        ∑ k ∈ Finset.Icc ((m + 1) / 2) m, rootCountMod d (p ^ (2 * k - m))
  ```
  ⇒ ❄ `idealCount_prime_pow_eq_sum_rootCount`, as
  `idealCount_prime_pow_eq_sum_rootCount_of_prime d ConductorPrimeSetup.p_prime m`.
  Expect the friction here: lifting `A : ZMod N` to ℤ, the `N = p^0 = 1` corner, and
  `Nat.card` over a sigma type. Budget accordingly.

**Docs first:** rewrite Part (iv) of `proofs/lem-3-2-4.md` to the coordinate argument
(steps 1–6); demote Lemma D and the quotient ring `R_k` to a remark "the thesis's route";
state the result for every prime (the doc's own remark "`p`-uniformity and the role of
`p ∣ f`" already says this is true). Same in `lem-3-2-4.tex`.
**Done when:** `Bijection.lean` is sorry-free; the general lemmas exist; audit passes.

### F1–F2 — Root-count table for `g` (M) — shared by WP-F and WP-G ✅

**Goal:** closed form for `R(i) := rootCountMod d (p^i)`, `p ∣ f`. New file, e.g.
`RootCounting/Order.lean`. **Depends on:** WP-B ✅ (no order theory needed).
**Done 2026-12-01:** F1 in `RootCounting/CompleteSquare.lean`
(`rootCountMod_eq_cardSqrts_of_odd`, `rootCountMod_eq_cardSqrts_of_four_dvd`, no setup
class); F0 in `RootCounting/ConductorValuation.lean` (the splitting symbol and the
facts about fundamental discriminants in `RootCounting/Symbol.lean`); the table T1–T9 in
`RootCounting/Order.lean`, **plus a `p`-uniform form not planned here**: with
`K = kroneckerAtPrime D p`, `R(i) = p^⌊i/2⌋` for `i ≤ 2w` in every case; `K = 0`:
`R(2w+1) = p^w`, then `0`; `K = −1`: `0` for `i > 2w`; `K = 1`: `2p^w` for `i > 2w`
(namespace `RootTable`: `RootTable.up_to_threshold`,
`RootTable.Ramified.at_threshold_succ`, `RootTable.Ramified.above`,
`RootTable.Inert.above`, `RootTable.Split.above`). WP-G should consume these
and never touch `valD4`. Regression rows use `Harness.rootCountBrute`.

- [x] **F0 setup arithmetic** under `[ConductorPrimeSetup d D f p]`, `w = v_p(f)`:
  `valD4 d p` is `2w` (`p` odd, `p ∤ D`), `2w + 1` (`p` odd, `p ∣ D`), `2w − 2` (`p = 2`,
  `D` odd), `2w` (`p = 2`, `D ≡ 4 mod 8`), `2w + 1` (`p = 2`, `8 ∣ D`); and the unit part
  `u` of `d/4`: `(u/p) = (D/p)` for odd `p`; `u ≡ D (mod 8)` for `p = 2`, `D` odd;
  `u ≡ 3 (mod 4)` for `D ≡ 4 (mod 8)`. Tie each case to `kroneckerAtPrime`.
- [x] **F1 completing the square.** `4g(x) = (2x − d)² − d`.
  Odd `p`: `x ↦ 2x − d` is a bijection of `ZMod (p^i)`, so
  `rootCountMod d (p^i) = cardSqrts (p^i) (d : ZMod (p^i))`.
  `p = 2` (so `4 ∣ d`): `g(x) = (x − d/2)² − d/4`, so
  `rootCountMod d (2^i) = cardSqrts (2^i) ((d/4 : ℤ) : ZMod (2^i))`.
- [x] **F2 the table** (audited, label "WP-F root-count table"), `v = valD4 d p`:

  | Range | Case | `R(i)` |
  |---|---|---|
  | `i ≤ v` | any | `p^⌊i/2⌋` (`cardSqrts_zero`) |
  | `i > v` | `v` odd (`p ∣ D`, except `D ≡ 4 mod 8`) | `0` (`cardSqrts_odd_val_eq_zero`) |
  | `i > v` | `p` odd, `(D/p) = −1` | `0` |
  | `i > v` | `p` odd, `(D/p) = 1` | `2p^w` |
  | `i = v+1` | `p = 2`, `D ≡ 4 (mod 8)` | `2^w` — **the E2 term** |
  | `i ≥ v+2` | `p = 2`, `D ≡ 4 (mod 8)` | `0` |
  | `i = v+1, v+2` | `p = 2`, `D` odd | `2^(w−1)`, `2^w` — **the E1 terms** |
  | `i ≥ v+3` | `p = 2`, `D ≡ 5 (mod 8)` | `0` |
  | `i ≥ v+3` | `p = 2`, `D ≡ 1 (mod 8)` | `2^(w+1)` |

  From `cardSqrts_prime_pow_even_val` / `cardSqrts_two_pow_even_val` with `r = v/2`;
  the residual exponent is `i − v`, never `i` (ERRATA E3).

**Done when:** the table is a set of named lemmas; a `decide`/`native_decide` row per
table line is added to `Harness/Regression.lean`.

### WP-F — Theorem 3.1.2\* (headline #1) (M) ✅

**Depends on:** WP-C, F1–F2. **Unblocks:** WP-H.
**Done 2026-12-01.** F3 is `idealCount_prime_pow_eq_sum_range` (every prime: the sum over
`j ≤ ⌊m/2⌋` of `R(m mod 2 + 2j)`); the four sums go through the `p`-uniform table, so
there are no case files and no separate treatment of `p = 2`. The proof document was
restructured to match. One docstring on a frozen declaration was corrected
(`idealCount_prime_pow_split`: `v < m` gives `m ≥ 2w − 1`, not `m ≥ 2w + 1`, when `p = 2`
and `D` is odd); the statement is untouched.

- [x] **F3 reindex.** `idealCount d (p^m) = Σ_{i ≡ m (2), 0 ≤ i ≤ m} R(i)` (`i = 2k − m`).
- [x] **F4 the four sums** ⇒ ❄ `idealCount_prime_pow_of_le`, `_ramified`, `_inert`, `_split`.
  Sub-boundary block: `Σ p^⌊i/2⌋` over the admissible `i ≤ min(m, v)` is a geometric sum;
  the tail is read off the table. Keep ℕ-subtraction honest: in the split statement
  `m + 1 − 2w − ε` never truncates when `v < m` (audited).
- [x] Case files `IdealCount/{Trivial,Ramified,Inert,Split}.lean` if the file passes ~400 lines.

**Docs first:** `proofs/thm-3-1-2.md` already follows this route; update its
correspondence table and point Steps 2 and 5 at F1/F2 by name.
**Done when:** `IdealCount.lean` sorry-free; `#print axioms` clean; audit + regression green.

### WP-G — Invertibility + Corollary 3.1.3\* (headline #2) (M) ✅

**Depends on:** WP-A2, WP-C, F1–F2. **Unblocks:** WP-H, WP-I (`A(N)`), WP-L.
**Done 2026-12-02.** G0 `Index/InvertibleBasic.lean` (`IsInvertibleIdeal.ne_bot`,
`.of_mul_left`, `.of_mul_right`, `.mul`, `isInvertibleIdeal_span_singleton`); G1–G2
`CanonicalForm/Invertible.lean` (`isInvertibleIdeal_canonicalIdeal_iff`, with the two
directions separate and (⇐) free of `IsDiscriminant`; `…_iff_of_dvd` for `p ∣ d`); G3
`InvertibleCount/Summation.lean` (`invertibleRootCount`,
`invertibleIdealCount_prime_pow_eq_sum_range`) and `RootLift.lean`
(`mul_invertibleRootCount_add_rootCountMod`: `p·E_s + R(s+1) = p·R(s)`); G4
`InvertibleCount/Levels.lean` (the table of `E_s`, namespace `ExactRoots`) and
`Uniform.lean`; G5 `Index/InvertibleCoprime.lean`.

`InvertibleCount/Uniform.lean` proves more than the frozen statements need — a
`p`-uniform form with threshold `2w` and **no special regime at `p = 2`**:
`invertibleIdealCount_prime_pow_of_lt_two_mul` (`p^{m/2}` or `0` for `m < 2w`), and for
`m ≥ 2w` `…_of_ramified` (`p^w`), `…_of_inert` (`p^w + p^{w−1}` or `0`), `…_of_split`
(`(p^w − p^{w−1})(m + 1 − 2w)`). These are the four regimes of Proposition E of
`proofs/q-3-0-1.md`; the frozen `valD4`-regime statements are derived from them.

- [x] **G0 API** for the frozen `IsInvertibleIdeal`: principal nonzero ⇒ invertible;
  `I, J` invertible ⇒ `I * J` invertible; `I * J` invertible ⇒ `I` invertible.
- [x] **G1 the criterion** (R3):
  ```lean
  theorem isInvertibleIdeal_canonicalIdeal_iff (hd : IsDiscriminant d) {p : ℕ}
      (hp : p.Prime) {k m : ℕ} {A : ℤ} (h1 : m < 2 * k) (h2 : k ≤ m)
      (hA : CanonicalAdmissible d p k m A) :
      IsInvertibleIdeal (canonicalIdeal d p k m A) ↔
        ¬ ((p : ℤ) ∣ 2 * A - d ∧ (p : ℤ) ^ (2 * k - m + 1) ∣ normEval d A)
  ```
  and the `m = 2k` case (`= (p^k)`, invertible). Only (⇒) uses the domain, so prove the
  two directions as separate lemmas: (⇐) must hold without `hd`, because G5's frozen
  statement carries no sign hypothesis.
- [x] **G2** for `p ∣ f`: `p ∣ g(A) ⇒ p ∣ 2A − d`; so for `s = 2k − m ≥ 1` the criterion
  is `v_p(g(A)) = s`, well defined on classes mod `p^s`.
- [x] **G3 invertible summation formula** (audited). The classes mod `p^s` with
  `p^(s+1) ∣ g(A)` are exactly the reductions of the roots mod `p^(s+1)`, `p` to one:
  ```lean
  theorem invertibleIdealCount_prime_pow_eq_sum [ConductorPrimeSetup d D f p] (m : ℕ) :
      (invertibleIdealCount d (p ^ m) : ℤ) =
        (if Even m then 1 else 0) +
          ∑ k ∈ Finset.Icc (m / 2 + 1) m,
            ((rootCountMod d (p ^ (2 * k - m)) : ℤ)
              - rootCountMod d (p ^ (2 * k - m + 1)) / p)
  ```
  (statement shape not frozen — a subtraction-free ℕ form is fine).
- [x] **G4 the four sums** from the F2 table ⇒ ❄ `invertibleIdealCount_prime_pow_trivial`,
  `_ramified`, `_inert`, `_split`. Steps 4–6 of `proofs/cor-3-1-3.md` are this
  computation. The corrected regime falls out: for `p = 2`, `D` odd, the boundary
  `m = v` still lies in the telescoping block.
- [x] **G5** ❄ `isInvertibleIdeal_of_coprime_conductor`, elementarily: split `I` into
  prime-power-index factors (WP-A's CRT decomposition), each is canonical (C5) and
  satisfies the criterion because `D` is fundamental (`ℓ² ∣ D` is impossible for odd `ℓ`;
  for `ℓ = 2` the residues of `D/4` mod 4 exclude it), then G0.

**Docs first:** replace Step 1 of `proofs/cor-3-1-3.md` by the R3 argument (keep the
3.2.7/3.2.8 derivation as a remark); in `proofs/infra-invertibility.md` add the criterion
as a numbered result and give Theorem 6 the elementary proof.
**Done when:** `InvertibleCount.lean` sorry-free and `isInvertibleIdeal_of_coprime_conductor`
proved. (`isInvertibleIdeal_iff_isLocallyPrincipal` moves to WP-D.)

### WP-E — Proposition 3.1.1 (S) ✅

**Depends on:** WP-C. **Unblocks:** WP-H (closed forms at `p ∤ f`).
**Done 2026-12-01.** E1 in `RootCounting/{IntegerRoots,Maximal}.lean`
(`rootCountMod_prime_pow_of_kroneckerAtPrime_eq_one`, `…_eq_neg_one`,
`rootCountMod_prime_of_kroneckerAtPrime_eq_zero`,
`rootCountMod_prime_pow_of_kroneckerAtPrime_eq_zero`); the split and inert counts need
only `D ≡ 0, 1 (mod 4)`. Dedup candidates against WP-F's files are listed in §9, O11.

- [x] **E1 root counts in the maximal order**, `D` fundamental, `i ≥ 1`:
  `(D/p) = 1 ⇒ 2`; `(D/p) = −1 ⇒ 0`; `(D/p) = 0 ⇒ 1` at `i = 1`, `0` for `i ≥ 2`.
  For `p ∤ D` the roots are simple (`g′(x)² ≡ D` at a root), so roots mod `p^(i+1)`
  biject with roots mod `p^i` — one Hensel step by hand, uniform in `p` including 2.
  For `p ∣ D`: `v_p(D) = 1` (odd `p`), or `D/4 ≡ 2, 3 (mod 4)` (`p = 2`), kills level 2.
- [x] **E2 sums** ⇒ ❄ `maximalIdealCount_split`, `_inert`, `_ramified`.

**Docs first:** rewrite the proof in `proofs/prop-3-1-1.md` to R2; keep the thesis's
unique-factorization proof as a remark, noting it needs `D ≠ 1`.
**Done when:** `MaximalCase.lean` sorry-free.

### WP-H — Glue: counts for arbitrary norm `n` (S–M)

**Depends on:** WP-C, G0. **Unblocks:** WP-L, WP-M.

- [x] **H1** ❄ `idealCount_eq_prod_primeFactors` from WP-A's `idealCount_multiplicative`
  via `Nat.multiplicative_factorization`.
  `TODO(upstream):` `idealCount_one` and `idealCount_eq_prod_primeFactors_of_pos`
  (`Glue.lean`) hold for every integer `d` and use only the CRT multiplicativity of the
  index layer; `proofs/infra-glue.md` flags the statement as a `ForMathlib/` candidate.
  Recorded here per AGENTS §6 — the human decides if and when to open a PR.
- [x] **H2** ❄ `invertibleIdealCount_eq_prod_primeFactors` (done 2026-12-02, with
  `isInvertibleIdeal_iff_sup_span_natCast`, `invertibleIdealCount_multiplicative`,
  `invertibleIdealCount_one`, `invertibleIdealCount_eq_prod_primeFactors_of_pos`): expose WP-A's private CRT
  `Equiv` (`Index/Basic.lean`) and restrict it to invertible ideals with G0.
- [x] **H3** ❄ `idealCount_eq_of_coprime_conductor` (R4), from
  ```lean
  theorem rootCountMod_eq_of_coprime_conductor {f : ℕ} (hD : D % 4 = 0 ∨ D % 4 = 1)
      (hdf : d = D * (f : ℤ) ^ 2) {N : ℕ} (hcop : N.Coprime f) :
      rootCountMod d N = rootCountMod D N
  ```
  then H1 on both sides and the general-prime summation formula. **The signature
  sketched in the previous revision of this plan was false**: without `hD` it fails at
  `D = 2`, `f = 3`, `N = 5` (`rootCountMod 18 5 = 1`, `rootCountMod 2 5 = 2`; the constant
  term of `poly d` is a floor). `0 < N` is not needed.
- [ ] **H4** (was WP-0's promise) the bridge `idealCountBrute = idealCount`, making the
  harness a theorem rather than an oracle. Optional for M2.

**Docs first:** replace Part 2 of `proofs/infra-glue.md` by the root bijection.
**Done when:** `Glue.lean` sorry-free.

### WP-D — Localization suite (Lemmas 3.2.2, 3.2.7, 3.2.8) (M) ✅

**Depends on:** WP-A2, WP-C. **Unblocks:** nothing before M3; completes thesis coverage.
**Done 2026-12-02.** D1 as sketched (the unique prime is stable under conjugation; new:
`add_smul_tau_mem_iff_dvd_normForm`, `exists_mul_conj_eq_intCast_of_notMem`). D2 **not**
through the primary bridge: a direct lemma, `comap_map_eq_self_of_natCast_pow_mem` — an
ideal containing a power of `p` is the contraction of its extension — which needs no
case split at `r = ν = 0`; the thesis's literal statement is
`algebraMap_natCast_pow_mem_map_span_tau_sub_iff`. D3 from D2 and the uniqueness of the
normal form. D4 **not** through `ClassGroup`: an elementary colon-ideal argument, stated
for general rings in `ForMathlib/RingTheory/Ideal/LocallyPrincipal.lean`
(`Ideal.exists_mul_eq_span_singleton_iff_isPrincipal_map`); the frozen theorem is its
instance. The risk recorded for D4 did not materialize and no statement changed. D5 is
open (optional).

- [x] **D1** Lemma 3.2.2 ⇒ ❄ `isUnit_algebraMap_atPrime_iff_not_dvd_norm`,
  ❄ `exists_int_denominator`. `conj P` is a prime over `p`, so `conj P = P`; hence
  `z ∉ P ⇒ z·conj z = N(z) ∉ P ⇒ p ∤ N(z)`; and `1/s = conj s / N(s)`.
- [x] **D2** Lemma 3.2.7 ⇒ ❄ `comap_map_span_tau_sub_eq_canonicalIdeal`. The canonical
  ideal `I = (p^(r+ν), p^r(τ − a))` is primary with radical `P`
  (`isPrimary_of_idealIndex_prime_pow` + C2), so it is its own contraction; and
  `p^(r+ν)·u = p^r(τ − a)·(conj τ − a)` with `u ∉ P`.
- [x] **D3** Lemma 3.2.8 ⇒ ❄ `map_span_tau_sub_eq_iff`, from D2 and C4.
- [x] **D4** ❄ `isInvertibleIdeal_iff_isLocallyPrincipal`. (⇒): the localization is a
  local domain, so its class group is trivial (`ClassGroup.equivPic` + the Picard
  instance) and `ClassGroup.isPrincipal_of_isUnit_coeIdeal` applies. (⇐): local-to-global
  for `I·(𝒪 : I) = 𝒪`. **The one frozen statement that needs non-elementary Mathlib API —
  the main schedule risk; see §8.**
- [ ] **D5** (optional guardrail) `𝒪_P` is not a DVR for `p ∣ f`.

**Docs first:** shorten the proofs in `proofs/lem-3-2-2.md`, `lem-3-2-7.md`,
`lem-3-2-8.md` to the arguments above.
**Done when:** `Localization/*` and `Index/Invertible.lean` sorry-free.

### WP-I — Chapter 2 statement layer (L)

Unchanged in scope (state GZ 2.2.1, Dorman 2.3.1, LV 2.4.1/2.4.2, Conj 2.4.3 over
quarantined axioms; prove Cor 2.2.2 conditionally), with two updates:

- ERRATA E7 is partly resolved: the thesis PDF **renders** correctly; only its extracted
  text layer is damaged. The thesis's own Chapter 2 statements are transcribed in
  ERRATA E7 from the rendered pages. What still needs `papers/` is checking those
  transcriptions against GZ85, Dor88 and LV15b — E7 lists the places that look suspect.
- `A(N)` is stated against the frozen `IsInvertibleIdeal`; with R3 that interface no
  longer waits on localization.

### WP-L — Question 3.0.1 (research)

**Question** (thesis §3.0): without `gcd(m, cond(d₁)) = 1`, reformulate `𝔄(N)` so that
Theorem 2.4.2 still holds. **Answered** in [proofs/q-3-0-1.md](proofs/q-3-0-1.md):

- **Theorem A.** For `ℓ ∤ f₁`: `v_ℓ(F(m)) = E_ℓ(m)·∏_{p ∣ m, p ≠ ℓ} N_p(m)`, where `N_p`
  is the number of maximal orders of `M₂(ℚ_p)` containing `ℤ_p[τ₁, τ₂]` with both orders
  optimally embedded. No coprimality of `m` and `f₁`, nor of `f₁` and `f₂`.
- **Theorem B.** `N_p` is the number of vertices of the tree of `PGL₂(ℚ_p)` at distance
  `v_p(f_i)` from the maximal-order locus of `ℚ_p[τ_i]` (a vertex, an edge, a line), and
  the relative position of the two loci depends only on `v_p(m)`. Explicit table.
- **Corollary C.** [LV15b, Conjecture 1.7] (coprime conductors) follows for the same `ℓ`,
  after two corrections to its printed form (ERRATA E9, E10).
- **Proposition D.** The factor as a count of invertible ideals of `𝒪_{d₁}` in the normal
  form of Lemma 3.2.4: besides the norm, a local genus condition and a congruence modulo
  the different — the conditions §3.4 of the thesis says are missing.
- **Proposition E.** `#{invertible ideals of norm p^m} = #T(ℤ/p^w)·r_D(p^{m−2w})` for
  `m ≥ 2w`, `T = R_{𝒪_K/ℤ}𝔾_m/𝔾_m`: Corollary 3.1.3\* without a special regime at
  `p = 2`, and the `𝔾_a`/`𝔾_m`/`ℙ¹(ℤ/p^r)` observation of §3.4 as a theorem (WP-M).

- **Theorem F** (2026-12-02; closes L2). For **every** prime `ℓ` and every pair of
  conductors: the summand of `v_ℓ(J^{8/(W₁W₂)})` for an invariant `x̃` of the two
  `ℓ`-maximal orders is `I_ℓ·∏_{p ≠ ℓ} N_p`, where `I_ℓ` is the intersection number of
  the divisors of quasi-canonical liftings of levels `v_ℓ(f₁)`, `v_ℓ(f₂)` in the
  deformation space of a supersingular curve — a second difference of Gross–Keating
  lengths, with a closed form: the degree of the lower-level divisor
  (`1`, `ℓ^s + ℓ^{s−1}`, `2ℓ^s`) unless both levels agree, and then `μℓ^s` (ramified) or
  `½(μ+1)(ℓ^s + ℓ^{s−1}) + ℓ^{s−1}` (inert). For `v_ℓ(f₁) = 0` it is Theorem A's `E_ℓ`. It
  also covers `ℓ = 2` ramified in both fields.
- **Lemma G.** The Gross–Keating invariants of `ℤ_ℓ + ℓ^{c₁}𝒪₁ + ℓ^{c₂}𝒪₂` in the
  quaternion division algebra are `(0, a₂, a₃)`, `a₂ = min(2c₁+δ₁, 2c₂+δ₂)`,
  `a₂ + a₃ = μ + 2c₁ + 2c₂`, for all `ℓ` including `2`. Proved in full.

**Status of the proofs.** Theorem B, the position lemma, Lemma G and Propositions D, E
are complete in prose. Theorem A is proved *given* [LV15b] §§2–4, 6, 8, which are cited.
Theorem F is proved *given* Gross's theory of quasi-canonical liftings and the
Gross–Keating formula, which are cited; the document says which cited statements were
checked against a source and which are quoted from memory. Nothing is refereed. Audited:
`scripts/audit_singular_moduli.py` (§2), Part U for Theorem F.

**In Lean:** `Extensions/LocalFactor.lean` defines `localFactor`; 149 `decide` rows pin
it, 131 of them counts found by direct enumeration of maximal orders
(`Extensions/LocalFactorVectors.lean`). `Extensions/EllFactor.lean` defines `ellFactor`
(closed form), `grossKeatingLength` and `ellFactorGK` (the second difference), and
checks `ellFactor = ellFactorGK` by `decide` on a grid of the inputs that occur.

**Open, in order of value:**
- [ ] **L1** the author's and the [LV15b] authors' read of `proofs/q-3-0-1.md` and of
  ERRATA E8–E10 (decision O7).
- [x] **L2** `ℓ ∣ gcd(f₁, f₂)` — done 2026-12-02, Theorem F. The assumption that was
  relaxed is the one named here before: that one of the two curves is a canonical
  lifting. Friction, for the record: (i) the first idea, computing
  `End(E mod π^n)` for quasi-canonical liftings as [LV15b, §6] does for canonical ones,
  was not needed — the Gross–Keating formula gives the intersection number of the two
  loci directly, and inclusion–exclusion over the conductor exponents isolates the two
  levels; (ii) at `ℓ = 2` the Gross–Keating invariants of the lattice are not read off a
  diagonalization, so Lemma G was proved from the definition, uniformly in `ℓ`; (iii)
  the sum runs over the invariants `x̃` of the `ℓ`-maximal orders, i.e. over the
  `x ≡ 0 (mod ℓ^{s₁+s₂})`. Oracle: every pair up to 100 and every prime, and all pairs
  with a common conductor prime up to 1500 — see the Evidence table of the document.
- [ ] **L2′** an ideal-theoretic form of `I_ℓ` (a count of ideals of `𝒪_{d₁}`, as
  Proposition D is for `N_p`) when `ℓ ∣ gcd(f₁, f₂)`; and a re-read of the three cited
  statements of Part 7 against [GK93], [Gro86], [Meu07] (not reachable from the cloud
  environment; `papers/` is the place for them).
- [x] **L3** Proposition E in Lean — done 2026-12-02 (`InvertibleCount/Torus.lean`):
  `torusCard D p w = #T(ℤ/p^w)` and
  `invertibleIdealCount_prime_pow_eq_torusCard_mul`: for `m ≥ 2w`,
  `R_d(p^m) = #T(ℤ/p^w)·r_D(p^{m−2w})`, every prime. Derived from the four regimes of
  `InvertibleCount/Uniform.lean` and `maximalIdealCount_*`; the torsor structure of the
  prose proof (the fibres of `𝔟 ↦ p^{−w}𝔟𝒪_K`) is not formalized. This is the core
  statement of WP-M.
- [ ] **L4** Theorem B in Lean. Needs the tree of lattices, which is not on the Mathlib
  pin. `anthropics/fermats-last-theorem` (Apache-2.0, Lean 4.33.1 / Mathlib v4.33.0)
  contains one — `LT.LatticeTree` and `CerednikDrinfeld.BruhatTits` (vertices as classes
  of full lattices in `Fin 2 → K`, the `GL₂` action, distance, `tree_isTree`, fixed-vertex
  sets, cardinalities of orbital balls) — together with `QuaternionAlgebra.IsOrder`,
  `IsEichlerOrder`, maximal orders, and supersingular loci. Using it needs a pin bump and
  a decision on vendoring (decision O8). *Read from file names and two definition files
  only; not built or reviewed here.*
- [ ] **L5** Proposition D at `p = 2`.

### WP-N — The answer to Question 3.0.1 in Lean (XL) — current

**Goal** (owner's direction, 2026-12-03): formalize the solution of Question 3.0.1,
starting with the counting problem; the readable prose comes afterwards, with the Lean
correspondence moved to an appendix. So: Lean first, documents kept to the minimum the
three-layer rule requires.

**What "the counting problem" is.** `N_p` of Definition 1 of `proofs/q-3-0-1.md` is a
count of vertices of the `(p+1)`-regular tree: those at distance `w₁` from a locus `A₁`
and `w₂` from a locus `A₂` (a vertex, an edge or a line each), the two loci being in a
relative position fixed by `μ = v_p(m)`. Theorem B says this count is `localFactor`.
The link to arithmetic is separate: Lemma 1 and Corollary 2 identify the vertices with
maximal orders of `M₂(ℚ_p)` and the position with `v_p(m)`.

**Milestones, in priority order.**

| # | Milestone | Done when |
|---|-----------|-----------|
| N1 | Metric toolkit for trees (any `SimpleGraph` that `IsTree`): the unique neighbour towards a vertex; the separation lemma for an edge; convex sets, gates, unions | sorry-free, in the axiom audit |
| N2 | Counting engine in a `(p+1)`-regular tree: a branch has `p^k` vertices at depth `k`; the fibre of the gate map over a point of degree `k` in a convex set has `sphere p k h` vertices at height `h`; the count of `{v : d(v,A₁) = w₁, d(v,A₂) = w₂}` as a finite sum over a convex skeleton | the general formula is one theorem |
| N3 | Definition 1 in Lean: loci (`IsLocus`), distance to a set, the relative position `InPosition … μ` | definitions + basic lemmas (a locus is convex, its points have degree `t.deg` in it, its profile of distances) |
| N4 | **Theorem B**: in every `(p+1)`-regular tree, for loci in position, the count equals `localFactor p t₁ w₁ t₂ w₂ μ` | one theorem, standard axioms |
| N5 | The Bruhat–Tits tree: homothety classes of `ℤ_p`-lattices in `ℚ_p²` form a `(p+1)`-regular tree; vertices ↔ maximal orders of `M₂(ℚ_p)` | instance of the abstract tree of N1–N4 |
| N6 | Lemma 1 and Corollary 2: the locus of a quadratic order; optimal embedding of conductor `p^w` ⟺ distance `w`; the position of two loci from `v_p(m)` | `N_p` as a count of maximal orders equals `localFactor` |
| N7 | Theorems A and F as Lean statements over the cited inputs ([LV15b] §§2–4, 6, 8; Gross; Gross–Keating) stated as explicit hypotheses, never as `axiom` | statement layer, alongside WP-I |
| N8 | Proposition D (the ideal form) and Lemma G in Lean | later |

**Order of attack.** N1 → N2 → N3 → N4 is one self-contained block with no number
theory in it and no dependency outside the Mathlib pin; it is the walking skeleton of
the counting theorem and comes first. N5–N6 are the risky part (lattices over `ℤ_p`,
orders of `M₂(ℚ_p)` — nothing of this is on the pin): a read-only spike on what the pin
offers and on decision O8 runs in parallel with N1–N4, and the plan for N5–N6 is fixed
only after it reports.

**Design decisions (journal).**
- The tree is abstract: any `G : SimpleGraph V` with `G.IsTree` and all degrees `p + 1`.
  The Bruhat–Tits tree becomes an instance in N5. This decouples the count from the
  `p`-adic infrastructure.
- All tree geometry is done through the metric `G.dist` and two facts — adjacent
  vertices have distances to a third differing by exactly one (Mathlib), and the
  neighbour towards a vertex is unique — not through walks. Convexity is "the neighbour
  of `c` towards `t` stays in the set".
- The loci are handled uniformly through their type's degree (`0, 1, 2`) and the number
  of their points at each distance from a given point (`0`; `1` at distance one; `2` at
  every distance). Then only four configurations need a proof: a bridge of length
  `D ≥ 0` (apart or touching, every pair of types), the same edge twice, an edge on a
  line, two lines sharing `n ≥ 1` edges.
- `localFactor` is the target as it stands (it is pinned by 149 `decide` rows). If the
  proof finds an input in a defined position where it disagrees with the tree, that is a
  finding to report, not something to adjust silently.
- No `sorry` is ever written into the repository (CI rejects it): drafts live outside
  the tree until they compile; what is not yet proved is absent, not stubbed.

**Do not polish yet.** The prose of the new documents (a short complete proof is
enough; the readable rewrite of the whole write-up is a later phase); names and file
layout of the toolkit; generality beyond what N4 uses; a concrete tree exhibiting every
position (non-vacuity) before N5; upstreaming.

**Assumptions** (to revisit if they bite). The pin stays at Mathlib `v4.28.0` for
N1–N4. `Set.ncard` is an acceptable way to state the counts. A hypothesis `0 < p` (or
`p.Prime`) may be added to N4 if a degenerate tree needs it.

- [x] **N1** metric toolkit — done 2026-12-03:
  `ForMathlib/Combinatorics/SimpleGraph/Tree/{Metric,Convex,Segment}.lean`. The neighbour
  towards a vertex (`Connected.exists_adj_dist_add_one_eq`,
  `IsTree.eq_of_adj_of_dist_add_one_eq`), the separation lemma
  (`IsTree.dist_eq_of_adj_of_sides`), `IsConvex`, `distTo`, gates
  (`IsTree.existsUnique_gate`), unions (`IsTree.isConvex_union`), segments.
  `TODO(upstream):` the files under `ForMathlib/Combinatorics/SimpleGraph/Tree/`
  (`Metric`, `Convex`, `Segment`, `Geodesic`, `Glue`, `Regular`, `Rooted`) are statements
  about `SimpleGraph.IsTree` with no reference to this project and are candidates for Mathlib;
  to be proposed by a human (AGENTS §6), after a pass for Mathlib naming and generality.
- [x] **N2** counting engine — done 2026-12-03: `Tree/Regular.lean`
  (`IsTree.ncard_branch`: `p^k` vertices at depth `k`) and
  `QuadraticOrder/Extensions/Tree/GateCount.lean` (`ncard_gateFibre`,
  `ncard_setOf_distTo_eq_sum`: the count as a finite sum over a convex skeleton). No
  hypothesis on `p` was needed. Prose: `proofs/infra-tree.md`.
- [x] **N3** Definition 1 in Lean — done 2026-12-03 (`Extensions/Tree/{Locus,LocusProfile}.lean`):
  `IsLocus G t A`, `InPosition G t₁ A₁ w₁ t₂ A₂ w₂ μ`, and the facts about a locus (it is
  convex, each point has `t.deg` neighbours in it, its profile of distances).
- [x] **N4** **Theorem B** — done 2026-12-03 (`Extensions/Tree/TreeCount.lean`):
  `ncard_setOf_distTo_eq_localFactor`. In every tree whose vertices all have `p + 1`
  neighbours, for loci in the position prescribed by `μ`, the number of vertices at
  distances `(w₁, w₂)` is `localFactor p t₁ w₁ t₂ w₂ μ`. **No hypothesis on `p`, and no
  input in a defined position at which `localFactor` differs from the tree.** The proof
  ended up with two configurations rather than four: loci apart (a bridge), and loci
  meeting in a segment with `m ≥ 0` edges (the same vertex or edge twice, an edge on a
  line, two lines sharing `n` edges are `m = 0, 1, 1, n`). Prose:
  `proofs/thm-tree-count.md`. What this does **not** say yet: that the tree is the tree
  of maximal orders of `M₂(ℚ_p)` and that the position is the one given by `v_p(m)` —
  that is N5–N6.
- [x] **N5–N6 spike** (2026-12-03, read-only). On the pin: `ℤ_[p]` is a DVR with
  uniformizer `p` and reduction maps `PadicInt.toZModPow`; `Submodule.IsLattice`
  (lattices over `R` in a `K`-space, closed under homothety, free) exists, and its
  docstring names the Bruhat–Tits tree as the intended use, but no vertex type, adjacency
  or tree is defined; Smith normal form exists (`Submodule.exists_smith_normal_form_of_rank_eq`)
  **without** uniqueness of the elementary divisors; there is no notion of an order or
  of a maximal order of a matrix algebra, no `ℙ¹` over a ring, and nothing about regular
  trees. The Fermat repository has all of it by file name (`tree_isTree`, distance by
  determinant, "maximal order = stabilizer of a lattice"), on Lean 4.33.1; its clone
  here has no file contents, so nothing can be read or reused offline.
- [x] **N5** the rooted lattice tree — done 2026-12-10:
  `ForMathlib/Combinatorics/SimpleGraph/Tree/Rooted.lean` (a graph given by a parent map
  on levels is a tree: `IsRooted.isTree`, `IsRooted.dist_root`) and
  `QuadraticOrder/Extensions/LatticeTree/{Basic,Lattice,Sphere}.lean`: `LatticeVertex p`
  (`fin n a`, the lattice `x ≡ a·y (mod p^n)`, level `n`; `inf n b`, the lattice
  `y ≡ p·b·x (mod p^{n+1})`, level `n + 1`), `latticeTree p`, `latticeTree_isTree`,
  `ncard_neighborSet_latticeTree` (`p + 1` neighbours; needs only `p ≠ 0`),
  `latticeTree_dist_root`, the level counts, the lattice of a vertex as a
  `Submodule ℤ_[p] (Fin 2 → ℤ_[p])` with its relation to the parent's lattice, the line
  `axis`, and Theorem B applied in it (`ncard_setOf_dist_root_eq_localFactor`), so the
  hypotheses of Theorem B are satisfiable. Prose: `proofs/infra-lattice-tree.md`.
- [x] **N6** (2026-12-12) — design after the spike. **Decision (2026-12-10, N4 has landed):
  the rooted model is adopted**; the pin bump of decision O8 stays the fallback. Stages:
  N5 the rooted tree `⊔_n ℙ¹(ℤ/p^n)` is a tree with all degrees `p + 1` (this also makes
  Theorem B non-vacuous: a concrete tree exists); N6a one quadratic order — stable
  vertices, the multiplier ring at a vertex, the locus, conductor exponent = distance;
  N6b two orders — the position of the two loci from `v_p(m)` (Lemma 1); N6c the count of
  vertices at which both orders are optimally embedded equals `localFactor … (v_p(m))`,
  by Theorem B. Until it is proved, the target of N6c is recorded as a `Prop`-valued
  definition, never as a `sorry`. What the rooted model does not give: that every
  maximal order of `M₂(ℚ_p)` containing the two orders is the endomorphism ring of a
  lattice in the model — "maximal order" is `End(L)` by definition there.
  The rooted model: Fix a lattice `L₀ = ℤ_p²` stable under both quadratic orders;
  the vertices at distance `n` from it are the sublattices `L ⊆ L₀` with `L₀/L ≅ ℤ/p^n`,
  i.e. the points of `ℙ¹(ℤ/p^n)`, and the parent of `L` is its reduction modulo
  `p^{n−1}`. A graph given by a parent map on levels is a tree, and regularity is the
  count of lines; this avoids homothety classes, the uniqueness of elementary divisors
  and the general theory of maximal orders ("maximal order" is `End(L)` by definition).
  For one quadratic order with `L₀ = ℤ_p[τ]`, the stable vertices at depth `n` are the
  ideals `(p^n, τ − A)` with `g(A) ≡ 0 (mod p^n)` — the normal form of Lemma 3.2.4 and
  the root counts of Chapter 3 — and "multiplier ring exactly `ℤ_p[τ]`" is the
  invertibility criterion of WP-G. So the dictionary for one order is largely Chapter 3
  re-read as geometry; the genuinely new part is the second order acting on the same
  lattice (Lemma 1: the position of the two loci from `v_p(m)`), which needs `ℤ_[p]`
  matrices or a formulation modulo `p^N`. Fallback if a base-point-free tree is wanted:
  decision O8 (pin bump and vendoring), which needs network access to the Fermat
  repository's contents.

  **N6 design (2026-12-11).** The target, checked numerically before any Lean was
  written (about 4000 random pairs of integer matrices, `p ∈ {2, 3, 5, 7}`, every pair
  of types and every position, no mismatch): for `τ₁, τ₂ ∈ M₂(ℤ_p)` with
  `disc τ_i = p^{2w_i} D_i`, `D_i` fundamental at `p` of type `t_i`, and
  `det(τ₁τ₂ − τ₂τ₁) ≠ 0`,
  `#{v | IsOptimal τ₁ v ∧ IsOptimal τ₂ v} = localFactor p t₁ w₁ t₂ w₂ (v_p det(τ₁τ₂ − τ₂τ₁))`.
  Here `IsOptimal τ v` says that `τ` preserves the lattice of `v` and no `(τ − s)/p`
  does; and `m = det(τ₁τ₂ − τ₂τ₁)` is the `m = (d₁d₂ − x²)/4` of the companion (for
  `e_i = 2τ_i − tr τ_i`, `e₁e₂ + e₂e₁ = 2x`). Taking the `τ_i` integral loses nothing:
  the order they generate has reduced discriminant `m`, lies in a maximal order, and a
  change of basis makes that order `M₂(ℤ_p)`. The route is shorter than Parts 0–1 of
  the companion and uses no order theory:
  - *Height.* Each vertex `v` has an explicit basis matrix `g_v` (`det = ± p^{level}`);
    put `h_τ(v) = cont(adj(g_v) τ g_v) − level(v)`, where `cont(N)` is the largest `k`
    with `N ∈ ℤ_p + p^k M₂(ℤ_p)`, that is `min(v(N₀₁), v(N₁₀), v(N₀₀ − N₁₁))`. Then
    `IsOptimal τ v ⟺ h_τ(v) = 0`.
  - *Local step.* Writing `(A, B, C) = (N₁₀, N₁₁ − N₀₀, −N₀₁)/p^{cont}` for the
    primitive binary form `z ↦ z ∧ Nz` at `v`, the `p + 1` neighbours are the
    substitutions `(x, y) ↦ (x, ξx + py)`, `ξ ∈ {0..p−1}`, and `(x, y) ↦ (px, y)`
    (children and parent, up to a unimodular change and a homothety), and the height
    moves by `−1` at a non-root of the form mod `p`, by `0` or `+1` at a root; `+1`
    exactly at a double root with value divisible by `p²`. Which case occurs is read
    off `disc τ / p^{2h}`: this is root counting of a binary form, as in Chapter 3.
  - *Potential lemma (pure graph theory).* In a tree, a function `h ≤ w` such that
    every vertex below `w` has exactly one neighbour that is not lower, one step
    higher, and every vertex at `w` has exactly `deg t` neighbours at `w` and the
    others one lower, has `{h = w}` a locus of type `t` and `h = w − distTo {h = w}`.
  - *Two matrices.* `det[N₁, N₂]` is multiplied by `det(g)⁴` under a change of basis,
    so `v_p(m) = 2(h₁(v) + h₂(v)) + ε(v)` at every vertex, with `ε(v) ≥ 0` the
    valuation of the commutator determinant of the two primitive parts; `ε(v) = 0`
    iff the two forms have no common root mod `p`. This gives every case of
    `InPosition` except line/line with `n > 0`, which is computed in a basis that
    diagonalizes `τ₁` (Hensel): the common vertices are `g·diag(p^j, 1)` for
    `−v(A) ≤ j ≤ v(C)`, and `ε = v(A) + v(C)`.
  Stages: N6a = height, local step, potential lemma, one-matrix theorem; N6b = the
  position; N6c = the count.

  **N6 done (2026-12-12).** Proved in Lean, no `sorry`, standard axioms, every prime
  including `p = 2`:
  `ncard_setOf_isOptimalAt_eq_localFactor` (`LatticeTree/Dictionary.lean`) — for
  `τ₁, τ₂ ∈ M₂(ℤ_p)` with `matrixDisc τ_i = p^(2w_i) D_i`, `D_i` fundamental at `p` of type
  `t_i`, and `det(τ₁τ₂ − τ₂τ₁) ≠ 0`, the number of vertices of the lattice tree at which
  both are optimally embedded is `localFactor p t₁ w₁ t₂ w₂ (v_p det(τ₁τ₂ − τ₂τ₁))`.
  `TreeDictionary p` is now a theorem (`treeDictionary`). Files, under
  `Extensions/LatticeTree/` unless noted: N6a — `Tree/Potential.lean` (the potential
  lemma), `Basis.lean`, `Height.lean` (content, height, step formula), `LocalStep.lean`
  (the three local properties), `OptimalHeight.lean` (optimal embedding is height
  zero), `HeightLocus.lean` (`hasLocus_heightLocus`); N6b — `Resultant.lean` (the
  commutator determinant as a resultant; `v_p(m) = 2(h₁ + h₂) + v_p(Res)` at every
  vertex), `Position.lean` (every case of the position except the count for two lines),
  `Diagonal.lean` and `LineLine.lean` (two lines that meet share
  `v_p(m) − 2(w₁+w₂) + 1` vertices: Hensel, a diagonal basis, a walk); N6c —
  `Dictionary.lean`. Concrete instances: `Examples.lean` (in flight).
  What this does NOT contain (unchanged from the decision above): the statement is about
  integral matrices and the vertices of the rooted tree; that the vertices are all the
  maximal orders of `M₂(ℚ_p)`, that a pair of embeddings into `M₂(ℚ_p)` can be conjugated
  to integral matrices, and that such a pair exists exactly when the Hilbert symbol
  `(d₁, −m)_p` is `1`, are argued in prose only (`proofs/q-3-0-1.md`, Part 1) and belong
  to N7.
- [x] **N7** — done 2026-12-12. Stages N7a–N7e.
  - [x] **N7a, the count in terms of `(d₁, d₂, x)`** (2026-12-12;
    `LatticeTree/Invariants.lean`). `four_mul_det_comm`:
    `4 det(τ₁τ₂ − τ₂τ₁) = disc τ₁ · disc τ₂ − x²` with `x = 2 tr(τ₁τ₂) − tr τ₁ tr τ₂`
    (`pairInvariant`); `isFundamentalAt_intCast_iff`: the type of an integer at `p` by
    integer conditions (`IsFundamentalAtInt`, decidable); and
    `ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant`: for `d_i = p^(2w_i) D_i`,
    any pair of matrices over `ℤ_p` with invariants `(d₁, d₂, x)` (`HasInvariants`),
    `4m = d₁d₂ − x²`, `m ≠ 0`, the number of common optimal vertices is
    `localFactor p t₁ w₁ t₂ w₂ (padicValInt p m)`.
  - [x] **N7b, the right-hand side of Theorems A and F as a function** (2026-12-12;
    `Extensions/GlobalFormula.lean`, `GlobalFormulaVectors.lean`,
    `scripts/gen_global_vectors.py`; 227 rows, no row disagrees with the oracle). `valuationFormula d₁ d₂ ℓ : ℕ` is `W₁W₂` times the
    right-hand side of Theorem F — Hilbert symbol on integers (`hilbertSym`), `N_p(m_x)`
    (`localFactorAt`), `ellFactor`, the term `H` — pinned by `decide` to a table of
    `8 v_ℓ(J(d₁, d₂))` computed by PARI from class-polynomial resultants. Done when the
    table covers every regime of the theorem (ℓ prime to both conductors, dividing one,
    dividing both; ℓ = 2). A row that disagrees with the oracle is reported, never
    adjusted.
  - [x] **N7c, the count for two discriminants, and Theorem F over its cited inputs**
    (2026-12-12; `Extensions/GlobalCount.lean`, `Extensions/TheoremF.lean`;
    `proofs/thm-global-count.md`). **Decision (2026-12-12, by the agent, the author was
    asked and had not answered; cheap to overturn):** `J(d₁, d₂)` cannot be defined on
    the pin, so Theorem F is stated for an abstract structure whose fields are exactly
    the statements quoted from the literature — the reduction of `v_ℓ(J)` to a sum over
    `x̃` of (intersection number) × (number of maximal orders), the local–global
    description of that number as a product over `p ≠ ℓ` of counts of vertices, and the
    Gross–Keating value of the intersection number. They are hypotheses, never `axiom`s.
    The Lean proof then supplies what is ours: (1) for a discriminant `d` and a prime
    `p`, `d = p^(2w) d̃` with `w = conductorExp d p` and `d̃ = maximalDisc d p` of the type
    `localType d p`; (2) hence the count of N7a is
    `localFactor p (localType d₁ p) (conductorExp d₁ p) … (v_p(m_x))`; (3) the factor is
    `1` at the primes not dividing `m_x`, so the product over `p ≠ ℓ` is finite; (4) the
    computable Hilbert symbol does not change when an argument is multiplied by the
    square of an integer prime to `p`. Theorem A is the case `ℓ ∤ f₁` of Theorem F and is
    not stated separately.
    Result: `TheoremFInputs.valuation_eq_valuationFormulaRat` and
    `TheoremFInputs.unitCount_mul_valuation` — for every system of inputs the valuation
    is the function of N7b. No claim of the design was false. One difference from the
    statement in `proofs/q-3-0-1.md`: the index condition `IsSupersingularIndex` has,
    besides the Hilbert condition, the three conditions that the function of N7b tests
    (`ℓ ∣ m̃`, `ℓ` split in neither field). They follow from the Hilbert condition for an
    actual pair of orders; that implication is not proved in Lean.
  - [x] **N7d, the Hilbert symbol** (2026-12-12; `Extensions/HilbertSymbol.lean` and
    `Extensions/HilbertSymbol/`, `LatticeTree/PairDescent.lean`,
    `LatticeTree/LocalPair.lean`; `proofs/thm-local-pair.md`). The hardest item left in
    the counting problem. (1) The classical criterion: for nonzero integers `a`, `b`,
    `hilbertSym p a b = 1` if and only if `z² = a x² + b y²` has a nonzero solution in
    `ℤ_p` (odd `p`, then `p = 2`). (2) For `d_i ≡ 0, 1 (mod 4)`, `4m = d₁d₂ − x²`,
    `d₁ m ≠ 0`: a pair of matrices over `ℤ_p` with invariants `(d₁, d₂, x)` exists if
    and only if `hilbertSym p d₁ (−m) = 1`. With (2), `localFactorAt d₁ d₂ x p` — the
    `N_p(m_x)` of Definition 1, Hilbert condition included — is the number of common
    optimal vertices of every such pair, and it is `0` when there is none.
    Result: `hilbertSym_eq_one_iff` (every prime, `p = 2` by explicit witnesses in
    `ℤ_[2]`) and `exists_hasInvariants_iff`. The converse of (2) was not proved by the
    route planned (an order in `M₂(ℚ_p)` conjugated into a maximal order) but by a descent
    inside `ℤ_p`: a zero of `Z² = d₁X² − mY²` gives a pair with invariants
    `(c₁²d₁, c₂²d₂, c₁c₂x)`, and one step removes a factor `p²` (`ExistsPair.descent`).
    `scripts/audit_hilbert_symbol.py`: 36,400 pairs `(a, b)` for `p ≤ 13`, 6,436 of them
    with symbol `−1`, no disagreement with a search for zeros (the first version skipped
    all pairs with `p ∣ ab` for `p = 5, 7`; fixed 2026-12-13 after review).
  - [x] **N7e, the local factor is the count** (2026-12-12; `Extensions/LocalCount.lean`;
    Corollary 4 of `proofs/thm-local-pair.md`). `localCount p d₁ d₂ x` — the number of
    common optimal vertices of a chosen pair with invariants `(d₁, d₂, x)`, and `0` if
    there is none — equals `localFactorAt d₁ d₂ x p`, and every pair has that count
    (`localCount_eq_localFactorAt`, `LocalPair.optimalCount_eq_localCount`).
    Consequence: `TheoremFInputs.nonempty`, the hypotheses (F1)–(F4) of N7c are
    consistent for all `d₁, d₂` and every `ℓ` (a check of the hypotheses against each
    other, not a statement about `J`).
  - What stays in prose after N7: that the vertices of the rooted tree are all the
    maximal orders of `M₂(ℚ_p)`; the cited inputs (F1)–(F4) of N7c themselves (so Theorem F,
    as a statement about `J(d₁, d₂)`, is not a Lean theorem); the factor `ellFactor` at
    `ℓ` is a definition checked on a grid, its derivation (Lemma G) is N8.
- [ ] **N8** — the factor at `ℓ`. **Design (2026-12-12).** Goal: in the Lean statement
  of Theorem F the hypothesis on the intersection number is no longer "it equals
  `ellFactor`" but the two statements actually quoted from the literature, (QC) and
  (GK) of `proofs/q-3-0-1.md`, Part 7; everything between them and `ellFactor` — Lemma G
  and the second difference of Step 1 — is proved.
  **Decision (2026-12-12, by the agent; cheap to overturn):** Lemma G is formalized
  without the quaternion division algebra over `ℚ_ℓ`, which is not on the pin. The
  lattice `ℤ_ℓ + ℓ^c₁ 𝒪₁ + ℓ^c₂ 𝒪₂` enters only through its norm form, an explicit
  ternary quadratic form over `ℤ_ℓ` in `(d̃₁, d̃₂, x̃)`, and "inside the division
  algebra" becomes "the form is anisotropic", which the Hilbert symbol criterion of N7d
  gives from `(d̃₁, −m̃)_ℓ = −1`. The Lean proof therefore differs from Part 7, Step 2:
  the trace inequality (a) becomes a Cauchy–Schwarz inequality for anisotropic forms,
  proved by Hensel's lemma on the discriminant of `t ↦ Q(x + t y)`, and the graded-ring
  argument (e) becomes a computation of the discriminant of the form in a
  valuation-orthogonal basis. A new proof document records this route.
  - [x] **N8a, the index condition** — done 2026-12-13
    (`Extensions/SupersingularIndex.lean`, with the integer lemmas at `2` in
    `Extensions/SupersingularAtTwo.lean` and the valuation in
    `Extensions/SupersingularValuation.lean`; Proposition 6 and Corollaries 7, 8 of
    `proofs/thm-global-count.md`). Proved: `isSupersingularIndex_iff_hilbertNegOnlyAt`
    (the three extra conditions of N7c follow from the Hilbert condition, for every `ℓ`
    including 2), and the same with the condition at every prime instead of the primes
    dividing `2 d̃₁ m̃` (`hilbertNegOnlyAt_iff`, `isSupersingularIndex_iff_forall_prime`);
    `hilbertSym_neg_mInvariant_comm` (item (2), by exchanging the two
    matrices of a pair in the existence criterion, with no multiplicativity of the
    symbol); `IsSupersingularIndex.primeVal_cases` (item (4), with `primeVal ℓ m̃`, the
    argument `ellFactor` receives). Item (1) is proved in the form needed: for `ℓ ∤ m̃`
    and `d̃₁` fundamental at `ℓ` (no type hypothesis for odd `ℓ`). Not Lean statements:
    that the three cases of (4) exclude each other, and which branch of the closed form
    of `ellFactor` each case selects. The plan as written was: For `x ∈ admissibleX d₁ d₂`, `d_i ≡ 0, 1 (mod 4)`:
    (1) `(d₁, −m)_p = 1` at every prime `p ∤ m`; (2) `(d₁, −m)_p = (d₂, −m)_p`;
    (3) the symbol is `1` when `p` splits in one of the fields. Hence
    `IsSupersingularIndex d₁ d₂ ℓ x̃ ↔ HilbertNegOnlyAt ℓ d̃₁ m̃`: the three extra
    conditions of N7c are consequences, and the Lean statement of Theorem F has the index
    condition of the prose. (4) At a supersingular index: two inert fields force `μ` odd,
    one inert and one ramified force `μ = 1`, two ramified force `μ ≥ 2` — the ranges in
    which N8b applies.
  - **N8b, the second difference** (`Extensions/EllFactorIdentity.lean`;
    `proofs/thm-ell-factor.md`). `ellFactorGK = ellFactor` for every prime `ℓ` and all
    levels, in the three ranges of N8a (4); today it is a `decide` check on a grid.
  - **N8c, Gross–Keating invariants of an anisotropic ternary form**
    (`Extensions/GrossKeating/`; `proofs/thm-gk-invariants.md`). The hardest item.
    For a free `ℤ_ℓ`-module of rank 3 with an anisotropic quadratic form `Q`, and
    `w = v_ℓ ∘ Q`: (1) `2 v(B(x, y)) ≥ w(x) + w(y)` and `w(x + y) ≥ min(w(x), w(y))`;
    (2) the definition of the Gross–Keating invariant [IK, Def. 0.1] as a predicate;
    (3) if a basis is `w`-orthogonal with values `(0, a₂, a₃)`, the invariant is
    `(0, a₂, a₃)`; (4) in a `w`-orthogonal basis `v(Δ) = a₁ + a₂ + a₃` for the
    half-discriminant `Δ`, every prime including 2; (5) a lattice with a vector of unit
    norm has a `w`-orthogonal basis starting with it.
  - **N8d, Lemma G and Theorem F** (after N8a–N8c). The norm form of two orders, its
    half-discriminant `ℓ^(2c₁+2c₂) m̃`, its anisotropy at a supersingular index, the value
    `a₂ = min(2c₁ + δ₁, 2c₂ + δ₂)`; Lemma G; `TheoremFInputs` restated with (QC) and (GK)
    as fields, and the present field (F4) derived.
  - Proposition D (the ideal-theoretic form of the count) is not part of N8: its
    statement at `p = 2` is still open in prose (`proofs/q-3-0-1.md`).

### WP-J, WP-K, WP-M

Unchanged; see PLAN §7 Phase 3–4. Notes from the pin check: the modular discriminant and
`UpperHalfPlane.qExpansion` named in PLAN are not on `v4.28.0` (WP-J needs a pin bump
first); WP-K still needs the embedding `𝒪_d ↪ 𝒪_D`, which R4 lets M2 skip. WP-M's
statement is now Proposition E of `proofs/q-3-0-1.md`.

## 7. Do not polish yet

M2 was reached on 2026-12-02; these deferred polish and upstreaming items are now open
(still no automated upstream PRs — AGENTS §6):

- Upstreaming prep for `ForMathlib/Data/ZMod/SqrtCard.lean` (and no automated upstream
  PRs ever — AGENTS §6).
- The `SingularModuli/` rename and layout migration sketched in PLAN §9.
- De-densifying the merged WP-A/WP-B proofs.
- Blueprint site/PDF styling and the proof-map layout.
- Generalizations beyond R1: composite-index normal forms, non-monogenic orders, real
  quadratic fields as a feature.
- A Lean-side closed-form grid in `Harness/` (the Python audit covers it for now).
- WP-I onward, except transcription checks once `papers/` is available.

## 8. Risks, ranked

1. ~~**C6 plumbing** (WP-C).~~ Retired: C6 landed as a bundled `Equiv`.
2. ~~**D4 invertible ⟺ locally principal.**~~ Retired: proved as frozen, by an elementary
   argument with the colon ideal; no fractional-ideal or class-group API was needed.
3. ~~**F0/F2 two-adic bookkeeping.**~~ Retired: the table is proved; the `p`-uniform form
   removes the 2-adic case split from WP-F and WP-G.
4. **ERRATA not yet author-confirmed.** *Mitigation:* three independent enumerations
   agree; the audit script is in the repo for the author to run.
5. ~~**ℕ-subtraction in frozen statements.**~~ Retired for Chapter 3: every frozen
   closed form is proved, and `proofs/cor-3-1-3.md` Remark 5 lists the four truncated
   subtractions and why each is exact in its regime. Consumers (WP-I, WP-L) should use
   the subtraction-free forms of `InvertibleCount/Uniform.lean` where they can.

## 9. Open decisions for the driver

| # | Decision | Recommendation |
|---|----------|----------------|
| O1 | Sign off R1–R5 (prose proofs of 3.2.4(iv), 3.1.1, 3.1.3 Step 1, infra-invertibility Thm 6, infra-glue Part 2, 3.2.7, 3.2.8 change) | **Approved 2026-12-01** |
| O2 | Generalize Lemma 3.2.2 to "`P` is the unique prime over `p`" (the thesis states it for every non-split prime; the frozen form covers `p ∣ f` only) | Defer to WP-D; statement change, needs sign-off |
| O3 | Drop the unused `hd : IsDiscriminant d` from the two `Glue.lean` multiplicativity statements | Cosmetic; leave frozen |
| O4 | Author confirmation of ERRATA E1–E5 | Needed before the blueprint is called ground truth |
| O5 | Source papers in `papers/` for WP-I | Needed for E7 |
| O6 | GitHub mirror hygiene: stale open PRs and issues from the pre-WP numbering, old `fleet/scan-*` branches | PRs and issues closed 2026-12-01. The 19 stale branches still need deleting by the repository owner |
| O7 | Review of `proofs/q-3-0-1.md` (answer to Question 3.0.1) and of ERRATA E8–E10 (errata in [LV15b] as printed) by the author; E8–E10 then go to the authors of [LV15b] | Needed before either is cited as established. Journal: the answer was derived and audited on 2026-12-01; it is labelled "prose proof, not refereed" everywhere |
| O8 | Pin bump to Mathlib `v4.33.0` and vendoring of the lattice tree and quaternion-order files of `anthropics/fermats-last-theorem` (Apache-2.0), to formalize Theorem B and the local–global step of Theorem A | M2 was reached on 2026-12-02, so this is now open: spike on `LT.LatticeTree` alone, on a branch, before deciding |
| O9 | Docstrings of frozen declarations: one was corrected by WP-F (a false remark about `m ≥ 2w + 1`); the statement is unchanged | Accept; docstrings are not frozen, statements are |
| O10 | The cloud environment's network allowlist gained `arxiv.org` and `digital.lib.washington.edu` (approved in-session) so the thesis and [LV15b] could be read | Keep; `papers/` is still untracked |
| O11 | Duplicate helpers between WP-E and WP-F files (a second copy of `IsFundamentalDiscriminant.emod_four` in `RootCounting/IntegerRoots.lean`; three private `p = 2` lemmas of `RootCounting/Maximal.lean` vs the public `kroneckerAtPrime_two_eq_*_iff`; the odd-`p` squarefree step in `not_sq_dvd_normEval`) | **Done** in the cleanup requested in review of PR 40: one copy each, in `RootCounting/Symbol.lean` (`IsFundamentalDiscriminant.emod_four`, the `kroneckerAtPrime_two_eq_*_iff` lemmas, `IsFundamentalDiscriminant.not_sq_dvd_of_ne_two`) |
| O12 | Two frozen statements in `Glue.lean` carry hypotheses their proofs do not use (`hd`; `hf`, and fundamentality beyond `D ≡ 0, 1 mod 4`); handled with a scoped `set_option linter.unusedVariables false in` | Leave frozen (extends O3) |
| O13 | Naming of non-frozen helper lemmas: nested namespaces per table (`ExactRoots.Ramified.at_threshold`, …) and `abbrev`s `IsRamified`/`IsInert`/`IsSplit` over `kroneckerAtPrime`, as suggested in review of PR 40 | Adopted for the cleanup push; frozen statements and `cardSqrts_*` unchanged |
| O14 | Theorem F rests on three statements quoted from memory of [GK93, Prop. 5.4, (5.10)], [Gro86], [Meu07] (the closed formula for `α_ℓ(0, a₂, a₃)`, the decomposition of the lifting locus into quasi-canonical divisors, the Serre–Tate description at ordinary points). The definition of the invariants and the recursion behind the formula were checked against arXiv:1504.07330 and arXiv:1805.01666; the end result is audited | Add the three papers to `papers/` and re-read (item L2′). Until then the theorem is labelled "given the cited results" everywhere |
| O15 | Prose style of `proofs/*.md` and the blueprint, from the review of PR 40: mathematics in the proof and plumbing below it; idea before algebra; sentences; one notation (`r_d`, `R_d`, `ρ_d(p^i)` for root counts); single-letter tags kept only as aliases because Lean docstrings cite them | Adopted and recorded in `proofs/README.md` ("Style of a proof document"). `AGENTS.md` §4 is not changed here; add a pointer there if the style is to be binding |

## 10. Assignment sheet

| WP | Milestone | Size | Can start | Blocked by |
|----|-----------|------|-----------|------------|
| WP-A2 | M1 | S | ✅ done | — |
| WP-C | M1 | M | ✅ done | — |
| F1–F2 | M2 | M | ✅ done | — |
| WP-F | M2 | M | ✅ done | — |
| WP-G | M2 | M | ✅ done | — |
| WP-E | M1 | S | ✅ done | — |
| WP-H | M2 | S–M | ✅ done | — |
| WP-D | M1 | M | ✅ done | — |
| WP-I | M3 | L | transcription check when `papers/` exists | O5 (`papers/`) |
| WP-J | stretch | L | after a pin bump | — |
| WP-K | M4 | L | ready (M2 reached) | — |
| WP-L | M4 | XL | answered in prose for every `ℓ` (Theorem F); L1, L2′, L4, L5 open | O7, O8 |
| WP-M | M4 | S | counting statement ✅ (`InvertibleCount/Torus.lean`) | — |

The Lean cleanup requested in review of PR 40 is done (shared symbol lemmas in
`RootCounting/Symbol.lean`, namespaces per table — `RootTable`, `ExactRoots` —,
`IsRamified`/`IsInert`/`IsSplit`). Chapter 3 is complete. Next up: **WP-I** once the
source papers are in `papers/`; in parallel the open items L1, L2′, L5 of WP-L. **Current
(2026-12-03): WP-N**, the formalization of the answer to Question 3.0.1, which subsumes
L4. The readable rewrite of the prose, with the Lean correspondence in an appendix, comes
after it.
