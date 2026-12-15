# Writing and Mathematical Prose Style Guide

These rules govern the mathematical exposition in `blueprint/src/` and `proofs/`. They combine anti-slop prose craft with post-rigorous mathematical writing so the compiled document reads as a self-contained monograph.

## 1. Standalone Monograph

1. **No references to an earlier thesis or draft.** Do not refer to "the thesis", "the original thesis", "the printed thesis", "Chapter 2/3 of the thesis", "Section 3.x", "Theorem 3.1.2*", "Corollary 3.1.3*", "Question 3.0.1", "corrected statements", "errata", or "divergence from the thesis". Refer to results using live LaTeX cross-references (`\ref{...}`) and descriptive names. Remove empty placeholder chapters reserved for future transcription.
2. **State what is, not what is absent.** Do not write negative conventions or defensive rules ("we never do", "the root count is never written $R(i)$", "there are no separate $p = 2$ displays", "this is not assumed here"). Define each object positively once and move on.
3. **Keep formalization mechanics in the appendix.** Do not mention Lean, Mathlib, declaration names (`Nat.card`, `Ideal.absNorm`, `ConductorPrimeSetup`, `epsilonEven`, `rootCountMod`, `cardSqrts`), or formalization status ("formalized", "not formalized") in the mathematical body text. Preserve all `\label{}`, `\lean{}`, `\uses{}`, and `\leanok` annotations so `gen_appendix.py` and `gen_leandecls.py` stay complete.

## 2. Notation and Mathematical Normalization

4. **Normalize conventions to remove artificial signs and offsets.**
   - **Natural parity indicator:** Define $\varepsilon(m) := m \bmod 2$ ($0$ if $m$ is even, $1$ if $m$ is odd). Use $\varepsilon$ throughout Chapter 3 without a second parity letter $\mu$.
   - **Natural conductor threshold:** State prime-power and global ideal counts against the conductor threshold $2w$ ($w = v_p(f)$) wherever the formulas simplify, introducing $v = v_p(d/4)$ only when completing the square requires it.
5. **One distinct single-letter symbol per concept.**
   - $\eta_n(c) := \#\{x \in \mathbb{Z}/n\mathbb{Z} : x^2 \equiv c \pmod n\}$ for the square-root count (replacing double-letter $\mathrm{rc}(c; n)$ and conflicting $N_s(c)$).
   - $\rho_d(N) := \#\{A \in \mathbb{Z}/N\mathbb{Z} : g_d(A) \equiv 0 \pmod N\}$ for polynomial roots.
   - $r_d(n)$ for all ideals of index $n$ and $R_d(n)$ for invertible ideals of index $n$ (never $r_d^\times(n)$).
   - $W(d) := \#\mathcal{O}_d^\times$ for the unit count (avoiding any collision with $w = v_p(f)$).
   - Do not include name-collision apology tables; choose collision-free notation instead.
6. **Introduce notation just in time and eliminate repetition.** Keep Chapter 1 concise. Avoid repeating the standing discriminant/order setup paragraph at the top of every lemma. State each illustrative counterexample once in the section where it is mathematically relevant (for instance, $\mathfrak{P}^2 = 2\mathfrak{P}$ belongs once in the index section).

## 3. Post-Rigorous Prose and Anti-Slop Craft

7. **Cut AI staging, contrasts, and filler.**
   - Eliminate "not X but Y", "rather than X, Y", and "X, not Y" contrasts unless both halves carry genuine mathematical information.
   - Eliminate throat-clearing openers and meta-signposting ("Here we...", "In this section we...", "It is worth noting that...", "Notice also that...", "Looking at the table above...", "Stepping back from...").
   - Eliminate decorative adverbs and intensifiers ("simply", "actually", "genuinely", "purely", "completely", "precisely" when decorative, "easily", "immediately" when hiding a step).
   - Eliminate dramatic one-line closers and vague declaratives ("This anomaly disappears.", "which is the structural reason...").
8. **No em-dashes in prose.** Replace every prose em-dash (`---`, `—`) with a comma, period, colon, or parentheses. Keep LaTeX en-dashes (`--`) for paired names (`Bruhat--Tits`, `Gross--Zagier`, `Lauter--Viray`, `Gross--Keating`, `Atiyah--Macdonald`, `Cayley--Hamilton`) and numeric ranges (`(1)--(3)`).
9. **Post-rigorous proof structure.**
   - Write proofs in connected 3–6 sentence paragraphs following *local goal -> mathematical mechanism -> conclusion*, reserving bullet lists for symmetric case splits or enumerated hypotheses.
   - Treat every displayed equation as a grammatical clause of its sentence, properly introduced and punctuated.
   - Minimize contradiction scope: prove directly where natural and isolate contradiction to the single clashing step.
   - Never mask a gap behind "clearly", "obviously", or "trivially"; supply the one-clause mathematical reason instead.
   - Vary sentence length and openings, and prefer active mathematical verbs (*factor, lift, complete the square, localize, contract, telescope, project, descend*).
10. **Preserve mathematical rigor and every edge case.** Keep every quantifier, hypothesis, and boundary case ($p = 2$, $m = 0$, $D = 1$, $d = -3, -4$) exact, and keep the prose synchronized with the Lean statements and numerical audit scripts.
