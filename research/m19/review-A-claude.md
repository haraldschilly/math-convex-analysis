# Review of M19-A (commit 67bb5a2) by an independent Claude agent

**Verdict: no Lean statement in commit 67bb5a2 is false, and none is vacuous.** The definitions match the book, including signs and multipliers. The most important problem is the FINDINGS entry on Theorem 18.3, which leaves out book text that matters (finding 1). The other findings are missing generality or API, overclaims in prose, and one duplicate lemma.

## Findings

**1. FINDINGS.md:278–289 and LineSearchSQP.lean:57–63, 728–729: unfair to the book / overclaim. Fix before any note uses it.**
- **What is wrong:** The entry says the book only describes "a backtracking line search" in words, and points to Algorithm 15.2 as the version with a lower bound. The theorem's docstring says NW "state no lower bound on the backtracking factors".
- **What the book says:** NW define the term. Algorithm 3.1, "Backtracking Line Search" (Section 3.1), uses a fixed factor `ρ ∈ (0,1)`. The text after it says one must ensure `ρ ∈ [ρ_lo, ρ_hi]` with fixed `0 < ρ_lo < ρ_hi < 1`. With that definition, Theorem 18.3 is true as stated.
- **What is actually defective:** Only the rule in Algorithm 18.3, `τ_α ∈ (0, τ]`. The counterexample itself is correct.
- **Fix:**
  - Cite Algorithm 3.1 and its safeguard in both files.
  - Reword the entry as "the rule printed in Algorithm 18.3 lacks the lower bound of Section 3.1; with it, the conclusion of Theorem 18.3 fails".
  - The section "Statements that need their context" is then the right place. Change "a line search described only in words" in its introduction (FINDINGS.md:242).
  - Qualify the "open for the author" remark at ROADMAP.md:4406–4407 in the same way.

**2. MeritFunctions.lean:82 and 1169–1193: citation / overclaim, and missing generality.**
- **What is wrong:** The acceptance theorem is cited to "[NW, Sections 15.6 and 18.3], there without proof". It treats only the minimum-norm correction (15.36). The claim in Section 18.3 is about a different correction: re-solving the QP with `d_i = c_i(x+p) − ∇c_iᵀp`. For equality constraints this generally gives another step. "Left out" (lines 95–96) mentions only the inequality case.
- **Fix, minimum:** Say that the theorem is for (15.36), and list the Section 18.3 correction as left out for equality constraints too.
- **Fix, better:** Generalize. The private core uses the correction `q` only through `‖q‖ ≤ C‖p‖²` and `|c_i(x+p+q)| ≤ C‖p‖³`. State it for any `q` with `⟪∇c_i x, q⟫ = −c_i(x+p)` and `‖q‖ ≤ C‖p‖²`; the cubic bound follows. The Section 18.3 step then fits through the uniformly invertible KKT matrix, and M19-B could reuse the result.

**3. LineSearchSQP.lean:305–320, `IsSQPStep.l1Penalty_le`: missing API for M19-B.**
- **What is wrong:** Filter methods need the bound on `h` alone. It exists only as the inner `have h1`, and it needs only linearized feasibility, not the KKT conditions or multipliers. Trust-region filter steps would generally not satisfy `IsSQPStep`.
- **Fix:** Extract the following lemma. I compiled it with the existing two-line proof:
  `p ∈ feasibleSet E (fun i q ↦ c i x + ⟪c' i x, q⟫) → 0 ≤ t → t ≤ 1 → l1Infeasibility E c y ≤ (1-t) * l1Infeasibility E c x + ∑ i, |c i y - c i x - t * ⟪c' i x, p⟫|`.

**4. LineSearchSQP.lean:106–190, `IsSQPStep`: missing API for M19-C.**
- **What is wrong:** There is no bridge to `IsKKTPoint`, so `activeSet`, `LICQAt`, `criticalCone` and the second-order results do not apply directly to the subproblem.
- **Fix:** Add, for symmetric `B`, `IsSQPStep E g B cx a p l ↔ IsKKTPoint E (quadraticModel fk g B) (fun i q ↦ cx i + ⟪a i, q⟫) p l`. I compiled this; the proof is about 12 lines. `exists_isSQPStep_of_isLocalMinOn` then gets shorter.

**5. LineSearchSQP.lean:844, `exists_isLineSearchSQPRun`: missing generality.**
- **What is wrong:** `Bm : H → H →L H` depends only on the current iterate. This excludes quasi-Newton updates and the exact Hessian `∇²L(x_k, λ_k)`. It also needs a KKT point of the subproblem at every `y ∈ H`. The README and ROADMAP just say "existence of runs".
- **Fix:** Factor out the one-step existence of `α`, and allow `B` to depend on the history or on an extra state. Otherwise state the restriction in the docstring and the ROADMAP.

**6. LineSearchSQP.lean:457 and the module header: documentation.**
- **What is wrong:** The header says the file follows Sections 18.3, 18.4 and 18.7, but the runs use the model test of Section 18.7. Algorithm 18.3 tests with the directional derivative `D`, and that method is not covered.
- **Why it matters:** The proof does not transfer directly. With a violated inequality constraint, `D` can be much smaller than `−(q(0) − q(p))`. A trial step rejected by the `D` test may then pass the model test.
- **Fix:** Add this to "Not treated".

**7. LineSearchSQP.lean:645, `norm_apply_sq_le_mul_inner`: duplicate.**
- **What is wrong:** It is a special case of `norm_map_sq_le_mul_inner` (LineSearchRates.lean:150).
- **Fix:** Import that file and derive the bound from it. I compiled the derivation; it takes three lines.

**8. MeritFunctions.lean:23–24: overclaim.**
- **What is wrong:** Fletcher's function is called "a smooth exact merit function". The file proves a zero gradient at a KKT point and quadratic growth there, with a threshold for each solution. It proves neither smoothness nor `IsExactMeritFunction`.
- **Fix:** "which NW call smooth and exact; proved here: stationarity and a strict local minimum at a solution".

**9. README.md:89–90 and ROADMAP.md:4395–4399: missing hypotheses.** The common brief requires every hypothesis that matters.
- **Acceptance result:** README omits LICQ, finite dimension and model Hessians near `∇²L⋆`. ROADMAP omits LICQ and the Lipschitz constraint gradients.
- **Theorem 18.3:** README omits the compact convex region containing `x_k` and `x_k + p_k`, and `μ ≥ ‖λ_k‖∞ + ρ`. ROADMAP gives only the theorem name.

**10. FINDINGS.md:290–297, Section 15.6: fair and correctly classified; small addition.**
- **What to add:** The last claim, `‖p_k‖ = O(‖x_k − x⋆‖)` for SQP steps, also needs LICQ and Hessians near `∇²L⋆` (or uniformly invertible KKT matrices). "The usual second-order conditions" does not say this.

**11. verify/NonVacuity.lean, line search example: optional.**
- **What is wrong:** From `−2` the unit step is accepted and lands on the solution, so backtracking is never exercised.
- **Fix:** Use a scaled `B`, for example `B = 1/4`, so that a trial step is rejected.

## What I checked
- **Book text:** Sections 15.4–15.6 up to the start of the watchdog strategy, Algorithm 3.1, (18.10)–(18.11), Theorem 18.1, Section 18.3 except part of the reduced-Hessian text, Section 18.4, (18.49), and Section 18.7 up to Theorem 18.3. I looked at page images for Section 15.6, (18.49) and Theorem 18.3.
- **Definitions:** Definition 15.1, (15.25)–(15.27), (15.35), (15.36), (18.11), (18.29), (18.30), (18.49) and the test of Section 18.7 are formalized faithfully.
- **Theorem 18.3 counterexample:** Recomputed in exact arithmetic for 15 pairs `(η, τ)` and 25 steps each. All conditions hold. For `η < 1/2` the iterates also pass the `D` test of Algorithm 18.3.
- **Other examples:** The value `‖p‖⁴/4` on the sphere, the Maratos increases and the error ratio 1/2 are confirmed. So is the `sin x = 0` example. The accepted-decrease ratio tends to 1/2 in the Maratos example, so `η < 1/2` is sharp there.
- **Weaker hypotheses:** The FINDINGS entry on Theorem 18.3 (semidefinite `B_k`, redundant multiplier bound) is correct.
- **Bibliography:** Both Powell entries match Crossref and NW's reference list.
- **Axioms:** Three main theorems depend only on the standard axioms.

## What I did not check
- The errata pages, the web search and the optlib/ReasBook search mentioned in FINDINGS and ROADMAP.
- The Mathlib pull request search.
- Powell's papers.
- The proofs line by line; I relied on Lean for them.
- The full build and the verification scripts, as instructed.
