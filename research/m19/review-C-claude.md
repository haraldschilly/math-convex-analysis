# Review of M19-C (commit d4b9fce) by an independent Claude agent

**Verdict:** no Lean statement in the commit is false or vacuous. The main theorems are suitably general formalizations of NW Theorems 18.1, 17.6, 18.4 and 18.5, the last two for inequality constraints. The findings that need action are about prose. The most important is finding 1: both the module docstring and FINDINGS.md describe the 17.6 counterexample incorrectly.

## Findings

**1. The boundary value is not the only exceptional one** (overclaim)
- **Where:** `MultiplierMethodLocal.lean:44-48` ("where `μ = μ̄` is the exceptional value"); `FINDINGS.md:326-327` ("The boundary value `μ = μ̄` matters").
- **Problem:** in the same example, the uniform bounds also fail on the open range `μ > 1`.
  - Take `μ = 1 + s²` and `λ = 5s³`. Then `L_A(y, λ; μ) = y⁴ + s²y²/2 - 5s³y` has its only minimizer at `y = s`, which is not `O(s³)`.
  - I checked this in Lean for (17.45), for all `M, δ, ε > 0`. So replacing `≥` by `>` in (17.44) does not repair the statement.
- **What is true:** the Hessian is singular only at `μ = μ̄`. If `μ̄` has the stated property of Theorem 17.5 and the second-order conditions hold, the Hessian is positive definite for every `μ > μ̄`. So Theorem 17.6 holds for every larger threshold `μ̄' > μ̄`, with constants that depend on `μ̄'`.
- **Fix:** say this in both places. Optionally add a short lemma (positive definite for all `μ > μ̄`) and strengthen the counterexample to `μ > 1`.

**2. The source of Theorem 17.6 can be checked, and it states the missing hypothesis** (citation)
- **Where:** `FINDINGS.md:327`; `MultiplierMethodLocal.lean:49, 77-78`; `docs/references.bib`.
- **Source:** Bertsekas, *Constrained Optimization and Lagrange Multiplier Methods* (Academic Press, 1982), is free on the author's MIT page and is NW's reference [18]. Proposition 2.4 (p. 108) reads "let c̄ be a positive scalar such that ∇²ₓₓL_c̄(x\*, λ\*) > 0". It then gives the same `δ, ε, M` and claims (a)–(c).
- **Consequence:** in this version of the result, the positive definite Hessian is an explicit hypothesis. NW's "chosen as in that theorem" loses it. I could not find the text of Proposition 4.2.3 in the 1999 book.
- **Fix:** cite Proposition 2.4, add a bib entry, and replace "Bertsekas' book was not consulted" by a sentence saying which book was read.

**3. The proof idea needs credit** (citation)
- **Where:** `MultiplierMethodLocal.lean:50-58` ("The proof here: …").
- **Problem:** the perturbed system in `γ = 1/μ`, its invertible Jacobian on `[0, 1/μ̄]` and the compactness argument are Bertsekas' proof (1982, pp. 108–109).
- **What differs:** he uses an implicit function theorem near a compact set. The Lean proof uses strict differentiability with a uniform bound, and gets existence by comparison with a point where `c(y₀) = (λ - λ⋆)/μ`.
- **Fix:** say so.

**4. Superlinear convergence is described without its hypotheses** (overclaim)
- **Where:** `README.md:92`; the M19-C item in `ROADMAP.md`.
- **Problem:** both omit that `x k → x⋆` is assumed and that `B k (x (k+1) - x k) → 0` is required. The second is an extra hypothesis compared with NW Theorem 18.5. The common brief asks for such hypotheses in the ROADMAP item. The theorem's docstring lists both but does not mark the second as additional.
- **Fix:** add "for convergent iterates with `B k p k → 0`, e.g. bounded `B k`". In the docstring, say it is used to obtain `λ k → λ⋆`. A variant that assumes `λ k → λ⋆` instead would be a useful alternative.

**5. The theorem for approximate Hessians says less than the text** (missing API / overclaim)
- **Where:** `IsKKTPoint.exists_forall_eventually_isNondegenerateSQPStep`, line 507; `README.md:92`; ROADMAP ("also for any Hessian near `∇²ₓₓL⋆`").
- **Problem:** the theorem gives a unique nondegenerate KKT point. "Strict local solution" and "only local solution in `U`" are proved only for the exact Hessian, and they need `B` symmetric.
- **Fix:** add a corollary for symmetric `B`, from `IsNondegenerateSQPStep.eventually_lt` and `exists_isSQPStep_of_isLocalMinOn`, and derive the exact-Hessian theorem from it. Otherwise restrict the prose.

**6. The role of `δ` in the quadratic theorem** (documentation / API)
- **Where:** `IsKKTPoint.sqp_quadratic_of_strictComplementarity`, line 774.
- **Correct as it stands:** existence of runs is proved, every run with steps at most `δ` is covered, and `δ` is explicit in the docstring.
- **Suggested additions:**
  - `δ` comes from an existence proof, so a user cannot check it. Taking the KKT point of (18.11) nearest to `0` satisfies the bound automatically near the solution. This deserves a remark or a corollary.
  - "Cannot be dropped" cites an example about one subproblem, not a run. The claim is true: from `(0, (1, 0))` the step `p = 1` leads to `(1, (0, 3))`, where `p = 0` is a KKT step, so that run stays at `1`. Add this sentence.

**7. No bridge to `ConvergesQQuadratically`** (missing API)
- `DESIGN.md` says theorems with explicit constants are bridged to the rate predicates. This one is not. Add a one-line corollary in `ConvergenceRateBridges.lean`.

**8. Docstring and statement differ in the first example** (documentation)
- **Where:** `exists_sqpRun_activeSet_eq_empty`, line 1096.
- **Problem:** the docstring says the run starts at `x 0 = 1`, but the statement does not record it. The statement also does not say `x k ≠ 0`, although this follows from the empty active sets.
- **Fix:** add `x 0 = 1` to the conclusion, or drop it from the docstring.

**9. Line too long** (documentation)
- `SQP.lean:136` has 121 characters; the limit is 100. Rewrap the "Left out" item.

**10. Stale text in ROADMAP** (documentation)
- The M17 items still list Theorems 17.6 and 18.1 under "Left out", with "now in M19-C" inserted. The M19-A item says the second-order correction for inequality constraints waits for package C, and package C also leaves it out. Name a later package or mark it open.

**11. Duplication** (simplification)
- `tendsto_kktMatrix` (`ActiveSetIdentification.lean:254`) repeats the core of `exists_eventually_norm_le_kktMatrix` (`MeritFunctions.lean:895-918`). Move it to `SQP.lean` and shorten the latter.
- The conversion from `HasGradientAt g v x` to `HasFDerivAt g (innerSL ℝ v) x` is proved inline several times in the two new files, and also in `SQP.lean`, `MeritFunctions.lean` and `NonlinearProgramming.lean`. One public lemma would replace them.
- `isBigO_sub_sub_apply_sub` is a general Taylor estimate and would fit better in a calculus file.

## Statement checks

- **Theorem 18.1:** the order "`∃ U, ∀ V, ∀ᶠ (x, λ), ∃ (p, l)`" is right. `U` is fixed before `V`, so uniqueness in `U` and convergence to `(0, λ⋆)` both follow. Omitting "local solution" is justified, because the second-order conditions imply it.
- **Theorem 17.6:** `δ, ε, M` do not depend on `λ` or `μ`. The result is slightly stronger than NW: the minimizer is interior and is the only stationary point in the open ball.
- **Method of multipliers:** the rates are correct: Q-linear for `λ k`, R-linear for `x k`, superlinear if `μ k → ∞`. Exact minimization over a fixed closed ball is essential to the statement, and it is disclosed in the module docstring, README and ROADMAP.
- **Hidden hypotheses:** I found none in the structures. `IsNondegenerateSQPStep` appears as a hypothesis only in general lemmas; the main theorems derive it.
- **Smoothness of inactive constraints:** it is needed for the exact Hessian, since their multipliers may be nonzero at the start. NW assume at least as much.
- **FINDINGS entry:** I recomputed the example by hand and it is correct. In the extracted text, `μ̄` occurs only in the statements of Theorems 17.5 and 17.6 and in (17.44), and nothing else fixes its choice. "Statements that need their context" is the right and fair category, once findings 1 and 2 are included.

## What I checked and did not check

- **Checked against NW (extracted text):** Theorems 17.5, 17.6, 18.1, 18.4 and 18.5, Assumptions 18.2, Framework 17.3, the surrounding text, and references [18], [19] and [267]. The formulas were readable, so I rendered no NW pages.
- **Checked elsewhere:** Bertsekas 1982, pp. 108–109, as page images; Robinson 1974 bibliographic data at Crossref.
- **Lean:** one scratch file with the test of finding 1. It also showed that `IsKKTPoint.exists_forall_methodOfMultipliers` and `IsKKTPoint.sqp_quadratic_of_strictComplementarity` use only the three standard axioms.
- **Not checked:** Robinson's paper, Bertsekas' 1999 book, the two errata lists, the Mathlib, optlib and ReasBook searches, and the build and verification scripts, which I took as passing. I read the proofs for their structure, not line by line.

I changed nothing in the repository.

Sources: [Bertsekas 1982 (PDF)](https://web.mit.edu/dimitrib/www/Constrained-Opt.pdf), [Bertsekas, NLP slides 2005](https://www.mit.edu/~dimitrib/NLP_Slides_2005.pdf) (they do not state the proposition in the part I read), [Robinson 1974](https://doi.org/10.1007/BF01585500)
