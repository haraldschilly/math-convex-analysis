# Review of M18-J (NewtonCG.lean, commit 0382edf)

**Verdict.** I found no wrong or vacuous statement. The two predicates model Algorithms 7.1 and 7.2 correctly. There are no major findings. The minor ones concern three things:
- The line-search part is weaker than the texts around it suggest: its convergence theorem excludes negative curvature, and there is no local rate.
- Some hypotheses can be dropped or weakened.
- Two docstrings in other files are stale.

"Verified" below means the claim compiled in my scratch file with no `sorry` and no errors; for the theorems of 1, 3, 4, 5, 6 and for `ls_indef` I also checked that only the standard axioms are used. Nothing in the repository was changed.

## Findings

**1. Minor. The line-search convergence theorem excludes the case the method is made for.** `NewtonCG.lean:773` (`tendsto_gradient_of_isNewtonCGDirection`) and `:709` (`angle`)
- `hBm : ∀ k v, m‖v‖² ≤ ⟪B k v, v⟫` makes all Hessians uniformly positive definite, so the negative-curvature exits never occur in the theorem.
- The hypotheses are needed only at `p` and `g`. The angle condition holds for every symmetric `B`, also an indefinite one, from `0 < m ≤ M`, `p = -g ∨ m‖p‖² ≤ ⟪B p, p⟫` and `⟪B g, g⟫ ≤ M‖g‖²`.
- *Proposal:* state `angle` and the convergence theorem in this form and keep the current ones as corollaries.
- *Verified:* `angle'`, and `ls_indef` for convergence. `ls_indef` assumes `f' (x k) ≠ 0` for all `k`; the existing case split on a critical iterate removes that.

**2. Minor. The texts do not say that line-search convergence needs uniformly positive definite Hessians.** `README.md:212`, `NewtonCG.lean:51`, ROADMAP item J
- README: "Newton–CG methods …, also for indefinite Hessians: … gives descent directions for every symmetric Hessian and converges with Wolfe steps". A reader will take this as convergence for indefinite Hessians.
- *Proposal:* add "for uniformly positive definite Hessians", or the weaker condition from finding 1. The theorem's own docstring is correct.

**3. Minor. There is no local rate for the line-search Newton–CG method.** `NewtonCG.lean`, after `:733`
- NW (p. 169) say that Algorithm 7.1 preserves the fast local rate if `α = 1` is used whenever it is acceptable. The file has the ingredient (`IsNewtonCGDirection.apply_add_eq_zero_or_norm_lt`) but not the conclusion, and ROADMAP does not list it under "Left out".
- *Proposal:* add the theorem: if eventually `x (k+1) = x k + p k`, `p k` is a Newton–CG direction for `H (x k)` and `0 ≤ ε k ≤ ηk k ‖f' (x k)‖` with `ηk → 0`, then convergence is Q-superlinear. Add the quadratic version too.
- *Verified:* the superlinear version, `ls_local`, about 25 lines.
- That unit steps are eventually accepted by the Wolfe or Armijo test is a separate matter. Prove it or list it as left out.

**4. Minor. Positive definiteness can be weakened to positive semidefiniteness.** `ConjugateGradient.lean:673`, `NewtonCG.lean:423`, `:733`
- `IsCGRun.norm_sub_le_of_apply_eq`: the curvature hypothesis `hA` is superfluous. For a symmetric positive semidefinite `A` with `A x⋆ = b`, all `p i` lie in the range of `A`, so `⟪A (p i), p i⟫ = 0` forces `p i = 0`. *Verified:* `curv`, `norm_sub_le'`.
- `IsSteihaugStep.apply_add_eq_zero_or_norm_lt`: `∀ v, 0 ≤ ⟪B v, v⟫` suffices, since `B pN = -g` is already assumed. This covers singular Hessians. *Verified:* `steihaug_psd`.
- `IsNewtonCGDirection.apply_add_eq_zero_or_norm_lt`: the same works if a solution of `B pN = -g` is assumed. *Verified:* `newtonCG_psd`. The current version needs neither symmetry nor a solution, so keep both or derive one from the other where possible.

**5. Minor. Theorem 7.3 is not available for the step itself.** `NewtonCG.lean:324`, `:333`
- The theorem is split into `IsCGRun.strictMonoOn_norm` (about runs) and `IsSteihaugStep.norm_le`. The link `‖z j‖ < ‖p‖` is stated nowhere, although the module docstring (Implementation notes, *Theorem 7.3*) and `FINDINGS.md` discuss exactly this inequality. A user has to unfold the definition to get it.
- *Proposal:* add a theorem for `g ≠ 0`, `ε ≤ ‖g‖`, `0 < Δ` and symmetric `B`: there are a run and an index `j` with `‖z ·‖` strictly increasing on `Iic j`, `‖z j‖ < ‖p‖` and `‖p‖ ≤ Δ`. With `z j` the last iterate *before* `p`, this strict chain holds for both exits. *Verified:* `chain`.
- Link it from `FINDINGS.md`.

**6. Nit. Superfluous sign hypotheses.**
- `:500` `tendsto_gradient_of_isSteihaugStep`: `hβ : 0 < β` is not needed (use `max β 1`). *Verified:* `glob`. The base theorem `IsTrustRegionRun.tendsto_gradient` has the same hypothesis, so this may be deliberate uniformity.
- `:613` quadratic theorem: `0 ≤ ε k` is not needed, because for `ε ≤ 0` the predicate is the same as for `ε = 0`. *Verified:* `quad`, `steihaug_eps`.
- `:583` superlinear theorem: `0 ≤ ε k` (or `0 ≤ ηk k`) is used for the residual bound in the conclusion, but the docstring does not mention it. Add "`0 ≤ ε k ≤ …`" there.

**7. Minor. Hypotheses "for all k" in the local theorems do not fit globalized methods.** `:829`, `:843`
- `hx` and `hp` are required for every `k`, but trust-region and line-search methods satisfy them only eventually. The quadratic proof at `:631`–`:644` therefore shifts indices by hand.
- *Proposal:* state both with `∀ᶠ k in atTop`, using the existing `convergesQSuperlinearly_comp_add_iff` and `convergesQQuadratically_comp_add_iff` (`ConvergenceRates.lean:650`, `:666`). The tail argument in `convergesQQuadratically_of_isSteihaugStep` then becomes one application.
- *Verified:* `quad2` (quadratic) and inside `ls_local` (superlinear).

**8. Minor. Stale docstring.** `TrustRegion.lean:111`–`114`
- "Left out: … Steihaug's conjugate gradient method (Section 4.1, Chapter 7)" is no longer true for the library. Point to `NewtonCG.lean`.
- `TrustRegionLocal.lean:365` mentions "Newton–CG and Steihaug steps" and could link the new theorems.

**9. Nit. Lines longer than 100 characters**, against AGENTS.md: `TrustRegion.lean:1341`, `:1342`; `verify/NonVacuity.lean:14380`, `:14398`, `:14439`, `:14440`, `:14479`. The docstring at `ConjugateGradient.lean:250`–`253` has an odd line break after "and with".

**10. Minor. The examples miss several exits.** `verify/NonVacuity.lean`, section `NewtonCG`. Not covered:
- the boundary exit with positive curvature (`‖z (j+1)‖ ≥ Δ`);
- negative curvature at `j ≥ 1`, for both predicates. This is the only case where the claims for indefinite `B` say something new;
- `IsNewtonCGDirection` with negative curvature at `j = 0`. The line-search example uses only `B = id`.

*Proposal:* one 2×2 indefinite example whose first curvature is positive and second is not, used for both predicates.

**11. Nit. Existence of line-search runs.** There is `exists_isTrustRegionRun_isSteihaugStep`, but no counterpart for Algorithm 7.1. It could combine `exists_isNewtonCGDirection`, `inner_neg` and `exists_strongWolfeConditions`. NW also allow Goldstein and Armijo steps, and the library has `tendsto_gradient_of_goldsteinConditions`. Add these or list them as left out.

## Checked and found correct

**Algorithm 7.2 (`IsSteihaugStep`)**
- Initial test, order of the tests (curvature, boundary, residual), and use of the first violating index all match.
- `g = 0` gives `p = 0`.
- Positive curvature with a boundary exit: the predicate allows only the root `τ ≥ 0`. A root `τ < 0` gives a model value above `m (z j)`, while the root `τ ≥ 0` is at most the exact step length and gives at most `m (z j)` (checked by hand).
- Nonpositive curvature: it allows NW's minimizer over both roots and Steihaug's `τ ≥ 0`, as the docstring says.
- The extra test `r = 0` changes nothing for `ε > 0`.

**Algorithm 7.1 (`IsNewtonCGDirection`)**
- `-g` for `j = 0` and `z j` for `j > 0` on nonpositive curvature; otherwise `z (j+1)`.
- NW have no initial residual test, and the predicate has none either. For `g = 0` the curvature is `0`, so `p = 0`.

**Statements**
- Cauchy comparison: `ε ≤ ‖g‖` is NW's own proviso (p. 172) and is needed. The constant 1/2 in (4.20) is right.
- Global trust-region theorem: it matches Theorem 4.6. `ε k ≤ ‖f' (x k)‖` holds for NW's choice of tolerance, also at a critical point.
- Local theorems: their hypotheses hold together, as the `y²/2 - cos y/2` example shows. They assume convergence to `x⋆`, and the docstrings say so.
- Theorems 7.1 and 7.2: correct and stronger than NW, with every `η̂ ∈ (η, 1)`, differentiability only at `x⋆`, and the Hessian Lipschitz only at `x⋆`.
- `sq_norm_le`: `1 ≤ M` is needed for the exit `p = -g`.

**Citations against the text**
- Checked: Algorithms 4.1, 7.1, 7.2; Theorems 4.6, 4.9, 5.2, 5.3, 7.1, 7.2, 7.3; (4.20), (5.11), (5.22), (7.3), (7.4), (7.12), (7.13); p. 172.
- "At least half the optimal decrease" is indeed cited from Yuan ([320]).
- Volume, year, title and pages of the Steihaug entry agree with the usual data; I did not query Crossref.

**FINDINGS entry on Theorem 7.3**
- It is accurate. NW's proof uses Theorem 5.2, which the book states for positive definite matrices, for a possibly indefinite `B`. The theorem still holds, and the remark on the last strict inequality is right (see finding 5 for the missing link).

**Refactoring of `ConjugateGradient.lean`**
- The old names for positive definite `A` are kept as corollaries of the `_of_pos` versions with unchanged statements, except the combined lemma `inner_r_p_and_inner_r_succ_p`, which is gone; its two halves `inner_r_p` and `inner_r_succ_p` remain.
- The README row for this file is right.

**Not checked:** the full build, `verify/Axioms.lean`, `verify/Vacuity.lean` and `verify/NonVacuity.lean`. I also did not repeat the Mathlib and ReasBook searches.
