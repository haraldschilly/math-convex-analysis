# Review of M18-J: Inexact Newton Methods, Newton–CG and CG–Steihaug

Reviewed commit `0382edfd` (`M18-J: inexact Newton methods, Newton-CG and CG-Steihaug (Nocedal-Wright, Section 7.1)`), covering [ConvexAnalysis/NewtonCG.lean], the commit diffs in [ConvexAnalysis/ConjugateGradient.lean] and [ConvexAnalysis/TrustRegion.lean], section `NewtonCG` of [verify/NonVacuity.lean], and the updates to [FINDINGS.md], [ROADMAP.md], [README.md], [docs/references.bib], and [ConvexAnalysis.lean].

Overall, the mathematical core is very clean: both definitions faithfully capture Algorithms 7.1 and 7.2, the refactoring of `ConjugateGradient.lean` to `*_of_pos` avoids duplication cleanly, the proofs are sound, and no theorem is false or vacuous. There is one major documentation/completeness issue around Theorem 7.3 (`FINDINGS.md` and `NewtonCG.lean`), one superfluous hypothesis issue in the local Steihaug theorems, and a few API/docstring/style items.

---

## Numbered Findings (in question order)

### 1. Definitions (`IsSteihaugStep`, `IsNewtonCGDirection`)

No bugs or missing cases found in either definition (details in the "Checked and found correct" section below).

### 2. Main theorems and hypotheses

1. **`FINDINGS.md:295-296`, `ConvexAnalysis/NewtonCG.lean:71-73`, `ConvexAnalysis/NewtonCG.lean:324-339`** — **major** — *NW Theorem 7.3 is missing the final strict inequality `‖z j‖ < ‖p‖` on `IsSteihaugStep`, and the explanation in `FINDINGS.md` and the module docstring misreads the residual-exit indexing.*
   - Both [FINDINGS.md] (*"The last strict inequality `‖z_j‖ < ‖p_k‖` of the chain is meant for an exit at the boundary: at the exit through the residual test `p_k` is itself the last iterate."*) and [ConvexAnalysis/NewtonCG.lean] claim `‖z_j‖ < ‖p_k‖` only holds on boundary exit.
   - In NW Algorithm 7.2, when the loop exits at iteration `j` via the residual test (`‖r_{j+1}‖ < ε_k`), it returns `p_k = z_{j+1}` while `z_j` is the *previous* iterate. Since `r_j ≠ 0` and `⟪B d_j, d_j⟫ > 0`, `‖z_j‖ < ‖z_{j+1}‖ = ‖p_k‖ < Δ_k` **still holds**! That is why NW Theorem 7.3 writes `0 = ‖z_0‖ < … < ‖z_j‖ < ‖p_k‖ ≤ Δ_k` (with `≤ Δ_k`, not `= Δ_k`).
   - On boundary exit at iteration `j` (for `Δ > 0`), `‖z_j‖ < Δ = ‖p_k‖` also holds (for `j = 0`, `‖z_0‖ = 0 < Δ`; for `j = i + 1`, `‖z_{i+1}‖ < Δ` from the loop invariant).
   - The **actual** case where NW Theorem 7.3's strict chain fails is the **pre-loop exit** `‖r_0‖ < ε_k` (or `g = 0`), where Algorithm 7.2 immediately returns `p_k = z_0 = 0`, so `0 = ‖z_0‖ = ‖p_k‖` (and there is no strict inequality `‖z_0‖ < ‖p_k‖`).
   - Meanwhile, the library currently splits Theorem 7.3 into `IsCGRun.strictMonoOn_norm` (`0 = ‖z 0‖ < … < ‖z j‖`) and `IsSteihaugStep.norm_le` (`‖p‖ ≤ Δ`), never stating the `‖z j‖ < ‖p‖` step on `IsSteihaugStep`.
   - **Proposal:**
     1. Add a theorem on `IsSteihaugStep` (e.g., `IsSteihaugStep.exists_strictMonoOn_norm`): for `h : IsSteihaugStep B g Δ ε p`, `hΔ : 0 < Δ`, `hB : IsSymmetric`, `hg : g ≠ 0`, `hε : ε ≤ ‖g‖`, there exist `z r d j` witnessing the CG run with `z 0 = 0`, `StrictMonoOn (fun i ↦ ‖z i‖) (Iic j)`, `‖z j‖ < ‖p‖`, and `‖p‖ ≤ Δ`.
     2. Update [FINDINGS.md] and [ConvexAnalysis/NewtonCG.lean] to state accurately that `‖z_j‖ < ‖p_k‖ ≤ Δ_k` holds for both boundary and residual-test exits once the loop is entered (with `p_k = z_{j+1}` at the residual test), and fails only on the initial pre-loop exit `‖r_0‖ < ε_k` where `p_k = z_0 = 0`. (The first part of the `FINDINGS.md` note—about NW's proof invoking Theorem 5.2 despite possibly indefinite `B`—is accurate and should stay.)

2. **`ConvexAnalysis/NewtonCG.lean:536, 590, 621`** — **minor** — *Superfluous hypothesis `0 ≤ ε k` in `convergesQSuperlinearly_of_isSteihaugStep` and `convergesQQuadratically_of_isSteihaugStep` (also omitted from their docstrings).*
   - Both [convergesQSuperlinearly_of_isSteihaugStep] (`hε : ∀ᶠ k in atTop, 0 ≤ ε k ∧ ε k ≤ ηk k * ‖f' (x k)‖`) and [convergesQQuadratically_of_isSteihaugStep] (`hε : ∀ᶠ k in atTop, 0 ≤ ε k ∧ ε k ≤ C * ‖f' (x k)‖ ^ 2`) require `0 ≤ ε k`.
   - Neither docstring ([lines 576–582], [lines 609–612]) mentions `0 ≤ ε k`, and `IsSteihaugStep` + `tendsto_gradient_of_isSteihaugStep` intentionally allow arbitrary `ε k ≤ 0` (including `ε k < 0` for exact CG).
   - Inspecting [eventually_steihaug], `h5.1` (`0 ≤ ε k`) is used solely to deduce `0 ≤ ηk k * ‖f' (x k)‖` in the branch `B k (p k) + f' (x k) = 0`.
   - **Proposal:**
     - In `convergesQQuadratically_of_isSteihaugStep`, drop `0 ≤ ε k` completely: take `hε : ∀ᶠ k in atTop, ε k ≤ C * ‖f' (x k)‖ ^ 2` and internally use `ηk k := max C 0 * ‖f' (x k)‖` (which is nonnegative and tends to `0`).
     - In `convergesQSuperlinearly_of_isSteihaugStep`, replace `0 ≤ ε k ∧ ε k ≤ ηk k * ‖f' (x k)‖` with `(hηk0 : ∀ᶠ k in atTop, 0 ≤ ηk k)` and `(hε : ∀ᶠ k in atTop, ε k ≤ ηk k * ‖f' (x k)‖)` (which is what the conclusion `‖H (x k) (p k) + f' (x k)‖ ≤ ηk k * ‖f' (x k)‖` actually needs, allows any `ε k ≤ 0`, and also removes the `max (ηk k) 0` workaround on lines 596–601), and mention `0 ≤ ηk k` in the docstring.

3. **`ConvexAnalysis/NewtonCG.lean:343-345, 413-416`** — **nit** — *`hε : ε ≤ ‖g‖` in `IsSteihaugStep.quadraticModel_le_cauchyPoint` and `IsSteihaugStep.decrease` is unused when `g = 0`.*
   - When `g = 0`, `p = 0` and `cauchyPoint 0 B Δ = 0`, so both inequalities hold for any `ε` (even `ε > 0`), whereas `ε ≤ ‖g‖` forces `ε ≤ 0` at `g = 0`. However, for NW's tolerance `ε k = η k * ‖f' (x k)‖` with `η k ≤ 1`, `ε k ≤ ‖f' (x k)‖` holds automatically at `g = 0`, and `ε ≤ ‖g‖` is more ergonomic than `g ≠ 0 → ε ≤ ‖g‖`. Keeping `ε ≤ ‖g‖` is fine; consider noting this or only weakening if a caller uses a fixed `ε > 0` at `g = 0`.

### 3. Docstrings, citations, README / ROADMAP / FINDINGS

4. **`ConvexAnalysis/NewtonCG.lean:731-734`** — **nit** — *Docstring of `IsNewtonCGDirection.apply_add_eq_zero_or_norm_lt` says "symmetric positive definite `B`", but symmetry is not assumed.*
   - The theorem [IsNewtonCGDirection.apply_add_eq_zero_or_norm_lt] only takes `hB0 : ∀ v ≠ 0, 0 < ⟪B v, v⟫_ℝ` (no `IsSymmetric`), because `IsCGRun.p_ne_zero` does not need symmetry.
   - **Proposal:** Remove "symmetric" from the docstring (and optionally mirror `IsSteihaugStep.apply_add_eq_zero_or_norm_lt`'s docstring by noting `‖B p + g‖ < ε` for `ε > 0` and `B p + g = 0` for `ε ≤ 0`).

5. **`ConvexAnalysis/TrustRegion.lean:1341-1342`** — **nit** — *Two docstring lines exceed the 100-character limit.*
   - [ConvexAnalysis/TrustRegion.lean] has lengths 102 and 105 (`AGENTS.md`: "Lines are at most 100 characters.").
   - **Proposal:** Wrap lines 1341–1342 to ≤ 100 characters.

6. **`ConvexAnalysis/NewtonCG.lean:96-100`** — **nit** — *Minor reference formatting inconsistencies.*
   - Line 100 abbreviates the title of `[SunYuan2006]` as `*Optimization Theory and Methods*` instead of `*Optimization Theory and Methods: Nonlinear Programming*` (used in `docs/references.bib:1527` and `ConjugateGradient.lean:118`).
   - Lines 96–97 place the journal/year inside the `[…][Steihaug1983]` link while lines 98–99 place them outside `[…][DemboEisenstatSteihaug1982]`.
   - **Proposal:** Align the title and link style with the rest of the library.

### 4. API completeness and duplicates

7. **`ConvexAnalysis/NewtonCG.lean:650-800`** — **minor** — *Missing local convergence bridge for the line search Newton–CG method (Algorithm 7.1).*
   - The file gives global + local superlinear + local quadratic convergence for trust-region Newton–CG (Algorithm 7.2), global convergence for line search Newton–CG (Algorithm 7.1), and abstract Theorems 7.1–7.2 for unit-step inexact Newton, **but does not bridge `IsNewtonCGDirection` to local convergence of Algorithm 7.1**.
   - In particular, near a minimizer `x⋆` with coercive `H x⋆`, `B k = H (x k)`, and `IsNewtonCGDirection (B k) (f' (x k)) (ε k) (p k)` with `ε k ≤ ηk k * ‖f' (x k)‖`, `ηk k → 0`:
     - `B k` is eventually positive definite, so `IsNewtonCGDirection.apply_add_eq_zero_or_norm_lt` gives `‖H (x k) (p k) + f' (x k)‖ ≤ ηk k * ‖f' (x k)‖`;
     - this yields NW's condition (3.35) (`(fun k ↦ f' (x k) + H xs (p k)) =o[atTop] p`), so the unit step `α = 1` eventually satisfies the (strong) Wolfe conditions via `eventually_strongWolfeConditions_one` in `NewtonLineSearch.lean` (for `c₁ < 1/2`), and a run taking unit steps converges Q-superlinearly (and Q-quadratically for `ε k ≤ C * ‖f' (x k)‖ ^ 2`) via Theorems 7.1–7.2.
   - **Proposal:** Add two short theorems (or one unit-step acceptance theorem plus superlinear/quadratic corollaries) bridging `IsNewtonCGDirection` to `eventually_strongWolfeConditions_one` (from `NewtonLineSearch.lean`) and `inexactNewton_gradient_convergesQSuperlinearly` / `inexactNewton_gradient_convergesQQuadratically`.

8. **`ConvexAnalysis/NewtonCG.lean:494-511`** — **minor** — *Missing `η = 0` global convergence theorem (`frequently_norm_lt_of_isSteihaugStep`, NW Theorem 4.5).*
   - `TrustRegion.lean` provides both `IsTrustRegionRun.frequently_norm_lt` (`0 ≤ η < 1/4`, NW Theorem 4.5) and `IsTrustRegionRun.tendsto_gradient` (`0 < η < 1/4`, NW Theorem 4.6), since `η = 0` is standard in practice. `NewtonCG.lean` only provides `tendsto_gradient_of_isSteihaugStep` (`0 < η < 1/4`).
   - **Proposal:** Add the 4-line wrapper `IsTrustRegionRun.frequently_norm_lt_of_isSteihaugStep` for `0 ≤ η < 1/4`.

9. **`ConvexAnalysis/NewtonCG.lean:530-639`** — **nit** — *Local Steihaug theorems could be stated on `IsLocalTrustRegionRun` as in `TrustRegionLocal.lean`.*
   - `eventually_steihaug` only uses `h.radius_pos k`, which `IsLocalTrustRegionRun` already supplies (`∀ᶠ k, 0 < Δ k`). `TrustRegionLocal.lean` proves its main local theorems on `IsLocalTrustRegionRun` and derives the `IsTrustRegionRun` versions as corollaries (`DESIGN.md` section 5).
   - **Proposal:** Optional—generalize `eventually_steihaug` and `convergesQSuperlinearly_of_isSteihaugStep` / `convergesQQuadratically_of_isSteihaugStep` to `IsLocalTrustRegionRun`, with `IsTrustRegionRun` wrappers.

10. **`ConvexAnalysis/NewtonCG.lean:343, 658`** — **nit** — *Small API conveniences users might look for.*
    - `IsSteihaugStep.quadraticModel_le_zero`: `quadraticModel c g B p ≤ quadraticModel c g B 0` holds unconditionally (without `ε ≤ ‖g‖`, since `p = 0` gives equality).
    - `IsNewtonCGDirection.unique`: for fixed `B, g, ε`, `IsNewtonCGDirection B g ε p₁ → IsNewtonCGDirection B g ε p₂ → p₁ = p₂` (by `IsCGRun.eq_cgState` and uniqueness of the first stopping index).

### 5. Proof simplifications

11. **`ConvexAnalysis/NewtonCG.lean:596-601`** — **nit** — *Removing the `max (ηk k) 0` adapter once Finding 2 is applied.*
    - If `convergesQSuperlinearly_of_isSteihaugStep` takes `hηk0 : ∀ᶠ k in atTop, 0 ≤ ηk k` in place of `0 ≤ ε k`, then lines 596–601 (`hη0`, `hηm`, and the `.mono` with `le_max_left`) collapse to passing `hηk0`, `hηk`, `hres` directly to `forall_eventually_norm_sub_le_of_norm_apply_add_le`.

12. **`ConvexAnalysis/NewtonCG.lean:214-228`** — **nit** — *Minor simplification in `IsCGRun.sq_norm_le_mul`.*
    - Instead of deducing `hM : 0 < M` and rewriting with `div_le_div_iff₀` and `div_le_iff₀'`, multiplying `h1 : ⟪g, z k⟫ ≤ -(‖g‖ ^ 4 / ⟪B g, g⟫)` by `⟪B g, g⟫ > 0` gives `‖g‖ ^ 4 ≤ ⟪B g, g⟫ * (-⟪g, z k⟫) ≤ M * ‖g‖ ^ 2 * (-⟪g, z k⟫)` (since `0 ≤ -⟪g, z k⟫`), then cancelling `‖g‖ ^ 2 > 0` yields `‖g‖ ^ 2 ≤ M * -⟪g, z k⟫` directly.

---

## Explicitly Checked and Found Correct

1. **Definitions ([ConvexAnalysis/NewtonCG.lean], [L658-L662]):**
   - `IsSteihaugStep`:
     - Pre-loop exit (`g = 0 ∨ ‖g‖ < ε`, `p = 0`) and loop entry (`g ≠ 0 ∧ ε ≤ ‖g‖`) are mutually exclusive and exhaustive, and agree exactly with NW Algorithm 7.2's `‖r_0‖ < ε_k` for `ε > 0` (including the boundary `‖g‖ = ε`, where both enter the loop), while cleanly allowing `ε ≤ 0` (exact CG via `r = 0`).
     - Loop continuation (`0 < ⟪B d_i, d_i⟫ ∧ ‖z_{i+1}‖ < Δ ∧ r_{i+1} ≠ 0 ∧ ε ≤ ‖r_{i+1}‖`) and the two exits (`⟪B d_j, d_j⟫ ≤ 0 ∨ Δ ≤ ‖z_{j+1}‖` vs. `0 < ⟪B d_j, d_j⟫ ∧ ‖z_{j+1}‖ < Δ ∧ (r_{j+1} = 0 ∨ ‖r_{j+1}‖ < ε)`) are mutually exclusive and exhaustive.
     - Boundary condition (`‖p‖ = Δ`, `p = z_j + τ d_j`, and `m(p) ≤ m(z_j + σ d_j)` for `σ ≥ 0`, `‖z_j + σ d_j‖ = Δ`):
       - When `⟪B d_j, d_j⟫ > 0` and `Δ ≤ ‖z_{j+1}‖` (for symmetric `B` and `Δ > 0`), since `⟪z_j, d_j⟫ ≥ 0` implies `τ_+ + τ_- ≤ 0`, we have `τ_-² ≥ τ_+²` and `-τ_- ‖r_j‖² > 0 > -τ_+ ‖r_j‖²`, so `m(z_j + τ_- d_j) > m(z_j + τ_+ d_j)` strictly; thus the condition forces the unique positive root `τ_+ > 0` (matching both NW and Steihaug).
       - At `j = 0` with `⟪B g, g⟫ ≤ 0`, `z_0 = 0` gives `τ_- = -τ_+` so `τ_+ > 0` is again uniquely forced.
       - At `j > 0` with `⟪B d_j, d_j⟫ < 0`, both NW's global boundary minimizer (`τ_-` when strictly better) and Steihaug's `τ_+ ≥ 0` satisfy the predicate, matching the docstring explanation.
   - `IsNewtonCGDirection`:
     - Correctly has no pre-loop `‖g‖ < ε` exit, matching NW Algorithm 7.1.
     - For `g = 0`, `r_0 = 0`, `d_0 = 0`, `⟪B d_0, d_0⟫ = 0 ≤ 0`, forcing `j = 0` and `p = -0 = 0`.
     - Negative/zero curvature at `j = 0` returns `p = -g`; at `j > 0` returns `p = z_j`; residual exit returns `p = z_{j+1}`. All cases match NW Algorithm 7.1 (and cleanly handle `ε ≤ 0` via `r = 0`).

2. **Changes in [ConvexAnalysis/ConjugateGradient.lean]:**
   - Generalizing `inner_conjugateDirection_eq_zero`, `inner_r_p`, `x_succ_eq`, `p_ne_zero`, `map_p_eq`, `inner_map_p_p`, `inner_r_p_of_lt`, `inner_r_r_of_lt` to `*_of_pos` (assuming `0 < ⟪A (p i), p i⟫` only for the prior nonzero directions) and delegating the positive-definite theorems to them avoids all code duplication and is mathematically sound.
   - `inner_r_zero_p_of_pos`, `apply_add_smul_of_pos`, `apply_x_succ_of_pos`, `inner_p_p_nonneg_of_pos`, `inner_sub_p_nonneg_of_pos`, `norm_sub_lt_of_pos`, `inner_r_sub_eq_zero_of_pos`, and `norm_sub_le_of_apply_eq`: checked every induction and algebra step; `norm_sub_le_of_apply_eq` is a particularly clean dimension-free proof using only positive semidefiniteness of `A` and `0 < ⟪A (p i), p i⟫` for `i < k`.

3. **Changes in [ConvexAnalysis/TrustRegion.lean]:**
   - `exists_isTrustRegionRun` ([lines 1344–1364]) is placed in the right file for reuse across all trust-region step rules, matches `IsTrustRegionRun`'s fields exactly, and uses `hrun.radius_pos k` cleanly.

4. **Main theorems in [ConvexAnalysis/NewtonCG.lean]:**
   - `IsSteihaugStep.quadraticModel_le_cauchyPoint` and `IsSteihaugStep.decrease`: all three cases (`j = 0` boundary, `j > 0` boundary with `⟪B d_j, d_j⟫ ≤ 0` and `> 0`, residual exit) are mathematically airtight; in particular, `σ ≤ α` from `strictMonoOn_norm_add_smul` cleanly handles the positive-curvature boundary case.
   - `IsSteihaugStep.apply_add_eq_zero_or_norm_lt`: sound (using `norm_sub_le_of_apply_eq` to rule out boundary exit when `‖pN‖ < Δ`).
   - `exists_isSteihaugStep`, `exists_isTrustRegionRun_isSteihaugStep`, `exists_isNewtonCGDirection`: sound in finite dimension via `exists_inner_nonpos_or_r_eq_zero` (linear independence of mutually orthogonal nonzero residuals).
   - `IsTrustRegionRun.tendsto_gradient_of_isSteihaugStep`: sound, properly invokes `IsTrustRegionRun.tendsto_gradient` with `c₁ = 1/2`, `γ = 1`.
   - `IsNewtonCGDirection.sq_norm_le`, `inner_neg`, `angle` (with the sharp `√(m / M)` cosine bound via `⟪B z_k, z_k⟫ = -⟪g, z_k⟫`), and `tendsto_gradient_of_isNewtonCGDirection` (including the stationary-point branch `∃ K, f' (x K) = 0`, where `p K = 0` keeps the iterate fixed and satisfies `WolfeConditions`): all sound.
   - `inexactNewton_gradient_tendsto`, `inexactNewton_gradient_convergesQSuperlinearly`, `inexactNewton_gradient_convergesQQuadratically`: faithful specializations of `NonlinearEquations.lean` and `ConvergenceRateBridges.lean` to NW Theorems 7.1 and 7.2 (with strictly weaker differentiability/Lipschitz hypotheses than NW).

5. **Non-vacuity and metadata:**
   - [verify/NonVacuity.lean] exercises: 2D residual-test Steihaug step, 1D negative-curvature Steihaug step, a full nonquadratic trust-region Newton–CG run (`y² / 2 - cos y / 2`) chaining existence + global convergence + local quadratic convergence, and a line search Newton–CG run with Wolfe steps. All four examples are concrete and non-trivial.
   - [ConvexAnalysis.lean] imports `ConvexAnalysis.NewtonCG`.
   - [docs/references.bib] has accurate bibliographic data and DOI for `Steihaug1983`; all other citation keys (`NW`, `DemboEisenstatSteihaug1982`, `SunYuan2006`) exist.
   - [README.md], [L212] and [ROADMAP.md] accurately summarize what was implemented and left out.
   - Every public declaration in the new/changed code has a docstring; all lines in `NewtonCG.lean` and `ConjugateGradient.lean` are ≤ 100 characters; no duplicates of Mathlib or other `ConvexAnalysis/` lemmas were found.

---

## Uncertainties

- **Exact book equation/page numbers in Nocedal–Wright (2nd ed., 2006):** I did not have the physical PDF/book text available to verify exact minor equation/page numbers—specifically `(7.12)` for `⟪r_k, z_k⟫ = 0`, `(7.13)` for preconditioning, and `p. 172` for the Cauchy-point comparison of CG–Steihaug. The main numbered items (Algorithms 4.1, 5.2, 7.1, 7.2; Theorems 4.5, 4.6, 4.9, 5.2, 5.3, 7.1, 7.2, 7.3; equations (4.20), (5.11), (5.16), (5.19), (5.22), (5.24), (7.3), (7.4)) match the 2nd edition.
- **Lean elaboration / linters:** Per the read-only instructions, Lean was not executed, so typechecking, `--wfail`, `docBlame`, and `verify/Axioms.lean` were not independently re-run.
