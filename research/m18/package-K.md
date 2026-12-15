# Package M18-K: limited-memory BFGS

Read `research/m18/common-brief.md` first; its rules apply. Sources: [NW, Section 7.2][NW] (book pp.
176–185: (7.16)–(7.19), Algorithm 7.4 (two-loop recursion), (7.20), Algorithm 7.5 (L-BFGS), (7.21)–(7.23)
(memoryless BFGS and its relation to Hestenes–Stiefel/Polak–Ribière), Theorem 7.4 and (7.24)–(7.29) (compact
representation)); D. C. Liu, J. Nocedal, *On the limited memory BFGS method for large scale optimization*, Math.
Program. 45 (1989) 503–528 (new key `LiuNocedal1989`). NW states **no** convergence theorem for L-BFGS; the R-linear
rate is Liu–Nocedal's. Cite the public preprint (Nocedal's home page) and its numbering: there the convergence
section is "7. Convergence analysis" but its results are labelled **Assumptions 6.1, Theorem 6.1** (rate (6.5)),
and the analysed method "Algorithm 6.1" (an internal numbering mismatch; say which numbering you use, and check it
against the journal version if accessible). Check every number before citing it.

No overlap: Mathlib has no BFGS; optlib has BFGS/L-BFGS definitions only as far as known (check
`optlib/Optlib/Algorithm/…` and say what you find); ReasBook Sun–Yuan Chapter 5 (quasi-Newton) is noted in
`QuasiNewtonUpdates.lean` and has no limited-memory result.

## Existing API (reuse, do not duplicate)
- `QuasiNewton.lean`: `bfgsUpdate`, `bfgsInvUpdate` (`(1 - ρ s⊗y) H (1 - ρ y⊗s) + ρ s⊗s`, with `rankOne`),
  `bfgsInvUpdate_apply_self` (secant), `isSymmetric_bfgsInvUpdate`, `inner_bfgsInvUpdate_apply_self_pos`,
  `inner_bfgsUpdate_apply_self_pos`, `bfgsUpdate_apply_bfgsInvUpdate_apply` (the two updates are inverse),
  `WolfeConditions.inner_sub_smul_pos` (curvature `⟪y, s⟫ > 0`), `trace_bfgsUpdate` (6.44), `det_bfgsUpdate`
  (6.45), `log_det_le_trace`, `trace_sub_log_det_bfgsUpdate_le` (ψ = trace − log det along one update, with
  `m ‖s‖² ≤ ⟪y, s⟫`, `‖y‖² ≤ M ⟪y, s⟫`), `eigenvalues_pos_of_isSymmetric`, `exists_frequently_le_of_sum_neg_log_le`,
  `bfgs_tendsto` and variants (hypothesis pattern to copy: strong convexity on the level set + cocoercivity, Wolfe
  steps, `B k (p k) = -f' (x k)`).
- `QuasiNewtonUpdates.lean`: `dfpUpdate_eq_bfgsInvUpdate`, `isInvertible_of_inner_pos`, `isSymmetric_inverse`.
- `LineSearch.lean`: `WolfeConditions.mul_inner_sq_div_le` (one Zoutendijk step), `LineSearchRates.lean`:
  `armijoCondition_sub_le_of_polyakLojasiewicz`, `le_pow_mul_of_succ_le` (linear rates from per-step decrease).
- `NonlinearCG.lean` (Fletcher–Reeves only), `ConjugateGradient.lean` for item 4.

## Content, in priority order
1. **The L-BFGS matrix.** `lbfgsInv (H₀ : E →L[ℝ] E) : List (E × E) → E →L[ℝ] E`, the composition of
   `bfgsInvUpdate` over the stored pairs, oldest first ((7.19)). Lemmas: symmetric and positive definite for
   symmetric positive definite `H₀` and `⟪y i, s i⟫ > 0` (induction with the existing lemmas); the secant equation
   for the newest pair; its inverse is the iterated `bfgsUpdate` from `H₀⁻¹` (iterate
   `bfgsUpdate_apply_bfgsInvUpdate_apply`; needed for the trace/determinant argument).
2. **The two-loop recursion** (Algorithm 7.4) as a function `lbfgsTwoLoop H₀ pairs q` defined by recursion over the
   list (first loop: `α = ρ ⟪s, q⟫`, `q ← q - α y`; then `r = H₀ q`; second loop: `β = ρ ⟪y, r⟫`, `r ← r + (α - β) s`),
   and **`lbfgsTwoLoop_eq : lbfgsTwoLoop H₀ pairs q = lbfgsInv H₀ pairs q`**. Key identity: `H⁺ q = Vᵀ H (V q) +
   ρ ⟪s, q⟫ s` with `V = 1 - ρ y⊗s`; a literal two-loop formulation with indices is optional.
3. **R-linear convergence** (Liu–Nocedal Theorem 6.1, (6.5)): `IsLBFGSRun` (or hypotheses in the style of
   `bfgs_tendsto`): `x (k+1) = x k + α k • p k`, Wolfe steps, `p k = -H_k ∇f (x k)` with `H_k = lbfgsInv (H₀ k)
   (last m̃ pairs)`, `H₀ k` symmetric with uniform bounds `a ‖z‖² ≤ ⟪H₀ k z, z⟫ ≤ b ‖z‖²`; `f` strongly convex on the
   (convex) level set, gradient cocoercive (as in `bfgs_tendsto`; weaker than Liu–Nocedal's C² with Hessian bounds,
   say so). Conclusion: `f (x k) - f x⋆ ≤ r ^ k (f (x 0) - f x⋆)` for some `r ∈ [0, 1)`, and `‖x k - x⋆‖` R-linear
   (`ConvergesRLinearly` from `ConvergenceRates.lean`). Route: at most `m̃` updates from `H₀ k⁻¹` ⇒ trace bounded
   (`trace_bfgsUpdate`) and `log det` bounded below (`det_bfgsUpdate`) ⇒ eigenvalues of `B_k` in a fixed `[c₁, c₂]`
   ⇒ `cos θ_k ≥ c₁ / c₂` ⇒ Zoutendijk step + Polyak–Łojasiewicz from strong convexity ⇒ fixed-factor decrease. Finite
   dimension is needed for trace and determinant.
4. **The scaling** (7.20) `H₀ k = (⟪s, y⟫ / ⟪y, y⟫) • 1` satisfies the bounds of item 3 (`1/M ≤ γ_k ≤ 1/m` from
   cocoercivity and strong convexity), so item 3 applies to Algorithm 7.5 as stated in NW.
5. **Memoryless BFGS** (`m̃ = 1`, `H₀ = 1`, (7.21)/(7.22)): with exact line searches (`⟪∇f (x k+1), p k⟫ = 0`) the
   direction equals the Hestenes–Stiefel direction; on a strongly convex quadratic with exact steps it reproduces CG
   (`IsCGRun`). Small, optional.
6. Low priority: the **compact representation** (Theorem 7.4, (7.24)), stated without inverses: for `B₀` symmetric
   positive definite and `⟪s i, y i⟫ > 0`, `B_k z = B₀ z - ∑ₐ cₐ wₐ` where `(c)` solves the `2k × 2k` system with the
   middle matrix of (7.24). Its nonsingularity, which NW asserts, is true (checked: take the first `t` with `u_t ≠ 0`
   in a kernel vector; the `t`-th row gives `u_t ⟪s_t, y_t⟫ = 0`); prove it if you do the item.

Left out: SR1 compact form (7.30), the unrolling formulas (7.31)–(7.33), the parts of NW 7.2 about implementation
cost, Liu–Nocedal's numerical sections.

Doubts for FINDINGS.md: the preprint/journal numbering mismatch is not a mathematical error. Liu–Nocedal's
Assumptions 6.1 are: `f` is C², the level set `D` is convex, `M₁ ‖z‖² ≤ zᵀ G(x) z ≤ M₂ ‖z‖²` on `D`; Theorem 6.1
assumes `‖B_k^(0)‖` and `‖(B_k^(0))⁻¹‖` bounded and gives `r` only as an existential constant. Our version needs no
second derivative (gradient-only hypotheses as in `bfgs_tendsto`) and can make `r` explicit in `a, b, m, M, m̃, c₁,
c₂`: if it does, it is a result "under weaker hypotheses than in the source" for FINDINGS.md.

## Non-vacuity
`verify/NonVacuity.lean`: `lbfgsTwoLoop` on concrete pairs in `EuclideanSpace ℝ (Fin 2)` with `⟪y, s⟫ > 0`
(evaluate both sides, `norm_num`); the convergence theorem applied to a strongly convex quadratic with an explicit run
(memory 1, `H₀ = γ • 1`), or the existence of a run in finite dimension if the run predicate is abstract.

File: `LimitedMemoryBFGS.lean`. Mathlib search terms: BFGS, quasi-Newton, limited memory, two-loop recursion.
Finish as in the common brief; tick item M18-K in ROADMAP.
