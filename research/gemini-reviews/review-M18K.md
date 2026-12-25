# Review of `M18-K: limited-memory BFGS` (`0475389`)

## Overall Assessment

No mathematical errors, false statements, or vacuous theorems were found. The core definitions (`lbfgsInv`, `lbfgsTwoLoop`, `lbfgsPairs`, `IsLBFGSRun`, `bfgsMiddleMatrix`) accurately model Nocedal–Wright Section 7.2 and Liu–Nocedal (1989), the direct quadratic-form proof of uniform bounds for L-BFGS matrices (`le_inner_bfgsInvUpdate`, `sq_norm_sub_smul_le`, `inner_bfgsInvUpdate_le`, `lbfgsInv_bounds`) is clean and genuinely dimension-free, and the inverse-free inductive proof of the compact representation (`bfgs_apply_eq_sub_sum`, `det_bfgsMiddleMatrix_ne_zero`, `bfgs_apply_eq_compact`) is very well engineered.

The findings below concern two duplications of existing library results, a few slightly too strong or superfluous hypotheses, precision of the `FINDINGS.md` and docstring comparisons with Liu–Nocedal, some API gaps relative to `QuasiNewton.lean` and recent algorithm files, and minor proof simplifications.

---

## Findings

Ordered by the five review questions (1. definitions, 2. statements/hypotheses, 3. docstrings/citations/claims, 4. API/duplicates, 5. proof simplifications).

1. **`ConvexAnalysis/LimitedMemoryBFGS.lean:793-794`** — **minor** (Definitions / Hypotheses: scaling (7.20) at zero gradients)  
   In `IsLBFGSRun.convergesRLinearly_of_scaling`, the scaling hypothesis
   ```lean
   (hH : ∀ k, H₀ (k + 1) = (⟪x (k + 1) - x k, f' (x (k + 1)) - f' (x k)⟫_ℝ /
     ⟪f' (x (k + 1)) - f' (x k), f' (x (k + 1)) - f' (x k)⟫_ℝ) • 1)
   ```
   is required unconditionally for every `k`. Once a critical point is reached (`f' (x k) = 0`), this forces `H₀ (k + 1) = 0` via Lean's `0 / 0 = 0`, so an implementation that guards against `y_k = 0` (for example by keeping `H₀ (k + 1) = 1` or `γ₀ • 1` when `f' (x (k + 1)) = 0` or `y_k = 0`) does not satisfy `hH`. In the proof (`ConvexAnalysis/LimitedMemoryBFGS.lean:823-824`), `hH` is only invoked inside `apply_le_and_bounds` where `f' (x (k + 1)) ≠ 0` (and `x (k + 1) ≠ x k`) is already available.  
   **Proposal:** Guard `hH` with `f' (x (k + 1)) ≠ 0 →` (or `f' (x (k + 1)) - f' (x k) ≠ 0 →`). Both literal (7.20) and guarded implementations then satisfy the theorem with essentially no change to the proof.

2. **`ConvexAnalysis/LimitedMemoryBFGS.lean:332, 531, 590`** — **minor** (Superfluous hypothesis `hb`)  
   In `lbfgsInv_bounds` (line 332), `IsLBFGSRun.bounds` (line 531), and `IsLBFGSRun.apply_le_and_bounds` (line 590), the hypothesis `hb : 0 ≤ b` (resp. `hb : 0 < b`) is superfluous:
   - In `lbfgsInv_bounds` and `IsLBFGSRun.bounds`, if `z = 0` the conclusion is `0 ≤ 0 ∧ 0 ≤ 0` regardless of `b`; if `z ≠ 0`, `hHa z` and `hHb z` with `ha : 0 < a` imply `0 < a ≤ b`, hence `0 ≤ b`.
   - In `IsLBFGSRun.apply_le_and_bounds`, `hb` is only passed as `hb.le` to `h.bounds` inside `hdesc` (line 607), where `hg : f' (x k) ≠ 0` and `hbd (f' (x k))` already yield `0 < a ≤ b`.
   (By contrast, `hb` *is* genuinely needed in `inner_bfgsInvUpdate_le`, `WolfeConditions.sub_le_mul_of_inner_bounds`, `IsLBFGSRun.sub_le_pow_mul`, and `IsLBFGSRun.convergesRLinearly`, because of the trivial space `E = {0}` or the `f' (x k) = 0` case.)  
   **Proposal:** Drop `hb` from `lbfgsInv_bounds` (handling `z = 0` first and deriving `0 ≤ b` from `hHa z`, `hHb z` for `z ≠ 0`), and propagate that removal to `IsLBFGSRun.bounds` and `IsLBFGSRun.apply_le_and_bounds`.

3. **`ConvexAnalysis/LimitedMemoryBFGS.lean:646-694`** — **minor** (Overly strong hypothesis and duplicated proof in `exists_isMinOn_of_strongConvexOn_setOf_le`)  
   `exists_isMinOn_of_strongConvexOn_setOf_le` assumes `hf' : ∀ y, HasGradientAt f (f' y) y` everywhere, while its proof only uses `HasGradientAt` at `x₀` (line 656, to bound `f` below on `S`) and continuity of `f` (line 686, where `LowerSemicontinuous f` suffices). Moreover, the 45-line minimizing-sequence / Cauchy-sequence proof duplicates `UniformConvexFun.existsUnique_isMinOn_of_coe_le` (`ConvexAnalysis/UniformConvexFun.lean:265`), which is already transitively imported via `QuasiNewton` → `Cocoercive` → `SmoothConvex` → `MonotoneOperator` → `Prox` → `UniformConvexFun`.  
   **Proposal:** Reprove `exists_isMinOn_of_strongConvexOn_setOf_le` (and optionally strengthen its conclusion to `∃! xs, IsMinOn f univ xs`, or weaken `hf'` to `LowerSemicontinuous f` plus `HasGradientWithinAt f (f' x₀) {y | f y ≤ f x₀} x₀`) by applying `UniformConvexFun.existsUnique_isMinOn_of_coe_le` to `fun x ↦ (f x : EReal) + convexIndicator {y | f y ≤ f x₀} x` via `strongConvexFun_coe_add_convexIndicator_iff`. (Note: with `ConvexAnalysis.UniformConvexity.StrongConvexFun.existsUnique_isMinOn`, no gradient hypothesis is needed at all, only `LowerSemicontinuous f`, though `UniformConvexity.lean` is not currently imported here.)

4. **`FINDINGS.md:779-785` and `ConvexAnalysis/LimitedMemoryBFGS.lean:55-56`** — **minor** (Precision of the comparison with Liu–Nocedal)  
   Both passages write that Liu and Nocedal's trace–determinant proof "gives an unspecified constant" (`FINDINGS.md:781`: "their factor is an unspecified constant, since the proof bounds the trace and the determinant of the matrices"). That causal phrasing is slightly imprecise: bounding $\operatorname{tr}(B_k) \le M_3$ from above and $\det(B_k) \ge M_4 > 0$ from below *does* give a computable bound on the extreme eigenvalues (via $\lambda_{\max} \le M_3$ and $\lambda_{\min} \ge M_4 / M_3^{n-1}$), and hence a computable constant $r$; Liu and Nocedal simply do not display a closed-form $r$ in the statement of Theorem 6.1, and any constant obtained from trace and determinant depends on the dimension $n$ (degrading exponentially in $n$ through $\operatorname{tr}(B_k^0)$ and $\det(B_k^0)$). The real mathematical improvement of the direct quadratic-form estimate here is that it is **dimension-free**, giving an explicit dimension-independent factor in any real Hilbert space.  
   Also, `FINDINGS.md:782` says "It suffices that `f` is strongly convex on the level set with a cocoercive gradient there", while `convergesRLinearly` (`ConvexAnalysis/LimitedMemoryBFGS.lean:716`) actually assumes `HasGradientAt f (f' y) y` on all of `E` (still strictly weaker than Liu–Nocedal's global $C^2$ assumption, but worth stating accurately).  
   **Proposal:** Reword `FINDINGS.md:781-783` and `ConvexAnalysis/LimitedMemoryBFGS.lean:55-56` to say that Liu and Nocedal state Theorem 6.1 with an unspecified $r < 1$ and their trace–determinant proof requires finite dimension (yielding a dimension-dependent bound), whereas the direct quadratic-form bound is dimension-free and gives an explicit factor in any real Hilbert space; and mention "`f` differentiable with a gradient `f'` that is cocoercive on the level set" (or weaken `hf'` to the level set + continuity if desired).

5. **`ConvexAnalysis/LimitedMemoryBFGS.lean:478-482`** — **minor** (Docstring generality claim for `IsLBFGSRun`)  
   The docstring of `IsLBFGSRun` says "in the generality of [Liu–Nocedal, Algorithm 6.1][LiuNocedal1989]: ... with a list `l k` of at most `n` pairs ... with `j < k`, in any order." In Liu–Nocedal's Algorithm 6.1 (as in NW Algorithm 7.5), the method still uses the $\hat{m} = \min\{k, m\}$ most recent pairs in chronological order (its generality over fixed $H_0$ is the varying initial matrix $H_k^0$). `IsLBFGSRun` is therefore **more general** than both NW Algorithm 7.5 and Liu–Nocedal Algorithm 6.1 (covering skipped updates, restarts, or arbitrary subsets of earlier pairs). Per `AGENTS.md`, when a statement/definition is more general than the cited one, the docstring should say so explicitly.  
   **Proposal:** Change "in the generality of [Liu–Nocedal, Algorithm 6.1][LiuNocedal1989]" to "more general than [NW, Algorithm 7.5][NW] and [Liu–Nocedal, Algorithm 6.1][LiuNocedal1989]".

6. **`ConvexAnalysis/LimitedMemoryBFGS.lean:707-714`** — **nit** (Minor omission in `convergesRLinearly` docstring)  
   The docstring of `IsLBFGSRun.convergesRLinearly` writes "let the matrices `H₀ k` be symmetric with `a ‖z‖² ≤ ⟪H₀ k z, z⟫ ≤ b ‖z‖²`, `a, b > 0`" without noting (as `sub_le_pow_mul` at line 547 does) that this is required only at iterates with `f' (x k) ≠ 0`.  
   **Proposal:** Add "at all iterates where the gradient does not vanish" to the docstring.

7. **`ConvexAnalysis/LimitedMemoryBFGS.lean:76-79` and `ROADMAP.md:4315`** — **nit** ("Left out" completeness regarding compact representation of $H_k$)  
   Both "Left out" lists mention the SR1 compact form (7.30) and the unrolled formulas (7.31)–(7.33), but do not mention the compact representation of the *inverse* BFGS matrix $H_k$ (Byrd–Nocedal–Schnabel 1994) or the Schur-complement / Cholesky factorization of the middle matrix in (7.28)–(7.29). (See Uncertainties below on the exact NW 2nd ed. equation numbers for (7.28)–(7.29).)  
   **Proposal:** Check NW 2nd ed. (7.28)–(7.29) and, if the inverse compact form or the middle-matrix factorization is there, add it to the "Left out" notes in `LimitedMemoryBFGS.lean` and `ROADMAP.md`.

8. **`docs/references.bib:2190-2199`** — **nit** (Preprint numbering note in bibliography)  
   Other `docs/references.bib` entries whose theorem numbers follow a preprint/arXiv version rather than the published journal article (e.g., `CombettesPesquet2020a`, `CombettesPesquet2020b`, `GowalEtAl2018`) carry a `note` field explaining this. `LiuNocedal1989` omits that `note`, even though `LimitedMemoryBFGS.lean:51-53` and `FINDINGS.md:780` cite the preprint numbering (Algorithm/Assumptions/Theorem 6.1).  
   **Proposal:** Add a `note` field to `LiuNocedal1989` documenting the preprint numbering.

9. **`ConvexAnalysis/LimitedMemoryBFGS.lean:406-420` (used at line 450)** — **major** (Exact duplicate of an already-imported library lemma)  
   `sq_norm_apply_le_of_inner_le` proves `‖H z‖ ^ 2 ≤ b * ⟪H z, z⟫_ℝ` for symmetric PSD `H : E →L[ℝ] E` with `⟪H z, z⟫ ≤ b * ‖z‖ ^ 2` and `hb : 0 < b`. This is a strictly weaker duplicate of `norm_map_sq_le_mul_inner` in `ConvexAnalysis/LineSearchRates.lean:156`, which `LimitedMemoryBFGS.lean` already imports at line 9 (`norm_map_sq_le_mul_inner` works for any `H →ₗ[ℝ] H` and needs no `hb : 0 < b`).  
   **Proposal:** Delete `sq_norm_apply_le_of_inner_le` and replace line 450 in `WolfeConditions.sub_le_mul_of_inner_bounds` with:
   ```lean
   have h2 := norm_map_sq_le_mul_inner hH
     (fun z ↦ (by positivity : 0 ≤ a * ‖z‖ ^ 2).trans (hHa z)) hHb g
   ```

10. **`ConvexAnalysis/LimitedMemoryBFGS.lean:715-849`** — **minor** (API gap: Lipschitz-gradient and globally-strongly-convex corollaries)  
    Unlike `ConvexAnalysis/QuasiNewton.lean` (which provides `bfgs_tendsto_of_lipschitzOn` at line 851 and `bfgs_tendsto_of_strongConvexOn` at line 879), `LimitedMemoryBFGS.lean` only states `convergesRLinearly` and `convergesRLinearly_of_scaling` with `StrongConvexOn {y | f y ≤ f (x 0)} m f` and explicit `1 / M`-cocoercivity on the level set. A user with a globally `m`-strongly convex `f` and an `L`-Lipschitz gradient (where Baillon–Haddad in `Cocoercive.lean` gives cocoercivity with `M = L` directly, better than `L² / m`), or with an `L`-Lipschitz gradient on the level set (giving `M = L² / m`), must derive `StrongConvexOn` on the level set and `hcoco` by hand.  
    **Proposal:** Add `IsLBFGSRun.convergesRLinearly_of_lipschitzOn` and `IsLBFGSRun.convergesRLinearly_of_strongConvexOn` (using Baillon–Haddad so `M = L`), and ideally their `_of_scaling` counterparts.

11. **`ConvexAnalysis/LimitedMemoryBFGS.lean:483-506`** — **minor** (API gap: existence of an L-BFGS run)  
    The file proves convergence of any `IsLBFGSRun`, but provides no existence theorem constructing an `IsLBFGSRun` (e.g., using `lbfgsPairs` and `exists_strongWolfeConditions` from `LineSearch.lean` for a function with continuous gradient bounded below along rays, or under the strong convexity hypotheses of `convergesRLinearly`, when `0 < c₁ ≤ c₂ < 1`). Recent algorithm files such as `TrustRegion.lean` and `NewtonCG.lean` include run-existence theorems.  
    **Proposal:** Add `exists_isLBFGSRun` (and/or `exists_isLBFGSRun_of_scaling`) building the iterates inductively via `exists_strongWolfeConditions` whenever `f' (x k) ≠ 0` (and taking `α k = 0` when `f' (x k) = 0`).

12. **`ConvexAnalysis/LimitedMemoryBFGS.lean:314-327`** — **minor** (API gap: missing left-inverse theorem `lbfgsInv_apply_lbfgsMatrix_apply`)  
    `lbfgsMatrix_apply_lbfgsInv_apply` proves `lbfgsMatrix B₀ l (lbfgsInv H₀ l z) = z`, mirroring `bfgsUpdate_apply_bfgsInvUpdate_apply` in `QuasiNewton.lean`. However, unlike `bfgsUpdate_apply_bfgsInvUpdate_apply` (which assumes only `⟪s, B s⟫ ≠ 0`, `⟪y, s⟫ ≠ 0`), `lbfgsMatrix_apply_lbfgsInv_apply` already assumes `B₀` is symmetric positive definite and `0 < ⟪p.2, p.1⟫` on `l`, so `lbfgsMatrix B₀ l` is positive definite (`isSymmetric_lbfgsMatrix_and_pos`), hence injective in **every** real inner product space without finite dimension.  
    **Proposal:** Add `lbfgsInv_apply_lbfgsMatrix_apply`: from `B (H (B z)) = B z` and injectivity of `B = lbfgsMatrix B₀ l`, conclude `lbfgsInv H₀ l (lbfgsMatrix B₀ l z) = z` in ~4 lines.

13. **`ConvexAnalysis/LimitedMemoryBFGS.lean:856-1038`** — **nit** (API gaps in the compact representation section)  
    - There is no bridge connecting `lbfgsMatrix` (newest-first `List (E × E)`) to `bfgs_apply_eq_compact` (oldest-first `s y : ℕ → E`).
    - Symmetry of `bfgsMiddleMatrix` (`(bfgsMiddleMatrix B₀ s y n).IsSymm` for symmetric `B₀`) is not stated.
    - `lbfgsFactor_nonneg` (e.g., under `0 ≤ c₁`, `c₁ ≤ c₂`, `c₂ < 1`, `a ≤ b`, `μ ≤ M`) is not stated, which can be handy when feeding `lbfgsFactor` into lemmas requiring `0 ≤ q` (like `ConvergesRLinearly.mono`).
    - `bfgsInvUpdate_zero_zero` (`LimitedMemoryBFGS.lean:115`) is the exact counterpart of `bfgsUpdate_zero_zero` (`QuasiNewton.lean:189`) and could alternatively live in `QuasiNewton.lean` (or stay here if `QuasiNewton.lean` is not to be touched).  
    **Proposal:** Consider adding `(bfgsMiddleMatrix B₀ s y n).IsSymm`, a small corollary applying `bfgs_apply_eq_compact` to `lbfgsMatrix`, and `lbfgsFactor_nonneg`.

14. **`ConvexAnalysis/LimitedMemoryBFGS.lean:122-157`** — **nit** (Proof simplification in `le_inner_bfgsInvUpdate`)  
    Lines 134–154 prove `h1 : ‖z‖ ^ 2 ≤ (a⁻¹ + M) * (a * ‖w‖ ^ 2 + τ * t ^ 2)` in 20 lines via `h2`, `h3`, `hP`, `hQ`, `h4`, and `le_of_sq_le_sq`. Since `hτ : 0 < ⟪y, s⟫` implies `y ≠ 0`, `hM` gives `0 < M`, and multiplying by `a * M > 0` reduces `h1` directly to the algebraic identity
    ```
    a * M * ((a⁻¹ + M) * (a * ‖w‖ ^ 2 + M⁻¹ * (|t| * ‖y‖) ^ 2) - (‖w‖ + |t| * ‖y‖) ^ 2)
      = (a * M * ‖w‖ - |t| * ‖y‖) ^ 2 ≥ 0
    ```
    together with `M⁻¹ * (|t| * ‖y‖) ^ 2 ≤ τ * t ^ 2`.  
    **Proposal:** Replace lines 134–154 with that ~6-line `nlinarith [sq_nonneg (a * M * ‖w‖ - |t| * ‖y‖)]` argument.

15. **`ConvexAnalysis/LimitedMemoryBFGS.lean:730-734` and `802-806`** — **nit** (Minor proof duplication)  
    The 5-line derivation of `hmono` on the level set from `hconv` and `hf'` is repeated verbatim in `convergesRLinearly` and `convergesRLinearly_of_scaling` (and also in `QuasiNewton.lean:786-789`).  
    **Proposal:** Factor it into a short private helper lemma in `LimitedMemoryBFGS.lean` (or reuse across both theorems).

---

## What Was Checked and Found Correct

1. **Definitions (Question 1):**
   - `lbfgsInv` (`LimitedMemoryBFGS.lean:245-247`) and `lbfgsMatrix` (`250-252`): newest pair at the head of the list is applied last (outermost), matching NW (7.19) and (6.19) in chronological order from oldest to newest.
   - `lbfgsTwoLoop` (`258-264`) and `lbfgsTwoLoop_eq` (`268-274`): exact match with NW Algorithm 7.4 (first loop down the list from newest to oldest, base case `H₀ q`, second loop back up from oldest to newest). Also holds unconditionally even when `⟪y, s⟫ = 0` via Lean's `x / 0 = 0`.
   - `lbfgsPairs` (`474-476`): produces `min k n` pairs `(x (j + 1) - x j, g (j + 1) - g j)` for `j = k - 1, ..., k - min k n`, newest first; no `ℕ`-subtraction underflow (`i < min k n ≤ k` implies `i ≤ k - 1`), empty at `k = 0` and for `n = 0`, and matches NW (7.19) / Algorithm 7.4 / Liu–Nocedal Algorithm 6.1.
   - `IsLBFGSRun` (`483-494`): at `k = 0`, `exists_of_mem` forces `l 0 = []` so `H_0 = H₀ 0`; `0 ≤ α k` together with Wolfe curvature (`c₂ < 1`) automatically forces `x (k + 1) ≠ x k` whenever `f' (x k) ≠ 0`, while cleanly permitting stationary runs once `f' (x k) = 0`.
   - Scaling (7.20) in `convergesRLinearly_of_scaling` (`792-794`): `H₀ 0 = γ₀ • 1` and `H₀ (k + 1) = (⟪s_k, y_k⟫ / ⟪y_k, y_k⟫) • 1` matches NW (7.20), and the proof correctly bounds `⟪s_k, y_k⟫ / ‖y_k‖² ∈ [1 / M, 1 / m]` and guards against zero gradients via `apply_le_and_bounds`.
   - `bfgsMiddleMatrix` (`937-942`) and `bfgs_apply_eq_compact` (`1020-1034`): all four blocks (`Sᵀ B₀ S`, strictly lower-triangular `L` with `L_{i,j} = ⟪s i, y j⟫` for `j < i`, `Lᵀ`, and `-D` with `D_{i,i} = ⟪s i, y i⟫`), signs, right-hand side `(Sᵀ B₀ z, Yᵀ z)`, and final formula `B₀ z - ∑ w₁ B₀ sᵢ - ∑ w₂ yᵢ` match NW Theorem 7.4 and (7.24)–(7.27) exactly, including at `n = 0` and for linearly dependent `s_i`.

2. **Main statements (Question 2):**
   - `le_inner_bfgsInvUpdate` (`122`), `sq_norm_sub_smul_le` (`160`), `inner_bfgsInvUpdate_le` (`210`), `lbfgsInv_bounds` (`332`): mathematically exact, sharp for one step, and properly handle zero pairs `(0, 0)` in `lbfgsInv_bounds`.
   - `isSymmetric_lbfgsInv` (`278`), `inner_lbfgsInv_apply_self_pos` (`286`), `lbfgsInv_cons_apply_self` (`295`), `isSymmetric_lbfgsMatrix_and_pos` (`301`), `lbfgsMatrix_apply_lbfgsInv_apply` (`314`): all sound with minimal hypotheses (e.g., `inner_lbfgsInv_apply_self_pos` does not assume symmetry of `H₀`).
   - `neg_lbfgsInv_one_apply_eq` (`392`): exact match with NW (7.23) (Hestenes–Stiefel), and `hα : α ≠ 0` is genuinely needed.
   - `WolfeConditions.sub_le_mul_of_inner_bounds` (`428`), `lbfgsFactor_lt_one` (`516`), `IsLBFGSRun.sub_le_pow_mul` (`550`), `IsLBFGSRun.convergesRLinearly` (`715`), `IsLBFGSRun.convergesRLinearly_of_scaling` (`786`): all sound and non-vacuous; the subtle case where `lbfgsFactor < 0` (which can only occur if `c₁, c₂` admit no Wolfe step on non-stationary points, forcing `x 0 = xs`) is handled rigorously in both `sub_le_pow_mul` (via `le_pow_mul_of_succ_le`) and `convergesRLinearly` (`758-770`). The hypothesis `hmM : m ≤ M` is genuinely needed (e.g. when `x 0 = xs` or `l = []`).
   - `det_bfgsMiddleMatrix_ne_zero` (`998`) and `bfgs_apply_eq_compact` (`1020`): valid in any real inner product space (no finite dimension, no linear independence of `s_k`).

3. **Docstrings, citations, metadata, and `verify/NonVacuity.lean` (Question 3):**
   - Module structure (`module`, `public import`, `@[expose] public section`), `ConvexAnalysis.lean:166`, line lengths (all ≤ 100 chars), and docstrings on every public declaration all conform to `AGENTS.md` and `DESIGN.md`.
   - `README.md:141` and `ROADMAP.md:4306-4318` accurately summarize the contents of `LimitedMemoryBFGS.lean`.
   - `docs/references.bib:2190-2199` (`LiuNocedal1989`): author, title, journal, volume 45, issues 1–3, pages 503–528, year 1989, and DOI `10.1007/BF01589116` are accurate.
   - The core claim that `convergesRLinearly` holds under strictly weaker hypotheses than Liu–Nocedal's Assumptions 6.1 is mathematically valid: on a convex level set $D$, $C^2$ with $m I \preceq \nabla^2 f(x) \preceq M I$ implies both `StrongConvexOn D m f` and $1/M$-cocoercivity of $\nabla f$ on $D$ (via the averaged Hessian $\bar{G} = \int_0^1 \nabla^2 f(y + t(z-y))\,dt$, which satisfies $\|\bar{G} v\|^2 \le M \langle \bar{G} v, v\rangle$), while the Lean theorem needs no second derivatives and holds in any real Hilbert space.
   - `verify/NonVacuity.lean:14598-14673`: checked the exact arithmetic of the 2D `lbfgsTwoLoop` example (`!₂[3 / 4, -3 / 8]` is correct), `isLBFGSRun_sq`, `convergesRLinearly_of_scaling`, and `bfgs_apply_eq_compact` on `ℝ²`; all are genuine non-vacuity witnesses.

---

## Uncertainties

- **Exact equation numbering of NW (7.28)–(7.29):** Without the printed 2nd edition of Nocedal–Wright open, I am not 100% sure whether (7.28)–(7.29) contain the limited-memory specialization $B_k = \delta_k I - \dots$ and the Cholesky/Schur-complement factorization $J_k J_k^T = \delta_k S_k^T S_k + L_k D_k^{-1} L_k^T$ of the middle matrix, or the compact representation of the inverse $H_k$ (or both). Finding 7 should be checked against the book before acting on it.
- **Liu–Nocedal published vs. preprint numbering:** I am not certain whether the published journal version in *Math. Program.* 45 (1989) kept the numbering "Algorithm 6.1 / Assumptions 6.1 / Theorem 6.1" inside Section 7 or renumbered them to 7.1; the library's explicit note that it follows the preprint numbering is safe either way.
- **Literature novelty of the Hilbert-space / oblique-projection proof:** I have not searched the literature for prior papers giving this exact Hilbert-space L-BFGS proof via the oblique-projection bound $\|z - (\langle s, z\rangle / \langle y, s\rangle) y\| \le (\|s\|\|y\| / \langle y, s\rangle)\|z\|$; `FINDINGS.md`'s preamble already disclaims priority, so no priority claim is made.
