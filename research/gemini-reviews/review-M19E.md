### Overall Verdict

**No Lean statement in commit `0a96c60` (M19-E) is false or vacuous.** All theorems in [CuttingPlaneModel.lean](ConvexAnalysis/CuttingPlaneModel.lean), [KelleyLowerBound.lean](ConvexAnalysis/KelleyLowerBound.lean), and [LevelMethod.lean](ConvexAnalysis/LevelMethod.lean) are mathematically sound, properly guard against junk values of `sInf`, handle zero subgradients cleanly, and are witnessed by concrete runs in [verify/NonVacuity.lean](verify/NonVacuity.lean). The findings below concern API sharpness/duplication, unused generality, and minor documentation/citation points.

---

### Findings

1. **Location:** [LevelMethod.lean](ConvexAnalysis/LevelMethod.lean#L387-L417), `IsLevelRun.gap_le_of_lt`, `IsLevelRun.recordValue_sub_le_of_lt`, `IsLevelRun.exists_gap_le`
   **Severity:** missing generality or API
   **What is wrong:** `gap_le_of_lt` and `recordValue_sub_le_of_lt` assume the strict inequality `M ^ 2 * D ^ 2 / (ε ^ 2 * α * (1 - α) ^ 2 * (2 - α)) < k + 1` to prove the non-strict conclusion `gap f x g Q k ≤ ε` (resp. `recordValue f x k - f z ≤ ε`). From `add_one_mul_sq_gap_le`, the non-strict hypothesis `≤ k + 1` already yields `gap f x g Q k ≤ ε` (the exact same proof works with `div_le_iff₀` in place of `div_lt_iff₀`), while `< k + 1` actually proves the strict inequality `gap f x g Q k < ε`. As a result, when `B = M ^ 2 * D ^ 2 / (ε ^ 2 * α * (1 - α) ^ 2 * (2 - α))` is a positive integer (for instance `B = 1600`, the concrete example in [verify/NonVacuity.lean](verify/NonVacuity.lean#L16008-L16036)), `gap_le_of_lt` does not apply at `k = 1599` (where `gap_le_two_mul_div_sqrt` already gives `≤ 1 / 10`), and `exists_gap_le` only yields `k ≤ ⌊B⌋₊ = 1600` (1601 test points, and asks for `hM` up to `1600`), rather than `k ≤ ⌈B⌉₊ - 1 = 1599` (1600 test points).
   **Concrete fix:** Change `gap_le_of_lt` and `recordValue_sub_le_of_lt` to `_of_le` with `≤ k + 1` (or keep `_of_lt` with strict `< ε` and add `_of_le`). In `exists_gap_le`, either state the bound with `⌈B⌉₊ - 1` (which is `≤ ⌊B⌋₊` and strictly sharper at positive integers, requiring one fewer subgradient bound `hM`) or note why `⌊B⌋₊` is kept to match the book's form.

2. **Location:** [CuttingPlaneModel.lean](ConvexAnalysis/CuttingPlaneModel.lean#L151-L152) (`CuttingPlaneModel.recordValue`, [L308-L334](ConvexAnalysis/CuttingPlaneModel.lean#L308-L334)) vs. [BranchAndBound.lean](ConvexAnalysis/BranchAndBound.lean#L409-L448) (`BranchAndBound.incumbent`)
   **Severity:** missing generality or API (duplication)
   **What is wrong:** `CuttingPlaneModel.recordValue` is alpha-equivalent to `BranchAndBound.incumbent`, and its basic lemmas (`recordValue_le`, `exists_recordValue_eq`, `recordValue_antitone`) duplicate `incumbent_le`, `exists_le_and_apply_eq_incumbent`, `antitone_incumbent`. [LipschitzOptimization.lean](ConvexAnalysis/LipschitzOptimization.lean#L60) already reuses `BranchAndBound.incumbent`. Having two identical running-minimum definitions complicates downstream packages (e.g., M19-F mirror descent for best-iterate bounds).
   **Concrete fix:** Either factor the lightweight running-minimum definition (which needs no inner-product or branch-and-bound imports) into a shared base module and alias it if desired, or—if keeping `CuttingPlaneModel.lean` independent of `BranchAndBound.lean` is intentional—record the duplication as a docking item in [ROADMAP.md](ROADMAP.md#L4578-L4580) alongside `exists_seq_of_forall_exists_of_congr`.

3. **Location:** [CuttingPlaneModel.lean](ConvexAnalysis/CuttingPlaneModel.lean#L363-L415), `CuttingPlaneModel.exists_isMinOn_model` and `exists_isKelleyRun`
   **Severity:** missing generality or API
   **What is wrong:** `exists_isMinOn_model` proves that the cutting plane model attains its minimum on any nonempty bounded closed convex set in a Hilbert space (`[CompleteSpace E]`), yet it is never used anywhere in the library. Meanwhile `exists_isKelleyRun` is proved only for compact `Q` (`IsCompact Q`), whereas `exists_isLevelRun` in [LevelMethod.lean](ConvexAnalysis/LevelMethod.lean#L219-L236) works on any bounded complete convex set.
   **Concrete fix:** Add `exists_isKelleyRun_of_isBounded` (assuming `[CompleteSpace E]`, `IsBounded Q`, `IsClosed Q`, `Convex ℝ Q`), proved in 6 lines from `exists_seq_of_forall_exists_of_congr` and `exists_isMinOn_model`.

4. **Location:** [CuttingPlaneModel.lean](ConvexAnalysis/CuttingPlaneModel.lean#L489-L495) (`IsKelleyRun.sInf_mem_Icc`) and [LevelMethod.lean](ConvexAnalysis/LevelMethod.lean#L420-L430) (`IsLevelRun.tendsto_gap`)
   **Severity:** missing generality or API
   **What is wrong:** `IsKelleyRun.sInf_mem_Icc` does not use `IsKelleyRun`—it only uses `BddBelow (model f x g k '' Q)` and `∀ i ≤ k, HasSubgradientAt (f + ι_Q) (g i) (x i)`. Also, `LevelMethod.lean` proves `IsLevelRun.tendsto_gap` but omits `IsLevelRun.tendsto_recordValue` and `IsLevelRun.tendsto_minValue`, unlike `IsKelleyRun` which provides all three.
   **Concrete fix:** Move `sInf_mem_Icc` to `CuttingPlaneModel.sInf_mem_Icc` (keeping `IsKelleyRun.sInf_mem_Icc` as a one-line wrapper if desired) and add the 3-line corollaries `IsLevelRun.tendsto_recordValue` and `IsLevelRun.tendsto_minValue` in `LevelMethod.lean`.

5. **Location:** [CuttingPlaneModel.lean](ConvexAnalysis/CuttingPlaneModel.lean#L561-L569), `IsKelleyRun.exists_isMinOn_of_finite`
   **Severity:** missing generality or API
   **What is wrong:** The hypothesis `hS : ∀ i, linearizationCut f (g i) (x i) ∈ S` quantifies over all `i : ℕ`, whereas the proof only applies it to `i ∈ range (#S + 1)` (i.e., `i ≤ #S`).
   **Concrete fix:** Weaken the hypothesis to `hS : ∀ i ≤ #S, linearizationCut f (g i) (x i) ∈ S`, matching the finite-horizon hypothesis style of `gap_le_of_subset_iUnion` and `LevelMethod.lean`.

6. **Location:** [CuttingPlaneModel.lean](ConvexAnalysis/CuttingPlaneModel.lean#L58-L59), [L514-L519](ConvexAnalysis/CuttingPlaneModel.lean#L514-L519) (`IsKelleyRun.isMinOn_of_mapClusterPt`), and [ROADMAP.md](ROADMAP.md#L4563-L4564)
   **Severity:** documentation
   **What is wrong:** Two discrepancies between prose and Lean statement:
   - The theorem docstring, module docstring, and `ROADMAP.md` speak of "a cluster point `z ∈ Q`" / "every cluster point in `Q`", whereas the Lean signature neither assumes `z ∈ Q` nor concludes `z ∈ Q` (and Mathlib's `IsMinOn f Q z` does not imply `z ∈ Q`; for non-closed `Q`, a cluster point can lie in `closure Q \ Q`).
   - The module docstring bullet begins "**then** every cluster point in `Q`..." right after `tendsto_gap` / `tendsto_recordValue`, which makes it sound as if `TotallyBounded Q` is assumed, whereas `isMinOn_of_mapClusterPt` does not assume `Q` bounded or totally bounded.
   **Concrete fix:** Drop "then" in the module docstring (note that `Q` need not be bounded), and clarify in the theorem docstring that `z ∈ Q` is not needed for `IsMinOn f Q z` and follows automatically when `Q` is closed (or add a short corollary with `IsClosed Q` concluding `z ∈ Q ∧ IsMinOn f Q z`, matching `OuterApproximation.IsOuterApproxSeq.isMinOn_of_mapClusterPt`).

7. **Location:** [LevelMethod.lean](ConvexAnalysis/LevelMethod.lean#L72-L73) and [L141-L145](ConvexAnalysis/LevelMethod.lean#L141-L145) (`CuttingPlaneModel.levelSet_congr`)
   **Severity:** documentation
   **What is wrong:**
   - The docstring of `levelSet_congr` says "The level depends only on the first `k + 1` test points and subgradients" instead of "The level **set**".
   - The Implementation notes (line 72) state "In a Hilbert space with closed `Q` a stopped run can be continued", omitting "bounded convex" (without boundedness and convexity, the level set may be empty or nonconvex and projections need not exist).
   **Concrete fix:** Change "The level" to "The level set" at line 141 and "closed `Q`" to "bounded closed convex `Q`" at line 72.

8. **Location:** [KelleyLowerBound.lean](ConvexAnalysis/KelleyLowerBound.lean#L43-L46), module docstring (`## Main statements`)
   **Severity:** documentation
   **What is wrong:** While the theorem docstring of `exists_isKelleyRun_rpow_le` ([L451](ConvexAnalysis/KelleyLowerBound.lean#L451)), Implementation notes ([L54](ConvexAnalysis/KelleyLowerBound.lean#L54)), `FINDINGS.md`, `ROADMAP.md`, and `README.md` all clearly state "for one choice of the minimizers", the `## Main statements` bullet at lines 43–46 writes "there is a run whose record values are at least ..., so that a record value of at most `ε` needs `k ≥ ...`" without mentioning the choice of minimizers, which in isolation can read as a lower bound for all runs.
   **Concrete fix:** Add "for one choice of the minimizers" and "for this run" to the `exists_isKelleyRun_rpow_le` bullet in `## Main statements`.

9. **Location:** [LevelMethod.lean](ConvexAnalysis/LevelMethod.lean#L435-L446), `levelConstant_le` and `levelConstant_eq`
   **Severity:** documentation / API naming (minor)
   **What is wrong:** Both theorems use the prefix `levelConstant_`, although there is no definition `levelConstant` (the polynomial `α * (1 - α) ^ 2 * (2 - α)` is written inline everywhere).
   **Concrete fix:** Either keep as is (harmless) or define a `noncomputable def` / `abbrev` if downstream files are expected to look up `levelConstant`.

10. **Location:** [CuttingPlaneModel.lean](ConvexAnalysis/CuttingPlaneModel.lean#L108-L137) (`exists_seq_of_forall_exists_of_congr`) vs. [LipschitzOptimization.lean](ConvexAnalysis/LipschitzOptimization.lean#L499-L524) (`exists_isPiyavskiiRun`)
    **Severity:** proof simplification (already noted for docking)
    **What is wrong:** Confirmed that `exists_isPiyavskiiRun` duplicates the exact `Nat.rec` + `Function.update` sequence construction now factored out in `exists_seq_of_forall_exists_of_congr`.
    **Concrete fix:** Already recorded in [ROADMAP.md](ROADMAP.md#L4578-L4580) for a docking pass; replace the inline construction in `exists_isPiyavskiiRun` during docking.

---

### Verification Summary of Focus Areas 1–5

1. **Statements, `sInf` junk values, zero subgradients, and optimality:**
   - **Junk values of `sInf`:** Every lemma using `minValue` or `gap` in `CuttingPlaneModel.lean` and `LevelMethod.lean` assumes `BddBelow (model f x g k '' Q)` (or `IsBounded Q`, or `IsKelleyRun` whose `isMinOn` gives `BddBelow`) and `Q.Nonempty` (either explicitly, via `z ∈ Q`, or via `HasSubgradientAt (f + ι_Q) (g 0) (x 0)` which implies `x 0 ∈ Q`). The only exception is `levelSet_subset_localizationSet`, which assumes `0 ≤ gap` directly and works purely algebraically without needing `minValue` to be a true infimum. No junk value of `sInf` leaks into any statement.
   - **`IsKelleyRun` & `IsLevelRun`:** Index conventions are consistent throughout (`model k`, `recordValue k`, `minValue k`, `gap k`, `level k` all use `0, …, k`, i.e., `k + 1` test points, and `x (k + 1)` is the next point). Zero subgradients `g k = 0` work without issue in both structures (no division by `‖g k‖`; `x k` is already optimal, `gap k = 0`, and in `IsLevelRun` the level set contains `x k` so `x (k + 1) = x k`).
   - **Covering bound and finite termination:** `IsKelleyRun.gap_le_of_subset_iUnion` correctly applies pigeonhole to `x 0, …, x (k + 1)` (`k + 2` points in `Q`) across `#t ≤ k + 1` balls of radius `r`, giving `‖x (m + 1) - x i‖ ≤ 2 r` for some `i ≤ m ≤ k` and hence `gap k ≤ gap m ≤ 2 M r` (and `hcov` + `h.mem 0` forces `r ≥ 0`). `IsKelleyRun.exists_isMinOn_of_finite` is exact and tight (`j = #S = 1` for a single affine function).
   - **Level method constant and special `α`:** Recomputed by hand: `c(α) = α (1 - α)^2 (2 - α) = (1 - α)^2 (1 - (1 - α)^2) = 1/4 - ((1 - α)^2 - 1/2)^2 ≤ 1/4`, with equality at `1 - α = √2 / 2`, i.e., `α = 1 - √2 / 2 = 1 / (2 + √2)`. The strong induction in `add_one_mul_sq_gap_le` cleanly handles the backward grouping without off-by-one errors, giving `(k + 1) c(α) (gap k)^2 ≤ M^2 D^2` and `gap k ≤ 2 M D / √(k + 1)` at the optimal `α`.
   - **`NonsmoothLowerBound.exists_forall_isLevelRun`:** Verified `IsLevelRun.sub_mem_span` (orthogonal projection onto the finite-dimensional span `S = span {g 0, …, g k}` preserves feasibility in `closedBall c R`, preserves every cut value `i ≤ k`, and does not increase distance to `x k`, so uniqueness of `IsProxAt` forces `x (k + 1) - c ∈ S`, without needing `[CompleteSpace E]`). On `closedBall x0 R` (`D = 2 R`), `f` is `M`-Lipschitz on `closedBall x0 (2 R)` which is a neighborhood of every `x i ∈ closedBall x0 R`, giving `‖G (x i)‖ ≤ M`, upper bound `4 M R / √(k + 1)`, lower bound `M R / (2 (2 + √(k + 1)))`, and ratio `8 (2 / √(k + 1) + 1) ≤ 24`. Non-vacuity (including existence of a run) is witnessed in [verify/NonVacuity.lean](verify/NonVacuity.lean#L16044-L16065).

2. **Hand recomputation of [KelleyLowerBound.lean](ConvexAnalysis/KelleyLowerBound.lean):**
   - **Kelley run:** For `f (y, x) = max (|y|) (‖x‖^2)` on `closedBall 0 1 ⊆ WithLp 2 (ℝ × E)`: cut 0 is `y` (minimized on the unit ball at `(-1, 0)` with value `-1`), cut 1 is `-y`, and cut `i + 2` is `2 ⟪w i, x⟫ - ‖w i‖^2 ≤ ‖x‖^2`. For `k = m + 1 ≥ 1`, `model k (y, x) ≥ |y| ≥ 0`, while at `(0, w m)` cuts `0, 1` vanish and earlier cuts `r + 2` (`r < m`) are `≤ 0` by `2 ⟪w r, w m⟫ ≤ ‖w r‖^2`; hence `model k (0, w m) = 0 = minValue k`, so `testPoint w` is a valid `IsKelleyRun` (note also that at every iterate of `stage u`, `f` is differentiable, so `testSubgradient` is uniquely determined—the non-uniqueness is solely in the choice of model minimizers).
   - **Stages and record values:** For `stage u i = (1/2)^(i / N) • u (i mod N)` with unit vectors `⟪u a, u b⟫ ≤ 1/2` (`a ≠ b`), both same-stage (`a = b`) and later-stage (`a < b`) pairs satisfy `2 ⟪stage u i, stage u j⟫ ≤ (1/2)^(2 (i / N)) = ‖stage u i‖^2`. Norms decrease monotonically from `1`, so `recordValue k = 1` for `k ≤ 1` and `‖stage u (k - 2)‖^2 = (1/4)^((k - 2) / N)` for `k ≥ 2`, matching `(1/4)^((k - 2) / N)` in `ℕ` for all `k`.
   - **Packing number:** For `‖u‖ = 1`, `‖x‖ ≤ 1`, `⟪u, x⟫ ≥ ‖x‖ / 2`, we have `‖x - u / 2‖^2 = ‖x‖^2 - ⟪u, x⟫ + 1/4 ≤ ‖x‖^2 - ‖x‖ / 2 + 1/4 = 3/4 - (1 - ‖x‖)(‖x‖ + 1/2) ≤ 3/4 = (√3 / 2)^2`. Haar measure comparison of `closedBall 0 1` against `#U` balls of radius `√3 / 2` gives `#U ≥ (2 / √3)^n`, yielding `⌈(2 / √3)^n⌉₊` unit vectors inductively.
   - **Passage to lower bound on `k`:** Using `⌊(k - 2) / N⌋ ≤ k / N ≤ k (√3 / 2)^n` and `0 < 1/4 < 1`, `(1/4)^(k (√3 / 2)^n) ≤ recordValue k ≤ ε`, and taking `Real.log` (`log (1/4) = -2 log 2`) gives `k ≥ (2 / √3)^n log (1 / ε) / (2 log 2)` for all `ε > 0`.

3. **[FINDINGS.md](FINDINGS.md) entries ([L565-L576](FINDINGS.md#L565-L576), [L760-L763](FINDINGS.md#L760-L763)):**
   - Both entries are mathematically accurate, proportionate, and fair to Nesterov (explicitly stating that both results stand, calling the proof slips slips, and noting that the theorem counts test points and the example explicitly concerns one choice of minimizers).
   - **Unverified (requires Nesterov's 2nd ed. text):** The exact printed display `δ_(k(j)) ≤ δ_(p(j)) / (1 - α) < δ_(k(j)+1) ≡ δ_(p(j+1))` and the book's summation of group sizes to `N` vs `N + 1` in the proof of Theorem 3.3.1; the book's exact wording that `f (0, x) = 1/4` on the ball of radius `1/2` rather than its boundary and whether Nesterov's ambient space is `ℝ × ℝⁿ` (matching the `(√3 / 2)^(n - 1)` vs `(√3 / 2)^n` comparison) in Example 3.3.1; and the exact standing hypotheses of Theorem 3.3.1 in the book (finite dimension, compactness of `Q`, minimum of the model, uniform subgradient bound) cited in the "Weaker hypotheses" entry.

4. **API reuse and next package ([research/m19/package-F.md](research/m19/package-F.md)):**
   - Good reuse of `OuterApproximation.linearizationCut` / `continuous_linearizationCut`, `ProjectedSubgradient`'s `sub_le_inner_of_hasSubgradientAt_coe_add_convexIndicator`, `CuttingPlaneSchemes.localizationSet`, `Recession.ConvexFun.exists_isMinOn_of_isBounded_setOf_le`, `Algorithms.LipschitzOnWith.norm_le_of_hasSubgradientAt`, and `NonsmoothLowerBound.exists_forall_le_sub_of_orthonormal`. No duplication with `ConcaveCuttingPlanes.lean` or `LipschitzCertificate.lean` (and only the two noted duplications with `BranchAndBound.incumbent` and `LipschitzOptimization.exists_isPiyavskiiRun`).
   - Package F (Bregman distances and mirror descent in normed spaces) does not directly depend on cutting-plane models; its only touchpoints with M19-E are the running minimum (`recordValue` vs `incumbent`, Finding 2) and the clean pattern set by `NonsmoothLowerBound.exists_forall_isLevelRun` for comparing upper bounds against package D's lower bound.

5. **Documentation, citations, formatting, copyright:**
   - All lines in the three new Lean files are `≤ 100` characters. All BibTeX keys cited (`Nesterov`, `Kelley1960`, `LemarechalNemirovskiiNesterov1995`, `NemirovskiiYudin1983`) are present in [docs/references.bib](docs/references.bib#L2304-L2321) with valid bibliographic entries. [README.md](README.md#L248-L250) and [ROADMAP.md](ROADMAP.md#L4554-L4581) accurately reflect the code (modulo Finding 6). Prose is original and concise, with no passages following a textbook too closely. All specific theorem/equation numbers in Nesterov Section 3.3 are **unverified** without the book.
