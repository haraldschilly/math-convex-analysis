### Verdict on soundness and vacuity

**No Lean statement in commit `e7311d5` is false or vacuous.**

All constants, index ranges, sign conditions, and algebraic derivations in [ProjectedSubgradient.lean](ConvexAnalysis/ProjectedSubgradient.lean), [IncrementalSubgradient.lean](ConvexAnalysis/IncrementalSubgradient.lean), [LagrangeDual.lean](ConvexAnalysis/LagrangeDual.lean), [DualSubgradient.lean](ConvexAnalysis/DualSubgradient.lean), [Sensitivity.lean](ConvexAnalysis/Sensitivity.lean), and [NonVacuity.lean](verify/NonVacuity.lean) check out mathematically:
- One-cycle incremental bound with varying component order `e k : Fin m ≃ ι` and per-component bounds `L i` gives `((∑ i, L i) ^ 2)` exactly (`(∑_{j<m} l_j)^2 + 2 l_m ∑_{j<m} l_j + l_m^2 = (∑_{j≤m} l_j)^2`).
- `add_sum_Ico_half_div_le` (`2 (D + log 3) / √(k + 1)` for `k ≥ 1`, `D ≥ -log 3`, range `⌈k / 2⌉ = (k + 1) / 2 ≤ n ≤ k`), its counterexample `exists_lt_add_sum_Ico_half_div` (`D = -100`, `k = 1` in (a) and `k = 2` in (b)), and all three `log 3` rates (`G √(2 Θ) (1 + log 3) / √(k + 1)`, `(∑ L i) √Θ (2 + log 3) / √(k + 1)`, and `L (M^2 + (2 c)^2 + log 3) / √(k + 1)`) are arithmetically correct.
- `dualFunction`, its concavity, its subgradients, the Slater multiplier bounds (both `ℓ₁` and `ℓ₂`), `norm_le_of_slater` (`M = max ‖l 0‖ (c + L γ / (2 β) + γ) + 2 c`), `sub_add_mul_infeasibility_le` (with the sharper `‖l a‖^2 + ρ^2` via `⟪l a, μ⟫ ≥ 0`), `normalizedDualStep` (handling `g (x k) = 0` cleanly without stopping or dividing by zero), `partialAverage_le_of_le`, and both examples (simplex LP and network utility maximization, plus their concrete witnesses in `verify/NonVacuity.lean`) are sound and non-vacuous.

Below are the numbered findings, ordered by importance.

---

### Findings

1. **Location:** [LagrangeDual.lean](ConvexAnalysis/LagrangeDual.lean#L144-L171) (`le_and_mul_le_two_mul_of_add_mul_le`, `sub_le_and_mul_infeasibility_le`) and [DualSubgradient.lean](ConvexAnalysis/DualSubgradient.lean#L361-L416) (`average_le`, `average_le_of_slater`, `partialAverage_le_of_slater`, `partialAverage_le_of_le`)  
   **Severity:** missing generality or API  
   **What is wrong:** Because iterates of the dual subgradient method (and arbitrary points `y` in Theorem 3.60) can be infeasible, `f x̄ - p` can be negative; an upper bound `f x̄ - p ≤ B` alone does not express that `f x̄` is close to `p`. Yet the matching lower bound `-δ ≤ a` (so `|a| ≤ δ`) in `le_and_mul_le_two_mul_of_add_mul_le` / `sub_le_and_mul_infeasibility_le` and `-B ≤ f x̄ - p` (so `|f x̄ - p| ≤ B`, and `|f x̄ - p| ≤ ε` in `partialAverage_le_of_le`) follow in one line of `linarith` from the facts already proved inside those proofs (`-a ≤ b₁ s₁ + b₂ s₂ ≤ (ρ₁ s₁ + ρ₂ s₂) / 2 ≤ δ`, and `p - f x̄ ≤ c * infeasibility g x̄ ≤ B`). For `average_le_of_slater`, `partialAverage_le_of_slater`, and `partialAverage_le_of_le`, the dual multiplier `μ` is existential inside the proof, so a caller who wants `|f x̄ - p| ≤ B` (or `|f x̄ - p| ≤ ε`) cannot even deduce it via `le_add_norm_mul_infeasibility` without re-invoking `exists_multiplier_norm_le_of_slater`.  
   Additionally, in `le_and_mul_le_two_mul_of_add_mul_le` and `sub_le_and_mul_infeasibility_le`, the sharper joint bound `ρ₁ * s₁ + ρ₂ * s₂ ≤ 2 * δ` holds from the same proof (implying both individual `≤ 2 * δ` bounds since both terms are nonnegative).  
   **Concrete fix:** Strengthen the objective-error conjunct to `|a| ≤ δ` (or `-δ ≤ a ∧ a ≤ δ`) in `le_and_mul_le_two_mul_of_add_mul_le`, `|f y - p| ≤ δ` in `sub_le_and_mul_infeasibility_le` (optionally also `ρ₁ * infeasibility g y + ρ₂ * ‖r‖ ≤ 2 * δ`), `|f x̄ - p| ≤ B` in `average_le`, `average_le_of_slater`, and `partialAverage_le_of_slater`, and `|f x̄ - p| ≤ ε` in `partialAverage_le_of_le`.

2. **Location:** [FINDINGS.md](FINDINGS.md#L507-L514) (entry on Beck, Theorems 3.60, 8.46 and 8.48)  
   **Severity:** documentation  
   **What is wrong:** The entry says: *"Theorem 3.60 allows `ρ₁ = 0` if the multiplier is `0`, and in (8.79) and (8.87) `α = 0` if the Slater point is itself a solution. There is then no bound on the violation: for `f = 0` every point minimizes `f`."*  
   The second sentence is right for Theorem 3.60 when `ρ₁ = 0` (if `f = 0`, `μ = 0`, `ρ₁ = 0`, any infeasible `y` satisfies `f y - p + 0 · ‖(g y)₊‖ = 0 ≤ δ` with arbitrarily large violation), but misleading when applied to Theorems 8.46 and 8.48: when `α = 0` (e.g. `f = 0`), the dual subgradient method **does** bound the constraint violation (as the very next sentence points out, any `c > 0` gives an `O(log N / √N)` or `O(1 / √k)` bound on `‖(g x̄)₊‖`); only Beck's printed formula dividing by `α` divides by zero. Also, in Theorem 3.60 the same remark applies to `ρ₂ = 0` when the equality multiplier `ν = 0`.  
   **Concrete fix:** Separate the two cases in `FINDINGS.md`: explain that in Theorem 3.60 the hypotheses allow `ρ₁ = 0` (when `μ = 0`) or `ρ₂ = 0` (when `ν = 0`), in which case the penalized hypothesis places no bound on the corresponding violation (e.g. `f = 0`, `ρ₁ = 0`); and that in Theorems 8.46 and 8.48, when `α = 0` (the Slater point is itself a solution), the printed violation bound divides by `0` even though any choice `c > 0` with `c ≥ α` still yields a valid violation bound.

3. **Location:** [DESIGN.md](DESIGN.md#L244-L247)  
   **Severity:** documentation  
   **What is wrong:** Line 246 states `dualFunction f g X : EuclideanSpace ℝ ι → EReal`, whereas in [LagrangeDual.lean](ConvexAnalysis/LagrangeDual.lean#L183) `dualFunction f g X` actually has type `(ι → ℝ) → EReal` (matching `nlpDual`).  
   **Concrete fix:** Replace `dualFunction f g X : EuclideanSpace ℝ ι → EReal` with `dualFunction f g X : (ι → ℝ) → EReal` in `DESIGN.md`.

4. **Location:** [DualSubgradient.lean](ConvexAnalysis/DualSubgradient.lean#L197-L352) (`add_sum_mul_le`, `two_mul_sum_le`, `sub_add_mul_infeasibility_le`, `sub_add_mul_infeasibility_le_of_const`, `sub_add_mul_infeasibility_le_of_normalized`)  
   **Severity:** missing generality or API  
   **What is wrong:** All five theorems assume `hp : IsGLB (f '' {y ∈ X | ∀ i, g i y ≤ 0}) p`, even though their proofs never use the lower-bound half of `IsGLB` — they only use weak duality `f (x k) + ∑ i, l k i * g i (x k) ≤ p`. Consequently, a user cannot compare `f x̄` against an arbitrary feasible point `y` (as requested in `research/m21/package-C.md`: *"compare with every feasible point if possible"*) without first proving `IsGLB` for the problem. Note that the feasible-point form `hy : y ∈ X`, `hgy : ∀ i, g i y ≤ 0` (comparing with `f y`) is strictly more general and implies the `IsGLB` form in two lines via `hp.2`, or alternatively `sub_add_mul_infeasibility_le` can take `hp : ∀ k, f (x k) + ∑ i, l k i * g i (x k) ≤ p` (or `hp : ∀ μ ≥ 0, dualFunction f g X μ ≤ p`), which covers both every feasible `f y` and the infimum `p`.  
   **Concrete fix:** Either parameterize `two_mul_sum_le` and `sub_add_mul_infeasibility_le` (and its `_of_const` / `_of_normalized` corollaries) by any `p` with `∀ k, f (x k) + ∑ i, l k i * g i (x k) ≤ p` (providing `add_sum_mul_le` for `IsGLB` and `add_sum_mul_le_of_feasible` for any feasible `y`), or provide feasible-point versions comparing with `f y` and derive the `IsGLB` versions from them.

5. **Location:** [ProjectedSubgradient.lean](ConvexAnalysis/ProjectedSubgradient.lean#L1233-L1247) (`projectedSubgradient_bestValue_sub_le_of_bounded`)  
   **Severity:** documentation  
   **What is wrong:** The docstring says: *"let `‖a - b‖² ≤ 2 Θ` for `a, b ∈ C`, `‖u n‖ ≤ G` for `n ≤ k`, `k ≥ 1`, and let the steps satisfy `t n ‖u n‖ ≤ √(2 Θ) / √(n + 1) ≤ G t n`, as `t n = √(2 Θ) / (G √(n + 1))` and `t n = √(2 Θ) / (‖u n‖ √(n + 1))` do."*  
   Two inaccuracies: (a) `‖u n‖ ≤ G` is not a hypothesis of the theorem (only `0 ≤ G` and the two step inequalities `ht₁`, `ht₂` are); (b) the second step rule `t n = √(2 Θ) / (‖u n‖ √(n + 1))` only satisfies `ht₂` when `u n ≠ 0` (for `u n = 0`, Lean's division by `0` gives `t n = 0`, violating `ht₂` when `Θ > 0`; a fallback such as `√(2 Θ) / (G √(n + 1))` is needed when `u n = 0`, as in `projectedSubgradient_centerMass_le_of_mul_norm_eq_inv_sqrt` and `normalizedDualStep`).  
   **Concrete fix:** Rewrite the docstring to drop `‖u n‖ ≤ G` from the stated hypotheses and note that both step rules satisfy `ht₁`, `ht₂` when `‖u n‖ ≤ G` (taking e.g. `t n = √(2 Θ) / (G √(n + 1))` if `u n = 0`).

6. **Location:** [IncrementalSubgradient.lean](ConvexAnalysis/IncrementalSubgradient.lean#L160-L194) (`sub_le_mul_norm_sub_of_norm_le`, `IsIncrementalSubgradientRun.mem`, `IsIncrementalSubgradientRun.norm_le_of_lipschitzWith`)  
   **Severity:** missing generality or API  
   **What is wrong:** The module docstring explains that Beck's Assumption 8.38 (a uniform subgradient bound on `C`) implies both hypotheses `hL` and `hf` of `section Bounds`. However:
   - To deduce `hL : ∀ k i, ‖u k i‖ ≤ L (e k i)` from a subgradient bound on `C`, a caller needs `z k i.castSucc ∈ C`, but there is no public `IsIncrementalSubgradientRun.mem_subiterate` lemma (`∀ k i, z k i ∈ C` is only proved privately inside `exists_isIncrementalSubgradientRun`).
   - `sub_le_mul_norm_sub_of_norm_le` requires a global subgradient `HasSubgradientAt (fun y ↦ (f y : EReal)) v x`, whereas for `w ∈ C` (the form `hf` needs) a subgradient in `∂(f + ι_C) x` already suffices by `sub_le_inner_of_hasSubgradientAt_coe_add_convexIndicator`.
   - `norm_le_of_lipschitzWith` requires `LipschitzWith (K i) (f i)` on all of `H`, whereas `LipschitzOnWith (K i) (f i) U` on an open set `U ⊇ C` (Beck's setting `C ⊆ int (dom f_i)`) already suffices via `LipschitzOnWith.norm_le_of_hasSubgradientAt`.  
   **Concrete fix:** Add `IsIncrementalSubgradientRun.mem_subiterate : ∀ k i, z k i ∈ C`; optionally add a `C`-local version of `sub_le_mul_norm_sub_of_norm_le` (for `f + ι_C` and `w ∈ C`) and generalize `norm_le_of_lipschitzWith` (or add a `_of_lipschitzOnWith` companion) to an open set `U ⊇ C`.

7. **Location:** [DualSubgradient.lean](ConvexAnalysis/DualSubgradient.lean#L321-L325) (`sub_add_mul_infeasibility_le_of_normalized`) and [DualSubgradient.lean](ConvexAnalysis/DualSubgradient.lean#L418-L423) (`norm_le_of_slater`)  
   **Severity:** documentation  
   **What is wrong:** Both docstrings write `h n` (and `h 0`) for the step-length sequence whose Lean parameter is `η`, while `h` is the `IsDualSubgradientRun` hypothesis.  
   **Concrete fix:** Replace `h n` / `h 0` by `η n` / `η 0` in the docstrings of `sub_add_mul_infeasibility_le_of_normalized` and `norm_le_of_slater` (and in `Implementation notes`, line 63, if desired for consistency).

8. **Location:** [DualSubgradient.lean](ConvexAnalysis/DualSubgradient.lean#L301-L319) (`sub_add_mul_infeasibility_le_of_const`)  
   **Severity:** missing generality or API  
   **What is wrong:** Unlike `average_le` and `average_le_of_slater` right below it (which use `(range N).centerMass t x`), `sub_add_mul_infeasibility_le_of_const` writes `(Finset.Ico 0 N).centerMass t x`. Moreover, since `t k = τ > 0` is constant, `(range N).centerMass t x` is simply the unweighted mean `(N : ℝ)⁻¹ • ∑ n ∈ range N, x n` (compare `mirrorDescent_average_sub_le_of_const` in `MirrorDescent.lean`).  
   **Concrete fix:** Use `(range N).centerMass t x` (or the unweighted average `(N : ℝ)⁻¹ • ∑ n ∈ range N, x n`) in `sub_add_mul_infeasibility_le_of_const` for consistency with `average_le` and `MirrorDescent.lean`.

9. **Location:** [ProjectedSubgradient.lean](ConvexAnalysis/ProjectedSubgradient.lean#L153-L156) (`## References`)  
   **Severity:** citation  
   **What is wrong:** `Theorem 8.30` was added to the module (`projectedSubgradient_bestValue_sub_le_of_bounded`) and to `## Main statements`, but was not added to the parenthetical list of Beck Section 8.2 results in `## References` (`(Lemmas 8.11, 8.24, 8.27, Remarks 8.10, 8.14, Theorems 8.13, 8.17, 8.25, 8.28, 8.31)`).  
   **Concrete fix:** Add `8.30` to the list of Theorems in `## References`.

10. **Location:** [FINDINGS.md](FINDINGS.md#L375-L383) (entry on Beck, Lemma 8.27) and [FINDINGS.md](FINDINGS.md#L1151-L1163) (entry on incremental and dual methods)  
    **Severity:** documentation  
    **What is wrong:**
    - For **Beck, Lemma 8.27**: the tone is fair and proportional ("In all uses in the book `D` is a squared distance or a similar nonnegative number, so no theorem is affected"), and if Beck indeed prints `D ∈ ℝ`, the statement is literally false as stated. Still, placing an omitted-nonnegativity slip in an arithmetic helper under the top-level `## Statements that are false as stated` gives it heavy visual weight next to substantive theorem failures (like Bolte–Pauwels Theorem 9 or NW Theorem 6.6); marking it explicitly as an omitted sign hypothesis (or placing it in `## Gaps and slips in proofs`, like Beck Theorem 8.31) would keep the section's weight calibrated. Also, the `Lean:` line does not link `mul_add_sum_div_le_of_inv_sqrt` (which proves part (a) for `D ≥ 0`), and if sharp thresholds are noted, part (a) actually holds for `D ≥ -1` (since `log N ≥ 0` for `N ≥ 1`).
    - On line 1157 (`## Weaker hypotheses than in the source`): *"The bounds for the dual method ... hold for all nonnegative steps over any range of iterates"* overstates slightly — `sub_add_mul_infeasibility_le` and `infeasibility_centerMass_le` hold for all nonnegative steps over any range, whereas `average_le_of_slater` and `partialAverage_le_of_slater` are for `1 / √(n + 1)`-normalized steps over `range N` and `Ico ((k + 1) / 2) (k + 1)`.  
    **Concrete fix:** In the Lemma 8.27 entry, link `mul_add_sum_div_le_of_inv_sqrt` as well, and consider either moving the entry to `## Gaps and slips in proofs` or labeling it as a minor omitted-sign slip (like `NW, Exercise 9.13`). On line 1157, write *"the basic bound holds for all nonnegative steps over any range of iterates"*.

11. **Location:** [ProjectedSubgradient.lean](ConvexAnalysis/ProjectedSubgradient.lean#L1244) (`projectedSubgradient_bestValue_sub_le_of_bounded`) and [IncrementalSubgradient.lean](ConvexAnalysis/IncrementalSubgradient.lean#L289) (`IsIncrementalSubgradientRun.bestValue_sub_le_of_bounded`)  
    **Severity:** missing generality or API  
    **What is wrong:** Both theorems take `hΘ : ∀ a ∈ C, ∀ b ∈ C, ‖a - b‖ ^ 2 ≤ 2 * Θ`, even though their proofs only ever evaluate `hΘ` with `b = y` (the fixed comparison point). Requiring `∀ a ∈ C, ‖a - y‖ ^ 2 ≤ 2 * Θ` is strictly weaker and allows `Θ` to be up to 4× smaller when `y` is central in `C` (while still being implied immediately by a diameter bound on `C`).  
    **Concrete fix:** Consider relaxing `hΘ` to `∀ a ∈ C, ‖a - y‖ ^ 2 ≤ 2 * Θ` (this is minor; keeping the diameter form is also reasonable if matching Beck's `Θ` is preferred).

12. **Location:** [LagrangeDual.lean](ConvexAnalysis/LagrangeDual.lean#L282-L290) (`exists_multiplier_norm_le_of_slater`)  
    **Severity:** missing generality or API  
    **What is wrong:** `sum_le_div_of_le_dualFunction` proves the sharper `ℓ₁` bound `∑ i, μ i ≤ (f z - p) / β`, but `exists_multiplier_norm_le_of_slater` discards it and exposes only `‖μ‖ ≤ (f z - p) / β`.  
    **Concrete fix:** Minor — either also return `∑ i, μ i ≤ (f z - p) / β` or add `exists_multiplier_sum_le_of_slater` if `ℓ₁` bounds are wanted later (the `ℓ₂` bound follows immediately from `norm_le_sum_of_nonneg`).

---

### Unverified items (require checking against the reference texts)

The following bibliographic/text-matching claims could not be verified without the reference books/papers and are marked **unverified**:
- **[Beck, Lemma 8.27]**: that Beck literally states `D ∈ ℝ` (without `D ≥ 0`), and that the printed expressions are `(D + 1 + log(k + 1)) / √(k + 1)` for `k ≥ 1` in (a) and `4 (D + log 3) / √(k + 2)` for `k ≥ 2` with `⌈k / 2⌉ ≤ n ≤ k` in (b).
- **[Beck, Theorems 3.60, 8.46, 8.48]**: that Beck literally writes `ρ₁ ≥ 2 ‖λ*‖` (allowing `ρ₁ = 0`) in Theorem 3.60, divides by `α = (f(x̄) - f*) / β` without assuming `α > 0` in (8.79) and (8.87), and omits or includes the lower bound `-δ ≤ f(x) - f*` in Theorem 3.60 / 8.46 / 8.48 / Corollary 8.49.
- **[Beck, Theorems 8.30, 8.40 (b), Lemma 8.45, Lemma 8.47, Theorem 8.48, Corollary 8.49, Assumption 8.38, Example 8.50, (8.90), Section 8.5.4]**: exact numbering, constants (`2 (1 + log 3) G √(2 Θ) / √(k + 2)`, `2 (2 + log 3) m L √Θ / √(k + 2)`, `(‖λ a‖ + ρ)^2`, `2 L ((M + 2 c)^2 + log 3) / √(k + 2)`), and matrix entries of `(8.90)` in `verify/NonVacuity.lean` (note that the second row `-2 y₂ ≤ 2` of `dsA` is slack everywhere on the simplex; self-consistent in Lean, unverified against `(8.90)` in Beck).
- **[NedicOzdaglar2009]** (March 2007 report on Optimization Online): numbering of Proposition 1 (a) and Lemma 3.
- **[Bertsekas2015]**: numbering of (3.4) and Proposition 3.1.
- **ReasBook comparisons** (`v4.30.0`): claims about which results ReasBook formalizes and under what hypotheses.

---

### Other checks passed

- **Duplication:** No unnecessary duplication with `ProjectedSubgradient.lean`, `MirrorDescent.lean`, `BestValue.lean`, `KKT.lean`, or `Simplex.lean`. `Sensitivity.lean` was cleanly refactored so `convexFun_neg_nlpDual` delegates to `convexFun_neg_dualFunction` via `nlpDual_eq_dualFunction`.
- **Examples:** Both `isDualSubgradientRun_simplexLP` (`exists_isDualSubgradientRun_simplexLP`) and `isDualSubgradientRun_network` correctly solve the Lagrangian minimization subproblems and match the multiplier updates. All concrete witnesses in [NonVacuity.lean](verify/NonVacuity.lean#L17537-L17755) check out.
- **Formatting & copyright:** All lines in the changed Lean files are ≤ 100 characters, every public declaration has a docstring, doc-gen4 citation links and `docs/references.bib` entries are well formed, and prose is original with no close paraphrasing or book-copying issues.
