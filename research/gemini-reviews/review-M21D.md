### Overall verdict

**No Lean statement in commit `eaca195` is false or vacuous.**

Summary of verification across the five focus areas:

1. **Statements, signs, indices, and constants (`DualProximalGradient.lean`, `DualProximalGradientExamples.lean`)**:
   - The dual objective `fenchelDual f g A w = -f* (A† w) - g* (-w)`, the smooth part `F w = f* (A† w)` with gradient `A u` (`A† v ∈ ∂f u`), and the primal-form step `dualProxStep g A L v u = v - L⁻¹ • A u + L⁻¹ • prox (L * g) (A u - L • v)` are sign-consistent and match `proxGradStep` on `F + g*(-·)` with step `L⁻¹`.
   - `IsDualProxGradRun` and `IsFastDualProxGradRun` accurately encode DPG and FDPG in primal form; the index shift (`k + 1` here vs. `k ≥ 1` in Beck) is consistent across `fenchelDual_le`, `norm_sub_sq_le`, and the examples, and `exists_isDualProxGradRun` / `exists_isFastDualProxGradRun` witness existence of runs from every starting point.
   - All recomputed constants match:
     - DPG dual: `L ‖y 0 - z‖² / (2 (k + 1))`; DPG primal: `L ‖y 0 - ys‖² / (σ (k + 1))`.
     - FDPG dual: `2 L ‖y 0 - z‖² / (k + 2)²`; FDPG primal: `4 L ‖y 0 - ys‖² / (σ (k + 2)²)`.
     - Several terms (`L = p / σ`): `4 p ∑ ‖y 0 i - ys i‖² / (σ² (k + 2)²)`.
     - Two terms (`L = σ⁻¹`, `A = id`): `4 ‖y 0 - ys‖² / (σ² (k + 2)²)`.
     - Graph TV (`‖D‖² ≤ 2 m`, `‖ys‖² ≤ |κ| τ²`, `y 0 = 0`): `L |κ| τ² / (n + 1)` (DPG), `4 L |κ| τ² / (n + 2)²` (FDPG); path (`m = 2`, `L = 4`, `|κ| = N`): `4 N τ² / (n + 1)` and `16 N τ² / (n + 2)²`.
     - Two-matching TV (`D' D'† = 2 I`, so `‖D'† ys‖² = 2 ‖ys‖² ≤ 2 |κ'| τ²`): `8 |κ'| τ² / (n + 2)²`; path with even edges in `g 0` and odd edges in `g 1` (`|{e : Fin N // e % 2 = 1}| = ⌊N / 2⌋ ≤ N / 2`): `4 N τ² / (n + 2)²` for all `N : ℕ` (including `N = 0, 1`).
   - Strong duality without qualification (`StrongConvexFun.exists_iSup_fenchelDual_eq`), primal convergence without a dual solution (`IsDualProxGradRun.tendsto`, `IsFastDualProxGradRun.tendsto`), and the `verify/NonVacuity.lean` witnesses are sound.
2. **`SeparableSum.lean` and modified files**:
   - All theorems handle empty index types `ι` correctly (since `PiLp 2 E` is a subsingleton with `0` and empty sums are `0`) and respect `EReal` bottom-value semantics.
   - None of the statements in `ProxActivation.lean`, `LegendreExamples.lean`, or the two lemmas moved from `EquilibriumNetwork.lean` to `Prox.lean` changed signature.
   - However, `hbot` in `hasSubgradientAt_sum_piLp_iff` is redundant (Finding 3).
3. **Examples (`DualProximalGradientExamples.lean`)**:
   - A dual solution truly exists for every nonempty polyhedron in every Hilbert space (`exists_dual_projection_polyhedron`), via finite-family Farkas / `normalCone_polyhedron` (`PolyhedralDuality.lean`).
   - In `section Intersection`, `hcl : ∀ i, IsClosed (C i)` is genuinely required both for `LowerSemicontinuous (convexIndicator (C i))` (needed for Moreau decomposition / `prox` existence on each `C i` and zero duality gap) and for `isClosed_iInter hcl` (existence of the projection onto `⋂ i, C i`).
   - For graphs, `sum_edge_sub_sq_le` handles parallel edges, self-loops (contributing 2 to degree), and empty edge/vertex sets properly, and the bound `2 m` is asymptotically tight on paths (`m = 2`) and grids (`m = 4`).
4. **Unverified against the books**:
   - All exact theorem, lemma, remark, equation, section, example, and algorithm numbers cited from `[Beck]`, `[BC]`, and `[R]` (including the printed-index slip reported in `FINDINGS.md` for Beck (12.31), and whether Beck's Algorithms 1–2 and 6–7 are printed in simplified projected-gradient form vs. unsimplified `dualProxStep` form) are **unverified** without the books.
   - Verbatim prose overlap against reference PDFs (`tools/text_overlap.py`) is **unverified**; by inspection the docstrings and Markdown prose read as original phrasing in the library's own style.

---

### Findings

1. **[SriQualification.lean](ConvexAnalysis/SriQualification.lean#L848-L850), `subdifferential_sum_univ_of_intrinsicInterior`**
   - **Severity**: documentation / citation
   - **What is wrong**: The docstring contains garbled text: `there for proper convex X finite index type.` In addition, the citation `[R, Theorem 23.8][R]` has no `book_index.py` relation tag (`special case of`), even though this theorem assumes `LowerSemicontinuous` whereas Rockafellar's Theorem 23.8 does not (for proper convex functions).
   - **Concrete fix**: Rewrite the docstring to e.g. `/** **Sum rule for a finite family in finite dimension** (special case of [R, Theorem 23.8][R], which needs no lower semicontinuity for proper convex functions): for convex lower semicontinuous `f i` on a finite-dimensional space whose domains have a common relative interior point, `∂(∑ i, f i) x = ∑ i, ∂(f i) x`. */`

2. **[DualProximalGradient.lean](ConvexAnalysis/DualProximalGradient.lean#L364-L386), `exists_isMaxOn_fenchelDual_of_zero_mem_strongRelativeInterior` and `exists_isMaxOn_fenchelDual_of_intrinsicInterior`**
   - **Severity**: documentation / missing generality or API
   - **What is wrong**:
     1. The docstring of `exists_isMaxOn_fenchelDual_of_zero_mem_strongRelativeInterior` states `for proper lower semicontinuous convex f and g`, but the Lean statement does not assume `IsProper f` or `IsProper g`.
     2. The docstring claims `more general than [Beck, Theorem 12.2][Beck]`, but the conclusion is only `∃ w, IsMaxOn (fenchelDual f g A) univ w` (dual attainment), discarding the zero-duality-gap equality `fenchelDual f g A w = ⨅ x, f x + g (A x)` that `hw` in the proof already gives. Without strong convexity of `f`, `IsMaxOn` alone does not imply strong duality. (By contrast, `exists_isMaxOn_fenchelDual_of_intrinsicInterior` accurately says `the attainment part of [Beck, Theorem 12.2][Beck]`.)
   - **Concrete fix**: Either strengthen both conclusions to `∃ w, IsMaxOn (fenchelDual f g A) univ w ∧ fenchelDual f g A w = ⨅ x, f x + g (A x)` (one-line proof change using `hw`), or remove `proper` and add `the attainment part of` to the docstring of `exists_isMaxOn_fenchelDual_of_zero_mem_strongRelativeInterior`.

3. **[SeparableSum.lean](ConvexAnalysis/SeparableSum.lean#L121-L125) and [LegendreExamples.lean](ConvexAnalysis/LegendreExamples.lean#L115-L119), `hasSubgradientAt_sum_piLp_iff`**
   - **Severity**: missing generality or API (redundant hypothesis)
   - **What is wrong**: `hasSubgradientAt_sum_piLp_iff` takes `(hbot : ∀ i x, ⊥ < f i x)`, which is completely redundant. In the `←` direction `hasSubgradientAt_sum_piLp` does not use `hbot`. In the `→` direction, `h : HasSubgradientAt (fun y ↦ ∑ i, f i (y i)) u x` implies `⊥ < ∑ j, f j (x j)` (hence `∀ j, ⊥ < f j (x j)` via `WithBot.bot_lt_sum_iff`), and for any `i` and `z : E i`, setting `y = x + PiLp.single 2 i (z - x i)` gives `⊥ < ∑ j, f j (y j) = f i z + ∑ j ≠ i, f j (x j)` (by `h.isProper.bot_lt y`), forcing `⊥ < f i z`.
   - **Concrete fix**: Derive `hbot : ∀ i z, ⊥ < f i z` inside the `→` branch and drop the `hbot` parameter from `hasSubgradientAt_sum_piLp_iff` (and update its docstring accordingly; `hasSubgradientAt_sum_apply_euclideanSpace_iff` in `LegendreExamples.lean` can keep or drop `hbot` depending on backwards-compatibility preference).

4. **[DualProximalGradientExamples.lean](ConvexAnalysis/DualProximalGradientExamples.lean#L341-L380), `projection_iInter_rate`**
   - **Severity**: missing generality or API (naming inconsistency and missing unaccelerated counterpart)
   - **What is wrong**: Every other pair of methods in `DualProximalGradientExamples.lean` uses the bare name for DPG and `_fast` for FDPG (`projection_polyhedron_rate` / `_fast`, `projection_iInter_tendsto` / `_fast`, `tv_denoising_rate` / `_fast`, `tv_denoising_path_rate` / `_fast`). Here `projection_iInter_rate` is actually the **fast** (FDPG) method, and there is no unaccelerated DPG rate theorem for projections onto intersections (Beck's Algorithm 3).
   - **Concrete fix**: Rename `projection_iInter_rate` to `projection_iInter_rate_fast`, and add the unaccelerated `projection_iInter_rate` for DPG with bound `L * (∑ i, ‖y 0 i - ys i‖ ^ 2) / (n + 1)` (the proof is ~15 lines using `isDualProxGradRun_diagCLM_iff` and `IsDualProxGradRun.norm_sub_sq_le`).

5. **[DualProximalGradient.lean](ConvexAnalysis/DualProximalGradient.lean#L415-L440), `ConvexFun.prox_inv_mul_fenchelConjugate_neg`**
   - **Severity**: proof simplification (duplication with `ProxCalculus.lean`)
   - **What is wrong**: The 20-line proof re-proves scaled Moreau decomposition and reflection from subgradient inequalities, even though `DualProximalGradient.lean` already imports `ProxCalculus.lean`, which provides both `ConvexFun.prox_comp_neg` and `ConvexFun.prox_const_mul_fenchelConjugate`.
   - **Concrete fix**: Replace the proof by applying `ConvexFun.prox_comp_neg` to `fun w ↦ ((L⁻¹ : ℝ) : EReal) * fenchelConjugate g w` followed by `hg.prox_const_mul_fenchelConjugate hglsc hgp (inv_pos.2 hL)` and simplifying `-(v - L⁻¹ • a)` and `L • (-(v - L⁻¹ • a)) = a - L • v`.

6. **[DualProximalGradient.lean](ConvexAnalysis/DualProximalGradient.lean#L155-L179), `StrongConvexFun.add_convexFun`**
   - **Severity**: missing generality or API
   - **What is wrong**: Placed in `section Maximizer` under `[InnerProductSpace ℝ H]`, even though `StrongConvexFun` and `ConvexFun` are defined for arbitrary normed spaces (`UniformConvexFun.lean`) and the proof never uses the inner product. It also sits alongside `StrongConvexFun.coe_add` in `StronglyConvexFista.lean` rather than in `UniformConvexFun.lean`.
   - **Concrete fix**: Move `StrongConvexFun.add_convexFun` (or a more general `StrongConvexFun.add` with moduli `m₁ + m₂`) to `UniformConvexFun.lean` on `[NormedAddCommGroup E] [NormedSpace ℝ E]` (or add `omit [InnerProductSpace ℝ H]` with `[NormedSpace ℝ H]` if kept here).

7. **[DualProximalGradient.lean](ConvexAnalysis/DualProximalGradient.lean#L965-L989), `IsFastDualProxGradRun.norm_sub_sq_le_sum`**
   - **Severity**: missing generality or API
   - **What is wrong**: Hardcodes `L = Fintype.card ι / σ`, forcing `[Nonempty ι]` and preventing reuse when a user takes a larger `L ≥ Fintype.card ι / σ` (for example, `projection_iInter_rate` in `DualProximalGradientExamples.lean` takes arbitrary `L ≥ Fintype.card ι` and therefore cannot call `norm_sub_sq_le_sum`, duplicating the `norm_sub_sq_le` + `PiLp.norm_sq_eq_of_L2` boilerplate).
   - **Concrete fix**: Either generalize `norm_sub_sq_le_sum` to take `(hL0 : 0 < L) (hL : Fintype.card ι / σ ≤ L)` with conclusion `4 * L * (∑ i, ‖y 0 i - ys i‖ ^ 2) / (σ * ((k : ℝ) + 2) ^ 2)` (keeping the `L = p / σ` corollary if desired), or have `projection_iInter_rate` specialize it.

8. **[DualProximalGradientExamples.lean](ConvexAnalysis/DualProximalGradientExamples.lean#L196-L253), `projection_polyhedron_rate` and `projection_polyhedron_rate_fast`**
   - **Severity**: documentation / missing generality or API
   - **What is wrong**:
     1. The docstring of `projection_polyhedron_rate` says `satisfies ‖x (n + 1) - P_S d‖² ≤ L ‖y 0 - ys‖² / (n + 1)`, while the theorem concludes `‖x (n + 1) - xs‖ ^ 2 ≤ ...` without concluding `prox (convexIndicator S) d = xs` (unlike `projection_iInter_rate`, which returns `prox (convexIndicator (⋂ i, C i)) d = xs ∧ ∀ n, ...`).
     2. In `hy`, the dual step is written in the unsimplified form `y n k - L⁻¹ * ⟪a k, x n⟫ + L⁻¹ * min (⟪a k, x n⟫ - L * y n k) (β k)`, which for `L > 0` simplifies algebraically to `min 0 (y n k - L⁻¹ * (⟪a k, x n⟫ - β k))` (the projected gradient step onto the nonpositive orthant). Likewise, in `tv_denoising_rate` / `tv_denoising_path_rate`, `y n e - L⁻¹ * δ + L⁻¹ * softThreshold (L * τ) (δ - L * y n e)` simplifies to clamping onto `[-τ, τ]`: `max (-τ) (min τ (y n e - L⁻¹ * δ))`. (Which form Beck prints in Algorithms 1–2 and 6–7 is **unverified**.)
   - **Concrete fix**: Either conjoin `prox (convexIndicator {x | ∀ k, ⟪a k, x⟫_ℝ ≤ β k}) d = xs` to the conclusions of `projection_polyhedron_rate{,_fast}` (a ~4-line proof from `hys`, `hc`, `hxs`, `hxd` via `prox_convexIndicator_eq_of_inner_le`) or reword the docstring to refer to `xs` (= `P_S d`). Optionally add lemmas showing the equivalence of the unsimplified step with `min 0 (...)` and `max (-τ) (min τ (...))` if users want to run the simplified formulas directly.

9. **[DualProximalGradientExamples.lean](ConvexAnalysis/DualProximalGradientExamples.lean#L533-L538), `norm_edgeDiffCLM_sq_div_one_le`**
   - **Severity**: missing generality or API (fact hidden in private lemma)
   - **What is wrong**: The operator norm bound `‖edgeDiffCLM a b‖ ^ 2 ≤ 2 * m` is hidden inside the private lemma `norm_edgeDiffCLM_sq_div_one_le`, whereas `norm_diagCLM_sq_le` in `DualProximalGradient.lean` is public. Also in `tv_denoising_path_rate_two` (line 795), the hypothesis `hg : ∀ r, g r = ...` asks for an equality for all `r : ℕ`, although only `g 0` and `g 1` are used (contrast `tv_denoising_rate_two`, which takes `hg₁` and `hg₂`).
   - **Concrete fix**: Expose a public `theorem norm_edgeDiffCLM_sq_le` (`‖edgeDiffCLM a b‖ ^ 2 ≤ 2 * m`). Optionally replace `g : ℕ → ...` / `hg : ∀ r, ...` in `tv_denoising_path_rate_two` by two functions `g₀ g₁` matching `tv_denoising_rate_two`.

10. **[ProxCalculus.lean](ConvexAnalysis/ProxCalculus.lean#L390-L393), `ConvexFun.prox_comp_of_comp_adjoint_eq_smul`**
    - **Severity**: citation / documentation
    - **What is wrong**: The docstring reads `[BC, Proposition 24.14][BC] ([Beck, Theorem 6.15][Beck] with a shift)`. First, `with a shift` reads ambiguously as if this lemma had a shift, whereas Beck's Theorem 6.15 has a shift `b` (`f (L x + b)`) and this lemma is the `b = 0` special case (unverified). Second, `AGENTS.md` specifies using `special case of` directly before a citation so `site/book_index.py` tags it.
    - **Concrete fix**: Change `([Beck, Theorem 6.15][Beck] with a shift)` to `(special case of [Beck, Theorem 6.15][Beck], which also allows a shift)`.

11. **[FINDINGS.md](FINDINGS.md#L515-L518) and [FINDINGS.md](FINDINGS.md#L1171-L1178)**
    - **Severity**: documentation
    - **What is wrong**:
      1. At line 515, the slip in Beck Example 12.22 (12.31) (unverified) is placed in `FINDINGS.md` right before Beck Example 9.17 (out of chapter order) and is not noted in the module docstring of `DualProximalGradientExamples.lean` or in `ROADMAP.md` (compare `AGENTS.md`, Workflow 5).
      2. At line 1173, `even if the dual problem has no solution, for example for projections onto two discs that touch` is slightly imprecise: for two tangent discs `B((±1, 0), 1)` meeting at `0`, `N_{C₁}(0) + N_{C₂}(0)` is the horizontal axis, so a dual solution still exists whenever `d` lies on the line through the centers (`d 1 = 0`) and fails to exist when `d 1 ≠ 0`.
    - **Concrete fix**: Move the Beck Example 12.22 entry into chapter order in `FINDINGS.md` and note it briefly in `DualProximalGradientExamples.lean` and `ROADMAP.md`; clarify line 1173 as `for projections onto two discs that touch from a point off the line through their centers`.
