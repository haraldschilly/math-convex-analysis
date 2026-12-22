### Overall verdict

**No Lean statement in work package M18-I is false or vacuous.** All theorems are mathematically sound, faithful to the results they cite, and non-vacuous (with concrete instantiations in `verify/NonVacuity.lean`).

All definitions (`IsComplementaritySolution`, `IsRegularLRCP`, `IsValueFunction`, `bendersPolyhedron`, `bendersBase`, `bendersCut`, `bendersRhs`, `uniformInterpolant`, `pardalosRosenEta`, `partialBoxBound`) are faithful:
- Real `sInf` junk values are properly handled throughout: `concaveOn_sInf_image` restricts to `{x ∈ X | BddBelow (φ x '' Y)}` with `Y.Nonempty`; `convexOn_sInf_image_fiber` restricts to `Prod.fst '' Ω` with fibrewise `BddBelow`; `forall_le_add_smul_iff`, `IsValueFunction`, `le_add_of_isLeast_relaxed`, `isLeast_pcp_iff`, and the Benders description avoid `sInf` entirely; `partialBoxBound` returns the junk value `0` on empty boxes or unbounded-below fibres, but every theorem using it guards both nonemptiness (`hz` / `h.point_mem`) and `BddBelow ((fun z ↦ g z.2) '' Ω)`.
- `bendersPolyhedron`, `bendersBase`, and `setOf_exists_eq_relaxedSet_bendersCut` even remain exact when `bendersPolyhedron B d = ∅` (inner LP unbounded below).
- `uniformInterpolant` handles the right endpoint `t = β` cleanly via `secant_left`, and `uniformInterpolant_eq_secant` / `uniformInterpolant_one` verify agreement on every closed cell.

---

### Verification of literature claims (`FINDINGS.md` and module docstrings)

- **Horst–Tuy, Proposition IX.4 and Algorithm IX.4** (`FINDINGS.md`, `SpecialConcaveProblems.lean`):
  - *Mathematics (verified):* The counterexample `min x y - y` over `x, y ≥ 0` (`f(x) = inf_{y ≥ 0} (x - 1) y`, `x⁰ = 0`, `u = 1`) is completely right: every slope `r(y) u = y` is nonnegative, yet `f(θ) = -∞` for all `θ ∈ [0, 1)` (in particular `f(0) = -∞`), so `f` is not bounded below on `{0 + θ · 1 | θ ≥ 0}`. Adding `f(x⁰) > -∞` repairs the equivalence (`forall_le_add_smul_iff`). Likewise, if an outer approximation algorithm for unbounded `X, Y` tests boundedness only via `inf_{y ∈ Y} r(y) u ≥ 0` on extreme directions `u` and concludes that `min_{y ∈ Y} F(x^k, y)` must be solvable at the vertex `x¹ = 0`, that deduction fails on this example and is repaired by checking finiteness of the inner LP over `Y`.
  - *Book text (**unverified**):* Whether [HT, p. 463] omits `f(x⁰) > -∞` in Proposition IX.4 and whether Algorithm IX.4 Step 2a literally accepts `x¹ = 0` and claims the LP over `Y` "must be solvable" without checking finiteness requires the book.
- **Horst–Tuy, Proposition IX.2** (`FINDINGS.md`, `SpecialConcaveProblems.lean`):
  - *Mathematics (verified):* Right. Replacing `inf_Y` by `min_{V(Y)}` requires `F(x, ·)` to stay bounded below on `Y` for `x` near `x̄`; uniqueness of `ȳ` gives strict positivity on nonzero recession directions, which persists on a neighborhood of `x̄` by compactness of the unit sphere.
  - *Book text (**unverified**):* Whether [HT, p. 450] omits the boundedness-below check in its proof.
- **Horst–Tuy, Proposition IX.6** (`FINDINGS.md`):
  - *Mathematics (verified):* Right. The feasible set `{x ≥ 0 | h(x) ≥ 0}` can be unbounded (e.g., `M = I`, `q = (-1, 1)`), so the compact minimum principle does not suffice and an unbounded minimum principle is needed.
  - *Book text (**unverified**):* Whether [HT, p. 470] calls it an "immediate consequence" without invoking an unbounded minimum principle.
- **Horst–Tuy, Proposition IX.8** (`FINDINGS.md`, `SpecialConcaveProblems.lean`):
  - *Mathematics (verified, with one minor caveat in Finding 9):* Right. For `M = I`, `q = (-1/2, 1/2)` (which even satisfies `∃ i, qᵢ < 0`), `x = (1/2, 0)` has `max {xᵢ, (M x + q)ᵢ} = 1/2 < 1`, so `1 / max = 2 > 1` violates `α ≤ 1`. Neither `∃ i, qᵢ < 0` nor optimality of `(α, y, z)` is needed for the equivalence (`exists_lcp_iff_exists_mip`).
  - *Book text (**unverified**):* Whether [HT, p. 485] sets `α = 1 / max {xᵢ, Mᵢ x + qᵢ}` without clamping at `1` and assumes `∃ i, qᵢ < 0`.
- **Horst–Tuy, Proposition VIII.3 and Lemma VIII.1** (`FINDINGS.md`, `Decomposition.lean`):
  - *Book text (**unverified**):* Purely typographical claims about [HT, pp. 384, 396] ("Proposition VII.2" for VIII.2; missing left-hand side `Δf` in Lemma VIII.1). The formalized range lower bound in `exists_sum_quadratic_sub_ge` is mathematically exact.
- **Horst–Tuy, Corollary VIII.3** (`FINDINGS.md`, `Decomposition.lean`):
  - *Mathematics (verified):* Right. At `(x, t) + λ (z, s)`, the Benders cuts are `(A (x + λ z) - c) v ≤ 0` and `(A (x + λ z) - c) w ≤ t + λ s`; omitting `- c` is a slip that drops out as `λ → ∞` and does not affect the corollary.
  - *Book text (**unverified**):* Whether [HT, p. 410] literally omits `- c`.
- **Weaker hypotheses claims** (`FINDINGS.md`): All mathematically accurate for the formalized statements (with the obvious note that `isMinOn_reverseConvex_of_le_apply` also uses continuity of `c : E →L[ℝ] ℝ`, automatic in `ℝⁿ`). All theorem/algorithm numbers cited from [HT] (including `Algorithm VIII.2` at `Decomposition.lean`) are **unverified** against the book.

---

### Numbered list of findings

1. **`SpecialConcaveProblems.lean`, `eventually_forall_le_polyhedron`**
   - **Severity:** missing generality or API
   - **What is wrong:** Both `hline : ∀ v, (∀ k, b k v = 0) → v = 0` and the typeclass `[ProperSpace F]` (from line 267) are redundant.
     - If `∀ k, b k v = 0` and `v ≠ 0`, then `y₀ ± v ∈ Y \ {y₀}` by `hy₀Y`, so `hy₀` yields both `0 < B x₀ v` and `0 < -B x₀ v`, contradiction. Thus `hline` follows from `hy₀Y` and `hy₀`.
     - Once `hline` holds, the linear map `F →ₗ[ℝ] (κ → ℝ)`, `v ↦ fun k ↦ b k v`, is injective; since `[Finite κ]`, `F` is automatically finite-dimensional (`Module.Finite.of_injective`) and hence `ProperSpace F` (`FiniteDimensional.proper ℝ F`).
   - **Concrete fix:** Drop `hline` and `[ProperSpace F]` from `eventually_forall_le_polyhedron`, derive `hline` in a few lines from `hy₀Y` and `hy₀`, and obtain `have : ProperSpace F` inside the proof from injectivity of `LinearMap.pi fun k ↦ (b k : F →ₗ[ℝ] ℝ)`. Update the docstring to remove "without lines".

2. **`SpecialConcaveProblems.lean`, `exists_isMinOn_reverseConvex_edge`**
   - **Severity:** missing generality or API
   - **What is wrong:** The hypothesis `hcw : ∀ x, (∀ k, a k x ≤ β k) → f x ≤ α → c w < c x` is unnecessarily cumbersome to apply (forcing an 8-line proof in `verify/NonVacuity.lean`). Because `hmin : IsMinOn c (D ∩ {f ≤ α}) x₀` is already assumed, `hcw` is mathematically equivalent to the single inequality `c w < c x₀`, matching `apply_eq_of_isMinOn_reverseConvex` (`SpecialConcaveProblems.lean`).
   - **Concrete fix:** Replace `hcw` with `(hcw : c w < c x₀)`, deriving `c w < c y` for any feasible `y` from `hcw.trans_le (isMinOn_iff.1 hmin y hy)` in the two places it is used (lines 800 and 817).

3. **`Decomposition.lean`, `sub_le_mul_of_isMinOn_of_le_sq`**
   - **Severity:** missing generality or API
   - **What is wrong:** The hypothesis `(hk : ∀ j, k j ≠ 0)` is redundant: for any `j : ι`, `ι` is nonempty, so the left-hand side of `hkε j` is strictly positive (by `hε`, `hlam`, `hβ`, and `pardalosRosenEta ≥ 0`), which forces `0 < (k j : ℝ) ^ 2` and hence `k j ≠ 0`.
   - **Concrete fix:** Remove `(hk : ∀ j, k j ≠ 0)` from `sub_le_mul_of_isMinOn_of_le_sq` and prove it locally from `hkε`, `hε`, `hlam`, `hβ`.

4. **`PolyhedronVertices.lean`, `ConcaveOn.le_apply_add_smul_of_bddBelow`**
   - **Severity:** missing generality or API
   - **What is wrong:** The hypothesis `(hb : BddBelow (f '' C))` is stronger than the proof uses: `hb` is only invoked at points of the half-line `y + s • d` (`s ≥ 0`). Assuming boundedness on the half-line (`∃ m, ∀ s ≥ 0, m ≤ f (y + s • d)`) is strictly more general and aligns the lemma with `ConcaveOn.le_apply_add_of_forall_le` in `ConcaveSuccessiveApproximation.lean`.
   - **Concrete fix:** Either weaken `hb` to `∃ m, ∀ s : ℝ, 0 ≤ s → m ≤ f (y + s • d)` (call sites with `BddBelow (f '' C)` pass `hb` in one line), or extract that as the primary lemma and keep `le_apply_add_smul_of_bddBelow` as a one-line wrapper.

5. **`SpecialConcaveProblems.lean`, `concaveOn_sInf_image` (duplication with `ConcaveCuttingPlanes.lean`, `concaveOn_generatingInf`)**
   - **Severity:** missing generality or API
   - **What is wrong:** `concaveOn_generatingInf` in `ConcaveCuttingPlanes.lean` is the special case of `concaveOn_sInf_image` with `X = univ`, `E = F`, and `∀ x, BddBelow (F x '' M)` (since `generatingInf F M x = ⨅ v : M, F x v = sInf (F x '' M)`). Also, `Convex ℝ {x | ∀ k, a k x ≤ β k}` is proved inline twice (`PolyhedronVertices.lean` and `SpecialConcaveProblems.lean`).
   - **Concrete fix:** Add a small `convex_polyhedron` helper in `PolyhedronVertices.lean` and reuse it in both places; in a later docking pass, derive `concaveOn_generatingInf` from `concaveOn_sInf_image` (or move `concaveOn_sInf_image` to `ConcaveMinimization.lean` so both files share one proof).

6. **`Decomposition.lean`, `le_add_of_isLeast_relaxed`**
   - **Severity:** missing generality or API
   - **What is wrong:** The name contains `isLeast`, but the hypothesis is `hm : m ∈ lowerBounds ((fun z : E × F ↦ ψ z.1 + d z.2) '' {z ∈ Ω | z.1 ∈ M})`, not `IsLeast`.
   - **Concrete fix:** Rename to `le_add_of_mem_lowerBounds_relaxed` (or `le_add_of_lowerBounds_relaxed`) and update the module docstring at line 42.

7. **`Decomposition.lean`, `BranchAndBound` partial-box API**
   - **Severity:** missing generality or API
   - **What is wrong:** Two minor API gaps compared to `BranchAndBound.lean` and `RectangularBranchAndBound.lean`:
     1. `isMinOn_of_mapClusterPt_partialBoxBound` (line 901) and `isMinOn_of_mapClusterPt_falkSoland_partialBoxBound` (line 924) assume `(hgc : Continuous g)`, whereas `LowerSemicontinuousOn g (Prod.snd '' Ω)` already suffices in the proof.
     2. Unlike `RectangularBranchAndBound.lean`, there is no monotonicity lemma for `partialBoxBound` or companion `tendsto_bound_partialBoxBound` (convergence of the lower bounds `partialBoxBound Ω g R (bisectionTree a b (sel k))` to `m` when `R B ≤ R B'` on `B' ⊆ B`, e.g. for `falkSolandRelax`).
   - **Concrete fix:** Weaken `hgc` to `LowerSemicontinuousOn g (Prod.snd '' Ω)` (or `ContinuousOn g (Prod.snd '' Ω)`), and optionally add `partialBoxBound_le_partialBoxBound` and `tendsto_bound_partialBoxBound` via `IsRun.tendsto_bound_of_isConsistentRun`.

8. **`PolyhedronVertices.lean`, `ConcaveOn.exists_mem_extremePoints_isMinOn_lp` docstring**
   - **Severity:** documentation
   - **What is wrong:** Line 366 says "The vertices are the basic feasible points (`ConvexAnalysis.mem_extremePoints_lp_iff`)." As documented in `BasicFeasible.lean`, `mem_extremePoints_lp_iff` characterizes the vertices as feasible points with linearly independent support columns (for any `A`), whereas equivalence with basic feasible points (`mem_extremePoints_lp_iff_exists_isLPBasis`) requires `A` to have full row rank.
   - **Concrete fix:** Change line 366 to "The vertices are the feasible points with linearly independent support columns (`ConvexAnalysis.mem_extremePoints_lp_iff`), and the basic feasible points when `A` has full row rank (`ConvexAnalysis.mem_extremePoints_lp_iff_exists_isLPBasis`)."

9. **`FINDINGS.md`, Proposition IX.8 remark**
   - **Severity:** documentation
   - **What is wrong:** The sentence "sets `α = 1 / max {xᵢ, Mᵢ x + qᵢ}`, which violates the constraint `α ≤ 1` if the maximum is less than `1`; the minimum of `1` and this number works" overlooks that if `max {xᵢ, Mᵢ x + qᵢ} = 0` (i.e. `x = 0, q = 0`, allowed once `∃ i, qᵢ < 0` is dropped), `1 / max` divides by `0`. (Under HT's assumption `∃ i, qᵢ < 0`, `x = 0` is infeasible so `max > 0`.)
   - **Concrete fix:** Write "`1 / max {1, xᵢ, Mᵢ x + qᵢ}` works" (or clarify "under the book's assumption `qᵢ < 0` for some `i`, `min 1 (1 / max …)` works; in general `1 / max {1, xᵢ, Mᵢ x + qᵢ}` works").

10. **`Decomposition.lean`, L920–L922, and L944**
    - **Severity:** documentation
    - **What is wrong:**
      1. Line 944 is 101 characters long, exceeding the 100-character limit in `AGENTS.md`.
      2. Line 921 is a stray blank line splitting a sentence in the docstring of `isMinOn_of_mapClusterPt_falkSoland_partialBoxBound` (`with bisection of\n\nthe longest edge`).
      3. Line 35 describes `partialBoxBound` as "the minimum" rather than "the infimum" (as line 760 accurately does), and unlike `relaxationBoxBound` in `BranchAndBound.lean`, the docstring of `partialBoxBound` (line 759) does not mention its empty-box junk value `0`.
    - **Concrete fix:** Wrap line 944 to `≤ 100` characters, delete the blank line at line 921, change "minimum" to "infimum" at line 35, and briefly note the `sInf ∅ = 0` convention in the docstring of `partialBoxBound`.
