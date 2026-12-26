/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.AlphaBB
public import ConvexAnalysis.BranchAndBound
public import ConvexAnalysis.ConcaveMinimization
public import Mathlib.LinearAlgebra.AffineSpace.Slope

/-!
# The normal rectangular algorithm for separable concave minimization

The **normal rectangular algorithm** of Horst and Tuy ([HT, Section VII.4][HT]) minimizes a
separable function `F y = ∑ j, f j (y j)` with concave summands over a closed set `D` in a box
`Icc a b` (HT's problem (SCP), there with a polytope `D`). On a box `M = Icc r s`, the
**Falk–Soland relaxation** replaces each summand by its secant on `[r j, s j]`; for concave
summands this is the convex envelope of `F` on `M`, and its minimum `β M` over `M ∩ D`, attained at
a point `ω(M)`, is a lower bound. A box is cut along one coordinate into two boxes. The
**ω-subdivision** of Falk and Soland cuts at `ω(M)` along a coordinate whose summand has the
largest gap `f j (ω j) - secant`; rule (ii) of [HT, Proposition VII.17][HT] halves an edge with the
largest estimate of these gaps, for example the estimates `c j (s j - r j)² / 8` of Kalantari and
Rosen for concave quadratics. Neither rule is exhaustive in general (rule (ii) with the estimates
of Kalantari and Rosen and all `c j > 0` is, since every edge is then halved again and again), but
both are **normal** (`ConvexAnalysis.BranchAndBound.IsNormal`): along every nested sequence of
boxes, the gap `F (ω) - β` is frequently small. With the bounds increasing from a box to its
parts, this makes every run consistent in the sense of Horst and Tuy, and the convergence theorems
of `ConvexAnalysis.BranchAndBound` apply.

## Main definitions

* `ConvexAnalysis.secant g r s t`: the secant of `g` through `(r, g r)` and `(s, g s)` at `t`,
  through Mathlib's `slope`.
* `ConvexAnalysis.Box.cut B j w c`, `ConvexAnalysis.Box.cutTree rule a b`,
  `ConvexAnalysis.Box.cutSet rule a b`: the two parts of a box cut at `w` along the coordinate
  `j`, and the binary tree of boxes cut by a rule `rule B = (j, w)`; longest-edge bisection is the
  rule `ConvexAnalysis.Box.bisectionRule` (`ConvexAnalysis.Box.bisectionTree_eq_cutTree`).
* `ConvexAnalysis.BranchAndBound.falkSolandRelax f B`,
  `ConvexAnalysis.BranchAndBound.falkSolandBound D f B`,
  `ConvexAnalysis.BranchAndBound.falkSolandGap f B j t`: the **Falk–Soland relaxation** (the sum
  of the secants), its infimum over the feasible part of the box, and the gap of a summand.
* `ConvexAnalysis.BranchAndBound.IsFalkSolandPoint D f pt`: `pt B` minimizes the relaxation over
  the feasible part of every feasible box, the solution `ω(M)` of the linear program `LP(M, D)`
  of [HT, Section VII.4.1][HT] (any minimizer; HT take a basic optimal solution).
* `ConvexAnalysis.BranchAndBound.IsFalkSolandRule D f pt rule`: the **ω-subdivision**, rule (i) of
  [HT, Proposition VII.17][HT]; instance `ConvexAnalysis.BranchAndBound.falkSolandRule` with the
  minimizers `ConvexAnalysis.BranchAndBound.falkSolandPoint`.
* `ConvexAnalysis.BranchAndBound.IsMidpointRule D f pt σ rule`: rule (ii) of
  [HT, Proposition VII.17][HT], bisection of an edge with the largest gap estimate `σ B j`;
  instance `ConvexAnalysis.BranchAndBound.midpointRule σ`.

## Main statements

* `ConvexAnalysis.ConcaveOn.secant_le`, `ConvexAnalysis.ConcaveOn.secant_le_secant`: the secant of
  a concave function lies below it and increases when the interval shrinks;
  `ConvexAnalysis.sub_secant_le_add`: the gap of a secant at a point near an endpoint is small for
  a uniformly continuous function; `ConvexAnalysis.exists_modulus_of_continuousOn_Icc`: a modulus
  of continuity of a continuous function on a compact interval.
* `ConvexAnalysis.BranchAndBound.falkSolandRelax_eq_convexEnvelope`: the relaxation is the
  **convex envelope** on the box, also with degenerate edges ([HT, (37)][HT]);
  `ConvexAnalysis.BranchAndBound.falkSolandBound_le`,
  `ConvexAnalysis.BranchAndBound.falkSolandBound_le_falkSolandBound`: the bounds are lower bounds
  and increase when the box shrinks;
  `ConvexAnalysis.BranchAndBound.exists_isBoxRelaxation_falkSolandRelax`: it is a box relaxation
  (`ConvexAnalysis.BranchAndBound.IsBoxRelaxation`) for continuous summands.
* `ConvexAnalysis.BranchAndBound.frequently_sum_falkSolandGap_lt`: along nested boxes cut at points
  `w n` in the coordinate with the largest gap, the gaps become small (used also for the
  decomposition method of [HT, Section VIII.2.2][HT]).
* `ConvexAnalysis.BranchAndBound.isNormal_falkSoland`: **the ω-subdivision is normal**
  ([HT, Proposition VII.17 (i)][HT]), in the one-sided sense, for summands that are only
  continuous on the edges; `ConvexAnalysis.BranchAndBound.isNormal_falkSoland_of_isMidpointRule`:
  so is rule (ii) ([HT, Proposition VII.17 (ii)][HT]), for any estimates that satisfy (40).
* `ConvexAnalysis.BranchAndBound.isRun_falkSoland`: the best-first run with deletion on any tree
  of cut boxes is a branch and bound run;
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_falkSolandBound` and its companions
  `ConvexAnalysis.BranchAndBound.isConsistentRun_falkSolandBound`,
  `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_of_le_incumbent_falkSolandBound`,
  `ConvexAnalysis.BranchAndBound.eventually_incumbent_sub_bound_le_falkSolandBound`,
  `ConvexAnalysis.BranchAndBound.exists_incumbent_sub_bound_le_falkSolandBound`: convergence on
  every tree of cut boxes that is normal for the minimizers of the relaxation;
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_falkSoland`,
  `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_of_le_incumbent_falkSoland`,
  `ConvexAnalysis.BranchAndBound.eventually_incumbent_sub_bound_le_falkSoland`: **convergence of
  the normal rectangular algorithm with the ω-subdivision** ([HT, Theorem VII.11][HT],
  [HT, Corollary VII.9][HT]): `F` has a minimizer `z` on `D`, the bounds of the selected boxes
  increase to `F z`, the incumbent values decrease to `F z`, cluster points of the incumbent points
  are global minimizers, and the stopping test holds at a finite step for every `ε > 0`;
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_falkSoland_of_isMidpointRule` and
  its companions: the same for rule (ii);
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_falkSoland_bisection`: the same for
  longest-edge bisection, an exhaustive subdivision.
* `ConvexAnalysis.BranchAndBound.falkSolandRelax_quadratic_eq_alphaBB`,
  `ConvexAnalysis.BranchAndBound.alphaBB_quadratic_eq_convexEnvelope`,
  `ConvexAnalysis.BranchAndBound.sub_falkSolandRelax_quadratic_le`,
  `ConvexAnalysis.BranchAndBound.isMaxOn_sub_falkSolandRelax_quadratic`: **concave quadratics**
  ([HT, Proposition VII.18][HT]): for summands `q j t - c j / 2 · t²`, `c ≥ 0`, the relaxation is
  the αBB underestimator with `α = c / 2` (`ConvexAnalysis.alphaBB`), the convex envelope, and the
  gap is at most
  `∑ j, c j (s j - r j)² / 8`, attained at the center of the box;
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_kalantariRosen`: convergence of the
  algorithm of Kalantari and Rosen ([HT, Algorithm VII.7][HT] in separated coordinates), rule (ii)
  with these estimates and any choice among edges of equal estimate.

## Implementation notes

* Hypotheses. Theorem VII.11 and Corollary VII.9 of [HT] are stated for a polytope `D` and basic
  optimal solutions of the linear programs `LP(M, D)`. Here `D` is any closed subset of the box and
  `ω(M)` any feasible minimizer of the relaxation, which exists by compactness
  (`ConvexAnalysis.BranchAndBound.isFalkSolandPoint_falkSolandPoint`); for a polytope the relaxation
  is a linear program.
* Normality. `ConvexAnalysis.BranchAndBound.IsNormal` is one-sided: the gap `F (ω) - β` is
  frequently below every `ε > 0`. [HT, Definition VII.7][HT] asks `lim inf |F (ω) - β| = 0`, and
  rule (i) takes the coordinate of the largest absolute gap. For concave summands the gaps are
  nonnegative and the forms agree. The one-sided normality of the ω-subdivision needs only
  continuity of the summands, and that of rule (ii) only (40); the absolute form can fail without
  concavity: for `f₀ = 0`, `f₁ t = (t - 1/2)²` on `[0, 1]²` with `D = [0, 1] × {1/2}`, the rule with
  the largest signed gap always cuts the first coordinate, and the gap stays `-1/4`. Concavity
  enters the convergence theorems through the lower bounds and their monotonicity.
* Runs and rules. The run evaluates `F` at points at least as good as `ω(M)` of the selected box,
  and the incumbent is formed from these points. Algorithm VII.6 takes the best feasible point known
  (its Step 5), and Algorithm VII.7 names all points `ω(M)` of the new boxes (its Step 2); this only
  lowers the incumbent earlier, and
  `ConvexAnalysis.BranchAndBound.IsRun.isConsistentRun_of_isNormal_of_incumbent_le` admits it. Boxes
  are pairs of corners; a cut at `w` is clamped to the edge, so the tree is defined for every rule.
  A cut rule is a function of the box, not of the node: the hybrid processes of
  [HT, Sections VII.1, VII.2][HT], which choose between ω-subdivision and bisection by the history
  of the node, would need rules that depend on the node. The conditions on the rules concern only
  boxes with a feasible point, the only boxes that are selected.
* Proof of normality. The proof of [HT, Proposition VII.17 (i)][HT] on p. 370, where `c₁`, `d₁` (not
  defined there) are the root edge of (SCP), passes to a subsequence along which the cut coordinate
  is `1` and `ω₁ʰ` converges, and uses that the previous cut point `ω₁ʰ⁻¹` is an endpoint of the
  current edge `[r₁ʰ, s₁ʰ]`. That holds only for consecutive cuts of the edge, but the step is
  easily repaired: by nestedness `ω₁ʰ⁻¹` lies outside the open edge, so `ω₁ʰ` is within
  `|ω₁ʰ - ω₁ʰ⁻¹| → 0` of an endpoint. The case `ω̄₁ = c₁` uses the same step (`s₁ʰ = ω₁ʰ⁻¹`). A
  second, minor point: Lipschitz continuity on compact subintervals of `(c₁, d₁)` does not cover
  edges with `r₁ʰ = c₁` while `ω̄₁ ∈ (c₁, d₁)`; there the limit edge is nondegenerate and the slopes
  stay bounded anyway. The proof of `ConvexAnalysis.BranchAndBound.isNormal_falkSoland` needs no
  subsequence: some coordinate is cut infinitely often, the lengths of its edges decrease, so their
  decrements tend to `0`, and at a cut of that edge the cut point lies within the decrement of an
  endpoint of the edge, where the gap of the secant is small by uniform continuity
  (`ConvexAnalysis.sub_secant_le_add`).
* Book check ([HT, Section VII.4][HT], pp. 367–380 of the third edition). On p. 371, the names of
  the rules are swapped: rule (i) is called a bisection and rule (ii) the ω-subdivision. P. 374
  correctly calls rule (i) the method of Falk and Soland, and Example VII.2 runs rule (ii) as
  "bisection (Kalantari–Rosen)" on p. 377, but its run "using ω-subdivision (Falk–Soland)" on p. 379
  is introduced by "applying rule (ii)". P. 374 cites "Corollary VII.8" for the admissible
  subdivision rules, meaning Corollary VII.9. Algorithm VII.6 subdivides in Step 4, while its Step 5
  and Corollary VII.9 refer to the subdivision "in Step 5". On p. 374, in the proof of Proposition
  VII.18, the product `(t - r_j) (s_j - t)` has maximum `(s_j - r_j)² / 4`, not `½ (s_j - r_j)²`;
  (46) itself is correct (`ConvexAnalysis.BranchAndBound.sub_falkSolandRelax_quadratic_le`). In the
  run with the ω-subdivision of Example VII.2 (`f = -x₁² - 4x₂²` on a pentagon in
  `[0, 8] × [0, 4]`), the box `M₁` is cut at `ω¹ = (7, 3)` along `j₁ = 1` (p. 379); but at `(7, 3)`
  the gaps of the summands are `7` and `12`, so rule (i) cuts along `j = 2`. The index `1` would fit
  rule (ii) with the estimates (49), which tie at `16`, but rule (ii) cuts at the midpoint `4`. The
  indices of the later iterations agree with both rules. The first bound `-104`, the minimum `-85`
  at `(7, 3)`, the gaps and the index forced by rule (i) are checked in `verify/NonVacuity.lean`.
* Left out. The reduction of a concave quadratic to separable form by `C`-conjugate directions
  ([HT, Section VII.4.3][HT]; the statements here are in the separated coordinates), the finite
  "complete" algorithm of Falk and Soland ([HT, Section VI.4.6][HT], "Separable Problems"), and the
  pieces of uncertain feasibility. Deletion follows `ConvexAnalysis.BranchAndBound.IsRun` (strict
  inequality) rather than `β(M) ≥ f(xᵏ) - ε` of Step 2 of Algorithm VII.6.
* Mathlib. Mathlib has `slope` and the monotonicity of slopes of convex and concave functions
  (`ConvexOn.secant_mono`, `ConcaveOn.slope_anti_adjacent`), but no secant lower bound in the form
  used here, and nothing on branch and bound or concave minimization. Mathlib pull requests of any
  state (searched on 2026-12-17 for Falk Soland, branch and bound, exhaustive subdivision, conical
  subdivision, simplicial cone, normal subdivision, rectangular subdivision, concave minimization,
  separable concave) have only simplicial cones in convex geometry (#32355, #46658), unrelated.
  optlib has none. A text search of the version branches of ReasBook (2026-12-26) found branch and
  bound only for mixed integer linear programs (see `ConvexAnalysis.BranchAndBound`). Nothing is
  adapted.

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996,
  Section VII.4 (Algorithm VII.6, Definition VII.7, Theorem VII.11, Propositions VII.17, VII.18,
  Corollary VII.9, Algorithm VII.7, Example VII.2), Theorem IV.8.
* [J. E. Falk, R. M. Soland, *An algorithm for separable nonconvex programming
  problems*][FalkSoland1969], Management Science 15 (1969), 550–569.
* [B. Kalantari, J. B. Rosen, *An algorithm for global minimization of linearly constrained
  concave quadratic functions*][KalantariRosen1987], Math. Oper. Res. 12 (1987), 544–561.

## Tags

branch and bound, concave minimization, separable function, rectangular subdivision,
normal subdivision, ω-subdivision, Falk–Soland, convex envelope, Kalantari–Rosen
-/

@[expose] public section

open Set Function Filter Topology Metric

namespace ConvexAnalysis

/-! ### Secants -/

section Secant

/-- The **secant** of `g` through the points `(r, g r)` and `(s, g s)`, evaluated at `t`:
`g r + slope g r s * (t - r)`. For `r = s` it is the constant `g r`, as Mathlib's `slope` is `0`
there. -/
noncomputable def secant (g : ℝ → ℝ) (r s t : ℝ) : ℝ :=
  g r + slope g r s * (t - r)

variable {g : ℝ → ℝ} {r s t : ℝ}

/-- The secant interpolates `g` at the left endpoint. -/
@[simp]
theorem secant_left (g : ℝ → ℝ) (r s : ℝ) : secant g r s r = g r := by
  simp [secant]

/-- `slope g r s * (s - r) = g s - g r`, also for `r = s`. -/
private theorem slope_mul_sub (g : ℝ → ℝ) (r s : ℝ) : slope g r s * (s - r) = g s - g r := by
  have h := sub_smul_slope g r s
  rw [smul_eq_mul, vsub_eq_sub] at h
  rw [mul_comm, h]

/-- The secant interpolates `g` at the right endpoint. -/
@[simp]
theorem secant_right (g : ℝ → ℝ) (r s : ℝ) : secant g r s s = g s := by
  rw [secant, slope_mul_sub, add_sub_cancel]

/-- The gap of the secant as a weighted sum of the differences to the endpoints:
`(s - r) (g t - secant g r s t) = (s - t) (g t - g r) + (t - r) (g t - g s)`. -/
theorem sub_mul_sub_secant (g : ℝ → ℝ) (r s t : ℝ) :
    (s - r) * (g t - secant g r s t) = (s - t) * (g t - g r) + (t - r) * (g t - g s) := by
  rw [secant]
  linear_combination (r - t) * slope_mul_sub g r s

/-- **The secant of a concave function lies below it** on the interval. -/
theorem ConcaveOn.secant_le (hg : ConcaveOn ℝ (Icc r s) g) (ht : t ∈ Icc r s) :
    secant g r s t ≤ g t := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hrs | hrs
  · subst hrs
    rw [le_antisymm ht.2 ht.1, secant_left]
  · have hsr : 0 < s - r := sub_pos.2 hrs
    have hc := hg.2 (left_mem_Icc.2 hrs.le) (right_mem_Icc.2 hrs.le)
      (div_nonneg (sub_nonneg.2 ht.2) hsr.le) (div_nonneg (sub_nonneg.2 ht.1) hsr.le)
      (by rw [← add_div, div_eq_one_iff_eq hsr.ne']; ring)
    simp only [smul_eq_mul] at hc
    have hpt : (s - t) / (s - r) * r + (t - r) / (s - r) * s = t := by
      field_simp
      ring
    have h1 : (s - t) / (s - r) * g r + (t - r) / (s - r) * g s =
        ((s - t) * g r + (t - r) * g s) / (s - r) := by
      field_simp
    rw [hpt, h1, div_le_iff₀ hsr] at hc
    have key := sub_mul_sub_secant g r s t
    have : 0 ≤ (s - r) * (g t - secant g r s t) := by
      rw [key]
      nlinarith
    nlinarith

/-- **Secants of a concave function increase as the interval shrinks**: on a subinterval
`[r', s']` of `[r, s]`, the secant of `g` on `[r', s']` lies above the secant on `[r, s]`. -/
theorem ConcaveOn.secant_le_secant {r' s' : ℝ} (hg : ConcaveOn ℝ (Icc r s) g) (hr : r ≤ r')
    (hs : s' ≤ s) (ht : t ∈ Icc r' s') : secant g r s t ≤ secant g r' s' t := by
  have hr' : r' ∈ Icc r s := ⟨hr, ht.1.trans (ht.2.trans hs)⟩
  have hs' : s' ∈ Icc r s := ⟨hr.trans (ht.1.trans ht.2), hs⟩
  have h1 := ConcaveOn.secant_le hg hr'
  have h2 := ConcaveOn.secant_le hg hs'
  -- the secant on `[r', s']` minus the secant on `[r, s]`, times `s' - r'`
  have key : (s' - r') * (secant g r' s' t - secant g r s t) =
      (s' - t) * (g r' - secant g r s r') + (t - r') * (g s' - secant g r s s') := by
    simp only [secant]
    linear_combination (t - r') * slope_mul_sub g r' s'
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hrs | hrs
  · have htr : t = r' := le_antisymm (hrs ▸ ht.2) ht.1
    subst htr
    rw [secant_left]
    exact h1
  · have h3 : 0 ≤ (s' - r') * (secant g r' s' t - secant g r s t) := by
      rw [key]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h1))
        (mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 h2))
    have := (mul_nonneg_iff_of_pos_left (sub_pos.2 hrs)).1 h3
    linarith

/-- The gap of the secant is at most a bound `M` on the differences of `g` to its values at the
endpoints. -/
theorem sub_secant_le (ht : t ∈ Icc r s) {M : ℝ} (hr : g t - g r ≤ M) (hs : g t - g s ≤ M) :
    g t - secant g r s t ≤ M := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hrs | hrs
  · subst hrs
    rw [le_antisymm ht.2 ht.1, secant_left, sub_self]
    linarith [le_antisymm ht.2 ht.1 ▸ hr]
  · have key := sub_mul_sub_secant g r s t
    have h : (s - r) * (g t - secant g r s t) ≤ (s - r) * M := by
      rw [key]
      nlinarith [ht.1, ht.2]
    exact le_of_mul_le_mul_left h (sub_pos.2 hrs)

/-- **The gap of the secant near an endpoint**: if `g` varies by at most `ε` over distances less
than `δ`, by at most `M` between `t` and the endpoints, and `t` is within `e < δ` of an endpoint,
then the gap of the secant at `t` is at most `ε + M e / δ`. This is the estimate behind the
normality of the ω-subdivision. -/
theorem sub_secant_le_add (ht : t ∈ Icc r s) {ε δ M : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hcr : t - r < δ → |g t - g r| ≤ ε) (hcs : s - t < δ → |g t - g s| ≤ ε)
    (hMr : |g t - g r| ≤ M) (hMs : |g t - g s| ≤ M) (he : min (t - r) (s - t) < δ) :
    g t - secant g r s t ≤ ε + M * min (t - r) (s - t) / δ := by
  have hrt := sub_nonneg.2 ht.1
  have hts := sub_nonneg.2 ht.2
  have hmin : 0 ≤ M * min (t - r) (s - t) / δ :=
    div_nonneg (mul_nonneg hM (le_min hrt hts)) hδ.le
  have key := sub_mul_sub_secant g r s t
  set G := g t - secant g r s t
  by_cases hG : G ≤ ε
  · linarith
  push Not at hG
  rcases lt_or_ge (s - r) δ with hsr | hsr
  · -- a short interval: both differences are small
    have h1 := (le_abs_self _).trans (hcr (by linarith))
    have h2 := (le_abs_self _).trans (hcs (by linarith))
    have : (s - r) * G ≤ (s - r) * ε := by
      rw [key]
      nlinarith
    rcases eq_or_lt_of_le (ht.1.trans ht.2) with hrs | hrs
    · subst hrs
      have : t = r := le_antisymm ht.2 ht.1
      subst this
      simp [G] at hG
      linarith
    · exact absurd (le_of_mul_le_mul_left this (sub_pos.2 hrs)) (not_le.2 hG)
  · -- a long interval: `t` is near one endpoint
    rw [le_div_iff₀ hδ] at hmin
    rw [← sub_le_iff_le_add', le_div_iff₀ hδ]
    have hGε : 0 < G - ε := sub_pos.2 hG
    rcases le_total (t - r) (s - t) with hle | hle
    · rw [min_eq_left hle] at he ⊢
      have h1 := (le_abs_self _).trans (hcr he)
      have h2 := (le_abs_self _).trans hMs
      have : (s - r) * G ≤ (s - t) * ε + (t - r) * M := by
        rw [key]
        nlinarith
      nlinarith
    · rw [min_eq_right hle] at he ⊢
      have h1 := (le_abs_self _).trans hMr
      have h2 := (le_abs_self _).trans (hcs he)
      have : (s - r) * G ≤ (s - t) * M + (t - r) * ε := by
        rw [key]
        nlinarith
      nlinarith

/-- **A modulus of continuity** of a function continuous on a compact interval: a nonnegative
`ω` with `ω t → 0` as `t → 0` and `|g u - g v| ≤ ω t` whenever `|u - v| ≤ t`. -/
theorem exists_modulus_of_continuousOn_Icc (hg : ContinuousOn g (Icc r s)) :
    ∃ ω : ℝ → ℝ, (∀ t, 0 ≤ ω t) ∧ Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ u ∈ Icc r s, ∀ v ∈ Icc r s, ∀ t, |u - v| ≤ t → |g u - g v| ≤ ω t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set A : ℝ → Set ℝ := fun t ↦ {d | ∃ u ∈ Icc r s, ∃ v ∈ Icc r s, |u - v| ≤ t ∧ d = |g u - g v|}
  have hA : ∀ t, ∀ d ∈ A t, 0 ≤ d ∧ d ≤ 2 * C := by
    rintro t _ ⟨u, hu, v, hv, -, rfl⟩
    refine ⟨abs_nonneg _, (abs_sub _ _).trans ?_⟩
    have h1 := hC u hu
    have h2 := hC v hv
    rw [Real.norm_eq_abs] at h1 h2
    linarith
  refine ⟨fun t ↦ sSup (A t), fun t ↦ Real.sSup_nonneg fun d hd ↦ (hA t d hd).1, ?_,
    fun u hu v hv t ht ↦ le_csSup ⟨2 * C, fun d hd ↦ (hA t d hd).2⟩ ⟨u, hu, v, hv, ht, rfl⟩⟩
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have h1 : sSup (A t) ≤ ε / 2 := by
    refine Real.sSup_le ?_ (half_pos hε).le
    rintro _ ⟨u, hu', v, hv', huv, rfl⟩
    have := hu u hu' v hv' (by rw [Real.dist_eq]; exact huv.trans_lt ((le_abs_self t).trans_lt ht))
    rw [Real.dist_eq] at this
    exact this.le
  have h0 : 0 ≤ sSup (A t) := Real.sSup_nonneg fun d hd ↦ (hA t d hd).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

end Secant

/-! ### Boxes cut by hyperplanes -/

namespace Box

section Cut

variable {ι : Type*} [DecidableEq ι]

/-- The two parts of the box `Icc B.1 B.2` cut by the hyperplane `x j = w`: the lower part
(`c = false`), where `x j ≤ w`, and the upper part (`c = true`), where `x j ≥ w`. The value `w` is
first clamped into `[B.1 j, B.2 j]`, so that both parts lie in the box for every `w`. -/
noncomputable def cut (B : (ι → ℝ) × (ι → ℝ)) (j : ι) (w : ℝ) (c : Bool) :
    (ι → ℝ) × (ι → ℝ) :=
  if c then (update B.1 j (max (B.1 j) (min w (B.2 j))), B.2)
  else (B.1, update B.2 j (max (B.1 j) (min w (B.2 j))))

/-- The **tree of boxes cut by a rule**: the rule assigns to every box a coordinate `j` and a value
`w`, and the children of a box are its two parts cut by `x j = w`. The node `p` lists the choices
of the parts, the last one first. -/
noncomputable def cutTree (rule : (ι → ℝ) × (ι → ℝ) → ι × ℝ) (a b : ι → ℝ) :
    List Bool → (ι → ℝ) × (ι → ℝ)
  | [] => (a, b)
  | c :: p => cut (cutTree rule a b p) (rule (cutTree rule a b p)).1 (rule (cutTree rule a b p)).2 c

/-- The box at the node `p` of the tree of boxes cut by a rule. -/
noncomputable def cutSet (rule : (ι → ℝ) × (ι → ℝ) → ι × ℝ) (a b : ι → ℝ) (p : List Bool) :
    Set (ι → ℝ) :=
  Icc (cutTree rule a b p).1 (cutTree rule a b p).2

variable {B : (ι → ℝ) × (ι → ℝ)} {j : ι} {w : ℝ}

omit [DecidableEq ι] in
/-- The cut value clamped into the box lies between the corners. -/
theorem le_max_min (hB : B.1 j ≤ B.2 j) :
    B.1 j ≤ max (B.1 j) (min w (B.2 j)) ∧ max (B.1 j) (min w (B.2 j)) ≤ B.2 j :=
  ⟨le_max_left _ _, max_le hB (min_le_right _ _)⟩

omit [DecidableEq ι] in
/-- A value in `[B.1 j, B.2 j]` is not changed by the clamping. -/
theorem max_min_eq (hw : w ∈ Icc (B.1 j) (B.2 j)) : max (B.1 j) (min w (B.2 j)) = w := by
  rw [min_eq_left hw.2, max_eq_right hw.1]

/-- The lower part of a box. -/
theorem cut_false : cut B j w false = (B.1, update B.2 j (max (B.1 j) (min w (B.2 j)))) :=
  rfl

/-- The upper part of a box. -/
theorem cut_true : cut B j w true = (update B.1 j (max (B.1 j) (min w (B.2 j))), B.2) :=
  rfl

/-- The lower corner of a part lies above the lower corner of the box. -/
theorem fst_le_cut_fst (hB : B.1 ≤ B.2) (c : Bool) : B.1 ≤ (cut B j w c).1 := by
  cases c
  · exact le_rfl
  · rw [cut_true]
    exact le_update_iff.2 ⟨(le_max_min (hB j)).1, fun _ _ ↦ le_rfl⟩

/-- The upper corner of a part lies below the upper corner of the box. -/
theorem cut_snd_le_snd (hB : B.1 ≤ B.2) (c : Bool) : (cut B j w c).2 ≤ B.2 := by
  cases c
  · rw [cut_false]
    exact update_le_iff.2 ⟨(le_max_min (hB j)).2, fun _ _ ↦ le_rfl⟩
  · exact le_rfl

/-- The corners of a part of a box are ordered. -/
theorem cut_fst_le_snd (hB : B.1 ≤ B.2) (c : Bool) : (cut B j w c).1 ≤ (cut B j w c).2 := by
  cases c
  · rw [cut_false]
    exact le_update_iff.2 ⟨(le_max_min (hB j)).1, fun i _ ↦ hB i⟩
  · rw [cut_true]
    exact update_le_iff.2 ⟨(le_max_min (hB j)).2, fun i _ ↦ hB i⟩

/-- Both parts of a box lie in the box. -/
theorem Icc_cut_subset (hB : B.1 ≤ B.2) (c : Bool) :
    Icc (cut B j w c).1 (cut B j w c).2 ⊆ Icc B.1 B.2 :=
  Icc_subset_Icc (fst_le_cut_fst hB c) (cut_snd_le_snd hB c)

/-- The two parts of a box cover the box. -/
theorem Icc_subset_iUnion_cut (B : (ι → ℝ) × (ι → ℝ)) (j : ι) (w : ℝ) :
    Icc B.1 B.2 ⊆ ⋃ c, Icc (cut B j w c).1 (cut B j w c).2 := by
  intro y hy
  rcases le_total (y j) (max (B.1 j) (min w (B.2 j))) with h | h
  · exact mem_iUnion.2 ⟨false, hy.1, le_update_iff.2 ⟨h, fun i _ ↦ hy.2 i⟩⟩
  · exact mem_iUnion.2 ⟨true, update_le_iff.2 ⟨h, fun i _ ↦ hy.1 i⟩, hy.2⟩

variable {rule : (ι → ℝ) × (ι → ℝ) → ι × ℝ} {a b : ι → ℝ}

/-- The box at a child node is a part of the box at its parent. -/
theorem cutTree_cons (rule : (ι → ℝ) × (ι → ℝ) → ι × ℝ) (a b : ι → ℝ) (c : Bool)
    (p : List Bool) :
    cutTree rule a b (c :: p) =
      cut (cutTree rule a b p) (rule (cutTree rule a b p)).1 (rule (cutTree rule a b p)).2 c :=
  rfl

/-- The corners of the boxes of the tree are ordered. -/
theorem cutTree_fst_le_snd (hab : a ≤ b) (p : List Bool) :
    (cutTree rule a b p).1 ≤ (cutTree rule a b p).2 := by
  induction p with
  | nil => exact hab
  | cons c p ih => exact cut_fst_le_snd ih c

/-- The boxes of the tree lie in the root box, corner by corner. -/
theorem le_cutTree_fst_and_cutTree_snd_le (hab : a ≤ b) (p : List Bool) :
    a ≤ (cutTree rule a b p).1 ∧ (cutTree rule a b p).2 ≤ b := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons c p ih =>
    exact ⟨ih.1.trans (fst_le_cut_fst (cutTree_fst_le_snd hab p) c),
      (cut_snd_le_snd (cutTree_fst_le_snd hab p) c).trans ih.2⟩

/-- The boxes of the tree lie in the root box. -/
theorem cutSet_subset (hab : a ≤ b) (p : List Bool) : cutSet rule a b p ⊆ Icc a b :=
  Icc_subset_Icc (le_cutTree_fst_and_cutTree_snd_le hab p).1
    (le_cutTree_fst_and_cutTree_snd_le hab p).2

/-- Along a nested sequence of nodes, the length of every edge decreases. -/
theorem antitone_cutTree_snd_sub_fst (hab : a ≤ b) {p : ℕ → List Bool}
    (hp : ∀ n, ∃ c, p (n + 1) = c :: p n) (j : ι) :
    Antitone fun n ↦ (cutTree rule a b (p n)).2 j - (cutTree rule a b (p n)).1 j := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  obtain ⟨c, hc⟩ := hp n
  have hB := cutTree_fst_le_snd (rule := rule) hab (p n)
  have h1 := fst_le_cut_fst (j := (rule (cutTree rule a b (p n))).1)
    (w := (rule (cutTree rule a b (p n))).2) hB c
  have h2 := cut_snd_le_snd (j := (rule (cutTree rule a b (p n))).1)
    (w := (rule (cutTree rule a b (p n))).2) hB c
  rw [hc, cutTree_cons]
  linarith [h1 j, h2 j]

end Cut

section Bisection

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- The rule of **longest-edge bisection**: cut a longest edge at its midpoint. It cuts like
rule (ii) of [HT, Proposition VII.17][HT] with the estimates `σ_j = s_j - r_j`, but these need
not bound the gaps of the summands as [HT, (40)][HT] asks; the convergence of branch and bound on
this tree comes from exhaustiveness
(`ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_falkSoland_bisection`). -/
noncomputable def bisectionRule (B : (ι → ℝ) × (ι → ℝ)) : ι × ℝ :=
  (longestEdge (B.2 - B.1),
    (B.1 (longestEdge (B.2 - B.1)) + B.2 (longestEdge (B.2 - B.1))) / 2)

/-- Longest-edge bisection cuts the box at the midpoint of a longest edge. -/
theorem bisect_eq_cut {B : (ι → ℝ) × (ι → ℝ)} (hB : B.1 ≤ B.2) (c : Bool) :
    bisect B c = cut B (bisectionRule B).1 (bisectionRule B).2 c := by
  have hj := hB (longestEdge (B.2 - B.1))
  have hm := max_min_eq (B := B) (j := (bisectionRule B).1) (w := (bisectionRule B).2)
    ⟨by simp only [bisectionRule]; linarith, by simp only [bisectionRule]; linarith⟩
  cases c
  · rw [cut_false, hm]
    rfl
  · rw [cut_true, hm]
    rfl

/-- **The bisection tree is a tree of cut boxes**: the tree `ConvexAnalysis.Box.bisectionTree a b`
of longest-edge bisections is the tree of boxes cut by `ConvexAnalysis.Box.bisectionRule`. -/
theorem bisectionTree_eq_cutTree {a b : ι → ℝ} (hab : a ≤ b) (p : List Bool) :
    bisectionTree a b p = cutTree bisectionRule a b p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [cutTree_cons, ← ih]
    exact bisect_eq_cut (bisectionTree_fst_le_snd hab p) c

end Bisection

end Box

namespace BranchAndBound

open Box

/-- The tree of boxes cut by any rule is a subdivision tree of the root box. -/
theorem isSubdivision_cutSet {ι : Type*} [DecidableEq ι] {rule : (ι → ℝ) × (ι → ℝ) → ι × ℝ}
    {a b : ι → ℝ} (hab : a ≤ b) : IsSubdivision (Icc a b) (cutSet rule a b) where
  subset_root := subset_rfl
  subset_parent p _ := Icc_cut_subset (cutTree_fst_le_snd hab p) _
  inter_subset_iUnion _ := inter_subset_left.trans (Icc_subset_iUnion_cut _ _ _)

/-! ### The Falk–Soland relaxation -/

section Relaxation

variable {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {D : Set (ι → ℝ)}
  {B B' : (ι → ℝ) × (ι → ℝ)} {y : ι → ℝ}

/-- The **Falk–Soland relaxation** of the separable function `y ↦ ∑ j, f j (y j)` on the box
`Icc B.1 B.2`: the sum of the secants of the summands on the edges of the box. For concave
summands it is the convex envelope of the function on the box
(`ConvexAnalysis.BranchAndBound.falkSolandRelax_eq_convexEnvelope`, [HT, (37)][HT]). -/
noncomputable def falkSolandRelax (f : ι → ℝ → ℝ) (B : (ι → ℝ) × (ι → ℝ)) (y : ι → ℝ) : ℝ :=
  ∑ j, secant (f j) (B.1 j) (B.2 j) (y j)

/-- The **Falk–Soland bound** of a box: the infimum of the Falk–Soland relaxation over the
feasible part of the box, the value `β(M)` of the linear program `LP(M, D)` of
[HT, Section VII.4.1][HT] when `D` is a polytope. It is the relaxation bound
`ConvexAnalysis.BranchAndBound.relaxationBoxBound` of the Falk–Soland relaxation. -/
noncomputable def falkSolandBound (D : Set (ι → ℝ)) (f : ι → ℝ → ℝ)
    (B : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  relaxationBoxBound D (falkSolandRelax f) B

/-- The **gap** of the summand `j` at the value `t`: `f j t` minus its secant on the edge `j` of
the box, the quantity `f_j(ω_j) - φ_{M,j}(ω_j)` of [HT, Proposition VII.17][HT]. -/
noncomputable def falkSolandGap (f : ι → ℝ → ℝ) (B : (ι → ℝ) × (ι → ℝ)) (j : ι) (t : ℝ) : ℝ :=
  f j t - secant (f j) (B.1 j) (B.2 j) t

/-- The gap of the relaxation is the sum of the gaps of the summands. -/
theorem sum_falkSolandGap (f : ι → ℝ → ℝ) (B : (ι → ℝ) × (ι → ℝ)) (y : ι → ℝ) :
    ∑ j, falkSolandGap f B j (y j) = ∑ j, f j (y j) - falkSolandRelax f B y := by
  simp [falkSolandGap, falkSolandRelax, Finset.sum_sub_distrib]

/-- The Falk–Soland relaxation is continuous (it is affine). -/
theorem continuous_falkSolandRelax (f : ι → ℝ → ℝ) (B : (ι → ℝ) × (ι → ℝ)) :
    Continuous (falkSolandRelax f B) := by
  unfold falkSolandRelax secant
  fun_prop

/-- The Falk–Soland relaxation is bounded below on the feasible part of the box. -/
theorem bddBelow_falkSolandRelax (f : ι → ℝ → ℝ) (D : Set (ι → ℝ)) (B : (ι → ℝ) × (ι → ℝ)) :
    BddBelow (falkSolandRelax f B '' (Icc B.1 B.2 ∩ D)) :=
  ((isCompact_Icc.image (continuous_falkSolandRelax f B)).bddBelow).mono
    (image_mono inter_subset_left)

/-- **The Falk–Soland relaxation lies below the function** on the box, for concave summands. -/
theorem falkSolandRelax_le (hf : ∀ j, ConcaveOn ℝ (Icc (B.1 j) (B.2 j)) (f j))
    (hy : y ∈ Icc B.1 B.2) : falkSolandRelax f B y ≤ ∑ j, f j (y j) :=
  Finset.sum_le_sum fun j _ ↦ ConcaveOn.secant_le (hf j) ⟨hy.1 j, hy.2 j⟩

/-- The Falk–Soland bound is a lower bound of the function on the feasible part of the box, for
concave summands. -/
theorem falkSolandBound_le (hf : ∀ j, ConcaveOn ℝ (Icc (B.1 j) (B.2 j)) (f j))
    (hy : y ∈ Icc B.1 B.2 ∩ D) : falkSolandBound D f B ≤ ∑ j, f j (y j) :=
  (csInf_le (bddBelow_falkSolandRelax f D B) (mem_image_of_mem _ hy)).trans
    (falkSolandRelax_le hf hy.1)

/-- **The Falk–Soland relaxation increases as the box shrinks**: on a subbox, the relaxation of the
subbox lies above that of the box, for concave summands. -/
theorem falkSolandRelax_le_falkSolandRelax (hf : ∀ j, ConcaveOn ℝ (Icc (B.1 j) (B.2 j)) (f j))
    (h1 : B.1 ≤ B'.1) (h2 : B'.2 ≤ B.2) (hy : y ∈ Icc B'.1 B'.2) :
    falkSolandRelax f B y ≤ falkSolandRelax f B' y :=
  Finset.sum_le_sum fun j _ ↦ ConcaveOn.secant_le_secant (hf j) (h1 j) (h2 j) ⟨hy.1 j, hy.2 j⟩

/-- **The Falk–Soland bound increases as the box shrinks**, for concave summands and a subbox
with a feasible point. -/
theorem falkSolandBound_le_falkSolandBound (hf : ∀ j, ConcaveOn ℝ (Icc (B.1 j) (B.2 j)) (f j))
    (h1 : B.1 ≤ B'.1) (h2 : B'.2 ≤ B.2) (hne : (Icc B'.1 B'.2 ∩ D).Nonempty) :
    falkSolandBound D f B ≤ falkSolandBound D f B' := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hyB : y ∈ Icc B.1 B.2 := ⟨h1.trans hy.1.1, hy.1.2.trans h2⟩
  exact (csInf_le (bddBelow_falkSolandRelax f D B) (mem_image_of_mem _ ⟨hyB, hy.2⟩)).trans
    (falkSolandRelax_le_falkSolandRelax hf h1 h2 hy.1)

/-- At a minimizer `z` of the relaxation over the feasible part of the box (the solution `ω(M)` of
the linear program), the Falk–Soland bound is the value of the relaxation. -/
theorem falkSolandBound_eq_of_isMinOn {z : ι → ℝ} (hz : z ∈ Icc B.1 B.2 ∩ D)
    (hmin : IsMinOn (falkSolandRelax f B) (Icc B.1 B.2 ∩ D) z) :
    falkSolandBound D f B = falkSolandRelax f B z :=
  IsLeast.csInf_eq ⟨mem_image_of_mem _ hz, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩

/-- **The Falk–Soland relaxation is the convex envelope** of the separable concave function on the
box ([HT, (37)][HT], from Falk's theorem [HT, Theorem IV.8][HT] in the form
`ConvexAnalysis.convexEnvelope_pi_sum`). Degenerate edges are allowed: there the secant is the
constant `f j (B.1 j)`, the value of the envelope on a point. -/
theorem falkSolandRelax_eq_convexEnvelope (hB : B.1 ≤ B.2)
    (hf : ∀ j, ConcaveOn ℝ (Icc (B.1 j) (B.2 j)) (f j)) (hy : y ∈ Icc B.1 B.2) :
    falkSolandRelax f B y = convexEnvelope (Icc B.1 B.2) (fun y ↦ ∑ j, f j (y j)) y := by
  have hb : ∀ j, BddBelow (f j '' Icc (B.1 j) (B.2 j)) := fun j ↦
    ⟨min (f j (B.1 j)) (f j (B.2 j)), by
      rintro _ ⟨t, ht, rfl⟩
      exact (hf j).min_le_of_mem_Icc (left_mem_Icc.2 (hB j)) (right_mem_Icc.2 (hB j)) ht⟩
  rw [← pi_univ_Icc] at hy ⊢
  rw [convexEnvelope_pi_sum (fun j ↦ convex_Icc _ _) hb hy, falkSolandRelax]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hyj := hy j (mem_univ j)
  rcases (hB j).lt_or_eq with hlt | heq
  · rw [convexEnvelope_Icc hlt (hf j) hyj, secant, slope_def_field]
    have h := sub_pos.2 hlt
    field_simp
    ring
  · have hy1 : y j = B.1 j := le_antisymm (hyj.2.trans heq.ge) hyj.1
    rw [hy1, secant_left, convexEnvelope_eq_of_isMinOn (convex_Icc _ _) (left_mem_Icc.2 (hB j))
      fun t ht ↦ by
        show f j (B.1 j) ≤ f j t
        rw [le_antisymm (ht.2.trans heq.ge) ht.1]]

/-- **The Falk–Soland relaxation is a box relaxation**
(`ConvexAnalysis.BranchAndBound.IsBoxRelaxation`) of the separable concave function on
`Icc a b`, with gap `card ι · ω` for a common modulus of continuity `ω` of the summands. -/
theorem isBoxRelaxation_falkSolandRelax {a b : ι → ℝ} {ω : ℝ → ℝ}
    (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hω : ∀ j, ∀ u ∈ Icc (a j) (b j), ∀ v ∈ Icc (a j) (b j), ∀ t, |u - v| ≤ t →
      |f j u - f j v| ≤ ω t) :
    IsBoxRelaxation (fun y ↦ ∑ j, f j (y j)) a b (falkSolandRelax f)
      fun t ↦ Fintype.card ι * ω t where
  le B hB hBab y hy := by
    obtain ⟨ha, hb⟩ := (Icc_subset_Icc_iff hB).1 hBab
    exact falkSolandRelax_le (fun j ↦ (hfc j).subset (Icc_subset_Icc (ha j) (hb j))
      (convex_Icc _ _)) hy
  sub_le B hB hBab y hy := by
    obtain ⟨ha, hb⟩ := (Icc_subset_Icc_iff hB).1 hBab
    rw [← sum_falkSolandGap]
    have hj : ∀ j, falkSolandGap f B j (y j) ≤ ω ‖B.2 - B.1‖ := by
      intro j
      have hI : Icc (B.1 j) (B.2 j) ⊆ Icc (a j) (b j) := Icc_subset_Icc (ha j) (hb j)
      have hyj : y j ∈ Icc (B.1 j) (B.2 j) := ⟨hy.1 j, hy.2 j⟩
      have hlen : B.2 j - B.1 j ≤ ‖B.2 - B.1‖ :=
        (le_abs_self _).trans (norm_le_pi_norm (B.2 - B.1) j)
      refine sub_secant_le hyj ((le_abs_self _).trans (hω j _ (hI hyj) _
        (hI (left_mem_Icc.2 (hB j))) _ ?_)) ((le_abs_self _).trans (hω j _ (hI hyj) _
        (hI (right_mem_Icc.2 (hB j))) _ ?_))
      · rw [abs_of_nonneg (sub_nonneg.2 hyj.1)]
        linarith [hyj.2]
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hyj.2)]
        linarith [hyj.1]
    calc ∑ j, falkSolandGap f B j (y j) ≤ ∑ _j : ι, ω ‖B.2 - B.1‖ :=
          Finset.sum_le_sum fun j _ ↦ hj j
      _ = Fintype.card ι * ω ‖B.2 - B.1‖ := by simp

/-- A separable function with summands continuous on the edges of `Icc a b` is continuous on the
box. -/
theorem continuousOn_sum_apply {a b : ι → ℝ} (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) :
    ContinuousOn (fun y ↦ ∑ j, f j (y j)) (Icc a b) :=
  continuousOn_finsetSum _ fun j _ ↦ (hf j).comp (continuous_apply j).continuousOn
    fun _ hy ↦ ⟨hy.1 j, hy.2 j⟩

/-- For summands concave and continuous on the edges of `Icc a b`, the Falk–Soland relaxation is a
box relaxation with a gap `ω t → 0` as `t → 0`. -/
theorem exists_isBoxRelaxation_falkSolandRelax {a b : ι → ℝ}
    (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) :
    ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      IsBoxRelaxation (fun y ↦ ∑ j, f j (y j)) a b (falkSolandRelax f) ω := by
  choose ω hω0 hω hωb using fun j ↦ exists_modulus_of_continuousOn_Icc (hf j)
  refine ⟨fun t ↦ Fintype.card ι * ∑ j, ω j t, ?_, isBoxRelaxation_falkSolandRelax hfc
    fun j u hu v hv t ht ↦ (hωb j u hu v hv t ht).trans ?_⟩
  · simpa using (tendsto_finsetSum _ fun j _ ↦ hω j).const_mul (Fintype.card ι : ℝ)
  · exact Finset.single_le_sum (f := fun i ↦ ω i t) (fun i _ ↦ hω0 i t) (Finset.mem_univ j)

end Relaxation

/-! ### The ω-subdivision of Falk and Soland -/

section OmegaSubdivision

variable {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {D : Set (ι → ℝ)} {B : (ι → ℝ) × (ι → ℝ)}

/-- `IsFalkSolandPoint D f pt`: on every box with a feasible point, `pt B` is a feasible minimizer
of the Falk–Soland relaxation over the feasible part of the box: the solution `ω(M)` of the linear
program `LP(M, D)` of [HT, Section VII.4.1][HT], not necessarily a basic one. -/
structure IsFalkSolandPoint (D : Set (ι → ℝ)) (f : ι → ℝ → ℝ)
    (pt : (ι → ℝ) × (ι → ℝ) → ι → ℝ) : Prop where
  /-- On a box with a feasible point, `pt B` is a feasible point of the box. -/
  mem : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ∩ D).Nonempty → pt B ∈ Icc B.1 B.2 ∩ D
  /-- On a box with a feasible point, `pt B` minimizes the relaxation over the feasible part. -/
  isMinOn : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ∩ D).Nonempty →
    IsMinOn (falkSolandRelax f B) (Icc B.1 B.2 ∩ D) (pt B)

/-- `IsFalkSolandRule D f pt rule`: the points `pt` and the cut rule `rule` are the
**ω-subdivision** of Falk and Soland, rule (i) of [HT, Proposition VII.17][HT]: `pt B` is a
feasible minimizer of the relaxation (`ConvexAnalysis.BranchAndBound.IsFalkSolandPoint`), and a
box with a feasible point is cut at `pt B` along a coordinate whose summand has the largest gap
there; boxes without a feasible point are never selected, so the rule is free there. HT take the
largest absolute gap `|f j (ω j) - secant|`; for concave summands the gaps are nonnegative and the
two agree. HT also require the cut point to lie in the open edge; here a cut at an endpoint is
allowed (one part is then the whole box, the other a face). -/
structure IsFalkSolandRule (D : Set (ι → ℝ)) (f : ι → ℝ → ℝ) (pt : (ι → ℝ) × (ι → ℝ) → ι → ℝ)
    (rule : (ι → ℝ) × (ι → ℝ) → ι × ℝ) : Prop extends IsFalkSolandPoint D f pt where
  /-- A box with a feasible point is cut at the point `pt B`. -/
  snd_eq : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ∩ D).Nonempty → (rule B).2 = pt B (rule B).1
  /-- On a box with a feasible point, the cut coordinate has the largest gap at `pt B`. -/
  gap_le : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ∩ D).Nonempty → ∀ i : ι,
    falkSolandGap f B i (pt B i) ≤ falkSolandGap f B (rule B).1 (pt B (rule B).1)

open scoped Classical in
/-- A minimizer of the Falk–Soland relaxation over the feasible part of the box, if there is one
(and the lower corner otherwise). -/
noncomputable def falkSolandPoint (D : Set (ι → ℝ)) (f : ι → ℝ → ℝ) (B : (ι → ℝ) × (ι → ℝ)) :
    ι → ℝ :=
  if h : ∃ z ∈ Icc B.1 B.2 ∩ D, IsMinOn (falkSolandRelax f B) (Icc B.1 B.2 ∩ D) z then h.choose
  else B.1

/-- For a closed `D`, `ConvexAnalysis.BranchAndBound.falkSolandPoint` is a feasible minimizer of
the relaxation on every box with a feasible point. -/
theorem falkSolandPoint_spec (hD : IsClosed D) (hne : (Icc B.1 B.2 ∩ D).Nonempty) :
    falkSolandPoint D f B ∈ Icc B.1 B.2 ∩ D ∧
      IsMinOn (falkSolandRelax f B) (Icc B.1 B.2 ∩ D) (falkSolandPoint D f B) := by
  have h : ∃ z ∈ Icc B.1 B.2 ∩ D, IsMinOn (falkSolandRelax f B) (Icc B.1 B.2 ∩ D) z :=
    (isCompact_Icc.inter_right hD).exists_isMinOn hne (continuous_falkSolandRelax f B).continuousOn
  simp only [falkSolandPoint, h, ↓reduceDIte]
  exact h.choose_spec

/-- For a closed `D`, `ConvexAnalysis.BranchAndBound.falkSolandPoint` is a feasible minimizer of
the relaxation on every box with a feasible point. -/
theorem isFalkSolandPoint_falkSolandPoint (hD : IsClosed D) :
    IsFalkSolandPoint D f (falkSolandPoint D f) where
  mem _ hne := (falkSolandPoint_spec hD hne).1
  isMinOn _ hne := (falkSolandPoint_spec hD hne).2

variable [Nonempty ι]

/-- A coordinate whose summand has the largest gap at
`ConvexAnalysis.BranchAndBound.falkSolandPoint D f B`. -/
noncomputable def falkSolandIndex (D : Set (ι → ℝ)) (f : ι → ℝ → ℝ) (B : (ι → ℝ) × (ι → ℝ)) : ι :=
  (Finset.univ.exists_max_image (fun i ↦ falkSolandGap f B i (falkSolandPoint D f B i))
    Finset.univ_nonempty).choose

/-- The **ω-subdivision rule** of Falk and Soland: cut along the coordinate
`ConvexAnalysis.BranchAndBound.falkSolandIndex D f B` at the minimizer
`ConvexAnalysis.BranchAndBound.falkSolandPoint D f B`. -/
noncomputable def falkSolandRule (D : Set (ι → ℝ)) (f : ι → ℝ → ℝ) (B : (ι → ℝ) × (ι → ℝ)) :
    ι × ℝ :=
  (falkSolandIndex D f B, falkSolandPoint D f B (falkSolandIndex D f B))

/-- For a closed `D`, `ConvexAnalysis.BranchAndBound.falkSolandPoint` and
`ConvexAnalysis.BranchAndBound.falkSolandRule` form an ω-subdivision. -/
theorem isFalkSolandRule_falkSolandRule (hD : IsClosed D) :
    IsFalkSolandRule D f (falkSolandPoint D f) (falkSolandRule D f) where
  toIsFalkSolandPoint := isFalkSolandPoint_falkSolandPoint hD
  snd_eq _ _ := rfl
  gap_le B _ i := (Finset.univ.exists_max_image (fun i ↦ falkSolandGap f B i
    (falkSolandPoint D f B i)) Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

end OmegaSubdivision

/-! ### The normal rectangular algorithm -/

section Algorithm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ → ℝ} {D : Set (ι → ℝ)}
  {a b : ι → ℝ} {pt : (ι → ℝ) × (ι → ℝ) → ι → ℝ} {rule : (ι → ℝ) × (ι → ℝ) → ι × ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- Concavity of the summands on the edges of `Icc a b` passes to the edges of a subbox. -/
theorem concaveOn_Icc_of_le (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    {B : (ι → ℝ) × (ι → ℝ)} (h1 : a ≤ B.1) (h2 : B.2 ≤ b) (j : ι) :
    ConcaveOn ℝ (Icc (B.1 j) (B.2 j)) (f j) :=
  (hfc j).subset (Icc_subset_Icc (h1 j) (h2 j)) (convex_Icc _ _)

/-- On every tree of cut boxes, the Falk–Soland bounds are **lower bounds**, for summands concave
on the edges of the root box. -/
theorem isLowerBound_falkSolandBound (hab : a ≤ b)
    (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j)) :
    IsLowerBound D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      fun p ↦ falkSolandBound D f (cutTree rule a b p) :=
  fun p _ hy ↦ falkSolandBound_le (concaveOn_Icc_of_le hfc
    (le_cutTree_fst_and_cutTree_snd_le hab p).1 (le_cutTree_fst_and_cutTree_snd_le hab p).2) hy

/-- On every tree of cut boxes, the Falk–Soland bounds **do not decrease** from a box to a part with
a feasible point (the monotonicity of [HT, Section VII.4.1][HT]). -/
theorem falkSolandBound_le_cons (hab : a ≤ b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (p : List Bool) (c : Bool) (hne : (cutSet rule a b (c :: p) ∩ D).Nonempty) :
    falkSolandBound D f (cutTree rule a b p) ≤ falkSolandBound D f (cutTree rule a b (c :: p)) :=
  falkSolandBound_le_falkSolandBound (concaveOn_Icc_of_le hfc
    (le_cutTree_fst_and_cutTree_snd_le hab p).1 (le_cutTree_fst_and_cutTree_snd_le hab p).2)
    (fst_le_cut_fst (cutTree_fst_le_snd hab p) c) (cut_snd_le_snd (cutTree_fst_le_snd hab p) c) hne

/-- Along a nested sequence of boxes of a cut tree, some coordinate is cut infinitely often, and
the decrements of the lengths of its edges tend to `0`. -/
private theorem exists_frequently_cut (hab : a ≤ b) {p : ℕ → List Bool}
    (hp : ∀ n, ∃ c, p (n + 1) = c :: p n) :
    ∃ j, (∃ᶠ n in atTop, (rule (cutTree rule a b (p n))).1 = j) ∧
      Tendsto (fun n ↦ ((cutTree rule a b (p n)).2 j - (cutTree rule a b (p n)).1 j) -
        ((cutTree rule a b (p (n + 1))).2 j - (cutTree rule a b (p (n + 1))).1 j)) atTop
        (𝓝 0) := by
  obtain ⟨j, hj⟩ : ∃ j, ∃ᶠ n in atTop, (rule (cutTree rule a b (p n))).1 = j := by
    by_contra! h
    obtain ⟨n, hn⟩ := (eventually_all.2 h).exists
    exact hn _ rfl
  refine ⟨j, hj, ?_⟩
  have hℓ0 : ∀ n, 0 ≤ (cutTree rule a b (p n)).2 j - (cutTree rule a b (p n)).1 j :=
    fun n ↦ sub_nonneg.2 (cutTree_fst_le_snd hab _ j)
  have hlim := tendsto_atTop_ciInf (antitone_cutTree_snd_sub_fst (rule := rule) hab hp j)
    ⟨0, forall_mem_range.2 hℓ0⟩
  simpa using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))

/-- **The gaps of an ω-subdivision become small** (the core of [HT, Proposition VII.17 (i)][HT]):
along a nested sequence of boxes, let every box be cut at a point `w n` of the box along a
coordinate whose summand has the largest gap there. Then the sum of the gaps at `w n` is smaller
than any `ε > 0` infinitely often, for summands continuous on the edges of `Icc a b`. The points
`w n` need not be minimizers.

Some coordinate `j` is cut infinitely often. The sum of the gaps is at most `card ι` times the gap
of the cut coordinate. The lengths of the edge `j` decrease, so their decrements tend to `0`, and at
a cut of the edge `j` the cut point is an endpoint of the next edge: it lies within the decrement of
an endpoint of the current edge. By uniform continuity of `f j`, the gap of a secant at a point near
an endpoint is small (`ConvexAnalysis.sub_secant_le_add`), whether the edges shrink to a point or
not. The proof of [HT, p. 370][HT] passes to a subsequence instead; the module docstring comments on
it. -/
theorem frequently_sum_falkSolandGap_lt (hab : a ≤ b)
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) {p : ℕ → List Bool}
    (hp : ∀ n, ∃ c, p (n + 1) = c :: p n) {w : ℕ → ι → ℝ}
    (hw : ∀ n, w n ∈ cutSet rule a b (p n))
    (hsnd : ∀ n, (rule (cutTree rule a b (p n))).2 = w n (rule (cutTree rule a b (p n))).1)
    (hgap : ∀ n i, falkSolandGap f (cutTree rule a b (p n)) i (w n i) ≤
      falkSolandGap f (cutTree rule a b (p n)) (rule (cutTree rule a b (p n))).1
        (w n (rule (cutTree rule a b (p n))).1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, ∑ i, falkSolandGap f (cutTree rule a b (p n)) i (w n i) < ε := by
  have : Nonempty ι := ⟨(rule (a, b)).1⟩
  obtain ⟨j, hj, hdiff⟩ := exists_frequently_cut (rule := rule) hab hp
  set T : ℕ → (ι → ℝ) × (ι → ℝ) := fun n ↦ cutTree rule a b (p n) with hTdef
  have hT : ∀ n, (T n).1 ≤ (T n).2 := fun n ↦ cutTree_fst_le_snd hab _
  have hTab : ∀ n, a ≤ (T n).1 ∧ (T n).2 ≤ b := fun n ↦ le_cutTree_fst_and_cutTree_snd_le hab _
  have hsucc : ∀ n, ∃ c, T (n + 1) = cut (T n) (rule (T n)).1 (rule (T n)).2 c := by
    intro n
    obtain ⟨c, hc⟩ := hp n
    exact ⟨c, by simp only [hTdef, hc, cutTree_cons]⟩
  -- the decrements of the lengths of the edge `j` cut infinitely often tend to `0`
  set ℓ : ℕ → ℝ := fun n ↦ (T n).2 j - (T n).1 j with hℓdef
  -- at a cut of the edge `j`, the cut point is within the decrement of an endpoint
  have hend : ∀ n, (rule (T n)).1 = j →
      min (w n j - (T n).1 j) ((T n).2 j - w n j) ≤ ℓ n - ℓ (n + 1) := by
    intro n hn
    obtain ⟨c, hc⟩ := hsucc n
    have hwj : (rule (T n)).2 = w n j := by rw [hsnd n, hn]
    have hmem : w n j ∈ Icc ((T n).1 j) ((T n).2 j) := ⟨(hw n).1 j, (hw n).2 j⟩
    have hcl := max_min_eq (B := T n) hmem
    simp only [hℓdef, hc]
    cases c
    · rw [cut_false]
      simp only [hn, hwj, hcl, update_self]
      linarith [min_le_right (w n j - (T n).1 j) ((T n).2 j - w n j)]
    · rw [cut_true]
      simp only [hn, hwj, hcl, update_self]
      linarith [min_le_left (w n j - (T n).1 j) ((T n).2 j - w n j)]
  -- uniform continuity and a bound of `f j`
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf j)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (a j) (left_mem_Icc.2 (hab j)))
  have hM : ∀ u ∈ Icc (a j) (b j), ∀ v ∈ Icc (a j) (b j), |f j u - f j v| ≤ 2 * C := by
    intro u hu v hv
    have h1 := hC u hu
    have h2 := hC v hv
    rw [Real.norm_eq_abs] at h1 h2
    linarith [abs_sub (f j u) (f j v)]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set η := ε / (2 * Fintype.card ι) with hη
  have hη0 : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hf j)) η hη0
  have hev : ∀ᶠ n in atTop, ℓ n - ℓ (n + 1) < δ ∧ 2 * C * (ℓ n - ℓ (n + 1)) / δ < η := by
    refine (hdiff.eventually (gt_mem_nhds hδ)).and ?_
    have : Tendsto (fun n ↦ 2 * C * (ℓ n - ℓ (n + 1)) / δ) atTop (𝓝 0) := by
      simpa using (hdiff.const_mul (2 * C)).div_const δ
    exact this.eventually (gt_mem_nhds hη0)
  refine (hj.and_eventually hev).mono fun n ⟨hn, hd, hMd⟩ ↦ ?_
  -- the gap of the summand `j`
  have hts : w n j ∈ Icc ((T n).1 j) ((T n).2 j) := ⟨(hw n).1 j, (hw n).2 j⟩
  have hI : Icc ((T n).1 j) ((T n).2 j) ⊆ Icc (a j) (b j) :=
    Icc_subset_Icc ((hTab n).1 j) ((hTab n).2 j)
  have hrI := hI (left_mem_Icc.2 (hT n j))
  have hsI := hI (right_mem_Icc.2 (hT n j))
  have htI := hI hts
  have he := (hend n hn).trans_lt hd
  have hG := sub_secant_le_add hts hη0.le hδ (by positivity)
    (fun h ↦ by
      have := huc _ htI _ hrI (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hts.1)]; exact h)
      rw [Real.dist_eq] at this
      exact this.le)
    (fun h ↦ by
      have := huc _ htI _ hsI (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hts.2)]; exact h)
      rw [Real.dist_eq] at this
      exact this.le)
    (hM _ htI _ hrI) (hM _ htI _ hsI) he
  have hMe : 2 * C * min (w n j - (T n).1 j) ((T n).2 j - w n j) / δ < η :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hend n hn) (by positivity))
      hδ.le).trans_lt hMd
  have hGj : falkSolandGap f (T n) j (w n j) < 2 * η := by
    unfold falkSolandGap
    linarith
  have hsum : ∑ i, falkSolandGap f (T n) i (w n i) ≤
      Fintype.card ι * falkSolandGap f (T n) j (w n j) := by
    calc ∑ i, falkSolandGap f (T n) i (w n i)
        ≤ ∑ _i : ι, falkSolandGap f (T n) j (w n j) := Finset.sum_le_sum fun i _ ↦ by
          have := hgap n i
          rwa [hn] at this
      _ = _ := by simp
  have hε' : (Fintype.card ι : ℝ) * (2 * η) = ε := by
    rw [hη]
    field_simp
  change ∑ i, falkSolandGap f (T n) i (w n i) < ε
  nlinarith

/-- **The ω-subdivision is normal** ([HT, Proposition VII.17 (i)][HT]): for summands continuous on
the edges of `Icc a b`, the Falk–Soland bounds on the tree of boxes cut by the ω-subdivision are
normal (`ConvexAnalysis.BranchAndBound.IsNormal`) for the minimizers `pt`. No concavity is needed
for this one-sided normality; for concave summands the gaps are nonnegative, and it is the
normality of [HT, Definition VII.7][HT] with absolute values.

The gap `F (ω) - β` is the sum of the gaps of the summands, which is small infinitely often by
`ConvexAnalysis.BranchAndBound.frequently_sum_falkSolandGap_lt`. -/
theorem isNormal_falkSoland (hab : a ≤ b) (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j)))
    (hr : IsFalkSolandRule D f pt rule) :
    IsNormal D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) fun p ↦ pt (cutTree rule a b p) := by
  intro p hp hne ε hε
  refine (frequently_sum_falkSolandGap_lt hab hf hp (fun n ↦ (hr.mem _ (hne n)).1)
    (fun n ↦ hr.snd_eq _ (hne n)) (fun n ↦ hr.gap_le _ (hne n)) hε).mono fun n hn ↦ ?_
  rwa [sum_falkSolandGap,
    ← falkSolandBound_eq_of_isMinOn (hr.mem _ (hne n)) (hr.isMinOn _ (hne n))] at hn

/-- The run of the **normal rectangular algorithm** (Algorithm VII.6 of [HT, Section VII.4.1][HT];
with rule (i) of [HT, Proposition VII.17][HT], the method of Falk and Soland): the best-first run
that deletes by bound and by infeasibility on the tree of boxes cut by any rule, evaluating `f` at
the minimizers `pt` of the relaxation, is a branch and bound run, for a nonempty `D` in the box
and concave summands. -/
theorem isRun_falkSoland (hab : a ≤ b) (hD : D ⊆ Icc a b) (hne : D.Nonempty)
    (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j)) (hpt : IsFalkSolandPoint D f pt) :
    IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p))
      (bestFirstPrunedPartition D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
        (fun p ↦ falkSolandBound D f (cutTree rule a b p)) fun p ↦ pt (cutTree rule a b p))
      (bestFirstPrunedNode D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
        (fun p ↦ falkSolandBound D f (cutTree rule a b p)) fun p ↦ pt (cutTree rule a b p))
      fun k ↦ pt (cutTree rule a b (bestFirstPrunedNode D (fun y ↦ ∑ j, f j (y j))
        (cutSet rule a b) (fun p ↦ falkSolandBound D f (cutTree rule a b p))
        (fun p ↦ pt (cutTree rule a b p)) k)) :=
  isRun_bestFirstPruned ((isSubdivision_cutSet hab).mono hD) (isLowerBound_falkSolandBound hab hfc)
    hne fun _ hp ↦ hpt.mem _ hp

variable {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool} {x : ℕ → ι → ℝ}

/-! #### Runs on a normal tree of cut boxes -/

/-- Every run with the Falk–Soland bounds on a tree of cut boxes that is normal for the minimizers
`pt`, and that evaluates `f` at points at least as good as `pt`, is **consistent** in the sense of
Horst and Tuy, by `ConvexAnalysis.BranchAndBound.IsRun.isConsistentRun_of_isNormal`. -/
theorem isConsistentRun_falkSolandBound
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hn : IsNormal D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) fun p ↦ pt (cutTree rule a b p)) :
    IsConsistentRun (fun y ↦ ∑ j, f j (y j)) (fun p ↦ falkSolandBound D f (cutTree rule a b p))
      sel x :=
  h.isConsistentRun_of_isNormal ((isSubdivision_cutSet hab).mono hD)
    (isLowerBound_falkSolandBound hab hfc) (fun p c hne ↦ falkSolandBound_le_cons hab hfc p c hne)
    hn hx

/-- **Convergence on a normal tree of cut boxes** (the proof of [HT, Theorem VII.11][HT]): for the
separable function `F y = ∑ j, f j (y j)` with summands concave and continuous on the edges of
`Icc a b`, a closed feasible set `D` in the box, a tree of cut boxes that is normal for the
minimizers `pt`, and every run that evaluates `F` at points at least as good as `pt`, `F` has a
minimizer `z` on `D`, and the bounds of the selected boxes and the incumbent values tend to `F z`;
the bounds increase (`ConvexAnalysis.BranchAndBound.IsRun.monotone_bound` with
`ConvexAnalysis.BranchAndBound.falkSolandBound_le_cons`) and the incumbent values decrease
(`ConvexAnalysis.antitone_bestValue`). -/
theorem exists_isMinOn_and_tendsto_falkSolandBound
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j)))
    (hn : IsNormal D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) fun p ↦ pt (cutTree rule a b p)) :
    ∃ z ∈ D, IsMinOn (fun y ↦ ∑ j, f j (y j)) D z ∧
      Tendsto (fun k ↦ falkSolandBound D f (cutTree rule a b (sel k))) atTop
        (𝓝 (∑ j, f j (z j))) ∧
      Tendsto (bestValue (fun y ↦ ∑ j, f j (y j)) x) atTop (𝓝 (∑ j, f j (z j))) :=
  h.exists_isMinOn_and_tendsto_of_isConsistentRun ((isSubdivision_cutSet hab).mono hD)
    (isLowerBound_falkSolandBound hab hfc) (isConsistentRun_falkSolandBound h hx hab hD hfc hn)
    (fun p c hne ↦ falkSolandBound_le_cons hab hfc p c hne)
    (isCompact_Icc.of_isClosed_subset hDc hD)
    ((continuousOn_sum_apply hf).mono hD).lowerSemicontinuousOn

/-- **Cluster points of the incumbent points are global minimizers** on a normal tree of cut boxes:
every cluster point of feasible points `y k` with `F (y k) ≤ bestValue F x k`, for example the
incumbent points `xᵏ` of [HT], minimizes `F` on the closed set `D`, and such cluster points
exist. -/
theorem isMinOn_of_mapClusterPt_of_le_incumbent_falkSolandBound
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j)))
    (hn : IsNormal D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) fun p ↦ pt (cutTree rule a b p))
    {y : ℕ → ι → ℝ} (hyD : ∀ k, y k ∈ D)
    (hy : ∀ k, ∑ j, f j (y k j) ≤ bestValue (fun y ↦ ∑ j, f j (y j)) x k) :
    (∃ z, MapClusterPt z atTop y) ∧
      ∀ z, MapClusterPt z atTop y → z ∈ D ∧ IsMinOn (fun y ↦ ∑ j, f j (y j)) D z := by
  refine ⟨?_, fun z hz ↦ h.isMinOn_of_mapClusterPt_of_isConsistentRun
    ((isSubdivision_cutSet hab).mono hD) (isLowerBound_falkSolandBound hab hfc)
    (isConsistentRun_falkSolandBound h hx hab hD hfc hn) hDc
    ((continuousOn_sum_apply hf).mono hD).lowerSemicontinuousOn hyD hy hz⟩
  obtain ⟨z, -, hz⟩ := (isCompact_Icc.of_isClosed_subset hDc hD).exists_mapClusterPt
    (u := y) (f := atTop) (tendsto_principal.2 (Eventually.of_forall hyD))
  exact ⟨z, hz⟩

/-- **Finite termination** on a normal tree of cut boxes: for every `ε > 0`, the stopping test
`incumbent - bound ≤ ε` holds from some step on, and at such a step one of the evaluated points is
`ε`-optimal (`ConvexAnalysis.BranchAndBound.IsRun.incumbent_le_add_of_sub_le`). -/
theorem eventually_incumbent_sub_bound_le_falkSolandBound
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hn : IsNormal D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) fun p ↦ pt (cutTree rule a b p))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, bestValue (fun y ↦ ∑ j, f j (y j)) x k -
      falkSolandBound D f (cutTree rule a b (sel k)) ≤ ε :=
  h.eventually_incumbent_sub_bound_le_of_isConsistentRun ((isSubdivision_cutSet hab).mono hD)
    (isLowerBound_falkSolandBound hab hfc) (isConsistentRun_falkSolandBound h hx hab hD hfc hn)
    (fun p c hne ↦ falkSolandBound_le_cons hab hfc p c hne) hε

/-- **Finite termination with an `ε`-optimal point** on a normal tree of cut boxes: for every
`ε > 0`, the stopping test holds at some step `k`, and one of the points `x i`, `i ≤ k`, is
`ε`-optimal. -/
theorem exists_incumbent_sub_bound_le_falkSolandBound
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hn : IsNormal D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) fun p ↦ pt (cutTree rule a b p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k, bestValue (fun y ↦ ∑ j, f j (y j)) x k -
        falkSolandBound D f (cutTree rule a b (sel k)) ≤ ε ∧
      ∃ i ≤ k, ∀ y ∈ D, ∑ j, f j (x i j) ≤ ∑ j, f j (y j) + ε :=
  h.exists_incumbent_sub_bound_le_of_isConsistentRun ((isSubdivision_cutSet hab).mono hD)
    (isLowerBound_falkSolandBound hab hfc) (isConsistentRun_falkSolandBound h hx hab hD hfc hn) hε

/-! #### The ω-subdivision -/

/-- Every run with the ω-subdivision that evaluates `f` at points at least as good as the
minimizers `pt` is **consistent** in the sense of Horst and Tuy. -/
theorem isConsistentRun_falkSoland
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hr : IsFalkSolandRule D f pt rule) :
    IsConsistentRun (fun y ↦ ∑ j, f j (y j)) (fun p ↦ falkSolandBound D f (cutTree rule a b p))
      sel x :=
  isConsistentRun_falkSolandBound h hx hab hD hfc (isNormal_falkSoland hab hf hr)

/-- **Convergence of the normal rectangular algorithm with ω-subdivision** ([HT, Theorem VII.11][HT]
and [HT, Corollary VII.9][HT] for rule (i), the method of Falk and Soland): for the separable
function `F y = ∑ j, f j (y j)` with summands concave and continuous on the edges of `Icc a b`
(HT's (SCP)), a closed feasible set `D` in the box, and every run with the ω-subdivision that
evaluates `F` at points at least as good as the minimizers `pt`, `F` has a minimizer `z` on `D`,
and the bounds of the selected boxes increase to `F z` and the incumbent values decrease to `F z`
(the monotonicity: `ConvexAnalysis.BranchAndBound.IsRun.monotone_bound`,
`ConvexAnalysis.antitone_bestValue`). [HT] assumes a polytope `D` and basic optimal
solutions of the linear programs. -/
theorem exists_isMinOn_and_tendsto_falkSoland
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hr : IsFalkSolandRule D f pt rule) :
    ∃ z ∈ D, IsMinOn (fun y ↦ ∑ j, f j (y j)) D z ∧
      Tendsto (fun k ↦ falkSolandBound D f (cutTree rule a b (sel k))) atTop
        (𝓝 (∑ j, f j (z j))) ∧
      Tendsto (bestValue (fun y ↦ ∑ j, f j (y j)) x) atTop (𝓝 (∑ j, f j (z j))) :=
  exists_isMinOn_and_tendsto_falkSolandBound h hx hab hD hDc hfc hf (isNormal_falkSoland hab hf hr)

/-- **Cluster points of the incumbent points are global minimizers** for the normal rectangular
algorithm with ω-subdivision ([HT, Theorem VII.11][HT]): every cluster point of feasible points
`y k` with `F (y k) ≤ bestValue F x k`, for example the incumbent points `xᵏ` of [HT], minimizes
`F` on the closed set `D`, and such cluster points exist. -/
theorem isMinOn_of_mapClusterPt_of_le_incumbent_falkSoland
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hr : IsFalkSolandRule D f pt rule)
    {y : ℕ → ι → ℝ} (hyD : ∀ k, y k ∈ D)
    (hy : ∀ k, ∑ j, f j (y k j) ≤ bestValue (fun y ↦ ∑ j, f j (y j)) x k) :
    (∃ z, MapClusterPt z atTop y) ∧
      ∀ z, MapClusterPt z atTop y → z ∈ D ∧ IsMinOn (fun y ↦ ∑ j, f j (y j)) D z :=
  isMinOn_of_mapClusterPt_of_le_incumbent_falkSolandBound h hx hab hD hDc hfc hf
    (isNormal_falkSoland hab hf hr) hyD hy

/-- **Finite termination of the normal rectangular algorithm with ω-subdivision** (the first part
of [HT, Theorem VII.11][HT]: the algorithm can be infinite only if `ε = 0`): for every `ε > 0`, the
stopping test `incumbent - bound ≤ ε` holds from some step on, and at such a step one of the
evaluated points is `ε`-optimal (`ConvexAnalysis.BranchAndBound.IsRun.incumbent_le_add_of_sub_le`).
-/
theorem eventually_incumbent_sub_bound_le_falkSoland
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hr : IsFalkSolandRule D f pt rule) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, bestValue (fun y ↦ ∑ j, f j (y j)) x k -
      falkSolandBound D f (cutTree rule a b (sel k)) ≤ ε :=
  eventually_incumbent_sub_bound_le_falkSolandBound h hx hab hD hfc
    (isNormal_falkSoland hab hf hr) hε

/-- **Finite termination with an `ε`-optimal point** for the normal rectangular algorithm with
ω-subdivision ([HT, Theorem VII.11][HT]): for every `ε > 0`, the stopping test holds at some step
`k`, and one of the points `x i`, `i ≤ k`, is `ε`-optimal. -/
theorem exists_incumbent_sub_bound_le_falkSoland
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hr : IsFalkSolandRule D f pt rule) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k, bestValue (fun y ↦ ∑ j, f j (y j)) x k -
        falkSolandBound D f (cutTree rule a b (sel k)) ≤ ε ∧
      ∃ i ≤ k, ∀ y ∈ D, ∑ j, f j (x i j) ≤ ∑ j, f j (y j) + ε :=
  exists_incumbent_sub_bound_le_falkSolandBound h hx hab hD hfc (isNormal_falkSoland hab hf hr) hε

end Algorithm

/-! ### Longest-edge bisection with the Falk–Soland bound -/

section Bisection

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {f : ι → ℝ → ℝ}
  {D : Set (ι → ℝ)} {a b : ι → ℝ} {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool}
  {x : ℕ → ι → ℝ}

/-- **Convergence with longest-edge bisection**: the bisection tree is exhaustive, so no
normality argument is needed. Longest-edge bisection cuts like rule (ii) of
[HT, Proposition VII.17][HT] with the estimates `σ_j = s_j - r_j`, but these need not bound the
gaps of the summands, as the first half of [HT, (40)][HT] asks (for `f j t = √t` on `[0, s]` the
gap at `s / 4` is `√s / 4 > s` for small `s`); the convergence here comes from exhaustiveness
instead. On every run with the Falk–Soland bounds on the bisection tree, for
summands concave and continuous on the edges of `Icc a b` and a closed `D` in the box, `F` has a
minimizer `z` on `D`, and the bounds of the selected boxes and the incumbent values tend
to `F z`; the evaluated points may be any feasible points of the selected boxes. A corollary of
`ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_relaxationBoxBound` through
`ConvexAnalysis.BranchAndBound.exists_isBoxRelaxation_falkSolandRelax`. -/
theorem exists_isMinOn_and_tendsto_falkSoland_bisection
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (bisectionSet a b)
      (fun p ↦ falkSolandBound D f (bisectionTree a b p)) P sel x)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D)
    (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) :
    ∃ z ∈ D, IsMinOn (fun y ↦ ∑ j, f j (y j)) D z ∧
      Tendsto (fun k ↦ falkSolandBound D f (bisectionTree a b (sel k))) atTop
        (𝓝 (∑ j, f j (z j))) ∧
      Tendsto (bestValue (fun y ↦ ∑ j, f j (y j)) x) atTop (𝓝 (∑ j, f j (z j))) := by
  obtain ⟨ω, hω, hR⟩ := exists_isBoxRelaxation_falkSolandRelax hfc hf
  exact exists_isMinOn_and_tendsto_relaxationBoxBound h hR hω hab hD hDc
    (continuousOn_sum_apply hf)

end Bisection

/-! ### Concave quadratic functions: the bound of Kalantari and Rosen -/

section Quadratic

variable {ι : Type*} [Fintype ι] {q c : ι → ℝ} {B : (ι → ℝ) × (ι → ℝ)} {y : ι → ℝ}

/-- `t ↦ q t - c / 2 · t²` is concave for `c ≥ 0`. -/
theorem concaveOn_quadratic {q c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ univ fun t : ℝ ↦ q * t - c / 2 * t ^ 2 := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  have hβ' : β = 1 - α := by linarith
  subst hβ'
  nlinarith [mul_nonneg (mul_nonneg hα hβ) (mul_nonneg hc (sq_nonneg (u - v)))]

/-- The secant of `t ↦ q t - c / 2 · t²` on `[r, s]` ([HT, (47)][HT]):
`q t - c / 2 · t² + c / 2 · (r - t) (s - t) = q t - c / 2 · (r + s) t + c / 2 · r s`. -/
theorem secant_quadratic {q c r s t : ℝ} (ht : t ∈ Icc r s) :
    secant (fun t ↦ q * t - c / 2 * t ^ 2) r s t =
      q * t - c / 2 * t ^ 2 + c / 2 * ((r - t) * (s - t)) := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hrs | hrs
  · subst hrs
    rw [le_antisymm ht.2 ht.1, secant_left]
    ring
  · have h := (sub_pos.2 hrs).ne'
    rw [secant, slope_def_field]
    field_simp
    ring

/-- **The Falk–Soland relaxation of a separable concave quadratic is its αBB underestimator**
with `α = c / 2` on the box ([HT, Proposition VII.18 (1)][HT], (45), the bound of Kalantari and
Rosen [KalantariRosen1987]). -/
theorem falkSolandRelax_quadratic_eq_alphaBB (hy : y ∈ Icc B.1 B.2) :
    falkSolandRelax (fun j t ↦ q j * t - c j / 2 * t ^ 2) B y =
      alphaBB (fun y ↦ ∑ j, (q j * y j - c j / 2 * y j ^ 2)) (fun j ↦ c j / 2) B.1 B.2 y := by
  rw [falkSolandRelax, alphaBB, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ secant_quadratic ⟨hy.1 j, hy.2 j⟩

/-- **The αBB underestimator of a separable concave quadratic is its convex envelope** on the box
([HT, Proposition VII.18 (1)][HT]), for `c ≥ 0`: it is the Falk–Soland relaxation
(`ConvexAnalysis.BranchAndBound.falkSolandRelax_quadratic_eq_alphaBB`), which is the envelope
(`ConvexAnalysis.BranchAndBound.falkSolandRelax_eq_convexEnvelope`). -/
theorem alphaBB_quadratic_eq_convexEnvelope (hc : 0 ≤ c) (hB : B.1 ≤ B.2) (hy : y ∈ Icc B.1 B.2) :
    alphaBB (fun y ↦ ∑ j, (q j * y j - c j / 2 * y j ^ 2)) (fun j ↦ c j / 2) B.1 B.2 y =
      convexEnvelope (Icc B.1 B.2) (fun y ↦ ∑ j, (q j * y j - c j / 2 * y j ^ 2)) y := by
  rw [← falkSolandRelax_quadratic_eq_alphaBB hy]
  exact falkSolandRelax_eq_convexEnvelope hB
    (fun j ↦ (concaveOn_quadratic (hc j)).subset (subset_univ _) (convex_Icc _ _)) hy

/-- The gap of the Falk–Soland relaxation of a separable concave quadratic
([HT, Proposition VII.18][HT], (48)): `∑ j, c j / 2 · (y j - r j) (s j - y j)` on the box. -/
theorem sub_falkSolandRelax_quadratic (hy : y ∈ Icc B.1 B.2) :
    ∑ j, (q j * y j - c j / 2 * y j ^ 2) -
        falkSolandRelax (fun j t ↦ q j * t - c j / 2 * t ^ 2) B y =
      ∑ j, c j / 2 * ((y j - B.1 j) * (B.2 j - y j)) := by
  rw [falkSolandRelax_quadratic_eq_alphaBB hy]
  exact sub_alphaBB (fun y ↦ ∑ j, (q j * y j - c j / 2 * y j ^ 2)) _ _ _ y

/-- **The maximal gap** of the Falk–Soland relaxation of a separable concave quadratic,
`∑ j, c j (s j - r j)² / 8` ([HT, Proposition VII.18 (2)][HT], (46)), for `c ≥ 0`. -/
theorem sub_falkSolandRelax_quadratic_le (hc : 0 ≤ c) (hy : y ∈ Icc B.1 B.2) :
    ∑ j, (q j * y j - c j / 2 * y j ^ 2) -
        falkSolandRelax (fun j t ↦ q j * t - c j / 2 * t ^ 2) B y ≤
      ∑ j, c j * (B.2 j - B.1 j) ^ 2 / 8 := by
  rw [falkSolandRelax_quadratic_eq_alphaBB hy]
  refine (sub_alphaBB_le (f := fun y ↦ ∑ j, (q j * y j - c j / 2 * y j ^ 2))
    (fun j ↦ div_nonneg (hc j) zero_le_two) y).trans_eq ?_
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The maximal gap of the Falk–Soland relaxation of a separable concave quadratic is attained at
the center of the box. -/
theorem sub_falkSolandRelax_quadratic_midpoint (hB : B.1 ≤ B.2) :
    ∑ j, (q j * midpoint ℝ B.1 B.2 j - c j / 2 * midpoint ℝ B.1 B.2 j ^ 2) -
        falkSolandRelax (fun j t ↦ q j * t - c j / 2 * t ^ 2) B (midpoint ℝ B.1 B.2) =
      ∑ j, c j * (B.2 j - B.1 j) ^ 2 / 8 := by
  rw [falkSolandRelax_quadratic_eq_alphaBB (midpoint_mem_Icc hB)]
  refine (sub_alphaBB_midpoint (fun y ↦ ∑ j, (q j * y j - c j / 2 * y j ^ 2))
    (fun j ↦ c j / 2) B.1 B.2).trans ?_
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The gap of the Falk–Soland relaxation of a separable concave quadratic is maximal at the
center of the box** ([HT, Proposition VII.18 (2)][HT]), with the value
`∑ j, c j (s j - r j)² / 8`
(`ConvexAnalysis.BranchAndBound.sub_falkSolandRelax_quadratic_midpoint`); [HT] states only the
bound. -/
theorem isMaxOn_sub_falkSolandRelax_quadratic (hc : 0 ≤ c) (hB : B.1 ≤ B.2) :
    IsMaxOn (fun y ↦ ∑ j, (q j * y j - c j / 2 * y j ^ 2) -
        falkSolandRelax (fun j t ↦ q j * t - c j / 2 * t ^ 2) B y)
      (Icc B.1 B.2) (midpoint ℝ B.1 B.2) := fun y hy ↦ by
  simp only [mem_ofPred_eq]
  rw [sub_falkSolandRelax_quadratic_midpoint hB]
  exact sub_falkSolandRelax_quadratic_le hc hy

end Quadratic

/-! ### Rule (ii): bisection of the edge with the largest gap estimate -/

section Midpoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ → ℝ} {D : Set (ι → ℝ)}
  {a b : ι → ℝ} {pt : (ι → ℝ) × (ι → ℝ) → ι → ℝ} {rule : (ι → ℝ) × (ι → ℝ) → ι × ℝ}
  {σ : (ι → ℝ) × (ι → ℝ) → ι → ℝ}

omit [DecidableEq ι] in
/-- `IsMidpointRule D f pt σ rule`: the cut rule `rule` is rule (ii) of
[HT, Proposition VII.17][HT]: with estimates `σ B i` of the gaps of the summands at the minimizers
`pt B` (the first half of HT's (40)), a box with a feasible point is cut at the midpoint of an edge
with the largest estimate. The second half of (40), `σ → 0` as the edge shrinks, is a hypothesis
of the theorems. All conditions concern boxes with a feasible point only, so `σ B i` may be the
gap itself. -/
structure IsMidpointRule (D : Set (ι → ℝ)) (f : ι → ℝ → ℝ) (pt : (ι → ℝ) × (ι → ℝ) → ι → ℝ)
    (σ : (ι → ℝ) × (ι → ℝ) → ι → ℝ) (rule : (ι → ℝ) × (ι → ℝ) → ι × ℝ) : Prop
    extends IsFalkSolandPoint D f pt where
  /-- On a box with a feasible point, `σ B i` bounds the gap of the summand `i` at `pt B`. -/
  gap_le : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ∩ D).Nonempty → ∀ i,
    falkSolandGap f B i (pt B i) ≤ σ B i
  /-- On a box with a feasible point, the cut coordinate has the largest estimate. -/
  le_fst : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ∩ D).Nonempty → ∀ i : ι, σ B i ≤ σ B (rule B).1
  /-- A box with a feasible point is cut at the midpoint of the edge. -/
  snd_eq : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ∩ D).Nonempty →
    (rule B).2 = (B.1 (rule B).1 + B.2 (rule B).1) / 2

omit [DecidableEq ι] in
/-- The rule (ii) of [HT, Proposition VII.17][HT] for the estimates `σ`: cut an edge with the
largest estimate at its midpoint. -/
noncomputable def midpointRule [Nonempty ι] (σ : (ι → ℝ) × (ι → ℝ) → ι → ℝ)
    (B : (ι → ℝ) × (ι → ℝ)) : ι × ℝ :=
  ((Finset.univ.exists_max_image (σ B) Finset.univ_nonempty).choose,
    (B.1 (Finset.univ.exists_max_image (σ B) Finset.univ_nonempty).choose +
      B.2 (Finset.univ.exists_max_image (σ B) Finset.univ_nonempty).choose) / 2)

omit [DecidableEq ι] in
/-- `ConvexAnalysis.BranchAndBound.midpointRule σ` is rule (ii) for feasible minimizers `pt` and
estimates `σ` of the gaps. -/
theorem isMidpointRule_midpointRule [Nonempty ι] (hpt : IsFalkSolandPoint D f pt)
    (hσ : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ∩ D).Nonempty → ∀ i,
      falkSolandGap f B i (pt B i) ≤ σ B i) :
    IsMidpointRule D f pt σ (midpointRule σ) where
  toIsFalkSolandPoint := hpt
  gap_le := hσ
  le_fst B _ i := (Finset.univ.exists_max_image (σ B) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)
  snd_eq _ _ := rfl

/-- **Rule (ii) is normal** ([HT, Proposition VII.17 (ii)][HT]): if the estimates `σ B i` tend to
`0` uniformly as the edge `i` of `B` shrinks (the second half of (40)), the Falk–Soland bounds on
the tree of boxes cut by rule (ii) are normal for the minimizers `pt`. Some edge is halved
infinitely often along a nested sequence, so it shrinks to a point, and at those steps its
estimate, the largest one, bounds all gaps. Neither continuity nor concavity of the summands is
needed. -/
theorem isNormal_falkSoland_of_isMidpointRule (hab : a ≤ b)
    (hr : IsMidpointRule D f pt σ rule)
    (hσ : ∀ i, ∀ ε > 0, ∃ δ > 0, ∀ B : (ι → ℝ) × (ι → ℝ), a ≤ B.1 → B.1 ≤ B.2 → B.2 ≤ b →
      (Icc B.1 B.2 ∩ D).Nonempty → B.2 i - B.1 i < δ → σ B i < ε) :
    IsNormal D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) fun p ↦ pt (cutTree rule a b p) := by
  intro p hp hne ε hε
  have : Nonempty ι := ⟨(rule (a, b)).1⟩
  obtain ⟨j, hj, hdiff⟩ := exists_frequently_cut (rule := rule) hab hp
  set T : ℕ → (ι → ℝ) × (ι → ℝ) := fun n ↦ cutTree rule a b (p n) with hTdef
  have hT : ∀ n, (T n).1 ≤ (T n).2 := fun n ↦ cutTree_fst_le_snd hab _
  have hTab : ∀ n, a ≤ (T n).1 ∧ (T n).2 ≤ b := fun n ↦ le_cutTree_fst_and_cutTree_snd_le hab _
  have hsucc : ∀ n, ∃ c, T (n + 1) = cut (T n) (rule (T n)).1 (rule (T n)).2 c := by
    intro n
    obtain ⟨c, hc⟩ := hp n
    exact ⟨c, by simp only [hTdef, hc, cutTree_cons]⟩
  have hω : ∀ n, pt (T n) ∈ Icc (T n).1 (T n).2 ∩ D := fun n ↦ hr.mem _ (hne n)
  have hgap : ∀ n, (∑ i, f i (pt (T n) i)) - falkSolandBound D f (T n) =
      ∑ i, falkSolandGap f (T n) i (pt (T n) i) := fun n ↦ by
    rw [falkSolandBound_eq_of_isMinOn (hω n) (hr.isMinOn _ (hne n)), sum_falkSolandGap]
  set ℓ : ℕ → ℝ := fun n ↦ (T n).2 j - (T n).1 j with hℓdef
  have hℓ0 : ∀ n, 0 ≤ ℓ n := fun n ↦ sub_nonneg.2 (hT n j)
  have hℓanti : Antitone ℓ := antitone_cutTree_snd_sub_fst hab hp j
  -- a cut of the edge `j` halves it
  have hhalf : ∀ n, (rule (T n)).1 = j → ℓ (n + 1) = ℓ n / 2 := by
    intro n hn
    obtain ⟨c, hc⟩ := hsucc n
    have hwj : (rule (T n)).2 = ((T n).1 j + (T n).2 j) / 2 := by rw [hr.snd_eq _ (hne n), hn]
    have hmem : ((T n).1 j + (T n).2 j) / 2 ∈ Icc ((T n).1 j) ((T n).2 j) :=
      ⟨by linarith [hT n j], by linarith [hT n j]⟩
    have hcl := max_min_eq (B := T n) hmem
    simp only [hℓdef, hc]
    cases c
    · rw [cut_false]
      simp only [hn, hwj, hcl, update_self]
      ring
    · rw [cut_true]
      simp only [hn, hwj, hcl, update_self]
      ring
  -- so the edge `j` shrinks to a point
  have hℓlim : Tendsto ℓ atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun c hc ↦ Eventually.of_forall fun n ↦ hc.trans_le (hℓ0 n),
      fun δ hδ ↦ ?_⟩
    obtain ⟨n, hn, hd⟩ :=
      (hj.and_eventually (hdiff.eventually (gt_mem_nhds (half_pos hδ)))).exists
    filter_upwards [eventually_ge_atTop n] with m hm
    refine (hℓanti hm).trans_lt ?_
    have := hhalf n hn
    linarith
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨δ, hδ, hσδ⟩ := hσ j (ε / Fintype.card ι) (div_pos hε hcard)
  refine (hj.and_eventually (hℓlim.eventually (gt_mem_nhds hδ))).mono fun n ⟨hn, hℓn⟩ ↦ ?_
  have hσj : σ (T n) j < ε / Fintype.card ι :=
    hσδ (T n) (hTab n).1 (hT n) (hTab n).2 (hne n) hℓn
  have hsum : ∑ i, falkSolandGap f (T n) i (pt (T n) i) ≤ Fintype.card ι * σ (T n) j := by
    calc ∑ i, falkSolandGap f (T n) i (pt (T n) i) ≤ ∑ _i : ι, σ (T n) j :=
          Finset.sum_le_sum fun i _ ↦ (hr.gap_le (T n) (hne n) i).trans (by
            have := hr.le_fst (T n) (hne n) i
            rwa [hn] at this)
      _ = _ := by simp
  have hε' : (Fintype.card ι : ℝ) * (ε / Fintype.card ι) = ε := by field_simp
  change ∑ i, f i (pt (T n) i) - falkSolandBound D f (T n) < ε
  rw [hgap n]
  nlinarith

variable {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool} {x : ℕ → ι → ℝ}

/-- Every run with rule (ii) that evaluates `f` at points at least as good as the minimizers `pt`
is **consistent** in the sense of Horst and Tuy, for estimates `σ` that tend to `0` as the edge
shrinks. -/
theorem isConsistentRun_falkSoland_of_isMidpointRule
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hr : IsMidpointRule D f pt σ rule)
    (hσ : ∀ i, ∀ ε > 0, ∃ δ > 0, ∀ B : (ι → ℝ) × (ι → ℝ), a ≤ B.1 → B.1 ≤ B.2 → B.2 ≤ b →
      (Icc B.1 B.2 ∩ D).Nonempty → B.2 i - B.1 i < δ → σ B i < ε) :
    IsConsistentRun (fun y ↦ ∑ j, f j (y j)) (fun p ↦ falkSolandBound D f (cutTree rule a b p))
      sel x :=
  isConsistentRun_falkSolandBound h hx hab hD hfc (isNormal_falkSoland_of_isMidpointRule hab hr hσ)

/-- **Convergence of the normal rectangular algorithm with rule (ii)** ([HT, Theorem VII.11][HT]
and [HT, Corollary VII.9][HT] for rule (ii)): as
`ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_falkSoland`, for the tree of boxes cut
by rule (ii) with estimates `σ` that tend to `0` as the edge shrinks. -/
theorem exists_isMinOn_and_tendsto_falkSoland_of_isMidpointRule
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hr : IsMidpointRule D f pt σ rule)
    (hσ : ∀ i, ∀ ε > 0, ∃ δ > 0, ∀ B : (ι → ℝ) × (ι → ℝ), a ≤ B.1 → B.1 ≤ B.2 → B.2 ≤ b →
      (Icc B.1 B.2 ∩ D).Nonempty → B.2 i - B.1 i < δ → σ B i < ε) :
    ∃ z ∈ D, IsMinOn (fun y ↦ ∑ j, f j (y j)) D z ∧
      Tendsto (fun k ↦ falkSolandBound D f (cutTree rule a b (sel k))) atTop
        (𝓝 (∑ j, f j (z j))) ∧
      Tendsto (bestValue (fun y ↦ ∑ j, f j (y j)) x) atTop (𝓝 (∑ j, f j (z j))) :=
  exists_isMinOn_and_tendsto_falkSolandBound h hx hab hD hDc hfc hf
    (isNormal_falkSoland_of_isMidpointRule hab hr hσ)

/-- **Cluster points of the incumbent points are global minimizers** for the normal rectangular
algorithm with rule (ii) ([HT, Theorem VII.11][HT]). -/
theorem isMinOn_of_mapClusterPt_of_le_incumbent_falkSoland_of_isMidpointRule
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hr : IsMidpointRule D f pt σ rule)
    (hσ : ∀ i, ∀ ε > 0, ∃ δ > 0, ∀ B : (ι → ℝ) × (ι → ℝ), a ≤ B.1 → B.1 ≤ B.2 → B.2 ≤ b →
      (Icc B.1 B.2 ∩ D).Nonempty → B.2 i - B.1 i < δ → σ B i < ε)
    {y : ℕ → ι → ℝ} (hyD : ∀ k, y k ∈ D)
    (hy : ∀ k, ∑ j, f j (y k j) ≤ bestValue (fun y ↦ ∑ j, f j (y j)) x k) :
    (∃ z, MapClusterPt z atTop y) ∧
      ∀ z, MapClusterPt z atTop y → z ∈ D ∧ IsMinOn (fun y ↦ ∑ j, f j (y j)) D z :=
  isMinOn_of_mapClusterPt_of_le_incumbent_falkSolandBound h hx hab hD hDc hfc hf
    (isNormal_falkSoland_of_isMidpointRule hab hr hσ) hyD hy

/-- **Finite termination with an `ε`-optimal point** for the normal rectangular algorithm with
rule (ii) ([HT, Theorem VII.11][HT]). -/
theorem exists_incumbent_sub_bound_le_falkSoland_of_isMidpointRule
    (h : IsRun D (fun y ↦ ∑ j, f j (y j)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D f (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j (x k j) ≤ ∑ j, f j (pt (cutTree rule a b (sel k)) j)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hr : IsMidpointRule D f pt σ rule)
    (hσ : ∀ i, ∀ ε > 0, ∃ δ > 0, ∀ B : (ι → ℝ) × (ι → ℝ), a ≤ B.1 → B.1 ≤ B.2 → B.2 ≤ b →
      (Icc B.1 B.2 ∩ D).Nonempty → B.2 i - B.1 i < δ → σ B i < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, bestValue (fun y ↦ ∑ j, f j (y j)) x k -
        falkSolandBound D f (cutTree rule a b (sel k)) ≤ ε ∧
      ∃ i ≤ k, ∀ y ∈ D, ∑ j, f j (x i j) ≤ ∑ j, f j (y j) + ε :=
  exists_incumbent_sub_bound_le_falkSolandBound h hx hab hD hfc
    (isNormal_falkSoland_of_isMidpointRule hab hr hσ) hε

variable {q c : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- **The estimates of Kalantari and Rosen bound the gaps** ([HT, (49)][HT], from
[HT, Proposition VII.18 (2)][HT]): for the summand `q j t - c j / 2 · t²`, `c j ≥ 0`, the gap at
every point of the edge is at most `c j (s j - r j)² / 8`. -/
theorem falkSolandGap_quadratic_le {B : (ι → ℝ) × (ι → ℝ)} {j : ι} (hc : 0 ≤ c j) {t : ℝ}
    (ht : t ∈ Icc (B.1 j) (B.2 j)) :
    falkSolandGap (fun j t ↦ q j * t - c j / 2 * t ^ 2) B j t ≤ c j * (B.2 j - B.1 j) ^ 2 / 8 := by
  unfold falkSolandGap
  rw [secant_quadratic ht]
  nlinarith [mul_nonneg hc (sq_nonneg (2 * t - B.1 j - B.2 j))]

omit [DecidableEq ι] in
/-- **The rule of Kalantari and Rosen**: rule (ii) with the estimates `c j (s j - r j)² / 8` of
[HT, (49)][HT], Algorithm VII.7 of [HT, Section VII.4.3][HT] in the coordinates `y`, is
`ConvexAnalysis.BranchAndBound.midpointRule` of these estimates. -/
theorem isMidpointRule_quadratic [Nonempty ι] (hc : 0 ≤ c)
    (hpt : IsFalkSolandPoint D (fun j t ↦ q j * t - c j / 2 * t ^ 2) pt) :
    IsMidpointRule D (fun j t ↦ q j * t - c j / 2 * t ^ 2) pt
      (fun B j ↦ c j * (B.2 j - B.1 j) ^ 2 / 8)
      (midpointRule fun B j ↦ c j * (B.2 j - B.1 j) ^ 2 / 8) :=
  isMidpointRule_midpointRule hpt fun B hne i ↦ by
    have ht := (hpt.mem B hne).1
    exact falkSolandGap_quadratic_le (hc i) ⟨ht.1 i, ht.2 i⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The estimates of Kalantari and Rosen tend to `0` uniformly as the edge shrinks (the second
half of [HT, (40)][HT]). -/
theorem tendsto_kalantariRosen (c : ι → ℝ) (i : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ B : (ι → ℝ) × (ι → ℝ), a ≤ B.1 → B.1 ≤ B.2 → B.2 ≤ b →
      (Icc B.1 B.2 ∩ D).Nonempty → B.2 i - B.1 i < δ → c i * (B.2 i - B.1 i) ^ 2 / 8 < ε := by
  refine ⟨min 1 (ε / (|c i| + 1)), lt_min one_pos (div_pos hε (by positivity)),
    fun B _ hB _ _ hδ ↦ ?_⟩
  have h0 : 0 ≤ B.2 i - B.1 i := sub_nonneg.2 (hB i)
  have h1 : B.2 i - B.1 i < 1 := hδ.trans_le (min_le_left _ _)
  have h2 : B.2 i - B.1 i < ε / (|c i| + 1) := hδ.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h2
  have h3 : c i * (B.2 i - B.1 i) ^ 2 ≤ |c i| * (B.2 i - B.1 i) := by
    calc c i * (B.2 i - B.1 i) ^ 2 ≤ |c i| * (B.2 i - B.1 i) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |c i| * (B.2 i - B.1 i) := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  nlinarith [abs_nonneg (c i)]

/-- **Convergence of the algorithm of Kalantari and Rosen** (Algorithm VII.7 of
[HT, Section VII.4.3][HT] in the coordinates `y`, rule (ii) with the estimates (49)): for the
separable concave quadratic `∑ j, (q j y j - c j / 2 · y j²)`, `c ≥ 0`, on a closed `D` in
`Icc a b`, every rule (ii) with these estimates (with any choice among edges of equal estimate,
for example `ConvexAnalysis.BranchAndBound.midpointRule`, see
`ConvexAnalysis.BranchAndBound.isMidpointRule_quadratic`), and every run that evaluates `F` at
points at least as good as the minimizers `pt`, `F` has a minimizer `z` on `D`, and the bounds and
the incumbent values tend to `F z`. -/
theorem exists_isMinOn_and_tendsto_kalantariRosen
    (h : IsRun D (fun y ↦ ∑ j, (q j * y j - c j / 2 * y j ^ 2)) (cutSet rule a b)
      (fun p ↦ falkSolandBound D (fun j t ↦ q j * t - c j / 2 * t ^ 2) (cutTree rule a b p)) P
      sel x)
    (hx : ∀ k, ∑ j, (q j * x k j - c j / 2 * x k j ^ 2) ≤
      ∑ j, (q j * pt (cutTree rule a b (sel k)) j - c j / 2 * pt (cutTree rule a b (sel k)) j ^ 2))
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hc : 0 ≤ c)
    (hr : IsMidpointRule D (fun j t ↦ q j * t - c j / 2 * t ^ 2) pt
      (fun B j ↦ c j * (B.2 j - B.1 j) ^ 2 / 8) rule) :
    ∃ z ∈ D, IsMinOn (fun y ↦ ∑ j, (q j * y j - c j / 2 * y j ^ 2)) D z ∧
      Tendsto (fun k ↦ falkSolandBound D (fun j t ↦ q j * t - c j / 2 * t ^ 2)
        (cutTree rule a b (sel k))) atTop (𝓝 (∑ j, (q j * z j - c j / 2 * z j ^ 2))) ∧
      Tendsto (bestValue (fun y ↦ ∑ j, (q j * y j - c j / 2 * y j ^ 2)) x) atTop
        (𝓝 (∑ j, (q j * z j - c j / 2 * z j ^ 2))) :=
  exists_isMinOn_and_tendsto_falkSoland_of_isMidpointRule (f := fun j t ↦ q j * t - c j / 2 * t ^ 2)
    h hx hab hD hDc (fun j ↦ (concaveOn_quadratic (hc j)).subset (subset_univ _) (convex_Icc _ _))
    (fun j ↦ by fun_prop) hr fun i _ hε ↦ tendsto_kalantariRosen c i hε

end Midpoint

end BranchAndBound

end ConvexAnalysis
