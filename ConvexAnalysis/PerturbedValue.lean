/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.CalmProblem
public import ConvexAnalysis.ClarkeGradientLimits
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The value function of a perturbed nonsmooth problem

Let `V w` be the infimum of `f` over the points `y ∈ C` with `g i y + p i ≤ 0` and
`h j y + q j = 0`, for the perturbation `w = (p, q)`. Multipliers are the rates of
change of `V`: if no solution of the problem for `w = 0` has an abnormal multiplier, then `V` is
Lipschitz near `0`, and its generalized gradient at `0` lies in the convex hull of the normal
multipliers of all solutions. This is proved in Banach spaces, for any set `C`, if the perturbed
problems have solutions in a compact part of `C`.

## Main definitions

* `ConvexAnalysis.perturbedValue f g h C`: the value function, with values in `EReal`.
* `ConvexAnalysis.HasCompactSolutions f g h C Ω`: the problem has a finite value, and the perturbed
  problems for small `w` have solutions in the compact set `Ω ⊆ C`, unless their value is much
  larger.
* `ConvexAnalysis.solutionsWithin f g h C Ω`: the solutions in `Ω` for `w = 0`.

## Main statements

* `ConvexAnalysis.isCalmProblemAt_of_le_perturbedValue`: a lower Lipschitz bound of the value
  function at `0` makes the problem calm at each solution.
* `ConvexAnalysis.hasCompactSolutions_of_isCompact`,
  `ConvexAnalysis.hasCompactSolutions_self_of_isCompact`: sufficient conditions for
  `ConvexAnalysis.HasCompactSolutions`, a compact sublevel set or a compact set `C`.
* `ConvexAnalysis.HasCompactSolutions.lowerSemicontinuousAt_perturbedValue`: lower semicontinuity at
  `0`, without a constraint qualification.
* `ConvexAnalysis.mem_normalMultipliers_of_hasGradientAt_perturbedValue`: **gradients of the value
  function are normal multipliers** of every solution.
* `ConvexAnalysis.HasCompactSolutions.exists_lipschitzOnWith_perturbedValue`: **the value function
  is finite and Lipschitz near `0`**.
* `ConvexAnalysis.HasCompactSolutions.gradientLimits_perturbedValue_subset`: limits of its gradients
  at `0` are normal multipliers.
* `ConvexAnalysis.HasCompactSolutions.clarkeSubdifferential_perturbedValue_subset`,
  `ConvexAnalysis.HasCompactSolutions.clarkeSubdifferential_perturbedValue_eq`: **its generalized
  gradient at `0`**, an inclusion and a formula; it contains a normal multiplier of some solution
  (`ConvexAnalysis.HasCompactSolutions.exists_mem_normalMultipliers_mem_clarkeSubdifferential`).
* `ConvexAnalysis.HasCompactSolutions.hasStrictFDerivAt_perturbedValue`: strict differentiability if
  all solutions have the same single multiplier; `ConvexAnalysis.hasDerivAt_perturbedValue_single`:
  the derivative if one constraint is perturbed.
* `ConvexAnalysis.HasCompactSolutions.exists_lipschitzOnWith_perturbedValue_of_forall_nonneg`,
  `ConvexAnalysis.HasCompactSolutions.hasStrictFDerivAt_perturbedValue_of_forall_nonneg`: the forms
  for the sufficient conditions of `ClarkeMultiplierRule.lean`.
* `ConvexAnalysis.exists_forall_lipschitzOnWith_constraintMap`: one Lipschitz constant for
  `(f, g, h)` near all points of a compact set, as the theorems assume it.
* `ConvexAnalysis.perturbedValue_eq_neg_abs`: an example with two solutions, smooth data and the
  value function `-|w|`.

## Implementation notes

*Proof.* Clarke computes the normals of the epigraph of `V`. Here the Lipschitz property comes
first, directly from metric regularity (`ConstraintRegularity.lean`): near each solution, points
that are feasible for `w` can be moved to feasible points for `w'` at a cost of `L ‖w' - w‖`, and
near the other points of `Ω` there are no solutions of perturbed problems; compactness gives one
constant. By Rademacher's theorem the generalized gradient is then the convex hull of limits of
gradients of `V`. A gradient `b` of `V` at `w` is a multiplier for each solution `y` of the problem
for `w`: every `z ∈ C` is feasible for the perturbation that adds to `w` the difference of the
constraint values at `y` and `z`, so `f z + ⟪b, (g z, h z)⟫` is minimal over `C` at `z = y`, up to a
small multiple of the distance. Finally, limits of multipliers are multipliers.

*Hypotheses.* The solutions lie in a compact set, as in [Clarke, Hypothesis 6.5.1][Clarke], where
the space has finite dimension. Where a constraint qualification is used, `E` is a Banach space, and
`C` is any set: metric regularity gives points in the closure of `C`, and by compactness of `Ω` a
solution in `Ω` is at least as good. The other results need no completeness. The constraint
qualification is needed at the solutions only. The constant `K` is one Lipschitz constant for
`(f, g, h)` near the points of `Ω`.

*Signs.* The perturbation is added to the constraints, so an increase of `p` makes the feasible set
smaller, and multipliers are gradients of `V` with the sign `+`. In
`ConvexAnalysis.exists_neg_mem_subdifferential_valueFunction` (`KKT.lean`) the constraints are
`g i y ≤ u i`, and `-μ` is a subgradient; there the problem is convex, and no compactness is needed.
`ConvexAnalysis.IsKKTPoint.exists_hasFDerivAt_nlpLocalValue` (`Sensitivity.lean`) is about smooth
data, one solution with second-order conditions and the value on a small ball.

*Not covered:* the parts of [Clarke, Theorem 6.5.2][Clarke] and of its corollaries in which there
may be abnormal multipliers, with asymptotic generalized gradients; and Corollary 4, the bounds for
the directional derivatives of `V` at `0`.

*Other libraries.* Mathlib has no value functions of constrained problems and no open pull request
on them (searched on 2026-12-28 for "value function"). Other projects were compared by reading
module docstrings and statements; nothing is taken from them.
* PaperLib (`google-deepmind/formal-papers`, commit a83cc06).
  `VariationalAnalysis/ParametricValueSubdiff.lean`: the subdifferential of the value function of
  convex problems. `VariationalStability/ExactPenalization.lean`: the value function for perturbed
  constraints and its calmness, without generalized gradients.
  `VariationalAnalysis/ParametricMinimization.lean`: Fréchet and limiting subgradients of the value
  function `x ↦ inf P (x, ·)` of nonconvex problems, in terms of those of `P`.
  `Control/MayerValueFunction.lean`: elements of Clarke's gradient of the value function of an
  optimal control problem.
  `NonlinearProgramming/LagrangeNewton/KKTEnvelope.lean`: the value of a strongly convex problem as
  a differentiable function of the right side of linear equations.
* OptimizationDynamics (`phierhager/OptimizationDynamics`, commit 2cfec3a).
  `Prox/ParametricSensitivity.lean`: continuity of optimal values under Mosco convergence, and
  directional derivatives of `min f (x, p)` over a fixed compact set (Danskin).
* ReasBook (`optpku/ReasBook`) has convex problems: after Beck, the value function of a perturbed
  problem is convex, and the dual solutions are its negated subgradients at `0`
  (`Chap03/Theorem_3_24.lean`, branch `v4.30.0` at 27b1884); after Rockafellar, perturbation
  functions of convex programs and Kuhn–Tucker vectors (`Chap06`, Sections 28 to 31, branch
  `v4.26.0` at 1ca46da).

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Sections 6.4 and 6.5.

## Tags

value function, sensitivity analysis, Lagrange multipliers, Clarke generalized gradient,
perturbed optimization problem, nonsmooth optimization
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal InnerProductSpace Gradient

namespace ConvexAnalysis

variable {ι κ : Type*}

/-! ### The value function -/

section Basic

variable {E : Type*} {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {C Ω : Set E} {x y : E}
  {w : EuclideanSpace ℝ (ι ⊕ κ)}

/-- **The value function** of the perturbed problems, in the sense of [Clarke, Section 6.4][Clarke]:
the infimum of `f` over `ConvexAnalysis.perturbedFeasibleSet g h C w`. It is `⊤` if there is no
feasible point, and `⊥` if `f` is not bounded below on the feasible points. -/
noncomputable def perturbedValue (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (C : Set E)
    (w : EuclideanSpace ℝ (ι ⊕ κ)) : EReal :=
  ⨅ y ∈ perturbedFeasibleSet g h C w, (f y : EReal)

/-- The value is at most the objective at a feasible point. -/
theorem perturbedValue_le (hy : y ∈ perturbedFeasibleSet g h C w) :
    perturbedValue f g h C w ≤ f y :=
  iInf₂_le y hy

/-- The value is less than `⊤` if and only if the perturbed problem has a feasible point. -/
theorem perturbedValue_lt_top_iff :
    perturbedValue f g h C w < ⊤ ↔ (perturbedFeasibleSet g h C w).Nonempty := by
  simp [perturbedValue, iInf_lt_iff, Set.Nonempty]

/-- At a solution of the perturbed problem the objective is the value. -/
theorem perturbedValue_eq_of_isMinOn (hy : y ∈ perturbedFeasibleSet g h C w)
    (hmin : IsMinOn f (perturbedFeasibleSet g h C w) y) : perturbedValue f g h C w = f y :=
  (perturbedValue_le hy).antisymm (le_iInf₂ fun _ hz ↦ EReal.coe_le_coe_iff.2 (hmin hz))

/-- **The solutions in a set** `Ω` of the problem without perturbation. -/
def solutionsWithin (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (C Ω : Set E) : Set E :=
  {x ∈ Ω | x ∈ perturbedFeasibleSet g h C 0 ∧ (f x : EReal) = perturbedValue f g h C 0}

/-- Membership in the set of solutions, unfolded. -/
theorem mem_solutionsWithin : x ∈ solutionsWithin f g h C Ω ↔
    x ∈ Ω ∧ x ∈ perturbedFeasibleSet g h C 0 ∧ (f x : EReal) = perturbedValue f g h C 0 :=
  Iff.rfl

/-- The solutions are the feasible points of `Ω` that minimize `f` over the feasible set. -/
theorem mem_solutionsWithin_iff : x ∈ solutionsWithin f g h C Ω ↔
    x ∈ Ω ∧ x ∈ perturbedFeasibleSet g h C 0 ∧ IsMinOn f (perturbedFeasibleSet g h C 0) x := by
  refine and_congr_right fun _ ↦ and_congr_right fun hx ↦
    ⟨fun he y hy ↦ EReal.coe_le_coe_iff.1 (he.trans_le (perturbedValue_le hy)),
      fun h ↦ (perturbedValue_eq_of_isMinOn hx h).symm⟩

/-- The value decreases if the perturbations of the inequalities decrease. -/
theorem perturbedValue_le_of_le {w' : EuclideanSpace ℝ (ι ⊕ κ)} (hι : ∀ i, w' (.inl i) ≤ w (.inl i))
    (hκ : ∀ j, w' (.inr j) = w (.inr j)) : perturbedValue f g h C w' ≤ perturbedValue f g h C w :=
  biInf_mono (perturbedFeasibleSet_subset hι hκ)

variable [Fintype ι] [Fintype κ]

/-- **A lower Lipschitz bound of the value function implies calmness**,
[Clarke, Proposition 6.4.2][Clarke]: if `f x - M * ‖w‖` is at most the value for all small `w`, then
the problem is calm at `x`. Clarke assumes that the value is finite and `x` a solution, for which
`f x` is the value at `0`. -/
theorem isCalmProblemAt_of_le_perturbedValue [TopologicalSpace E] {M : ℝ}
    (hV : ∀ᶠ w in 𝓝 0, ((f x - M * ‖w‖ : ℝ) : EReal) ≤ perturbedValue f g h C w) :
    IsCalmProblemAt f g h C x := by
  refine ⟨M, ?_⟩
  filter_upwards [(continuous_snd.tendsto (x, (0 : EuclideanSpace ℝ (ι ⊕ κ)))).eventually hV]
    with p hp hpF
  linarith [EReal.coe_le_coe_iff.1 (hp.trans (perturbedValue_le hpF))]

/-- **Solutions of the perturbed problems in a compact set**, in the sense of
[Clarke, Hypothesis 6.5.1][Clarke]: the problem has a finite value `V 0`, and for all small `w` with
`V w < V 0 + ε` the perturbed problem has a solution in the compact set `Ω ⊆ C`. The perturbed
problems may be infeasible, and there may be other solutions outside `Ω`. Clarke's hypothesis also
says that the space has finite dimension. -/
structure HasCompactSolutions (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (C Ω : Set E)
    [TopologicalSpace E] : Prop where
  /-- `Ω` is compact. -/
  isCompact : IsCompact Ω
  /-- `Ω` is a part of `C`. -/
  subset : Ω ⊆ C
  /-- The problem has a feasible point. -/
  ne_top : perturbedValue f g h C 0 ≠ ⊤
  /-- The objective is bounded below on the feasible set. -/
  ne_bot : perturbedValue f g h C 0 ≠ ⊥
  /-- For small perturbations, a value that is not much larger than the original one is attained in
  `Ω`. -/
  exists_solution : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (ι ⊕ κ)),
    perturbedValue f g h C w < perturbedValue f g h C 0 + ε →
      ∃ y ∈ Ω, y ∈ perturbedFeasibleSet g h C w ∧ (f y : EReal) ≤ perturbedValue f g h C w

/-- The sublevel sets of a lower semicontinuous function on a closed set are closed. -/
private theorem isClosed_inter_preimage_Iic [TopologicalSpace E] {φ : E → ℝ} (hΩ : IsClosed Ω)
    (hφ : LowerSemicontinuousOn φ Ω) (b : ℝ) : IsClosed (Ω ∩ φ ⁻¹' Iic b) := by
  obtain ⟨v, hv, e⟩ := lowerSemicontinuousOn_iff_preimage_Iic.1 hφ b
  rw [e]
  exact hΩ.inter hv

omit [Fintype ι] [Fintype κ] in
/-- The feasible points in a closed part of `C` form a closed set. -/
private theorem isClosed_inter_perturbedFeasibleSet [TopologicalSpace E] (hΩ : IsClosed Ω)
    (hΩC : Ω ⊆ C) (hg : ∀ i, LowerSemicontinuousOn (g i) Ω) (hh : ∀ j, ContinuousOn (h j) Ω)
    (w : EuclideanSpace ℝ (ι ⊕ κ)) : IsClosed (Ω ∩ perturbedFeasibleSet g h C w) := by
  have e : Ω ∩ perturbedFeasibleSet g h C w =
      (Ω ∩ ⋂ i, (Ω ∩ g i ⁻¹' Iic (-w (.inl i)))) ∩ ⋂ j, (Ω ∩ h j ⁻¹' {-w (.inr j)}) := by
    ext y
    simp only [mem_inter_iff, mem_perturbedFeasibleSet, mem_iInter, mem_preimage, mem_Iic,
      mem_singleton_iff, ← add_eq_zero_iff_eq_neg, le_neg_iff_add_nonpos_right]
    exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨⟨h1, fun i ↦ ⟨h1, h3 i⟩⟩, fun j ↦ ⟨h1, h4 j⟩⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, hΩC h1, fun i ↦ (h2 i).2, fun j ↦ (h3 j).2⟩⟩
  rw [e]
  exact (hΩ.inter (isClosed_iInter fun i ↦ isClosed_inter_preimage_Iic hΩ (hg i) _)).inter
    (isClosed_iInter fun j ↦ (hh j).preimage_isClosed_of_isClosed hΩ isClosed_singleton)

omit [Fintype ι] [Fintype κ] in
/-- The compact set in `ConvexAnalysis.HasCompactSolutions` may be enlarged within `C`. -/
theorem HasCompactSolutions.mono [TopologicalSpace E] {Ω' : Set E}
    (hΩ : HasCompactSolutions f g h C Ω) (hΩ' : IsCompact Ω') (hsub : Ω ⊆ Ω') (hC : Ω' ⊆ C) :
    HasCompactSolutions f g h C Ω' :=
  ⟨hΩ', hC, hΩ.ne_top, hΩ.ne_bot, let ⟨ε, hε, H⟩ := hΩ.exists_solution
    ⟨ε, hε, H.mono fun _ hw hV ↦ let ⟨y, hy, hyF⟩ := hw hV; ⟨y, hsub hy, hyF⟩⟩⟩

omit [Fintype ι] [Fintype κ] in
/-- **A growth condition**, variant of the remark after [Clarke, Hypothesis 6.5.1][Clarke]: if some
sublevel set `{y ∈ C | f y ≤ r}` is compact, `f` and the `g i` are lower semicontinuous on it and
the `h j` continuous, and there is a feasible point with `f x < r`, then the perturbed problems have
their solutions in this set. -/
theorem hasCompactSolutions_of_isCompact [TopologicalSpace E] [T2Space E] {r : ℝ}
    (hr : IsCompact {y ∈ C | f y ≤ r}) (hf : LowerSemicontinuousOn f {y ∈ C | f y ≤ r})
    (hg : ∀ i, LowerSemicontinuousOn (g i) {y ∈ C | f y ≤ r})
    (hh : ∀ j, ContinuousOn (h j) {y ∈ C | f y ≤ r})
    (hx : ∃ x ∈ C, (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0) ∧ f x < r) :
    HasCompactSolutions f g h C {y ∈ C | f y ≤ r} := by
  set Ω := {y ∈ C | f y ≤ r} with hΩ
  -- a value below `r` is attained
  have key : ∀ w, perturbedValue f g h C w < r →
      ∃ y ∈ Ω, y ∈ perturbedFeasibleSet g h C w ∧ (f y : EReal) ≤ perturbedValue f g h C w := by
    intro w hw
    obtain ⟨z, hz, hzr⟩ : ∃ z ∈ perturbedFeasibleSet g h C w, (f z : EReal) < r := by
      simpa [perturbedValue, iInf_lt_iff] using hw
    have hzΩ : z ∈ Ω := ⟨hz.1, (EReal.coe_lt_coe_iff.1 hzr).le⟩
    have hcl := isClosed_inter_perturbedFeasibleSet hr.isClosed (sep_subset _ _) hg hh w
    obtain ⟨y, hy, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
      (s := Ω ∩ perturbedFeasibleSet g h C w) ⟨z, hzΩ, hz⟩
      (hr.of_isClosed_subset hcl inter_subset_left) (hf.mono inter_subset_left)
    refine ⟨y, hy.1, hy.2, le_iInf₂ fun v hv ↦ EReal.coe_le_coe_iff.2 ?_⟩
    rcases le_or_gt (f v) r with h1 | h1
    · exact hmin ⟨⟨hv.1, h1⟩, hv⟩
    · exact hy.1.2.trans h1.le
  obtain ⟨x, hxC, hgx, hhx, hxr⟩ := hx
  have hx0 : x ∈ perturbedFeasibleSet g h C 0 := by
    rw [perturbedFeasibleSet_zero]
    exact ⟨hxC, hgx, hhx⟩
  have hVx : perturbedValue f g h C 0 ≤ f x := perturbedValue_le hx0
  obtain ⟨y, hy, hy0, hyV⟩ := key 0 (hVx.trans_lt (EReal.coe_lt_coe_iff.2 hxr))
  have hVy := (perturbedValue_le (f := f) hy0).antisymm hyV
  refine ⟨hr, fun y hy ↦ hy.1, hVy ▸ EReal.coe_ne_top _, hVy ▸ EReal.coe_ne_bot _, r - f y, ?_,
    .of_forall fun w hw ↦ key w (hw.trans_eq ?_)⟩
  · rw [hVy, EReal.coe_le_coe_iff] at hVx
    linarith
  · rw [hVy, ← EReal.coe_add, add_sub_cancel]

omit [Fintype ι] [Fintype κ] in
/-- If `C` is compact, `f` and the `g i` are lower semicontinuous on `C`, the `h j` are continuous
on `C` and the problem has a feasible point, then the perturbed problems have their solutions in a
compact set. -/
theorem hasCompactSolutions_self_of_isCompact [TopologicalSpace E] [T2Space E]
    (hC : IsCompact C) (hf : LowerSemicontinuousOn f C) (hg : ∀ i, LowerSemicontinuousOn (g i) C)
    (hh : ∀ j, ContinuousOn (h j) C) (hx : ∃ x ∈ C, (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0) :
    HasCompactSolutions f g h C C := by
  obtain ⟨x, hxC, hgx, hhx⟩ := hx
  have hsub : {y ∈ C | f y ≤ f x + 1} ⊆ C := sep_subset _ _
  exact (hasCompactSolutions_of_isCompact
    (hC.of_isClosed_subset (isClosed_inter_preimage_Iic hC.isClosed hf _) hsub) (hf.mono hsub)
    (fun i ↦ (hg i).mono hsub) (fun j ↦ (hh j).mono hsub)
    ⟨x, hxC, hgx, hhx, lt_add_one _⟩).mono hC hsub le_rfl

omit [Fintype ι] [Fintype κ] in
/-- The solutions in `Ω` form a compact set. -/
theorem HasCompactSolutions.isCompact_solutionsWithin [TopologicalSpace E] [T2Space E]
    (hΩ : HasCompactSolutions f g h C Ω) (hf : LowerSemicontinuousOn f Ω)
    (hg : ∀ i, LowerSemicontinuousOn (g i) Ω) (hh : ∀ j, ContinuousOn (h j) Ω) :
    IsCompact (solutionsWithin f g h C Ω) := by
  have hcl := hΩ.isCompact.isClosed
  have e : solutionsWithin f g h C Ω = (Ω ∩ perturbedFeasibleSet g h C 0) ∩
      (Ω ∩ f ⁻¹' Iic (perturbedValue f g h C 0).toReal) := by
    ext y
    simp only [mem_solutionsWithin, mem_inter_iff, mem_preimage, mem_Iic,
      ← EReal.coe_le_coe_iff, EReal.coe_toReal hΩ.ne_top hΩ.ne_bot]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h1, h3.le⟩, fun ⟨⟨h1, h2⟩, _, h3⟩ ↦
      ⟨h1, h2, h3.antisymm (perturbedValue_le h2)⟩⟩
  rw [e]
  exact hΩ.isCompact.of_isClosed_subset
    ((isClosed_inter_perturbedFeasibleSet hcl hΩ.subset hg hh 0).inter
      (isClosed_inter_preimage_Iic hcl hf _)) (inter_subset_left.trans inter_subset_left)

end Basic

/-! ### Lower semicontinuity -/

section LowerSemicontinuous

variable [Fintype ι] [Fintype κ] {E : Type*} [TopologicalSpace E] {f : E → ℝ} {g : ι → E → ℝ}
  {h : κ → E → ℝ} {C Ω : Set E}

omit [Fintype ι] [Fintype κ] in
private theorem HasCompactSolutions.zero_lt (hΩ : HasCompactSolutions f g h C Ω) {ε : ℝ}
    (hε : 0 < ε) : perturbedValue f g h C 0 < perturbedValue f g h C 0 + ε := by
  rw [← EReal.coe_toReal hΩ.ne_top hΩ.ne_bot, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  exact lt_add_of_pos_right _ hε

omit [Fintype ι] [Fintype κ] in
/-- Solutions of perturbed problems cluster at feasible points. -/
private theorem exists_tendsto_of_eventually_mem {α : Type*} {l : Ultrafilter α}
    {w : α → EuclideanSpace ℝ (ι ⊕ κ)} {w₀ : EuclideanSpace ℝ (ι ⊕ κ)} {y : α → E}
    (hΩ : IsCompact Ω) (hΩC : Ω ⊆ C) (hg : ∀ i, LowerSemicontinuousOn (g i) Ω)
    (hh : ∀ j, ContinuousOn (h j) Ω) (hw : Tendsto w l (𝓝 w₀)) (hyΩ : ∀ᶠ a in l, y a ∈ Ω)
    (hy : ∀ᶠ a in l, y a ∈ perturbedFeasibleSet g h C (w a)) :
    ∃ x ∈ Ω, x ∈ perturbedFeasibleSet g h C w₀ ∧ Tendsto y l (𝓝[Ω] x) := by
  obtain ⟨x, hx, hlim⟩ := hΩ.ultrafilter_le_nhds' (l.map y) hyΩ
  have hlim : Tendsto y l (𝓝[Ω] x) := tendsto_nhdsWithin_iff.2 ⟨hlim, hyΩ⟩
  have hc : ∀ c, Tendsto (fun a ↦ w a c) l (𝓝 (w₀ c)) := fun c ↦
    ((EuclideanSpace.proj c : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] ℝ).continuous.tendsto w₀).comp hw
  refine ⟨x, hx, ?_, hlim⟩
  refine ⟨hΩC hx, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_contra! h0
    obtain ⟨b, hb, hbg⟩ := exists_between (neg_lt_iff_pos_add.2 h0)
    obtain ⟨a, h1, h2, h3⟩ := ((hlim.eventually (hg i x hx b hbg)).and
      (hy.and ((hc (.inl i)).eventually (lt_mem_nhds (neg_lt.1 hb))))).exists
    linarith [h2.2.1 i]
  · have h1 : Tendsto (fun a ↦ h j (y a) + w a (.inr j)) l (𝓝 (h j x + w₀ (.inr j))) :=
      ((hh j x hx).tendsto.comp hlim).add (hc (.inr j))
    exact tendsto_nhds_unique_of_eventuallyEq h1 tendsto_const_nhds (hy.mono fun a ha ↦ ha.2.2 j)

omit [Fintype ι] [Fintype κ] in
/-- **The value function is lower semicontinuous at `0`** if the perturbed problems have solutions
in a compact set `Ω` on which `f` and the `g i` are lower semicontinuous and the `h j` continuous.
No constraint qualification is needed. -/
theorem HasCompactSolutions.lowerSemicontinuousAt_perturbedValue
    (hΩ : HasCompactSolutions f g h C Ω) (hf : LowerSemicontinuousOn f Ω)
    (hg : ∀ i, LowerSemicontinuousOn (g i) Ω) (hh : ∀ j, ContinuousOn (h j) Ω) :
    LowerSemicontinuousAt (perturbedValue f g h C) 0 := by
  intro b hb
  by_contra hne
  obtain ⟨ε, hε, hsol⟩ := hΩ.exists_solution
  have : (𝓝 (0 : EuclideanSpace ℝ (ι ⊕ κ)) ⊓ 𝓟 {w | ¬b < perturbedValue f g h C w}).NeBot :=
    frequently_mem_iff_neBot.1 (not_eventually.1 hne)
  let l := Ultrafilter.of (𝓝 (0 : EuclideanSpace ℝ (ι ⊕ κ)) ⊓ 𝓟 {w | ¬b < perturbedValue f g h C w})
  have hl := Ultrafilter.of_le
    (𝓝 (0 : EuclideanSpace ℝ (ι ⊕ κ)) ⊓ 𝓟 {w | ¬b < perturbedValue f g h C w})
  have h0 : Tendsto id (l : Filter (EuclideanSpace ℝ (ι ⊕ κ))) (𝓝 0) := hl.trans inf_le_left
  have hb' : ∀ᶠ w in (l : Filter (EuclideanSpace ℝ (ι ⊕ κ))), perturbedValue f g h C w ≤ b :=
    Filter.Eventually.mono (hl.trans inf_le_right (mem_principal_self _)) fun w hw ↦ not_lt.1 hw
  have hy : ∀ᶠ w in (l : Filter (EuclideanSpace ℝ (ι ⊕ κ))),
      ∃ y ∈ Ω, y ∈ perturbedFeasibleSet g h C w ∧ (f y : EReal) ≤ b := by
    filter_upwards [h0.eventually hsol, hb'] with w hw hwb
    obtain ⟨y, h1, h2, h3⟩ := hw (hwb.trans_lt (hb.trans (hΩ.zero_lt hε)))
    exact ⟨y, h1, h2, h3.trans hwb⟩
  obtain ⟨y, hy⟩ := hy.choice
  obtain ⟨x, hx, hxF, hlim⟩ := exists_tendsto_of_eventually_mem hΩ.isCompact hΩ.subset hg hh h0
    (hy.mono fun w h ↦ h.1) (hy.mono fun w h ↦ h.2.1)
  obtain ⟨c, hbc, hcx⟩ := EReal.lt_iff_exists_real_btwn.1 (hb.trans_le (perturbedValue_le hxF))
  obtain ⟨w, h1, h2⟩ := ((hlim.eventually (hf x hx c (EReal.coe_lt_coe_iff.1 hcx))).and hy).exists
  exact absurd ((EReal.coe_lt_coe_iff.2 h1).trans_le h2.2.2) hbc.not_gt

end LowerSemicontinuous

/-! ### Gradients of the value function are multipliers -/

section Gradient

variable [Fintype ι] [Fintype κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
  {g : ι → E → ℝ} {h : κ → E → ℝ} {C Ω U : Set E} {x y : E} {K : ℝ≥0} {k : ℝ}
  {w b : EuclideanSpace ℝ (ι ⊕ κ)}

/-- Adding constants to the constraints does not change the generalized directional derivatives of
the Lagrangian. -/
theorem clarkeDeriv_clarkeLagrangian_add_const (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ)
    (C : Set E) (k l : ℝ) (r p : ι → ℝ) (s q : κ → ℝ) (u v : E) :
    clarkeDeriv (clarkeLagrangian f (fun i z ↦ g i z + p i) (fun j z ↦ h j z + q j) C k l r s) u v =
      clarkeDeriv (clarkeLagrangian f g h C k l r s) u v := by
  have e : clarkeLagrangian f (fun i z ↦ g i z + p i) (fun j z ↦ h j z + q j) C k l r s =
      clarkeLagrangian f g h C k l r s + fun _ ↦ ∑ i, r i * p i + ∑ j, s j * q j := by
    ext z
    simp only [clarkeLagrangian_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  rw [e, clarkeDeriv_add_of_hasStrictFDerivAt (hasStrictFDerivAt_const _ _), zero_apply,
    EReal.coe_zero, add_zero]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A solution that stays feasible along `w + t • d` bounds the derivative of the value. -/
private theorem inner_nonpos_of_eventually_mem (hy : (f y : EReal) = perturbedValue f g h C w)
    (hbot : ∀ᶠ w' in 𝓝 w, perturbedValue f g h C w' ≠ ⊥)
    (hd : HasGradientAt (fun w ↦ (perturbedValue f g h C w).toReal) b w)
    {d : EuclideanSpace ℝ (ι ⊕ κ)}
    (hdy : ∀ᶠ t in 𝓝[>] (0 : ℝ), y ∈ perturbedFeasibleSet g h C (w + t • d)) : ⟪b, d⟫_ℝ ≤ 0 := by
  have h1 := (hd.hasFDerivAt.hasLineDerivAt d).tendsto_slope_zero_right
  rw [InnerProductSpace.toDual_apply_apply] at h1
  have h2 : Tendsto (fun t : ℝ ↦ w + t • d) (𝓝[>] 0) (𝓝 w) := by
    have : Continuous fun t : ℝ ↦ w + t • d := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h1 ?_
  filter_upwards [hdy, h2.eventually hbot, self_mem_nhdsWithin] with t ht htb (ht0 : 0 < t)
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht0.le) (sub_nonpos.2 ?_)
  rw [← hy, EReal.toReal_coe]
  exact EReal.toReal_le_toReal (perturbedValue_le ht) htb (EReal.coe_ne_top _)

/-- **Gradients of the value function are normal multipliers**: let `y` solve the problem for the
perturbation `w`, and let the value function have the gradient `b` at `w`. Then
`b` is a normal multiplier at `y` of the problem with the constraints `g i + p i` and `h j + q j`.
It is the same for every solution `y`. The set `C` is arbitrary and no constraint qualification is
needed. Of the value near `w` only `≠ ⊥` is assumed; where it is `⊤`, the real function in `hd` has
the value `0`. -/
theorem mem_normalMultipliers_of_hasGradientAt_perturbedValue
    (hyw : y ∈ perturbedFeasibleSet g h C w) (hy : (f y : EReal) ≤ perturbedValue f g h C w)
    (hbot : ∀ᶠ w' in 𝓝 w, perturbedValue f g h C w' ≠ ⊥)
    (hd : HasGradientAt (fun w ↦ (perturbedValue f g h C w).toReal) b w) (hU : U ∈ 𝓝 y)
    (hL : LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K ≤ k) :
    b ∈ normalMultipliers f (fun i z ↦ g i z + w (.inl i)) (fun j z ↦ h j z + w (.inr j)) C k
      y := by
  classical
  replace hy := hy.antisymm (perturbedValue_le hyw)
  have hnn : ∀ i, 0 ≤ b (.inl i) := fun i ↦ by
    have := inner_nonpos_of_eventually_mem (d := -EuclideanSpace.single (.inl i) 1) hy hbot hd
      (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        refine ⟨hyw.1, fun i' ↦ ?_, fun j ↦ ?_⟩
        · have h1 := hyw.2.1 i'
          have h2 : 0 ≤ t * (EuclideanSpace.single (Sum.inl i : ι ⊕ κ) (1 : ℝ)) (.inl i') := by
            refine mul_nonneg ht.le ?_
            rw [PiLp.single_apply]
            split_ifs <;> norm_num
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
          linarith
        · simpa using hyw.2.2 j)
    simpa [inner_neg_right, EuclideanSpace.inner_single_right] using this
  refine ⟨zero_le_one, hnn, fun i ↦ ?_, ?_⟩
  · -- an inactive constraint stays feasible in both directions
    rcases (hyw.2.1 i).lt_or_eq with hi | hi
    · have := inner_nonpos_of_eventually_mem (d := EuclideanSpace.single (.inl i) 1) hy hbot hd
        (by
          filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hi)] with t ht
          refine ⟨hyw.1, fun i' ↦ ?_, fun j ↦ ?_⟩
          · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
              Sum.inl.injEq]
            split_ifs with hii
            · subst hii
              linarith [ht.2]
            · simpa using hyw.2.1 i'
          · simpa using hyw.2.2 j)
      have h0 : b (.inl i) = 0 := le_antisymm
        (by simpa [EuclideanSpace.inner_single_right] using this) (hnn i)
      rw [h0, zero_mul]
    · rw [hi, mul_zero]
  · -- the Lagrangian has a local minimum over `C`, up to a small multiple of the distance
    set G := constraintMap g h
    set F := constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h
    set r : Unit ⊕ ι → ℝ := Sum.elim (fun _ ↦ 1) fun i ↦ b (.inl i)
    set s : κ → ℝ := fun j ↦ b (.inr j)
    set Λ : E → ℝ := ∑ i, r i • Sum.elim (fun _ : Unit ↦ f) g i + ∑ j, s j • h j with hΛ
    set N : ℝ≥0 := NNReal.sqrt (∑ i, ‖r i‖₊ ^ 2 + ∑ j, ‖s j‖₊ ^ 2)
    have hΛL : LipschitzOnWith (N * K) Λ U := lipschitzOnWith_sum_smul_add_sum_smul hL r s
    have hΛe : ∀ z, Λ z = f z + ⟪b, G z⟫_ℝ := fun z ↦ by
      simp [hΛ, r, s, G, PiLp.inner_apply, Fintype.sum_sum_type, constraintMap, mul_comm, add_assoc]
    have hGL : LipschitzOnWith K G U := LipschitzOnWith.of_constraintMap_sumElim hL
    have hmin : ∀ σ : ℝ≥0, 0 < σ → IsLocalMinOn (fun z ↦ Λ z + σ * ‖z - y‖) C y := by
      intro σ hσ
      have hδ : (0 : ℝ) < σ / (K + 1) := div_pos hσ (by positivity)
      have hlim : Tendsto (fun z ↦ w + (G y - G z)) (𝓝 y) (𝓝 w) := by
        have := ((hGL.continuousOn.continuousAt hU).tendsto.const_sub (G y)).const_add w
        simpa using this
      have hlo := (hasFDerivAt_iff_isLittleO.1 hd.hasFDerivAt).bound hδ
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [hlim.eventually hlo, hlim.eventually hbot, hU] with z hz hzb hzU hzC
      have hzF : z ∈ perturbedFeasibleSet g h C (w + (G y - G z)) := by
        refine ⟨hzC, fun i ↦ ?_, fun j ↦ ?_⟩
        · have := hyw.2.1 i
          simp only [PiLp.add_apply, PiLp.sub_apply, G, constraintMap_inl]
          linarith
        · have := hyw.2.2 j
          simp only [PiLp.add_apply, PiLp.sub_apply, G, constraintMap_inr]
          linarith
      have h1 : (perturbedValue f g h C (w + (G y - G z))).toReal ≤ f z :=
        EReal.toReal_le_toReal (perturbedValue_le hzF) hzb (EReal.coe_ne_top _)
      rw [← hy, EReal.toReal_coe, InnerProductSpace.toDual_apply_apply, add_sub_cancel_left,
        inner_sub_right] at hz
      have h2 : ‖G y - G z‖ ≤ K * ‖z - y‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm]
        exact hGL.dist_le_mul z hzU y (mem_of_mem_nhds hU)
      have h3 : σ / (K + 1) * ‖G y - G z‖ ≤ σ * ‖z - y‖ := by
        calc (σ : ℝ) / (K + 1) * ‖G y - G z‖ ≤ σ / (K + 1) * ((K + 1) * ‖z - y‖) := by
              gcongr
              exact h2.trans (by gcongr; exact (lt_add_one _).le)
          _ = σ * ‖z - y‖ := by field_simp
      have h4 := (abs_le.1 hz).1
      simp only [hΛe, sub_self, norm_zero, mul_zero, add_zero]
      linarith
    have hσ0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h0 := zero_mem_clarkeSubdifferentialDual_of_tendsto_multiplier (C := C) (r₀ := r)
      (s₀ := s) (k₀ := N * k) hU hL (tendsto_const_nhds (x := y)) hσ0
      (by simpa using hσ0.const_add (N * k) : Tendsto (fun σ ↦ N * k + σ) _ (𝓝 (N * k)))
      tendsto_const_nhds tendsto_const_nhds fun v ↦ by
        filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
        lift σ to ℝ≥0 using hσ.le
        have hσL : LipschitzWith σ fun z ↦ (σ : ℝ) * ‖z - y‖ := LipschitzWith.of_dist_le_mul
          fun z z' ↦ by
            rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.abs_eq]
            gcongr
            simpa [dist_eq_norm] using abs_norm_sub_norm_le (z - y) (z' - y)
        have h2 := (isLocalMin_add_mul_infDist_iff (k := N * k + σ) hU
          (hΛL.add hσL.lipschitzOnWith) hyw.1 (by push_cast; gcongr)).2
          (hmin σ (by exact_mod_cast hσ))
        have h3 := clarkeDeriv_nonneg_of_isLocalMin h2 v
        have e : (fun z ↦ Λ z + (σ : ℝ) * ‖z - y‖ + (N * k + σ) * infDist z C) =
            (Λ + (N * k + σ : ℝ) • (infDist · C)) + fun z ↦ (σ : ℝ) * ‖z - y‖ := by
          ext z
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [e] at h3
        refine h3.trans ((clarkeDeriv_add_le univ_mem hσL.lipschitzOnWith v).trans ?_)
        exact add_le_add le_rfl (clarkeDeriv_le univ_mem hσL.lipschitzOnWith v)
    have e1 : clarkeLagrangian f g h C k 1 (fun i ↦ b (.inl i)) (fun j ↦ b (.inr j)) =
        Λ + (N * k : ℝ) • (infDist · C) := by
      have hN : (N : ℝ) = √(1 ^ 2 + ∑ i, b (.inl i) ^ 2 + ∑ j, b (.inr j) ^ 2) := by
        simp [N, r, s, Fintype.sum_sum_type]
      ext z
      simp [clarkeLagrangian_apply, hN, hΛ, r, s, Fintype.sum_sum_type, mul_comm]
    intro v
    rw [clarkeDeriv_clarkeLagrangian_add_const, e1]
    exact h0 v

end Gradient

/-! ### Lipschitz continuity and the generalized gradient -/

section Lipschitz

variable [Fintype ι] [Fintype κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
  {g : ι → E → ℝ} {h : κ → E → ℝ} {C Ω : Set E} {K : ℝ≥0} {k : ℝ}

omit [NormedSpace ℝ E] in
/-- **One Lipschitz constant for a compact set**: if `f` and all constraints are Lipschitz near each
point of a compact set `Ω`, then there is one constant `K` such that `(f, g, h)` is Lipschitz with
constant `K` near each point of `Ω`. -/
theorem exists_forall_lipschitzOnWith_constraintMap (hΩ : IsCompact Ω)
    (hf : ∀ x ∈ Ω, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ x ∈ Ω, ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ x ∈ Ω, ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U) :
    ∃ K : ℝ≥0, ∀ x ∈ Ω, ∃ U ∈ 𝓝 x,
      LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U := by
  refine hΩ.induction_on (p := fun t ↦ ∃ K : ℝ≥0, ∀ x ∈ t, ∃ U ∈ 𝓝 x,
      LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U)
    ⟨0, by simp⟩ (fun s t hst ⟨K, hK⟩ ↦ ⟨K, fun x hx ↦ hK x (hst hx)⟩)
    (fun s t ⟨K, hK⟩ ⟨L, hL⟩ ↦ ⟨max K L, ?_⟩) fun x hx ↦ ?_
  · rintro x (hx | hx)
    · exact let ⟨U, hU, h⟩ := hK x hx; ⟨U, hU, h.weaken (le_max_left _ _)⟩
    · exact let ⟨U, hU, h⟩ := hL x hx; ⟨U, hU, h.weaken (le_max_right _ _)⟩
  · obtain ⟨K, U, hU, hL⟩ := exists_lipschitzOnWith_constraintMap
      (g := Sum.elim (fun _ : Unit ↦ f) g) (Sum.rec (fun _ ↦ hf x hx) (hg x hx)) (hh x hx)
    exact ⟨interior U, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hU), K, fun y hy ↦
      ⟨U, mem_interior_iff_mem_nhds.1 hy, hL⟩⟩

omit [Fintype ι] [Fintype κ] [NormedSpace ℝ E] in
/-- The problem has a solution in `Ω`. -/
theorem HasCompactSolutions.nonempty_solutionsWithin (hΩ : HasCompactSolutions f g h C Ω) :
    (solutionsWithin f g h C Ω).Nonempty := by
  obtain ⟨ε, hε, hsol⟩ := hΩ.exists_solution
  obtain ⟨x, hx, hxF, hxV⟩ := hsol.self_of_nhds (hΩ.zero_lt hε)
  exact ⟨x, hx, hxF, hxV.antisymm (perturbedValue_le hxF)⟩

omit [NormedSpace ℝ E] in
/-- Near a solution in `Ω`, a point of the closure of `C` that is feasible for a small perturbation
is no better than some point of `Ω` feasible for the same perturbation. The compactness of `Ω`
replaces the completeness of `C`. -/
private theorem HasCompactSolutions.eventually_exists_le_of_mem_closure
    (hΩ : HasCompactSolutions f g h C Ω)
    (hL : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x,
      LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) {x : E}
    (hx : x ∈ solutionsWithin f g h C Ω) :
    ∀ᶠ p : E × EuclideanSpace ℝ (ι ⊕ κ) in 𝓝 (x, 0),
      p.1 ∈ perturbedFeasibleSet g h (closure C) p.2 →
        ∃ z ∈ perturbedFeasibleSet g h C p.2, f z ≤ f p.1 := by
  have hfc : ∀ {y U}, U ∈ 𝓝 y →
      LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U → ContinuousAt f y :=
    fun hU h ↦ (LipschitzOnWith.of_constraintMap_inl h (.inl ())).continuousOn.continuousAt hU
  obtain ⟨U, hU, hLU⟩ := hL x hx.1
  obtain ⟨ε, hε, hsol⟩ := hΩ.exists_solution
  have h1 := continuous_fst.tendsto (x, (0 : EuclideanSpace ℝ (ι ⊕ κ)))
  have h2 := continuous_snd.tendsto (x, (0 : EuclideanSpace ℝ (ι ⊕ κ)))
  filter_upwards [h1.eventually (eventually_mem_nhds_iff.2 hU), h2.eventually hsol.eventually_nhds,
    h1.eventually ((hfc hU hLU).eventually_lt_const (lt_add_of_pos_right (f x) hε))]
    with p hpU hpS hpf hpF
  have : (𝓝[C] p.1).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hpF.1
  have hfp : Tendsto f (𝓝[C] p.1) (𝓝 (f p.1)) :=
    (hfc hpU hLU).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨d, hd, hdF⟩ := exists_tendsto_zero_of_mem_perturbedFeasibleSet_closure hpF
    ((LipschitzOnWith.of_constraintMap_sumElim hLU).continuousOn.continuousAt
      hpU).continuousWithinAt
  have hlim : Tendsto (fun z ↦ p.2 + d z) (𝓝[C] p.1) (𝓝 p.2) := by
    simpa using hd.const_add p.2
  -- the points `z ∈ C` near `p.1` are no better than solutions in `Ω`
  have hev : ∀ᶠ z in 𝓝[C] p.1, ∃ y ∈ Ω, y ∈ perturbedFeasibleSet g h C (p.2 + d z) ∧
      f y ≤ f z := by
    filter_upwards [hlim.eventually hpS, hfp.eventually_lt_const hpf, self_mem_nhdsWithin]
      with z hz hzf hzC
    have hV := perturbedValue_le (f := f) (hdF z hzC)
    obtain ⟨y, hy, hyF, hyV⟩ := hz (hV.trans_lt (by
      rw [← hx.2.2, ← EReal.coe_add]
      exact EReal.coe_lt_coe_iff.2 hzf))
    exact ⟨y, hy, hyF, EReal.coe_le_coe_iff.1 (hyV.trans hV)⟩
  obtain ⟨y, hy⟩ := hev.choice
  let l := Ultrafilter.of (𝓝[C] p.1)
  have hl : (l : Filter E) ≤ 𝓝[C] p.1 := Ultrafilter.of_le _
  obtain ⟨z, hz, hzF, hzl⟩ := exists_tendsto_of_eventually_mem (l := l) hΩ.isCompact hΩ.subset
    (fun i x hx ↦ let ⟨_, hU, h⟩ := hL x hx
      ((LipschitzOnWith.of_constraintMap_inl h (.inr i)).continuousOn.continuousAt
        hU).continuousWithinAt.lowerSemicontinuousWithinAt)
    (fun j x hx ↦ let ⟨_, hU, h⟩ := hL x hx
      ((LipschitzOnWith.of_constraintMap_inr h j).continuousOn.continuousAt hU).continuousWithinAt)
    (hlim.mono_left hl) (hl (hy.mono fun _ h ↦ h.1)) (hl (hy.mono fun _ h ↦ h.2.1))
  obtain ⟨Uz, hUz, hLz⟩ := hL z hz
  exact ⟨z, hzF, le_of_tendsto_of_tendsto ((hfc hUz hLz).tendsto.comp
    (hzl.mono_right nhdsWithin_le_nhds)) (hfp.mono_left hl) (hl (hy.mono fun _ h ↦ h.2.2))⟩

/-- **The value function is finite and Lipschitz near `0`**, part of Corollary 1 to
[Clarke, Theorem 6.5.2][Clarke], if the perturbed problems have solutions in a compact set `Ω` and
no solution in `Ω` for `w = 0` has an abnormal multiplier for some `k ≥ K`, where `K` is a Lipschitz
constant of `(f, g, h)` near each point of `Ω`. Clarke has a closed set `C` in finite dimension and
`k > K`; here the space is complete and `C` is any set. -/
theorem HasCompactSolutions.exists_lipschitzOnWith_perturbedValue [CompleteSpace E]
    (hΩ : HasCompactSolutions f g h C Ω)
    (hL : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x,
      LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K ≤ k)
    (hcq : ∀ x ∈ solutionsWithin f g h C Ω, NoAbnormalMultiplierAt g h C k x) :
    ∃ L : ℝ≥0, ∃ W ∈ 𝓝 (0 : EuclideanSpace ℝ (ι ⊕ κ)),
      (∀ w ∈ W, perturbedValue f g h C w ≠ ⊤ ∧ perturbedValue f g h C w ≠ ⊥) ∧
        LipschitzOnWith L (fun w ↦ (perturbedValue f g h C w).toReal) W := by
  -- a neighborhood of each point of `Ω` in which all solutions can be moved
  have hloc : ∀ x ∈ solutionsWithin f g h C Ω, ∃ L : ℝ≥0, ∃ N ∈ 𝓝 x,
      ∃ W ∈ 𝓝 (0 : EuclideanSpace ℝ (ι ⊕ κ)), ∀ w ∈ W, ∀ w' ∈ W,
        ∀ y ∈ N ∩ perturbedFeasibleSet g h C w,
          ∃ z ∈ perturbedFeasibleSet g h C w', f z ≤ f y + L * ‖w' - w‖ := by
    intro x hx
    obtain ⟨U, hU, hLU⟩ := hL x hx.1
    have hf := LipschitzOnWith.of_constraintMap_inl hLU (.inl ())
    have hxF := hx.2.1
    rw [perturbedFeasibleSet_zero] at hxF
    obtain ⟨m, hm, N, hN, W, hW, H⟩ :=
      (noAbnormalMultiplierAt_closure_iff.2 (hcq x hx)).exists_dist_le_mul_norm_sub hxF.2.1 hxF.2.2
        (IsClosed.exists_isComplete_inter isClosed_closure x) hU
        (LipschitzOnWith.of_constraintMap_sumElim hLU) hk
    lift m to ℝ≥0 using hm.le
    -- the solution found in the closure of `C` is replaced by one in `C`
    obtain ⟨N', hN', W', hW', hNW'⟩ := mem_nhds_prod_iff.1
      (hΩ.eventually_exists_le_of_mem_closure hL hx)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hN')
    have hδ : 0 < ε / 2 / (2 * (m + 1)) := by positivity
    refine ⟨K * m, N ∩ ball x (ε / 2), inter_mem hN (ball_mem_nhds x (half_pos hε)),
      W ∩ W' ∩ ball 0 (ε / 2 / (2 * (m + 1))),
      inter_mem (inter_mem hW hW') (ball_mem_nhds 0 hδ),
      fun w hw w' hw' y hy ↦ ?_⟩
    obtain ⟨z, hz, hd⟩ := H w w' hw'.1.1 y
      ⟨hy.1.1, subset_closure hy.2.1, hy.2.2⟩
    have h1 : ‖w' - w‖ < ε / 2 / (m + 1) := by
      have h2 := norm_sub_le w' w
      have h3 := mem_ball_zero_iff.1 hw.2
      have h4 := mem_ball_zero_iff.1 hw'.2
      have h5 : ε / 2 / (m + 1) = ε / 2 / (2 * (m + 1)) + ε / 2 / (2 * (m + 1)) := by
        field_simp
        norm_num
      linarith
    have h2 : dist z y < ε / 2 := by
      calc dist z y ≤ m * ‖w' - w‖ := hd
        _ ≤ (m + 1) * ‖w' - w‖ := by gcongr; exact (lt_add_one _).le
        _ < (m + 1) * (ε / 2 / (m + 1)) := by gcongr
        _ = ε / 2 := by field_simp
    have hyb := mem_ball.1 hy.1.2
    have hzb : z ∈ U ∩ N' := hb (by rw [mem_ball]; linarith [dist_triangle z y x])
    have h3 := hf.dist_le_mul z hzb.1 y (hb (by rw [mem_ball]; linarith)).1
    obtain ⟨z', hz', hle⟩ := hNW' (mk_mem_prod hzb.2 hw'.1.2) hz
    have h4 := (le_abs_self _).trans ((Real.dist_eq _ _).symm.trans_le h3)
    simp only [Sum.elim_inl] at h4
    have h5 : (K : ℝ) * dist z y ≤ K * (m * ‖w' - w‖) := by gcongr
    exact ⟨z', hz', by push_cast; linarith⟩
  -- the value is at most slightly larger than at `0`
  have husc : ∀ c : ℝ, perturbedValue f g h C 0 < c →
      ∀ᶠ w in 𝓝 0, perturbedValue f g h C w < c := by
    intro c hc
    obtain ⟨x, hx⟩ := hΩ.nonempty_solutionsWithin
    obtain ⟨L, N, hN, W, hW, H⟩ := hloc x hx
    rw [← hx.2.2, EReal.coe_lt_coe_iff] at hc
    have h1 : Tendsto (fun w : EuclideanSpace ℝ (ι ⊕ κ) ↦ f x + L * ‖w‖) (𝓝 0) (𝓝 (f x)) := by
      have : Continuous fun w : EuclideanSpace ℝ (ι ⊕ κ) ↦ f x + L * ‖w‖ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hW, h1.eventually_lt_const hc] with w hw hwc
    obtain ⟨z, hz, hd⟩ := H 0 (mem_of_mem_nhds hW) w hw x ⟨mem_of_mem_nhds hN, hx.2.1⟩
    rw [sub_zero] at hd
    exact (perturbedValue_le hz).trans_lt (EReal.coe_lt_coe_iff.2 (hd.trans_lt hwc))
  -- one constant for all of `Ω`, by compactness
  obtain ⟨L, W, hW, H⟩ : ∃ L : ℝ≥0, ∃ W ∈ 𝓝 (0 : EuclideanSpace ℝ (ι ⊕ κ)),
      ∀ w ∈ W, ∀ w' ∈ W, ∀ y ∈ Ω, y ∈ perturbedFeasibleSet g h C w →
        (f y : EReal) ≤ perturbedValue f g h C w →
          ∃ z ∈ perturbedFeasibleSet g h C w', f z ≤ f y + L * ‖w' - w‖ := by
    refine hΩ.isCompact.induction_on (p := fun t ↦ ∃ L : ℝ≥0,
      ∃ W ∈ 𝓝 (0 : EuclideanSpace ℝ (ι ⊕ κ)), ∀ w ∈ W, ∀ w' ∈ W, ∀ y ∈ t,
        y ∈ perturbedFeasibleSet g h C w → (f y : EReal) ≤ perturbedValue f g h C w →
          ∃ z ∈ perturbedFeasibleSet g h C w', f z ≤ f y + L * ‖w' - w‖)
      ⟨0, univ, univ_mem, by simp⟩
      (fun s t hst ⟨L, W, hW, H⟩ ↦ ⟨L, W, hW, fun w hw w' hw' y hy ↦ H w hw w' hw' y (hst hy)⟩)
      (fun s t ⟨L, W, hW, H⟩ ⟨L', W', hW', H'⟩ ↦ ⟨max L L', W ∩ W', inter_mem hW hW', ?_⟩)
      fun x hx ↦ ?_
    · rintro w hw w' hw' y (hy | hy) hyF hyV
      · obtain ⟨z, hz, hd⟩ := H w hw.1 w' hw'.1 y hy hyF hyV
        exact ⟨z, hz, hd.trans (by gcongr; exact le_max_left _ _)⟩
      · obtain ⟨z, hz, hd⟩ := H' w hw.2 w' hw'.2 y hy hyF hyV
        exact ⟨z, hz, hd.trans (by gcongr; exact le_max_right _ _)⟩
    · by_cases hxS : x ∈ solutionsWithin f g h C Ω
      · obtain ⟨L, N, hN, W, hW, H⟩ := hloc x hxS
        exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, L, W, hW, fun w hw w' hw' y hy hyF _ ↦
          H w hw w' hw' y ⟨hy, hyF⟩⟩
      · -- no solution of a perturbed problem is near `x`
        obtain ⟨U, hU, hLU⟩ := hL x hx
        have hfc : ContinuousAt f x :=
          (LipschitzOnWith.of_constraintMap_inl hLU (.inl ())).continuousOn.continuousAt hU
        have hgc : ∀ i, ContinuousAt (g i) x := fun i ↦
          (LipschitzOnWith.of_constraintMap_inl hLU (.inr i)).continuousOn.continuousAt hU
        have hhc : ∀ j, ContinuousAt (h j) x := fun j ↦
          (LipschitzOnWith.of_constraintMap_inr hLU j).continuousOn.continuousAt hU
        have hno : ∀ᶠ p : E × EuclideanSpace ℝ (ι ⊕ κ) in 𝓝 (x, 0),
            p.1 ∈ perturbedFeasibleSet g h C p.2 →
              (f p.1 : EReal) ≤ perturbedValue f g h C p.2 → False := by
          have h1 := continuous_fst.tendsto (x, (0 : EuclideanSpace ℝ (ι ⊕ κ)))
          have h2 := continuous_snd.tendsto (x, (0 : EuclideanSpace ℝ (ι ⊕ κ)))
          have hc : ∀ c, Tendsto (fun p : E × EuclideanSpace ℝ (ι ⊕ κ) ↦ p.2 c) (𝓝 (x, 0))
              (𝓝 0) := fun c ↦ ((EuclideanSpace.proj c :
                EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] ℝ).continuous.tendsto 0).comp h2
          by_cases hxF : x ∈ perturbedFeasibleSet g h C 0
          · have hlt : perturbedValue f g h C 0 < f x :=
              (perturbedValue_le hxF).lt_of_ne fun he ↦ hxS ⟨hx, hxF, he.symm⟩
            obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
            filter_upwards [h2.eventually (husc c hc1),
              h1.eventually (hfc.eventually_const_lt (EReal.coe_lt_coe_iff.1 hc2))]
              with p hp1 hp2 _ hpV
            exact (hpV.trans_lt hp1).not_gt (EReal.coe_lt_coe_iff.2 hp2)
          · rw [mem_perturbedFeasibleSet, not_and_or, not_and_or] at hxF
            rcases hxF with hxF | hxF | hxF
            · exact absurd (hΩ.subset hx) hxF
            · simp only [PiLp.zero_apply, add_zero, not_forall, not_le] at hxF
              obtain ⟨i, hi⟩ := hxF
              have h3 := ((hgc i).tendsto.comp h1).add (hc (.inl i))
              rw [add_zero] at h3
              filter_upwards [h3.eventually_const_lt hi] with p hp hpF _
              exact hp.not_ge (hpF.2.1 i)
            · simp only [PiLp.zero_apply, add_zero, not_forall] at hxF
              obtain ⟨j, hj⟩ := hxF
              have h3 := ((hhc j).tendsto.comp h1).add (hc (.inr j))
              rw [add_zero] at h3
              filter_upwards [h3.eventually_ne hj] with p hp hpF _
              exact hp (hpF.2.2 j)
        obtain ⟨N, hN, W, hW, hNW⟩ := mem_nhds_prod_iff.1 hno
        exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, 0, W, hW, fun w hw w' hw' y hy hyF hyV ↦
          (hNW (mk_mem_prod hy hw) hyF hyV).elim⟩
  obtain ⟨ε, hε, hsol⟩ := hΩ.exists_solution
  have hVε : perturbedValue f g h C 0 + ε =
      (((perturbedValue f g h C 0).toReal + ε : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_toReal hΩ.ne_top hΩ.ne_bot]
  have hev : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (ι ⊕ κ)), ∃ y ∈ Ω, y ∈ perturbedFeasibleSet g h C w ∧
      perturbedValue f g h C w = f y := by
    filter_upwards [hsol, husc _ (hVε ▸ hΩ.zero_lt hε)] with w h1 h2
    obtain ⟨y, hy, hyF, hyV⟩ := h1 (h2.trans_eq hVε.symm)
    exact ⟨y, hy, hyF, (perturbedValue_le hyF).antisymm hyV⟩
  have key : ∀ w ∈ W ∩ {w | ∃ y ∈ Ω, y ∈ perturbedFeasibleSet g h C w ∧
      perturbedValue f g h C w = f y}, ∀ w' ∈ W ∩ {w | ∃ y ∈ Ω, y ∈ perturbedFeasibleSet g h C w ∧
        perturbedValue f g h C w = f y}, (perturbedValue f g h C w').toReal ≤
          (perturbedValue f g h C w).toReal + L * ‖w' - w‖ := by
    rintro w ⟨hw, y, hy, hyF, hyV⟩ w' ⟨hw', y', -, -, hyV'⟩
    obtain ⟨z, hz, hd⟩ := H w hw w' hw' y hy hyF hyV.ge
    rw [hyV, EReal.toReal_coe]
    exact (EReal.toReal_le_toReal (perturbedValue_le hz) (hyV' ▸ EReal.coe_ne_bot _)
      (EReal.coe_ne_top _)).trans hd
  refine ⟨L, _, inter_mem hW hev, fun w ⟨_, y, _, _, hyV⟩ ↦
    ⟨hyV ▸ EReal.coe_ne_top _, hyV ▸ EReal.coe_ne_bot _⟩, .of_dist_le_mul fun w hw w' hw' ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  have h1 := key w hw w' hw'
  have h2 := key w' hw' w hw
  rw [norm_sub_rev] at h1
  constructor <;> linarith

/-- **Limits of gradients of the value function are normal multipliers**, the key step behind
`ConvexAnalysis.HasCompactSolutions.clarkeSubdifferential_perturbedValue_subset`, without a convex
hull: under the same hypotheses, every limit of gradients `∇V (w n)` with `w n → 0` is a normal
multiplier of some solution in `Ω`. -/
theorem HasCompactSolutions.gradientLimits_perturbedValue_subset [CompleteSpace E]
    (hΩ : HasCompactSolutions f g h C Ω)
    (hL : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x,
      LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K ≤ k)
    (hcq : ∀ x ∈ solutionsWithin f g h C Ω, NoAbnormalMultiplierAt g h C k x) :
    gradientLimits (fun w ↦ (perturbedValue f g h C w).toReal) 0 ∅ ⊆
      ⋃ x ∈ solutionsWithin f g h C Ω, normalMultipliers f g h C k x := by
  obtain ⟨L, W, hW, hfin, hLip⟩ := hΩ.exists_lipschitzOnWith_perturbedValue hL hk hcq
  intro b hb
  obtain ⟨w, hw, hd, hb⟩ := hb
  have hf : ∀ x ∈ Ω, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U := fun x hx ↦
    let ⟨U, hU, h⟩ := hL x hx
    ⟨K, U, hU, LipschitzOnWith.of_constraintMap_inl h (.inl ())⟩
  have hg : ∀ x ∈ Ω, ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U := fun x hx i ↦
    let ⟨U, hU, h⟩ := hL x hx
    ⟨K, U, hU, LipschitzOnWith.of_constraintMap_inl h (.inr i)⟩
  have hh : ∀ x ∈ Ω, ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U := fun x hx j ↦
    let ⟨U, hU, h⟩ := hL x hx
    ⟨K, U, hU, LipschitzOnWith.of_constraintMap_inr h j⟩
  have hcont : ∀ {φ : E → ℝ} {x : E}, (∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K φ U) →
      ContinuousAt φ x := fun ⟨_, _, hU, h⟩ ↦ h.continuousOn.continuousAt hU
  -- solutions of the perturbed problems, of which the gradients are multipliers
  obtain ⟨ε, hε, hsol⟩ := hΩ.exists_solution
  have hVc := hLip.continuousOn.continuousAt hW
  have hev : ∀ᶠ n in atTop, ∃ y ∈ Ω, y ∈ perturbedFeasibleSet g h C (w n) ∧
      f y = (perturbedValue f g h C (w n)).toReal ∧ ∇ (fun w ↦ (perturbedValue f g h C w).toReal)
        (w n) ∈ normalMultipliers f (fun i z ↦ g i z + w n (.inl i))
          (fun j z ↦ h j z + w n (.inr j)) C k y := by
    filter_upwards [hw.eventually hsol, hw.eventually (eventually_mem_nhds_iff.2 hW),
      (hVc.tendsto.comp hw).eventually_lt_const (lt_add_of_pos_right _ hε)] with n h1 h2 h3
    have hn := hfin _ (mem_of_mem_nhds h2)
    obtain ⟨y, hy, hyF, hyV⟩ := h1 (by
      rw [← EReal.coe_toReal hn.1 hn.2, ← EReal.coe_toReal hΩ.ne_top hΩ.ne_bot, ← EReal.coe_add]
      exact EReal.coe_lt_coe_iff.2 h3)
    obtain ⟨U, hU, hLU⟩ := hL y hy
    refine ⟨y, hy, hyF, ?_, mem_normalMultipliers_of_hasGradientAt_perturbedValue hyF hyV
      (mem_of_superset h2 fun w hw ↦ (hfin w hw).2) (hd n).2.hasGradientAt hU hLU hk⟩
    rw [(perturbedValue_le hyF).antisymm hyV, EReal.toReal_coe]
  obtain ⟨y, hy⟩ := hev.choice
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨x, hx, hxF, hlim⟩ := exists_tendsto_of_eventually_mem (l := l) hΩ.isCompact hΩ.subset
    (fun i x hx ↦ (hcont (hg x hx i)).continuousWithinAt.lowerSemicontinuousWithinAt)
    (fun j x hx ↦ (hcont (hh x hx j)).continuousWithinAt) (hw.mono_left hl)
    (hl (hy.mono fun n h ↦ h.1)) (hl (hy.mono fun n h ↦ h.2.1))
  replace hlim := hlim.mono_right nhdsWithin_le_nhds
  have hfx : f x = (perturbedValue f g h C 0).toReal := tendsto_nhds_unique_of_eventuallyEq
    ((hcont (hf x hx)).tendsto.comp hlim) ((hVc.tendsto.comp hw).mono_left hl)
    (hl (hy.mono fun n h ↦ h.2.2.1))
  have hxS : x ∈ solutionsWithin f g h C Ω :=
    ⟨hx, hxF, by rw [hfx, EReal.coe_toReal hΩ.ne_top hΩ.ne_bot]⟩
  refine mem_iUnion₂.2 ⟨x, hxS, ?_⟩
  have hc : ∀ {u : ℕ → EuclideanSpace ℝ (ι ⊕ κ)} {a}, Tendsto u l (𝓝 a) →
      ∀ c, Tendsto (fun n ↦ u n c) l (𝓝 (a c)) := fun hu c ↦
    ((EuclideanSpace.proj c : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] ℝ).continuous.tendsto _).comp hu
  have hb' := hc (hb.mono_left hl)
  have hw' := hc (hw.mono_left hl)
  have hM : ∀ᶠ n in (l : Filter ℕ), IsClarkeMultiplier f (fun i z ↦ g i z + w n (.inl i))
      (fun j z ↦ h j z + w n (.inr j)) C k (y n) 1
      (fun i ↦ ∇ (fun w ↦ (perturbedValue f g h C w).toReal) (w n) (.inl i))
      (fun j ↦ ∇ (fun w ↦ (perturbedValue f g h C w).toReal) (w n) (.inr j)) :=
    (hy.mono fun n h ↦ h.2.2.2).filter_mono hl
  refine ⟨zero_le_one, fun i ↦ ge_of_tendsto (hb' (.inl i)) (hM.mono fun n h ↦ h.nonneg i),
    fun i ↦ ?_, zero_mem_clarkeSubdifferentialDual_clarkeLagrangian_of_tendsto (hf x hx) (hg x hx)
      (hh x hx) hlim (tendsto_const_nhds (x := k)) tendsto_const_nhds
      (tendsto_pi_nhds.2 fun i ↦ hb' (.inl i)) (tendsto_pi_nhds.2 fun j ↦ hb' (.inr j))
      (hM.mono fun n h ↦ ?_)⟩
  · have h1 := (hb' (.inl i)).mul (((hcont (hg x hx i)).tendsto.comp hlim).add (hw' (.inl i)))
    rw [PiLp.zero_apply, add_zero] at h1
    exact tendsto_nhds_unique_of_eventuallyEq h1 tendsto_const_nhds
      (hM.mono fun n h ↦ h.complementary i)
  · intro v
    have h1 := h.zero_mem v
    rwa [clarkeDeriv_clarkeLagrangian_add_const] at h1

/-- **The generalized gradient of the value function**, part of Corollary 1 to
[Clarke, Theorem 6.5.2][Clarke]: under the hypotheses of
`ConvexAnalysis.HasCompactSolutions.exists_lipschitzOnWith_perturbedValue`, `∂_C V 0` lies in the
convex hull of the normal multipliers of all solutions in `Ω`. The solutions cannot be replaced by a
single one (`ConvexAnalysis.perturbedValue_eq_neg_abs`). Clarke has finite dimension. -/
theorem HasCompactSolutions.clarkeSubdifferential_perturbedValue_subset [CompleteSpace E]
    (hΩ : HasCompactSolutions f g h C Ω)
    (hL : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x,
      LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K ≤ k)
    (hcq : ∀ x ∈ solutionsWithin f g h C Ω, NoAbnormalMultiplierAt g h C k x) :
    clarkeSubdifferential (fun w ↦ (perturbedValue f g h C w).toReal) 0 ⊆
      convexHull ℝ (⋃ x ∈ solutionsWithin f g h C Ω, normalMultipliers f g h C k x) := by
  obtain ⟨L, W, hW, -, hLip⟩ := hΩ.exists_lipschitzOnWith_perturbedValue hL hk hcq
  borelize (EuclideanSpace ℝ (ι ⊕ κ))
  rw [clarkeSubdifferential_eq_convexHull_gradientLimits (μ := MeasureTheory.Measure.addHaar)
    (S := ∅) hW hLip MeasureTheory.measure_empty]
  exact convexHull_mono (hΩ.gradientLimits_perturbedValue_subset hL hk hcq)

/-- **A formula for the generalized gradient of the value function**, special case of
[Clarke, Theorem 6.5.2][Clarke]: if no solution in `Ω` has an abnormal multiplier, then `∂_C V 0` is
the convex hull of those normal multipliers of the solutions that it contains. Clarke's formula also
allows abnormal multipliers; these enter with the asymptotic generalized gradient, and the convex
hull is closed. He has finite dimension. -/
theorem HasCompactSolutions.clarkeSubdifferential_perturbedValue_eq [CompleteSpace E]
    (hΩ : HasCompactSolutions f g h C Ω)
    (hL : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x,
      LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K ≤ k)
    (hcq : ∀ x ∈ solutionsWithin f g h C Ω, NoAbnormalMultiplierAt g h C k x) :
    clarkeSubdifferential (fun w ↦ (perturbedValue f g h C w).toReal) 0 =
      convexHull ℝ ((⋃ x ∈ solutionsWithin f g h C Ω, normalMultipliers f g h C k x) ∩
        clarkeSubdifferential (fun w ↦ (perturbedValue f g h C w).toReal) 0) := by
  refine subset_antisymm ?_ (convexHull_min inter_subset_right (convex_clarkeSubdifferential _ _))
  obtain ⟨L, W, hW, -, hLip⟩ := hΩ.exists_lipschitzOnWith_perturbedValue hL hk hcq
  borelize (EuclideanSpace ℝ (ι ⊕ κ))
  have e := clarkeSubdifferential_eq_convexHull_gradientLimits
    (μ := MeasureTheory.Measure.addHaar) (S := ∅) hW hLip MeasureTheory.measure_empty
  refine e.le.trans (convexHull_mono (subset_inter
    (hΩ.gradientLimits_perturbedValue_subset hL hk hcq) ?_))
  exact (subset_convexHull ℝ _).trans e.ge

/-- **Some normal multiplier is a generalized gradient of the value function**, special case of
Corollary 3 to [Clarke, Theorem 6.5.2][Clarke]: if no solution in `Ω` has an abnormal multiplier,
then some solution has a normal multiplier in `∂_C V 0`. Clarke allows abnormal multipliers and
assumes instead that `∂_C V 0` is not empty, for example that the problem is calm. -/
theorem HasCompactSolutions.exists_mem_normalMultipliers_mem_clarkeSubdifferential [CompleteSpace E]
    (hΩ : HasCompactSolutions f g h C Ω)
    (hL : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x,
      LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K ≤ k)
    (hcq : ∀ x ∈ solutionsWithin f g h C Ω, NoAbnormalMultiplierAt g h C k x) :
    ∃ x ∈ solutionsWithin f g h C Ω, ∃ b ∈ normalMultipliers f g h C k x,
      b ∈ clarkeSubdifferential (fun w ↦ (perturbedValue f g h C w).toReal) 0 := by
  obtain ⟨L, W, hW, -, hLip⟩ := hΩ.exists_lipschitzOnWith_perturbedValue hL hk hcq
  have h1 := nonempty_clarkeSubdifferential hW hLip
  rw [hΩ.clarkeSubdifferential_perturbedValue_eq hL hk hcq, convexHull_nonempty_iff] at h1
  obtain ⟨b, hb, hbV⟩ := h1
  obtain ⟨x, hx, hbx⟩ := mem_iUnion₂.1 hb
  exact ⟨x, hx, b, hbx, hbV⟩

/-- **The value function is strictly differentiable**, more general than Corollary 2 to
[Clarke, Theorem 6.5.2][Clarke]: if, in addition to the hypotheses of
`ConvexAnalysis.HasCompactSolutions.exists_lipschitzOnWith_perturbedValue`, no solution in `Ω` has a
normal multiplier other than `b`, then `V` is strictly differentiable at `0` with gradient `b`.
Clarke has a single solution, in finite dimension. -/
theorem HasCompactSolutions.hasStrictFDerivAt_perturbedValue [CompleteSpace E]
    (hΩ : HasCompactSolutions f g h C Ω)
    (hL : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x,
      LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K ≤ k)
    (hcq : ∀ x ∈ solutionsWithin f g h C Ω, NoAbnormalMultiplierAt g h C k x)
    {b : EuclideanSpace ℝ (ι ⊕ κ)}
    (hb : ∀ x ∈ solutionsWithin f g h C Ω, normalMultipliers f g h C k x ⊆ {b}) :
    HasStrictFDerivAt (fun w ↦ (perturbedValue f g h C w).toReal) (innerSL ℝ b) 0 := by
  obtain ⟨L, W, hW, -, hLip⟩ := hΩ.exists_lipschitzOnWith_perturbedValue hL hk hcq
  refine hasStrictFDerivAt_of_clarkeSubdifferential_subset_singleton hW hLip
    ((hΩ.clarkeSubdifferential_perturbedValue_subset hL hk hcq).trans ?_)
  exact convexHull_min (iUnion₂_subset hb) (convex_singleton b)

/-- **The value function is finite and Lipschitz near `0`**, with one Lipschitz constant for each
function at each point of `Ω` and the constraint qualification for all `k ≥ 0`, as the sufficient
conditions of `ClarkeMultiplierRule.lean` give it. -/
theorem HasCompactSolutions.exists_lipschitzOnWith_perturbedValue_of_forall_nonneg [CompleteSpace E]
    (hΩ : HasCompactSolutions f g h C Ω)
    (hf : ∀ x ∈ Ω, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ x ∈ Ω, ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ x ∈ Ω, ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hcq : ∀ x ∈ solutionsWithin f g h C Ω, ∀ k, 0 ≤ k → NoAbnormalMultiplierAt g h C k x) :
    ∃ L : ℝ≥0, ∃ W ∈ 𝓝 (0 : EuclideanSpace ℝ (ι ⊕ κ)),
      (∀ w ∈ W, perturbedValue f g h C w ≠ ⊤ ∧ perturbedValue f g h C w ≠ ⊥) ∧
        LipschitzOnWith L (fun w ↦ (perturbedValue f g h C w).toReal) W :=
  let ⟨K, hL⟩ := exists_forall_lipschitzOnWith_constraintMap hΩ.isCompact hf hg hh
  hΩ.exists_lipschitzOnWith_perturbedValue hL le_rfl fun x hx ↦ hcq x hx K K.2

/-- **The value function is strictly differentiable**, with the hypotheses of
`ConvexAnalysis.HasCompactSolutions.exists_lipschitzOnWith_perturbedValue_of_forall_nonneg`, if no
solution in `Ω` has a normal multiplier other than `b` for any `k ≥ 0`. For smooth data with
`C = univ` the normal multipliers are given by
`ConvexAnalysis.mem_normalMultipliers_univ_iff_of_hasStrictFDerivAt`. -/
theorem HasCompactSolutions.hasStrictFDerivAt_perturbedValue_of_forall_nonneg [CompleteSpace E]
    (hΩ : HasCompactSolutions f g h C Ω)
    (hf : ∀ x ∈ Ω, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ x ∈ Ω, ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ x ∈ Ω, ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hcq : ∀ x ∈ solutionsWithin f g h C Ω, ∀ k, 0 ≤ k → NoAbnormalMultiplierAt g h C k x)
    {b : EuclideanSpace ℝ (ι ⊕ κ)}
    (hb : ∀ x ∈ solutionsWithin f g h C Ω, ∀ k, 0 ≤ k → normalMultipliers f g h C k x ⊆ {b}) :
    HasStrictFDerivAt (fun w ↦ (perturbedValue f g h C w).toReal) (innerSL ℝ b) 0 :=
  let ⟨K, hL⟩ := exists_forall_lipschitzOnWith_constraintMap hΩ.isCompact hf hg hh
  hΩ.hasStrictFDerivAt_perturbedValue hL le_rfl (fun x hx ↦ hcq x hx K K.2)
    fun x hx ↦ hb x hx K K.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **One constraint perturbed**: if the value function has the gradient `b` at `0`, then its
derivative with respect to the right side of the constraint `c` alone is the multiplier `b c`. -/
theorem hasDerivAt_perturbedValue_single [DecidableEq (ι ⊕ κ)] {b : EuclideanSpace ℝ (ι ⊕ κ)}
    (hV : HasFDerivAt (fun w ↦ (perturbedValue f g h C w).toReal) (innerSL ℝ b) 0) (c : ι ⊕ κ) :
    HasDerivAt (fun t : ℝ ↦ (perturbedValue f g h C (EuclideanSpace.single c t)).toReal) (b c)
      0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single c (1 : ℝ))
      (EuclideanSpace.single c 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single c (1 : ℝ))
  have e : ∀ t : ℝ, EuclideanSpace.single c t = t • EuclideanSpace.single c (1 : ℝ) := fun t ↦ by
    ext i
    simp [PiLp.single_apply]
  have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (l := fun w ↦ (perturbedValue f g h C w).toReal) (by simpa using hV) h1
  refine HasDerivAt.congr_of_eventuallyEq
    (by simpa [Function.comp_def, EuclideanSpace.inner_single_right] using h2)
    (.of_forall fun t ↦ congrArg (fun w ↦ (perturbedValue f g h C w).toReal) (e t))

end Lipschitz

/-! ### Two solutions -/

/-- **Two solutions with different multipliers**: minimize `y.1 * y.2` over `y.1 ∈ {-1, 1}` subject
to `y.2 = 0`. The data are smooth, the solutions are `(1, 0)` and `(-1, 0)`, and there is no
abnormal multiplier. The solution `y` has the only normal multiplier `-y.1`, but the value function
is `-|w|`, which is not differentiable at `0`. So in
`ConvexAnalysis.HasCompactSolutions.hasStrictFDerivAt_perturbedValue` the multiplier must be the
same for all solutions, and in
`ConvexAnalysis.HasCompactSolutions.clarkeSubdifferential_perturbedValue_subset` the multipliers of
all solutions are needed: those of one solution are a single point. -/
theorem perturbedValue_eq_neg_abs {f : ℝ × ℝ → ℝ} (hf : f = fun y ↦ y.1 * y.2)
    {g : Empty → ℝ × ℝ → ℝ} {h : Unit → ℝ × ℝ → ℝ} (hh : h = fun _ ↦ Prod.snd) {C : Set (ℝ × ℝ)}
    (hC : C = {-1, 1} ×ˢ univ) :
    (∀ w, perturbedValue f g h C w = ((-|w (.inr ())| : ℝ) : EReal)) ∧
      HasCompactSolutions f g h C ({-1, 1} ×ˢ Icc (-1) 1) ∧
      solutionsWithin f g h C ({-1, 1} ×ˢ Icc (-1) 1) = {(-1, 0), (1, 0)} ∧
      (∀ k x, NoAbnormalMultiplierAt g h C k x) ∧
      (∀ k x, normalMultipliers f g h C k x ⊆ {WithLp.toLp 2 (Sum.elim isEmptyElim fun _ ↦ -x.1)}) ∧
      ¬DifferentiableAt ℝ (fun w ↦ (perturbedValue f g h C w).toReal) 0 := by
  have hV : ∀ w, perturbedValue f g h C w = ((-|w (.inr ())| : ℝ) : EReal) := fun w ↦ by
    refine le_antisymm ?_ (le_iInf₂ fun y hy ↦ ?_)
    · rcases le_total 0 (w (.inr ())) with h0 | h0
      · refine (perturbedValue_le (y := (1, -w (.inr ())))
          ⟨by simp [hC], isEmptyElim, by simp [hh]⟩).trans_eq ?_
        simp [hf, abs_of_nonneg h0]
      · refine (perturbedValue_le (y := (-1, -w (.inr ())))
          ⟨by simp [hC], isEmptyElim, by simp [hh]⟩).trans_eq ?_
        simp [hf, abs_of_nonpos h0]
    · have h2 : y.2 + w (.inr ()) = 0 := by simpa [hh] using hy.2.2 ()
      have h1 : y.1 = -1 ∨ y.1 = 1 := by simpa [hC] using hy.1
      rw [EReal.coe_le_coe_iff, hf, eq_neg_of_add_eq_zero_right h2, abs_neg]
      rcases h1 with h1 | h1
      · simpa [h1] using le_abs_self y.2
      · simpa [h1] using neg_abs_le y.2
  -- the directional derivative of the Lagrangian along the second axis
  have hD : ∀ k l r s x v, clarkeDeriv (clarkeLagrangian f g h C k l r s) x (0, v) =
      ((l * (x.1 * v) + s () * v : ℝ) : EReal) := fun k l r s x v ↦ by
    refine Tendsto.limsup_eq ?_
    have h1 : Tendsto (fun p : (ℝ × ℝ) × ℝ ↦ ((l * (p.1.1 * v) + s () * v : ℝ) : EReal))
        (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 ((l * (x.1 * v) + s () * v : ℝ) : EReal)) := by
      have h2 : Continuous fun y : ℝ × ℝ ↦ ((l * (y.1 * v) + s () * v : ℝ) : EReal) :=
        continuous_coe_real_ereal.comp (by fun_prop)
      exact (h2.tendsto x).comp tendsto_fst
    refine h1.congr' ?_
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p (hp : 0 < p.2)
    congr 1
    simp only [clarkeLagrangian_apply, hC, infDist_prod_univ, hf, hh, Prod.fst_add, Prod.snd_add,
      Prod.smul_mk, add_zero, smul_eq_mul, Finset.univ_eq_empty, Finset.sum_empty,
      Finset.univ_unique, Finset.sum_singleton]
    field_simp
    ring_nf
  refine ⟨hV, ?_, ?_, fun k x r s H ↦ ⟨Subsingleton.elim _ _, funext fun _ ↦ ?_⟩,
    fun k x b hb ↦ ?_, fun hd ↦ ?_⟩
  · have hcpt : IsCompact (({-1, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
      ((finite_singleton 1).insert (-1)).isCompact.prod isCompact_Icc
    refine ⟨hcpt, by rw [hC]; exact prod_mono le_rfl (subset_univ _), by simp [hV],
      by rw [hV]; exact EReal.coe_ne_bot _, 1, one_pos, ?_⟩
    filter_upwards [ball_mem_nhds 0 one_pos] with w hw _
    have hw1 : |w (.inr ())| ≤ 1 :=
      (PiLp.norm_apply_le w (.inr ())).trans (mem_ball_zero_iff.1 hw).le
    have hw2 := abs_le.1 hw1
    rcases le_total 0 (w (.inr ())) with h0 | h0
    · refine ⟨(1, -w (.inr ())), ⟨by simp, by constructor <;> linarith⟩,
        ⟨by simp [hC], isEmptyElim, by simp [hh]⟩, ?_⟩
      rw [hV]
      simp [hf, abs_of_nonneg h0]
    · refine ⟨(-1, -w (.inr ())), ⟨by simp, by constructor <;> linarith⟩,
        ⟨by simp [hC], isEmptyElim, by simp [hh]⟩, ?_⟩
      rw [hV]
      simp [hf, abs_of_nonpos h0]
  · ext ⟨a, b⟩
    rw [mem_solutionsWithin, hV]
    simp only [mem_perturbedFeasibleSet, hC, hf, hh, mem_prod,
      mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, mem_univ, PiLp.zero_apply, add_zero]
    constructor
    · rintro ⟨⟨h1, -⟩, ⟨-, -, h2⟩, -⟩
      exact h1.imp (⟨·, h2 ()⟩) (⟨·, h2 ()⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · have h1 := (isClarkeMultiplier_zero_left_iff (f := f).2 H).zero_mem (0, -s ())
    rw [hD] at h1
    have h2 : (0 : ℝ) ≤ 0 * (x.1 * -s ()) + s () * -s () := by exact_mod_cast h1
    exact mul_self_eq_zero.1 (by linarith [mul_self_nonneg (s ())])
  · have h1 := (mem_normalMultipliers.1 hb).zero_mem (0, -(x.1 + b (.inr ())))
    rw [hD] at h1
    have h2 : (0 : ℝ) ≤ 1 * (x.1 * -(x.1 + b (.inr ()))) + b (.inr ()) * -(x.1 + b (.inr ())) := by
      exact_mod_cast h1
    have h3 : x.1 + b (.inr ()) = 0 :=
      mul_self_eq_zero.1 (by linarith [mul_self_nonneg (x.1 + b (.inr ()))])
    ext (i | j)
    · exact i.elim
    · exact eq_neg_of_add_eq_zero_right h3
  · set c : ℝ → EuclideanSpace ℝ (Empty ⊕ Unit) := fun t ↦ t • EuclideanSpace.single (.inr ()) 1
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ (perturbedValue f g h C (c t)).toReal) 0 :=
      DifferentiableAt.comp (0 : ℝ) (g := fun w ↦ (perturbedValue f g h C w).toReal) (f := c)
        (by simpa [c] using hd) (by fun_prop)
    refine not_differentiableAt_abs_zero ?_
    have h2 := h1.neg
    have e : (-fun t : ℝ ↦ (perturbedValue f g h C (c t)).toReal) = (|·|) := by
      ext t
      simp only [Pi.neg_apply, hV, EReal.toReal_coe, neg_neg]
      simp [c]
    rwa [e] at h2

end ConvexAnalysis
