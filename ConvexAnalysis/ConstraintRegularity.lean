/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ClarkeMultiplierRule

/-!
# Metric regularity of constraint systems

Let `x` satisfy `x ∈ C`, `g i x ≤ 0` (`i : ι`) and `h j x = 0` (`j : κ`), finitely many constraints
with functions that are Lipschitz near `x`. If the multiplier rule has no abnormal multiplier at `x`
(`ConvexAnalysis.NoAbnormalMultiplierAt`), then the constraints can be solved near `x` also after a
small perturbation, and the distance to a solution is at most a multiple of the violation.

## Main definitions

* `ConvexAnalysis.perturbedFeasibleSet g h C w`: the points `y ∈ C` with `g i y + p i ≤ 0` and
  `h j y + q j = 0`, where `w = (p, q)` is one vector in `EuclideanSpace ℝ (ι ⊕ κ)`.

## Main statements

All of them assume that `C` is complete near `x`, for example a closed set in a Banach space.

* `ConvexAnalysis.NoAbnormalMultiplierAt.exists_dist_le`: **metric regularity**, for all `y ∈ C`
  near `x` and all `w` near `0`; `ConvexAnalysis.NoAbnormalMultiplierAt.exists_infEDist_le` with the
  distance to the solution set.
* `ConvexAnalysis.NoAbnormalMultiplierAt.exists_dist_le_mul_norm`: solvability for small `w` with a
  solution at distance at most `m ‖w‖` from `x`.
* `ConvexAnalysis.NoAbnormalMultiplierAt.exists_dist_le_mul_constraintResidual`: an error bound for
  the constraints without perturbation.
* `ConvexAnalysis.NoAbnormalMultiplierAt.exists_dist_le_mul_norm_sub`: the solution set depends on
  `w` in a Lipschitz way near `x` (the Aubin property).
* `ConvexAnalysis.not_exists_dist_le_of_not_isComplete`: a set in the plane that is not complete
  near `x`, for which the error bound fails.

## Implementation notes

*Proof.* If the bound fails for every `m`, there are `y → x` in `C` and `w → 0` for which no
solution lies within the distance `m` times the residual. Ekeland's principle for the residual,
started at `y`, gives a point close to `y` that is a solution or has an approximate unit multiplier
(`ConvexAnalysis.exists_residual_eq_zero_or_approx_multiplier`). The first is excluded, and the
multipliers cluster at an abnormal one at `x`. Clarke goes the other way: he derives his theorem
from the generalized gradient of a value function, for which he needs compact sets.

*Conventions.* The perturbation is one vector for the Euclidean norm, the norm in which the
Lipschitz constant of `(g, h)` is measured and in which `ConvexAnalysis.constraintResidual` is
defined. The statements give a solution and not only a bound for `Metric.infDist`, which would be
`0` for an empty set. The general notions for set-valued maps are not defined here.

*Other libraries.* Mathlib has no metric regularity, and no open pull request on it (searched on
2026-12-28 for "metric regularity", "Aubin property", "calmness", "Robinson", "Ursescu" and
"Lyusternik"). Other projects were compared by reading statements; nothing is taken from them.
* OptimizationDynamics (`phierhager/OptimizationDynamics`, commit 2cfec3a).
  `Prox/CalmnessAndErrorBounds.lean`: metric regularity, the Aubin property and calmness of
  set-valued maps, and metric regularity of `f x + G x ∋ y` for a strictly differentiable `f` and a
  closed convex graph (Robinson). `Prox/MetricRegularityCoderivative.lean`: the Lyusternik–Graves
  theorem and, in finite dimension, metric regularity of a map with closed graph by its limiting
  coderivative. That criterion applies to the constraint systems here if `E` has finite dimension;
  the file does not work it out for Lipschitz constraints.
  `Prox/RobinsonUrsescu.lean`: closed convex graphs in Banach spaces.
* TauCeti (`TauCetiProject/TauCeti`, commit 4deea3d). `LyusternikGraves.lean`: Lipschitz
  perturbations of metrically regular maps and strictly differentiable maps with a surjective
  derivative.
* PaperLib (`google-deepmind/formal-papers`, commit a83cc06). `RobinsonUrsescu.lean`: closed convex
  graphs in Banach spaces.

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Sections 6.3 and 6.6.

## Tags

metric regularity, error bound, Aubin property, constraint qualification, perturbed constraints,
Ekeland's variational principle, nonsmooth optimization
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace ConvexAnalysis

variable {ι κ : Type*}

/-! ### The perturbed constraint systems -/

section PerturbedFeasibleSet

variable {E : Type*} {g : ι → E → ℝ} {h : κ → E → ℝ} {C : Set E} {y : E}

/-- **The feasible set of a perturbed constraint system**, in the sense of
[Clarke, Section 6.4][Clarke]: the points `y ∈ C` with `g i y + p i ≤ 0` and `h j y + q j = 0`, for
the perturbation `w = (p, q)`. -/
def perturbedFeasibleSet (g : ι → E → ℝ) (h : κ → E → ℝ) (C : Set E)
    (w : EuclideanSpace ℝ (ι ⊕ κ)) : Set E :=
  {y ∈ C | (∀ i, g i y + w (.inl i) ≤ 0) ∧ ∀ j, h j y + w (.inr j) = 0}

/-- Membership in the perturbed feasible set, unfolded. -/
theorem mem_perturbedFeasibleSet {w : EuclideanSpace ℝ (ι ⊕ κ)} :
    y ∈ perturbedFeasibleSet g h C w ↔
      y ∈ C ∧ (∀ i, g i y + w (.inl i) ≤ 0) ∧ ∀ j, h j y + w (.inr j) = 0 :=
  Iff.rfl

/-- Without perturbation this is the feasible set of the problem. -/
@[simp]
theorem perturbedFeasibleSet_zero :
    perturbedFeasibleSet g h C 0 = {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} := by
  simp [perturbedFeasibleSet]

variable [Fintype ι] [Fintype κ]

/-- A point of `C` satisfies the perturbed constraints if and only if their residual vanishes. -/
theorem mem_perturbedFeasibleSet_iff {w : EuclideanSpace ℝ (ι ⊕ κ)} :
    y ∈ perturbedFeasibleSet g h C w ↔
      y ∈ C ∧ constraintResidual (constraintMap g h y + w) = 0 := by
  simp only [mem_perturbedFeasibleSet, constraintResidual_eq_zero_iff, PiLp.add_apply,
    constraintMap_inl, constraintMap_inr]

/-- Every point of `C` is feasible for a perturbation whose norm is the residual of the point. -/
theorem exists_mem_perturbedFeasibleSet_norm_eq (hy : y ∈ C) (g : ι → E → ℝ) (h : κ → E → ℝ) :
    ∃ w, ‖w‖ = constraintResidual (constraintMap g h y) ∧ y ∈ perturbedFeasibleSet g h C w :=
  let ⟨d, hd, h0⟩ := exists_norm_eq_constraintResidual (constraintMap g h y)
  ⟨d, hd, mem_perturbedFeasibleSet_iff.2 ⟨hy, h0⟩⟩

/-- A point that is feasible for `w'` has at most the residual `‖w - w'‖` for `w`. -/
theorem constraintResidual_le_of_mem_perturbedFeasibleSet {w' : EuclideanSpace ℝ (ι ⊕ κ)}
    (hy : y ∈ perturbedFeasibleSet g h C w') (w : EuclideanSpace ℝ (ι ⊕ κ)) :
    constraintResidual (constraintMap g h y + w) ≤ ‖w - w'‖ := by
  simpa using constraintResidual_le_norm_sub (w := constraintMap g h y + w)
    (mem_perturbedFeasibleSet_iff.1 hy).2

end PerturbedFeasibleSet

/-! ### Metric regularity -/

variable [Fintype ι] [Fintype κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ι → E → ℝ} {h : κ → E → ℝ} {C U : Set E} {x : E} {K : ℝ≥0} {k : ℝ}

/-- **Metric regularity of a constraint system**, more general than [Clarke, Theorem 6.6.1][Clarke]:
let `x` satisfy the constraints, and let there be no abnormal multiplier at `x` for some `k ≥ K`,
where `K` is a Lipschitz constant near `x` of the map `(g, h)` for the Euclidean norm. Then there is
`m` such that from every `y ∈ C` near `x` and for every small perturbation `w = (p, q)` a solution
`z ∈ C` of `g i z + p i ≤ 0`, `h j z + q j = 0` is reached within the distance `m` times the
residual of the perturbed constraints at `y`. The point `z` is found, not only approached: no
infimum of distances occurs. Clarke has the case `y = x`
(`ConvexAnalysis.NoAbnormalMultiplierAt.exists_dist_le_mul_norm`), for a closed set in finite
dimension and `k > K`. Here `C` is complete near `x`, in a normed space; without completeness this
is false (`ConvexAnalysis.not_exists_dist_le_of_not_isComplete`). -/
theorem NoAbnormalMultiplierAt.exists_dist_le (hcq : NoAbnormalMultiplierAt g h C k x)
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V)) (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap g h) U) (hk : K ≤ k) :
    ∃ m > 0, ∀ᶠ p : E × EuclideanSpace ℝ (ι ⊕ κ) in 𝓝 (x, 0), p.1 ∈ C →
      ∃ z ∈ perturbedFeasibleSet g h C p.2,
        dist z p.1 ≤ m * constraintResidual (constraintMap g h p.1 + p.2) := by
  by_contra! hne
  obtain ⟨V, hV, hCV⟩ := hC
  obtain ⟨ρ₀, hρ₀, hball⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hV hU)
  have hG : ContinuousAt (constraintMap g h) x := hL.continuousOn.continuousAt hU
  have hres : Tendsto (fun p : E × EuclideanSpace ℝ (ι ⊕ κ) ↦
      constraintResidual (constraintMap g h p.1 + p.2)) (𝓝 (x, 0)) (𝓝 0) := by
    have h1 : ContinuousAt (fun p : E × EuclideanSpace ℝ (ι ⊕ κ) ↦
        constraintResidual (constraintMap g h p.1 + p.2)) (x, 0) :=
      lipschitzWith_constraintResidual.continuous.continuousAt.comp
        ((hG.comp_of_eq continuousAt_fst rfl).add continuousAt_snd)
    have h2 := h1.tendsto
    rwa [add_zero, constraintResidual_constraintMap_eq_zero_iff.2 ⟨hgx, hhx⟩] at h2
  -- for every slope `σ` a point near `x` with an approximate multiplier
  have key : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ p : (E × EuclideanSpace ℝ (ι ⊕ κ)) × (ι → ℝ) × (κ → ℝ),
      dist p.1.1 x ≤ 2 * σ ∧ dist p.1.2 0 ≤ σ ∧ (∀ i, 0 ≤ p.2.1 i) ∧
      (∀ i, g i p.1.1 + p.1.2 (.inl i) ≤ 0 → p.2.1 i = 0) ∧
      ∑ i, p.2.1 i ^ 2 + ∑ j, p.2.2 j ^ 2 = 1 ∧ ∀ v, 0 ≤
        clarkeDeriv (∑ i, p.2.1 i • g i + ∑ j, p.2.2 j • h j + (k + σ) • (infDist · C)) p.1.1 v +
          ((σ * ‖v‖ : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    set ρ := min (ρ₀ / 2) σ
    have hρ : 0 < ρ := lt_min (half_pos hρ₀) hσ
    have hev := ((continuous_fst.tendsto (x, (0 : EuclideanSpace ℝ (ι ⊕ κ)))).eventually_mem
      (ball_mem_nhds x hρ)).and (((continuous_snd.tendsto (x, (0 : EuclideanSpace ℝ (ι ⊕ κ)))
        ).eventually_mem (ball_mem_nhds 0 hσ)).and (hres.eventually_lt_const (mul_pos hσ hρ)))
    obtain ⟨⟨y, w⟩, ⟨hyC, hno⟩, hy, hw, hr⟩ :=
      ((hne σ⁻¹ (inv_pos.2 hσ)).and_eventually hev).exists
    have hsub : closedBall y ρ ⊆ V ∩ U := by
      refine (closedBall_subset_closedBall' ?_).trans hball
      have := (mem_ball.1 hy).le.trans (min_le_left _ _)
      linarith [min_le_left (ρ₀ / 2) σ]
    obtain ⟨z, hzC, hz, hor⟩ := exists_residual_eq_zero_or_approx_multiplier
      (p := fun i ↦ w (.inl i)) (q := fun j ↦ w (.inr j)) hyC
      (isComplete_inter_closedBall hCV (hsub.trans inter_subset_left))
      (hL.mono (hsub.trans inter_subset_right)) hσ (add_le_add_left hk σ) hr
    have hz' : constraintResidual (constraintMap g h z + w) + σ * dist z y ≤
        constraintResidual (constraintMap g h y + w) := hz
    have hz0 := constraintResidual_nonneg (constraintMap g h z + w)
    have hzy : dist z y ≤ ρ :=
      le_of_mul_le_mul_left ((by linarith : σ * dist z y ≤ _).trans hr.le) hσ
    rcases hor with h1 | ⟨r, s, hr, hr0, hrs, happ⟩
    · refine absurd (hno z ⟨hzC, h1⟩) (not_lt.2 ?_)
      rw [← div_eq_inv_mul, le_div_iff₀' hσ]
      exact (le_add_of_nonneg_left hz0).trans hz'
    · refine ⟨((z, w), r, s), ?_, (mem_ball.1 hw).le, hr, hr0, hrs, happ⟩
      have h1 := dist_triangle z y x
      have h2 := (mem_ball.1 hy).le
      have h3 := min_le_right (ρ₀ / 2) σ
      change dist z x ≤ 2 * σ
      linarith
  obtain ⟨p, hp⟩ := key.choice
  have hσ0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun σ ↦ (p σ).1.1) (𝓝[>] 0) (𝓝 x) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (hp.mono fun σ h ↦ h.1)
      (by simpa using hσ0.const_mul 2))
  have hlim2 : Tendsto (fun σ ↦ (p σ).1.2) (𝓝[>] 0) (𝓝 0) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (hp.mono fun σ h ↦ h.2.1) hσ0)
  obtain ⟨r, s, hr, hr0, hrs, h0⟩ := exists_multiplier_of_tendsto (I := {i | g i x < 0}) hU hL
    hlim1 hσ0 (by simpa using hσ0.const_add k : Tendsto (fun σ ↦ k + σ) _ (𝓝 k))
    (fun i ↦ hp.mono fun σ h ↦ h.2.2.1 i) (fun i hi ↦ by
      have hc : ContinuousAt (g i) x :=
        (LipschitzOnWith.of_constraintMap_inl hL i).continuousOn.continuousAt hU
      have h1 : Tendsto (fun σ ↦ g i (p σ).1.1 + (p σ).1.2 (.inl i)) (𝓝[>] 0) (𝓝 (g i x + 0)) :=
        (hc.tendsto.comp hlim1).add (((EuclideanSpace.proj (Sum.inl i) :
          EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] ℝ).continuous.tendsto 0).comp hlim2)
      filter_upwards [hp, h1.eventually (gt_mem_nhds (by simpa using hi))] with σ h h'
      exact h.2.2.2.1 i h'.le) (hp.mono fun σ h ↦ h.2.2.2.2.1)
    fun v ↦ hp.mono fun σ h ↦ h.2.2.2.2.2 v
  refine noAbnormalMultiplierAt_iff_forall_unit.1 hcq r s hr (fun i ↦ ?_) hrs h0
  rcases (hgx i).lt_or_eq with hi | hi
  · rw [hr0 i hi, zero_mul]
  · rw [hi, mul_zero]

/-- **Metric regularity of a constraint system**, with the distance to the solution set in
`[0, ∞]`, a corollary of `ConvexAnalysis.NoAbnormalMultiplierAt.exists_dist_le`. The distance would
be `⊤` if there were no solution. -/
theorem NoAbnormalMultiplierAt.exists_infEDist_le (hcq : NoAbnormalMultiplierAt g h C k x)
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V)) (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap g h) U) (hk : K ≤ k) :
    ∃ m > 0, ∀ᶠ p : E × EuclideanSpace ℝ (ι ⊕ κ) in 𝓝 (x, 0), p.1 ∈ C →
      infEDist p.1 (perturbedFeasibleSet g h C p.2) ≤
        ENNReal.ofReal (m * constraintResidual (constraintMap g h p.1 + p.2)) := by
  obtain ⟨m, hm, H⟩ := hcq.exists_dist_le hgx hhx hC hU hL hk
  refine ⟨m, hm, H.mono fun p hp hpC ↦ ?_⟩
  obtain ⟨z, hz, hd⟩ := hp hpC
  refine (infEDist_le_edist_of_mem hz).trans ?_
  rw [edist_comm, edist_dist]
  exact ENNReal.ofReal_le_ofReal hd

/-- **Solvability of perturbed constraints**, more general than [Clarke, Theorem 6.6.1][Clarke]: if
`x ∈ C` satisfies the constraints and has no abnormal multiplier, then for all small perturbations
`w = (p, q)` the system `z ∈ C`, `g i z + p i ≤ 0`, `h j z + q j = 0` has a solution at distance at
most `m ‖w‖` from `x`. Clarke has a closed set in finite dimension. -/
theorem NoAbnormalMultiplierAt.exists_dist_le_mul_norm (hcq : NoAbnormalMultiplierAt g h C k x)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V)) (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap g h) U) (hk : K ≤ k) :
    ∃ m > 0, ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (ι ⊕ κ)),
      ∃ z ∈ perturbedFeasibleSet g h C w, dist z x ≤ m * ‖w‖ := by
  obtain ⟨m, hm, H⟩ := hcq.exists_dist_le hgx hhx hC hU hL hk
  refine ⟨m, hm, ((Continuous.prodMk_right x).tendsto 0 |>.eventually H).mono fun w hw ↦ ?_⟩
  obtain ⟨z, hz, hd⟩ := hw hx
  have hx0 : x ∈ perturbedFeasibleSet g h C 0 := by
    rw [perturbedFeasibleSet_zero]
    exact ⟨hx, hgx, hhx⟩
  refine ⟨z, hz, hd.trans (mul_le_mul_of_nonneg_left ?_ hm.le)⟩
  simpa using constraintResidual_le_of_mem_perturbedFeasibleSet hx0 w

/-- **An error bound for the constraints**: if `x` satisfies the constraints and has no abnormal
multiplier, then every `y ∈ C` near `x` has a feasible point at distance at most `m` times the
residual of the constraints at `y`. -/
theorem NoAbnormalMultiplierAt.exists_dist_le_mul_constraintResidual
    (hcq : NoAbnormalMultiplierAt g h C k x) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V)) (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap g h) U) (hk : K ≤ k) :
    ∃ m > 0, ∀ᶠ y in 𝓝 x, y ∈ C → ∃ z ∈ C, (∀ i, g i z ≤ 0) ∧ (∀ j, h j z = 0) ∧
      dist z y ≤ m * constraintResidual (constraintMap g h y) := by
  obtain ⟨m, hm, H⟩ := hcq.exists_dist_le hgx hhx hC hU hL hk
  refine ⟨m, hm, ((Continuous.prodMk_left 0).tendsto x |>.eventually H).mono fun y hy hyC ↦ ?_⟩
  obtain ⟨z, hz, hd⟩ := hy hyC
  rw [perturbedFeasibleSet_zero] at hz
  exact ⟨z, hz.1, hz.2.1, hz.2.2, by simpa using hd⟩

/-- **Lipschitz dependence of the solutions on the perturbation**: if `x` satisfies the constraints
and has no abnormal multiplier, then for `w, w'` near `0` every solution `y` for `w` near `x` has a
solution for `w'` at distance at most `m ‖w' - w‖`. This is the Aubin property (the pseudo-Lipschitz
property) at `(0, x)` of the solution map. -/
theorem NoAbnormalMultiplierAt.exists_dist_le_mul_norm_sub
    (hcq : NoAbnormalMultiplierAt g h C k x) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V)) (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap g h) U) (hk : K ≤ k) :
    ∃ m > 0, ∃ N ∈ 𝓝 x, ∃ W ∈ 𝓝 (0 : EuclideanSpace ℝ (ι ⊕ κ)), ∀ w, ∀ w' ∈ W,
      ∀ y ∈ N ∩ perturbedFeasibleSet g h C w,
        ∃ z ∈ perturbedFeasibleSet g h C w', dist z y ≤ m * ‖w' - w‖ := by
  obtain ⟨m, hm, H⟩ := hcq.exists_dist_le hgx hhx hC hU hL hk
  obtain ⟨N, hN, W, hW, hNW⟩ := mem_nhds_prod_iff.1 H
  refine ⟨m, hm, N, hN, W, hW, fun w w' hw' y hy ↦ ?_⟩
  obtain ⟨z, hz, hd⟩ := hNW (mk_mem_prod hy.1 hw') hy.2.1
  exact ⟨z, hz, hd.trans (mul_le_mul_of_nonneg_left
    (constraintResidual_le_of_mem_perturbedFeasibleSet hy.2 w') hm.le)⟩

/-! ### Completeness is needed -/

/-- **Metric regularity fails without completeness**, counterexample to the statement of
`ConvexAnalysis.NoAbnormalMultiplierAt.exists_dist_le` for sets that are not complete near `x`:
in the plane let `C` be the origin and all points off the first axis, with the constraint
`p.2 = 0`. There is no abnormal multiplier at `0` for any `k`, but the only feasible point is `0`,
and points of `C` with an arbitrarily small residual keep their distance from it. -/
theorem not_exists_dist_le_of_not_isComplete {C : Set (ℝ × ℝ)} (hC : C = {p | p = 0 ∨ p.2 ≠ 0}) :
    (∀ k, NoAbnormalMultiplierAt (fun _ : Empty ↦ 0) (fun _ : Unit ↦ Prod.snd) C k 0) ∧
      ¬∃ m, ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), y ∈ C → ∃ z ∈ C, z.2 = 0 ∧ dist z y ≤ m * |y.2| := by
  refine ⟨fun k r s H ↦ ⟨Subsingleton.elim _ _, ?_⟩, ?_⟩
  · exact ((eq_zero_of_fritzJohn_of_not_isComplete hC).2.2 k 0 r s
      (isClarkeMultiplier_zero_left_iff.2 H)).2
  · rintro ⟨m, hm⟩
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hm
    set b := min (ε / 2) (ε / 2 / (|m| + 1) / 2) with hb'
    have hm0 : 0 < |m| + 1 := by positivity
    have hb0 : 0 < b := by positivity
    obtain ⟨z, hz, hz2, hd⟩ := hb (y := (ε / 2, b)) (by
        rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg hb0.le]
        exact ⟨half_lt_self hε, (min_le_left _ _).trans_lt (half_lt_self hε)⟩)
      (by rw [hC]; exact Or.inr hb0.ne')
    have hz0 : z = 0 := by
      rw [hC] at hz
      exact hz.resolve_right fun h ↦ h hz2
    rw [hz0, dist_zero_left, abs_of_pos hb0] at hd
    have h1 : ε / 2 ≤ ‖((ε / 2, b) : ℝ × ℝ)‖ :=
      (le_abs_self _).trans (norm_fst_le ((ε / 2, b) : ℝ × ℝ))
    have h2 : m * b ≤ (|m| + 1) * b := by gcongr; linarith [le_abs_self m]
    have h3 : (|m| + 1) * b ≤ ε / 2 / 2 := by
      calc (|m| + 1) * b ≤ (|m| + 1) * (ε / 2 / (|m| + 1) / 2) := by gcongr; exact min_le_right _ _
        _ = ε / 2 / 2 := by field_simp
    linarith

end ConvexAnalysis
