/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ConstraintRegularity
public import ConvexAnalysis.PenaltyMethods

/-!
# Calm problems, exact penalties and normal multipliers

We consider `min f y` subject to `y ∈ C`, `g i y ≤ 0` (`i : ι`), `h j y = 0` (`j : κ`). The problem
is *calm* at `x` if a perturbation `w` of the constraints lowers the objective near `x` by at most
`M ‖w‖`. Calmness is the same as exactness of a penalty function, and it is a constraint
qualification that also involves the objective: at a calm solution the multiplier rule holds with
the multiplier `1` of the objective.

## Main definitions

* `ConvexAnalysis.IsCalmProblemAt f g h C x`: calmness of the problem at `x`.
* `ConvexAnalysis.normalMultipliers f g h C k x`: the multipliers at `x` with `l = 1`, as a set in
  `EuclideanSpace ℝ (ι ⊕ κ)`.

## Main statements

* `ConvexAnalysis.isCalmProblemAt_iff_exists_isLocalMinOn`: **calmness is exactness of a penalty**,
  for the residual `ConvexAnalysis.constraintResidual`;
  `ConvexAnalysis.isCalmProblemAt_iff_exists_isLocalMinOn_sum` for the sum and
  `ConvexAnalysis.isCalmProblemAt_iff_exists_isLocalMinOn_max` for the maximum of the violations.
  All large weights are exact:
  `ConvexAnalysis.IsCalmProblemAt.exists_isLocalMinOn_add_mul_constraintResidual`,
  `ConvexAnalysis.IsCalmProblemAt.exists_isLocalMinOn_add_mul_sum`,
  `ConvexAnalysis.IsCalmProblemAt.exists_isLocalMinOn_add_mul_max`.
* `ConvexAnalysis.IsLocalMinOn.isCalmProblemAt`: **a local solution without abnormal multipliers is
  calm**; `ConvexAnalysis.IsLocalMinOn.isCalmProblemAt_of_forall_nonneg` is the form for the
  sufficient conditions of `ClarkeMultiplierRule.lean`.
* `ConvexAnalysis.isCalmProblemAt_closure_iff`: calmness does not change if `C` is replaced by its
  closure.
* `ConvexAnalysis.IsCalmProblemAt.exists_isClarkeMultiplier_one`: **calm problems have normal
  multipliers**, in Banach spaces for any set `C`;
  `ConvexAnalysis.exists_mem_normalMultipliers_norm_le` with a bound for their norm;
  `ConvexAnalysis.IsCalmProblemAt.exists_kkt_dual` and `ConvexAnalysis.IsCalmProblemAt.exists_kkt`
  with separate generalized gradients, in the dual and in Hilbert spaces.
* `ConvexAnalysis.mem_normalMultipliers_univ_iff_of_hasStrictFDerivAt`: the normal multipliers of
  smooth data without a set constraint, as an equation in the derivatives.
* `ConvexAnalysis.isClosed_normalMultipliers`,
  `ConvexAnalysis.NoAbnormalMultiplierAt.isCompact_normalMultipliers`: the set of normal multipliers
  is closed, and compact if there is no abnormal multiplier.
* `ConvexAnalysis.IsLocalMinOn.exists_isLocalMin_l1Penalty_of_mfcqAt`: the `ℓ¹` penalty function of
  `PenaltyMethods.lean` is exact under the Mangasarian–Fromovitz condition;
  `ConvexAnalysis.IsLocalMinOn.exists_isLocalMinOn_add_mul_sum_of_slater`: the sum of the violations
  under Slater's condition.

Examples: `min y` subject to `y² = 0` is not calm, and no penalty weight is exact
(`ConvexAnalysis.not_isCalmProblemAt_sq`); a linear constraint written twice gives a calm problem
with abnormal multipliers (`ConvexAnalysis.isCalmProblemAt_and_not_noAbnormalMultiplierAt`), so
calmness is weaker than the qualification; a calm problem without an exact penalty weight
(`ConvexAnalysis.isCalmProblemAt_and_not_isLocalMin`).

## Implementation notes

*The name.* Calmness is also a property of set-valued maps; `IsCalmProblemAt` is the one of a
problem.

*Penalties.* The residual of a point of `C` is the norm of the smallest perturbation for which the
point is feasible, so the two notions differ only where the residual is not small. If the
constraints are continuous at `x` within `C`, there are no such points near `x`, and nothing is
needed of `f`. Otherwise a large weight helps, if `f` is bounded below near `x` on `C`. The theorems
assume that one of the two holds.

*The set `C`.* A solution over `C` need not be one over the closure of `C`, so completeness of `C`
near `x` is needed for calmness of solutions. Once a problem is calm, only the closure matters, and
the results on normal multipliers hold for any `C` in a Banach space. In an incomplete space they
would need a set that is complete near `x`, or the completion of the space; this case is left out.

*Normal multipliers.* The multiplier rule is applied to `min f y + t M ‖w‖` subject to
`g y + t p ≤ 0`, `h y + t q = 0` in the variables `y` and `w = (p, q)`. The small factor `t` keeps
the Lipschitz constant of the new problem close to the old one. Stationarity in `w` bounds the
multipliers of the constraints by `M` times that of the objective, which therefore is not zero. The
proof needs neither finite dimension nor a value function, unlike Clarke's.

*Other libraries.* Mathlib has no exact penalties or calm problems, and no open pull request on them
(searched on 2026-12-28 for "exact penalty", "calmness"). Other projects were compared by reading
module docstrings and statements; nothing is taken from them.
* PaperLib (`google-deepmind/formal-papers`, commit a83cc06).
  `VariationalStability/ExactPenalization.lean`: calmness of the optimal value of `min g (x, y)`
  subject to `H (x, y) ∈ D` for perturbations of `D`, equivalent to equality of the penalized and
  the original optimal value, and calmness from an error bound; also the example `y² = 0`. This is
  the global notion; multipliers do not occur. `NonlinearProgramming/ExactPenalty.lean`: smooth
  data, the weighted `ℓ¹` penalty under LICQ in Banach spaces. `ExactPenalty/Duality.lean`: exact
  penalty parameters and the dual function of a penalty for equality constraints.
* OptimizationDynamics (`phierhager/OptimizationDynamics`, commit 2cfec3a).
  `Prox/CalmnessAndErrorBounds.lean`: calmness of set-valued maps, not of problems.
* ReasBook (`optpku/ReasBook`), after Sun and Yuan, for smooth data in finite dimension and
  penalties bounded below by a multiple of the `ℓ¹` norm: a local solution with a multiplier
  under LICQ minimizes the penalty function locally (`Theorem_10_6_7.lean`; the proof is open on the
  branches `v4.30.0` at 27b1884 and `book/sun-yuan-optimization-theory-methods-v4.30.0` at d40086e,
  and given on `book/optimization-lean432` at 315dc94), and strictly under second-order conditions
  (`Theorem_10_6_1.lean`, with proof on all three). A text search for calmness of problems found
  nothing on these branches and on `v4.26.0`, `v4.29.0`, `v4.32.0` and `v4.32.2`.
* In optlib (`optsuite/optlib`, commit af1328b) the same search found neither calmness nor exact
  penalties.

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Sections 6.4 and 6.5.
* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 17.2.

## Tags

calmness, exact penalty function, normal multipliers, KKT conditions, constraint qualification,
Mangasarian–Fromovitz condition, nonsmooth optimization
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal InnerProductSpace

namespace ConvexAnalysis

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Calm problems -/

section Topological

variable {E : Type*} [TopologicalSpace E] {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {C : Set E}
  {x : E}

/-- **Calmness of a problem**, in the sense of [Clarke, Definition 6.4.1][Clarke]: for some `M`, all
`y` near `x` and all perturbations `w = (p, q)` near `0`, `f x ≤ f y + M ‖w‖` whenever `y` is
feasible for `w`, that is, `y ∈ C`, `g i y + p i ≤ 0` and `h j y + q j = 0`. That `x` solves the
problem is not part of the definition, but it follows if `x` is feasible
(`ConvexAnalysis.IsCalmProblemAt.isLocalMinOn`). -/
def IsCalmProblemAt (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (C : Set E) (x : E) : Prop :=
  ∃ M : ℝ, ∀ᶠ p : E × EuclideanSpace ℝ (ι ⊕ κ) in 𝓝 (x, 0),
    p.1 ∈ perturbedFeasibleSet g h C p.2 → f x ≤ f p.1 + M * ‖p.2‖

/-- At a point `x` at which the problem is calm, `f x` is at most the objective at all feasible
points near `x`. So `x` is a local solution if it is feasible; the statement does not assume this.
-/
theorem IsCalmProblemAt.isLocalMinOn (hc : IsCalmProblemAt f g h C x) :
    IsLocalMinOn f {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x := by
  obtain ⟨M, hM⟩ := hc
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [(Continuous.prodMk_left (0 : EuclideanSpace ℝ (ι ⊕ κ))).tendsto x |>.eventually
    hM] with y hy hyF
  simpa using hy (by rwa [perturbedFeasibleSet_zero])

/-- If `x` is feasible and a local minimizer over `C` of `f` plus `M` times the residual, then the
inequality of calmness holds with the same `M`. -/
theorem IsLocalMinOn.eventually_le_add_mul_norm {M : ℝ} (hM : 0 ≤ M)
    (hx : constraintResidual (constraintMap g h x) = 0)
    (hmin : IsLocalMinOn (fun y ↦ f y + M * constraintResidual (constraintMap g h y)) C x) :
    ∀ᶠ p : E × EuclideanSpace ℝ (ι ⊕ κ) in 𝓝 (x, 0),
      p.1 ∈ perturbedFeasibleSet g h C p.2 → f x ≤ f p.1 + M * ‖p.2‖ := by
  filter_upwards [(continuous_fst.tendsto (x, (0 : EuclideanSpace ℝ (ι ⊕ κ)))).eventually
    (eventually_nhdsWithin_iff.1 hmin)] with p hp hpF
  have h1 := hp hpF.1
  have h2 := constraintResidual_le_of_mem_perturbedFeasibleSet hpF 0
  rw [zero_sub, norm_neg, add_zero] at h2
  simp only [hx, mul_zero, add_zero] at h1
  exact h1.trans (by gcongr)

/-- **Exact penalty for calm problems**: if the problem is calm at the feasible point `x`, then for
all large weights `M` the point `x` is a local minimizer over `C` of `f` plus `M` times the residual
of the constraints. It is enough that `f` is bounded below near `x` on `C`, for example lower
semicontinuous at `x` within `C`, or that the constraints are continuous at `x` within `C`. One of
the two is needed (`ConvexAnalysis.isCalmProblemAt_and_not_isLocalMin`). For the maximum of the
violations, as in Clarke's book, see
`ConvexAnalysis.IsCalmProblemAt.exists_isLocalMinOn_add_mul_max`. -/
theorem IsCalmProblemAt.exists_isLocalMinOn_add_mul_constraintResidual
    (hc : IsCalmProblemAt f g h C x)
    (hf : (∃ c, ∀ᶠ y in 𝓝[C] x, c ≤ f y) ∨ ContinuousWithinAt (constraintMap g h) C x)
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0) :
    ∃ M₀, 0 ≤ M₀ ∧ ∀ M ≥ M₀,
      IsLocalMinOn (fun y ↦ f y + M * constraintResidual (constraintMap g h y)) C x := by
  obtain ⟨M, hM⟩ := hc
  obtain ⟨N, hN, W, hW, hNW⟩ := mem_nhds_prod_iff.1 hM
  obtain ⟨ε, hε, hW⟩ := Metric.mem_nhds_iff.1 hW
  have hx0 := constraintResidual_constraintMap_eq_zero_iff.2 ⟨hgx, hhx⟩
  -- where the residual is not small, `f` is bounded below
  obtain ⟨c, hc⟩ : ∃ c, ∀ᶠ y in 𝓝[C] x,
      ε ≤ constraintResidual (constraintMap g h y) → c ≤ f y := by
    rcases hf with ⟨c, hc⟩ | hG
    · exact ⟨c, hc.mono fun y hy _ ↦ hy⟩
    · have h1 := (lipschitzWith_constraintResidual.continuous.tendsto _).comp hG
      rw [hx0] at h1
      exact ⟨0, (h1.eventually_lt_const hε).mono fun y hy h2 ↦ absurd hy h2.not_gt⟩
  refine ⟨max M (|f x - c| * ε⁻¹), le_max_of_le_right (by positivity), fun M' hM' ↦ ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hN, hc, self_mem_nhdsWithin] with y hyN hyf hyC
  simp only [hx0, mul_zero, add_zero]
  have h0 := constraintResidual_nonneg (constraintMap g h y)
  rcases lt_or_ge (constraintResidual (constraintMap g h y)) ε with hr | hr
  · -- `y` solves a small perturbation
    obtain ⟨w, hw, hyw⟩ := exists_mem_perturbedFeasibleSet_norm_eq hyC g h
    have h1 := hNW (mk_mem_prod hyN (hW (by rwa [mem_ball_zero_iff, hw]))) hyw
    simp only [hw] at h1
    exact h1.trans (by gcongr; exact (le_max_left _ _).trans hM')
  · -- far from feasible the penalty is large
    have h1 : |f x - c| * ε⁻¹ * ε ≤ M' * constraintResidual (constraintMap g h y) :=
      mul_le_mul ((le_max_right _ _).trans hM') hr hε.le
        ((le_max_of_le_right (by positivity)).trans hM')
    rw [inv_mul_cancel_right₀ hε.ne'] at h1
    linarith [hyf hr, le_abs_self (f x - c)]

/-- A penalty that is exact at the feasible point `x` makes the problem calm, if the penalty term
is at most a multiple of the residual. -/
theorem isCalmProblemAt_of_isLocalMinOn_add_mul {φ : E → ℝ} {a M : ℝ} (hφ0 : ∀ y, 0 ≤ φ y)
    (ha : 0 ≤ a) (hφ : ∀ y, φ y ≤ a * constraintResidual (constraintMap g h y))
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hmin : IsLocalMinOn (fun y ↦ f y + M * φ y) C x) : IsCalmProblemAt f g h C x := by
  have hx0 := constraintResidual_constraintMap_eq_zero_iff.2 ⟨hgx, hhx⟩
  have hφx : φ x = 0 := le_antisymm ((hφ x).trans_eq (by rw [hx0, mul_zero])) (hφ0 x)
  refine ⟨max M 0 * a, IsLocalMinOn.eventually_le_add_mul_norm (by positivity) hx0
    (Eventually.mono hmin fun y hy ↦ ?_)⟩
  simp only [hx0, hφx, mul_zero, add_zero] at hy ⊢
  calc f x ≤ f y + M * φ y := hy
    _ ≤ f y + max M 0 * φ y := by gcongr; exacts [hφ0 y, le_max_left _ _]
    _ ≤ f y + max M 0 * (a * constraintResidual (constraintMap g h y)) := by gcongr; exact hφ y
    _ = _ := by rw [mul_assoc]

/-- **Calmness is exactness of a penalty**, variant of [Clarke, Proposition 6.4.3][Clarke] for the
Euclidean residual and with its converse: the problem is calm at the feasible point `x` if and only
if `x` is a local minimizer over `C` of `f` plus a multiple of the residual of the constraints. The
hypothesis `hf` is needed only from left to right. -/
theorem isCalmProblemAt_iff_exists_isLocalMinOn
    (hf : (∃ c, ∀ᶠ y in 𝓝[C] x, c ≤ f y) ∨ ContinuousWithinAt (constraintMap g h) C x)
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0) :
    IsCalmProblemAt f g h C x ↔ ∃ M,
      IsLocalMinOn (fun y ↦ f y + M * constraintResidual (constraintMap g h y)) C x :=
  ⟨fun hc ↦ let ⟨M, _, hM⟩ := hc.exists_isLocalMinOn_add_mul_constraintResidual hf hgx hhx
    ⟨M, hM M le_rfl⟩, fun ⟨_, hM⟩ ↦ isCalmProblemAt_of_isLocalMinOn_add_mul
      (fun _ ↦ constraintResidual_nonneg _) zero_le_one (fun _ ↦ (one_mul _).ge) hgx hhx hM⟩

/-- **Exact `ℓ¹` penalty for calm problems**: if the problem is calm at the feasible point `x`, then
`x` is a local minimizer over `C` of `f` plus `M` times the sum of the violations, for all large
`M`. -/
theorem IsCalmProblemAt.exists_isLocalMinOn_add_mul_sum (hc : IsCalmProblemAt f g h C x)
    (hf : (∃ c, ∀ᶠ y in 𝓝[C] x, c ≤ f y) ∨ ContinuousWithinAt (constraintMap g h) C x)
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0) :
    ∃ M₀, 0 ≤ M₀ ∧ ∀ M ≥ M₀,
      IsLocalMinOn (fun y ↦ f y + M * (∑ i, max (g i y) 0 + ∑ j, |h j y|)) C x := by
  obtain ⟨M₀, h0, H⟩ := hc.exists_isLocalMinOn_add_mul_constraintResidual hf hgx hhx
  refine ⟨M₀, h0, fun M hM ↦ Eventually.mono (H M hM) fun y hy ↦ ?_⟩
  simp only [constraintResidual_constraintMap_eq_zero_iff.2 ⟨hgx, hhx⟩, max_eq_right (hgx _), hhx,
    abs_zero, Finset.sum_const_zero, mul_zero, add_zero] at hy ⊢
  have := h0.trans hM
  exact hy.trans (by gcongr; exact constraintResidual_le_sum (constraintMap g h y))

/-- **Exact penalty with the largest violation**, more general than
[Clarke, Proposition 6.4.3][Clarke]: if the problem is calm at the feasible point `x`, then `x` is a
local minimizer over `C` of `f` plus `M` times the largest of the numbers `max (g i y) 0` and
`|h j y|`, for all large `M`. The maximum is written with the norm of `ι → ℝ`, so that it is `0` if
there are no constraints. Clarke has Lipschitz data in a Banach space. Here the space is
topological, and nothing is assumed of `f` if the constraints are continuous at `x` within `C`, and
nothing of the constraints if `f` is bounded below near `x` on `C`. -/
theorem IsCalmProblemAt.exists_isLocalMinOn_add_mul_max (hc : IsCalmProblemAt f g h C x)
    (hf : (∃ c, ∀ᶠ y in 𝓝[C] x, c ≤ f y) ∨ ContinuousWithinAt (constraintMap g h) C x)
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0) :
    ∃ M₀, 0 ≤ M₀ ∧ ∀ M ≥ M₀,
      IsLocalMinOn (fun y ↦ f y + M * max ‖fun i ↦ max (g i y) 0‖ ‖fun j ↦ h j y‖) C x := by
  obtain ⟨M₀, h0, H⟩ := hc.exists_isLocalMinOn_add_mul_constraintResidual hf hgx hhx
  refine ⟨M₀ * √(Fintype.card ι + Fintype.card κ), by positivity, fun M hM ↦
    Eventually.mono (H M₀ le_rfl) fun y hy ↦ ?_⟩
  simp only [constraintResidual_constraintMap_eq_zero_iff.2 ⟨hgx, hhx⟩, max_eq_right (hgx _), hhx,
    ← Pi.zero_def, norm_zero, max_self, mul_zero, add_zero] at hy ⊢
  set b := max ‖fun i ↦ max (g i y) 0‖ ‖fun j ↦ h j y‖
  have hb : 0 ≤ b := (norm_nonneg _).trans (le_max_left _ _)
  have h1 := constraintResidual_le_sqrt_card_mul (w := constraintMap g h y) hb
    (fun i ↦ (le_max_left _ 0).trans ((le_abs_self _).trans
      ((norm_le_pi_norm (fun i ↦ max (g i y) 0) i).trans (le_max_left _ _))))
    fun j ↦ (norm_le_pi_norm (fun j ↦ h j y) j).trans (le_max_right _ _)
  calc f x ≤ f y + M₀ * constraintResidual (constraintMap g h y) := hy
    _ ≤ f y + M₀ * (√(Fintype.card ι + Fintype.card κ) * b) := by gcongr
    _ ≤ f y + M * b := by rw [← mul_assoc]; gcongr

/-- **Calmness is exactness of the `ℓ¹` penalty**: the equivalence of
`ConvexAnalysis.isCalmProblemAt_iff_exists_isLocalMinOn` for the sum of the violations. -/
theorem isCalmProblemAt_iff_exists_isLocalMinOn_sum
    (hf : (∃ c, ∀ᶠ y in 𝓝[C] x, c ≤ f y) ∨ ContinuousWithinAt (constraintMap g h) C x)
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0) :
    IsCalmProblemAt f g h C x ↔ ∃ M,
      IsLocalMinOn (fun y ↦ f y + M * (∑ i, max (g i y) 0 + ∑ j, |h j y|)) C x :=
  ⟨fun hc ↦ let ⟨M, _, hM⟩ := hc.exists_isLocalMinOn_add_mul_sum hf hgx hhx
    ⟨M, hM M le_rfl⟩, fun ⟨_, hM⟩ ↦ isCalmProblemAt_of_isLocalMinOn_add_mul
      (fun _ ↦ by positivity) (Real.sqrt_nonneg _)
      (fun y ↦ sum_le_sqrt_card_mul_constraintResidual (constraintMap g h y)) hgx hhx hM⟩

/-- **Calmness is exactness of the penalty with the largest violation**, variant of
[Clarke, Proposition 6.4.3][Clarke] with its converse: the equivalence of
`ConvexAnalysis.isCalmProblemAt_iff_exists_isLocalMinOn` for the maximum of the violations. -/
theorem isCalmProblemAt_iff_exists_isLocalMinOn_max
    (hf : (∃ c, ∀ᶠ y in 𝓝[C] x, c ≤ f y) ∨ ContinuousWithinAt (constraintMap g h) C x)
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0) :
    IsCalmProblemAt f g h C x ↔ ∃ M,
      IsLocalMinOn (fun y ↦ f y + M * max ‖fun i ↦ max (g i y) 0‖ ‖fun j ↦ h j y‖) C x := by
  refine ⟨fun hc ↦ let ⟨M, _, hM⟩ := hc.exists_isLocalMinOn_add_mul_max hf hgx hhx
    ⟨M, hM M le_rfl⟩, fun ⟨_, hM⟩ ↦ isCalmProblemAt_of_isLocalMinOn_add_mul
      (fun _ ↦ le_max_of_le_left (norm_nonneg _)) zero_le_one (fun y ↦ ?_) hgx hhx hM⟩
  have h0 := constraintResidual_nonneg (constraintMap g h y)
  rw [one_mul]
  refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg h0).2 fun j ↦ abs_le_constraintResidual (constraintMap g h y) j)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_zero_le_constraintResidual (constraintMap g h y) i

/-- **Calmness passes to the closure of `C`**, with the same constant `M`, if the data are
continuous near `x`. -/
theorem eventually_le_add_mul_norm_closure {U : Set E} {M : ℝ} (hU : U ∈ 𝓝 x)
    (hf : ContinuousOn f U) (hG : ContinuousOn (constraintMap g h) U)
    (hM : ∀ᶠ p : E × EuclideanSpace ℝ (ι ⊕ κ) in 𝓝 (x, 0),
      p.1 ∈ perturbedFeasibleSet g h C p.2 → f x ≤ f p.1 + M * ‖p.2‖) :
    ∀ᶠ p : E × EuclideanSpace ℝ (ι ⊕ κ) in 𝓝 (x, 0),
      p.1 ∈ perturbedFeasibleSet g h (closure C) p.2 → f x ≤ f p.1 + M * ‖p.2‖ := by
  filter_upwards [hM.eventually_nhds, (continuous_fst.tendsto (x,
    (0 : EuclideanSpace ℝ (ι ⊕ κ)))).eventually (eventually_mem_nhds_iff.2 hU)] with p hp hpU hpF
  have : (𝓝[C] p.1).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hpF.1
  have hfc : Tendsto f (𝓝[C] p.1) (𝓝 (f p.1)) :=
    (hf.continuousAt hpU).tendsto.mono_left nhdsWithin_le_nhds
  -- points `y ∈ C` near `p.1` are feasible for the perturbation `p.2 + d y`
  obtain ⟨d, hd, hdF⟩ := exists_tendsto_zero_of_mem_perturbedFeasibleSet_closure hpF
    (hG.continuousAt hpU).continuousWithinAt
  have hlim : Tendsto (fun y ↦ p.2 + d y) (𝓝[C] p.1) (𝓝 p.2) := by
    simpa using hd.const_add p.2
  refine ge_of_tendsto (hfc.add (hlim.norm.const_mul M)) ?_
  filter_upwards [((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim).eventually hp,
    self_mem_nhdsWithin] with y hy hyC
  exact hy (hdF y hyC)

/-- **Calmness does not change if `C` is replaced by its closure**, if the data are continuous near
`x`. -/
theorem isCalmProblemAt_closure_iff {U : Set E} (hU : U ∈ 𝓝 x) (hf : ContinuousOn f U)
    (hG : ContinuousOn (constraintMap g h) U) :
    IsCalmProblemAt f g h (closure C) x ↔ IsCalmProblemAt f g h C x :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨M, hM.mono fun _ hp hpF ↦ hp ⟨subset_closure hpF.1, hpF.2⟩⟩,
    fun ⟨M, hM⟩ ↦ ⟨M, eventually_le_add_mul_norm_closure hU hf hG hM⟩⟩

end Topological

/-! ### The qualification implies calmness -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {g : ι → E → ℝ}
  {h : κ → E → ℝ} {C U : Set E} {x : E} {K : ℝ≥0} {k : ℝ}

/-- **No abnormal multiplier implies calmness**, more general than Corollary 5 to [Clarke, Theorem
6.5.2][Clarke]: a problem with Lipschitz data is calm at a local solution `x` at which the
constraints have no abnormal multiplier for some `k ≥ K`. Clarke has finite dimension, a closed set
`C` and `k > K` for a constant `K` that also covers `f`. Here `C` is complete near `x`, in a normed
space. The converse is false (`ConvexAnalysis.isCalmProblemAt_and_not_noAbnormalMultiplierAt`). -/
theorem IsLocalMinOn.isCalmProblemAt
    (hmin : IsLocalMinOn f {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap g h) U) (hk : K ≤ k)
    (hcq : NoAbnormalMultiplierAt g h C k x) : IsCalmProblemAt f g h C x := by
  obtain ⟨Kf, Uf, hUf, hf⟩ := hf
  obtain ⟨m, hm, N, hN, W, hW, H⟩ := hcq.exists_dist_le_mul_norm_sub hgx hhx hC hU hL hk
  refine ⟨Kf * m, ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hUf (eventually_nhdsWithin_iff.1 hmin))
  have h1 : Tendsto (fun p : E × EuclideanSpace ℝ (ι ⊕ κ) ↦ m * ‖p.2‖ + dist p.1 x)
      (𝓝 (x, 0)) (𝓝 0) := by
    have : Continuous fun p : E × EuclideanSpace ℝ (ι ⊕ κ) ↦ m * ‖p.2‖ + dist p.1 x := by fun_prop
    simpa using this.tendsto (x, 0)
  filter_upwards [h1.eventually_lt_const hε, (continuous_fst.tendsto (x,
    (0 : EuclideanSpace ℝ (ι ⊕ κ)))).eventually_mem hN] with p hp hpN hpF
  obtain ⟨z, hz, hd⟩ := H p.2 0 (mem_of_mem_nhds hW) p.1 ⟨hpN, hpF⟩
  rw [zero_sub, norm_neg] at hd
  have hzb : z ∈ ball x ε := by
    rw [mem_ball]
    linarith [dist_triangle z p.1 x]
  have hpb : p.1 ∈ ball x ε := by
    rw [mem_ball]
    linarith [mul_nonneg hm.le (norm_nonneg p.2)]
  have h2 : f x ≤ f z := (hb hzb).2 (by rwa [perturbedFeasibleSet_zero] at hz)
  have h3 := hf.dist_le_mul z (hb hzb).1 p.1 (hb hpb).1
  have h4 := (le_abs_self _).trans ((Real.dist_eq _ _).symm.trans_le h3)
  have h5 : (Kf : ℝ) * dist z p.1 ≤ Kf * (m * ‖p.2‖) := by gcongr
  linarith

/-- **No abnormal multiplier implies calmness**, with one Lipschitz constant for each function and
the constraint qualification for all `k ≥ 0`, as the sufficient conditions of
`ClarkeMultiplierRule.lean` give it. -/
theorem IsLocalMinOn.isCalmProblemAt_of_forall_nonneg
    (hmin : IsLocalMinOn f {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hcq : ∀ k, 0 ≤ k → NoAbnormalMultiplierAt g h C k x) : IsCalmProblemAt f g h C x :=
  let ⟨K, _, hU, hL⟩ := exists_lipschitzOnWith_constraintMap hg hh
  IsLocalMinOn.isCalmProblemAt hmin hgx hhx hC hf hU hL le_rfl (hcq K K.2)

/-- **Exact `ℓ¹` penalty under Slater's condition**: let `x` be a local minimizer of a Lipschitz
function `f` over `y ∈ C`, `g i y ≤ 0`, where `C` is convex and complete near `x`, the constraints
active at `x` are convex, and some point of `C` satisfies these strictly. Then `x` is a local
minimizer over `C` of `f` plus `M` times the sum of the violations, for all large `M`. -/
theorem IsLocalMinOn.exists_isLocalMinOn_add_mul_sum_of_slater
    (hmin : IsLocalMinOn f {y ∈ C | ∀ i, g i y ≤ 0} x) (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V)) (hCc : Convex ℝ C)
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hconv : ∀ i, g i x = 0 → ConvexOn ℝ univ (g i))
    (hslater : ∃ z ∈ C, ∀ i, g i x = 0 → g i z < 0) :
    ∃ M₀, 0 ≤ M₀ ∧ ∀ M ≥ M₀, IsLocalMinOn (fun y ↦ f y + M * ∑ i, max (g i y) 0) C x := by
  have hcalm : IsCalmProblemAt f g (fun _ : Empty ↦ 0) C x :=
    IsLocalMinOn.isCalmProblemAt_of_forall_nonneg (by simpa using hmin) hgx isEmptyElim hC hf hg
      isEmptyElim fun k hk ↦ noAbnormalMultiplierAt_of_slater hk hx hCc hg hconv hslater
  obtain ⟨Kf, U, hU, hfU⟩ := hf
  simpa using hcalm.exists_isLocalMinOn_add_mul_sum (.inl ⟨f x - 1,
    ((hfU.continuousOn.continuousAt hU).eventually_const_lt (sub_one_lt _)).filter_mono
      nhdsWithin_le_nhds |>.mono fun _ h ↦ h.le⟩) hgx isEmptyElim

/-! ### Normal multipliers -/

/-- A product of complete sets is complete. -/
private theorem isComplete_prod {X Y : Type*} [UniformSpace X] [UniformSpace Y] {s : Set X}
    {t : Set Y} (hs : IsComplete s) (ht : IsComplete t) : IsComplete (s ×ˢ t) := by
  intro l hl hle
  have hst : ∀ᶠ p in l, p ∈ s ×ˢ t := le_principal_iff.1 hle
  obtain ⟨a, ha, h1⟩ := hs (l.map Prod.fst) (hl.map uniformContinuous_fst)
    (tendsto_principal.2 (hst.mono fun p hp ↦ hp.1))
  obtain ⟨b, hb, h2⟩ := ht (l.map Prod.snd) (hl.map uniformContinuous_snd)
    (tendsto_principal.2 (hst.mono fun p hp ↦ hp.2))
  exact ⟨(a, b), ⟨ha, hb⟩, (Tendsto.prodMk_nhds h1 h2 : Tendsto id l _)⟩

/-- The multiplier rule for the problem in the variables `(y, w)`. -/
private theorem exists_isClarkeMultiplier_one_aux {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᶠ p : E × EuclideanSpace ℝ (ι ⊕ κ) in 𝓝 (x, 0),
      p.1 ∈ perturbedFeasibleSet g h C p.2 → f x ≤ f p.1 + M * ‖p.2‖)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V)) (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K < k) :
    ∃ (r : ι → ℝ) (s : κ → ℝ), IsClarkeMultiplier f g h C k x 1 r s ∧
      ∑ i, r i ^ 2 + ∑ j, s j ^ 2 ≤ M ^ 2 := by
  -- the perturbation enters with a small factor `t`, so that the Lipschitz constant stays below `k`
  obtain ⟨t, ht, htk⟩ : ∃ t : ℝ, 0 < t ∧ K + t * (M + 1) ≤ k :=
    ⟨(k - K) / (M + 1), div_pos (sub_pos.2 hk) (by linarith), by
      rw [div_mul_cancel₀ _ (by linarith : M + 1 ≠ 0)]; linarith⟩
  set F : E × EuclideanSpace ℝ (ι ⊕ κ) → ℝ := fun p ↦ f p.1 + t * M * ‖p.2‖
  set G : ι → E × EuclideanSpace ℝ (ι ⊕ κ) → ℝ := fun i p ↦ g i p.1 + t * p.2 (.inl i)
  set H : κ → E × EuclideanSpace ℝ (ι ⊕ κ) → ℝ := fun j p ↦ h j p.1 + t * p.2 (.inr j)
  have hmin : IsLocalMinOn F {p ∈ C ×ˢ univ | (∀ i, G i p ≤ 0) ∧ ∀ j, H j p = 0} (x, 0) := by
    refine eventually_nhdsWithin_iff.2 ?_
    have hc : Tendsto (fun p : E × EuclideanSpace ℝ (ι ⊕ κ) ↦ (p.1, t • p.2)) (𝓝 (x, 0))
        (𝓝 (x, 0)) := by
      have : Continuous fun p : E × EuclideanSpace ℝ (ι ⊕ κ) ↦ (p.1, t • p.2) := by fun_prop
      simpa using this.tendsto (x, 0)
    filter_upwards [hc.eventually hM] with p hp hpF
    have := hp ⟨hpF.1.1, hpF.2⟩
    rw [norm_smul, Real.norm_of_nonneg ht.le] at this
    simpa [F, mul_comm t M, mul_assoc] using this
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = t * (M + 1) := ⟨⟨t * (M + 1), by positivity⟩, rfl⟩
  have hLip : LipschitzOnWith (K + c)
      (constraintMap (Sum.elim (fun _ : Unit ↦ F) G) H) (U ×ˢ univ) := by
    have h1 : LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h ∘
        (Prod.fst : E × EuclideanSpace ℝ (ι ⊕ κ) → E)) (U ×ˢ univ) := by
      refine .of_dist_le_mul fun p hp q hq ↦ (hL.dist_le_mul p.1 hp.1 q.1 hq.1).trans ?_
      gcongr
      exact le_max_left _ _
    have h2 : LipschitzOnWith c (constraintMap (Sum.elim
        (fun (_ : Unit) (p : E × EuclideanSpace ℝ (ι ⊕ κ)) ↦ t * M * ‖p.2‖)
        fun i p ↦ t * p.2 (.inl i)) fun j p ↦ t * p.2 (.inr j)) (U ×ˢ univ) := by
      refine lipschitzOnWith_constraintMap_iff.2 fun p _ q _ ↦ ?_
      have e1 : ∑ i, (t * p.2 (.inl i) - t * q.2 (.inl i)) ^ 2 +
          ∑ j, (t * p.2 (.inr j) - t * q.2 (.inr j)) ^ 2 = t ^ 2 * ‖p.2 - q.2‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
        simp only [← mul_sub, mul_pow, ← Finset.mul_sum, ← mul_add, PiLp.sub_apply]
      have e2 : (t * M * ‖p.2‖ - t * M * ‖q.2‖) ^ 2 ≤ (t * M) ^ 2 * ‖p.2 - q.2‖ ^ 2 := by
        rw [← mul_sub, mul_pow]
        gcongr ?_ * ?_
        exact sq_le_sq.2 ((abs_norm_sub_norm_le _ _).trans (le_abs_self _))
      have e3 : ‖p.2 - q.2‖ ≤ dist p q := by
        rw [← dist_eq_norm]
        exact le_max_right _ _
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton]
      rw [add_assoc, e1]
      calc (t * M * ‖p.2‖ - t * M * ‖q.2‖) ^ 2 + t ^ 2 * ‖p.2 - q.2‖ ^ 2 ≤
          (t * M) ^ 2 * ‖p.2 - q.2‖ ^ 2 + t ^ 2 * ‖p.2 - q.2‖ ^ 2 := by gcongr
        _ ≤ (t * (M + 1)) ^ 2 * ‖p.2 - q.2‖ ^ 2 := by
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) hM0) (sq_nonneg ‖p.2 - q.2‖)]
        _ ≤ (t * (M + 1)) ^ 2 * dist p q ^ 2 := by gcongr
        _ = _ := by rw [hc]; ring
    convert h1.add h2 using 1
    ext p ((_ | i) | j) <;> rfl
  obtain ⟨V, hV, hCV⟩ := hC
  obtain ⟨l, r, s, hm, hsum⟩ := IsLocalMinOn.exists_isClarkeMultiplier (k := k) hmin
    ⟨hx, mem_univ _⟩ (by simpa [G] using hgx) (by simpa [H] using hhx)
    ⟨V ×ˢ univ, prod_mem_nhds hV univ_mem, by
      rw [prod_inter_prod, univ_inter]
      exact isComplete_prod hCV (completeSpace_iff_isComplete_univ.1 inferInstance)⟩
    (prod_mem_nhds hU univ_mem) hLip (by rwa [NNReal.coe_add, hc])
  -- the Lagrangian separates into a function of `y` and one of `w`
  set b : EuclideanSpace ℝ (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim r s) with hb
  have hbn : ‖b‖ ^ 2 = ∑ i, r i ^ 2 + ∑ j, s j ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    simp [hb]
  set φ : EuclideanSpace ℝ (ι ⊕ κ) → ℝ := fun w ↦ t * (l * M) * ‖w‖ + t * ⟪b, w⟫_ℝ with hφ
  have hl := hm.objective_nonneg
  have e : clarkeLagrangian F G H (C ×ˢ univ) k l r s =
      clarkeLagrangian f g h C k l r s ∘ ContinuousLinearMap.fst ℝ E _ +
        φ ∘ ContinuousLinearMap.snd ℝ E _ := by
    ext p
    have e1 : ⟪b, p.2⟫_ℝ = ∑ i, r i * p.2 (.inl i) + ∑ j, s j * p.2 (.inr j) := by
      simp [hb, PiLp.inner_apply, mul_comm]
    simp only [clarkeLagrangian_apply, infDist_prod_univ, Pi.add_apply, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', F, G, H, φ, e1, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm _ t]
    ring
  have hφc : ConvexOn ℝ univ φ :=
    ((convexOn_norm convex_univ).smul (by positivity : 0 ≤ t * (l * M))).add
      ((t • (innerSL ℝ b)).toLinearMap.convexOn convex_univ)
  have hφL : ∃ K : ℝ≥0, LipschitzWith K φ := by
    obtain ⟨K₁, h1⟩ : ∃ K : ℝ≥0, LipschitzWith K fun w : EuclideanSpace ℝ (ι ⊕ κ) ↦
      t * (l * M) * ‖w‖ := ⟨_, (lipschitzWith_smul (t * (l * M))).comp lipschitzWith_one_norm⟩
    exact ⟨_, h1.add (t • innerSL ℝ b).lipschitzWith⟩
  obtain ⟨Kφ, hφL⟩ := hφL
  have key : ∀ v w, 0 ≤ clarkeDeriv (clarkeLagrangian f g h C k l r s) x v +
      clarkeDeriv φ 0 w := fun v w ↦ by
    have h1 := hm.zero_mem (v, w)
    rw [e, zero_apply, EReal.coe_zero] at h1
    refine h1.trans ((clarkeDeriv_add_le univ_mem ((hφL.comp
      LipschitzWith.prod_snd).lipschitzOnWith) _).trans (add_le_add ?_ ?_))
    · exact clarkeDeriv_comp_continuousLinearMap_le _ _ _ _
    · exact clarkeDeriv_comp_continuousLinearMap_le _ _ _ _
  have hbM : ‖b‖ ≤ l * M := by
    have h1 := (key 0 (-b)).trans (add_le_add le_rfl
      (clarkeDeriv_le_sub_of_convexOn hφc hφL.continuous.continuousAt (-b)))
    rw [clarkeDeriv_zero, zero_add, EReal.coe_nonneg] at h1
    simp only [hφ, zero_add, norm_neg, norm_zero, mul_zero, inner_zero_right, inner_neg_right,
      real_inner_self_eq_norm_sq, sub_zero, add_zero] at h1
    rcases (norm_nonneg b).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have h2 : 0 ≤ t * ‖b‖ * (l * M - ‖b‖) := by linarith
      linarith [nonneg_of_mul_nonneg_right h2 (mul_pos ht h0)]
  have hl0 : 0 < l := by
    refine hl.lt_of_ne fun h0 ↦ ?_
    rw [← h0, zero_mul] at hbM
    have : ‖b‖ = 0 := le_antisymm hbM (norm_nonneg b)
    rw [← h0, add_assoc, ← hbn, this] at hsum
    norm_num at hsum
  have hm1 : IsClarkeMultiplier f g h C k x l r s :=
    ⟨hl, hm.nonneg, fun i ↦ by simpa [G] using hm.complementary i, fun v ↦ by
      simpa using key v 0⟩
  have hm2 := hm1.smul (inv_pos.2 hl0)
  rw [inv_mul_cancel₀ hl0.ne'] at hm2
  refine ⟨_, _, hm2, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← mul_add]
  rw [← hbn, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rwa [inv_mul_le_iff₀ hl0]

/-- **The normal multipliers** of the problem at `x`, in the sense of [Clarke, Section 6.3][Clarke]:
the vectors `b = (r, s)` for which `(1, r, s)` is a multiplier. This is Clarke's set of multipliers
with the factor `k` and `l = 1`. -/
def normalMultipliers (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (C : Set E) (k : ℝ) (x : E) :
    Set (EuclideanSpace ℝ (ι ⊕ κ)) :=
  {b | IsClarkeMultiplier f g h C k x 1 (fun i ↦ b (.inl i)) fun j ↦ b (.inr j)}

/-- Membership in the set of normal multipliers, unfolded. -/
theorem mem_normalMultipliers {b : EuclideanSpace ℝ (ι ⊕ κ)} :
    b ∈ normalMultipliers f g h C k x ↔
      IsClarkeMultiplier f g h C k x 1 (fun i ↦ b (.inl i)) fun j ↦ b (.inr j) :=
  Iff.rfl

/-- The normal multipliers do not change if `C` is replaced by its closure. -/
@[simp]
theorem normalMultipliers_closure :
    normalMultipliers f g h (closure C) k x = normalMultipliers f g h C k x := by
  ext b
  simp only [mem_normalMultipliers, isClarkeMultiplier_closure_iff]

/-- **The normal multipliers of smooth data** without a set constraint: if `f`, `g i`, `h j` are
strictly differentiable at `x`, then `b` is a normal multiplier if and only if `b i ≥ 0` and
`b i * g i x = 0` for the inequalities and `f' + ∑ b i • g' i + ∑ b j • h' j = 0`. -/
theorem mem_normalMultipliers_univ_iff_of_hasStrictFDerivAt {f' : StrongDual ℝ E}
    {g' : ι → StrongDual ℝ E} {h' : κ → StrongDual ℝ E} (hf : HasStrictFDerivAt f f' x)
    (hg : ∀ i, HasStrictFDerivAt (g i) (g' i) x) (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    {b : EuclideanSpace ℝ (ι ⊕ κ)} :
    b ∈ normalMultipliers f g h univ k x ↔ (∀ i, 0 ≤ b (.inl i)) ∧ (∀ i, b (.inl i) * g i x = 0) ∧
      f' + ∑ i, b (.inl i) • g' i + ∑ j, b (.inr j) • h' j = 0 := by
  simp [mem_normalMultipliers, isClarkeMultiplier_univ_iff_of_hasStrictFDerivAt hf hg hh]

/-- **Limits of normal multipliers** at points `u a → x`, for factors `k a → k₀`, are normal
multipliers at `x`. -/
theorem mem_normalMultipliers_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {u : α → E}
    {k : α → ℝ} {k₀ : ℝ} {b : α → EuclideanSpace ℝ (ι ⊕ κ)} {b₀ : EuclideanSpace ℝ (ι ⊕ κ)}
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hu : Tendsto u l (𝓝 x)) (hk : Tendsto k l (𝓝 k₀)) (hb : Tendsto b l (𝓝 b₀))
    (H : ∀ᶠ a in l, b a ∈ normalMultipliers f g h C (k a) (u a)) :
    b₀ ∈ normalMultipliers f g h C k₀ x :=
  have hc : ∀ c, Tendsto (fun a ↦ b a c) l (𝓝 (b₀ c)) := fun c ↦
    ((EuclideanSpace.proj c : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] ℝ).continuous.tendsto b₀).comp hb
  isClarkeMultiplier_of_tendsto hf hg hh hu hk tendsto_const_nhds
    (tendsto_pi_nhds.2 fun i ↦ hc (.inl i)) (tendsto_pi_nhds.2 fun j ↦ hc (.inr j)) H

/-- The set of normal multipliers is closed. -/
theorem isClosed_normalMultipliers (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U) :
    IsClosed (normalMultipliers f g h C k x) :=
  isClosed_of_closure_subset fun b hb ↦ by
    obtain ⟨u, hu, hub⟩ := mem_closure_iff_seq_limit.1 hb
    exact mem_normalMultipliers_of_tendsto hf hg hh tendsto_const_nhds tendsto_const_nhds hub
      (.of_forall hu)

/-- **The normal multipliers form a compact set** if there is no abnormal multiplier. -/
theorem NoAbnormalMultiplierAt.isCompact_normalMultipliers (hcq : NoAbnormalMultiplierAt g h C k x)
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U) :
    IsCompact (normalMultipliers f g h C k x) := by
  refine isCompact_of_isClosed_isBounded (isClosed_normalMultipliers hf hg hh) ?_
  by_contra hb
  simp only [isBounded_iff_forall_norm_le, not_exists, not_forall, not_le] at hb
  choose b hb hbn using fun n : ℕ ↦ hb (n + 1)
  have hn0 : ∀ n, 0 < ‖b n‖ := fun n ↦ (by positivity : (0 : ℝ) < n + 1).trans (hbn n)
  -- the normalized multipliers cluster at an abnormal one
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (ι ⊕ κ)) 1).tendsto_subseq
    (x := fun n ↦ ‖b n‖⁻¹ • b n) fun n ↦ by simp [norm_smul, (hn0 n).ne']
  have hl : Tendsto (fun n ↦ ‖b (φ n)‖⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ (hbn n).le)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))).comp hφ.tendsto_atTop
  have hc : ∀ c, Tendsto (fun n ↦ ‖b (φ n)‖⁻¹ * b (φ n) c) atTop (𝓝 (a c)) := fun c ↦
    ((EuclideanSpace.proj c : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] ℝ).continuous.tendsto a).comp hlim
  have h0 := isClarkeMultiplier_of_tendsto hf hg hh (C := C) (k₀ := k)
    (tendsto_const_nhds (x := x)) tendsto_const_nhds hl
    (tendsto_pi_nhds.2 fun i ↦ hc (.inl i)) (tendsto_pi_nhds.2 fun j ↦ hc (.inr j))
    (.of_forall fun n ↦ by
      have h1 := (hb (φ n)).smul (inv_pos.2 (hn0 (φ n)))
      rwa [mul_one] at h1)
  obtain ⟨h1, h2⟩ := hcq _ _ (isClarkeMultiplier_zero_left_iff.1 h0)
  have : a = 0 := by
    ext (i | j)
    · exact congrFun h1 i
    · exact congrFun h2 j
  simp [this] at ha

/-- **Calm problems have normal multipliers** whose norm is at most the constant of calmness `M`: a
quantitative form of `ConvexAnalysis.IsCalmProblemAt.exists_isClarkeMultiplier_one`. The space is
complete and `C` is any set. -/
theorem exists_mem_normalMultipliers_norm_le [CompleteSpace E] {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᶠ p : E × EuclideanSpace ℝ (ι ⊕ κ) in 𝓝 (x, 0),
      p.1 ∈ perturbedFeasibleSet g h C p.2 → f x ≤ f p.1 + M * ‖p.2‖)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K ≤ k) :
    ∃ b ∈ normalMultipliers f g h C k x, ‖b‖ ≤ M := by
  have key : ∀ n : ℕ, ∃ b ∈ normalMultipliers f g h C (k + 1 / (n + 1)) x, b ∈ closedBall 0 M :=
    fun n ↦ by
      obtain ⟨r, s, h1, h2⟩ := exists_isClarkeMultiplier_one_aux hM0
        (eventually_le_add_mul_norm_closure hU
          (LipschitzOnWith.of_constraintMap_inl hL (.inl ())).continuousOn
          (LipschitzOnWith.of_constraintMap_sumElim hL).continuousOn hM)
        (subset_closure hx) hgx hhx (IsClosed.exists_isComplete_inter isClosed_closure x) hU hL
        (hk.trans_lt (lt_add_of_pos_right k (Nat.one_div_pos_of_nat (n := n))))
      refine ⟨WithLp.toLp 2 (Sum.elim r s), isClarkeMultiplier_closure_iff.1 h1,
        mem_closedBall_zero_iff.2 ?_⟩
      rw [← sq_le_sq₀ (norm_nonneg _) hM0, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simpa using h2
  choose b hb hbM using key
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hbM
  refine ⟨a, mem_normalMultipliers_of_tendsto
    ⟨K, U, hU, LipschitzOnWith.of_constraintMap_inl hL (.inl ())⟩
    (fun i ↦ ⟨K, U, hU, LipschitzOnWith.of_constraintMap_inl hL (.inr i)⟩)
    (fun j ↦ ⟨K, U, hU, LipschitzOnWith.of_constraintMap_inr hL j⟩) tendsto_const_nhds
    ?_ hlim (.of_forall fun n ↦ hb (φ n)), mem_closedBall_zero_iff.1 ha⟩
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add k

/-- **Calm problems have normal multipliers**, more general than [Clarke, Proposition
6.4.4][Clarke]: if a problem with Lipschitz data is calm at the feasible point `x`, then the
multiplier rule holds at `x` with the multiplier `1` of the objective, for every `k ≥ K`. Clarke has
finite dimension and a closed set `C`. Here the space is complete and `C` is any set: calmness
passes to the closure of `C` (`ConvexAnalysis.isCalmProblemAt_closure_iff`), and the multipliers are
the same. This is different for `ConvexAnalysis.IsLocalMinOn.isCalmProblemAt`, since a local
solution over `C` need not be one over the closure. -/
theorem IsCalmProblemAt.exists_isClarkeMultiplier_one [CompleteSpace E]
    (hc : IsCalmProblemAt f g h C x) (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K ≤ k) :
    ∃ (r : ι → ℝ) (s : κ → ℝ), IsClarkeMultiplier f g h C k x 1 r s := by
  obtain ⟨M, hM⟩ := hc
  obtain ⟨b, hb, -⟩ := exists_mem_normalMultipliers_norm_le (le_max_right M 0)
    (hM.mono fun p hp hpF ↦ (hp hpF).trans (by gcongr; exact le_max_left _ _))
    hx hgx hhx hU hL hk
  exact ⟨_, _, hb⟩

/-- Calm problems have normal multipliers: the set `ConvexAnalysis.normalMultipliers` is not empty,
for data Lipschitz near `x` and every large factor `k`. -/
theorem IsCalmProblemAt.nonempty_normalMultipliers [CompleteSpace E]
    (hc : IsCalmProblemAt f g h C x) (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K ≤ k) :
    (normalMultipliers f g h C k x).Nonempty :=
  let ⟨r, s, H⟩ := hc.exists_isClarkeMultiplier_one hx hgx hhx hU hL hk
  ⟨WithLp.toLp 2 (Sum.elim r s), H⟩

/-- **KKT conditions for calm problems** in Banach spaces, for any set `C`: at a feasible point `x`
at which the problem is calm there are `r ≥ 0` and `s` with `r i * g i x = 0` and generalized
gradients `ξ`, `η i`, `ζ j` of `f`, `g i`, `h j` such that
`-(ξ + ∑ r i • η i + ∑ s j • ζ j)` lies in Clarke's normal cone of `C`. -/
theorem IsCalmProblemAt.exists_kkt_dual [CompleteSpace E] (hc : IsCalmProblemAt f g h C x)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U) :
    ∃ (r : ι → ℝ) (s : κ → ℝ) (ξ : StrongDual ℝ E) (η : ι → StrongDual ℝ E)
      (ζ : κ → StrongDual ℝ E), (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧
        ξ ∈ clarkeSubdifferentialDual f x ∧ (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) ∧
          (∀ j, ζ j ∈ clarkeSubdifferentialDual (h j) x) ∧
            -(ξ + ∑ i, r i • η i + ∑ j, s j • ζ j) ∈ clarkeNormalConeDual C x := by
  obtain ⟨K, U, hU, hL⟩ := exists_lipschitzOnWith_constraintMap
    (g := Sum.elim (fun _ : Unit ↦ f) g) (Sum.rec (fun _ ↦ hf) hg) hh
  obtain ⟨r, s, H⟩ := hc.exists_isClarkeMultiplier_one hx hgx hhx hU hL le_rfl
  obtain ⟨ξ, η, ζ, hξ, hη, hζ, hN⟩ := H.exists_neg_mem_clarkeNormalConeDual K.2 hx hf hg hh
  exact ⟨r, s, ξ, η, ζ, H.nonneg, H.complementary, hξ, hη, hζ, by rwa [one_smul] at hN⟩

end Normed

/-! ### Hilbert spaces -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **KKT conditions for calm problems** in Hilbert spaces, with vectors, for any set `C`: at a
feasible point `x` at which the problem is calm, `u₀ + ∑ r i • u i + ∑ s j • w j + n = 0`
with generalized gradients `u₀`, `u i`, `w j` of `f`, `g i`, `h j`, a vector `n` of Clarke's
normal cone of `C`, `r ≥ 0` and `r i * g i x = 0`. -/
theorem IsCalmProblemAt.exists_kkt {f : H → ℝ} {g : ι → H → ℝ} {h : κ → H → ℝ} {C : Set H} {x : H}
    (hc : IsCalmProblemAt f g h C x)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U) :
    ∃ (r : ι → ℝ) (s : κ → ℝ) (u₀ : H) (u : ι → H) (w : κ → H) (n : H),
      (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧ u₀ ∈ clarkeSubdifferential f x ∧
        (∀ i, u i ∈ clarkeSubdifferential (g i) x) ∧ (∀ j, w j ∈ clarkeSubdifferential (h j) x) ∧
          n ∈ clarkeNormalCone C x ∧ u₀ + ∑ i, r i • u i + ∑ j, s j • w j + n = 0 := by
  obtain ⟨r, s, ξ, η, ζ, hr, hrg, hξ, hη, hζ, hN⟩ :=
    hc.exists_kkt_dual hx hgx hhx hf hg hh
  exact ⟨r, s, _, _, _, _, hr, hrg, toDual_symm_mem_clarkeSubdifferential_iff.2 hξ,
    fun i ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hη i),
    fun j ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hζ j),
    toDual_symm_mem_clarkeNormalCone_iff.2 hN, by simp [map_sum]⟩

/-- The exact `ℓ¹` penalty, if all constraints are strictly differentiable. -/
private theorem IsLocalMinOn.exists_isLocalMin_l1Penalty_of_mfcqAt_aux {E : Set ι} {f : H → ℝ}
    {c : ι → H → ℝ} {x : H} (hmin : IsLocalMinOn f (feasibleSet E c) x) (hx : x ∈ feasibleSet E c)
    (hM : MFCQAt E c x) (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hc : ∀ i, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x) :
    ∃ μ₀, 0 ≤ μ₀ ∧ ∀ μ ≥ μ₀, IsLocalMin (l1Penalty E f c μ) x := by
  classical
  set g : {i // i ∉ E} → H → ℝ := fun i ↦ -c i
  set h : {i // i ∈ E} → H → ℝ := fun j ↦ c j
  have hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U := fun i ↦
    (hc i).neg.exists_lipschitzOnWith
  have hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U := fun j ↦
    (hc j).exists_lipschitzOnWith
  obtain ⟨K, U, hU, hL⟩ := exists_lipschitzOnWith_constraintMap hg hh
  have hgx : ∀ i, g i x ≤ 0 := fun i ↦ neg_nonpos.2 (hx.2 i i.2)
  have hhx : ∀ j, h j x = 0 := fun j ↦ hx.1 j j.2
  have hS : {y ∈ (univ : Set H) | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} = feasibleSet E c := by
    ext y
    simp [feasibleSet, g, h, and_comm]
  obtain ⟨M₀, h0, H⟩ := (IsLocalMinOn.isCalmProblemAt (by rwa [hS]) hgx hhx
    (IsClosed.exists_isComplete_inter isClosed_univ x) hf hU hL le_rfl
      (hM.noAbnormalMultiplierAt K.2 hc)).exists_isLocalMinOn_add_mul_sum
    (.inr (hL.continuousOn.continuousAt hU).continuousWithinAt) hgx hhx
  refine ⟨M₀, h0, fun μ hμ ↦ ?_⟩
  have e : (fun y ↦ f y + μ * (∑ i, max (g i y) 0 + ∑ j, |h j y|)) = l1Penalty E f c μ := by
    ext y
    have := Fintype.sum_subtype_add_sum_subtype (· ∈ E) fun i ↦ |constraintViolation E c i y|
    rw [l1Penalty, l1Infeasibility, ← this, add_comm (∑ i : {i // i ∈ E}, _)]
    congr 3
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [constraintViolation, ite_eq_right i.2, abs_of_nonpos (min_le_right _ _),
        ← max_neg_neg, neg_zero]
      rfl
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [constraintViolation, ite_eq_left j.2]
  have h1 := H μ hμ
  rwa [e, isLocalMinOn_univ_iff] at h1

/-- **Exact `ℓ¹` penalty under the Mangasarian–Fromovitz condition**, variant of [NW, Theorem
17.3][NW], first part: a local solution of a nonlinear program with the constraints `c i = 0` for
`i ∈ E` and `c i ≥ 0` for `i ∉ E` is a local minimizer of the `ℓ¹` penalty function for all large
weights. The objective need only be Lipschitz near `x`, and the inactive constraints continuous at
`x`. Under the stronger condition LICQ, with a strictly differentiable objective,
`ConvexAnalysis.IsLocalMinOn.isLocalMin_l1Penalty` says which weights are enough, those above
`‖λ‖∞`; here only their existence is claimed. -/
theorem IsLocalMinOn.exists_isLocalMin_l1Penalty_of_mfcqAt {E : Set ι} {f : H → ℝ}
    {c : ι → H → ℝ} {x : H} (hmin : IsLocalMinOn f (feasibleSet E c) x) (hx : x ∈ feasibleSet E c)
    (hM : MFCQAt E c x) (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) :
    ∃ μ₀, 0 ≤ μ₀ ∧ ∀ μ ≥ μ₀, IsLocalMin (l1Penalty E f c μ) x := by
  classical
  -- the inactive constraints are positive near `x`; replace them by the constant `1`
  set c' : ι → H → ℝ := fun i ↦ if i ∈ activeSet E c x then c i else fun _ ↦ 1 with hc'
  have h1 : ∀ i ∈ activeSet E c x, c' i = c i := fun i hi ↦ ite_eq_left hi
  have h2 : ∀ i ∉ activeSet E c x, c' i = fun _ ↦ 1 := fun i hi ↦ ite_eq_right hi
  have hE : ∀ i ∈ E, c' i = c i := fun i hi ↦ h1 i (.inl hi)
  have hpos : ∀ᶠ y in 𝓝 x, ∀ i ∉ activeSet E c x, 0 < c i y := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : i ∈ activeSet E c x
    · exact .of_forall fun y h ↦ absurd hi h
    · have h0 : 0 < c i x := (hx.2 i fun h ↦ hi (.inl h)).lt_of_ne' fun h ↦ hi (.inr h)
      exact ((hcont i hi).eventually_const_lt h0).mono fun y hy _ ↦ hy
  have hviol : ∀ᶠ y in 𝓝 x, ∀ i, constraintViolation E c' i y = constraintViolation E c i y := by
    filter_upwards [hpos] with y hy i
    by_cases hi : i ∈ activeSet E c x
    · simp only [constraintViolation, h1 i hi]
    · have hiE : i ∉ E := fun h ↦ hi (.inl h)
      simp [constraintViolation, h2 i hi, hiE, (hy i hi).le]
  have hfeas : ∀ᶠ y in 𝓝 x, y ∈ feasibleSet E c' → y ∈ feasibleSet E c := by
    filter_upwards [hpos] with y hy hyF
    refine ⟨fun i hi ↦ hE i hi ▸ hyF.1 i hi, fun i hi ↦ ?_⟩
    by_cases hia : i ∈ activeSet E c x
    · exact h1 i hia ▸ hyF.2 i hi
    · exact (hy i hia).le
  have hx' : x ∈ feasibleSet E c' := by
    refine ⟨fun i hi ↦ by rw [hE i hi, hx.1 i hi], fun i hi ↦ ?_⟩
    by_cases hia : i ∈ activeSet E c x
    · rw [h1 i hia]
      exact hx.2 i hi
    · simp [h2 i hia]
  have hM' : MFCQAt E c' x := by
    obtain ⟨hind, w, hwE, hwI⟩ := hM
    refine ⟨?_, w, fun i hi ↦ by rw [hE i hi, hwE i hi], fun i hi h0 ↦ ?_⟩
    · simpa only [hE _ (Subtype.coe_prop _)] using hind
    · by_cases hia : i ∈ activeSet E c x
      · rw [h1 i hia] at h0 ⊢
        exact hwI i hi h0
      · simp [h2 i hia] at h0
  obtain ⟨μ₀, h0, H⟩ := IsLocalMinOn.exists_isLocalMin_l1Penalty_of_mfcqAt_aux (c := c')
    (eventually_nhdsWithin_iff.2 (by
      filter_upwards [eventually_nhdsWithin_iff.1 hmin, hfeas] with y hy hyF hy'
      exact hy (hyF hy'))) hx' hM' hf fun i ↦ by
        by_cases hi : i ∈ activeSet E c x
        · rw [h1 i hi]
          exact hc i hi
        · rw [h2 i hi]
          simpa using hasStrictFDerivAt_const (1 : ℝ) x
  refine ⟨μ₀, h0, fun μ hμ ↦ (H μ hμ).congr ?_⟩
  filter_upwards [hviol] with y hy
  simp only [l1Penalty, l1Infeasibility, hy]

end Hilbert

/-! ### Examples -/

/-- **A problem that is not calm**: `min y` subject to `y² = 0`. The only feasible point `0` is the
solution, but it is not a local minimizer of `y + M y²` for any weight `M`. -/
theorem not_isCalmProblemAt_sq :
    ¬IsCalmProblemAt (fun y : ℝ ↦ y) (fun _ : Empty ↦ 0) (fun _ : Unit ↦ fun y ↦ y ^ 2) univ 0 ∧
      ∀ M : ℝ, ¬IsLocalMin (fun y : ℝ ↦ y + M * y ^ 2) 0 := by
  suffices key : ¬IsCalmProblemAt (fun y : ℝ ↦ y) (fun _ : Empty ↦ 0)
      (fun _ : Unit ↦ fun y ↦ y ^ 2) univ 0 from ⟨key, fun M hM ↦ key
    ((isCalmProblemAt_iff_exists_isLocalMinOn
      (.inl ⟨-1, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by norm_num))⟩) isEmptyElim
        (by simp)).2 ⟨M, by
          simpa [constraintResidual_constraintMap, Real.sqrt_sq (sq_nonneg _),
            isLocalMinOn_univ_iff] using hM⟩)⟩
  intro hc
  obtain ⟨K, U, hU, hL⟩ := exists_lipschitzOnWith_constraintMap (x := (0 : ℝ))
    (g := Sum.elim (fun _ : Unit ↦ fun y : ℝ ↦ y) fun _ : Empty ↦ 0)
    (h := fun _ : Unit ↦ fun y : ℝ ↦ y ^ 2)
    (Sum.rec (fun _ ↦ ⟨1, univ, univ_mem, LipschitzWith.id.lipschitzOnWith⟩) isEmptyElim)
    fun _ ↦ ((hasStrictDerivAt_id (0 : ℝ)).pow 2).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r, s, H⟩ := hc.exists_isClarkeMultiplier_one (mem_univ _) isEmptyElim (by simp)
    hU hL le_rfl
  exact one_ne_zero (isClarkeMultiplier_sq_iff.1 H)

/-- **A calm problem without an exact penalty**: on the line let `h y = 0` for `y = 0` and `h y = 1`
otherwise, and let `f y = -1 / |y|` for `y ≠ 0` and `f 0 = 0`. Minimizing `f` subject to `h y = 0`
is calm at `0`, since no other point is feasible for a small perturbation, but `0` is not a local
minimizer of `f + M |h|` for any `M`. So the hypothesis `hf` of
`ConvexAnalysis.IsCalmProblemAt.exists_isLocalMinOn_add_mul_constraintResidual` is needed: here `f`
is not bounded below near `0` and `h` is not continuous at `0`. -/
theorem isCalmProblemAt_and_not_isLocalMin {f h : ℝ → ℝ} (hf : f = fun y ↦ -|y|⁻¹)
    (hh : h = fun y ↦ if y = 0 then 0 else 1) :
    IsCalmProblemAt f (fun _ : Empty ↦ 0) (fun _ : Unit ↦ h) univ 0 ∧
      ∀ M : ℝ, ¬IsLocalMin (fun y ↦ f y + M * |h y|) 0 := by
  refine ⟨⟨0, ?_⟩, fun M hM ↦ ?_⟩
  · filter_upwards [(continuous_snd.tendsto ((0 : ℝ),
      (0 : EuclideanSpace ℝ (Empty ⊕ Unit)))).eventually_mem (ball_mem_nhds 0 one_pos)]
      with p hp hpF
    have h1 : h p.1 + p.2 (.inr ()) = 0 := hpF.2.2 ()
    have h2 := (abs_le.1 (PiLp.norm_apply_le p.2 (.inr ()))).1
    have h3 := mem_ball_zero_iff.1 hp
    have h4 : p.1 = 0 := by
      by_contra h0
      simp only [hh, h0, ite_false] at h1
      linarith
    simp [h4]
  · have h1 : Tendsto (fun y : ℝ ↦ |y|⁻¹) (𝓝[≠] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_abs_nhdsNE_zero)
    obtain ⟨y, hy, hyM, hy0⟩ := ((Eventually.filter_mono nhdsWithin_le_nhds hM).and
      ((h1.eventually_gt_atTop M).and self_mem_nhdsWithin)).exists
    have hy0 : y ≠ 0 := hy0
    simp only [hf, hh, hy0, abs_zero, inv_zero, neg_zero, ite_true, ite_false, abs_one, mul_one,
      mul_zero, add_zero] at hy
    linarith

/-- **Calm, but with abnormal multipliers**: `min y` subject to `y = 0`, with the constraint written
twice. The multipliers `(1, -1)` of the two copies cancel, so the qualification fails for every `k`;
the problem is calm with `M = 1`. -/
theorem isCalmProblemAt_and_not_noAbnormalMultiplierAt :
    IsCalmProblemAt (fun y : ℝ ↦ y) (fun _ : Empty ↦ 0) (fun _ : Fin 2 ↦ fun y ↦ y) univ 0 ∧
      ∀ k, ¬NoAbnormalMultiplierAt (fun _ : Empty ↦ (0 : ℝ → ℝ)) (fun _ : Fin 2 ↦ fun y ↦ y) univ k
        0 := by
  refine ⟨⟨1, .of_forall fun p hp ↦ ?_⟩, fun k H ↦ ?_⟩
  · have h1 : p.1 + p.2 (.inr 0) = 0 := hp.2.2 0
    have h2 := (le_abs_self _).trans (PiLp.norm_apply_le p.2 (.inr 0))
    linarith
  · have h1 := H 0 ![1, -1] ⟨le_rfl, fun _ ↦ le_rfl, isEmptyElim, ?_⟩
    · simpa using congrFun h1.2 0
    · have e : clarkeLagrangian 0 (fun _ : Empty ↦ (0 : ℝ → ℝ)) (fun _ : Fin 2 ↦ fun y ↦ y) univ k 0
          0 ![1, -1] = fun _ ↦ 0 := by
        ext y
        simp [clarkeLagrangian_apply, infDist_zero_of_mem (mem_univ y)]
      rw [e, clarkeSubdifferentialDual_const]
      rfl

end ConvexAnalysis
