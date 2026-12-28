/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.NonlinearProgramming

/-!
# Quadratic and exact penalty methods

Penalty methods for the nonlinear program

  minimize `f x` subject to `c i x = 0` for `i ∈ E` and `c i x ≥ 0` for `i ∉ E`

of `ConvexAnalysis.NonlinearProgramming`, following [NW, Sections 17.1–17.2][NW]. The quadratic
penalty function `Q(x; μ) = f x + (μ / 2) ∑ i, v i x²` and the `ℓ₁` penalty function
`φ₁(x; μ) = f x + μ ∑ i, |v i x|` are built from the constraint violations `v i x` (`c i x` for
equality constraints, `min (c i x) 0` for inequality constraints).

For the quadratic penalty method, limits of global minimizers of `Q(·; μ k)` with `μ k → ∞` are
global solutions (Theorem 17.1), and limits of approximately stationary points are stationary for
the infeasibility `∑ i, v i x²` or, if feasible and under LICQ, KKT points, with multiplier
estimates `-μ k v i (x k) → λ i` (Theorem 17.2). For the `ℓ₁` penalty function, a KKT point
satisfying the second-order sufficient conditions is a strict local minimizer with quadratic
growth of `φ₁(·; μ)` for every `μ > ‖λ‖∞`, and under LICQ a local solution is a local minimizer of
`φ₁(·; μ)` (Theorem 17.3); feasible directionally stationary points of `φ₁` are KKT points
(Theorem 17.4).

## Main definitions

* `ConvexAnalysis.constraintViolation E c i x`: the violation `v i x` of the constraint `i`.
* `ConvexAnalysis.quadraticPenalty E f c μ`: the quadratic penalty function `Q(·; μ)`
  [NW, (17.2), (17.7)][NW].
* `ConvexAnalysis.l1Infeasibility E c`: the measure of infeasibility `h(x) = ∑ i, |v i x|`
  [NW, (17.27)][NW].
* `ConvexAnalysis.l1Penalty E f c μ`: the `ℓ₁` penalty function `φ₁(·; μ)` [NW, (17.22)][NW].
* `ConvexAnalysis.IsDirStationaryAt φ x`: `x` is a (directionally) stationary point of `φ`:
  `φ (x + t p) ≥ φ x - ε t` for small `t > 0`, every direction `p` and every `ε > 0`; for functions
  with one-sided directional derivatives `D(φ; p)` this is `D(φ; p) ≥ 0` for all `p`
  [NW, Definition 17.1][NW] (`ConvexAnalysis.isDirStationaryAt_iff_of_hasDerivWithinAt`).

## Main statements

* `ConvexAnalysis.isMinOn_of_tendsto_quadraticPenalty`,
  `ConvexAnalysis.isMinOn_of_mapClusterPt_quadraticPenalty`: **[NW, Theorem 17.1][NW]**, for
  equality and inequality constraints, along any filter, and for approximate minimizers
  (`Q(x a; μ a) ≤ f y + ε a` on the feasible set with `ε a → 0`).
* `ConvexAnalysis.isMinOn_quadraticPenalty_zero_and_feasibleSet_eq_empty`: Theorem 17.1 needs a
  feasible point.
* `ConvexAnalysis.gradient_sum_constraintViolation_sq_eq_zero_of_tendsto`: an (infeasible) limit
  point of the quadratic penalty method is a stationary point of `∑ i, v i x²`
  (**[NW, Theorem 17.2][NW]**, first part).
* `ConvexAnalysis.exists_isKKTPoint_of_tendsto_quadraticPenalty`,
  `ConvexAnalysis.exists_isKKTPoint_of_tendsto_quadraticPenalty_univ`: **[NW, Theorem 17.2][NW]**,
  second part, with the multiplier estimates [NW, (17.10)][NW], for inequality constraints as well.
* `ConvexAnalysis.IsKKTPoint.exists_forall_add_sq_le_l1Penalty`,
  `ConvexAnalysis.IsKKTPoint.eventually_lt_l1Penalty`: **[NW, Theorem 17.3][NW]**, second part:
  under the second-order sufficient conditions, `x` is a strict local minimizer of `φ₁(·; μ)` with
  quadratic growth for every `μ > ‖λ‖∞`.
* `ConvexAnalysis.IsLocalMinOn.isLocalMin_l1Penalty`,
  `ConvexAnalysis.IsKKTPoint.eventually_lt_l1Penalty_of_licqAt`: **[NW, Theorem 17.3][NW]**, first
  part, under LICQ: a local (strict local) solution is a local (strict local) minimizer of
  `φ₁(·; μ)` for every `μ > ‖λ‖∞`.
* `ConvexAnalysis.isKKTPoint_neg_sq_and_not_isLocalMin_l1Penalty`: the first part of Theorem 17.3
  is false without a constraint qualification.
* `ConvexAnalysis.IsDirStationaryAt.exists_isKKTPoint_l1Penalty`,
  `ConvexAnalysis.isDirStationaryAt_l1Infeasibility`: **[NW, Theorem 17.4][NW]**.
* `ConvexAnalysis.HasStrictFDerivAt.exists_eventually_norm_sub_le`: metric regularity of a strictly
  differentiable map with surjective derivative onto a finite-dimensional space (a consequence of
  the Lyusternik–Graves theorem, here proved from Mathlib's local inverse), and
  `ConvexAnalysis.LICQAt.exists_eventually_norm_sub_le`, its form for the active constraints under
  LICQ.

## Implementation notes

The quadratic penalty function of [NW, (17.7)][NW] is defined for equality and inequality
constraints together, with violations `min (c i x) 0`; Theorems 17.1 and 17.2 are proved in this
generality (NW state them for equality constraints).

Findings about [NW]: the proof of Theorem 17.1 starts from a global solution `x̄`, which the
statement does not provide; for an infeasible problem the conclusion fails (`min 0` subject to
`x² + 1 = 0`). NW do not assume feasibility throughout: after Theorem 17.2 they discuss the
infeasible case ("we often observe convergence of the quadratic-penalty method to stationary
points or minimizers of `‖c(x)‖²`"). A feasible point suffices; a global solution need not exist.
The first part of Theorem 17.3 is false without a constraint qualification if "first-order
necessary conditions" means the KKT conditions, as NW use the phrase before Theorem 17.2 ("any KKT
point (that is, a point satisfying first-order necessary conditions; see (12.34))"; Theorem 17.5,
in contrast, requires LICQ explicitly): for `min -x²` subject to `x³ = 0`, `0` is the only feasible
point and a KKT point with every multiplier, but no `φ₁(·; μ)` has a local minimum at `0`. If the
phrase is read as including LICQ (the hypothesis of Theorem 12.1), the statement holds, also for
local solutions that are not strict. NW's Theorem 17.4 asks for stationarity of `φ₁(·; μ)` for all
`μ` above a threshold; for the feasible case one `μ` is enough (stationarity at `μ` implies it for
larger `μ`, so this covers no new points).

The metric regularity estimate is the tool behind the first part of Theorem 17.3: near `x`, every
infeasible `y` has a feasible `p` with `‖p - y‖ ≤ K h(y)`. `ConstraintRegularity.lean` has such an
estimate for Lipschitz constraints, and `CalmProblem.lean` exact penalties for them, among them the
`ℓ¹` penalty function under the Mangasarian–Fromovitz condition
(`IsLocalMinOn.exists_isLocalMin_l1Penalty_of_mfcqAt`).

Mathlib search (December 2026): Mathlib has no penalty functions, exact penalties or
infeasibility measures; searches of its pull requests for "penalty", "exact penalty",
"augmented Lagrangian" and "method of multipliers" found nothing related. optlib has no penalty
methods either. Mathlib's `HasStrictFDerivAt.localInverse` (Banach spaces, invertible derivative)
is used for metric regularity. Mathlib has Graves' theorem
(`ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse`) and the open mapping form
`HasStrictFDerivAt.map_nhds_eq_of_surj`, but not the metric regularity estimate with a moving base
point; deriving it from Graves' theorem would remove the finite dimension of the target.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Chapter 17.

## Tags

penalty method, quadratic penalty, exact penalty, l1 penalty, KKT point, multiplier estimate,
metric regularity
-/

@[expose] public section

open Set Filter Topology Asymptotics
open scoped InnerProductSpace NNReal

namespace ConvexAnalysis

section Definitions

variable {H : Type*} {ι : Type*}

open Classical in
/-- The **violation** of the constraint `i` at `x`: `c i x` for an equality constraint (`i ∈ E`)
and `min (c i x) 0 = -[c i x]⁻` for an inequality constraint `c i x ≥ 0`. All violations vanish
exactly at the feasible points
(`ConvexAnalysis.mem_feasibleSet_iff_forall_constraintViolation_eq_zero`). -/
noncomputable def constraintViolation (E : Set ι) (c : ι → H → ℝ) (i : ι) (x : H) : ℝ :=
  if i ∈ E then c i x else min (c i x) 0

/-- The **quadratic penalty function**
`Q(x; μ) = f x + (μ / 2) (∑_{i ∈ E} c i x² + ∑_{i ∉ E} ([c i x]⁻)²)` [NW, (17.2), (17.7)][NW]. -/
noncomputable def quadraticPenalty [Fintype ι] (E : Set ι) (f : H → ℝ) (c : ι → H → ℝ) (μ : ℝ)
    (x : H) : ℝ :=
  f x + μ / 2 * ∑ i, constraintViolation E c i x ^ 2

/-- The **measure of infeasibility** `h(x) = ∑_{i ∈ E} |c i x| + ∑_{i ∉ E} [c i x]⁻`
[NW, (17.27)][NW]. -/
noncomputable def l1Infeasibility [Fintype ι] (E : Set ι) (c : ι → H → ℝ) (x : H) : ℝ :=
  ∑ i, |constraintViolation E c i x|

/-- The **`ℓ₁` penalty function** `φ₁(x; μ) = f x + μ h(x)` [NW, (17.22)][NW], with the measure of
infeasibility `h = ConvexAnalysis.l1Infeasibility E c`. -/
noncomputable def l1Penalty [Fintype ι] (E : Set ι) (f : H → ℝ) (c : ι → H → ℝ) (μ : ℝ) (x : H) :
    ℝ :=
  f x + μ * l1Infeasibility E c x

variable {E : Set ι} {c : ι → H → ℝ} {i : ι} {x : H}

/-- The violation of an equality constraint is `c i x`. -/
theorem constraintViolation_of_mem (hi : i ∈ E) : constraintViolation E c i x = c i x := by
  simp [constraintViolation, hi]

/-- The violation of an inequality constraint is `min (c i x) 0`. -/
theorem constraintViolation_of_notMem (hi : i ∉ E) :
    constraintViolation E c i x = min (c i x) 0 := by
  simp [constraintViolation, hi]

/-- The violation of an inequality constraint is `≤ 0`. -/
theorem constraintViolation_nonpos (hi : i ∉ E) : constraintViolation E c i x ≤ 0 := by
  rw [constraintViolation_of_notMem hi]
  exact min_le_right _ _

/-- The violation of an inequality constraint vanishes where the constraint is positive. -/
theorem constraintViolation_eq_zero_of_pos (hi : i ∉ E) (hc : 0 < c i x) :
    constraintViolation E c i x = 0 := by
  rw [constraintViolation_of_notMem hi, min_eq_right hc.le]

/-- A point is feasible iff all constraint violations vanish. -/
theorem mem_feasibleSet_iff_forall_constraintViolation_eq_zero :
    x ∈ feasibleSet E c ↔ ∀ i, constraintViolation E c i x = 0 := by
  constructor
  · intro hx i
    by_cases hi : i ∈ E
    · rw [constraintViolation_of_mem hi, hx.1 i hi]
    · rw [constraintViolation_of_notMem hi, min_eq_right (hx.2 i hi)]
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simpa [constraintViolation_of_mem hi] using h i
    · have := h i
      rw [constraintViolation_of_notMem hi, min_eq_iff] at this
      rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [h1]
      · exact h2

/-- The violation is continuous at `x` if the constraint is. -/
theorem ContinuousAt.constraintViolation [TopologicalSpace H] (hc : ContinuousAt (c i) x) :
    ContinuousAt (constraintViolation E c i) x := by
  by_cases hi : i ∈ E
  · have : ConvexAnalysis.constraintViolation E c i = c i :=
      funext fun y ↦ constraintViolation_of_mem hi
    rw [this]
    exact hc
  · have : ConvexAnalysis.constraintViolation E c i = fun y ↦ min (c i y) 0 :=
      funext fun y ↦ constraintViolation_of_notMem hi
    rw [this]
    exact hc.min continuousAt_const

variable [Fintype ι] {f : H → ℝ}

/-- On the feasible set the quadratic penalty function is `f`. -/
theorem quadraticPenalty_eq_of_mem_feasibleSet {μ : ℝ} (hx : x ∈ feasibleSet E c) :
    quadraticPenalty E f c μ x = f x := by
  simp [quadraticPenalty, mem_feasibleSet_iff_forall_constraintViolation_eq_zero.1 hx]

/-- The measure of infeasibility is nonnegative. -/
theorem l1Infeasibility_nonneg : 0 ≤ l1Infeasibility E c x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The measure of infeasibility vanishes exactly on the feasible set. -/
theorem l1Infeasibility_eq_zero_iff : l1Infeasibility E c x = 0 ↔ x ∈ feasibleSet E c := by
  rw [l1Infeasibility, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _,
    mem_feasibleSet_iff_forall_constraintViolation_eq_zero]
  simp

/-- The measure of infeasibility is continuous at `x` if the constraints are. -/
theorem continuousAt_l1Infeasibility [TopologicalSpace H] (hc : ∀ i, ContinuousAt (c i) x) :
    ContinuousAt (l1Infeasibility E c) x :=
  tendsto_finsetSum _ fun i _ ↦ (ContinuousAt.constraintViolation (hc i)).abs

/-- For equality constraints the measure of infeasibility is `‖c x‖₁ = ∑ i, |c i x|`. -/
theorem l1Infeasibility_univ : l1Infeasibility univ c x = ∑ i, |c i x| := by
  simp [l1Infeasibility, constraintViolation_of_mem]

/-- On the feasible set the `ℓ₁` penalty function is `f`. -/
theorem l1Penalty_eq_of_mem_feasibleSet {μ : ℝ} (hx : x ∈ feasibleSet E c) :
    l1Penalty E f c μ x = f x := by
  rw [l1Penalty, l1Infeasibility_eq_zero_iff.2 hx, mul_zero, add_zero]

end Definitions

section Derivatives

/-- The derivative of `t ↦ (min t 0)²` is `2 min t 0`. -/
theorem hasDerivAt_min_zero_sq (t : ℝ) : HasDerivAt (fun s : ℝ ↦ min s 0 ^ 2) (2 * min t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have : (fun s : ℝ ↦ min s 0 ^ 2) =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
      filter_upwards [gt_mem_nhds ht] with s hs
      rw [min_eq_left hs.le]
    rw [min_eq_left ht.le]
    simpa using (hasDerivAt_pow 2 t).congr_of_eventuallyEq this
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, mul_zero, smul_zero]
    refine IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    have h1 : |min s 0| ≤ |s| := by
      rcases le_total s 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_zero]; exact abs_nonneg s
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
    calc |min s 0| * |min s 0| ≤ |s| * |s| := mul_le_mul h1 h1 (abs_nonneg _) (abs_nonneg _)
      _ ≤ ε * |s| := mul_le_mul_of_nonneg_right (by simpa using hs.le) (abs_nonneg _)
  · have : (fun s : ℝ ↦ min s 0 ^ 2) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [min_eq_right hs.le]
      norm_num
    rw [min_eq_right ht.le, mul_zero]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq this

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  {E : Set ι} {c : ι → H → ℝ} {f : H → ℝ} {i : ι} {x : H}

/-- The gradient of the squared violation is `2 v ∇c i`. -/
theorem hasGradientAt_constraintViolation_sq (hc : DifferentiableAt ℝ (c i) x) :
    HasGradientAt (fun y ↦ constraintViolation E c i y ^ 2)
      ((2 * constraintViolation E c i x) • gradient (c i) x) x := by
  have hg := hc.hasGradientAt
  by_cases hi : i ∈ E
  · simp only [constraintViolation_of_mem hi]
    rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
    convert hg.pow 2 using 1
    ext v
    simp
  · simp only [constraintViolation_of_notMem hi]
    rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
    rw [map_smul]
    exact (hasDerivAt_min_zero_sq (c i x)).comp_hasFDerivAt x hg

variable [Fintype ι]

/-- The gradient of the quadratic penalty function, `∇Q(x; μ) = ∇f x + μ ∑ v i ∇c i x`, with the
violations `v i` [NW, (17.11)][NW]; for inequality constraints `v i = -[c i x]⁻`. -/
theorem hasGradientAt_quadraticPenalty {μ : ℝ} (hf : DifferentiableAt ℝ f x)
    (hc : ∀ i, DifferentiableAt ℝ (c i) x) :
    HasGradientAt (quadraticPenalty E f c μ)
      (gradient f x + μ • ∑ i, constraintViolation E c i x • gradient (c i) x) x := by
  have hs : HasGradientAt (fun y ↦ ∑ i, constraintViolation E c i y ^ 2)
      (∑ i, (2 * constraintViolation E c i x) • gradient (c i) x) x := by
    have := HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun i y ↦ constraintViolation E c i y ^ 2) fun i _ ↦
      (hasGradientAt_constraintViolation_sq (E := E) (hc i)).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    convert this using 1
    simp [map_sum]
  rw [hasGradientAt_iff_hasFDerivAt] at hs ⊢
  convert hf.hasGradientAt.hasFDerivAt.add (hs.const_mul (μ / 2)) using 1
  · funext v
    simp [quadraticPenalty]
  · rw [← map_smul, ← map_add, Finset.smul_sum, Finset.smul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring

/-- The gradient of the quadratic penalty function, `∇Q(x; μ) = ∇f x + μ ∑ v i ∇c i x`
[NW, (17.11)][NW]. -/
theorem gradient_quadraticPenalty {μ : ℝ} (hf : DifferentiableAt ℝ f x)
    (hc : ∀ i, DifferentiableAt ℝ (c i) x) :
    gradient (quadraticPenalty E f c μ) x =
      gradient f x + μ • ∑ i, constraintViolation E c i x • gradient (c i) x :=
  (hasGradientAt_quadraticPenalty hf hc).gradient

end Derivatives

section QuadraticPenalty

variable {H : Type*} [TopologicalSpace H] {ι : Type*} [Fintype ι] {E : Set ι} {c : ι → H → ℝ}
  {f : H → ℝ}

/-- **Convergence of the quadratic penalty method with global minimizers**, along a filter: if the
points `x a` beat every feasible point in the quadratic penalty function up to `ε a → 0`,
`Q(x a; μ a) ≤ f y + ε a` for feasible `y` (as global or approximate global minimizers of
`Q(·; μ a)` do), with `μ a → ∞`, and `x a → x⋆`, then `x⋆` is a global minimizer of `f` on the
feasible set. The feasible set must be nonempty
(`ConvexAnalysis.isMinOn_quadraticPenalty_zero_and_feasibleSet_eq_empty`); `f` and the constraints
are continuous at `x⋆`. -/
theorem isMinOn_of_tendsto_quadraticPenalty {α : Type*} {l : Filter α} [l.NeBot] {μ : α → ℝ}
    {x : α → H} {xstar : H} {ε : α → ℝ} (hne : (feasibleSet E c).Nonempty)
    (hε : Tendsto ε l (𝓝 0))
    (hle : ∀ᶠ a in l, ∀ y ∈ feasibleSet E c, quadraticPenalty E f c (μ a) (x a) ≤ f y + ε a)
    (hμ : Tendsto μ l atTop) (hx : Tendsto x l (𝓝 xstar)) (hf : ContinuousAt f xstar)
    (hc : ∀ i, ContinuousAt (c i) xstar) :
    xstar ∈ feasibleSet E c ∧ IsMinOn f (feasibleSet E c) xstar := by
  set S : H → ℝ := fun y ↦ ∑ i, constraintViolation E c i y ^ 2
  have hS : Tendsto (fun a ↦ S (x a)) l (𝓝 (S xstar)) :=
    tendsto_finsetSum _ fun i _ ↦
      ((ContinuousAt.constraintViolation (E := E) (hc i)).tendsto.comp hx).pow 2
  have hS0 : ∀ y, 0 ≤ S y := fun y ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hfx : Tendsto (fun a ↦ f (x a)) l (𝓝 (f xstar)) := hf.tendsto.comp hx
  have hQ : ∀ a, quadraticPenalty E f c (μ a) (x a) = f (x a) + μ a / 2 * S (x a) := fun a ↦ rfl
  -- feasibility: otherwise the penalty term tends to `∞`
  have hSx : S xstar = 0 := by
    by_contra hne0
    have hpos : 0 < S xstar := lt_of_le_of_ne (hS0 xstar) (Ne.symm hne0)
    obtain ⟨y, hy⟩ := hne
    obtain ⟨a, ha1, ha2, ha3, ha4, ha5⟩ := (hle.and ((hfx.eventually (lt_mem_nhds
      (sub_one_lt (f xstar)))).and ((hS.eventually (lt_mem_nhds (half_lt_self hpos))).and
      ((hμ.eventually_ge_atTop (4 * (|f y - f xstar| + 2) / S xstar)).and
      (hε.eventually (gt_mem_nhds one_pos)))))).exists
    have h1 := ha1 y hy
    rw [hQ] at h1
    have h4 : 4 * (|f y - f xstar| + 2) ≤ μ a * S xstar := by
      rwa [div_le_iff₀ hpos] at ha4
    have h5 : 0 ≤ μ a := le_trans (by positivity) ha4
    have h6 : μ a * S xstar ≤ 2 * (μ a * S (x a)) := by nlinarith
    nlinarith [le_abs_self (f y - f xstar)]
  have hfeas : xstar ∈ feasibleSet E c := by
    rw [mem_feasibleSet_iff_forall_constraintViolation_eq_zero]
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg
      (constraintViolation E c i xstar)).1 hSx i (Finset.mem_univ i)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  refine ⟨hfeas, fun y hy ↦ ?_⟩
  have hlim : Tendsto (fun a ↦ f y + ε a) l (𝓝 (f y)) := by
    simpa using tendsto_const_nhds.add hε
  refine le_of_tendsto_of_tendsto hfx hlim ?_
  filter_upwards [hle, hμ.eventually_ge_atTop 0] with a ha hμa
  have := ha y hy
  rw [hQ] at this
  have : 0 ≤ μ a / 2 * S (x a) := mul_nonneg (by linarith) (hS0 _)
  linarith

/-- **Convergence of the quadratic penalty method with global minimizers** [NW, Theorem 17.1][NW]:
if each `x k` is a global minimizer of `Q(·; μ k)` and `μ k → ∞`, then every cluster point `x⋆`
of `x` is a global minimizer of `f` on the feasible set (in particular feasible). NW treat
equality constraints; here inequality constraints enter through `[c i]⁻` as in (17.7), `μ k` need
not increase, and `f` and the `c i` need only be continuous at `x⋆`. NW's proof starts from a
global solution, which their statement does not provide; here a feasible point is assumed, and
without one the conclusion fails
(`ConvexAnalysis.isMinOn_quadraticPenalty_zero_and_feasibleSet_eq_empty`). -/
theorem isMinOn_of_mapClusterPt_quadraticPenalty {μ : ℕ → ℝ}
    {x : ℕ → H} {xstar : H} (hne : (feasibleSet E c).Nonempty)
    (hmin : ∀ k, IsMinOn (quadraticPenalty E f c (μ k)) univ (x k)) (hμ : Tendsto μ atTop atTop)
    (hx : MapClusterPt xstar atTop x) (hf : ContinuousAt f xstar)
    (hc : ∀ i, ContinuousAt (c i) xstar) :
    xstar ∈ feasibleSet E c ∧ IsMinOn f (feasibleSet E c) xstar := by
  have : (atTop ⊓ comap x (𝓝 xstar)).NeBot := MapClusterPt.neBot_inf_comap hx
  refine isMinOn_of_tendsto_quadraticPenalty (l := atTop ⊓ comap x (𝓝 xstar)) (μ := μ)
    (ε := fun _ ↦ 0) hne tendsto_const_nhds (.of_forall fun k y hy ↦ ?_)
    (hμ.mono_left inf_le_left) (tendsto_comap.mono_left inf_le_right) hf hc
  have := isMinOn_iff.1 (hmin k) y (mem_univ y)
  rw [add_zero]
  rwa [quadraticPenalty_eq_of_mem_feasibleSet hy] at this

/-- **A counterexample to [NW, Theorem 17.1][NW] without a feasible point**: for `min 0` subject to
`x² + 1 = 0` on `ℝ`, `0` minimizes `Q(·; μ) = (μ / 2) (x² + 1)²` for every `μ ≥ 0`, so it is the
limit of global minimizers with `μ k → ∞`, but the feasible set is empty. -/
theorem isMinOn_quadraticPenalty_zero_and_feasibleSet_eq_empty :
    (∀ μ : ℝ, 0 ≤ μ → IsMinOn (quadraticPenalty (univ : Set Unit) (fun _ : ℝ ↦ 0)
      (fun _ x ↦ x ^ 2 + 1) μ) univ 0) ∧
      feasibleSet (univ : Set Unit) (fun _ (x : ℝ) ↦ x ^ 2 + 1) = ∅ := by
  refine ⟨fun μ hμ ↦ isMinOn_iff.2 fun y _ ↦ ?_, ?_⟩
  · simp only [quadraticPenalty, constraintViolation_of_mem (mem_univ _), Finset.univ_unique,
      Finset.sum_singleton]
    have : (0 : ℝ) ^ 2 + 1 ≤ y ^ 2 + 1 := by nlinarith [sq_nonneg y]
    have : ((0 : ℝ) ^ 2 + 1) ^ 2 ≤ (y ^ 2 + 1) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    have : 0 ≤ μ / 2 := by linarith
    nlinarith
  · refine eq_empty_of_forall_notMem fun y hy ↦ ?_
    have := hy.1 () (mem_univ _)
    nlinarith [sq_nonneg y]

end QuadraticPenalty

section Multipliers

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Type*} [Fintype ι]

/-- **Convergence of multiplier estimates** under linear independence: if
`u k - ∑ i, ν k i • a k i → 0` with `u k → u⋆`, `a k i → a⋆ i` for `i ∈ S`, linearly independent
`a⋆ i` (`i ∈ S`) and `ν k i = 0` eventually for `i ∉ S`, then the coefficients converge,
`ν k → λ` with `u⋆ = ∑ i, λ i • a⋆ i` and `λ i = 0` for `i ∉ S`. This is the argument of the proof
of [NW, Theorem 17.2][NW], without the inverse of `A Aᵀ`: the coefficients are bounded since the
injective map `w ↦ ∑ w i • a⋆ i` is antilipschitz, and its range is closed. -/
theorem exists_tendsto_of_tendsto_sub_sum_smul {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → H} {ustar : H} {a : α → ι → H} {astar : ι → H} {ν : α → ι → ℝ} {S : Set ι}
    (hu : Tendsto u l (𝓝 ustar)) (ha : ∀ i ∈ S, Tendsto (fun k ↦ a k i) l (𝓝 (astar i)))
    (hLI : LinearIndependent ℝ fun i : S ↦ astar i) (hS : ∀ i ∉ S, ∀ᶠ k in l, ν k i = 0)
    (hres : Tendsto (fun k ↦ u k - ∑ i, ν k i • a k i) l (𝓝 0)) :
    ∃ lam : ι → ℝ, Tendsto ν l (𝓝 lam) ∧ ustar = ∑ i, lam i • astar i ∧ ∀ i ∉ S, lam i = 0 := by
  classical
  set T : (S → ℝ) →ₗ[ℝ] H := Fintype.linearCombination ℝ fun i : S ↦ astar i
  have hT : ∀ w, T w = ∑ i : S, w i • astar i := fun w ↦ Fintype.linearCombination_apply _ _ _
  obtain ⟨K, hK, hKT⟩ :=
    T.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hLI.fintypeLinearCombination_injective)
  have hKw : ∀ w, ‖w‖ ≤ K * ‖T w‖ := fun w ↦ by simpa using hKT.le_mul_dist w 0
  set w : α → S → ℝ := fun k i ↦ ν k i
  set δ : α → ℝ := fun k ↦ ∑ i : S, ‖a k i - astar i‖
  have hδ : Tendsto δ l (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset S) fun i _ ↦
      ((ha i i.2).sub_const (astar i)).norm
    simpa [δ] using this
  have hδ0 : ∀ k, 0 ≤ δ k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hpert : ∀ k (v : S → ℝ), ‖∑ i : S, v i • a k i - T v‖ ≤ ‖v‖ * δ k := by
    intro k v
    rw [hT, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (norm_nonneg _)
  -- off `S`, the coefficients vanish eventually, so the sum runs over `S`
  have hoff : ∀ᶠ k in l, ∀ i ∉ S, ν k i = 0 := eventually_all.2 fun i ↦ by
    by_cases hi : i ∈ S
    · exact .of_forall fun _ h ↦ absurd hi h
    · exact (hS i hi).mono fun _ h _ ↦ h
  have hsum : ∀ᶠ k in l, ∑ i, ν k i • a k i = ∑ i : S, w k i • a k i := by
    filter_upwards [hoff] with k hk
    have h0 : ∑ i : {i // i ∉ S}, ν k i • a k i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hk i i.2, zero_smul]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ S) (fun i ↦ ν k i • a k i), h0, add_zero]
  have hb : Tendsto (fun k ↦ ∑ i : S, w k i • a k i) l (𝓝 ustar) := by
    have := hu.sub hres
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hsum] with k hk
    rw [hk, sub_sub_cancel]
  -- the coefficients are bounded
  obtain ⟨M, hM⟩ : ∃ M, ∀ᶠ k in l, ‖w k‖ ≤ M := by
    refine ⟨2 * K * (‖ustar‖ + 1), ?_⟩
    have hK' : (0 : ℝ) < K := hK
    filter_upwards [hδ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * K) by positivity)),
      hb.norm.eventually (gt_mem_nhds (lt_add_one ‖ustar‖))] with k hk1 hk2
    have h1 := hKw (w k)
    have h3 : ‖T (w k)‖ ≤ ‖∑ i : S, w k i • a k i‖ + ‖w k‖ * δ k := by
      have := norm_sub_le (∑ i : S, w k i • a k i) (∑ i : S, w k i • a k i - T (w k))
      rw [sub_sub_cancel] at this
      linarith [hpert k (w k)]
    have h4 : K * δ k ≤ 1 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hk1
      linarith
    have h5 : 0 ≤ ‖w k‖ := norm_nonneg _
    nlinarith
  -- `T (w k) → u⋆`
  have hTw : Tendsto (fun k ↦ T (w k)) l (𝓝 ustar) := by
    have h0 : Tendsto (fun k ↦ M * δ k) l (𝓝 0) := by simpa using hδ.const_mul M
    have : Tendsto (fun k ↦ T (w k) - ∑ i : S, w k i • a k i) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [hM] with k hk
      rw [norm_sub_rev]
      exact (hpert k (w k)).trans (mul_le_mul_of_nonneg_right hk (hδ0 k))
    simpa using this.add hb
  -- `u⋆` lies in the closed range of `T`
  obtain ⟨wstar, hwstar⟩ : ustar ∈ LinearMap.range T :=
    (LinearMap.range T).isClosed_of_finiteDimensional.mem_of_tendsto hTw
      (.of_forall fun k ↦ LinearMap.mem_range_self T (w k))
  have hw : Tendsto w l (𝓝 wstar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have : Tendsto (fun k ↦ (K : ℝ) * ‖T (w k) - ustar‖) l (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hTw).const_mul (K : ℝ))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) this
    have := hKw (w k - wstar)
    rwa [map_sub, hwstar] at this
  set lam : ι → ℝ := fun i ↦ if h : i ∈ S then wstar ⟨i, h⟩ else 0
  refine ⟨lam, tendsto_pi_nhds.2 fun i ↦ ?_, ?_, fun i hi ↦ by simp [lam, hi]⟩
  · by_cases hi : i ∈ S
    · simpa [lam, hi, w] using tendsto_pi_nhds.1 hw ⟨i, hi⟩
    · simp only [lam, hi, dite_false]
      exact tendsto_const_nhds.congr' ((hS i hi).mono fun _ h ↦ h.symm)
  · have h0 : ∑ i : {i // i ∉ S}, lam i • astar i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [lam, i.2]
    rw [← hwstar, hT, ← Fintype.sum_subtype_add_sum_subtype (· ∈ S) (fun i ↦ lam i • astar i),
      h0, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [lam, i.2]

end Multipliers

section QuadraticPenaltyMultipliers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Fintype ι] {E : Set ι} {c : ι → H → ℝ} {f : H → ℝ} {α : Type*} {l : Filter α} {μ : α → ℝ}
  {x : α → H} {xstar : H}

/-- The gradient of the squared violations, `∇ (∑ i, v i²) = 2 ∑ i, v i ∇c i`. -/
theorem gradient_sum_constraintViolation_sq {y : H} (hc : ∀ i, DifferentiableAt ℝ (c i) y) :
    gradient (fun z ↦ ∑ i, constraintViolation E c i z ^ 2) y =
      (2 : ℝ) • ∑ i, constraintViolation E c i y • gradient (c i) y := by
  have h := (hasGradientAt_quadraticPenalty (E := E) (f := fun _ ↦ 0) (μ := 2)
    (differentiableAt_const 0) hc).gradient
  have hfun : quadraticPenalty E (fun _ : H ↦ (0 : ℝ)) c 2 =
      fun z ↦ ∑ i, constraintViolation E c i z ^ 2 := by
    funext z
    simp [quadraticPenalty]
  rw [hfun] at h
  rw [h]
  simp

/-- **Limit points of the quadratic penalty method are stationary for the infeasibility**
[NW, Theorem 17.2][NW], first part: if `∇Q(x a; μ a) → 0` (NW: `‖∇Q(x k; μ k)‖ ≤ τ k → 0`),
`μ a → ∞` and `x a → x⋆`, then `x⋆` is a stationary point of `∑ i, v i²`, the squared violation
(`‖c‖²` for equality constraints); `f` and the `c i` are differentiable near `x⋆` with gradients
continuous at `x⋆`. By `ConvexAnalysis.gradient_sum_constraintViolation_sq` the conclusion is
`∑ i, v i (x⋆) ∇c i (x⋆) = 0` [NW, (17.14)][NW]. -/
theorem gradient_sum_constraintViolation_sq_eq_zero_of_tendsto [l.NeBot]
    (hμ : Tendsto μ l atTop) (hx : Tendsto x l (𝓝 xstar))
    (hfd : ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ f y)
    (hcd : ∀ i, ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ (c i) y)
    (hfc : ContinuousAt (gradient f) xstar) (hcc : ∀ i, ContinuousAt (gradient (c i)) xstar)
    (hQ : Tendsto (fun a ↦ gradient (quadraticPenalty E f c (μ a)) (x a)) l (𝓝 0)) :
    gradient (fun y ↦ ∑ i, constraintViolation E c i y ^ 2) xstar = 0 := by
  have hcd' : ∀ᶠ y in 𝓝 xstar, ∀ i, DifferentiableAt ℝ (c i) y := eventually_all.2 hcd
  rw [gradient_sum_constraintViolation_sq hcd'.self_of_nhds]
  set s : H → H := fun y ↦ ∑ i, constraintViolation E c i y • gradient (c i) y
  have hs : Tendsto (fun a ↦ s (x a)) l (𝓝 (s xstar)) := by
    refine tendsto_finsetSum _ fun i _ ↦ Tendsto.smul ?_ ((hcc i).tendsto.comp hx)
    exact (ContinuousAt.constraintViolation (E := E)
      (hcd i).self_of_nhds.continuousAt).tendsto.comp hx
  have heq : ∀ᶠ a in l, s (x a) =
      (μ a)⁻¹ • (gradient (quadraticPenalty E f c (μ a)) (x a) - gradient f (x a)) := by
    filter_upwards [hx.eventually hfd, hx.eventually hcd', hμ.eventually_gt_atTop 0]
      with a h1 h2 h3
    rw [gradient_quadraticPenalty h1 h2, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h3.ne',
      one_smul]
  have h0 : Tendsto (fun a ↦ (μ a)⁻¹ • (gradient (quadraticPenalty E f c (μ a)) (x a) -
      gradient f (x a))) l (𝓝 ((0 : ℝ) • (0 - gradient f xstar))) :=
    (tendsto_inv_atTop_zero.comp hμ).smul (hQ.sub (hfc.tendsto.comp hx))
  rw [zero_smul] at h0
  show (2 : ℝ) • s xstar = 0
  rw [tendsto_nhds_unique hs (h0.congr' (heq.mono fun _ h ↦ h.symm)), smul_zero]

/-- **KKT points as limits of the quadratic penalty method** [NW, Theorem 17.2][NW], second part,
with inequality constraints: if `∇Q(x a; μ a) → 0`, `μ a → ∞` and `x a → x⋆` with `x⋆` feasible
and LICQ at `x⋆`, then the multiplier estimates `-μ a v i (x a)` converge to a KKT multiplier `λ`
at `x⋆` [NW, (17.10)][NW] (`-μ a c i (x a)` for equality constraints, `μ a [c i (x a)]⁻` for
inequality constraints). Here `f` and the `c i` are differentiable near `x⋆` with gradients
continuous at `x⋆`. NW treat equality constraints. -/
theorem exists_isKKTPoint_of_tendsto_quadraticPenalty [l.NeBot]
    (hμ : Tendsto μ l atTop) (hx : Tendsto x l (𝓝 xstar))
    (hfd : ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ f y)
    (hcd : ∀ i, ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ (c i) y)
    (hfc : ContinuousAt (gradient f) xstar) (hcc : ∀ i, ContinuousAt (gradient (c i)) xstar)
    (hQ : Tendsto (fun a ↦ gradient (quadraticPenalty E f c (μ a)) (x a)) l (𝓝 0))
    (hfeas : xstar ∈ feasibleSet E c) (hL : LICQAt E c xstar) :
    ∃ lam, IsKKTPoint E f c xstar lam ∧
      Tendsto (fun a i ↦ -(μ a * constraintViolation E c i (x a))) l (𝓝 lam) := by
  have hcd' : ∀ᶠ y in 𝓝 xstar, ∀ i, DifferentiableAt ℝ (c i) y := eventually_all.2 hcd
  have hcont : ∀ i ∉ activeSet E c xstar, ContinuousAt (c i) xstar := fun i _ ↦
    (hcd i).self_of_nhds.continuousAt
  have hpos := eventually_forall_pos_of_notMem_activeSet hfeas hcont hx
  obtain ⟨lam, hlam, hsum, hzero⟩ := exists_tendsto_of_tendsto_sub_sum_smul
    (ν := fun a i ↦ -(μ a * constraintViolation E c i (x a))) (S := activeSet E c xstar)
    (hfc.tendsto.comp hx) (fun i _ ↦ (hcc i).tendsto.comp hx) hL
    (fun i hi ↦ hpos.mono fun a ha ↦ by
      rw [constraintViolation_eq_zero_of_pos (fun h ↦ hi (Or.inl h)) (ha i hi), mul_zero,
        neg_zero])
    (hQ.congr' (by
      filter_upwards [hx.eventually hfd, hx.eventually hcd'] with a h1 h2
      rw [gradient_quadraticPenalty h1 h2, Finset.smul_sum]
      simp [neg_smul, smul_smul]))
  refine ⟨lam, ⟨hfeas, hsum, fun i hi ↦ ?_, fun i ↦ ?_⟩, hlam⟩
  · refine ge_of_tendsto (tendsto_pi_nhds.1 hlam i) ?_
    filter_upwards [hμ.eventually_ge_atTop 0] with a ha
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos ha (constraintViolation_nonpos hi))
  · by_cases hi : i ∈ activeSet E c xstar
    · rw [(mem_activeSet_iff_of_mem_feasibleSet hfeas).1 hi, mul_zero]
    · rw [hzero i hi, zero_mul]

/-- **KKT points as limits of the quadratic penalty method for equality constraints**
[NW, Theorem 17.2][NW]: for `E = univ`, if `∇Q(x a; μ a) → 0`, `μ a → ∞`, `x a → x⋆` and the
gradients `∇c i (x⋆)` are linearly independent, then `x⋆` is feasible and the estimates
`-μ a c i (x a)` converge to a KKT multiplier [NW, (17.10)][NW]. -/
theorem exists_isKKTPoint_of_tendsto_quadraticPenalty_univ [l.NeBot]
    (hμ : Tendsto μ l atTop) (hx : Tendsto x l (𝓝 xstar))
    (hfd : ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ f y)
    (hcd : ∀ i, ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ (c i) y)
    (hfc : ContinuousAt (gradient f) xstar) (hcc : ∀ i, ContinuousAt (gradient (c i)) xstar)
    (hQ : Tendsto (fun a ↦ gradient (quadraticPenalty univ f c (μ a)) (x a)) l (𝓝 0))
    (hLI : LinearIndependent ℝ fun i ↦ gradient (c i) xstar) :
    xstar ∈ feasibleSet univ c ∧ ∃ lam, IsKKTPoint univ f c xstar lam ∧
      Tendsto (fun a i ↦ -(μ a * c i (x a))) l (𝓝 lam) := by
  have h0 := gradient_sum_constraintViolation_sq_eq_zero_of_tendsto hμ hx hfd hcd hfc hcc hQ
  rw [gradient_sum_constraintViolation_sq fun i ↦ (hcd i).self_of_nhds, smul_eq_zero] at h0
  have h1 : ∑ i, c i xstar • gradient (c i) xstar = 0 := by
    simpa [constraintViolation_of_mem (mem_univ _)] using h0.resolve_left two_ne_zero
  have hfeas : xstar ∈ feasibleSet univ c :=
    ⟨fun i _ ↦ Fintype.linearIndependent_iff.1 hLI _ h1 i, fun i hi ↦ absurd (mem_univ i) hi⟩
  have hL : LICQAt univ c xstar := hLI.comp _ Subtype.val_injective
  obtain ⟨lam, hKKT, hlam⟩ :=
    exists_isKKTPoint_of_tendsto_quadraticPenalty hμ hx hfd hcd hfc hcc hQ hfeas hL
  exact ⟨hfeas, lam, hKKT, by simpa [constraintViolation_of_mem (mem_univ _)] using hlam⟩

end QuadraticPenaltyMultipliers

section Stationarity

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- `x` is a **directionally stationary point** of `φ` [NW, Definition 17.1][NW]: for every
direction `p` and every `ε > 0`, `φ (x + t p) ≥ φ x - ε t` for small `t > 0`, that is, the lower
one-sided directional derivatives are `≥ 0`. Where the one-sided directional derivatives `D(φ; p)`
exist, as for `ℓ₁` penalty functions of differentiable data, this is NW's condition
`D(φ; p) ≥ 0` (`ConvexAnalysis.isDirStationaryAt_iff_of_hasDerivWithinAt`). -/
def IsDirStationaryAt (φ : F → ℝ) (x : F) : Prop :=
  ∀ p : F, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), φ x - ε * t ≤ φ (x + t • p)

/-- Directional stationarity in terms of the one-sided directional derivatives `D p`, where they
exist: `D p ≥ 0` for all `p` [NW, Definition 17.1][NW]. -/
theorem isDirStationaryAt_iff_of_hasDerivWithinAt {φ : F → ℝ} {x : F} {D : F → ℝ}
    (hD : ∀ p, HasDerivWithinAt (fun t : ℝ ↦ φ (x + t • p)) (D p) (Ici 0) 0) :
    IsDirStationaryAt φ x ↔ ∀ p, 0 ≤ D p := by
  have hs : ∀ p, Tendsto (fun t : ℝ ↦ (φ (x + t • p) - φ x) / t) (𝓝[>] 0) (𝓝 (D p)) := by
    intro p
    have := hasDerivWithinAt_iff_tendsto_slope.1 (hD p)
    rw [Ici_sdiff_left] at this
    refine this.congr fun t ↦ ?_
    simp [slope_def_field]
  constructor
  · intro h p
    refine le_of_forall_sub_le fun ε hε ↦ ge_of_tendsto (hs p) ?_
    filter_upwards [h p ε hε, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    rw [le_div_iff₀ ht0]
    linarith
  · intro h p ε hε
    filter_upwards [(hs p).eventually (lt_mem_nhds (show D p - ε < D p by linarith)),
      self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    rw [lt_div_iff₀ ht0] at ht
    nlinarith [h p]

/-- A local minimizer is directionally stationary. -/
theorem IsLocalMin.isDirStationaryAt [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {φ : F → ℝ} {x : F} (h : IsLocalMin φ x) : IsDirStationaryAt φ x := by
  intro p ε hε
  have hc : Tendsto (fun t : ℝ ↦ x + t • p) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ ↦ x + t • p := continuous_const.add (continuous_id.smul
      continuous_const)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hc.eventually h, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  nlinarith

end Stationarity

section ExactPenalty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Fintype ι] {E : Set ι} {c : ι → H → ℝ} {f : H → ℝ} {x : H} {μ : ℝ}

omit [CompleteSpace H] in
/-- Difference quotients along a direction converge to the derivative. -/
theorem tendsto_div_of_differentiableAt {g : H → ℝ} (hg : DifferentiableAt ℝ g x) (p : H) :
    Tendsto (fun t : ℝ ↦ (g (x + t • p) - g x) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ g x p)) := by
  refine (hg.hasFDerivAt.hasLineDerivAt p).tendsto_slope_zero_right.congr fun t ↦ ?_
  rw [smul_eq_mul, div_eq_inv_mul]

/-- Along a linearized feasible direction `d ∈ F(x)` at a feasible `x`, every constraint violation
is `o(t)`: `|v i (x + t d)| / t → 0` as `t → 0+`. -/
theorem tendsto_abs_constraintViolation_div (hx : x ∈ feasibleSet E c) {d : H}
    (hd : d ∈ linearizedCone E c x) (hca : ∀ i ∈ activeSet E c x, DifferentiableAt ℝ (c i) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) (i : ι) :
    Tendsto (fun t : ℝ ↦ |constraintViolation E c i (x + t • d)| / t) (𝓝[>] 0) (𝓝 0) := by
  have hline : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ ↦ x + t • d := continuous_const.add (continuous_id.smul
      continuous_const)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  by_cases ha : i ∈ activeSet E c x
  · have hci : c i x = 0 := (mem_activeSet_iff_of_mem_feasibleSet hx).1 ha
    have h1 := tendsto_div_of_differentiableAt (hca i ha) d
    simp only [hci, sub_zero, ← inner_gradient_left] at h1
    by_cases hi : i ∈ E
    · have h2 := h1.abs
      rw [hd.1 i hi, abs_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [constraintViolation_of_mem hi, abs_div, abs_of_pos ht]
    · have h2 := (h1.min (tendsto_const_nhds (x := (0 : ℝ)))).abs
      rw [min_eq_right (hd.2 i hi hci), abs_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [constraintViolation_of_notMem hi, ← abs_of_pos ht, ← abs_div, abs_of_pos ht,
        ← min_div_div_right ht.le, zero_div]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_forall_pos_of_notMem_activeSet hx hcont hline] with t ht
    rw [constraintViolation_eq_zero_of_pos (fun h ↦ ha (Or.inl h)) (ht i ha), abs_zero,
      zero_div]

/-- **Stationary points of the `ℓ₁` penalty function are KKT points** [NW, Theorem 17.4][NW],
first part: if a feasible `x` is a (directionally) stationary point of `φ₁(·; μ)`, then `x` is a
KKT point. One value of `μ` suffices (NW: all `μ` above a threshold), there is no condition on
`μ`, and `f` and the active constraints need only be differentiable at `x`, the inactive ones
continuous. -/
theorem IsDirStationaryAt.exists_isKKTPoint_l1Penalty
    (hst : IsDirStationaryAt (l1Penalty E f c μ) x) (hx : x ∈ feasibleSet E c)
    (hf : DifferentiableAt ℝ f x) (hca : ∀ i ∈ activeSet E c x, DifferentiableAt ℝ (c i) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) :
    ∃ lam, IsKKTPoint E f c x lam := by
  refine exists_isKKTPoint_of_forall_linearizedCone hx fun d hd ↦ ?_
  have h1 := tendsto_div_of_differentiableAt hf d
  have h2 : Tendsto (fun t ↦ l1Infeasibility E c (x + t • d) / t) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_abs_constraintViolation_div hx hd hca hcont i
    simpa [l1Infeasibility, Finset.sum_div] using this
  have h3 := h1.add (h2.const_mul μ)
  rw [mul_zero, add_zero, ← inner_gradient_left] at h3
  refine le_of_forall_sub_le fun ε hε ↦ ge_of_tendsto h3 ?_
  filter_upwards [hst d ε hε, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [l1Penalty_eq_of_mem_feasibleSet hx, l1Penalty] at ht
  rw [mul_div_assoc', ← add_div, le_div_iff₀ ht0]
  linarith

omit [CompleteSpace H] in
/-- **Stationarity for all large `μ` gives stationarity of the infeasibility**
[NW, Theorem 17.4][NW], second part (NW, Exercise 17.8): if `x` is a stationary point of
`φ₁(·; μ)` for all `μ > μ̂`, it is a stationary point of the measure of infeasibility `h`; for
infeasible `x` this is NW's infeasible stationary point. Only `f` needs to be differentiable at
`x`; no condition on the constraints. -/
theorem isDirStationaryAt_l1Infeasibility {μhat : ℝ}
    (hst : ∀ μ > μhat, IsDirStationaryAt (l1Penalty E f c μ) x) (hf : DifferentiableAt ℝ f x) :
    IsDirStationaryAt (l1Infeasibility E c) x := by
  intro p ε hε
  set D := fderiv ℝ f x p
  set μ := max μhat 0 + (|D| + 2) / ε + 1
  have hμ0 : 0 < μ := by positivity
  have hμ1 : μhat < μ := by
    have : 0 ≤ (|D| + 2) / ε := by positivity
    linarith [le_max_left μhat 0]
  have hμ2 : |D| + 2 ≤ μ * ε := by
    have h : (|D| + 2) / ε * ε = |D| + 2 := div_mul_cancel₀ _ hε.ne'
    nlinarith [le_max_right μhat 0]
  have h1 := tendsto_div_of_differentiableAt hf p
  filter_upwards [hst μ hμ1 p 1 one_pos, h1.eventually (gt_mem_nhds (lt_add_one D)),
    self_mem_nhdsWithin] with t ht hft (ht0 : 0 < t)
  rw [div_lt_iff₀ ht0] at hft
  simp only [l1Penalty] at ht
  have hD : D ≤ |D| := le_abs_self D
  have : μ * (l1Infeasibility E c x - ε * t) ≤ μ * l1Infeasibility E c (x + t • p) := by
    nlinarith
  exact le_of_mul_le_mul_left this hμ0

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] in
/-- For multipliers with the sign of the KKT conditions, `-|λ i| |v i x| ≤ λ i c i x`. -/
theorem neg_abs_mul_abs_constraintViolation_le {l : ι → ℝ} {i : ι} (hl : i ∉ E → 0 ≤ l i) (x : H) :
    -(|l i| * |constraintViolation E c i x|) ≤ l i * c i x := by
  by_cases hi : i ∈ E
  · rw [constraintViolation_of_mem hi, ← abs_mul]
    exact neg_abs_le _
  · rw [constraintViolation_of_notMem hi]
    rcases le_total 0 (c i x) with h | h
    · rw [min_eq_right h, abs_zero, mul_zero, neg_zero]
      exact mul_nonneg (hl hi) h
    · rw [min_eq_left h, abs_of_nonpos h, abs_of_nonneg (hl hi)]
      linarith

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The `ℓ₁` penalty function dominates the Lagrangian: for multipliers with `λ i ≥ 0` for
`i ∉ E`, `L(y, λ) + ∑ i, (μ - |λ i|) |v i y| ≤ φ₁(y; μ)` for every `y`. -/
theorem nlpLagrangian_add_sum_le_l1Penalty {lam : ι → ℝ} (hlam : ∀ i ∉ E, 0 ≤ lam i) (y : H) :
    nlpLagrangian f c lam y + ∑ i, (μ - |lam i|) * |constraintViolation E c i y| ≤
      l1Penalty E f c μ y := by
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    neg_abs_mul_abs_constraintViolation_le (c := c) (hlam i) y
  simp only [Finset.sum_neg_distrib] at this
  simp only [nlpLagrangian, l1Penalty, l1Infeasibility, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  linarith

/-- **A counterexample to [NW, Theorem 17.3][NW] without a constraint qualification** (if
"first-order necessary conditions" means the KKT conditions): for `min -x²` subject to `x³ = 0` on
`ℝ`, `0` is the only feasible point, hence a strict local solution, and a KKT point with every
multiplier `λ` (`∇c 0 = 0`); but `φ₁(x; μ) = -x² + μ |x|³ < 0` for `0 < |x| < 1 / μ`, so `0` is not
a local minimizer of `φ₁(·; μ)` for any `μ`. With LICQ the statement holds:
`ConvexAnalysis.IsLocalMinOn.isLocalMin_l1Penalty`. -/
theorem isKKTPoint_neg_sq_and_not_isLocalMin_l1Penalty :
    feasibleSet (univ : Set Unit) (fun _ (x : ℝ) ↦ x ^ 3) = {0} ∧
      (∀ lam, IsKKTPoint (univ : Set Unit) (fun x : ℝ ↦ -x ^ 2) (fun _ x ↦ x ^ 3) 0 lam) ∧
      ∀ μ, ¬ IsLocalMin (l1Penalty (univ : Set Unit) (fun x : ℝ ↦ -x ^ 2) (fun _ x ↦ x ^ 3) μ)
        0 := by
  refine ⟨?_, fun lam ↦ ⟨?_, ?_, fun i hi ↦ absurd (mem_univ i) hi, fun i ↦ by simp⟩, ?_⟩
  · ext y
    simp [feasibleSet]
  · simp [feasibleSet]
  · have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).neg using 1
      simp
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) 0 0 := by
      convert hasDerivAt_pow 3 (0 : ℝ) using 1
      simp
    rw [h1.hasGradientAt.gradient, h3.hasGradientAt.gradient]
    simp
  · intro μ hmin
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hmin
    set t := min (δ / 2) (1 / (2 * (|μ| + 1)))
    have ht : 0 < t := lt_min (by positivity) (by positivity)
    have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have htμ : (|μ| + 1) * t ≤ 1 / 2 := by
      have := min_le_right (δ / 2) (1 / (2 * (|μ| + 1)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have := h (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact htδ)
    simp only [l1Penalty, l1Infeasibility, constraintViolation_of_mem (mem_univ _),
      Finset.univ_unique, Finset.sum_singleton] at this
    rw [abs_of_pos (pow_pos ht 3)] at this
    have h1 : μ * t ^ 3 ≤ |μ| * t ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self μ) (pow_pos ht 3).le
    have h2 : |μ| * t ^ 3 ≤ t ^ 2 / 2 := by
      calc |μ| * t ^ 3 = (|μ| * t) * t ^ 2 := by ring
        _ ≤ (1 / 2) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg μ]) (sq_nonneg t)
        _ = t ^ 2 / 2 := by ring
    norm_num at this
    nlinarith [pow_pos ht 2]

end ExactPenalty

section ExactPenaltySecondOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H] {ι : Type*}
  [Fintype ι] {E : Set ι} {c : ι → H → ℝ} {f : H → ℝ} {x : H} {μ : ℝ} {lam : ι → ℝ}

/-- **Exactness of the `ℓ₁` penalty function under second-order sufficient conditions**
[NW, Theorem 17.3][NW], second part, with quadratic growth: if `(x, λ)` is a KKT point at which
the second-order sufficient conditions of [NW, Theorem 12.6][NW] hold and `μ > ‖λ‖∞`, then
`φ₁(y; μ) ≥ f x + σ ‖y - x‖²` for some `σ > 0` and all `y` near `x`; in particular `x` is a strict
local minimizer of `φ₁(·; μ)` (`ConvexAnalysis.IsKKTPoint.eventually_lt_l1Penalty`). No
constraint qualification is needed (NW also assume that `x` is a strict local solution, which
follows from the second-order conditions). Smoothness as in
`ConvexAnalysis.IsKKTPoint.exists_forall_add_sq_le`, with the active constraints differentiable
at `x` and the inactive ones continuous at `x`. -/
theorem IsKKTPoint.exists_forall_add_sq_le_l1Penalty (hKKT : IsKKTPoint E f c x lam)
    (hμ : ∀ i, |lam i| < μ)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hc : ∀ i, lam i ≠ 0 → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (c i) y)
    (hc' : ∀ i, lam i ≠ 0 → DifferentiableAt ℝ (fderiv ℝ (c i)) x)
    (hca : ∀ i ∈ activeSet E c x, DifferentiableAt ℝ (c i) x)
    (hpos : ∀ w ∈ criticalCone E c x lam, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x w w) :
    ∃ σ > 0, ∀ᶠ y in 𝓝 x, f x + σ * ‖y - x‖ ^ 2 ≤ l1Penalty E f c μ y := by
  have hx := hKKT.mem_feasibleSet
  set B := fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x
  set L := nlpLagrangian f c lam
  set φ := l1Penalty E f c μ
  have hfx : DifferentiableAt ℝ f x := hf.self_of_nhds
  -- `φ₁ ≥ L + ∑ (μ - |λ i|) |v i|` and `φ₁ ≥ f`
  have hLφ : ∀ y, L y + ∑ i, (μ - |lam i|) * |constraintViolation E c i y| ≤ φ y :=
    nlpLagrangian_add_sum_le_l1Penalty hKKT.nonneg
  have hsum0 : ∀ y, 0 ≤ ∑ i, (μ - |lam i|) * |constraintViolation E c i y| := fun y ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hμ i]) (abs_nonneg _)
  have hfφ : ∀ y, f y ≤ φ y := by
    intro y
    have : 0 ≤ μ * l1Infeasibility E c y := by
      rw [l1Infeasibility, Finset.mul_sum]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have := hsum0 y
      exact mul_nonneg (by linarith [hμ i, abs_nonneg (lam i)]) (abs_nonneg _)
    simp only [φ, l1Penalty]
    linarith
  -- `σ`: the minimum of `B d d` over the unit vectors of the critical cone
  have hK : IsCompact (criticalCone E c x lam ∩ Metric.sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left isClosed_criticalCone
  have hBc : Continuous fun v ↦ B v v := B.continuous.clm_apply continuous_id
  obtain ⟨σ, hσ, hσB⟩ :
      ∃ σ > 0, ∀ d ∈ criticalCone E c x lam ∩ Metric.sphere 0 1, σ ≤ B d d := by
    rcases (criticalCone E c x lam ∩ Metric.sphere 0 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨d₀, hd₀, hmin⟩ := hK.exists_isMinOn hne hBc.continuousOn
      refine ⟨B d₀ d₀, hpos d₀ hd₀.1 ?_, fun d hd ↦ hmin hd⟩
      rintro rfl
      simp at hd₀
  refine ⟨σ / 4, by positivity, ?_⟩
  by_contra hcon
  rw [not_eventually] at hcon
  simp only [not_le] at hcon
  -- a cluster point `d` of the directions of the points that violate the growth condition
  set l := 𝓝 x ⊓ 𝓟 {y | φ y < f x + σ / 4 * ‖y - x‖ ^ 2}
  have hl : l.NeBot := frequently_iff_neBot.1 hcon
  have hlx : ∀ᶠ y in l, y ≠ x ∧ φ y < f x + σ / 4 * ‖y - x‖ ^ 2 := by
    filter_upwards [inf_le_right (a := 𝓝 x)
      (mem_principal_self {y | φ y < f x + σ / 4 * ‖y - x‖ ^ 2})] with y hy
    refine ⟨fun hxy ↦ ?_, hy⟩
    subst hxy
    have : φ y = f y := l1Penalty_eq_of_mem_feasibleSet hx
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, this, lt_self_iff_false] at hy
  set u : H → H := fun y ↦ ‖y - x‖⁻¹ • (y - x)
  have hus : map u l ≤ 𝓟 (Metric.sphere 0 1) := by
    rw [le_principal_iff, mem_map]
    filter_upwards [hlx] with y hy
    have : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy.1)
    simp [u, norm_smul, this]
  obtain ⟨d, hd1, hdc⟩ := (isCompact_sphere (0 : H) 1).exists_clusterPt hus
  set l' := l ⊓ comap u (𝓝 d)
  have hl' : l'.NeBot := MapClusterPt.neBot_inf_comap hdc
  have hu : Tendsto u l' (𝓝 d) := tendsto_comap.mono_left inf_le_right
  have hl'x : ∀ᶠ y in l', y ≠ x ∧ φ y < f x + σ / 4 * ‖y - x‖ ^ 2 := hlx.filter_mono inf_le_left
  have hyx' : Tendsto (fun y ↦ y) l' (𝓝 x) := inf_le_left.trans inf_le_left
  have hyx : Tendsto (fun y ↦ y - x) l' (𝓝 0) := by simpa using hyx'.sub_const x
  have hpos' : ∀ᶠ y in l', 0 < ‖y - x‖ := hl'x.mono fun y hy ↦ norm_pos_iff.2 (sub_ne_zero.2 hy.1)
  -- Taylor's formula for the Lagrangian along the directions
  obtain ⟨hL1, hL2⟩ := differentiableAt_fderiv_nlpLagrangian (lam := lam) hf hf' hc hc'
  have hD := hKKT.fderiv_nlpLagrangian_eq_zero hfx fun i hi ↦ (hc i hi).self_of_nhds
  have hT := tendsto_div_sq_of_differentiableAt_fderiv hL1 hL2 (l := l') (h := fun y ↦ y - x)
    (s := fun y ↦ ‖y - x‖) (w := d) hyx (hpos'.mono fun _ h ↦ h.ne') hu
  have hT' : Tendsto (fun y ↦ (L y - f x) / ‖y - x‖ ^ 2) l' (𝓝 (B d d / 2)) := by
    refine hT.congr fun y ↦ ?_
    rw [add_sub_cancel, hD, zero_apply, sub_zero, hKKT.nlpLagrangian_eq]
  -- the quotient `(L y - f x) / ‖y - x‖²` stays below `σ / 4`
  have hle : ∀ᶠ y in l', (L y - f x) / ‖y - x‖ ^ 2 ≤ σ / 4 := by
    filter_upwards [hl'x, hpos'] with y hy hy0
    rw [div_le_iff₀ (by positivity)]
    linarith [hLφ y, hsum0 y]
  -- the violations are `o(‖y - x‖)`
  have hviol : ∀ i, Tendsto (fun y ↦ |constraintViolation E c i y| / ‖y - x‖) l' (𝓝 0) := by
    intro i
    have hμi : 0 < μ - |lam i| := by linarith [hμ i]
    -- `|v i y| / ‖y - x‖ ≤ ‖y - x‖ (σ / 4 - (L y - f x) / ‖y - x‖²) / (μ - |λ i|)`
    have hbd : Tendsto (fun y ↦ ‖y - x‖ * (σ / 4 - (L y - f x) / ‖y - x‖ ^ 2) / (μ - |lam i|))
        l' (𝓝 0) := by
      simpa using ((hyx.norm.mul (tendsto_const_nhds.sub hT')).div_const (μ - |lam i|))
    refine squeeze_zero' (.of_forall fun y ↦ by positivity) ?_ hbd
    filter_upwards [hl'x, hpos'] with y hy hy0
    rw [div_le_div_iff₀ hy0 hμi]
    have h1 : (μ - |lam i|) * |constraintViolation E c i y| ≤
        ∑ j, (μ - |lam j|) * |constraintViolation E c j y| :=
      Finset.single_le_sum (f := fun j ↦ (μ - |lam j|) * |constraintViolation E c j y|)
        (fun j _ ↦ mul_nonneg (by linarith [hμ j, abs_nonneg (lam j)]) (abs_nonneg _))
        (Finset.mem_univ i)
    have h2 : ‖y - x‖ * (σ / 4 - (L y - f x) / ‖y - x‖ ^ 2) * ‖y - x‖ =
        σ / 4 * ‖y - x‖ ^ 2 - (L y - f x) := by
      field_simp
    rw [h2]
    linarith [hLφ y]
  -- the derivatives of the active constraints along `d`
  have hlim : ∀ i ∈ activeSet E c x,
      Tendsto (fun y ↦ c i y / ‖y - x‖) l' (𝓝 ⟪gradient (c i) x, d⟫_ℝ) := by
    intro i hi
    have hci : c i x = 0 := (mem_activeSet_iff_of_mem_feasibleSet hx).1 hi
    have h1 := ((hca i hi).hasFDerivAt.hasFDerivWithinAt (s := univ)).lim
      (c := fun y ↦ ‖y - x‖⁻¹) hyx (by simp) hu
    rw [inner_gradient_left]
    refine h1.congr fun y ↦ ?_
    simp [hci, div_eq_inv_mul]
  -- so `d` is a linearized feasible direction
  have hdF : d ∈ linearizedCone E c x := by
    refine ⟨fun i hi ↦ ?_, fun i hi hci ↦ ?_⟩
    · have h1 := (hlim i (Or.inl hi)).abs
      have h2 : Tendsto (fun y ↦ |c i y / ‖y - x‖|) l' (𝓝 0) := by
        refine (hviol i).congr' ?_
        filter_upwards [hpos'] with y hy
        rw [constraintViolation_of_mem hi, abs_div, abs_of_pos hy]
      exact abs_eq_zero.1 (tendsto_nhds_unique h1 h2)
    · have h1 := ((hlim i (Or.inr hci)).min (tendsto_const_nhds (x := (0 : ℝ)))).abs
      have h2 : Tendsto (fun y ↦ |min (c i y / ‖y - x‖) 0|) l' (𝓝 0) := by
        refine (hviol i).congr' ?_
        filter_upwards [hpos'] with y hy
        rw [constraintViolation_of_notMem hi, ← abs_of_pos hy, ← abs_div, abs_of_pos hy,
          ← min_div_div_right hy.le, zero_div]
      have := abs_eq_zero.1 (tendsto_nhds_unique h1 h2)
      exact min_eq_right_iff.1 this
  -- `⟪∇f x, d⟫ ≤ 0`, so `d` lies in the critical cone
  have hfd : ⟪gradient f x, d⟫_ℝ ≤ 0 := by
    have h1 := (hfx.hasFDerivAt.hasFDerivWithinAt (s := univ)).lim (c := fun y ↦ ‖y - x‖⁻¹)
      hyx (by simp) hu
    have h2 : Tendsto (fun y ↦ σ / 4 * ‖y - x‖) l' (𝓝 0) := by
      simpa using hyx.norm.const_mul (σ / 4)
    rw [inner_gradient_left]
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hl'x, hpos'] with y hy hy0
    rw [add_sub_cancel, smul_eq_mul, inv_mul_le_iff₀ hy0]
    nlinarith [hfφ y]
  have hdC : d ∈ criticalCone E c x lam :=
    hKKT.mem_criticalCone_iff.2 ⟨hdF, le_antisymm hfd (hKKT.inner_gradient_nonneg hdF)⟩
  have hσd := hσB d ⟨hdC, hd1⟩
  have := le_of_tendsto hT' hle
  linarith

/-- **Exactness of the `ℓ₁` penalty function** [NW, Theorem 17.3][NW], second part: under the
hypotheses of `ConvexAnalysis.IsKKTPoint.exists_forall_add_sq_le_l1Penalty`, `x` is a strict local
minimizer of `φ₁(·; μ)` for every `μ > ‖λ‖∞`. -/
theorem IsKKTPoint.eventually_lt_l1Penalty (hKKT : IsKKTPoint E f c x lam)
    (hμ : ∀ i, |lam i| < μ)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hc : ∀ i, lam i ≠ 0 → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (c i) y)
    (hc' : ∀ i, lam i ≠ 0 → DifferentiableAt ℝ (fderiv ℝ (c i)) x)
    (hca : ∀ i ∈ activeSet E c x, DifferentiableAt ℝ (c i) x)
    (hpos : ∀ w ∈ criticalCone E c x lam, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x w w) :
    ∀ᶠ y in 𝓝[≠] x, l1Penalty E f c μ x < l1Penalty E f c μ y := by
  obtain ⟨σ, hσ, h⟩ :=
    hKKT.exists_forall_add_sq_le_l1Penalty hμ hf hf' hc hc' hca hpos
  rw [l1Penalty_eq_of_mem_feasibleSet hKKT.mem_feasibleSet]
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hy'
  have : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy')
  nlinarith [mul_pos hσ (pow_pos this 2)]

end ExactPenaltySecondOrder

section MetricRegularity

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- **Metric regularity** (the Lyusternik–Graves theorem) for a map `G` that is strictly
differentiable at `x` with a surjective derivative onto a finite-dimensional space: there is
`K ≥ 0` such that for `(y, z)` near `(x, G x)` some `p` solves `G p = z` with
`‖p - y‖ ≤ K ‖z - G y‖`. It follows, like
`ConvexAnalysis.exists_hasDerivAt_eq_of_hasStrictFDerivAt`, from the inverse function theorem for
`y ↦ (G y, P y)` with a projection `P` onto `ker G'`, and the Lipschitz continuity of the local
inverse near `(G x, P x)`. Mathlib has Graves' theorem
(`ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse`), from which the estimate also
follows in Banach spaces, and the open mapping form `HasStrictFDerivAt.map_nhds_eq_of_surj`, but
not this estimate uniform in the base point `y`. -/
theorem HasStrictFDerivAt.exists_eventually_norm_sub_le {G : X → Y} {G' : X →L[ℝ] Y} {x : X}
    (hG : HasStrictFDerivAt G G' x) (hG' : G'.range = ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ q : X × Y in 𝓝 (x, G x), ∃ p, G p = q.2 ∧ ‖p - q.1‖ ≤ K * ‖q.2 - G q.1‖ := by
  have := FiniteDimensional.completeSpace ℝ Y
  obtain ⟨P, hP⟩ := G'.ker_closedComplemented_of_finiteDimensional_range
  set e := G'.equivProdOfSurjectiveOfIsCompl P hG' (LinearMap.range_eq_of_proj hP)
    (LinearMap.isCompl_of_proj hP)
  set Φ : X → Y × G'.ker := fun z ↦ (G z, P z)
  have hΦ : HasStrictFDerivAt Φ (e : X →L[ℝ] Y × G'.ker) x := hG.prodMk P.hasStrictFDerivAt
  set ψ := hΦ.localInverse Φ e x
  obtain ⟨K, U, hU, hlip⟩ := hΦ.to_localInverse.exists_lipschitzOnWith
  refine ⟨K, K.2, ?_⟩
  have h1 : Tendsto (fun q : X × Y ↦ ((q.2, P q.1) : Y × G'.ker)) (𝓝 (x, G x)) (𝓝 (Φ x)) := by
    have : Continuous fun q : X × Y ↦ ((q.2, P q.1) : Y × G'.ker) :=
      continuous_snd.prodMk (P.continuous.comp continuous_fst)
    simpa [Φ] using this.tendsto (x, G x)
  have h2 : Tendsto (fun q : X × Y ↦ q.1) (𝓝 (x, G x)) (𝓝 x) := continuous_fst.tendsto _
  have h3 : Tendsto (fun q : X × Y ↦ Φ q.1) (𝓝 (x, G x)) (𝓝 (Φ x)) :=
    hΦ.continuousAt.tendsto.comp h2
  filter_upwards [h1.eventually hΦ.eventually_right_inverse, h1.eventually hU,
    h2.eventually hΦ.eventually_left_inverse, h3.eventually hU] with q hr hq hl hq'
  refine ⟨ψ (q.2, P q.1), congrArg Prod.fst hr, ?_⟩
  have := hlip.dist_le_mul _ hq _ hq'
  rw [hl, dist_eq_norm, dist_eq_norm] at this
  refine this.trans (le_of_eq ?_)
  simp [Φ, Prod.norm_def]

end MetricRegularity

section ExactPenaltyFirstOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Fintype ι] {E : Set ι} {c : ι → H → ℝ} {f : H → ℝ} {x : H} {μ : ℝ} {lam : ι → ℝ}

open Classical in
/-- Under LICQ the active constraints are **metrically regular** at `x`: there is `K ≥ 0` such
that for `(y, z)` near `(x, (c i x)_{i ∈ A(x)})` some `p` has `c i p = z i` for all active `i` and
`‖p - y‖ ≤ K ‖z - (c i y)_{i ∈ A(x)}‖`. -/
theorem LICQAt.exists_eventually_norm_sub_le (hL : LICQAt E c x)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ q : H × (activeSet E c x → ℝ) in 𝓝 (x, fun i ↦ c i x),
      ∃ p, (fun i : activeSet E c x ↦ c i p) = q.2 ∧
        ‖p - q.1‖ ≤ K * ‖q.2 - fun i : activeSet E c x ↦ c i q.1‖ := by
  set G' : H →L[ℝ] activeSet E c x → ℝ :=
    ContinuousLinearMap.pi fun i : activeSet E c x ↦ fderiv ℝ (c i) x
  have hG : HasStrictFDerivAt (fun y (i : activeSet E c x) ↦ c i y) G' x :=
    hasStrictFDerivAt_pi.2 fun i ↦ hc i i.2
  have hG' : G'.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun t ↦ ?_
    obtain ⟨y, hy⟩ := exists_inner_eq_of_linearIndependent hL t
    exact ⟨y, funext fun i ↦ by simp [G', ← inner_gradient_left, hy]⟩
  exact HasStrictFDerivAt.exists_eventually_norm_sub_le hG hG'

/-- The key estimate behind the exactness of the `ℓ₁` penalty function under LICQ: at a KKT point
`x` with LICQ and `μ > ‖λ‖∞`, every `y` near `x` has a feasible `p` in a given neighborhood `U`
of `x` (with `p = y` if `y` is feasible) such that `f p + κ h(y) ≤ φ₁(y; μ)` for some `κ > 0`.
The point `p` comes from the metric regularity of the active constraints
(`ConvexAnalysis.HasStrictFDerivAt.exists_eventually_norm_sub_le`). -/
theorem IsKKTPoint.exists_eventually_add_le_l1Penalty (hKKT : IsKKTPoint E f c x lam)
    (hL : LICQAt E c x) (hμ : ∀ i, |lam i| < μ) (hf : HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) {U : Set H} (hU : U ∈ 𝓝 x) :
    ∃ κ > 0, ∀ᶠ y in 𝓝 x, ∃ p ∈ feasibleSet E c ∩ U, (y ∈ feasibleSet E c → p = y) ∧
      f p + κ * l1Infeasibility E c y ≤ l1Penalty E f c μ y := by
  classical
  have hx := hKKT.mem_feasibleSet
  set A := activeSet E c x
  -- `κ₀ = min (μ - |λ i|) > 0`
  obtain ⟨κ₀, hκ₀, hκ₀μ⟩ : ∃ κ₀ > 0, ∀ i, κ₀ ≤ μ - |lam i| := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image (fun i ↦ μ - |lam i|) Finset.univ_nonempty
    exact ⟨μ - |lam j|, by linarith [hμ j], fun i ↦ hj i (Finset.mem_univ i)⟩
  -- metric regularity of the active constraints
  obtain ⟨K, hK0, hK⟩ := hL.exists_eventually_norm_sub_le hc
  set G : H → A → ℝ := fun y i ↦ c i y
  set M := 1 + ∑ i, |lam i|
  have hM : 0 < M := by positivity
  set ε := κ₀ / (2 * M * (K + 1))
  have hε : 0 < ε := by positivity
  -- strict differentiability estimates on a ball
  have hcc : ∀ i, ContinuousAt (c i) x := fun i ↦ by
    by_cases hi : i ∈ A
    · exact (hc i hi).continuousAt
    · exact hcont i hi
  obtain ⟨δf, hδf, hfδ⟩ := Metric.eventually_nhds_iff.1 (hf.isLittleO.def hε)
  have hcδ : ∀ i ∈ A, ∃ δ > 0, ∀ {q : H × H}, dist q (x, x) < δ →
      ‖c i q.1 - c i q.2 - fderiv ℝ (c i) x (q.1 - q.2)‖ ≤ ε * ‖q.1 - q.2‖ := fun i hi ↦
    Metric.eventually_nhds_iff.1 ((hc i hi).isLittleO.def hε)
  -- a ball on which all estimates hold, the inactive constraints are positive, inside `U`
  have hball : ∀ᶠ z in 𝓝 x, z ∈ U ∧ (∀ i ∉ A, 0 < c i z) ∧ dist z x < δf ∧
      ∀ i (hi : i ∈ A), dist z x < (hcδ i hi).choose := by
    refine Filter.Eventually.and hU ((eventually_forall_pos_of_notMem_activeSet hx hcont
      tendsto_id).and
      (Filter.Eventually.and (Metric.ball_mem_nhds x hδf) (eventually_all.2 fun i ↦ ?_)))
    by_cases hi : i ∈ A
    · filter_upwards [Metric.ball_mem_nhds x (hcδ i hi).choose_spec.1] with z hz _
      exact hz
    · exact .of_forall fun _ h ↦ absurd h hi
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hball
  -- the violations tend to `0`
  have hh : Tendsto (l1Infeasibility E c) (𝓝 x) (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
      (ContinuousAt.constraintViolation (E := E) (hcc i)).tendsto.abs
    simp only [mem_feasibleSet_iff_forall_constraintViolation_eq_zero.1 hx, abs_zero,
      Finset.sum_const_zero] at this
    exact this
  have hq : Tendsto (fun y ↦ (y, G y - fun i : A ↦ constraintViolation E c i y)) (𝓝 x)
      (𝓝 (x, G x)) := by
    refine tendsto_id.prodMk_nhds ?_
    have h1 : Tendsto G (𝓝 x) (𝓝 (G x)) := tendsto_pi_nhds.2 fun i ↦ (hcc i).tendsto
    have h2 : Tendsto (fun y (i : A) ↦ constraintViolation E c i y) (𝓝 x) (𝓝 0) :=
      tendsto_pi_nhds.2 fun i ↦ by
        simpa [(mem_feasibleSet_iff_forall_constraintViolation_eq_zero.1 hx)] using
          (ContinuousAt.constraintViolation (E := E) (hcc i)).tendsto
    simpa using h1.sub h2
  have hsmall : Tendsto (fun y ↦ ‖y - x‖ + K * l1Infeasibility E c y) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id.sub_const x).norm.add (hh.const_mul K)
  refine ⟨κ₀ / 2, by positivity, ?_⟩
  filter_upwards [hq.eventually hK, hsmall.eventually (gt_mem_nhds hδ),
    Metric.ball_mem_nhds x hδ] with y hpy hys hyb
  rw [Metric.mem_ball] at hyb
  -- a feasible `y` is its own `p`
  by_cases hyF : y ∈ feasibleSet E c
  · refine ⟨y, ⟨hyF, (hδb hyb).1⟩, fun _ ↦ rfl, ?_⟩
    rw [l1Infeasibility_eq_zero_iff.2 hyF, l1Penalty_eq_of_mem_feasibleSet hyF, mul_zero,
      add_zero]
  obtain ⟨p, hpG, hpy'⟩ := hpy
  have hGp : ∀ i ∈ A, c i p = c i y - constraintViolation E c i y := fun i hi ↦
    congrFun hpG ⟨i, hi⟩
  -- `‖p - y‖ ≤ K h(y)`
  have hnorm : ‖(fun i : A ↦ constraintViolation E c i y)‖ ≤ l1Infeasibility E c y := by
    refine (pi_norm_le_iff_of_nonneg l1Infeasibility_nonneg).2 fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j ↦ |constraintViolation E c j y|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i : ι))
  have hpy : ‖p - y‖ ≤ K * l1Infeasibility E c y := by
    refine hpy'.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    have : (G y - fun i : A ↦ constraintViolation E c i y) - (fun i : A ↦ c i y) =
        -fun i : A ↦ constraintViolation E c i y := by
      funext i
      simp [G]
    rw [this, norm_neg]
    exact hnorm
  have hpb : dist p x < δ := by
    rw [dist_eq_norm]
    calc ‖p - x‖ ≤ ‖p - y‖ + ‖y - x‖ := norm_sub_le_norm_sub_add_norm_sub p y x
      _ < δ := by linarith
  obtain ⟨hpU, hpI, hpf, hpc⟩ := hδb hpb
  obtain ⟨-, -, hyf, hyc⟩ := hδb hyb
  -- `p` is feasible
  have hpF : p ∈ feasibleSet E c := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hGp i (Or.inl hi), constraintViolation_of_mem hi, sub_self]
    · by_cases hiA : i ∈ A
      · rw [hGp i hiA, constraintViolation_of_notMem hi]
        rcases le_total (c i y) 0 with h | h
        · rw [min_eq_left h, sub_self]
        · rw [min_eq_right h, sub_zero]
          exact h
      · exact (hpI i hiA).le
  refine ⟨p, ⟨hpF, hpU⟩, fun h ↦ absurd h hyF, ?_⟩
  -- the estimate `f y - f p ≥ ∑ λ i v i y - ε M ‖y - p‖`
  have hqd : ∀ {a b : H}, dist a x < δ → dist b x < δ → ∀ {r : ℝ},
      (∀ {z}, dist z x < δ → dist z x < r) →
      dist ((a, b) : H × H) (x, x) < r := fun ha hb r hr ↦ by
    rw [Prod.dist_eq]
    exact max_lt (hr ha) (hr hb)
  have hf1 : |f y - f p - fderiv ℝ f x (y - p)| ≤ ε * ‖y - p‖ := by
    have := hfδ (hqd hyb hpb fun {z} hz ↦ (hδb hz).2.2.1)
    simpa [Real.norm_eq_abs] using this
  have hc1 : ∀ i ∈ A, |fderiv ℝ (c i) x (y - p) - constraintViolation E c i y| ≤
      ε * ‖y - p‖ := by
    intro i hi
    have := (hcδ i hi).choose_spec.2 (hqd hyb hpb fun {z} hz ↦ (hδb hz).2.2.2 i hi)
    simp only [Real.norm_eq_abs] at this
    rw [hGp i hi, sub_sub_cancel] at this
    rw [abs_sub_comm]
    simpa [abs_sub_comm] using this
  have hgrad : fderiv ℝ f x (y - p) = ∑ i, lam i * fderiv ℝ (c i) x (y - p) := by
    rw [← inner_gradient_left, hKKT.gradient_eq, sum_inner]
    simp [real_inner_smul_left, inner_gradient_left]
  have hterm : ∀ i, -(|lam i| * |constraintViolation E c i y|) - |lam i| * (ε * ‖y - p‖) ≤
      lam i * fderiv ℝ (c i) x (y - p) := by
    intro i
    by_cases hl : lam i = 0
    · simp [hl]
    have hi : i ∈ A := hKKT.mem_activeSet hl
    have h1 := hc1 i hi
    have h2 : -(|lam i| * |constraintViolation E c i y|) ≤ lam i * constraintViolation E c i y := by
      rw [← abs_mul]
      exact neg_abs_le _
    have h3 : |lam i * fderiv ℝ (c i) x (y - p) - lam i * constraintViolation E c i y| ≤
        |lam i| * (ε * ‖y - p‖) := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h4 := neg_abs_le (lam i * fderiv ℝ (c i) x (y - p) - lam i * constraintViolation E c i y)
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_sub_distrib, ← hgrad, Finset.sum_neg_distrib, ← Finset.sum_mul] at hsum
  have hφ : l1Penalty E f c μ y - f p ≥ κ₀ * l1Infeasibility E c y - ε * M * ‖y - p‖ := by
    have h5 : κ₀ * l1Infeasibility E c y ≤
        μ * l1Infeasibility E c y - ∑ i, |lam i| * |constraintViolation E c i y| := by
      rw [l1Infeasibility, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith [hκ₀μ i, abs_nonneg (constraintViolation E c i y)]
    have h6 := neg_abs_le (f y - f p - fderiv ℝ f x (y - p))
    simp only [l1Penalty, M]
    nlinarith [norm_nonneg (y - p)]
  have hεK : ε * M * K ≤ κ₀ / 2 := by
    have : ε * M * (K + 1) = κ₀ / 2 := by
      simp only [ε]
      field_simp
    nlinarith [hε, hM]
  have h7 : ε * M * ‖y - p‖ ≤ κ₀ / 2 * l1Infeasibility E c y :=
    calc ε * M * ‖y - p‖ ≤ ε * M * (K * l1Infeasibility E c y) :=
          mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hpy) (by positivity)
      _ = ε * M * K * l1Infeasibility E c y := by ring
      _ ≤ κ₀ / 2 * l1Infeasibility E c y :=
          mul_le_mul_of_nonneg_right hεK l1Infeasibility_nonneg
  linarith

/-- **Exactness of the `ℓ₁` penalty function under LICQ** [NW, Theorem 17.3][NW], first part: if
`x` is a local solution at which LICQ holds and `λ` is its KKT multiplier, then `x` is a local
minimizer of `φ₁(·; μ)` for every `μ > ‖λ‖∞`. Here `f` and the active constraints are strictly
differentiable at `x` (implied by `C¹` near `x`) and the inactive ones continuous at `x`; NW
assume a strict local solution. Without a constraint qualification the statement fails
(`ConvexAnalysis.isKKTPoint_neg_sq_and_not_isLocalMin_l1Penalty`). -/
theorem IsLocalMinOn.isLocalMin_l1Penalty (h : IsLocalMinOn f (feasibleSet E c) x)
    (hKKT : IsKKTPoint E f c x lam) (hL : LICQAt E c x) (hμ : ∀ i, |lam i| < μ)
    (hf : HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) :
    IsLocalMin (l1Penalty E f c μ) x := by
  obtain ⟨U, hU, hUf⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  obtain ⟨κ, hκ, hev⟩ := hKKT.exists_eventually_add_le_l1Penalty hL hμ hf hc hcont hU
  filter_upwards [hev] with y hy
  obtain ⟨p, ⟨hpF, hpU⟩, -, hp⟩ := hy
  rw [l1Penalty_eq_of_mem_feasibleSet hKKT.mem_feasibleSet]
  have h1 : f x ≤ f p := hUf ⟨hpU, hpF⟩
  nlinarith [l1Infeasibility_nonneg (E := E) (c := c) (x := y)]

/-- **Exactness of the `ℓ₁` penalty function under LICQ** [NW, Theorem 17.3][NW], first part: if
`x` is a strict local solution at which LICQ holds and `λ` is its KKT multiplier, then `x` is a
strict local minimizer of `φ₁(·; μ)` for every `μ > ‖λ‖∞`. Smoothness as in
`ConvexAnalysis.IsLocalMinOn.isLocalMin_l1Penalty`. -/
theorem IsKKTPoint.eventually_lt_l1Penalty_of_licqAt
    (h : ∀ᶠ y in 𝓝[feasibleSet E c \ {x}] x, f x < f y)
    (hKKT : IsKKTPoint E f c x lam) (hL : LICQAt E c x) (hμ : ∀ i, |lam i| < μ)
    (hf : HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) :
    ∀ᶠ y in 𝓝[≠] x, l1Penalty E f c μ x < l1Penalty E f c μ y := by
  obtain ⟨U, hU, hUf⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  obtain ⟨κ, hκ, hev⟩ := hKKT.exists_eventually_add_le_l1Penalty hL hμ hf hc hcont hU
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy (hyx : y ≠ x)
  obtain ⟨p, ⟨hpF, hpU⟩, hpy, hp⟩ := hy
  rw [l1Penalty_eq_of_mem_feasibleSet hKKT.mem_feasibleSet]
  have h1 : f x ≤ f p := by
    by_cases hpx : p = x
    · rw [hpx]
    · exact (hUf ⟨hpU, hpF, hpx⟩).le
  by_cases hyF : y ∈ feasibleSet E c
  · have hpy' := hpy hyF
    subst hpy'
    rw [l1Penalty_eq_of_mem_feasibleSet hyF]
    exact hUf ⟨hpU, hpF, hyx⟩
  · have : 0 < l1Infeasibility E c y :=
      lt_of_le_of_ne l1Infeasibility_nonneg (Ne.symm fun h ↦ hyF (l1Infeasibility_eq_zero_iff.1 h))
    nlinarith

end ExactPenaltyFirstOrder

end ConvexAnalysis
