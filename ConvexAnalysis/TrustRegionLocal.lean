/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ConvergenceRates
public import ConvexAnalysis.NonlinearEquations

/-!
# Local convergence of trust-region Newton methods

The local theory of trust-region methods [NW, Section 4.4][NW]: near a minimizer `x⋆` that
satisfies the second-order sufficient conditions, a run of a trust-region method whose steps
achieve the Cauchy decrease (4.20) and are asymptotically similar to Newton steps eventually has
an inactive trust region and converges Q-superlinearly [NW, Theorem 4.9][NW]; with a Lipschitz
Hessian and Newton steps, Q-quadratically, and this holds for dogleg steps and for exact
solutions of the subproblem (the remarks after Theorem 4.9). Applied to `‖r‖² / 2`, it gives the
local quadratic convergence of the Levenberg–Marquardt method for zero residuals
[NW, Section 10.3][NW] and of the trust-region method for nonlinear equations
[NW, Theorem 11.8][NW].

## Main definitions

* `ConvexAnalysis.IsLocalTrustRegionRun`: the properties of a trust-region run that the local
  theory uses, all for large `k`. Runs of Algorithm 4.1 (`ConvexAnalysis.IsTrustRegionRun`) have
  them (`ConvexAnalysis.IsTrustRegionRun.isLocalTrustRegionRun`), and so do runs of NW's
  Algorithm 11.5 that converge to a zero of `r` with steps in the trust region
  (`ConvexAnalysis.IsEquationTrustRegionRun.isLocalTrustRegionRun`).
* `ConvexAnalysis.IsEquationTrustRegionRun`: a run of **[NW, Algorithm 11.5]**, the trust-region
  method for nonlinear equations, which shrinks the radius to `‖p k‖ / 4`.

## Main statements

* `ConvexAnalysis.IsLocalTrustRegionRun.eventually_radius_inactive`,
  `ConvexAnalysis.IsLocalTrustRegionRun.convergesQLinearly`,
  `ConvexAnalysis.IsLocalTrustRegionRun.convergesQSuperlinearly`,
  `ConvexAnalysis.IsLocalTrustRegionRun.convergesQQuadratically`: the general theorems, with
  model Hessians `B k` converging to the strict derivative `A` of the gradient at `x⋆`; with steps
  within a fixed ratio `θ < 1` of the Newton steps, the trust region becomes inactive and the
  convergence is Q-linear with every factor in `(θ, 1)`.
* `ConvexAnalysis.eventually_norm_sub_le_of_norm_apply_add_le`,
  `ConvexAnalysis.forall_eventually_norm_sub_le_of_norm_apply_add_le`: steps with the residual
  condition `‖B k p k + ∇f (x k)‖ ≤ η_k ‖∇f (x k)‖` of inexact Newton methods are within
  `O(η_k)` of the Newton steps, and satisfy (4.53) if `η_k → 0`.
* `ConvexAnalysis.IsLocalTrustRegionRun.convergesQSuperlinearly_of_hessian`:
  **[NW, Theorem 4.9]**, with the Hessian only continuous at `x⋆`.
* `ConvexAnalysis.IsLocalTrustRegionRun.convergesQQuadratically_of_hessian`: the **quadratic
  rate** when the steps are the Newton steps once these lie well inside the trust region.
* `ConvexAnalysis.IsDoglegStep.eq_of_norm_le`, `ConvexAnalysis.eq_of_isMinOn_closedBall`: dogleg
  steps and exact steps are the Newton step when it lies in the trust region (positive definite
  `B`).
* `ConvexAnalysis.IsLocalTrustRegionRun.convergesQQuadratically_of_isDoglegStep`,
  `ConvexAnalysis.IsLocalTrustRegionRun.convergesQQuadratically_of_isMinOn`: **dogleg runs and
  runs with exact steps converge quadratically**.
* The same theorems for runs of Algorithm 4.1, with the same names in the namespace
  `ConvexAnalysis.IsTrustRegionRun` (for instance
  `ConvexAnalysis.IsTrustRegionRun.convergesQSuperlinearly_of_hessian`).
* `ConvexAnalysis.hasStrictFDerivAt_adjoint_apply_of_eq_zero`: at a zero residual, the gradient
  `J† r` of `‖r‖² / 2` has the strict derivative `J† J`.
* `ConvexAnalysis.levenbergMarquardt_convergesQQuadratically`,
  `ConvexAnalysis.levenbergMarquardt_convergesQSuperlinearly`,
  `ConvexAnalysis.levenbergMarquardt_convergesQQuadratically_of_isMinOn`: **local convergence of
  the Levenberg–Marquardt method** for zero residuals and `J x⋆` of full rank: quadratic with
  steps that are the Gauss–Newton steps once these lie well inside the trust region, superlinear
  with steps close to them in the sense of (4.53), and quadratic with exact steps.
* `ConvexAnalysis.IsEquationTrustRegionRun.convergesQQuadratically_of_isMinOn`:
  **[NW, Theorem 11.8]** for runs of Algorithm 11.5, and
  `ConvexAnalysis.nonlinearEquations_convergesQQuadratically_of_isMinOn` for local runs.

## Implementation notes

The model error `|f (x k + p k) - m_k (p k)|` must be `o(‖p k‖²)` along steps `p k → 0` of
arbitrary direction; this needs the strict derivative of the gradient at `x⋆`
(`ConvexAnalysis.eventually_abs_sub_quadraticModel_le`), which a Hessian continuous at `x⋆`
provides (`hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt`). The proofs avoid Taylor's formula
with the integral remainder: with predicted reductions `≥ c ‖p k‖²` the ratios tend to `1`
(`ConvexAnalysis.IsLocalTrustRegionRun.eventually_of_abs_sub_quadraticModel_le`), so eventually
every step is taken and the radius never shrinks, while the Newton steps tend to `0`. The Newton
steps `p_kᴺ` are given implicitly, `B k p_kᴺ = -∇f (x k)`, and (4.53) reads: for every `ε > 0`,
eventually `‖p_kᴺ‖ ≤ Δ k / 2` implies `‖p k - p_kᴺ‖ ≤ ε ‖p_kᴺ‖`. Rates are stated with the
predicates of `ConvergenceRates.lean`.

The theorems are stated for `ConvexAnalysis.IsLocalTrustRegionRun`, which records only what the
proofs use: nonnegative radii, positive where `∇f (x k) ≠ 0`; acceptance iff `ρ k > η`; and, if
`ρ k ≥ 1/4`, a radius that is not reduced and is kept unless `‖p k‖ = Δ k`. The shrink rule for
`ρ k < 1/4` does not matter, so the theorems hold for Algorithm 4.1 (`Δ k / 4`) and for
Algorithm 11.5 (`‖p k‖ / 4`) alike. For Algorithm 11.5 the radii can reach `0` (with `p k = 0`);
then the run stops at `x k`, so a run converging to a zero of `r` has positive radii where the
gradient is nonzero. The general theorems assume model Hessians `B k → A`. This covers Newton
and Gauss–Newton models, but not quasi-Newton models such as SR1 in general, whose matrices
need not converge to the Hessian; such methods need a separate argument. The ratio lemmas are
stated for `ConvexAnalysis.quadraticModel` and `ConvexAnalysis.reductionRatio`; methods with
other models (for instance NW's Section 4.5 scaling) need their own instance.

Hypotheses of NW that are not needed: for the superlinear rate, the Lipschitz continuity of the
Hessian (continuity at `x⋆` suffices, and the model Hessians need only converge to `∇²f (x⋆)`);
for the quadratic rate, Lipschitz continuity at `x⋆` (`‖H y - H x⋆‖ ≤ L ‖y - x⋆‖`) instead of
on a neighbourhood; the steps in the trust region (`‖p k‖ ≤ γ Δ k`, (4.25), suffices); NW's
`η ∈ [0, 1/4)` (any `η < 1` works); `‖B k‖` in (4.20) (any `β > 0`); symmetric `B k` (in the
general theorems); and `ℝⁿ` (real Hilbert spaces). For the quadratic rate NW assume `p k = p_kᴺ`
for all large `k`; here it suffices that `p k = p_kᴺ` whenever `‖p_kᴺ‖ ≤ Δ k / 2`, which holds
eventually. Where `∇f (x k) = 0` the step is `0`, Lean's ratio is `0 / 0 = 0` and the radius
shrinks; NW's algorithm stops there, so the radius is kept only while `∇f (x k) ≠ 0`.

Two slips in NW's proof of Theorem 4.9 (p. 94), neither affecting the result: the displayed
Taylor estimate writes the remainder as `½ ∫₀¹ pᵀ ∇²f (x k + t p) p dt`, while the integral form
has the weight `1 - t` (Theorem 2.1 gives the mean value form (2.6)); the bound `L/4 ‖p k‖³`
still holds (the correct one is `L/6 ‖p k‖³`). And "we have from (3.33) that
`‖x k + p_kᴺ - x⋆‖ = o(‖x k - x⋆‖²)`" should read `O(‖x k - x⋆‖²)`, which is what (3.33) gives
and what the proof needs.

Theorem 11.8 and the Levenberg–Marquardt method are reduced to the general theorem for
`f = ‖r‖² / 2` with `B k = J (x k)† J (x k)`: at a zero residual the second-order term of the
Hessian (10.5) vanishes, and `J† r` has the strict derivative `J (x⋆)† J (x⋆)` at `x⋆` when `J`
is Lipschitz near `x⋆` (no second derivative of `r` is needed). NW prove Theorem 11.8 directly
((11.54)–(11.60)) and conclude with Theorem 11.2. Their proof has two slips (pp. 294–295): with
`f = ½ ‖r‖²` (11.35), `‖r k‖ = (2 f (x k))^{1/2}`, not `f (x k)^{1/2}`, in the bound (11.57)
(only a constant changes), and "`ρ k > 1/4`, and so the trust region radius `Δ k` will not be
increased beyond this point" should read "decreased". The least-squares form needs `r : E → F`
only with `J x⋆` of full rank and allows inexact steps: with (10.42), `‖p k‖ ≤ γ Δ k`, and
either steps that are the Gauss–Newton steps once these lie well inside the trust region
(quadratic rate) or steps close to them in the sense of (4.53) (superlinear rate). NW state the
local behaviour of the Levenberg–Marquardt method only as a remark (Section 10.3), and
Theorem 11.8 for `r : ℝⁿ → ℝⁿ` with a nonsingular `J x⋆` and exact steps.

Left out: Theorem 4.8 (convergence to points satisfying the second-order necessary conditions;
NW prove it only by reference to Moré and Sorensen); two-dimensional subspace minimization
[NW, Section 4.1][NW], which has no local theorem of its own in NW (its steps are covered when
they satisfy (4.20) and (4.53)); the rate (10.30) of the Levenberg–Marquardt method for nonzero
residuals; and NW's Exercise 11.9 (`x⋆` only a limit point of `x k`).

Mathlib has no trust-region, Gauss–Newton or Levenberg–Marquardt methods and no Q-superlinear
convergence of Newton-type methods; no open Mathlib PR covers them (searched on 2026-12-09 for
trust region, trust-region, superlinear convergence, Levenberg Marquardt, Newton method local
convergence). optlib has no trust-region methods. ReasBook's formalization of
[Sun–Yuan][SunYuan2006], Chapter 6 (branch v4.30.0) has only global convergence theorems for
trust-region methods (its Theorems 6.1.8–6.1.10, two of them with `sorry` there and all complete,
partly with changed hypotheses, on its later branch `book/optimization-lean432`), and, without
`sorry`, the double dogleg step (Theorem 6.1.11) and the Steihaug–CG step (Algorithm 6.1.12, Theorem
6.1.14); nothing is adapted here, and the last two are candidates for the inexact Newton methods of
M18.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 4.4
  (Theorem 4.9 and the remarks after it), Section 10.3, Section 11.2 (Algorithm 11.5,
  Theorem 11.8).
* [W. Sun, Y.-X. Yuan, *Optimization Theory and Methods: Nonlinear Programming*][SunYuan2006],
  Springer, 2006, Chapter 6.

## Tags

trust-region method, local convergence, superlinear convergence, quadratic convergence, Newton's
method, dogleg method, Levenberg–Marquardt method, nonlinear equations
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Local runs and ratios tending to `1` -/

section Ratio

/-- If the predicted reduction `m (0) - m (p)` is positive and the model error
`|f (x + p) - m (p)|` is at most `ε` times it, then the ratio (4.4) satisfies `|ρ - 1| ≤ ε`. -/
theorem abs_reductionRatio_sub_one_le {f : E → ℝ} {g x p : E} {B : E →L[ℝ] E} {ε : ℝ}
    (hpred : 0 < quadraticModel (f x) g B 0 - quadraticModel (f x) g B p)
    (herr : |f (x + p) - quadraticModel (f x) g B p| ≤
      ε * (quadraticModel (f x) g B 0 - quadraticModel (f x) g B p)) :
    |reductionRatio f g B x p - 1| ≤ ε := by
  set d := quadraticModel (f x) g B 0 - quadraticModel (f x) g B p
  have e : reductionRatio f g B x p - 1 = -(f (x + p) - quadraticModel (f x) g B p) / d := by
    rw [reductionRatio, div_sub_one hpred.ne']
    congr 1
    simp only [d, quadraticModel_zero]
    ring
  rw [e, abs_div, abs_neg, abs_of_pos hpred, div_le_iff₀ hpred]
  exact herr

variable {f : E → ℝ} {f' : E → E} {B : ℕ → E →L[ℝ] E} {Δmax η : ℝ} {x p : ℕ → E}
  {Δ : ℕ → ℝ}

/-- **The local part of a trust-region run**: the properties of a run of a trust-region method
that the local theory uses, all for large `k`, with the ratio `ρ k` (4.4) of the model with the
Hessians `B k`: the radii are nonnegative, and positive where `∇f (x k) ≠ 0`; the step is taken
iff `ρ k > η`; and if `ρ k ≥ 1/4`, the radius is not reduced, and it is kept unless
`‖p k‖ = Δ k`. How the radius is reduced when `ρ k < 1/4` does not matter. Runs of Algorithm 4.1
(`ConvexAnalysis.IsTrustRegionRun.isLocalTrustRegionRun`) and of NW's Algorithm 11.5 for
nonlinear equations (`ConvexAnalysis.IsEquationTrustRegionRun.isLocalTrustRegionRun`) have these
properties. -/
structure IsLocalTrustRegionRun (f : E → ℝ) (f' : E → E) (B : ℕ → E →L[ℝ] E) (η : ℝ)
    (x p : ℕ → E) (Δ : ℕ → ℝ) : Prop where
  /-- The radii are eventually nonnegative. -/
  radius_nonneg : ∀ᶠ k in atTop, 0 ≤ Δ k
  /-- The radii are eventually positive where the gradient is nonzero. -/
  radius_pos : ∀ᶠ k in atTop, f' (x k) ≠ 0 → 0 < Δ k
  /-- Eventually the step is taken iff `ρ k > η`. -/
  step_succ : ∀ᶠ k in atTop, x (k + 1) =
    if η < reductionRatio f (f' (x k)) (B k) (x k) (p k) then x k + p k else x k
  /-- Eventually the radius is not reduced if `ρ k ≥ 1/4`. -/
  le_radius_succ : ∀ᶠ k in atTop,
    ¬ reductionRatio f (f' (x k)) (B k) (x k) (p k) < 1 / 4 → Δ k ≤ Δ (k + 1)
  /-- Eventually the radius is kept if `ρ k ≥ 1/4` and `‖p k‖ ≠ Δ k`. -/
  radius_succ_eq : ∀ᶠ k in atTop,
    ¬ reductionRatio f (f' (x k)) (B k) (x k) (p k) < 1 / 4 → ‖p k‖ ≠ Δ k → Δ (k + 1) = Δ k

/-- A run of Algorithm 4.1 is a local trust-region run. -/
theorem IsTrustRegionRun.isLocalTrustRegionRun (h : IsTrustRegionRun f f' B Δmax η x p Δ) :
    IsLocalTrustRegionRun f f' B η x p Δ where
  radius_nonneg := Eventually.of_forall fun k ↦ (h.radius_pos k).le
  radius_pos := Eventually.of_forall fun k _ ↦ h.radius_pos k
  step_succ := Eventually.of_forall h.step_succ
  le_radius_succ := Eventually.of_forall fun _ hk ↦ h.le_radius_succ hk
  radius_succ_eq := Eventually.of_forall fun k h1 hne ↦ by
    rw [h.radius_succ k]
    simp only [h1, hne, and_false, ↓reduceIte]

/-- **Ratios tending to `1`** (the core of the proofs of [NW, Theorems 4.9, 11.8][NW]): if
`η < 1` and for every `ε > 0` the model error `|f (x k + p k) - m_k (p k)|` is eventually at most
`ε` times the predicted reduction, then eventually every step with positive predicted reduction
is accepted, the radius is not reduced, and it is kept unless `‖p k‖ = Δ k` (the proof gives
`|ρ k - 1| ≤ 1/4`). -/
theorem IsLocalTrustRegionRun.eventually_of_abs_sub_quadraticModel_le
    (h : IsLocalTrustRegionRun f f' B η x p Δ) (hη : η < 1)
    (herr : ∀ ε > 0, ∀ᶠ k in atTop,
      |f (x k + p k) - quadraticModel (f (x k)) (f' (x k)) (B k) (p k)| ≤
        ε * (quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
          quadraticModel (f (x k)) (f' (x k)) (B k) (p k))) :
    ∀ᶠ k in atTop, 0 < quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k) →
      x (k + 1) = x k + p k ∧ Δ k ≤ Δ (k + 1) ∧ (‖p k‖ ≠ Δ k → Δ (k + 1) = Δ k) := by
  set ε := min (1 / 4) ((1 - η) / 2)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  filter_upwards [herr ε hε, h.step_succ, h.le_radius_succ, h.radius_succ_eq]
    with k hk hs hl hr hpos
  have hρ := abs_le.1 (abs_reductionRatio_sub_one_le hpos hk)
  have h1 : ¬ reductionRatio f (f' (x k)) (B k) (x k) (p k) < 1 / 4 := by
    linarith [min_le_left (1 / 4 : ℝ) ((1 - η) / 2)]
  have h2 : η < reductionRatio f (f' (x k)) (B k) (x k) (p k) := by
    linarith [min_le_right (1 / 4 : ℝ) ((1 - η) / 2)]
  exact ⟨by rw [hs]; simp [h2], hl h1, hr h1⟩

end Ratio

/-! ### Model errors -/

section ModelError

/-- Operators converging to `A` are eventually within `ε` of `A`. -/
private theorem eventually_norm_sub_le {B : ℕ → E →L[ℝ] E} {A : E →L[ℝ] E}
    (hB : Tendsto B atTop (𝓝 A)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ‖B k - A‖ ≤ ε := by
  have := (hB.sub_const A).norm
  rw [sub_self, norm_zero] at this
  exact this.eventually (ge_mem_nhds hε)

/-- Operators with `‖B k - A‖ ≤ C ‖x k - x⋆‖` along `x k → x⋆` converge to `A`. -/
private theorem tendsto_of_norm_sub_le {B : ℕ → E →L[ℝ] E} {A : E →L[ℝ] E} {x : ℕ → E}
    {xs : E} {C : ℝ} (hlim : Tendsto x atTop (𝓝 xs))
    (hC : ∀ᶠ k in atTop, ‖B k - A‖ ≤ C * ‖x k - xs‖) : Tendsto B atTop (𝓝 A) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) hC ?_
  simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul C

/-- `(μ - c) ‖z‖² ≤ ⟪T z, z⟫` if `μ ‖z‖² ≤ ⟪A z, z⟫` and `‖T - A‖ ≤ c`. -/
theorem mul_norm_sq_le_inner_of_norm_sub_le {T A : E →L[ℝ] E} {μ c : ℝ}
    (hA : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (hT : ‖T - A‖ ≤ c) (z : E) :
    (μ - c) * ‖z‖ ^ 2 ≤ ⟪T z, z⟫_ℝ := by
  have h1 : |⟪(T - A) z, z⟫_ℝ| ≤ c * ‖z‖ ^ 2 :=
    abs_inner_apply_self_le_of_norm_le hT z
  have e : ⟪T z, z⟫_ℝ = ⟪A z, z⟫_ℝ + ⟪(T - A) z, z⟫_ℝ := by
    rw [sub_apply, inner_sub_left]
    ring
  rw [e]
  linarith [hA z, (abs_le.1 h1).1]

variable [CompleteSpace E] {f : E → ℝ} {f' : E → E} {A : E →L[ℝ] E} {xs : E} {x p : ℕ → E}
  {B : ℕ → E →L[ℝ] E}

/-- **The model error is `o(‖p‖²)`**: if `f` has the gradient `f'` near `x⋆`, `f'` has the strict
derivative `A` at `x⋆` (for instance a Hessian continuous at `x⋆`), `x k → x⋆`, `p k → 0` and the
model Hessians `B k → A`, then for every `ε > 0` eventually
`|f (x k + p k) - m_k (p k)| ≤ ε ‖p k‖²`, with the model `m_k` of (4.2) at `x k`. -/
theorem eventually_abs_sub_quadraticModel_le (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hA : HasStrictFDerivAt f' A xs) (hlim : Tendsto x atTop (𝓝 xs))
    (hp : Tendsto p atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 A)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      |f (x k + p k) - quadraticModel (f (x k)) (f' (x k)) (B k) (p k)| ≤ ε * ‖p k‖ ^ 2 := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1 hf
  obtain ⟨s, hs, h₂⟩ := hA.approximates_deriv_on_nhds (c := (⟨ε, hε.le⟩ : NNReal))
    (Or.inr (NNReal.coe_pos.1 hε))
  obtain ⟨δ₂, hδ₂, hs₂⟩ := Metric.mem_nhds_iff.1 hs
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hs1 : ball xs δ ⊆ ball xs δ₁ := ball_subset_ball (min_le_left _ _)
  have hs2 : ball xs δ ⊆ s := (ball_subset_ball (min_le_right _ _)).trans hs₂
  have hxp : Tendsto (fun k ↦ x k + p k) atTop (𝓝 xs) := by simpa using hlim.add hp
  filter_upwards [hlim (ball_mem_nhds xs hδ), hxp (ball_mem_nhds xs hδ),
    eventually_norm_sub_le hB hε] with k hk1 hk2 hk3
  have hk1 : x k ∈ ball xs δ := hk1
  have hk2 : x k + p k ∈ ball xs δ := hk2
  have hT := abs_sub_sub_inner_sub_le (convex_ball xs δ)
    (fun y hy ↦ HasGradientAt.hasGradientWithinAt (h₁ y (hs1 hy))) hk1
    (fun z hz ↦ h₂ z (hs2 hz) (x k) (hs2 hk1)) hk2
  rw [add_sub_cancel_left] at hT
  have hBp : |⟪(B k - A) (p k), p k⟫_ℝ| ≤ ε * ‖p k‖ ^ 2 :=
    abs_inner_apply_self_le_of_norm_le hk3 (p k)
  have e : f (x k + p k) - quadraticModel (f (x k)) (f' (x k)) (B k) (p k) =
      (f (x k + p k) - f (x k) - ⟪f' (x k), p k⟫_ℝ - ⟪A (p k), p k⟫_ℝ / 2) -
        ⟪(B k - A) (p k), p k⟫_ℝ / 2 := by
    simp only [quadraticModel, sub_apply, inner_sub_left]
    ring
  rw [e]
  calc _ ≤ |f (x k + p k) - f (x k) - ⟪f' (x k), p k⟫_ℝ - ⟪A (p k), p k⟫_ℝ / 2| +
        |⟪(B k - A) (p k), p k⟫_ℝ / 2| := abs_sub _ _
    _ ≤ ε / 2 * ‖p k‖ ^ 2 + ε * ‖p k‖ ^ 2 / 2 := by
        rw [abs_div, abs_two]
        gcongr
        exact hT
    _ = ε * ‖p k‖ ^ 2 := by ring

end ModelError

/-! ### Local convergence of the trust-region Newton method: [NW, Theorem 4.9] -/

section Local

variable [CompleteSpace E] {f : E → ℝ} {f' : E → E} {B : ℕ → E →L[ℝ] E} {Δmax η : ℝ}
  {x p pN : ℕ → E} {Δ : ℕ → ℝ} {xs : E} {A : E →L[ℝ] E} {μ β c₁ γ θ : ℝ}

omit [CompleteSpace E] in
/-- The hypotheses on the Hessian in the quadratic case: if `f'` has the derivative `H y` on
`ball x⋆ ρ` with `‖H y - H x⋆‖ ≤ L ‖y - x⋆‖` there and `f' x⋆ = 0`, then `H` is continuous at
`x⋆`, `f'` has the strict derivative `H x⋆` at `x⋆`, and
`‖f' y - H x⋆ (y - x⋆)‖ ≤ |L| ‖y - x⋆‖²` near `x⋆`. -/
theorem continuousAt_and_hasStrictFDerivAt_of_norm_sub_le {H : E → E →L[ℝ] E} {ρ L : ℝ}
    (hρ : 0 < ρ) (hH : ∀ y ∈ ball xs ρ, HasFDerivAt f' (H y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖H y - H xs‖ ≤ L * ‖y - xs‖) (hfs : f' xs = 0) :
    ContinuousAt H xs ∧ HasStrictFDerivAt f' (H xs) xs ∧
      ∀ᶠ y in 𝓝 xs, ‖f' y - H xs (y - xs)‖ ≤ |L| * ‖y - xs‖ ^ 2 := by
  have hHc : ContinuousAt H xs := by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun y ↦ norm_nonneg _)
      (eventually_of_mem (ball_mem_nhds xs hρ) hL) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1
      (tendsto_id : Tendsto id (𝓝 xs) (𝓝 xs))).const_mul L
  refine ⟨hHc, hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (eventually_of_mem (ball_mem_nhds xs hρ) hH) hHc, ?_⟩
  filter_upwards [ball_mem_nhds xs hρ] with y hy
  have := norm_sub_sub_apply_le_of_norm_sub_le hH hL (mem_ball_self hρ) hy
  rw [hfs, sub_zero, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at this
  calc _ ≤ |L| * ‖y - xs‖ * ‖y - xs‖ := this
    _ = _ := by ring

omit [CompleteSpace E] in
/-- **Inexact Newton steps are close to the Newton steps**: let `B k → A` with
`μ ‖z‖² ≤ ⟪A z, z⟫`, `μ > 0`, and `B k p_kᴺ = -∇f (x k)`. If for all large `k` with
`‖p_kᴺ‖ ≤ Δ k / 2` the step satisfies the residual condition
`‖B k p k + ∇f (x k)‖ ≤ η_k ‖∇f (x k)‖` with `η_k ≥ 0` (the forcing condition of inexact Newton,
Newton–CG and Steihaug steps, [NW, (7.3)][NW]), then eventually there
`‖p k - p_kᴺ‖ ≤ 2 (‖A‖ + 1) / μ · η_k ‖p_kᴺ‖`. -/
theorem eventually_norm_sub_le_of_norm_apply_add_le {ηk : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 A))
    (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k)) (hη : ∀ᶠ k in atTop, 0 ≤ ηk k)
    (hres : ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖B k (p k) + f' (x k)‖ ≤ ηk k * ‖f' (x k)‖) :
    ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 →
      ‖p k - pN k‖ ≤ 2 * (‖A‖ + 1) / μ * ηk k * ‖pN k‖ := by
  filter_upwards [eventually_norm_sub_le hB (half_pos hμ), eventually_norm_sub_le hB one_pos,
    hpN, hη, hres] with k hk1 hk2 hk3 hk4 hk5 hN
  have hlow := mul_norm_le_norm_apply_of_mul_norm_sq_le
    (mul_norm_sq_le_inner_of_norm_sub_le hAμ hk1) (p k - pN k)
  have hBn : ‖B k‖ ≤ ‖A‖ + 1 := by
    calc ‖B k‖ = ‖(B k - A) + A‖ := by rw [sub_add_cancel]
      _ ≤ ‖B k - A‖ + ‖A‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have e : B k (p k - pN k) = B k (p k) + f' (x k) := by rw [map_sub, hk3, sub_neg_eq_add]
  have hg : ‖f' (x k)‖ ≤ (‖A‖ + 1) * ‖pN k‖ := by
    rw [← norm_neg, ← hk3]
    exact ((B k).le_opNorm _).trans (mul_le_mul_of_nonneg_right hBn (norm_nonneg _))
  rw [e] at hlow
  have h1 : μ / 2 * ‖p k - pN k‖ ≤ ηk k * ((‖A‖ + 1) * ‖pN k‖) := by
    have := (hk5 hN).trans (mul_le_mul_of_nonneg_left hg hk4)
    linarith
  have e2 : ‖p k - pN k‖ = 2 / μ * (μ / 2 * ‖p k - pN k‖) := by field_simp
  rw [e2]
  calc 2 / μ * (μ / 2 * ‖p k - pN k‖) ≤ 2 / μ * (ηk k * ((‖A‖ + 1) * ‖pN k‖)) := by gcongr
    _ = _ := by ring

omit [CompleteSpace E] in
/-- **Inexact Newton steps with forcing terms `η_k → 0` satisfy (4.53)**: under the hypotheses
of `ConvexAnalysis.eventually_norm_sub_le_of_norm_apply_add_le`, if `η_k → 0`, then for every
`ε > 0` eventually `‖p_kᴺ‖ ≤ Δ k / 2 → ‖p k - p_kᴺ‖ ≤ ε ‖p_kᴺ‖`. -/
theorem forall_eventually_norm_sub_le_of_norm_apply_add_le {ηk : ℕ → ℝ}
    (hB : Tendsto B atTop (𝓝 A)) (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k)) (hη : ∀ᶠ k in atTop, 0 ≤ ηk k)
    (hηk : Tendsto ηk atTop (𝓝 0))
    (hres : ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖B k (p k) + f' (x k)‖ ≤ ηk k * ‖f' (x k)‖) :
    ∀ ε > 0, ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖p k - pN k‖ ≤ ε * ‖pN k‖ := by
  intro ε hε
  set C := 2 * (‖A‖ + 1) / μ
  have hC : 0 < C := by positivity
  filter_upwards [eventually_norm_sub_le_of_norm_apply_add_le hB hμ hAμ hpN hη hres,
    hηk.eventually (ge_mem_nhds (div_pos hε hC))] with k hk hk' hN
  refine (hk hN).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [le_div_iff₀ hC] at hk'
  linarith

omit [CompleteSpace E] in
/-- The Newton steps are `o(‖x k - x⋆‖)` corrections: `‖x k - x⋆ + p_kᴺ‖ ≤ c ‖x k - x⋆‖`
eventually, for every `c > 0`. -/
private theorem eventually_norm_sub_add_le (hA : HasStrictFDerivAt f' A xs) (hfs : f' xs = 0)
    (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hB : Tendsto B atTop (𝓝 A)) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k)) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ k in atTop, ‖x k - xs + pN k‖ ≤ c * ‖x k - xs‖ := by
  set ε := μ * c / 4
  have hε : 0 < ε := by positivity
  filter_upwards [eventually_norm_sub_le hB (half_pos hμ), eventually_norm_sub_le hB hε, hpN,
    hlim.eventually (hA.hasFDerivAt.isLittleO.def hε)] with k hk1 hk2 hk3 hk5
  set e := x k - xs
  have hlow := mul_norm_le_norm_apply_of_mul_norm_sq_le
    (mul_norm_sq_le_inner_of_norm_sub_le hAμ hk1) (e + pN k)
  have hBe : B k (e + pN k) = (B k - A) e - (f' (x k) - f' xs - A (x k - xs)) := by
    rw [map_add, hk3, hfs, sub_apply]
    abel
  have h1 : ‖B k (e + pN k)‖ ≤ 2 * ε * ‖e‖ := by
    rw [hBe]
    calc _ ≤ ‖(B k - A) e‖ + ‖f' (x k) - f' xs - A (x k - xs)‖ := norm_sub_le _ _
      _ ≤ ε * ‖e‖ + ε * ‖e‖ := add_le_add (((B k - A).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hk2 (norm_nonneg _))) hk5
      _ = _ := by ring
  have : μ * ‖e + pN k‖ ≤ μ * (c * ‖e‖) := by
    simp only [ε] at h1
    linarith
  exact le_of_mul_le_mul_left this hμ

namespace IsLocalTrustRegionRun

/-- **The trust region becomes inactive** ([NW, Theorem 4.9][NW], first part, for local runs
with model Hessians `B k → A`, where `A` is the strict derivative of the gradient at `x⋆`, and
with a fixed ratio `θ < 1` in place of (4.53)): let `f` have the gradient `f'` near `x⋆`,
`f' x⋆ = 0`, `f'` the strict derivative `A` at `x⋆` with `μ ‖z‖² ≤ ⟪A z, z⟫`, `μ > 0`, and let a
local trust-region run with `η < 1` converge to `x⋆`, with model Hessians `B k → A` and, for all
large `k`, steps with the decrease (4.20) (with any `β > 0` in place of `‖B k‖`),
`‖p k‖ ≤ γ Δ k`, and `‖p k - p_kᴺ‖ ≤ θ ‖p_kᴺ‖` for the Newton steps `p_kᴺ`
(`B k p_kᴺ = -∇f (x k)`) whenever `‖p_kᴺ‖ ≤ Δ k / 2`. Then eventually `‖p_kᴺ‖ ≤ Δ k / 2`,
every step is taken, a step at a zero gradient is `0`, and while `∇f (x k) ≠ 0`, `‖p k‖ < Δ k`
and the radius is kept. -/
theorem eventually_radius_inactive (h : IsLocalTrustRegionRun f f' B η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hA : HasStrictFDerivAt f' A xs)
    (hfs : f' xs = 0) (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xs)) (hB : Tendsto B atTop (𝓝 A)) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    (hθ : θ < 1) (hsim : ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖p k - pN k‖ ≤ θ * ‖pN k‖) :
    ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 ∧ x (k + 1) = x k + p k ∧ (f' (x k) = 0 → p k = 0) ∧
      (f' (x k) ≠ 0 → ‖p k‖ < Δ k ∧ Δ (k + 1) = Δ k) := by
  -- the constants
  set γ' := max γ 1
  have hγ' : 0 < γ' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set κ := μ / 2 / (2 * γ') with hκ_def
  have hκ : 0 < κ := by positivity
  set c₃ := c₁ * κ * min (1 / γ') (κ / β) with hc₃_def
  have hc₃ : 0 < c₃ := by
    have := lt_min (one_div_pos.2 hγ') (div_pos hκ hβ)
    positivity
  -- coercivity of `B k`
  have hcoer : ∀ᶠ k in atTop, ∀ z, μ / 2 * ‖z‖ ^ 2 ≤ ⟪B k z, z⟫_ℝ := by
    filter_upwards [eventually_norm_sub_le hB (half_pos hμ)] with k hk z
    have := mul_norm_sq_le_inner_of_norm_sub_le hAμ hk z
    linarith
  -- the step bounds: `‖p_kᴺ‖ ≤ 2 / μ ‖∇f‖`, `‖p k‖ ≤ 2 γ' ‖p_kᴺ‖`, and (4.54)
  have key : ∀ᶠ k in atTop, μ / 2 * ‖pN k‖ ≤ ‖f' (x k)‖ ∧ ‖p k‖ ≤ 2 * γ' * ‖pN k‖ ∧
      c₃ * ‖p k‖ ^ 2 ≤ quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k) := by
    filter_upwards [hcoer, hdec, hp, hpN, hsim, h.radius_nonneg] with k hck hdk hpk hNk hsk hΔ
    have h1 : μ / 2 * ‖pN k‖ ≤ ‖f' (x k)‖ := by
      have := mul_norm_le_norm_apply_of_mul_norm_sq_le hck (pN k)
      rwa [hNk, norm_neg] at this
    have hpk' : ‖p k‖ ≤ γ' * Δ k :=
      hpk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ)
    have h2 : ‖p k‖ ≤ 2 * γ' * ‖pN k‖ := by
      by_cases hc : ‖pN k‖ ≤ Δ k / 2
      · have h3 : ‖p k‖ ≤ ‖pN k‖ + ‖p k - pN k‖ := by
          calc ‖p k‖ = ‖pN k + (p k - pN k)‖ := by rw [add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        have h4 := (hsk hc).trans (mul_le_mul_of_nonneg_right hθ.le (norm_nonneg _))
        have : 1 ≤ γ' := le_max_right _ _
        nlinarith [norm_nonneg (pN k)]
      · push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc hγ']
    refine ⟨h1, h2, ?_⟩
    have hg : κ * ‖p k‖ ≤ ‖f' (x k)‖ := by
      calc κ * ‖p k‖ ≤ κ * (2 * γ' * ‖pN k‖) := mul_le_mul_of_nonneg_left h2 hκ.le
        _ = μ / 2 * ‖pN k‖ := by rw [hκ_def]; field_simp
        _ ≤ _ := h1
    have hmin : ‖p k‖ * min (1 / γ') (κ / β) ≤ min (Δ k) (‖f' (x k)‖ / β) := by
      rw [mul_min_of_nonneg _ _ (norm_nonneg _)]
      refine min_le_min ?_ ?_
      · calc ‖p k‖ * (1 / γ') = ‖p k‖ / γ' := by ring
          _ ≤ Δ k := by rwa [div_le_iff₀ hγ', mul_comm]
      · calc ‖p k‖ * (κ / β) = κ * ‖p k‖ / β := by ring
          _ ≤ ‖f' (x k)‖ / β := by gcongr
    calc c₃ * ‖p k‖ ^ 2 = c₁ * (κ * ‖p k‖) * (‖p k‖ * min (1 / γ') (κ / β)) := by
          rw [hc₃_def]; ring
      _ ≤ c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) := by
          have : 0 ≤ ‖p k‖ * min (1 / γ') (κ / β) := by
            have := lt_min (one_div_pos.2 hγ') (div_pos hκ hβ)
            positivity
          gcongr
      _ ≤ _ := hdk
  -- the Newton steps and the steps tend to `0`
  have hg0 : Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) := by
    have := hA.continuousAt.tendsto.comp hlim
    rwa [hfs] at this
  have hpN0 : Tendsto pN atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k ↦ 2 / μ * ‖f' (x k)‖) ?_
      (by simpa using (tendsto_norm_zero.comp hg0).const_mul (2 / μ))
    filter_upwards [key] with k hk
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith [hk.1]
  have hp0 : Tendsto p atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k ↦ 2 * γ' * ‖pN k‖) ?_
      (by simpa using (tendsto_norm_zero.comp hpN0).const_mul (2 * γ'))
    filter_upwards [key] with k hk
    exact hk.2.1
  -- the model error is small relative to the predicted reduction, so the ratios tend to `1`
  have herr : ∀ ε > 0, ∀ᶠ k in atTop,
      |f (x k + p k) - quadraticModel (f (x k)) (f' (x k)) (B k) (p k)| ≤
        ε * (quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
          quadraticModel (f (x k)) (f' (x k)) (B k) (p k)) := fun ε hε ↦ by
    filter_upwards [eventually_abs_sub_quadraticModel_le hf hA hlim hp0 hB (mul_pos hε hc₃), key]
      with k hk hk'
    calc _ ≤ ε * c₃ * ‖p k‖ ^ 2 := hk
      _ = ε * (c₃ * ‖p k‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk'.2.2 hε.le
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((key.and (h.eventually_of_abs_sub_quadraticModel_le hη
    herr)).and ((hdec.and hpN).and (h.step_succ.and h.radius_pos)))
  -- a zero Newton step: zero gradient, zero step, fixed iterate
  have hzero : ∀ k ≥ K, pN k = 0 → f' (x k) = 0 ∧ p k = 0 ∧ x (k + 1) = x k := by
    intro k hk h0
    obtain ⟨⟨⟨-, h2, -⟩, -⟩, ⟨-, h4⟩, h5, -⟩ := hK k hk
    have hg : f' (x k) = 0 := by rw [← neg_eq_zero, ← h4, h0, map_zero]
    have hpk : p k = 0 := by
      rw [h0, norm_zero, mul_zero] at h2
      exact norm_le_zero_iff.1 h2
    refine ⟨hg, hpk, ?_⟩
    rw [h5, hpk, add_zero, ite_self]
  -- a nonzero Newton step: nonzero gradient
  have hgnz : ∀ k ≥ K, pN k ≠ 0 → f' (x k) ≠ 0 := by
    intro k hk h0 hg
    have h1 := (hK k hk).1.1.1
    rw [hg, norm_zero] at h1
    have : ‖pN k‖ ≤ 0 := by nlinarith [norm_nonneg (pN k)]
    exact h0 (norm_le_zero_iff.1 this)
  -- a nonzero Newton step: positive predicted reduction
  have hnz : ∀ k ≥ K, pN k ≠ 0 → 0 < quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
      quadraticModel (f (x k)) (f' (x k)) (B k) (p k) := by
    intro k hk h0
    obtain ⟨-, ⟨h3, -⟩, -, h6⟩ := hK k hk
    have hg' := hgnz k hk h0
    have hg : 0 < ‖f' (x k)‖ := norm_pos_iff.2 hg'
    have : 0 < min (Δ k) (‖f' (x k)‖ / β) := lt_min (h6 hg') (div_pos hg hβ)
    exact lt_of_lt_of_le (by positivity) h3
  have hstep : ∀ k ≥ K, x (k + 1) = x k + p k := by
    intro k hk
    by_cases h0 : pN k = 0
    · obtain ⟨-, hpk, hx⟩ := hzero k hk h0
      rw [hx, hpk, add_zero]
    · exact ((hK k hk).1.2 (hnz k hk h0)).1
  -- the radius stays above `Δ K > 0` while the Newton steps are nonzero
  have hinv : ∀ k ≥ K, pN k = 0 ∨ (0 < Δ K ∧ Δ K ≤ Δ k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      by_cases h0 : pN K = 0
      · exact Or.inl h0
      · exact Or.inr ⟨(hK K le_rfl).2.2.2 (hgnz K le_rfl h0), le_rfl⟩
    | succ k hk ih =>
      by_cases h0 : pN k = 0
      · left
        obtain ⟨hg, -, hx⟩ := hzero k hk h0
        have h1 := (hK (k + 1) (by omega)).1.1.1
        rw [hx, hg, norm_zero] at h1
        have : ‖pN (k + 1)‖ ≤ 0 := by nlinarith [norm_nonneg (pN (k + 1))]
        exact norm_le_zero_iff.1 this
      · right
        rcases ih with ih | ih
        · exact absurd ih h0
        · exact ⟨ih.1, ih.2.trans ((hK k hk).1.2 (hnz k hk h0)).2.1⟩
  have hsmall : ∀ᶠ k in atTop, pN k = 0 ∨ ‖pN k‖ ≤ Δ K / 2 := by
    by_cases hΔK : 0 < Δ K
    · exact ((tendsto_norm_zero.comp hpN0).eventually (ge_mem_nhds (half_pos hΔK))).mono
        fun k hk ↦ Or.inr hk
    · filter_upwards [eventually_ge_atTop K] with k hk
      rcases hinv k hk with h0 | h0
      · exact Or.inl h0
      · exact absurd h0.1 hΔK
  filter_upwards [eventually_ge_atTop K, hsmall, hsim, h.radius_nonneg] with k hk hsm hsk hΔ
  have hN : ‖pN k‖ ≤ Δ k / 2 := by
    rcases hinv k hk with h0 | ⟨-, hle⟩
    · rw [h0, norm_zero]
      linarith
    · rcases hsm with h0 | h0
      · rw [h0, norm_zero]
        linarith
      · linarith
  refine ⟨hN, hstep k hk, fun hg ↦ ?_, fun hg ↦ ?_⟩
  · by_contra hpk
    have h0 : pN k ≠ 0 := fun h0 ↦ hpk (hzero k hk h0).2.1
    exact hgnz k hk h0 hg
  · have h0 : pN k ≠ 0 := fun h0 ↦ hg (hzero k hk h0).1
    have hpos : 0 < ‖pN k‖ := norm_pos_iff.2 h0
    have hpl : ‖p k‖ < Δ k := by
      have h3 : ‖p k‖ ≤ ‖pN k‖ + ‖p k - pN k‖ := by
        calc ‖p k‖ = ‖pN k + (p k - pN k)‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      have := hsk hN
      nlinarith [mul_lt_mul_of_pos_right hθ hpos]
    exact ⟨hpl, ((hK k hk).1.2 (hnz k hk h0)).2.2 hpl.ne⟩

/-- **Q-linear convergence with steps close to Newton steps** (for M18's inexact Newton
methods): under the hypotheses of `ConvexAnalysis.IsLocalTrustRegionRun.eventually_radius_inactive`
with `0 ≤ θ < 1`, the convergence is Q-linear with every factor `q ∈ (θ, 1)`. -/
theorem convergesQLinearly (h : IsLocalTrustRegionRun f f' B η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hA : HasStrictFDerivAt f' A xs)
    (hfs : f' xs = 0) (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xs)) (hB : Tendsto B atTop (𝓝 A)) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    {q : ℝ} (hθ0 : 0 ≤ θ) (hθq : θ < q) (hq : q < 1)
    (hsim : ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖p k - pN k‖ ≤ θ * ‖pN k‖) :
    ConvergesQLinearly q x xs := by
  have hev := h.eventually_radius_inactive hη hf hA hfs hμ hAμ hlim hB hβ hc₁ hdec hp hpN
    (hθq.trans hq) hsim
  refine ⟨hq, ?_⟩
  set c := (q - θ) / (1 + θ)
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  have hc' : c * (1 + θ) = q - θ := by simp only [c]; field_simp
  filter_upwards [hev, eventually_norm_sub_add_le hA hfs hμ hAμ hlim hB hpN hc, hsim]
    with k hk h2 hk4
  obtain ⟨hNk, hx, -, -⟩ := hk
  set e := x k - xs
  have h3 : ‖pN k‖ ≤ (1 + c) * ‖e‖ := by
    have : ‖pN k‖ ≤ ‖e + pN k‖ + ‖e‖ := by
      calc ‖pN k‖ = ‖(e + pN k) - e‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have e1 : x (k + 1) - xs = (e + pN k) + (p k - pN k) := by
    rw [hx]
    simp only [e]
    abel
  rw [e1]
  calc _ ≤ ‖e + pN k‖ + ‖p k - pN k‖ := norm_add_le _ _
    _ ≤ c * ‖e‖ + θ * ((1 + c) * ‖e‖) :=
        add_le_add h2 ((hk4 hNk).trans (mul_le_mul_of_nonneg_left h3 hθ0))
    _ = (c * (1 + θ) + θ) * ‖e‖ := by ring
    _ = q * ‖e‖ := by rw [hc']; ring

/-- **Superlinear convergence of the trust-region Newton method** ([NW, Theorem 4.9][NW],
second part, for local runs with model Hessians `B k → A`): under the hypotheses of
`ConvexAnalysis.IsLocalTrustRegionRun.eventually_radius_inactive` with (4.53) in the form "for
every `ε > 0`, eventually `‖p_kᴺ‖ ≤ Δ k / 2 → ‖p k - p_kᴺ‖ ≤ ε ‖p_kᴺ‖`",
`x (k + 1) - x⋆ = o(‖x k - x⋆‖)`. -/
theorem convergesQSuperlinearly (h : IsLocalTrustRegionRun f f' B η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hA : HasStrictFDerivAt f' A xs)
    (hfs : f' xs = 0) (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xs)) (hB : Tendsto B atTop (𝓝 A)) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    (hsim : ∀ ε > 0, ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖p k - pN k‖ ≤ ε * ‖pN k‖) :
    ConvergesQSuperlinearly x xs := by
  have hev := h.eventually_radius_inactive hη hf hA hfs hμ hAμ hlim hB hβ hc₁ hdec hp hpN
    (θ := 1 / 2) (by norm_num) (hsim (1 / 2) (by norm_num))
  rw [ConvergesQSuperlinearly, isLittleO_iff]
  intro c hc
  set c' := min c 1
  have hc' : 0 < c' := lt_min hc one_pos
  filter_upwards [hev, eventually_norm_sub_add_le hA hfs hμ hAμ hlim hB hpN
    (c := c' / 4) (by positivity), hsim (c' / 4) (by positivity)] with k hk h2 hk4
  obtain ⟨hNk, hx, -, -⟩ := hk
  set e := x k - xs
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have h3 : ‖pN k‖ ≤ 2 * ‖e‖ := by
    have : ‖pN k‖ ≤ ‖e + pN k‖ + ‖e‖ := by
      calc ‖pN k‖ = ‖(e + pN k) - e‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    nlinarith [norm_nonneg e]
  have h4 := hk4 hNk
  have e1 : x (k + 1) - xs = (e + pN k) + (p k - pN k) := by
    rw [hx]
    simp only [e]
    abel
  rw [e1]
  calc _ ≤ ‖e + pN k‖ + ‖p k - pN k‖ := norm_add_le _ _
    _ ≤ c' / 4 * ‖e‖ + c' / 4 * (2 * ‖e‖) := by
        gcongr
        exact h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ ≤ c * ‖e‖ := by
        have : c' ≤ c := min_le_left _ _
        nlinarith [norm_nonneg e]

/-- **Quadratic convergence of the trust-region Newton method** (the remark after
[NW, Theorem 4.9][NW], for local runs with model Hessians `B k` that need not be the Hessians at
`x k`): under the hypotheses of `ConvexAnalysis.IsLocalTrustRegionRun.eventually_radius_inactive`,
if the steps are the Newton steps whenever `‖p_kᴺ‖ ≤ Δ k / 2`, `‖B k - A‖ ≤ C₁ ‖x k - x⋆‖` and
`‖∇f (y) - A (y - x⋆)‖ ≤ C₂ ‖y - x⋆‖²` near `x⋆`, then eventually every step is the Newton step
and the convergence is Q-quadratic. NW assume `p k = p_kᴺ` for all large `k`; here this follows
from `‖p_kᴺ‖ ≤ Δ k / 2`, which holds eventually. -/
theorem convergesQQuadratically (h : IsLocalTrustRegionRun f f' B η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hA : HasStrictFDerivAt f' A xs)
    (hfs : f' xs = 0) (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xs)) (hBq : ∃ C, ∀ᶠ k in atTop, ‖B k - A‖ ≤ C * ‖x k - xs‖)
    (hfq : ∃ C, ∀ᶠ y in 𝓝 xs, ‖f' y - A (y - xs)‖ ≤ C * ‖y - xs‖ ^ 2) (hβ : 0 < β)
    (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    (hN : ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → p k = pN k) :
    (∀ᶠ k in atTop, x (k + 1) = x k + pN k) ∧ ConvergesQQuadratically x xs := by
  obtain ⟨C₁, hC₁⟩ := hBq
  obtain ⟨C₂, hC₂⟩ := hfq
  have hB : Tendsto B atTop (𝓝 A) := tendsto_of_norm_sub_le hlim hC₁
  have hsim : ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖p k - pN k‖ ≤ 0 * ‖pN k‖ := by
    filter_upwards [hN] with k hk hk'
    rw [hk hk', sub_self, norm_zero, zero_mul]
  have hev := h.eventually_radius_inactive hη hf hA hfs hμ hAμ hlim hB hβ hc₁ hdec hp hpN
    zero_lt_one hsim
  have hxN : ∀ᶠ k in atTop, x (k + 1) = x k + pN k := by
    filter_upwards [hev, hN] with k hk hk'
    rw [hk.2.1, hk' hk.1]
  refine ⟨hxN, hlim, 2 / μ * (|C₁| + |C₂|), ?_⟩
  filter_upwards [hxN, eventually_norm_sub_le hB (half_pos hμ), hpN, hC₁, hlim.eventually hC₂]
    with k hk hk1 hk2 hk3 hk4
  set e := x k - xs
  have hlow := mul_norm_le_norm_apply_of_mul_norm_sq_le
    (mul_norm_sq_le_inner_of_norm_sub_le hAμ hk1) (e + pN k)
  have hBe : B k (e + pN k) = (B k - A) e - (f' (x k) - A (x k - xs)) := by
    rw [map_add, hk2, sub_apply]
    abel
  have h1 : ‖B k (e + pN k)‖ ≤ (|C₁| + |C₂|) * ‖e‖ ^ 2 := by
    rw [hBe]
    calc _ ≤ ‖(B k - A) e‖ + ‖f' (x k) - A (x k - xs)‖ := norm_sub_le _ _
      _ ≤ C₁ * ‖e‖ * ‖e‖ + C₂ * ‖e‖ ^ 2 := add_le_add (((B k - A).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hk3 (norm_nonneg _))) hk4
      _ ≤ |C₁| * ‖e‖ * ‖e‖ + |C₂| * ‖e‖ ^ 2 := by
          gcongr
          · exact le_abs_self _
          · exact le_abs_self _
      _ = _ := by ring
  have e1 : x (k + 1) - xs = e + pN k := by
    rw [hk]
    simp only [e]
    abel
  rw [e1]
  have h2 : ‖e + pN k‖ * μ ≤ 2 * ((|C₁| + |C₂|) * ‖e‖ ^ 2) := by nlinarith
  calc ‖e + pN k‖ = ‖e + pN k‖ * μ / μ := by field_simp
    _ ≤ 2 * ((|C₁| + |C₂|) * ‖e‖ ^ 2) / μ := by gcongr
    _ = _ := by ring

/-- **[NW, Theorem 4.9][NW]** for local runs: let `f` have the gradient `f'` near a point `x⋆`
with `f' x⋆ = 0`, let `f'` have the derivative `H y` (the Hessian) at every `y` near `x⋆`, `H`
continuous at `x⋆` and `μ ‖z‖² ≤ ⟪H x⋆ z, z⟫` with `μ > 0` (the second-order sufficient
conditions). Let a local trust-region run with `η < 1` converge to `x⋆`, and for all large `k` let
`B k = H (x k)` and let the steps satisfy (4.20) (with any `β > 0` in place of `‖B k‖`),
`‖p k‖ ≤ γ Δ k`, and (4.53): `‖p k - p_kᴺ‖ = o(‖p_kᴺ‖)` along the indices with
`‖p_kᴺ‖ ≤ Δ k / 2`, for the Newton steps `H (x k) p_kᴺ = -∇f (x k)`. Then the trust region becomes
inactive (eventually `‖p_kᴺ‖ ≤ Δ k / 2`, every step is taken, and `‖p k‖ < Δ k` while
`∇f (x k) ≠ 0`) and the convergence is Q-superlinear. NW assume `f` twice Lipschitz continuously
differentiable near `x⋆` and the steps in the trust region; here the Hessian need only be
continuous at `x⋆`, and `‖p k‖ ≤ γ Δ k` (4.25) suffices. -/
theorem convergesQSuperlinearly_of_hessian {H : E → E →L[ℝ] E}
    (h : IsLocalTrustRegionRun f f' B η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hH : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (H y) y) (hHc : ContinuousAt H xs) (hfs : f' xs = 0)
    (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k)) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    (hsim : ∀ ε > 0, ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖p k - pN k‖ ≤ ε * ‖pN k‖) :
    (∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 ∧ x (k + 1) = x k + p k ∧
      (f' (x k) ≠ 0 → ‖p k‖ < Δ k)) ∧ ConvergesQSuperlinearly x xs := by
  have hA := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hH hHc
  have hB : Tendsto B atTop (𝓝 (H xs)) :=
    (hHc.tendsto.comp hlim).congr' (hBH.mono fun k hk ↦ hk.symm)
  exact ⟨(h.eventually_radius_inactive hη hf hA hfs hμ hAμ hlim hB hβ hc₁ hdec hp hpN
    (θ := 1 / 2) (by norm_num) (hsim (1 / 2) (by norm_num))).mono
      fun k hk ↦ ⟨hk.1, hk.2.1, fun hg ↦ (hk.2.2.2 hg).1⟩,
    h.convergesQSuperlinearly hη hf hA hfs hμ hAμ hlim hB hβ hc₁ hdec hp hpN hsim⟩

/-- **Quadratic convergence of the trust-region Newton method** (the remark after
[NW, Theorem 4.9][NW]) for local runs: under the hypotheses of
`ConvexAnalysis.IsLocalTrustRegionRun.convergesQSuperlinearly_of_hessian`, with the Hessian `H`
the derivative of `f'` on a ball around `x⋆` and Lipschitz at `x⋆` there
(`‖H y - H x⋆‖ ≤ L ‖y - x⋆‖`), if the steps are the Newton steps whenever `‖p_kᴺ‖ ≤ Δ k / 2`,
then eventually every step is the Newton step and the convergence is Q-quadratic. NW assume
`p k = p_kᴺ` for all large `k` and `H` Lipschitz near `x⋆`. -/
theorem convergesQQuadratically_of_hessian {H : E → E →L[ℝ] E} {ρ L : ℝ}
    (h : IsLocalTrustRegionRun f f' B η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hρ : 0 < ρ)
    (hH : ∀ y ∈ ball xs ρ, HasFDerivAt f' (H y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖H y - H xs‖ ≤ L * ‖y - xs‖) (hfs : f' xs = 0) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k)) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    (hN : ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → p k = pN k) :
    (∀ᶠ k in atTop, x (k + 1) = x k + pN k) ∧ ConvergesQQuadratically x xs := by
  obtain ⟨-, hA, hq⟩ := continuousAt_and_hasStrictFDerivAt_of_norm_sub_le hρ hH hL hfs
  refine h.convergesQQuadratically hη hf hA hfs hμ hAμ hlim ⟨L, ?_⟩ ⟨|L|, hq⟩ hβ hc₁ hdec hp
    hpN hN
  filter_upwards [hBH, hlim (ball_mem_nhds xs hρ)] with k hk hk'
  rw [hk]
  exact hL _ hk'

end IsLocalTrustRegionRun

namespace IsTrustRegionRun

/-- **The trust region becomes inactive** ([NW, Theorem 4.9][NW], first part, for runs of
Algorithm 4.1; here with model Hessians `B k → A`, where `A` is the strict derivative of the
gradient at `x⋆`): under the hypotheses of
`ConvexAnalysis.IsLocalTrustRegionRun.eventually_radius_inactive`, with (4.53) in the form "for
every `ε > 0`, eventually `‖p_kᴺ‖ ≤ Δ k / 2 → ‖p k - p_kᴺ‖ ≤ ε ‖p_kᴺ‖`", eventually
`‖p_kᴺ‖ ≤ Δ k / 2`, `‖p k‖ < Δ k`, every step is taken, and the radius is kept while
`∇f (x k) ≠ 0` (at a zero gradient the step is `0`, its ratio is Lean's `0 / 0 = 0`, and the
radius shrinks; NW's algorithm stops there). -/
theorem eventually_radius_inactive (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hA : HasStrictFDerivAt f' A xs)
    (hfs : f' xs = 0) (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xs)) (hB : Tendsto B atTop (𝓝 A)) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    (hsim : ∀ ε > 0, ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖p k - pN k‖ ≤ ε * ‖pN k‖) :
    ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 ∧ ‖p k‖ < Δ k ∧ x (k + 1) = x k + p k ∧
      (f' (x k) ≠ 0 → Δ (k + 1) = Δ k) := by
  filter_upwards [h.isLocalTrustRegionRun.eventually_radius_inactive hη hf hA hfs hμ hAμ hlim hB
    hβ hc₁ hdec hp hpN (θ := 1 / 2) (by norm_num) (hsim (1 / 2) (by norm_num))] with k hk
  obtain ⟨h1, h2, h3, h4⟩ := hk
  refine ⟨h1, ?_, h2, fun hg ↦ (h4 hg).2⟩
  by_cases hg : f' (x k) = 0
  · rw [h3 hg, norm_zero]
    exact h.radius_pos k
  · exact (h4 hg).1

/-- **Superlinear convergence of the trust-region Newton method** ([NW, Theorem 4.9][NW],
second part, for runs of Algorithm 4.1, with model Hessians `B k → A`): under the hypotheses of
`ConvexAnalysis.IsTrustRegionRun.eventually_radius_inactive`,
`x (k + 1) - x⋆ = o(‖x k - x⋆‖)`. -/
theorem convergesQSuperlinearly (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hA : HasStrictFDerivAt f' A xs)
    (hfs : f' xs = 0) (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xs)) (hB : Tendsto B atTop (𝓝 A)) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    (hsim : ∀ ε > 0, ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖p k - pN k‖ ≤ ε * ‖pN k‖) :
    ConvergesQSuperlinearly x xs :=
  h.isLocalTrustRegionRun.convergesQSuperlinearly hη hf hA hfs hμ hAμ hlim hB hβ hc₁ hdec hp hpN
    hsim

/-- **Quadratic convergence of the trust-region Newton method** (the remark after
[NW, Theorem 4.9][NW], for runs of Algorithm 4.1): the statement of
`ConvexAnalysis.IsLocalTrustRegionRun.convergesQQuadratically`. -/
theorem convergesQQuadratically (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hA : HasStrictFDerivAt f' A xs)
    (hfs : f' xs = 0) (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xs)) (hBq : ∃ C, ∀ᶠ k in atTop, ‖B k - A‖ ≤ C * ‖x k - xs‖)
    (hfq : ∃ C, ∀ᶠ y in 𝓝 xs, ‖f' y - A (y - xs)‖ ≤ C * ‖y - xs‖ ^ 2) (hβ : 0 < β)
    (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    (hN : ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → p k = pN k) :
    (∀ᶠ k in atTop, x (k + 1) = x k + pN k) ∧ ConvergesQQuadratically x xs :=
  h.isLocalTrustRegionRun.convergesQQuadratically hη hf hA hfs hμ hAμ hlim hBq hfq hβ hc₁ hdec
    hp hpN hN

/-- **[NW, Theorem 4.9][NW]** for runs of Algorithm 4.1: under the hypotheses of
`ConvexAnalysis.IsLocalTrustRegionRun.convergesQSuperlinearly_of_hessian`, eventually
`‖p_kᴺ‖ ≤ Δ k / 2`, `‖p k‖ < Δ k` and every step is taken, and the convergence is
Q-superlinear. -/
theorem convergesQSuperlinearly_of_hessian {H : E → E →L[ℝ] E}
    (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hH : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (H y) y) (hHc : ContinuousAt H xs) (hfs : f' xs = 0)
    (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k)) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    (hsim : ∀ ε > 0, ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖p k - pN k‖ ≤ ε * ‖pN k‖) :
    (∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 ∧ ‖p k‖ < Δ k ∧ x (k + 1) = x k + p k) ∧
      ConvergesQSuperlinearly x xs := by
  have hA := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hH hHc
  have hB : Tendsto B atTop (𝓝 (H xs)) :=
    (hHc.tendsto.comp hlim).congr' (hBH.mono fun k hk ↦ hk.symm)
  exact ⟨(h.eventually_radius_inactive hη hf hA hfs hμ hAμ hlim hB hβ hc₁ hdec hp hpN
    hsim).mono fun k hk ↦ ⟨hk.1, hk.2.1, hk.2.2.1⟩,
    h.convergesQSuperlinearly hη hf hA hfs hμ hAμ hlim hB hβ hc₁ hdec hp hpN hsim⟩

/-- **Quadratic convergence of the trust-region Newton method** (the remark after
[NW, Theorem 4.9][NW]) for runs of Algorithm 4.1: the statement of
`ConvexAnalysis.IsLocalTrustRegionRun.convergesQQuadratically_of_hessian`. -/
theorem convergesQQuadratically_of_hessian {H : E → E →L[ℝ] E} {ρ L : ℝ}
    (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hρ : 0 < ρ)
    (hH : ∀ y ∈ ball xs ρ, HasFDerivAt f' (H y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖H y - H xs‖ ≤ L * ‖y - xs‖) (hfs : f' xs = 0) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k)) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    (hN : ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → p k = pN k) :
    (∀ᶠ k in atTop, x (k + 1) = x k + pN k) ∧ ConvergesQQuadratically x xs :=
  h.isLocalTrustRegionRun.convergesQQuadratically_of_hessian hη hf hρ hH hL hfs hμ hAμ hlim hBH
    hβ hc₁ hdec hp hpN hN

end IsTrustRegionRun

end Local

/-! ### Steps that are eventually Newton steps: dogleg steps and exact steps -/

section Steps

variable {c Δ : ℝ} {g p q pB : E} {B : E →L[ℝ] E}

/-- **The Newton step is the only point where the model is at most its minimum**: for symmetric
positive definite `B` with `B q = -g`, `m (p) ≤ m (q)` implies `p = q`. -/
theorem eq_of_quadraticModel_le (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ z ≠ 0, 0 < ⟪B z, z⟫_ℝ) (hq : B q = -g)
    (h : quadraticModel c g B p ≤ quadraticModel c g B q) : p = q := by
  have e := quadraticModel_sub_quadraticModel_of_add_smul_eq (c := c) (lam := 0) hB
    (by simpa using hq) p
  simp only [zero_mul, add_zero, zero_div] at e
  by_contra hne
  have := hpos (p - q) (sub_ne_zero.2 hne)
  linarith

/-- **A dogleg step is the full step when it lies in the trust region** (the remark after
[NW, Theorem 4.9][NW]): for symmetric positive definite `B`, `B p^B = -g` and `‖p^B‖ ≤ Δ`, every
dogleg step is `p^B` (`ConvexAnalysis.isDoglegStep_of_norm_le` shows that `p^B` is one). -/
theorem IsDoglegStep.eq_of_norm_le (h : IsDoglegStep g B pB Δ p)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hpos : ∀ z ≠ 0, 0 < ⟪B z, z⟫_ℝ) (hpB : B pB = -g)
    (hΔ : ‖pB‖ ≤ Δ) : p = pB := by
  obtain ⟨τ, -, rfl, hmin⟩ := h
  have h2 : quadraticModel 0 g B (doglegPath (doglegPU g B) pB τ) ≤ quadraticModel 0 g B pB := by
    simpa using isMinOn_iff.1 hmin 2 ⟨⟨zero_le_two, le_rfl⟩, by rwa [doglegPath_two]⟩
  exact eq_of_quadraticModel_le hB hpos hpB h2

/-- **An exact solution of the subproblem is the Newton step when that lies in the trust
region** (the remark after [NW, Theorem 4.9][NW]): for symmetric positive definite `B`,
`B q = -g` and `‖q‖ ≤ Δ`, every minimizer of the model on the ball of radius `Δ` is `q`. -/
theorem eq_of_isMinOn_closedBall (h : IsMinOn (quadraticModel c g B) (closedBall 0 Δ) p)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hpos : ∀ z ≠ 0, 0 < ⟪B z, z⟫_ℝ) (hq : B q = -g)
    (hΔ : ‖q‖ ≤ Δ) : p = q :=
  eq_of_quadraticModel_le hB hpos hq (isMinOn_iff.1 h q (mem_closedBall_zero_iff.2 hΔ))

end Steps

section LocalSteps

variable [CompleteSpace E] {f : E → ℝ} {f' : E → E} {B : ℕ → E →L[ℝ] E} {Δmax η : ℝ}
  {x p pN : ℕ → E} {Δ : ℕ → ℝ} {xs : E} {μ : ℝ} {H : E → E →L[ℝ] E}

/-- The model Hessians `B k = H (x k)` near a point with `H x⋆ ⪰ μ I` are eventually symmetric,
`μ / 2`-coercive and bounded by `‖H x⋆‖ + 1`. -/
private theorem eventually_hessian (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hH : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (H y) y) (hHc : ContinuousAt H xs)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hμ : 0 < μ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k)) :
    ∀ᶠ k in atTop, (B k : E →ₗ[ℝ] E).IsSymmetric ∧ (∀ z, μ / 2 * ‖z‖ ^ 2 ≤ ⟪B k z, z⟫_ℝ) ∧
      ‖B k‖ ≤ ‖H xs‖ + 1 := by
  have hsym : ∀ᶠ y in 𝓝 xs, (H y : E →ₗ[ℝ] E).IsSymmetric := by
    filter_upwards [hf.eventually_nhds, hH] with y hy hy'
    exact isSymmetric_of_hasFDerivAt_gradient hy hy'
  have hB : Tendsto B atTop (𝓝 (H xs)) :=
    (hHc.tendsto.comp hlim).congr' (hBH.mono fun k hk ↦ hk.symm)
  filter_upwards [hlim.eventually hsym, hBH, eventually_norm_sub_le hB (half_pos hμ),
    eventually_norm_sub_le hB one_pos] with k hk1 hk2 hk3 hk4
  refine ⟨hk2 ▸ hk1, fun z ↦ ?_, ?_⟩
  · have := mul_norm_sq_le_inner_of_norm_sub_le hAμ hk3 z
    linarith
  · calc ‖B k‖ = ‖(B k - H xs) + H xs‖ := by rw [sub_add_cancel]
      _ ≤ ‖B k - H xs‖ + ‖H xs‖ := norm_add_le _ _
      _ ≤ _ := by linarith


namespace IsLocalTrustRegionRun

/-- **Dogleg runs converge quadratically** (the remark after [NW, Theorem 4.9][NW]): under the
hypotheses of `ConvexAnalysis.IsLocalTrustRegionRun.convergesQQuadratically_of_hessian` on `f`,
`H` and `x⋆`, a local trust-region run with `η < 1`, `x k → x⋆`, `B k = H (x k)` and dogleg steps
(`ConvexAnalysis.IsDoglegStep`, with the Newton step `p_kᴺ` as `p^B`) for all large `k`
eventually takes the Newton steps and converges Q-quadratically. Condition (4.20) and the bound
`‖p k‖ ≤ Δ k` hold for dogleg steps, and they are the Newton step once it lies in the trust
region. -/
theorem convergesQQuadratically_of_isDoglegStep {ρ L : ℝ}
    (h : IsLocalTrustRegionRun f f' B η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hρ : 0 < ρ)
    (hH : ∀ y ∈ ball xs ρ, HasFDerivAt f' (H y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖H y - H xs‖ ≤ L * ‖y - xs‖) (hfs : f' xs = 0) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k)) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    (hdog : ∀ᶠ k in atTop, IsDoglegStep (f' (x k)) (B k) (pN k) (Δ k) (p k)) :
    (∀ᶠ k in atTop, x (k + 1) = x k + pN k) ∧ ConvergesQQuadratically x xs := by
  obtain ⟨hHc, -, -⟩ := continuousAt_and_hasStrictFDerivAt_of_norm_sub_le hρ hH hL hfs
  have hev := eventually_hessian hf (eventually_of_mem (ball_mem_nhds xs hρ) hH) hHc hAμ hμ
    hlim hBH
  have hall : ∀ᶠ k in atTop, 1 / 2 * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / (‖H xs‖ + 1)) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k) ∧ ‖p k‖ ≤ 1 * Δ k ∧
      (‖pN k‖ ≤ Δ k / 2 → p k = pN k) := by
    filter_upwards [hev, hpN, hdog, h.radius_nonneg] with k hk hk1 hk2 hΔ
    obtain ⟨hsym, hcoer, hBn⟩ := hk
    have hpsd : ∀ z, 0 ≤ ⟪B k z, z⟫_ℝ := fun z ↦
      (by positivity : (0 : ℝ) ≤ μ / 2 * ‖z‖ ^ 2).trans (hcoer z)
    have hpd : ∀ z ≠ 0, 0 < ⟪B k z, z⟫_ℝ := fun z hz ↦
      (by have := norm_pos_iff.2 hz; positivity : (0 : ℝ) < μ / 2 * ‖z‖ ^ 2).trans_le (hcoer z)
    refine ⟨hk2.decrease hsym hpsd hk1 (inner_apply_self_le_of_norm_le hBn _),
      by rw [one_mul]; exact hk2.norm_le, fun hN ↦ ?_⟩
    exact hk2.eq_of_norm_le hsym hpd hk1 (hN.trans (by linarith))
  exact h.convergesQQuadratically_of_hessian hη hf hρ hH hL hfs hμ hAμ hlim hBH
    (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) (hall.mono fun k hk ↦ hk.1)
    (hall.mono fun k hk ↦ hk.2.1) hpN (hall.mono fun k hk ↦ hk.2.2)

/-- **Runs with exact steps converge quadratically** (the remark after
[NW, Theorem 4.9][NW]): under the hypotheses of
`ConvexAnalysis.IsLocalTrustRegionRun.convergesQQuadratically_of_hessian` on `f`, `H` and `x⋆`,
a local trust-region run with `η < 1`, `x k → x⋆`, `B k = H (x k)` and, for all large `k`, exact
solutions `p k` of the subproblem (4.3) eventually takes the Newton steps,
`H (x k) (x (k + 1) - x k) = -∇f (x k)`, and converges Q-quadratically. -/
theorem convergesQQuadratically_of_isMinOn {ρ L : ℝ}
    (h : IsLocalTrustRegionRun f f' B η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hρ : 0 < ρ)
    (hH : ∀ y ∈ ball xs ρ, HasFDerivAt f' (H y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖H y - H xs‖ ≤ L * ‖y - xs‖) (hfs : f' xs = 0) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k))
    (hmin : ∀ᶠ k in atTop, IsMinOn (quadraticModel (f (x k)) (f' (x k)) (B k))
      (closedBall 0 (Δ k)) (p k) ∧ ‖p k‖ ≤ Δ k) :
    (∀ᶠ k in atTop, B k (x (k + 1) - x k) = -f' (x k)) ∧ ConvergesQQuadratically x xs := by
  obtain ⟨hHc, -, -⟩ := continuousAt_and_hasStrictFDerivAt_of_norm_sub_le hρ hH hL hfs
  have hev := eventually_hessian hf (eventually_of_mem (ball_mem_nhds xs hρ) hH) hHc hAμ hμ
    hlim hBH
  set pN : ℕ → E := fun k ↦ (B k).inverse (-f' (x k))
  have hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k) := by
    filter_upwards [hev] with k hk
    have hinv := isInvertible_of_mul_norm_sq_le_inner (half_pos hμ) hk.2.1
    exact ((hinv.inverse_apply_eq (x := pN k) (y := -f' (x k))).1 rfl).symm
  have hall : ∀ᶠ k in atTop, 1 / 2 * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / (‖H xs‖ + 1)) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k) ∧ ‖p k‖ ≤ 1 * Δ k ∧
      (‖pN k‖ ≤ Δ k / 2 → p k = pN k) := by
    filter_upwards [hev, hpN, hmin, h.radius_nonneg] with k hk hk1 hk2 hΔ
    obtain ⟨hsym, hcoer, hBn⟩ := hk
    have hpd : ∀ z ≠ 0, 0 < ⟪B k z, z⟫_ℝ := fun z hz ↦
      (by have := norm_pos_iff.2 hz; positivity : (0 : ℝ) < μ / 2 * ‖z‖ ^ 2).trans_le (hcoer z)
    refine ⟨decrease_of_isMinOn hΔ (inner_apply_self_le_of_norm_le hBn _) hk2.1,
      by rw [one_mul]; exact hk2.2, fun hN ↦ ?_⟩
    exact eq_of_isMinOn_closedBall hk2.1 hsym hpd hk1 (hN.trans (by linarith))
  obtain ⟨hx, hq⟩ := h.convergesQQuadratically_of_hessian hη hf hρ hH hL hfs hμ hAμ hlim hBH
    (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) (hall.mono fun k hk ↦ hk.1)
    (hall.mono fun k hk ↦ hk.2.1) hpN (hall.mono fun k hk ↦ hk.2.2)
  refine ⟨?_, hq⟩
  filter_upwards [hx, hpN] with k hk hk'
  rw [hk, add_sub_cancel_left, hk']

end IsLocalTrustRegionRun

namespace IsTrustRegionRun

/-- **Dogleg runs converge quadratically** (the remark after [NW, Theorem 4.9][NW]) for runs of
Algorithm 4.1: the statement of
`ConvexAnalysis.IsLocalTrustRegionRun.convergesQQuadratically_of_isDoglegStep`. -/
theorem convergesQQuadratically_of_isDoglegStep {ρ L : ℝ}
    (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hρ : 0 < ρ)
    (hH : ∀ y ∈ ball xs ρ, HasFDerivAt f' (H y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖H y - H xs‖ ≤ L * ‖y - xs‖) (hfs : f' xs = 0) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k)) (hpN : ∀ᶠ k in atTop, B k (pN k) = -f' (x k))
    (hdog : ∀ᶠ k in atTop, IsDoglegStep (f' (x k)) (B k) (pN k) (Δ k) (p k)) :
    (∀ᶠ k in atTop, x (k + 1) = x k + pN k) ∧ ConvergesQQuadratically x xs :=
  h.isLocalTrustRegionRun.convergesQQuadratically_of_isDoglegStep hη hf hρ hH hL hfs hμ hAμ hlim
    hBH hpN hdog

/-- **Runs with exact steps converge quadratically** (the remark after
[NW, Theorem 4.9][NW]) for runs of Algorithm 4.1: the statement of
`ConvexAnalysis.IsLocalTrustRegionRun.convergesQQuadratically_of_isMinOn`. -/
theorem convergesQQuadratically_of_isMinOn {ρ L : ℝ}
    (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hρ : 0 < ρ)
    (hH : ∀ y ∈ ball xs ρ, HasFDerivAt f' (H y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖H y - H xs‖ ≤ L * ‖y - xs‖) (hfs : f' xs = 0) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k))
    (hmin : ∀ᶠ k in atTop, IsMinOn (quadraticModel (f (x k)) (f' (x k)) (B k))
      (closedBall 0 (Δ k)) (p k) ∧ ‖p k‖ ≤ Δ k) :
    (∀ᶠ k in atTop, B k (x (k + 1) - x k) = -f' (x k)) ∧ ConvergesQQuadratically x xs :=
  h.isLocalTrustRegionRun.convergesQQuadratically_of_isMinOn hη hf hρ hH hL hfs hμ hAμ hlim hBH
    hmin

end IsTrustRegionRun

end LocalSteps

/-! ### The Levenberg–Marquardt method and trust-region methods for nonlinear equations -/

section LevenbergMarquardt

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [CompleteSpace E] {r : E → F} {J : E → E →L[ℝ] F} {xs : E} {ρ L : ℝ}

/-- `‖T† v‖ ≤ ‖T‖ ‖v‖`. -/
private theorem norm_adjoint_apply_le (T : E →L[ℝ] F) (v : F) : ‖T.adjoint v‖ ≤ ‖T‖ * ‖v‖ :=
  (T.adjoint.le_opNorm v).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- `γ² ‖z‖² ≤ ⟪T† T z, z⟫` if `γ ‖z‖ ≤ ‖T z‖` and `γ ≥ 0`. -/
private theorem mul_norm_sq_le_inner_adjoint_comp_self {T : E →L[ℝ] F} {γ : ℝ} (hγ : 0 ≤ γ)
    (hT : ∀ z, γ * ‖z‖ ≤ ‖T z‖) (z : E) : γ ^ 2 * ‖z‖ ^ 2 ≤ ⟪(T.adjoint ∘L T) z, z⟫_ℝ := by
  rw [ContinuousLinearMap.comp_apply, inner_adjoint_apply_apply_self, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hγ (norm_nonneg _)) (hT z) 2

omit [CompleteSpace F] [CompleteSpace E] in
/-- Bounds for a Lipschitz `J` near `x⋆`: `‖J y - J x⋆‖ ≤ |L| δ` and `‖J y‖ ≤ ‖J x⋆‖ + |L| δ`
for `‖y - x⋆‖ ≤ δ`. -/
private theorem norm_sub_le_and_norm_le (hρ : 0 < ρ)
    (hJ : ∀ y ∈ ball xs ρ, ∀ z ∈ ball xs ρ, ‖J y - J z‖ ≤ L * ‖y - z‖) {y : E}
    (hy : y ∈ ball xs ρ) {δ : ℝ} (hδ : ‖y - xs‖ ≤ δ) :
    ‖J y - J xs‖ ≤ |L| * δ ∧ ‖J y‖ ≤ ‖J xs‖ + |L| * δ := by
  have h1 : ‖J y - J xs‖ ≤ |L| * δ := (hJ y hy xs (mem_ball_self hρ)).trans
    (mul_le_mul (le_abs_self L) hδ (norm_nonneg _) (abs_nonneg L))
  refine ⟨h1, ?_⟩
  calc ‖J y‖ = ‖(J y - J xs) + J xs‖ := by rw [sub_add_cancel]
    _ ≤ ‖J y - J xs‖ + ‖J xs‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- **The Hessian of a zero-residual least-squares function**: if `r x⋆ = 0` and `J` is the
derivative of `r` and `L`-Lipschitz on `ball x⋆ ρ`, the gradient `y ↦ J (y)† r (y)` of
`‖r‖² / 2` has the strict derivative `J (x⋆)† J (x⋆)` at `x⋆`; the second-order term
`∑ r_j ∇² r_j` of [NW, (10.5)][NW] vanishes there, and no second derivative of `r` is needed. -/
theorem hasStrictFDerivAt_adjoint_apply_of_eq_zero (hρ : 0 < ρ)
    (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hJ : ∀ y ∈ ball xs ρ, ∀ z ∈ ball xs ρ, ‖J y - J z‖ ≤ L * ‖y - z‖) (hrs : r xs = 0) :
    HasStrictFDerivAt (fun y ↦ (J y).adjoint (r y)) ((J xs).adjoint ∘L J xs) xs := by
  set a := ‖J xs‖
  set L' := |L|
  have ha : 0 ≤ a := norm_nonneg _
  have hL' : 0 ≤ L' := abs_nonneg L
  have hL0 : ∀ y ∈ ball xs ρ, ‖J y - J xs‖ ≤ L * ‖y - xs‖ := fun y hy ↦
    hJ y hy xs (mem_ball_self hρ)
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  set K := L' * (3 * a + 2 * L') + 1
  have hK : 0 < K := by positivity
  set δ := min ρ (min 1 (c / K))
  have hδ : 0 < δ := lt_min hρ (lt_min one_pos (div_pos hc hK))
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ * K ≤ c := by
    have : δ ≤ c / K := (min_le_right ρ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hK] at this
  rw [Metric.eventually_nhds_iff_ball]
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  obtain ⟨y, z⟩ := q
  rw [← ball_prod_same] at hq
  have hy : y ∈ ball xs δ := hq.1
  have hz : z ∈ ball xs δ := hq.2
  have hyρ : y ∈ ball xs ρ := ball_subset_ball hδρ hy
  have hzρ : z ∈ ball xs ρ := ball_subset_ball hδρ hz
  have hey : ‖y - xs‖ ≤ δ := (mem_ball_iff_norm.1 hy).le
  have hez : ‖z - xs‖ ≤ δ := (mem_ball_iff_norm.1 hz).le
  simp only
  set d := y - z
  -- the three terms
  have h1 : ‖r y - r z - J xs d‖ ≤ L' * δ * ‖d‖ := by
    have := norm_sub_sub_apply_le_of_norm_sub_le hr hL0 hzρ hyρ
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (max_le hez hey) hL'
  obtain ⟨hJyx, hJy⟩ := norm_sub_le_and_norm_le hρ hJ hyρ hey
  have hrz : ‖r z‖ ≤ (a + L' * δ) * δ := by
    have := norm_sub_sub_apply_le_of_norm_sub_le hr hL0 (mem_ball_self hρ) hzρ
    rw [hrs, sub_zero, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at this
    calc ‖r z‖ = ‖(r z - J xs (z - xs)) + J xs (z - xs)‖ := by rw [sub_add_cancel]
      _ ≤ L' * ‖z - xs‖ * ‖z - xs‖ + a * ‖z - xs‖ :=
          (norm_add_le _ _).trans (add_le_add this ((J xs).le_opNorm _))
      _ ≤ L' * δ * δ + a * δ := by gcongr
      _ = _ := by ring
  have hJyz : ‖J y - J z‖ ≤ L' * ‖d‖ :=
    (hJ y hyρ z hzρ).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  have e : (J y).adjoint (r y) - (J z).adjoint (r z) - ((J xs).adjoint ∘L J xs) d =
      (J y).adjoint (r y - r z - J xs d) + (J y - J z).adjoint (r z) +
        (J y - J xs).adjoint (J xs d) := by
    simp only [map_sub, sub_apply, ContinuousLinearMap.comp_apply]
    abel
  rw [e]
  calc _ ≤ ‖(J y).adjoint (r y - r z - J xs d)‖ + ‖(J y - J z).adjoint (r z)‖ +
        ‖(J y - J xs).adjoint (J xs d)‖ := norm_add₃_le
    _ ≤ (a + L' * δ) * (L' * δ * ‖d‖) + L' * ‖d‖ * ((a + L' * δ) * δ) +
        L' * δ * (a * ‖d‖) := by
        gcongr
        · exact (norm_adjoint_apply_le _ _).trans (mul_le_mul hJy h1 (norm_nonneg _)
            (by positivity))
        · exact (norm_adjoint_apply_le _ _).trans (mul_le_mul hJyz hrz (norm_nonneg _)
            (by positivity))
        · exact (norm_adjoint_apply_le _ _).trans (mul_le_mul hJyx ((J xs).le_opNorm _)
            (norm_nonneg _) (by positivity))
    _ = δ * (L' * (3 * a + 2 * L' * δ)) * ‖d‖ := by ring
    _ ≤ δ * K * ‖d‖ := by
        gcongr
        have : L' * (L' * δ) ≤ L' * L' :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hL' hδ1) hL'
        simp only [K]
        linarith
    _ ≤ c * ‖d‖ := by gcongr

/-- The gradient `y ↦ J (y)† r (y)` of `‖r‖² / 2` is within `C ‖y - x⋆‖²` of its linearization
`J x⋆† J x⋆ (y - x⋆)` near a zero `x⋆` of `r`, with `C = (‖J x⋆‖ + |L| ρ) |L| + |L| ‖J x⋆‖`. -/
private theorem eventually_norm_adjoint_apply_sub_le (hρ : 0 < ρ)
    (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hJ : ∀ y ∈ ball xs ρ, ∀ z ∈ ball xs ρ, ‖J y - J z‖ ≤ L * ‖y - z‖) (hrs : r xs = 0) :
    ∀ᶠ y in 𝓝 xs, ‖(J y).adjoint (r y) - ((J xs).adjoint ∘L J xs) (y - xs)‖ ≤
      ((‖J xs‖ + |L| * ρ) * |L| + |L| * ‖J xs‖) * ‖y - xs‖ ^ 2 := by
  have hL0 : ∀ y ∈ ball xs ρ, ‖J y - J xs‖ ≤ L * ‖y - xs‖ := fun y hy ↦
    hJ y hy xs (mem_ball_self hρ)
  filter_upwards [ball_mem_nhds xs hρ] with y hy
  have h1 := norm_sub_sub_apply_le_of_norm_sub_le hr hL0 (mem_ball_self hρ) hy
  rw [hrs, sub_zero, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at h1
  have hJy := (norm_sub_le_and_norm_le hρ hJ hy (mem_ball_iff_norm.1 hy).le).2
  have hJyx := (norm_sub_le_and_norm_le hρ hJ hy le_rfl).1
  have e : (J y).adjoint (r y) - ((J xs).adjoint ∘L J xs) (y - xs) =
      (J y).adjoint (r y - J xs (y - xs)) + (J y - J xs).adjoint (J xs (y - xs)) := by
    simp only [map_sub, sub_apply, ContinuousLinearMap.comp_apply]
    abel
  rw [e]
  calc _ ≤ ‖(J y).adjoint (r y - J xs (y - xs))‖ + ‖(J y - J xs).adjoint (J xs (y - xs))‖ :=
        norm_add_le _ _
    _ ≤ (‖J xs‖ + |L| * ρ) * (|L| * ‖y - xs‖ * ‖y - xs‖) +
        |L| * ‖y - xs‖ * (‖J xs‖ * ‖y - xs‖) := by
        gcongr
        · exact (norm_adjoint_apply_le _ _).trans (mul_le_mul hJy h1 (norm_nonneg _)
            (by positivity))
        · exact (norm_adjoint_apply_le _ _).trans (mul_le_mul hJyx ((J xs).le_opNorm _)
            (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- The model Hessians `J (x k)† J (x k)` of the Levenberg–Marquardt method near a point `x⋆`
where `J` is Lipschitz and `γ ‖z‖ ≤ ‖J x⋆ z‖`: eventually `‖J (x k)‖ ≤ ‖J x⋆‖ + |L| ρ`,
`‖J (x k)† J (x k) - J x⋆† J x⋆‖ ≤ |L| (2 ‖J x⋆‖ + |L| ρ) ‖x k - x⋆‖` and
`γ² / 2 ‖z‖² ≤ ⟪J (x k)† J (x k) z, z⟫`. -/
private theorem eventually_adjoint_comp_self {x : ℕ → E} {γJ : ℝ} (hρ : 0 < ρ)
    (hJ : ∀ y ∈ ball xs ρ, ∀ z ∈ ball xs ρ, ‖J y - J z‖ ≤ L * ‖y - z‖)
    (hJγ : ∀ z, γJ * ‖z‖ ≤ ‖J xs z‖) (hγ : 0 < γJ) (hlim : Tendsto x atTop (𝓝 xs)) :
    ∀ᶠ k in atTop, ‖J (x k)‖ ≤ ‖J xs‖ + |L| * ρ ∧
      ‖(J (x k)).adjoint ∘L J (x k) - (J xs).adjoint ∘L J xs‖ ≤
        |L| * (2 * ‖J xs‖ + |L| * ρ) * ‖x k - xs‖ ∧
      ∀ z, γJ ^ 2 / 2 * ‖z‖ ^ 2 ≤ ⟪((J (x k)).adjoint ∘L J (x k)) z, z⟫_ℝ := by
  set a := ‖J xs‖
  set C := |L| * (2 * a + |L| * ρ)
  have hC : 0 ≤ C := by positivity
  have hsmall : ∀ᶠ k in atTop, C * ‖x k - xs‖ ≤ γJ ^ 2 / 2 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul C
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hlim (ball_mem_nhds xs hρ), hsmall] with k hk hk'
  have hk : x k ∈ ball xs ρ := hk
  have hJx := (norm_sub_le_and_norm_le hρ hJ hk le_rfl).1
  have hn := (norm_sub_le_and_norm_le hρ hJ hk (mem_ball_iff_norm.1 hk).le).2
  have hdiff : ‖(J (x k)).adjoint ∘L J (x k) - (J xs).adjoint ∘L J xs‖ ≤ C * ‖x k - xs‖ := by
    have e : (J (x k)).adjoint ∘L J (x k) - (J xs).adjoint ∘L J xs =
        (J (x k)).adjoint ∘L (J (x k) - J xs) + (J (x k) - J xs).adjoint ∘L J xs := by
      rw [ContinuousLinearMap.comp_sub, map_sub, ContinuousLinearMap.sub_comp]
      abel
    rw [e]
    calc _ ≤ ‖(J (x k)).adjoint ∘L (J (x k) - J xs)‖ + ‖(J (x k) - J xs).adjoint ∘L J xs‖ :=
          norm_add_le _ _
      _ ≤ ‖J (x k)‖ * ‖J (x k) - J xs‖ + ‖J (x k) - J xs‖ * a := by
          gcongr
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq
              (by rw [LinearIsometryEquiv.norm_map])
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq
              (by rw [LinearIsometryEquiv.norm_map])
      _ ≤ (a + |L| * ρ) * (|L| * ‖x k - xs‖) + |L| * ‖x k - xs‖ * a := by
          gcongr
      _ = C * ‖x k - xs‖ := by ring
  refine ⟨hn, hdiff, fun z ↦ ?_⟩
  have := mul_norm_sq_le_inner_of_norm_sub_le
    (mul_norm_sq_le_inner_adjoint_comp_self hγ.le hJγ) (hdiff.trans hk') z
  linarith

/-- **Local quadratic convergence of the Levenberg–Marquardt method for zero residuals** (the
local convergence claimed in [NW, Section 10.3][NW], from [NW, Theorem 4.9][NW]): let `r x⋆ = 0`,
let `J` be the derivative of `r` and Lipschitz on `ball x⋆ ρ`, and let `J x⋆` have full rank,
`γJ ‖z‖ ≤ ‖J x⋆ z‖` with `γJ > 0`. A local trust-region run
(`ConvexAnalysis.IsLocalTrustRegionRun`, for instance a run of Algorithm 4.1) for `‖r‖² / 2`
with the model Hessians `J (x k)† J (x k)` (10.32), `η < 1`, `x k → x⋆`, and for all large `k`
steps with the decrease (10.42) (with `β²` in place of `‖J k† J k‖`) and `‖p k‖ ≤ γ Δ k` that are
the Gauss–Newton steps (10.23) whenever these satisfy `‖p_kᴳᴺ‖ ≤ Δ k / 2`, eventually takes the
Gauss–Newton steps and converges Q-quadratically. NW say that near a solution where `J† J`
dominates the Hessian "the trust region becomes inactive and the algorithm takes Gauss–Newton
steps", with the rate of (10.30); for zero residuals this rate is quadratic. -/
theorem levenbergMarquardt_convergesQQuadratically {x p pN : ℕ → E} {Δ : ℕ → ℝ}
    {η β c₁ γ γJ : ℝ}
    (h : IsLocalTrustRegionRun (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y))
      (fun k ↦ (J (x k)).adjoint ∘L J (x k)) η x p Δ) (hη : η < 1)
    (hρ : 0 < ρ) (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hJ : ∀ y ∈ ball xs ρ, ∀ z ∈ ball xs ρ, ‖J y - J z‖ ≤ L * ‖y - z‖) (hrs : r xs = 0)
    (hγ : 0 < γJ) (hJγ : ∀ z, γJ * ‖z‖ ≤ ‖J xs z‖) (hlim : Tendsto x atTop (𝓝 xs))
    (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖(J (x k)).adjoint (r (x k))‖ *
      min (Δ k) (‖(J (x k)).adjoint (r (x k))‖ / β ^ 2) ≤
        (‖r (x k)‖ ^ 2 - ‖J (x k) (p k) + r (x k)‖ ^ 2) / 2)
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k)
    (hpN : ∀ᶠ k in atTop,
      (J (x k)).adjoint (J (x k) (pN k)) = -(J (x k)).adjoint (r (x k)))
    (hN : ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → p k = pN k) :
    (∀ᶠ k in atTop, x (k + 1) = x k + pN k) ∧ ConvergesQQuadratically x xs := by
  have hev := eventually_adjoint_comp_self hρ hJ hJγ hγ hlim
  refine h.convergesQQuadratically (A := (J xs).adjoint ∘L J xs) (μ := γJ ^ 2)
    (β := β ^ 2) (c₁ := c₁) (γ := γ) hη
    (eventually_of_mem (ball_mem_nhds xs hρ) fun y hy ↦ hasGradientAt_norm_sq_div_two (hr y hy))
    (hasStrictFDerivAt_adjoint_apply_of_eq_zero hρ hr hJ hrs) (by simp [hrs]) (by positivity)
    (mul_norm_sq_le_inner_adjoint_comp_self hγ.le hJγ) hlim ⟨_, hev.mono fun k hk ↦ hk.2.1⟩
    ⟨_, eventually_norm_adjoint_apply_sub_le hρ hr hJ hrs⟩ (by positivity) hc₁ ?_ hp
    (hpN.mono fun k hk ↦ by rw [ContinuousLinearMap.comp_apply]; exact hk) hN
  filter_upwards [hdec] with k hk
  rw [quadraticModel_zero, quadraticModel_adjoint_comp_self]
  linarith

/-- **Local superlinear convergence of the Levenberg–Marquardt method with inexact steps for
zero residuals**: under the hypotheses of
`ConvexAnalysis.levenbergMarquardt_convergesQQuadratically` on `r`, `J`, `x⋆` and the run, with
the decrease (10.42) and `‖p k‖ ≤ γ Δ k`, if the steps are
close to the Gauss–Newton steps in the sense of (4.53) (for every `ε > 0`, eventually
`‖p_kᴳᴺ‖ ≤ Δ k / 2 → ‖p k - p_kᴳᴺ‖ ≤ ε ‖p_kᴳᴺ‖`), the convergence is Q-superlinear. -/
theorem levenbergMarquardt_convergesQSuperlinearly {x p pN : ℕ → E} {Δ : ℕ → ℝ}
    {η β c₁ γ γJ : ℝ}
    (h : IsLocalTrustRegionRun (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y))
      (fun k ↦ (J (x k)).adjoint ∘L J (x k)) η x p Δ) (hη : η < 1)
    (hρ : 0 < ρ) (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hJ : ∀ y ∈ ball xs ρ, ∀ z ∈ ball xs ρ, ‖J y - J z‖ ≤ L * ‖y - z‖) (hrs : r xs = 0)
    (hγ : 0 < γJ) (hJγ : ∀ z, γJ * ‖z‖ ≤ ‖J xs z‖) (hlim : Tendsto x atTop (𝓝 xs))
    (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hdec : ∀ᶠ k in atTop, c₁ * ‖(J (x k)).adjoint (r (x k))‖ *
      min (Δ k) (‖(J (x k)).adjoint (r (x k))‖ / β ^ 2) ≤
        (‖r (x k)‖ ^ 2 - ‖J (x k) (p k) + r (x k)‖ ^ 2) / 2)
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ γ * Δ k)
    (hpN : ∀ᶠ k in atTop,
      (J (x k)).adjoint (J (x k) (pN k)) = -(J (x k)).adjoint (r (x k)))
    (hsim : ∀ ε > 0, ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖p k - pN k‖ ≤ ε * ‖pN k‖) :
    ConvergesQSuperlinearly x xs := by
  have hev := eventually_adjoint_comp_self hρ hJ hJγ hγ hlim
  refine h.convergesQSuperlinearly (A := (J xs).adjoint ∘L J xs) (μ := γJ ^ 2)
    (β := β ^ 2) (c₁ := c₁) (γ := γ) hη
    (eventually_of_mem (ball_mem_nhds xs hρ) fun y hy ↦ hasGradientAt_norm_sq_div_two (hr y hy))
    (hasStrictFDerivAt_adjoint_apply_of_eq_zero hρ hr hJ hrs) (by simp [hrs]) (by positivity)
    (mul_norm_sq_le_inner_adjoint_comp_self hγ.le hJγ) hlim
    (tendsto_of_norm_sub_le hlim (hev.mono fun k hk ↦ hk.2.1)) (by positivity) hc₁ ?_ hp
    (hpN.mono fun k hk ↦ by rw [ContinuousLinearMap.comp_apply]; exact hk) hsim
  filter_upwards [hdec] with k hk
  rw [quadraticModel_zero, quadraticModel_adjoint_comp_self]
  linarith

/-- **[NW, Theorem 11.8][NW] for least squares**: local quadratic convergence of the
Levenberg–Marquardt method with exact steps for zero residuals. Under the hypotheses of
`ConvexAnalysis.levenbergMarquardt_convergesQQuadratically` on `r`, `J`, `x⋆` and the run, if for
all large `k` the step `p k` solves the subproblem (10.31) exactly, then eventually every step is
the Gauss–Newton step, `J† J (x (k + 1) - x k) = -J† r`, and the convergence is Q-quadratic.
NW state Theorem 11.8 for `r : ℝⁿ → ℝⁿ` with `J x⋆` nonsingular
(`ConvexAnalysis.nonlinearEquations_convergesQQuadratically_of_isMinOn`). -/
theorem levenbergMarquardt_convergesQQuadratically_of_isMinOn {x p : ℕ → E} {Δ : ℕ → ℝ}
    {η γJ : ℝ}
    (h : IsLocalTrustRegionRun (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y))
      (fun k ↦ (J (x k)).adjoint ∘L J (x k)) η x p Δ) (hη : η < 1)
    (hρ : 0 < ρ) (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hJ : ∀ y ∈ ball xs ρ, ∀ z ∈ ball xs ρ, ‖J y - J z‖ ≤ L * ‖y - z‖) (hrs : r xs = 0)
    (hγ : 0 < γJ) (hJγ : ∀ z, γJ * ‖z‖ ≤ ‖J xs z‖) (hlim : Tendsto x atTop (𝓝 xs))
    (hmin : ∀ᶠ k in atTop, IsMinOn (fun q ↦ ‖J (x k) q + r (x k)‖ ^ 2) (closedBall 0 (Δ k))
      (p k) ∧ ‖p k‖ ≤ Δ k) :
    (∀ᶠ k in atTop, (J (x k)).adjoint (J (x k) (x (k + 1) - x k)) =
      -(J (x k)).adjoint (r (x k))) ∧ ConvergesQQuadratically x xs := by
  have hev := eventually_adjoint_comp_self hρ hJ hJγ hγ hlim
  set β := ‖J xs‖ + |L| * ρ + 1
  have hβ : 0 < β := by positivity
  set pN : ℕ → E := fun k ↦
    ((J (x k)).adjoint ∘L J (x k)).inverse (-(J (x k)).adjoint (r (x k)))
  have hpN : ∀ᶠ k in atTop,
      (J (x k)).adjoint (J (x k) (pN k)) = -(J (x k)).adjoint (r (x k)) := by
    filter_upwards [hev] with k hk
    have hinv := isInvertible_of_mul_norm_sq_le_inner (by positivity) hk.2.2
    exact ((hinv.inverse_apply_eq (x := pN k) (y := -(J (x k)).adjoint (r (x k)))).1 rfl).symm
  have hall : ∀ᶠ k in atTop, 1 / 2 * ‖(J (x k)).adjoint (r (x k))‖ *
      min (Δ k) (‖(J (x k)).adjoint (r (x k))‖ / β ^ 2) ≤
        (‖r (x k)‖ ^ 2 - ‖J (x k) (p k) + r (x k)‖ ^ 2) / 2 ∧ ‖p k‖ ≤ 1 * Δ k ∧
      (‖pN k‖ ≤ Δ k / 2 → p k = pN k) := by
    filter_upwards [hev, hpN, hmin, h.radius_nonneg] with k hk hk1 hk2 hΔ
    obtain ⟨hn, -, hcoer⟩ := hk
    refine ⟨levenbergMarquardt_decrease_of_isMinOn hΔ (by linarith) hk2.1,
      by rw [one_mul]; exact hk2.2, fun hN ↦ ?_⟩
    have hpd : ∀ z ≠ 0, 0 < ⟪((J (x k)).adjoint ∘L J (x k)) z, z⟫_ℝ := fun z hz ↦
      (by have := norm_pos_iff.2 hz; positivity : (0 : ℝ) < γJ ^ 2 / 2 * ‖z‖ ^ 2).trans_le
        (hcoer z)
    refine eq_of_quadraticModel_le (c := ‖r (x k)‖ ^ 2 / 2) (isSymmetric_adjoint_comp_self _)
      hpd (by rw [ContinuousLinearMap.comp_apply]; exact hk1) ?_
    rw [quadraticModel_adjoint_comp_self, quadraticModel_adjoint_comp_self]
    have := isMinOn_iff.1 hk2.1 (pN k) (mem_closedBall_zero_iff.2 (hN.trans (by linarith)))
    linarith
  obtain ⟨hx, hq⟩ := levenbergMarquardt_convergesQQuadratically h hη hρ hr hJ hrs hγ hJγ hlim hβ
    (by norm_num : (0 : ℝ) < 1 / 2) (hall.mono fun k hk ↦ hk.1) (hall.mono fun k hk ↦ hk.2.1)
    hpN (hall.mono fun k hk ↦ hk.2.2)
  refine ⟨?_, hq⟩
  filter_upwards [hx, hpN] with k hk hk'
  rw [hk, add_sub_cancel_left, hk']

/-- A run of the **trust-region method for nonlinear equations** [NW, Algorithm 11.5][NW] (here
for `r : E → F`, which covers least squares as well) with radius bound `Δmax` and acceptance
parameter `η`: iterates `x`, steps `p`, radii `Δ`, `Δ 0 ∈ (0, Δmax)`. With `ρ k` the ratio
(11.47) of `‖r‖² / 2` and the model `‖r (x k) + J (x k) p‖² / 2` (written as the quadratic model
with gradient `J (x k)† r (x k)` and Hessian `J (x k)† J (x k)`,
`ConvexAnalysis.quadraticModel_adjoint_comp_self`), the radius is set to `‖p k‖ / 4` if
`ρ k < 1/4`, to `min (2 Δ k) Δmax` if `ρ k > 3/4` and `‖p k‖ = Δ k`, and kept otherwise; the step
is taken iff `ρ k > η`. It differs from Algorithm 4.1 (`ConvexAnalysis.IsTrustRegionRun`) only
in the shrink rule. How the steps are computed is not part of the run. -/
structure IsEquationTrustRegionRun (r : E → F) (J : E → E →L[ℝ] F) (Δmax η : ℝ) (x p : ℕ → E)
    (Δ : ℕ → ℝ) : Prop where
  /-- The initial radius is positive. -/
  radius_zero_pos : 0 < Δ 0
  /-- The initial radius is below the bound `Δmax`. -/
  radius_zero_lt : Δ 0 < Δmax
  /-- The radius update of Algorithm 11.5. -/
  radius_succ : ∀ k, Δ (k + 1) =
    if reductionRatio (fun y ↦ ‖r y‖ ^ 2 / 2) ((J (x k)).adjoint (r (x k)))
        ((J (x k)).adjoint ∘L J (x k)) (x k) (p k) < 1 / 4 then ‖p k‖ / 4
    else if 3 / 4 < reductionRatio (fun y ↦ ‖r y‖ ^ 2 / 2) ((J (x k)).adjoint (r (x k)))
        ((J (x k)).adjoint ∘L J (x k)) (x k) (p k) ∧ ‖p k‖ = Δ k then min (2 * Δ k) Δmax
    else Δ k
  /-- The step is taken iff `ρ k > η`. -/
  step_succ : ∀ k, x (k + 1) =
    if η < reductionRatio (fun y ↦ ‖r y‖ ^ 2 / 2) ((J (x k)).adjoint (r (x k)))
        ((J (x k)).adjoint ∘L J (x k)) (x k) (p k) then x k + p k else x k

namespace IsEquationTrustRegionRun

variable {Δmax η : ℝ} {x p : ℕ → E} {Δ : ℕ → ℝ}

/-- The radii of a run of Algorithm 11.5 are nonnegative. -/
theorem radius_nonneg (h : IsEquationTrustRegionRun r J Δmax η x p Δ) (k : ℕ) : 0 ≤ Δ k := by
  induction k with
  | zero => exact h.radius_zero_pos.le
  | succ k ih =>
    rw [h.radius_succ k]
    split_ifs
    · positivity
    · exact le_min (by linarith) (h.radius_zero_pos.trans h.radius_zero_lt).le
    · exact ih

/-- **A run of Algorithm 11.5 is a local trust-region run** if its steps eventually lie in the
trust region and it converges to a zero `x⋆` of `r`. Positive radii where `J† r ≠ 0`: a zero
radius forces zero steps and a fixed iterate from then on, so the iterate is `x⋆`. The radius is
not reduced if `ρ k ≥ 1/4`: either the radii eventually stay at most `Δmax`, or the doubling
branch never applies. -/
theorem isLocalTrustRegionRun (h : IsEquationTrustRegionRun r J Δmax η x p Δ)
    (hp : ∀ᶠ k in atTop, ‖p k‖ ≤ Δ k) (hlim : Tendsto x atTop (𝓝 xs)) (hrs : r xs = 0) :
    IsLocalTrustRegionRun (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y))
      (fun k ↦ (J (x k)).adjoint ∘L J (x k)) η x p Δ := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hp
  -- a zero radius stays zero, with a fixed iterate
  have hstuck : ∀ k ≥ K, Δ k = 0 → Δ (k + 1) = 0 ∧ x (k + 1) = x k := by
    intro k hk h0
    have hpk : p k = 0 := norm_le_zero_iff.1 ((hK k hk).trans h0.le)
    refine ⟨?_, ?_⟩
    · rw [h.radius_succ k, hpk]
      norm_num [reductionRatio]
    · rw [h.step_succ k, hpk, add_zero, ite_self]
  have hpos : ∀ᶠ k in atTop, (J (x k)).adjoint (r (x k)) ≠ 0 → 0 < Δ k := by
    filter_upwards [eventually_ge_atTop K] with k hk hg
    refine lt_of_le_of_ne (h.radius_nonneg k) fun h0 ↦ hg ?_
    have hall : ∀ j ≥ k, Δ j = 0 ∧ x j = x k := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact ⟨h0.symm, rfl⟩
      | succ j hj ih =>
        obtain ⟨h1, h2⟩ := hstuck j (hk.trans hj) ih.1
        exact ⟨h1, h2.trans ih.2⟩
    have hx : x k = xs := tendsto_nhds_unique (tendsto_const_nhds.congr'
      ((eventually_ge_atTop k).mono fun j hj ↦ (hall j hj).2.symm)) hlim
    rw [hx, hrs, map_zero]
  -- the radii are not reduced if `ρ k ≥ 1/4`
  have hgrow : ∀ᶠ k in atTop, ¬ reductionRatio (fun y ↦ ‖r y‖ ^ 2 / 2)
      ((J (x k)).adjoint (r (x k))) ((J (x k)).adjoint ∘L J (x k)) (x k) (p k) < 1 / 4 →
      Δ k ≤ Δ (k + 1) := by
    by_cases hex : ∃ j ≥ K, Δ j ≤ Δmax
    · obtain ⟨j, hj, hj'⟩ := hex
      have hall : ∀ k ≥ j, Δ k ≤ Δmax := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact hj'
        | succ k hk ih =>
          rw [h.radius_succ k]
          split_ifs
          · linarith [hK k (hj.trans hk), h.radius_nonneg k]
          · exact min_le_right _ _
          · exact ih
      filter_upwards [eventually_ge_atTop j] with k hk h1
      rw [h.radius_succ k]
      split_ifs
      · exact le_min (by linarith [h.radius_nonneg k]) (hall k hk)
      · exact le_rfl
    · push Not at hex
      filter_upwards [eventually_ge_atTop K] with k hk h1
      have e := h.radius_succ k
      split_ifs at e
      · have := hex (k + 1) (by omega)
        rw [e] at this
        exact absurd this (not_lt.2 (min_le_right _ _))
      · exact e.ge
  exact
  { radius_nonneg := Eventually.of_forall h.radius_nonneg
    radius_pos := hpos
    step_succ := Eventually.of_forall h.step_succ
    le_radius_succ := hgrow
    radius_succ_eq := Eventually.of_forall fun k h1 hne ↦ by
      rw [h.radius_succ k]
      split_ifs with h3
      · exact absurd h3.2 hne
      · rfl }

end IsEquationTrustRegionRun

end LevenbergMarquardt

section NonlinearEquations

variable [CompleteSpace E] {r : E → E} {J : E → E →L[ℝ] E} {xs : E} {ρ L : ℝ}

/-- **[NW, Theorem 11.8][NW]** for local runs: local quadratic convergence of trust-region
methods for nonlinear equations. Let `r x⋆ = 0`, let `J` be the derivative of `r` and Lipschitz
on `ball x⋆ ρ`, and let `J x⋆` be invertible. A local trust-region run
(`ConvexAnalysis.IsLocalTrustRegionRun`) for `‖r‖² / 2` with the model
`‖r (x k) + J (x k) p‖² / 2` of [NW, Section 11.2][NW], `η < 1` and `x k → x⋆`, whose steps
solve the subproblem (11.46) exactly for all large `k`, eventually takes Newton steps
`J (x k) (x (k + 1) - x k) = -r (x k)` and converges Q-quadratically. Runs of NW's
Algorithm 11.5 are covered by
`ConvexAnalysis.IsEquationTrustRegionRun.convergesQQuadratically_of_isMinOn`, runs of
Algorithm 4.1 by `ConvexAnalysis.IsTrustRegionRun.isLocalTrustRegionRun`. The convergence
`x k → x⋆` is a hypothesis, as in NW. -/
theorem nonlinearEquations_convergesQQuadratically_of_isMinOn {x p : ℕ → E} {Δ : ℕ → ℝ}
    {η : ℝ}
    (h : IsLocalTrustRegionRun (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y))
      (fun k ↦ (J (x k)).adjoint ∘L J (x k)) η x p Δ) (hη : η < 1)
    (hρ : 0 < ρ) (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hJ : ∀ y ∈ ball xs ρ, ∀ z ∈ ball xs ρ, ‖J y - J z‖ ≤ L * ‖y - z‖) (hrs : r xs = 0)
    (hJs : (J xs).IsInvertible) (hlim : Tendsto x atTop (𝓝 xs))
    (hmin : ∀ᶠ k in atTop, IsMinOn (fun q ↦ ‖J (x k) q + r (x k)‖ ^ 2) (closedBall 0 (Δ k))
      (p k) ∧ ‖p k‖ ≤ Δ k) :
    (∀ᶠ k in atTop, J (x k) (x (k + 1) - x k) = -r (x k)) ∧ ConvergesQQuadratically x xs := by
  set T := (J xs).inverse
  have hγ : 0 < 1 / (‖T‖ + 1) := by positivity
  have hJγ : ∀ z, 1 / (‖T‖ + 1) * ‖z‖ ≤ ‖J xs z‖ := fun z ↦ by
    have hz : T (J xs z) = z := (hJs.inverse_apply_eq).2 rfl
    have : ‖z‖ ≤ (‖T‖ + 1) * ‖J xs z‖ := by
      calc ‖z‖ = ‖T (J xs z)‖ := by rw [hz]
        _ ≤ ‖T‖ * ‖J xs z‖ := T.le_opNorm _
        _ ≤ _ := by nlinarith [norm_nonneg (J xs z)]
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact this
  obtain ⟨hx, hq⟩ := levenbergMarquardt_convergesQQuadratically_of_isMinOn h hη hρ hr hJ hrs hγ
    hJγ hlim hmin
  refine ⟨?_, hq⟩
  have hJc := (continuousAt_and_hasStrictFDerivAt_of_norm_sub_le hρ hr
    (fun y hy ↦ hJ y hy xs (mem_ball_self hρ)) hrs).1
  have hinv := hlim.eventually (eventually_isInvertible_and_norm_le (hr xs (mem_ball_self hρ))
    hrs hJc hJs one_pos)
  filter_upwards [hx, hinv] with k hk hk'
  set v := J (x k) (x (k + 1) - x k) + r (x k)
  have hv : (J (x k)).adjoint v = 0 := by
    simp only [v, map_add, hk, neg_add_cancel]
  have hw : J (x k) ((J (x k)).inverse v) = v := ((hk'.1.inverse_apply_eq).1 rfl).symm
  have : ⟪v, v⟫_ℝ = 0 := by
    calc ⟪v, v⟫_ℝ = ⟪v, J (x k) ((J (x k)).inverse v)⟫_ℝ := by rw [hw]
      _ = 0 := by rw [← ContinuousLinearMap.adjoint_inner_left, hv, inner_zero_left]
  rw [← add_eq_zero_iff_eq_neg]
  exact inner_self_eq_zero.1 this

/-- **[NW, Theorem 11.8][NW]**: local quadratic convergence of NW's Algorithm 11.5, the
trust-region method for nonlinear equations. Let `r x⋆ = 0`, let `J` be the derivative of `r` and
Lipschitz on `ball x⋆ ρ`, and let `J x⋆` be invertible. A run of Algorithm 11.5 with `η < 1` and
`x k → x⋆` whose steps solve the subproblem (11.46) exactly for all large `k` eventually takes
Newton steps `J (x k) (x (k + 1) - x k) = -r (x k)` and converges Q-quadratically. The
convergence `x k → x⋆` is a hypothesis, as in NW. -/
theorem IsEquationTrustRegionRun.convergesQQuadratically_of_isMinOn {x p : ℕ → E} {Δ : ℕ → ℝ}
    {Δmax η : ℝ} (h : IsEquationTrustRegionRun r J Δmax η x p Δ) (hη : η < 1)
    (hρ : 0 < ρ) (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hJ : ∀ y ∈ ball xs ρ, ∀ z ∈ ball xs ρ, ‖J y - J z‖ ≤ L * ‖y - z‖) (hrs : r xs = 0)
    (hJs : (J xs).IsInvertible) (hlim : Tendsto x atTop (𝓝 xs))
    (hmin : ∀ᶠ k in atTop, IsMinOn (fun q ↦ ‖J (x k) q + r (x k)‖ ^ 2) (closedBall 0 (Δ k))
      (p k) ∧ ‖p k‖ ≤ Δ k) :
    (∀ᶠ k in atTop, J (x k) (x (k + 1) - x k) = -r (x k)) ∧ ConvergesQQuadratically x xs :=
  nonlinearEquations_convergesQQuadratically_of_isMinOn
    (h.isLocalTrustRegionRun (hmin.mono fun _ hk ↦ hk.2) hlim hrs) hη hρ hr hJ hrs hJs hlim hmin

end NonlinearEquations

end ConvexAnalysis
