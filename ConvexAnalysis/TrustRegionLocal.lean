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
satisfies the second-order sufficient conditions, a run of Algorithm 4.1 whose steps achieve the
Cauchy decrease (4.20) and are asymptotically similar to Newton steps eventually has an inactive
trust region and converges Q-superlinearly [NW, Theorem 4.9][NW]; with a Lipschitz Hessian and
Newton steps, Q-quadratically, and this holds for dogleg steps and for exact solutions of the
subproblem (the remarks after Theorem 4.9). Applied to `‖r‖² / 2`, it gives the local quadratic
convergence of the Levenberg–Marquardt method for zero residuals [NW, Section 10.3][NW] and of the
trust-region method for nonlinear equations [NW, Theorem 11.8][NW].

## Main statements

* `ConvexAnalysis.IsTrustRegionRun.eventually_radius_inactive`,
  `ConvexAnalysis.IsTrustRegionRun.convergesQSuperlinearly`,
  `ConvexAnalysis.IsTrustRegionRun.convergesQQuadratically`: the general theorems, with model
  Hessians `B k` converging to the strict derivative `A` of the gradient at `x⋆`.
* `ConvexAnalysis.IsTrustRegionRun.convergesQSuperlinearly_of_hessian`: **[NW, Theorem 4.9]**,
  with the Hessian only continuous at `x⋆`.
* `ConvexAnalysis.IsTrustRegionRun.convergesQQuadratically_of_hessian`: the **quadratic rate**
  when the steps are the Newton steps once these lie well inside the trust region.
* `ConvexAnalysis.IsDoglegStep.eq_of_norm_le`, `ConvexAnalysis.eq_of_isMinOn_closedBall`: dogleg
  steps and exact steps are the Newton step when it lies in the trust region (positive definite
  `B`).
* `ConvexAnalysis.IsTrustRegionRun.convergesQQuadratically_of_isDoglegStep`,
  `ConvexAnalysis.IsTrustRegionRun.convergesQQuadratically_of_isMinOn`: **dogleg runs and runs
  with exact steps converge quadratically**.
* `ConvexAnalysis.hasStrictFDerivAt_adjoint_apply`: at a zero residual, the gradient `J† r` of
  `‖r‖² / 2` has the strict derivative `J† J`.
* `ConvexAnalysis.levenbergMarquardt_convergesQQuadratically`,
  `ConvexAnalysis.levenbergMarquardt_convergesQQuadratically_of_isMinOn`: **local quadratic
  convergence of the Levenberg–Marquardt method** for zero residuals and `J x⋆` of full rank,
  with inexact and with exact steps.
* `ConvexAnalysis.trustRegion_convergesQQuadratically_of_isMinOn`: **[NW, Theorem 11.8]**.

## Implementation notes

The model error `|f (x k + p k) - m_k (p k)|` must be `o(‖p k‖²)` along steps `p k → 0` of
arbitrary direction; this needs the strict derivative of the gradient at `x⋆`
(`ConvexAnalysis.eventually_abs_sub_quadraticModel_le`), which a Hessian continuous at `x⋆`
provides (`hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt`). The proofs avoid Taylor's formula
with the integral remainder: with predicted reductions `≥ c ‖p k‖²` the ratios tend to `1`
(`ConvexAnalysis.IsTrustRegionRun.eventually_of_abs_sub_quadraticModel_le`), so eventually every
step is taken and the radius never shrinks, while the Newton steps tend to `0`. The Newton steps
`p_kᴺ` are given implicitly, `B k p_kᴺ = -∇f (x k)`, and (4.53) reads: for every `ε > 0`,
eventually `‖p_kᴺ‖ ≤ Δ k / 2` implies `‖p k - p_kᴺ‖ ≤ ε ‖p_kᴺ‖`. Rates are stated with the
predicates of `ConvergenceRates.lean`.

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
increased beyond this point" should read "decreased". NW's Algorithm 11.5 shrinks the radius to
`‖p k‖ / 4`, the run `ConvexAnalysis.IsTrustRegionRun` to `Δ k / 4`; the local argument uses
only the branch `ρ k ≥ 1/4`, where they agree. The least-squares form needs `r : E → F` only
with `J x⋆` of full rank and allows inexact steps with (10.42); NW state the local behaviour of
the Levenberg–Marquardt method only as a remark (Section 10.3), and Theorem 11.8 for
`r : ℝⁿ → ℝⁿ` with a nonsingular `J x⋆` and exact steps.

Left out: Theorem 4.8 (convergence to points satisfying the second-order necessary conditions;
NW prove it only by reference to Moré and Sorensen); the rate (10.30) of the Levenberg–Marquardt
method for nonzero residuals; and NW's Exercise 11.9 (`x⋆` only a limit point of `x k`).

Mathlib has no trust-region, Gauss–Newton or Levenberg–Marquardt methods and no Q-superlinear
convergence of Newton-type methods; no open Mathlib PR covers them (searched on 2026-12-09 for
trust region, trust-region, superlinear convergence, Levenberg Marquardt, Newton method local
convergence). optlib has no trust-region methods. ReasBook's formalization of
[Sun–Yuan][SunYuan2006], Chapter 6 (branch v4.30.0) has only global convergence theorems for
trust-region methods (its Theorems 6.1.8–6.1.10, two of them with `sorry`). Nothing is adapted.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 4.4
  (Theorem 4.9 and the remarks after it), Section 10.3, Section 11.2 (Theorem 11.8).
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

/-! ### Ratios tending to `1` -/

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

namespace IsTrustRegionRun

variable {f : E → ℝ} {f' : E → E} {B : ℕ → E →L[ℝ] E} {Δmax η : ℝ} {x p : ℕ → E}
  {Δ : ℕ → ℝ}

/-- **Ratios tending to `1`** (the core of the proofs of [NW, Theorems 4.9, 11.8][NW]): if
`η < 1` and for every `ε > 0` the model error `|f (x k + p k) - m_k (p k)|` is eventually at most
`ε` times the predicted reduction, then eventually every step with positive predicted reduction
is accepted (`ρ k > η`), the radius is not reduced (`ρ k ≥ 3/4`), and it is kept unless
`‖p k‖ = Δ k`. -/
theorem eventually_of_abs_sub_quadraticModel_le (h : IsTrustRegionRun f f' B Δmax η x p Δ)
    (hη : η < 1)
    (herr : ∀ ε > 0, ∀ᶠ k in atTop,
      |f (x k + p k) - quadraticModel (f (x k)) (f' (x k)) (B k) (p k)| ≤
        ε * (quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
          quadraticModel (f (x k)) (f' (x k)) (B k) (p k))) :
    ∀ᶠ k in atTop, 0 < quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k) →
      x (k + 1) = x k + p k ∧ Δ k ≤ Δ (k + 1) ∧ (‖p k‖ ≠ Δ k → Δ (k + 1) = Δ k) := by
  set ε := min (1 / 4) ((1 - η) / 2)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  filter_upwards [herr ε hε] with k hk hpos
  have hρ := abs_le.1 (abs_reductionRatio_sub_one_le hpos hk)
  have h1 : ¬ reductionRatio f (f' (x k)) (B k) (x k) (p k) < 1 / 4 := by
    linarith [min_le_left (1 / 4 : ℝ) ((1 - η) / 2)]
  have h2 : η < reductionRatio f (f' (x k)) (B k) (x k) (p k) := by
    linarith [min_le_right (1 / 4 : ℝ) ((1 - η) / 2)]
  refine ⟨by rw [h.step_succ k]; simp [h2], h.le_radius_succ h1, fun hne ↦ ?_⟩
  rw [h.radius_succ k]
  simp only [h1, hne, and_false, ↓reduceIte]

end IsTrustRegionRun

end Ratio

/-! ### Model errors -/

section ModelError

/-- The `ε`–`δ` form of strict differentiability: if `G` has the strict derivative `A` at `x⋆`,
then for every `ε > 0` there is `δ > 0` with `‖G y - G z - A (y - z)‖ ≤ ε ‖y - z‖` for all
`y, z ∈ ball x⋆ δ`. -/
theorem exists_forall_norm_sub_sub_le_of_hasStrictFDerivAt {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G : E' → F'} {A : E' →L[ℝ] F'} {xs : E'} (hG : HasStrictFDerivAt G A xs) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ ball xs δ, ∀ z ∈ ball xs δ, ‖G y - G z - A (y - z)‖ ≤ ε * ‖y - z‖ := by
  rw [hasStrictFDerivAt_iff_isLittleO] at hG
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (hG.def hε)
  refine ⟨δ, hδ, fun y hy z hz ↦ h (y, z) ?_⟩
  rw [← ball_prod_same]
  exact ⟨hy, hz⟩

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
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_forall_norm_sub_sub_le_of_hasStrictFDerivAt hA hε
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hs1 : ball xs δ ⊆ ball xs δ₁ := ball_subset_ball (min_le_left _ _)
  have hs2 : ball xs δ ⊆ ball xs δ₂ := ball_subset_ball (min_le_right _ _)
  have hxp : Tendsto (fun k ↦ x k + p k) atTop (𝓝 xs) := by simpa using hlim.add hp
  have hBA : ∀ᶠ k in atTop, ‖B k - A‖ ≤ ε := by
    have := (hB.sub_const A).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually (ge_mem_nhds hε)
  filter_upwards [hlim (ball_mem_nhds xs hδ), hxp (ball_mem_nhds xs hδ), hBA] with k hk1 hk2 hk3
  have hk1 : x k ∈ ball xs δ := hk1
  have hk2 : x k + p k ∈ ball xs δ := hk2
  have hT := abs_sub_sub_inner_sub_le (convex_ball xs δ) (fun y hy ↦ h₁ y (hs1 hy)) hk1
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
    _ = ε * ‖p k‖ ^ 2 := by ring

end ModelError

/-! ### Local convergence of the trust-region Newton method: [NW, Theorem 4.9] -/

section Local

variable [CompleteSpace E] {f : E → ℝ} {f' : E → E} {B : ℕ → E →L[ℝ] E} {Δmax η : ℝ}
  {x p pN : ℕ → E} {Δ : ℕ → ℝ} {xs : E} {A : E →L[ℝ] E} {μ β c₁ γ : ℝ}

omit [CompleteSpace E] in
/-- Operators converging to `A` are eventually within `ε` of `A`. -/
private theorem eventually_norm_sub_le (hB : Tendsto B atTop (𝓝 A)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ‖B k - A‖ ≤ ε := by
  have := (hB.sub_const A).norm
  rw [sub_self, norm_zero] at this
  exact this.eventually (ge_mem_nhds hε)

omit [CompleteSpace E] in
/-- The hypotheses on the Hessian in the quadratic case: if `f'` has the derivative `H y` on
`ball x⋆ ρ` with `‖H y - H x⋆‖ ≤ L ‖y - x⋆‖` there and `f' x⋆ = 0`, then `H` is continuous at
`x⋆`, `f'` has the strict derivative `H x⋆` at `x⋆`, and
`‖f' y - H x⋆ (y - x⋆)‖ ≤ |L| ‖y - x⋆‖²` near `x⋆`. -/
theorem continuousAt_and_hasStrictFDerivAt_of_norm_sub_le {H : E → E →L[ℝ] E} {ρ L : ℝ} (hρ : 0 < ρ)
    (hH : ∀ y ∈ ball xs ρ, HasFDerivAt f' (H y) y)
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

namespace IsTrustRegionRun

/-- **The trust region becomes inactive** ([NW, Theorem 4.9][NW], first part; here with model
Hessians `B k → A`, where `A` is the strict derivative of the gradient at `x⋆`): let `f` have
the gradient `f'` near `x⋆`, `f' x⋆ = 0`, `f'` the strict derivative `A` at `x⋆` with
`μ ‖z‖² ≤ ⟪A z, z⟫`, `μ > 0`, and let a run of Algorithm 4.1 with `η < 1` converge to `x⋆`, with
model Hessians `B k → A` and, for all large `k`, steps with the decrease (4.20) (with any `β > 0`
in place of `‖B k‖`), `‖p k‖ ≤ γ Δ k`, and asymptotically similar to the Newton steps `p_kᴺ`
(`B k p_kᴺ = -∇f (x k)`) whenever `‖p_kᴺ‖ ≤ Δ k / 2` (4.53). Then eventually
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
    filter_upwards [hcoer, hdec, hp, hpN, hsim 1 one_pos] with k hck hdk hpk hNk hsk
    have hΔ := h.radius_pos k
    have h1 : μ / 2 * ‖pN k‖ ≤ ‖f' (x k)‖ := by
      have := mul_norm_le_norm_apply_of_mul_norm_sq_le hck (pN k)
      rwa [hNk, norm_neg] at this
    have hpk' : ‖p k‖ ≤ γ' * Δ k :=
      hpk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ.le)
    have h2 : ‖p k‖ ≤ 2 * γ' * ‖pN k‖ := by
      by_cases hc : ‖pN k‖ ≤ Δ k / 2
      · have h3 : ‖p k‖ ≤ ‖pN k‖ + ‖p k - pN k‖ := by
          calc ‖p k‖ = ‖pN k + (p k - pN k)‖ := by rw [add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        have h4 := hsk hc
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
    herr)).and (hdec.and hpN))
  -- a zero Newton step: zero gradient, zero step, fixed iterate
  have hzero : ∀ k ≥ K, pN k = 0 → f' (x k) = 0 ∧ p k = 0 ∧ x (k + 1) = x k := by
    intro k hk h0
    obtain ⟨⟨⟨-, h2, -⟩, -⟩, -, h4⟩ := hK k hk
    have hg : f' (x k) = 0 := by rw [← neg_eq_zero, ← h4, h0, map_zero]
    have hpk : p k = 0 := by
      rw [h0, norm_zero, mul_zero] at h2
      exact norm_le_zero_iff.1 h2
    refine ⟨hg, hpk, ?_⟩
    rw [h.step_succ k, hpk, add_zero, ite_self]
  -- a nonzero Newton step: positive predicted reduction
  have hnz : ∀ k ≥ K, pN k ≠ 0 → 0 < quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
      quadraticModel (f (x k)) (f' (x k)) (B k) (p k) := by
    intro k hk h0
    obtain ⟨⟨⟨h1, -, -⟩, -⟩, h3, -⟩ := hK k hk
    have hg : 0 < ‖f' (x k)‖ := by
      have : 0 < ‖pN k‖ := norm_pos_iff.2 h0
      nlinarith
    have := h.radius_pos k
    have : 0 < min (Δ k) (‖f' (x k)‖ / β) := lt_min this (div_pos hg hβ)
    exact lt_of_lt_of_le (by positivity) h3
  have hstep : ∀ k ≥ K, x (k + 1) = x k + p k := by
    intro k hk
    by_cases h0 : pN k = 0
    · obtain ⟨-, hpk, hx⟩ := hzero k hk h0
      rw [hx, hpk, add_zero]
    · exact ((hK k hk).1.2 (hnz k hk h0)).1
  -- the radius stays above `Δ K` while the Newton steps are nonzero
  have hinv : ∀ k ≥ K, pN k = 0 ∨ Δ K ≤ Δ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact Or.inr le_rfl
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
        · exact ih.trans ((hK k hk).1.2 (hnz k hk h0)).2.1
  have hδ : 0 < Δ K / 2 := half_pos (h.radius_pos K)
  filter_upwards [eventually_ge_atTop K, (tendsto_norm_zero.comp hpN0).eventually
    (ge_mem_nhds hδ), hsim (1 / 2) (by norm_num)] with k hk hNk hsk
  have hΔk := h.radius_pos k
  have hN : ‖pN k‖ ≤ Δ k / 2 := by
    rcases hinv k hk with h0 | h0
    · rw [h0, norm_zero]
      positivity
    · have : ‖pN k‖ ≤ Δ K / 2 := hNk
      linarith
  have hpl : ‖p k‖ < Δ k := by
    have h3 : ‖p k‖ ≤ ‖pN k‖ + ‖p k - pN k‖ := by
      calc ‖p k‖ = ‖pN k + (p k - pN k)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have := hsk hN
    linarith
  refine ⟨hN, hpl, hstep k hk, fun hg ↦ ?_⟩
  have h0 : pN k ≠ 0 := fun h0 ↦ hg (hzero k hk h0).1
  exact ((hK k hk).1.2 (hnz k hk h0)).2.2 hpl.ne

/-- **Superlinear convergence of the trust-region Newton method** ([NW, Theorem 4.9][NW],
second part, with model Hessians `B k → A`): under the hypotheses of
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
    ConvergesQSuperlinearly x xs := by
  have hev := h.eventually_radius_inactive hη hf hA hfs hμ hAμ hlim hB hβ hc₁ hdec hp hpN hsim
  rw [ConvergesQSuperlinearly, isLittleO_iff]
  intro c hc
  set c' := min c 1
  have hc' : 0 < c' := lt_min hc one_pos
  set ε := μ * c' / 16
  have hε : 0 < ε := by positivity
  filter_upwards [hev, eventually_norm_sub_le hB (half_pos hμ), eventually_norm_sub_le hB hε, hpN,
    hsim (c' / 4) (by positivity), hlim.eventually (hA.hasFDerivAt.isLittleO.def hε)]
    with k hk hk1 hk2 hk3 hk4 hk5
  obtain ⟨hNk, -, hx, -⟩ := hk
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
  have h2 : ‖e + pN k‖ ≤ c' / 4 * ‖e‖ := by
    have : (μ - μ / 2) * ‖e + pN k‖ ≤ μ * c' / 8 * ‖e‖ := by
      calc _ ≤ _ := hlow
        _ ≤ 2 * ε * ‖e‖ := h1
        _ = _ := by ring
    have h3 : μ * (‖e + pN k‖ - c' / 4 * ‖e‖) ≤ 0 := by nlinarith
    nlinarith [(mul_nonpos_iff.1 h3)]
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
[NW, Theorem 4.9][NW], with model Hessians `B k` that need not be the Hessians at `x k`): under
the hypotheses of `ConvexAnalysis.IsTrustRegionRun.eventually_radius_inactive`, if the steps are
the Newton steps whenever `‖p_kᴺ‖ ≤ Δ k / 2`, `‖B k - A‖ ≤ C₁ ‖x k - x⋆‖` and
`‖∇f (y) - A (y - x⋆)‖ ≤ C₂ ‖y - x⋆‖²` near `x⋆`, then eventually every step is the Newton step
and the convergence is Q-quadratic. NW assume `p k = p_kᴺ` for all large `k`; here this follows
from `‖p_kᴺ‖ ≤ Δ k / 2`, which holds eventually. -/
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
    (∀ᶠ k in atTop, x (k + 1) = x k + pN k) ∧ ConvergesQQuadratically x xs := by
  obtain ⟨C₁, hC₁⟩ := hBq
  obtain ⟨C₂, hC₂⟩ := hfq
  have hB : Tendsto B atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) hC₁ ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul C₁
  have hsim : ∀ ε > 0, ∀ᶠ k in atTop, ‖pN k‖ ≤ Δ k / 2 → ‖p k - pN k‖ ≤ ε * ‖pN k‖ :=
    fun ε hε ↦ by
      filter_upwards [hN] with k hk hk'
      rw [hk hk', sub_self, norm_zero]
      positivity
  have hev := h.eventually_radius_inactive hη hf hA hfs hμ hAμ hlim hB hβ hc₁ hdec hp hpN hsim
  have hxN : ∀ᶠ k in atTop, x (k + 1) = x k + pN k := by
    filter_upwards [hev, hN] with k hk hk'
    rw [hk.2.2.1, hk' hk.1]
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

/-- **[NW, Theorem 4.9][NW]**: let `f` have the gradient `f'` near a point `x⋆` with
`f' x⋆ = 0`, let `f'` have the derivative `H y` (the Hessian) at every `y` near `x⋆`, `H`
continuous at `x⋆` and `μ ‖z‖² ≤ ⟪H x⋆ z, z⟫` with `μ > 0` (the second-order sufficient
conditions). Let a run of Algorithm 4.1 with `η < 1` converge to `x⋆`, and for all large `k` let
`B k = H (x k)` and let the steps satisfy (4.20) (with any `β > 0` in place of `‖B k‖`),
`‖p k‖ ≤ γ Δ k`, and (4.53): `‖p k - p_kᴺ‖ = o(‖p_kᴺ‖)` along the indices with
`‖p_kᴺ‖ ≤ Δ k / 2`, for the Newton steps `H (x k) p_kᴺ = -∇f (x k)`. Then the trust region becomes
inactive (eventually `‖p_kᴺ‖ ≤ Δ k / 2`, `‖p k‖ < Δ k` and every step is taken) and the
convergence is Q-superlinear. NW assume `f` twice Lipschitz continuously differentiable near `x⋆`
and the steps in the trust region; here the Hessian need only be continuous at `x⋆`, and
`‖p k‖ ≤ γ Δ k` (4.25) suffices. -/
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
[NW, Theorem 4.9][NW]): under the hypotheses of
`ConvexAnalysis.IsTrustRegionRun.convergesQSuperlinearly_of_hessian`, with the Hessian `H` the
derivative of `f'` on a ball around `x⋆` and Lipschitz at `x⋆` there
(`‖H y - H x⋆‖ ≤ L ‖y - x⋆‖`), if the steps are the Newton steps whenever `‖p_kᴺ‖ ≤ Δ k / 2`,
then eventually every step is the Newton step and the convergence is Q-quadratic. NW assume
`p k = p_kᴺ` for all large `k` and `H` Lipschitz near `x⋆`. -/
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
    (∀ᶠ k in atTop, x (k + 1) = x k + pN k) ∧ ConvergesQQuadratically x xs := by
  obtain ⟨-, hA, hq⟩ := continuousAt_and_hasStrictFDerivAt_of_norm_sub_le hρ hH hL hfs
  refine h.convergesQQuadratically hη hf hA hfs hμ hAμ hlim ⟨L, ?_⟩ ⟨|L|, hq⟩ hβ hc₁ hdec hp
    hpN hN
  filter_upwards [hBH, hlim (ball_mem_nhds xs hρ)] with k hk hk'
  rw [hk]
  exact hL _ hk'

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

namespace IsTrustRegionRun

/-- **Dogleg runs converge quadratically** (the remark after [NW, Theorem 4.9][NW]): under the
hypotheses of `ConvexAnalysis.IsTrustRegionRun.convergesQQuadratically_of_hessian` on `f`, `H`
and `x⋆`, a run of Algorithm 4.1 with `η < 1`, `x k → x⋆`, `B k = H (x k)` and dogleg steps
(`ConvexAnalysis.IsDoglegStep`, with the Newton step `p_kᴺ` as `p^B`) for all large `k`
eventually takes the Newton steps and converges Q-quadratically. Condition (4.20) and the bound
`‖p k‖ ≤ Δ k` hold for dogleg steps, and they are the Newton step once it lies in the trust
region. -/
theorem convergesQQuadratically_of_isDoglegStep {ρ L : ℝ}
    (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : η < 1)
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
    filter_upwards [hev, hpN, hdog] with k hk hk1 hk2
    obtain ⟨hsym, hcoer, hBn⟩ := hk
    have hpsd : ∀ z, 0 ≤ ⟪B k z, z⟫_ℝ := fun z ↦ (by positivity : (0 : ℝ) ≤ μ / 2 * ‖z‖ ^ 2).trans
      (hcoer z)
    have hpd : ∀ z ≠ 0, 0 < ⟪B k z, z⟫_ℝ := fun z hz ↦
      (by have := norm_pos_iff.2 hz; positivity : (0 : ℝ) < μ / 2 * ‖z‖ ^ 2).trans_le (hcoer z)
    refine ⟨hk2.decrease hsym hpsd hk1 (inner_apply_self_le_of_norm_le hBn _),
      by rw [one_mul]; exact hk2.norm_le, fun hN ↦ ?_⟩
    exact hk2.eq_of_norm_le hsym hpd hk1 (hN.trans (by linarith [h.radius_pos k]))
  exact h.convergesQQuadratically_of_hessian hη hf hρ hH hL hfs hμ hAμ hlim hBH
    (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) (hall.mono fun k hk ↦ hk.1)
    (hall.mono fun k hk ↦ hk.2.1) hpN (hall.mono fun k hk ↦ hk.2.2)

/-- **Runs with exact steps converge quadratically** (the remark after
[NW, Theorem 4.9][NW]): under the hypotheses of
`ConvexAnalysis.IsTrustRegionRun.convergesQQuadratically_of_hessian` on `f`, `H` and `x⋆`, a
run of Algorithm 4.1 with `η < 1`, `x k → x⋆`, `B k = H (x k)` and, for all large `k`, exact
solutions `p k` of the subproblem (4.3) eventually takes the Newton steps,
`H (x k) (x (k + 1) - x k) = -∇f (x k)`, and converges Q-quadratically. -/
theorem convergesQQuadratically_of_isMinOn {ρ L : ℝ}
    (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : η < 1)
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
    filter_upwards [hev, hpN, hmin] with k hk hk1 hk2
    obtain ⟨hsym, hcoer, hBn⟩ := hk
    have hpd : ∀ z ≠ 0, 0 < ⟪B k z, z⟫_ℝ := fun z hz ↦
      (by have := norm_pos_iff.2 hz; positivity : (0 : ℝ) < μ / 2 * ‖z‖ ^ 2).trans_le (hcoer z)
    refine ⟨decrease_of_isMinOn (h.radius_pos k).le (inner_apply_self_le_of_norm_le hBn _) hk2.1,
      by rw [one_mul]; exact hk2.2, fun hN ↦ ?_⟩
    exact eq_of_isMinOn_closedBall hk2.1 hsym hpd hk1 (hN.trans (by linarith [h.radius_pos k]))
  obtain ⟨hx, hq⟩ := h.convergesQQuadratically_of_hessian hη hf hρ hH hL hfs hμ hAμ hlim hBH
    (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) (hall.mono fun k hk ↦ hk.1)
    (hall.mono fun k hk ↦ hk.2.1) hpN (hall.mono fun k hk ↦ hk.2.2)
  refine ⟨?_, hq⟩
  filter_upwards [hx, hpN] with k hk hk'
  rw [hk, add_sub_cancel_left, hk']

end IsTrustRegionRun

end LocalSteps

/-! ### The Levenberg–Marquardt method and trust-region methods for nonlinear equations -/

section LevenbergMarquardt

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [CompleteSpace E] {r : E → F} {J : E → E →L[ℝ] F} {xs : E} {ρ L : ℝ}

/-- `‖T† v‖ ≤ ‖T‖ ‖v‖`. -/
private theorem norm_adjoint_apply_le (T : E →L[ℝ] F) (v : F) : ‖T.adjoint v‖ ≤ ‖T‖ * ‖v‖ :=
  (T.adjoint.le_opNorm v).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- **The Hessian of a zero-residual least-squares function**: if `r x⋆ = 0` and `J` is the
derivative of `r` and `L`-Lipschitz on `ball x⋆ ρ`, the gradient `y ↦ J (y)† r (y)` of
`‖r‖² / 2` has the strict derivative `J (x⋆)† J (x⋆)` at `x⋆`; the second-order term
`∑ r_j ∇² r_j` of [NW, (10.5)][NW] vanishes there, and no second derivative of `r` is needed. -/
theorem hasStrictFDerivAt_adjoint_apply (hρ : 0 < ρ)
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
  have hJy : ‖J y‖ ≤ a + L' * δ := by
    have := hL0 y hyρ
    calc ‖J y‖ = ‖(J y - J xs) + J xs‖ := by rw [sub_add_cancel]
      _ ≤ ‖J y - J xs‖ + a := norm_add_le _ _
      _ ≤ L' * δ + a := by
          gcongr
          exact this.trans (mul_le_mul (le_abs_self L) hey (norm_nonneg _) hL')
      _ = _ := by ring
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
  have hJyx : ‖J y - J xs‖ ≤ L' * δ :=
    (hL0 y hyρ).trans (mul_le_mul (le_abs_self L) hey (norm_nonneg _) hL')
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
  have hJx : ‖J (x k) - J xs‖ ≤ |L| * ‖x k - xs‖ :=
    (hJ _ hk xs (mem_ball_self hρ)).trans (mul_le_mul_of_nonneg_right (le_abs_self L)
      (norm_nonneg _))
  have hJx' : ‖J (x k) - J xs‖ ≤ |L| * ρ :=
    hJx.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hk).le (abs_nonneg L))
  have hn : ‖J (x k)‖ ≤ a + |L| * ρ := by
    calc ‖J (x k)‖ = ‖(J (x k) - J xs) + J xs‖ := by rw [sub_add_cancel]
      _ ≤ ‖J (x k) - J xs‖ + a := norm_add_le _ _
      _ ≤ _ := by linarith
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
  have hAμ : ∀ z, γJ ^ 2 * ‖z‖ ^ 2 ≤ ⟪((J xs).adjoint ∘L J xs) z, z⟫_ℝ := fun z ↦ by
    rw [ContinuousLinearMap.comp_apply, inner_adjoint_apply_apply_self, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hJγ z) 2
  have := mul_norm_sq_le_inner_of_norm_sub_le hAμ (hdiff.trans hk') z
  linarith

/-- **Local quadratic convergence of the Levenberg–Marquardt method for zero residuals** (the
local convergence claimed in [NW, Section 10.3][NW], from [NW, Theorem 4.9][NW]): let `r x⋆ = 0`,
let `J` be the derivative of `r` and Lipschitz on `ball x⋆ ρ`, and let `J x⋆` have full rank,
`γJ ‖z‖ ≤ ‖J x⋆ z‖` with `γJ > 0`. A run of Algorithm 4.1 for `‖r‖² / 2` with the model Hessians
`J (x k)† J (x k)` (10.32), `η < 1`, `x k → x⋆`, and for all large `k` steps with the decrease
(10.42) (with `β²` in place of `‖J k† J k‖`), `‖p k‖ ≤ γ Δ k`, which are the Gauss–Newton steps
(10.23) whenever these satisfy `‖p_kᴳᴺ‖ ≤ Δ k / 2`, eventually takes the Gauss–Newton steps and
converges Q-quadratically. NW say that near a solution where `J† J` dominates the Hessian "the
trust region becomes inactive and the algorithm takes Gauss–Newton steps", with the rate of
(10.30); for zero residuals this rate is quadratic. -/
theorem levenbergMarquardt_convergesQQuadratically {x p pN : ℕ → E} {Δ : ℕ → ℝ}
    {Δmax η β c₁ γ γJ : ℝ}
    (h : IsTrustRegionRun (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y))
      (fun k ↦ (J (x k)).adjoint ∘L J (x k)) Δmax η x p Δ) (hη : η < 1)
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
  have hL0 : ∀ y ∈ ball xs ρ, ‖J y - J xs‖ ≤ L * ‖y - xs‖ := fun y hy ↦
    hJ y hy xs (mem_ball_self hρ)
  have hAμ : ∀ z, γJ ^ 2 * ‖z‖ ^ 2 ≤ ⟪((J xs).adjoint ∘L J xs) z, z⟫_ℝ := fun z ↦ by
    rw [ContinuousLinearMap.comp_apply, inner_adjoint_apply_apply_self, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hJγ z) 2
  have hfq : ∃ C, ∀ᶠ y in 𝓝 xs, ‖(J y).adjoint (r y) - ((J xs).adjoint ∘L J xs) (y - xs)‖ ≤
      C * ‖y - xs‖ ^ 2 := by
    refine ⟨(‖J xs‖ + |L| * ρ) * |L| + |L| * ‖J xs‖, ?_⟩
    filter_upwards [ball_mem_nhds xs hρ] with y hy
    have h1 := norm_sub_sub_apply_le_of_norm_sub_le hr hL0 (mem_ball_self hρ) hy
    rw [hrs, sub_zero, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at h1
    have hJy : ‖J y‖ ≤ ‖J xs‖ + |L| * ρ := by
      calc ‖J y‖ = ‖(J y - J xs) + J xs‖ := by rw [sub_add_cancel]
        _ ≤ ‖J y - J xs‖ + ‖J xs‖ := norm_add_le _ _
        _ ≤ |L| * ρ + ‖J xs‖ := by
            gcongr
            exact (hL0 y hy).trans (mul_le_mul (le_abs_self L) (mem_ball_iff_norm.1 hy).le
              (norm_nonneg _) (abs_nonneg L))
        _ = _ := by ring
    have hJyx : ‖J y - J xs‖ ≤ |L| * ‖y - xs‖ :=
      (hL0 y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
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
  refine IsTrustRegionRun.convergesQQuadratically (A := (J xs).adjoint ∘L J xs) (μ := γJ ^ 2)
    (β := β ^ 2) (c₁ := c₁) (γ := γ) h hη
    (eventually_of_mem (ball_mem_nhds xs hρ) fun y hy ↦ hasGradientAt_norm_sq_div_two (hr y hy))
    (hasStrictFDerivAt_adjoint_apply hρ hr hJ hrs) (by simp [hrs]) (by positivity) hAμ hlim
    ⟨_, hev.mono fun k hk ↦ hk.2.1⟩ hfq (by positivity) hc₁ ?_ hp
    (hpN.mono fun k hk ↦ by rw [ContinuousLinearMap.comp_apply]; exact hk) hN
  filter_upwards [hdec] with k hk
  rw [quadraticModel_zero, quadraticModel_adjoint_comp_self]
  linarith

/-- **[NW, Theorem 11.8][NW] for least squares**: local quadratic convergence of the
Levenberg–Marquardt method with exact steps for zero residuals. Under the hypotheses of
`ConvexAnalysis.levenbergMarquardt_convergesQQuadratically` on `r`, `J`, `x⋆` and the run, if for
all large `k` the step `p k` solves the subproblem (10.31) exactly, then eventually every step is
the Gauss–Newton step, `J† J (x (k + 1) - x k) = -J† r`, and the convergence is Q-quadratic.
NW state Theorem 11.8 for `r : ℝⁿ → ℝⁿ` with `J x⋆` nonsingular
(`ConvexAnalysis.trustRegion_convergesQQuadratically_of_isMinOn`). -/
theorem levenbergMarquardt_convergesQQuadratically_of_isMinOn {x p : ℕ → E} {Δ : ℕ → ℝ}
    {Δmax η γJ : ℝ}
    (h : IsTrustRegionRun (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y))
      (fun k ↦ (J (x k)).adjoint ∘L J (x k)) Δmax η x p Δ) (hη : η < 1)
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
    filter_upwards [hev, hpN, hmin] with k hk hk1 hk2
    obtain ⟨hn, -, hcoer⟩ := hk
    refine ⟨levenbergMarquardt_decrease_of_isMinOn (h.radius_pos k).le (by linarith) hk2.1,
      by rw [one_mul]; exact hk2.2, fun hN ↦ ?_⟩
    have hpd : ∀ z ≠ 0, 0 < ⟪((J (x k)).adjoint ∘L J (x k)) z, z⟫_ℝ := fun z hz ↦
      (by have := norm_pos_iff.2 hz; positivity : (0 : ℝ) < γJ ^ 2 / 2 * ‖z‖ ^ 2).trans_le
        (hcoer z)
    refine eq_of_quadraticModel_le (c := ‖r (x k)‖ ^ 2 / 2) (isSymmetric_adjoint_comp_self _)
      hpd (by rw [ContinuousLinearMap.comp_apply]; exact hk1) ?_
    rw [quadraticModel_adjoint_comp_self, quadraticModel_adjoint_comp_self]
    have := isMinOn_iff.1 hk2.1 (pN k) (mem_closedBall_zero_iff.2
      (hN.trans (by linarith [h.radius_pos k])))
    linarith
  obtain ⟨hx, hq⟩ := levenbergMarquardt_convergesQQuadratically h hη hρ hr hJ hrs hγ hJγ hlim hβ
    (by norm_num : (0 : ℝ) < 1 / 2) (hall.mono fun k hk ↦ hk.1) (hall.mono fun k hk ↦ hk.2.1)
    hpN (hall.mono fun k hk ↦ hk.2.2)
  refine ⟨?_, hq⟩
  filter_upwards [hx, hpN] with k hk hk'
  rw [hk, add_sub_cancel_left, hk']

end LevenbergMarquardt

section NonlinearEquations

variable [CompleteSpace E] {r : E → E} {J : E → E →L[ℝ] E} {xs : E} {ρ L : ℝ}

/-- **[NW, Theorem 11.8][NW]**: local quadratic convergence of the trust-region method for
nonlinear equations. Let `r x⋆ = 0`, let `J` be the derivative of `r` and Lipschitz on
`ball x⋆ ρ`, and let `J x⋆` be invertible. A run of Algorithm 4.1 for `‖r‖² / 2` with the model
`‖r (x k) + J (x k) p‖² / 2` of [NW, Section 11.2][NW], `η < 1` and `x k → x⋆`, whose steps solve
the subproblem (11.46) exactly for all large `k`, eventually takes Newton steps `J (x k) (x (k + 1) - x k) = -r (x k)`
and converges Q-quadratically.

NW's Algorithm 11.5 shrinks the radius to `‖p k‖ / 4` where the run of
`ConvexAnalysis.IsTrustRegionRun` takes `Δ k / 4`; near `x⋆` only the branch `ρ k ≥ 1 / 4` is
used, where the two agree. The convergence `x k → x⋆` is a hypothesis, as in NW. -/
theorem trustRegion_convergesQQuadratically_of_isMinOn {x p : ℕ → E} {Δ : ℕ → ℝ} {Δmax η : ℝ}
    (h : IsTrustRegionRun (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y))
      (fun k ↦ (J (x k)).adjoint ∘L J (x k)) Δmax η x p Δ) (hη : η < 1)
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

end NonlinearEquations

end ConvexAnalysis
