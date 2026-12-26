/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.CubicNewton
public import ConvexAnalysis.DampedNewton

/-!
# The accelerated cubic Newton method

Nesterov's acceleration of the cubic regularization of Newton's method
[Nesterov, Section 4.2][Nesterov], [Nesterov 2008][Nesterov2008]: for a convex function with an
`L`-Lipschitz Hessian the values converge with the rate `O(1 / k³)`, while the cubic Newton method
of `ConvexAnalysis.CubicNewton` has the rate `O(1 / k²)`. The method builds affine lower bounds of
`f` at the new points and a cubic prox-term into estimating functions, whose minimizers have a
closed form.

## Main definitions

* `ConvexAnalysis.cubicEstimate`: the estimating functions `ψ_k` (4.2.38);
  `ConvexAnalysis.cubicEstimateArgmin`: their minimizers `v_k` in closed form.
* `ConvexAnalysis.IsAcceleratedCubicNewtonRun`: runs of the method (4.2.40), (4.2.41), with general
  parameters and scaling parameters `W k`; `ConvexAnalysis.cubicWeight`: the scaling parameters
  `k (k + 1) (k + 2) / 6` (4.2.44).

## Main statements

* `ConvexAnalysis.norm_pow_three_add_le`: `‖·‖³ / 3` is **uniformly convex** of degree `3` with the
  parameter `1/2`.
* `ConvexAnalysis.IsCubicNewtonStep.two_mul_norm_gradient_pow_three_le`: **Lemma 4.2.5**, the
  gradient after a cubic Newton step with `M ≥ 2 L`;
  `ConvexAnalysis.IsCubicNewtonStep.apply_add_le_sub_inner`,
  `ConvexAnalysis.IsCubicNewtonStep.sq_mul_norm_gradient_pow_three_le`: the decrease of a step.
* `ConvexAnalysis.IsAcceleratedCubicNewtonRun.mul_sub_le`: **the accelerated estimate**
  `W k (f (x k) - f z) ≤ (L + M₀ + C) / 6 ‖z - x 0‖³` for all scaling parameters with (4.2.43);
  `ConvexAnalysis.IsAcceleratedCubicNewtonRun.mul_sub_le_fourteen`: **the rate**
  `f (x k) - f x⋆ ≤ 14 L ‖x 0 - x⋆‖³ / (k (k + 1) (k + 2))`.
* `ConvexAnalysis.exists_isAcceleratedCubicNewtonRun`: runs exist in finite dimension.
* `ConvexAnalysis.cubicNewton_linear_rate`: **linear convergence** of the method without
  acceleration under uniform convexity of degree `3` (4.2.52).
* `ConvexAnalysis.acceleratedCubicNewton_restart`,
  `ConvexAnalysis.acceleratedCubicNewton_restart_exp`: **linear convergence of the restarted
  method** for functions with cubic growth, and
  `ConvexAnalysis.acceleratedCubicNewton_restart_of_strongConvex` for functions with quadratic
  growth.
* `ConvexAnalysis.IsCubicNewtonStep.two_mul_pow_mul_sub_le`,
  `ConvexAnalysis.IsCubicNewtonStep.sq_mul_norm_gradient_le`: **quadratic convergence** of the
  values and of the gradients of the cubic Newton method for strongly convex functions.
* `ConvexAnalysis.exists_isCubicNewtonStep_norm_lt`: a cubic Newton step can **increase the distance
  to the minimizer** of a strongly convex function.

## Implementation notes

*The constant.* The book chooses `C = 2 (L + M) = 6 L` (4.2.45) and states the rate with the
constant `8` (4.2.47). The choice is derived from `a_k^(-3/2) A_{k+1} ≥ 2/3`, which fails for
`k ≥ 3`: the quotient decreases to `√2 / 3`. The condition (4.2.43) holds for all `k` iff
`C ≥ 4 (L + M)` (`ConvexAnalysis.forall_cubicWeight_condition_iff`), and with the parameters of the
book it fails for `k = 3` (`ConvexAnalysis.not_cubicWeight_condition`). The original paper [Nesterov
2008][Nesterov2008] has the correct estimate, `C = 12 L` and the constant `14` ((4.7) and Theorem 2
of the discussion paper), which are the ones used here. With the parameters of the book the bound
(4.2.47) is false: this is proved in ReasBook (branch `book/optimization-lean432`, commit of
2026-12-19, `AcceleratedCubic.Excursion.Profile.printed_counterexample`), with a convex function on
`ℝ²` with a `1`-Lipschitz Hessian and a run whose error at some step exceeds the bound, even with
`14` in place of `8` (`counterexample` there). We have read these statements but not built the
proof; here only the failure of (4.2.43) is shown. Lemma 4.2.7 and Theorem 4.2.4 of the book use the
constant `8`; they are stated here with `14`.

*The start of Theorem 4.2.4.* The process (4.2.64) for strongly convex functions starts at
`y₀ = T_L(x₀)`, and the induction in its proof needs `‖y₀ - x⋆‖ ≤ R`, which is said to hold because
of `‖x₀ - x⋆‖ ≤ R`. A cubic Newton step can increase the distance to the minimizer
(`ConvexAnalysis.exists_isCubicNewtonStep_norm_lt`), so this step fails, also in the original paper
((6.11) of the discussion paper). The restarts here start at `x₀`. Whether the bound (4.2.65) on the
number of stages is true is not decided.

*Setting.* `f` is a function on a real Hilbert space with gradient `g` and Hessian `A`; the Hessian
is Lipschitz on the whole space, since the points `y k` need not lie in a level set of `f`.
Nesterov's norm `⟪B x, x⟫^(1/2)` is a change of the inner product. Steps are predicates
(`ConvexAnalysis.IsCubicNewtonStep`), so finite dimension is needed only for their existence. Powers
`3/2` are avoided by squaring. The results compare with every point `z`, not only with a minimizer.

*The unaccelerated method.* Its rate [Nesterov, Theorem 4.2.2][Nesterov] is
`ConvexAnalysis.cubicNewton_rate_of_convexOn` with `M = L`, with the same constant.

Left out: uniform convexity of a general degree `p` (Lemmas 4.2.1–4.2.3; only `p = 3` is used) and
Lemma 4.2.4 (`‖·‖³ / 3` has a `2`-Lipschitz Hessian); the count of stages and steps in Theorem
4.2.4; the discussions in 4.2.7 and 4.2.9 and the regularization for small gradients in 4.2.8; the
lower complexity bounds and optimal methods of Section 4.3; inexact and adaptive variants.

Mathlib has no cubic regularization, and no open pull request covers it (searched on 2026-12-25 for
cubic regularization, Newton method, uniformly convex). ReasBook (its directory is named after the
2004 edition, Chapter 4) has Lemma 4.2.5, among others of Section 4.2. Its branch v4.30.0 states the
rate of the accelerated method with the constants of the book, with `sorry` in the proof; its later
branch `book/optimization-lean432` (no `sorry` by a text search on 2026-12-26) has the
counterexample above, the rate with `C = 12 L` and the constant `14`, and the bound with `8` for the
method of the book in special cases, among them `k ≤ 7` and dimension one. The rate here was proved
independently; nothing is adapted.

## References

* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Section 4.2.
* [Yu. Nesterov, *Accelerating the cubic regularization of Newton's method on convex
  problems*][Nesterov2008], Math. Program. 112 (2008), 159–181; the numbers cited are those of CORE
  Discussion Paper 2005/68.

## Tags

cubic regularization, accelerated Newton method, second-order method, estimating sequence, uniformly
convex function, restart, quadratic convergence
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### The cubic power function -/

/-- **Uniform convexity of the cubic power function** [Nesterov, Lemma 4.2.3][Nesterov], (4.2.15)
for `p = 3`, multiplied by `3`: `‖x‖³ + 3 ‖x‖ ⟪x, y - x⟫ + ‖y - x‖³ / 2 ≤ ‖y‖³`. So `‖·‖³ / 3` is
uniformly convex of degree `3` with the parameter `1/2`. -/
theorem norm_pow_three_add_le (x y : H) :
    ‖x‖ ^ 3 + 3 * ‖x‖ * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 3 / 2 ≤ ‖y‖ ^ 3 := by
  have h1 : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  have h2 : ‖y - x‖ ≤ ‖x‖ + ‖y‖ := by linarith [norm_sub_le y x]
  have ha := norm_nonneg x
  have hb := norm_nonneg y
  have hd := norm_nonneg (y - x)
  set a := ‖x‖
  set b := ‖y‖
  set d := ‖y - x‖
  have h3 : ⟪x, y - x⟫_ℝ = (b ^ 2 - a ^ 2 - d ^ 2) / 2 := by linarith
  rw [h3]
  -- the claim is `0 ≤ (b - a)² (2 b + a) + d² (3 a - d)`
  suffices h : 0 ≤ (b - a) ^ 2 * (2 * b + a) + d ^ 2 * (3 * a - d) by nlinarith
  rcases le_or_gt d (3 * a) with h | h
  · have : 0 ≤ d ^ 2 * (3 * a - d) := mul_nonneg (sq_nonneg _) (by linarith)
    positivity
  · -- `d ↦ d² (3 a - d)` decreases for `d ≥ 2 a`
    have h4 : (a + b) ^ 2 * (2 * a - b) ≤ d ^ 2 * (3 * a - d) := by
      have : 0 ≤ (a + b - d) * ((a + b) * (a + b - 3 * a) + d * (a + b - 3 * a) + d ^ 2) :=
        mul_nonneg (by linarith) (by nlinarith [mul_nonneg ha hb])
      nlinarith
    have h5 : 0 ≤ (b - a) ^ 3 + 4 * a ^ 3 := by
      have : 0 ≤ b - a := by linarith
      positivity
    nlinarith

/-! ### One cubic Newton step for a convex function -/

section Step

variable {f : H → ℝ} {g : H → H} {A : H → H →L[ℝ] H} {L M : ℝ} {x h : H}

/-- **Gradient domination under uniform convexity of degree `3`** [Nesterov, (4.2.50)][Nesterov],
squared: if `f x + ⟪G, z - x⟫ + σ / 3 ‖z - x‖³ ≤ f z ≤ f x`, then `9 σ (f x - f z)² ≤ 4 ‖G‖³`. -/
theorem nine_mul_sq_sub_le {f : H → ℝ} {G x z : H} {σ : ℝ} (hσ : 0 ≤ σ)
    (h : f x + ⟪G, z - x⟫_ℝ + σ / 3 * ‖z - x‖ ^ 3 ≤ f z) (hz : f z ≤ f x) :
    9 * σ * (f x - f z) ^ 2 ≤ 4 * ‖G‖ ^ 3 := by
  have h1 := neg_le_of_abs_le (abs_real_inner_le_norm G (z - x))
  have hG := norm_nonneg G
  have hr := norm_nonneg (z - x)
  set a := ‖G‖
  set r := ‖z - x‖
  have h2 : f x - f z ≤ r * (a - σ * r ^ 2 / 3) := by linarith
  have h3 : (f x - f z) ^ 2 ≤ (r * (a - σ * r ^ 2 / 3)) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.2 hz) h2 2
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0] at h3
    have : (f x - f z) ^ 2 = 0 := le_antisymm (by simpa using h3) (sq_nonneg _)
    rw [this, mul_zero]; positivity
  have h4 : 0 ≤ a - σ * r ^ 2 / 3 := nonneg_of_mul_nonneg_right ((sub_nonneg.2 hz).trans h2) h0
  calc _ ≤ 9 * σ * (r * (a - σ * r ^ 2 / 3)) ^ 2 := by gcongr
    _ = 4 * a ^ 3 - (a - σ * r ^ 2) ^ 2 * (4 * a - σ * r ^ 2) := by ring
    _ ≤ _ := by
      have : 0 ≤ (a - σ * r ^ 2) ^ 2 * (4 * a - σ * r ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith

namespace IsCubicNewtonStep

/-- The estimate (4.2.32) in the proof of [Nesterov, Lemma 4.2.5][Nesterov], without division: for
a cubic Newton step `h` at `x`, `T = x + h` and a Hessian that is `L`-Lipschitz at `x` along the
step, `‖∇f(T)‖² + (M² - L²) / 4 ‖h‖⁴ ≤ M ‖h‖ ⟪∇f(T), x - T⟫`. -/
theorem sq_norm_gradient_add_le (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖)
    (hs : IsCubicNewtonStep g A M x h) :
    ‖g (x + h)‖ ^ 2 + (M ^ 2 - L ^ 2) / 4 * ‖h‖ ^ 4 ≤ M * ‖h‖ * ⟪g (x + h), -h⟫_ℝ := by
  have hT := norm_sub_sub_apply_le_of_segment_subset (subset_univ _)
    (fun z _ ↦ (hA z).hasFDerivWithinAt) hL
  rw [add_sub_cancel_left] at hT
  have e : g (x + h) - g x - A x h = g (x + h) + (M / 2 * ‖h‖) • h := by
    linear_combination (norm := module) -hs.add_add_smul_eq_zero
  rw [e] at hT
  have h1 : ‖g (x + h) + (M / 2 * ‖h‖) • h‖ ^ 2 ≤ (L / 2 * ‖h‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hT 2
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
  rw [inner_neg_right]
  nlinarith

/-- **The gradient after a cubic Newton step** [Nesterov, Lemma 4.2.5][Nesterov], (4.2.31) squared:
for `T = x + h`, `M ≥ 2 L ≥ 0`, `⟪∇f(T), x - T⟫ ≥ √(2 / (L + M)) ‖∇f(T)‖^(3/2)`, that is
`0 ≤ ⟪∇f(T), x - T⟫` and `2 ‖∇f(T)‖³ ≤ (L + M) ⟪∇f(T), x - T⟫²`. The Hessian is `L`-Lipschitz at `x`
along the step; convexity is not needed. -/
theorem two_mul_norm_gradient_pow_three_le (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖) (hL0 : 0 ≤ L) (hLM : 2 * L ≤ M)
    (hs : IsCubicNewtonStep g A M x h) :
    0 ≤ ⟪g (x + h), -h⟫_ℝ ∧ 2 * ‖g (x + h)‖ ^ 3 ≤ (L + M) * ⟪g (x + h), -h⟫_ℝ ^ 2 := by
  have hM : 0 ≤ M := by linarith
  have h1 := hs.sq_norm_gradient_add_le hA hL
  have h2 := hs.norm_gradient_le hA hL hM
  have hG := norm_nonneg (g (x + h))
  have hr := norm_nonneg h
  set G := ‖g (x + h)‖
  set P := ⟪g (x + h), -h⟫_ℝ
  set r := ‖h‖
  have hML : 0 ≤ (M ^ 2 - L ^ 2) / 4 * r ^ 4 := by
    have : 0 ≤ M ^ 2 - L ^ 2 := by nlinarith
    positivity
  rcases (mul_nonneg hM hr).eq_or_lt with h0 | h0
  · -- `M ‖h‖ = 0`: the gradient vanishes
    rw [← h0, zero_mul] at h1
    have hG0 : G = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg G])
    have hP : P = 0 := by
      have : g (x + h) = 0 := norm_eq_zero.1 hG0
      simp [P, this]
    rw [hG0, hP]
    simp
  have hM0 : 0 < M := pos_of_mul_pos_left h0 hr
  have hr0 : 0 < r := pos_of_mul_pos_right h0 hM
  have hP : 0 ≤ P := by
    by_contra hP
    nlinarith [mul_neg_of_pos_of_neg h0 (not_le.1 hP), sq_nonneg G]
  refine ⟨hP, ?_⟩
  -- with `u⁴ = G²` and `w⁴ = ((L + M) / 2 r²)²`, `u ≤ w`
  have hq0 : 0 ≤ (L + M) / 2 * r ^ 2 := by positivity
  set u := √G
  set w := √((L + M) / 2 * r ^ 2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have huw : u ≤ w := Real.sqrt_le_sqrt h2
  have hu : u ^ 2 = G := Real.sq_sqrt hG
  have hw : w ^ 2 = (L + M) / 2 * r ^ 2 := Real.sq_sqrt hq0
  have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
  have h3 : 2 * M * w * u ^ 3 ≤ (L + M) * u ^ 4 + (M - L) * w ^ 4 := by
    have h4 : 0 ≤ (M - L) * (w ^ 3 + w ^ 2 * u + w * u ^ 2 + u ^ 3) - 2 * M * u ^ 3 := by
      have e1 : u ^ 3 ≤ w ^ 3 := by gcongr
      have e2 : u ^ 3 ≤ w ^ 2 * u := by nlinarith [mul_le_mul huw huw hu0 hw0.le]
      have e3 : u ^ 3 ≤ w * u ^ 2 := by nlinarith [sq_nonneg u]
      have e4 : 0 ≤ M - L := by linarith
      nlinarith [mul_nonneg e4 (by linarith : 0 ≤ w ^ 3 + w ^ 2 * u + w * u ^ 2 - 3 * u ^ 3),
        pow_nonneg hu0 3]
    nlinarith [mul_nonneg (sub_nonneg.2 huw) h4]
  have h5 : (L + M) * (M * r * P) ≥ (L + M) * u ^ 4 + (M - L) * w ^ 4 := by
    have e1 : u ^ 4 = G ^ 2 := by rw [← hu]; ring
    have e2 : w ^ 4 = ((L + M) / 2 * r ^ 2) ^ 2 := by rw [← hw]; ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ L + M)]
  have h6 : 2 * w * u ^ 3 ≤ (L + M) * r * P := by
    refine le_of_mul_le_mul_left ?_ hM0
    linarith
  have h7 : (2 * w * u ^ 3) ^ 2 ≤ ((L + M) * r * P) ^ 2 := by gcongr
  have h8 : (2 * w * u ^ 3) ^ 2 = (L + M) * r ^ 2 * (2 * G ^ 3) := by
    calc _ = 4 * w ^ 2 * (u ^ 2) ^ 3 := by ring
      _ = _ := by rw [hu, hw]; ring
  have h9 : 0 < (L + M) * r ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ h9
  rw [← h8]
  linarith

/-- **The decrease of a cubic Newton step** [Nesterov, (4.2.28)][Nesterov], for `M ≥ L`:
`f (x + h) ≤ f x - ⟪∇²f(x) h, h⟫ / 2 - M / 3 ‖h‖³`. For a convex `f` this improves the constant
`1/12` of `ConvexAnalysis.IsCubicNewtonStep.apply_add_le` to `1/3`. -/
theorem apply_add_le_sub_inner [CompleteSpace H] (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖) (hLM : L ≤ M)
    (hs : IsCubicNewtonStep g A M x h) :
    f (x + h) ≤ f x - ⟪A x h, h⟫_ℝ / 2 - M / 3 * ‖h‖ ^ 3 := by
  have h1 := le_cubicModel hg hA hL hLM
  rw [cubicModel, hs.inner_eq] at h1
  linarith

/-- **The decrease in terms of the new gradient** [Nesterov, (4.2.29)][Nesterov], squared, for
`M ≥ L ≥ 0` and `⟪∇²f(x) h, h⟫ ≥ 0`, as for convex `f`:
`(M / 3)² ‖∇f(x + h)‖³ ≤ ((L + M) / 2)³ (f x - f (x + h))²`. -/
theorem sq_mul_norm_gradient_pow_three_le [CompleteSpace H] (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖) (hL0 : 0 ≤ L) (hLM : L ≤ M)
    (hpos : 0 ≤ ⟪A x h, h⟫_ℝ) (hs : IsCubicNewtonStep g A M x h) :
    (M / 3) ^ 2 * ‖g (x + h)‖ ^ 3 ≤ ((L + M) / 2) ^ 3 * (f x - f (x + h)) ^ 2 := by
  have hM : 0 ≤ M := hL0.trans hLM
  have h1 := hs.apply_add_le_sub_inner hg hA hL hLM
  have h2 := hs.norm_gradient_le hA hL hM
  have h3 : M / 3 * ‖h‖ ^ 3 ≤ f x - f (x + h) := by linarith
  calc _ ≤ (M / 3) ^ 2 * ((L + M) / 2 * ‖h‖ ^ 2) ^ 3 := by gcongr
    _ = ((L + M) / 2) ^ 3 * (M / 3 * ‖h‖ ^ 3) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- **Cubic Newton steps for strongly convex functions** [Nesterov, (4.2.58)][Nesterov]: if
`σ ‖h‖² ≤ ⟪∇²f(x) h, h⟫`, `σ ≥ 0`, and `M ≥ L ≥ 0`, then
`σ ‖∇f(x + h)‖ ≤ (L + M) (f x - f (x + h))`; for `M = L` the factor is `2 L`. -/
theorem mul_norm_gradient_le [CompleteSpace H] {σ : ℝ} (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖) (hL0 : 0 ≤ L) (hLM : L ≤ M)
    (hσ0 : 0 ≤ σ) (hσ : σ * ‖h‖ ^ 2 ≤ ⟪A x h, h⟫_ℝ) (hs : IsCubicNewtonStep g A M x h) :
    σ * ‖g (x + h)‖ ≤ (L + M) * (f x - f (x + h)) := by
  have hM : 0 ≤ M := hL0.trans hLM
  have h1 := hs.apply_add_le_sub_inner hg hA hL hLM
  have h2 := hs.norm_gradient_le hA hL hM
  have h3 : σ / 2 * ‖h‖ ^ 2 ≤ f x - f (x + h) := by
    have : 0 ≤ M / 3 * ‖h‖ ^ 3 := by positivity
    linarith
  calc _ ≤ σ * ((L + M) / 2 * ‖h‖ ^ 2) := by gcongr
    _ = (L + M) * (σ / 2 * ‖h‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- **Quadratic convergence of the cubic Newton method** for strongly convex functions
[Nesterov, (4.2.59)][Nesterov]: if `σ ‖v‖² ≤ ⟪∇²f(y) v, v⟫` for all `y`, `v`, `σ > 0`, then for
every `z`, in particular the minimizer, `2 σ³ (f (x + h) - f z) ≤ (L + M)² (f x - f z)²`; for
`M = L` this is `f (x + h) - f z ≤ 2 L² / σ³ (f x - f z)²`. -/
theorem two_mul_pow_mul_sub_le [CompleteSpace H] {σ : ℝ} (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖) (hL0 : 0 ≤ L) (hLM : L ≤ M)
    (hσ0 : 0 < σ) (hσ : ∀ y v, σ * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ) (hs : IsCubicNewtonStep g A M x h)
    (z : H) : 2 * σ ^ 3 * (f (x + h) - f z) ≤ (L + M) ^ 2 * (f x - f z) ^ 2 := by
  rcases le_total (f (x + h)) (f z) with hz | hz
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hz)).trans (by positivity)
  have h1 := hs.mul_norm_gradient_le hg hA hL hL0 hLM hσ0.le (hσ x h)
  have h2 := sub_sq_div_le_of_strongConvexOn_sublevel (c := f (x + h)) hg
    (strongConvexOn_of_hessian convex_univ (fun y _ ↦ hg y) (fun y _ ↦ hA y) fun y _ ↦ hσ y)
    (subset_univ _) hσ0 le_rfl z
  rw [sub_le_comm, le_div_iff₀ (by positivity)] at h2
  calc _ = σ ^ 2 * ((f (x + h) - f z) * (2 * σ)) := by ring
    _ ≤ σ ^ 2 * ‖g (x + h)‖ ^ 2 := by gcongr
    _ = (σ * ‖g (x + h)‖) ^ 2 := by ring
    _ ≤ ((L + M) * (f x - f (x + h))) ^ 2 := by gcongr
    _ ≤ ((L + M) * (f x - f z)) ^ 2 := by
        have h3 : 0 ≤ (L + M) * (f x - f (x + h)) := (by positivity : 0 ≤ σ * _).trans h1
        gcongr
        linarith
    _ = _ := by ring

/-- **Quadratic convergence of the gradients** [Nesterov, (4.2.61)][Nesterov]: if
`σ ‖h‖² ≤ ⟪∇²f(x) h, h⟫`, `σ ≥ 0`, `M ≥ 0`, then `σ² ‖∇f(x + h)‖ ≤ (L + M) / 2 ‖∇f(x)‖²`. The
constant is four times smaller than the book's `4 L / σ²` for `M = L`. -/
theorem sq_mul_norm_gradient_le {σ : ℝ} (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖) (hL0 : 0 ≤ L) (hM : 0 ≤ M)
    (hσ0 : 0 ≤ σ) (hσ : σ * ‖h‖ ^ 2 ≤ ⟪A x h, h⟫_ℝ) (hs : IsCubicNewtonStep g A M x h) :
    σ ^ 2 * ‖g (x + h)‖ ≤ (L + M) / 2 * ‖g x‖ ^ 2 := by
  have h1 := hs.inner_eq
  have h2 := hs.norm_gradient_le hA hL hM
  have h3 : σ * ‖h‖ ≤ ‖g x‖ := by
    rcases (norm_nonneg h).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ h0
      have h4 := neg_le_of_abs_le (abs_real_inner_le_norm (g x) h)
      have h5 : 0 ≤ M / 2 * ‖h‖ ^ 3 := by positivity
      nlinarith
  calc _ ≤ σ ^ 2 * ((L + M) / 2 * ‖h‖ ^ 2) := by gcongr
    _ = (L + M) / 2 * (σ * ‖h‖) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- **The decrease under uniform convexity of degree `3`** [Nesterov, (4.2.51)][Nesterov]: for a
step with `M = L > 0`, `⟪∇²f(x) h, h⟫ ≥ 0` and
`f (x + h) + ⟪∇f(x + h), z - (x + h)⟫ + σ / 3 ‖z - (x + h)‖³ ≤ f z ≤ f (x + h)`,
`(1 + √(σ / L) / 2) (f (x + h) - f z) ≤ f x - f z`. -/
theorem one_add_mul_sub_le {z : H} [CompleteSpace H] {σ : ℝ}
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖) (hL0 : 0 < L)
    (hpos : 0 ≤ ⟪A x h, h⟫_ℝ) (hs : IsCubicNewtonStep g A L x h) (hσ : 0 ≤ σ)
    (hcvx : f (x + h) + ⟪g (x + h), z - (x + h)⟫_ℝ + σ / 3 * ‖z - (x + h)‖ ^ 3 ≤ f z)
    (hz : f z ≤ f (x + h)) :
    (1 + √(σ / L) / 2) * (f (x + h) - f z) ≤ f x - f z := by
  have h1 := hs.sq_mul_norm_gradient_pow_three_le hg hA hL hL0.le le_rfl hpos
  have h2 := nine_mul_sq_sub_le hσ hcvx hz
  have h3 := hs.apply_add_le hg hA hL le_rfl
  have h4 : 0 ≤ f x - f (x + h) := by
    have : 0 ≤ L / 12 * ‖h‖ ^ 3 := by positivity
    linarith
  have h5 : (√(σ / L) / 2 * (f (x + h) - f z)) ^ 2 ≤ (f x - f (x + h)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    have : 0 < 4 * L ^ 3 := by positivity
    refine le_of_mul_le_mul_left ?_ this
    calc _ = L ^ 2 / 9 * (9 * σ * (f (x + h) - f z) ^ 2) := by field_simp; ring
      _ ≤ L ^ 2 / 9 * (4 * ‖g (x + h)‖ ^ 3) := by gcongr
      _ = 4 * ((L / 3) ^ 2 * ‖g (x + h)‖ ^ 3) := by ring
      _ ≤ 4 * (((L + L) / 2) ^ 3 * (f x - f (x + h)) ^ 2) := by gcongr
      _ = _ := by ring
  have := le_of_sq_le_sq h5 h4
  linarith

end IsCubicNewtonStep

/-- **Linear convergence of the cubic Newton method** without acceleration
[Nesterov, (4.2.52)][Nesterov]: if `f` is uniformly convex of degree `3` with the parameter `σ`,
`f y + ⟪∇f(y), z - y⟫ + σ / 3 ‖z - y‖³ ≤ f z`, and has an `L`-Lipschitz Hessian, then the steps with
`M = L` satisfy `(1 + √(σ / L) / 2) ^ k (f (x (k + 1)) - f x⋆) ≤ L / 3 ‖x 0 - x⋆‖³`. The restarted
accelerated method (`ConvexAnalysis.acceleratedCubicNewton_restart_exp`) improves `(L / σ)^(1/2)` to
`(L / σ)^(1/3)` in the number of steps. -/
theorem cubicNewton_linear_rate [CompleteSpace H] {σ : ℝ} {x h : ℕ → H} {xs : H}
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ y z, ‖A y - A z‖ ≤ L * ‖y - z‖) (hL0 : 0 < L)
    (hσ : 0 ≤ σ) (hcvx : ∀ y z, f y + ⟪g y, z - y⟫_ℝ + σ / 3 * ‖z - y‖ ^ 3 ≤ f z)
    (hmin : ∀ y, f xs ≤ f y)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A L (x k) (h k)) (k : ℕ) :
    (1 + √(σ / L) / 2) ^ k * (f (x (k + 1)) - f xs) ≤ L / 3 * ‖x 0 - xs‖ ^ 3 := by
  have hcv : ConvexOn ℝ univ f := convexOn_of_forall_add_inner_le convex_univ fun y _ z _ ↦
    le_trans (le_add_of_nonneg_right (by positivity)) (hcvx y z)
  have hpos := fun y ↦ inner_hessian_nonneg_of_convexOn hcv hg (hA y)
  induction k with
  | zero =>
    have h1 := (hs 0).apply_add_le_add (y := xs) hg hA (fun z _ ↦ hL z _) (fun z _ ↦ hL z _)
      le_rfl hL0.le
    rw [← hx, norm_sub_rev] at h1
    rw [pow_zero, one_mul, zero_add]
    linarith
  | succ k ih =>
    have h1 := (hs (k + 1)).one_add_mul_sub_le (z := xs) hg hA (fun z _ ↦ hL z _) hL0 (hpos _ _) hσ
      (hcvx _ _) (hmin _)
    rw [← hx] at h1
    refine le_trans ?_ ih
    rw [pow_succ, mul_assoc]
    gcongr

end Step

/-! ### The estimating functions -/

section Estimate

/-- The **estimating functions** of the accelerated cubic Newton method
[Nesterov, (4.2.38), (4.2.40), (4.2.41)][Nesterov] for scaling parameters `W k` (`A_k` in the book):
`ψ_k(z) = f (x 1) + ∑ i ∈ [1, k), (W (i + 1) - W i) (f (x (i + 1)) + ⟪∇f(x (i + 1)), z - x (i + 1)⟫)
+ C / 6 ‖z - x 0‖³`, for `k ≥ 1`. -/
noncomputable def cubicEstimate (f : H → ℝ) (g : H → H) (C : ℝ) (W : ℕ → ℝ) (x : ℕ → H) (k : ℕ)
    (z : H) : ℝ :=
  f (x 1) + ∑ i ∈ Finset.Ico 1 k,
    (W (i + 1) - W i) * (f (x (i + 1)) + ⟪g (x (i + 1)), z - x (i + 1)⟫_ℝ) + C / 6 * ‖z - x 0‖ ^ 3

/-- The gradient `s_k` of the affine part of `ConvexAnalysis.cubicEstimate`. -/
noncomputable def cubicEstimateSlope (g : H → H) (W : ℕ → ℝ) (x : ℕ → H) (k : ℕ) : H :=
  ∑ i ∈ Finset.Ico 1 k, (W (i + 1) - W i) • g (x (i + 1))

variable {f : H → ℝ} {g : H → H} {C : ℝ} {W : ℕ → ℝ} {x : ℕ → H} {k : ℕ}

/-- The first estimating function `ψ_1`. -/
theorem cubicEstimate_one (z : H) :
    cubicEstimate f g C W x 1 z = f (x 1) + C / 6 * ‖z - x 0‖ ^ 3 := by
  simp [cubicEstimate]

/-- The slope of the first estimating function is `0`. -/
theorem cubicEstimateSlope_one : cubicEstimateSlope g W x 1 = 0 := by simp [cubicEstimateSlope]

/-- The recursion (4.2.41) of the estimating functions. -/
theorem cubicEstimate_succ (hk : 1 ≤ k) (z : H) : cubicEstimate f g C W x (k + 1) z =
    cubicEstimate f g C W x k z +
      (W (k + 1) - W k) * (f (x (k + 1)) + ⟪g (x (k + 1)), z - x (k + 1)⟫_ℝ) := by
  rw [cubicEstimate, cubicEstimate, Finset.sum_Ico_succ_top hk]
  ring

/-- The recursion of the slopes. -/
theorem cubicEstimateSlope_succ (hk : 1 ≤ k) : cubicEstimateSlope g W x (k + 1) =
    cubicEstimateSlope g W x k + (W (k + 1) - W k) • g (x (k + 1)) :=
  Finset.sum_Ico_succ_top hk _

/-- The **minimizer of an estimating function** in closed form, after
[Nesterov, Theorem 4.2.3][Nesterov]: `v_k = x 0 - √(2 / (C ‖s_k‖)) s_k`. -/
noncomputable def cubicEstimateArgmin (g : H → H) (C : ℝ) (W : ℕ → ℝ) (x : ℕ → H) (k : ℕ) : H :=
  x 0 - √(2 / (C * ‖cubicEstimateSlope g W x k‖)) • cubicEstimateSlope g W x k

/-- The first estimating function is minimal at the starting point. -/
theorem cubicEstimateArgmin_one : cubicEstimateArgmin g C W x 1 = x 0 := by
  rw [cubicEstimateArgmin, cubicEstimateSlope_one, smul_zero, sub_zero]

/-- **The growth of the estimating functions** [Nesterov, (4.2.42)][Nesterov]:
`ψ_k(v_k) + C / 12 ‖z - v_k‖³ ≤ ψ_k(z)`, by the uniform convexity of `‖·‖³`. -/
theorem cubicEstimate_argmin_add_le (hC : 0 < C) (z : H) :
    cubicEstimate f g C W x k (cubicEstimateArgmin g C W x k) +
      C / 12 * ‖z - cubicEstimateArgmin g C W x k‖ ^ 3 ≤ cubicEstimate f g C W x k z := by
  set s := cubicEstimateSlope g W x k with hs
  set v := cubicEstimateArgmin g C W x k with hv
  -- the first-order condition
  have h0 : s + (C / 2 * ‖v - x 0‖) • (v - x 0) = 0 := by
    have e : v - x 0 = -(√(2 / (C * ‖s‖)) • s) := by rw [hv, cubicEstimateArgmin]; abel
    rcases eq_or_ne s 0 with h | h
    · rw [e, h]; simp
    · have hn := norm_pos_iff.2 h
      have ht : √(2 / (C * ‖s‖)) ^ 2 = 2 / (C * ‖s‖) := Real.sq_sqrt (by positivity)
      rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), smul_neg, smul_smul]
      have : C / 2 * (√(2 / (C * ‖s‖)) * ‖s‖) * √(2 / (C * ‖s‖)) = 1 := by
        calc _ = C / 2 * ‖s‖ * √(2 / (C * ‖s‖)) ^ 2 := by ring
          _ = 1 := by rw [ht]; field_simp
      rw [this, one_smul, add_neg_cancel]
  have h1 : ⟪s, z - v⟫_ℝ = -(C / 2 * ‖v - x 0‖ * ⟪v - x 0, z - v⟫_ℝ) := by
    have := congrArg (fun w ↦ ⟪w, z - v⟫_ℝ) h0
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at this
    linarith
  have h2 := norm_pow_three_add_le (v - x 0) (z - x 0)
  rw [sub_sub_sub_cancel_right] at h2
  -- the affine part
  have h3 : cubicEstimate f g C W x k z - cubicEstimate f g C W x k v =
      ⟪s, z - v⟫_ℝ + C / 6 * ‖z - x 0‖ ^ 3 - C / 6 * ‖v - x 0‖ ^ 3 := by
    have : ⟪s, z - v⟫_ℝ = ∑ i ∈ Finset.Ico 1 k,
        ((W (i + 1) - W i) * (f (x (i + 1)) + ⟪g (x (i + 1)), z - x (i + 1)⟫_ℝ) -
          (W (i + 1) - W i) * (f (x (i + 1)) + ⟪g (x (i + 1)), v - x (i + 1)⟫_ℝ)) := by
      rw [hs, cubicEstimateSlope, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, ← sub_sub_sub_cancel_right z v (x (i + 1)), inner_sub_right]
      ring
    rw [this, Finset.sum_sub_distrib, cubicEstimate, cubicEstimate]
    ring
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C / 6)]

/-- `v` minimizes the estimating function `ψ_k` iff it is the point
`ConvexAnalysis.cubicEstimateArgmin`. -/
theorem isMinOn_cubicEstimate_iff (hC : 0 < C) {v : H} :
    IsMinOn (cubicEstimate f g C W x k) univ v ↔ v = cubicEstimateArgmin g C W x k := by
  constructor
  · intro h
    have h1 := cubicEstimate_argmin_add_le (f := f) (g := g) (W := W) (x := x) (k := k) hC v
    have h2 : cubicEstimate f g C W x k v ≤ _ := h (mem_univ (cubicEstimateArgmin g C W x k))
    have h3 : ‖v - cubicEstimateArgmin g C W x k‖ ^ 3 ≤ 0 := by
      by_contra h3
      nlinarith [mul_pos (by positivity : 0 < C / 12) (not_le.1 h3)]
    exact sub_eq_zero.1 (norm_eq_zero.1
      (pow_eq_zero_iff three_ne_zero |>.1 (le_antisymm h3 (by positivity))))
  · rintro rfl z -
    refine le_trans ?_ (cubicEstimate_argmin_add_le hC z)
    exact le_add_of_nonneg_right (by positivity)

end Estimate

/-! ### The accelerated method -/

section Method

variable {f : H → ℝ} {g : H → H} {A : H → H →L[ℝ] H} {C L M₀ M : ℝ} {W : ℕ → ℝ} {x y v : ℕ → H}

/-- A **run of the accelerated cubic Newton method** [Nesterov, (4.2.40), (4.2.41)][Nesterov] with
general scaling parameters `W 1, W 2, …` (`A_k` in the book, with `W 1 = 1`):
`x 1 = T_{M₀}(x 0)` and for `k ≥ 1`, `v k` minimizes `ψ_k`,
`W (k + 1) y k = W k x k + (W (k + 1) - W k) v k` and `x (k + 1) = T_M(y k)`, where `T_M(z) - z` is
a cubic Newton step at `z`. The values `y 0`, `v 0` and `W 0` are not used.
`ConvexAnalysis.cubicWeight` are the parameters of the book. -/
structure IsAcceleratedCubicNewtonRun (f : H → ℝ) (g : H → H) (A : H → H →L[ℝ] H) (C M₀ M : ℝ)
    (W : ℕ → ℝ) (x y v : ℕ → H) : Prop where
  /-- The first step is a cubic Newton step with the parameter `M₀`. -/
  step_zero : IsCubicNewtonStep g A M₀ (x 0) (x 1 - x 0)
  /-- `v k` minimizes the estimating function. -/
  isMinOn : ∀ k, 1 ≤ k → IsMinOn (cubicEstimate f g C W x k) univ (v k)
  /-- The point `y k` is a convex combination of `x k` and `v k`. -/
  y_eq : ∀ k, 1 ≤ k → W (k + 1) • y k = W k • x k + (W (k + 1) - W k) • v k
  /-- The later steps are cubic Newton steps at `y k` with the parameter `M`. -/
  step : ∀ k, 1 ≤ k → IsCubicNewtonStep g A M (y k) (x (k + 1) - y k)

/-- The scalar inequality behind the choice of the weights: Young's inequality in the form
`4 (X + Y)³ - 27 X² Y = (X - 2 Y)² (4 X + Y)`. -/
private theorem mul_mul_le_of_weight {a W' C K G P r : ℝ} (ha : 0 ≤ a) (hW : 0 ≤ W') (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hr : 0 ≤ r) (h1 : 8 * K * a ^ 3 ≤ 9 * C * W' ^ 2)
    (h2 : 2 * G ^ 3 ≤ K * P ^ 2) : a * G * r ≤ W' * P + C / 12 * r ^ 3 := by
  set X := W' * P
  set Y := C / 12 * r ^ 3
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  have h3 : 27 * X ^ 2 * Y ≤ 4 * (X + Y) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (X - 2 * Y)) (by positivity : 0 ≤ 4 * X + Y)]
  have h4 : 16 * (a * G * r) ^ 3 ≤ 9 * C * W' ^ 2 * P ^ 2 * r ^ 3 := by
    calc 16 * (a * G * r) ^ 3 = 8 * a ^ 3 * r ^ 3 * (2 * G ^ 3) := by ring
      _ ≤ 8 * a ^ 3 * r ^ 3 * (K * P ^ 2) := by gcongr
      _ = 8 * K * a ^ 3 * (r ^ 3 * P ^ 2) := by ring
      _ ≤ 9 * C * W' ^ 2 * (r ^ 3 * P ^ 2) := by gcongr
      _ = _ := by ring
  have h5 : 27 * X ^ 2 * Y = 9 / 4 * C * W' ^ 2 * P ^ 2 * r ^ 3 := by simp only [X, Y]; ring
  linarith

namespace IsAcceleratedCubicNewtonRun

/-- The points `v k` in closed form. -/
theorem v_eq (h : IsAcceleratedCubicNewtonRun f g A C M₀ M W x y v) (hC : 0 < C) {k : ℕ}
    (hk : 1 ≤ k) : v k = cubicEstimateArgmin g C W x k :=
  (isMinOn_cubicEstimate_iff hC).1 (h.isMinOn k hk)

variable [CompleteSpace H]

/-- **The first relation** `R¹_k` of [Nesterov, (4.2.39)][Nesterov], `W k f (x k) ≤ min ψ_k`, for a
convex `f` with an `L`-Lipschitz Hessian, `M ≥ 2 L ≥ 0`, `C > 0`, nondecreasing scaling parameters
with `W 1 = 1` and `8 (L + M) (W (k + 1) - W k)³ ≤ 9 C W (k + 1)²`, which is (4.2.43) squared. -/
theorem mul_apply_le_cubicEstimate (h : IsAcceleratedCubicNewtonRun f g A C M₀ M W x y v)
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ y z, ‖A y - A z‖ ≤ L * ‖y - z‖) (hL0 : 0 ≤ L)
    (hM : 2 * L ≤ M) (hC : 0 < C) (hW1 : W 1 = 1) (hW : ∀ k, 1 ≤ k → W k ≤ W (k + 1))
    (hweight : ∀ k, 1 ≤ k → 8 * (L + M) * (W (k + 1) - W k) ^ 3 ≤ 9 * C * W (k + 1) ^ 2)
    {k : ℕ} (hk : 1 ≤ k) (z : H) : W k * f (x k) ≤ cubicEstimate f g C W x k z := by
  have hW0 : ∀ k, 1 ≤ k → 0 < W k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rw [hW1]; exact one_pos
    | succ k hk ih => exact ih.trans_le (hW k hk)
  induction k, hk using Nat.le_induction generalizing z with
  | base =>
    rw [cubicEstimate_one, hW1, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ k hk ih =>
    have h1 := cubicEstimate_argmin_add_le (f := f) (g := g) (W := W) (x := x) (k := k) hC z
    rw [← h.v_eq hC hk] at h1
    have h2 := ih (v k)
    have h3 := ConvexOn.add_hasGradientAt_le hf (mem_univ (x (k + 1))) (mem_univ (x k))
      (hg (x (k + 1)))
    have hst := (h.step k hk).two_mul_norm_gradient_pow_three_le hA (fun z _ ↦ hL z _) hL0 hM
    rw [add_sub_cancel, neg_sub] at hst
    obtain ⟨hP, hG⟩ := hst
    have h4 := mul_mul_le_of_weight (sub_nonneg.2 (hW k hk)) (hW0 (k + 1) (by omega)).le hC.le
      hP (norm_nonneg (z - v k)) (hweight k hk) hG
    have h5 := neg_le_of_abs_le (abs_real_inner_le_norm (g (x (k + 1))) (z - v k))
    -- the identity for the linear terms
    have h6 : W k * ⟪g (x (k + 1)), x k - x (k + 1)⟫_ℝ +
        (W (k + 1) - W k) * ⟪g (x (k + 1)), z - x (k + 1)⟫_ℝ =
        W (k + 1) * ⟪g (x (k + 1)), y k - x (k + 1)⟫_ℝ +
          (W (k + 1) - W k) * ⟪g (x (k + 1)), z - v k⟫_ℝ := by
      have := congrArg (fun w ↦ ⟪g (x (k + 1)), w⟫_ℝ) (h.y_eq k hk)
      simp only [inner_add_right, real_inner_smul_right] at this
      simp only [inner_sub_right]
      linarith
    rw [cubicEstimate_succ hk]
    have h7 := mul_le_mul_of_nonneg_left h3 (hW0 k hk).le
    have h8 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 (hW k hk))
    linarith

/-- **The second relation** `R²_k` of [Nesterov, (4.2.39)][Nesterov]:
`ψ_k(z) ≤ W k f z + (L + M₀ + C) / 6 ‖z - x 0‖³` for every `z`, if `M₀ ≥ L ≥ 0`. -/
theorem cubicEstimate_le (h : IsAcceleratedCubicNewtonRun f g A C M₀ M W x y v)
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ y z, ‖A y - A z‖ ≤ L * ‖y - z‖) (hL0 : 0 ≤ L)
    (hM₀ : L ≤ M₀) (hW1 : W 1 = 1) (hW : ∀ k, 1 ≤ k → W k ≤ W (k + 1))
    {k : ℕ} (hk : 1 ≤ k) (z : H) :
    cubicEstimate f g C W x k z ≤ W k * f z + (L + M₀ + C) / 6 * ‖z - x 0‖ ^ 3 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 := h.step_zero.apply_add_le_add (y := z) hg hA (fun z _ ↦ hL z _) (fun z _ ↦ hL z _)
      hM₀ (hL0.trans hM₀)
    rw [add_sub_cancel] at h1
    rw [cubicEstimate_one, hW1]
    linarith
  | succ k hk ih =>
    have h1 := ConvexOn.add_hasGradientAt_le hf (mem_univ (x (k + 1))) (mem_univ z)
      (hg (x (k + 1)))
    rw [cubicEstimate_succ hk]
    linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hW k hk))]

/-- **The rate of the accelerated cubic Newton method** with general scaling parameters
[Nesterov, Section 4.2.4][Nesterov]: let `f` be convex with an `L`-Lipschitz Hessian on a real
Hilbert space, `M₀ ≥ L`, `M ≥ 2 L`, `C > 0`, `W 1 = 1`, `W` nondecreasing and
`8 (L + M) (W (k + 1) - W k)³ ≤ 9 C W (k + 1)²`. Then for every `k ≥ 1` and every `z`,
`W k (f (x k) - f z) ≤ (L + M₀ + C) / 6 ‖z - x 0‖³`. -/
theorem mul_sub_le (h : IsAcceleratedCubicNewtonRun f g A C M₀ M W x y v)
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ y z, ‖A y - A z‖ ≤ L * ‖y - z‖) (hL0 : 0 ≤ L)
    (hM₀ : L ≤ M₀) (hM : 2 * L ≤ M) (hC : 0 < C) (hW1 : W 1 = 1)
    (hW : ∀ k, 1 ≤ k → W k ≤ W (k + 1))
    (hweight : ∀ k, 1 ≤ k → 8 * (L + M) * (W (k + 1) - W k) ^ 3 ≤ 9 * C * W (k + 1) ^ 2)
    {k : ℕ} (hk : 1 ≤ k) (z : H) :
    W k * (f (x k) - f z) ≤ (L + M₀ + C) / 6 * ‖z - x 0‖ ^ 3 := by
  have h1 := h.mul_apply_le_cubicEstimate hf hg hA hL hL0 hM hC hW1 hW hweight hk z
  have h2 := h.cubicEstimate_le hf hg hA hL hL0 hM₀ hW1 hW hk z
  linarith

end IsAcceleratedCubicNewtonRun

/-- **Existence of runs** of the accelerated cubic Newton method in finite dimension, from every
starting point, for `C, M₀, M > 0` and positive scaling parameters. Convexity is not needed. -/
theorem exists_isAcceleratedCubicNewtonRun [FiniteDimensional ℝ H]
    (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x) (hC : 0 < C)
    (hM₀ : 0 < M₀) (hM : 0 < M) (hW : ∀ k, 1 ≤ k → 0 < W k) (x₀ : H) :
    ∃ x y v : ℕ → H, x 0 = x₀ ∧ IsAcceleratedCubicNewtonRun f g A C M₀ M W x y v := by
  choose h₀ hh₀ using exists_isCubicNewtonStep hg hA hM₀
  choose h hh using exists_isCubicNewtonStep hg hA hM
  -- the state after the iteration `k + 1`: the iterate and the slope of the estimating function
  let vv : H → H := fun s ↦ x₀ - √(2 / (C * ‖s‖)) • s
  let yy : ℕ → H × H → H := fun k p ↦
    (W (k + 2))⁻¹ • (W (k + 1) • p.1 + (W (k + 2) - W (k + 1)) • vv p.2)
  let nx : ℕ → H × H → H := fun k p ↦ yy k p + h (yy k p)
  let st : ℕ → H × H := fun k ↦ k.rec (x₀ + h₀ x₀, 0) fun k p ↦
    (nx k p, p.2 + (W (k + 2) - W (k + 1)) • g (nx k p))
  let x : ℕ → H := fun k ↦ k.casesOn x₀ fun k ↦ (st k).1
  have hsl : ∀ k, cubicEstimateSlope g W x (k + 1) = (st k).2 := fun k ↦ by
    induction k with
    | zero => exact cubicEstimateSlope_one
    | succ k ih => rw [cubicEstimateSlope_succ (by omega), ih]
  refine ⟨x, fun k ↦ yy (k - 1) (st (k - 1)), fun k ↦ cubicEstimateArgmin g C W x k, rfl, ?_,
    fun k _ ↦ (isMinOn_cubicEstimate_iff hC).2 rfl, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · change IsCubicNewtonStep g A M₀ x₀ (x₀ + h₀ x₀ - x₀)
    rw [add_sub_cancel_left]
    exact hh₀ x₀
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [cubicEstimateArgmin, hsl]
    exact smul_inv_smul₀ (hW (k + 2) (by omega)).ne' _
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    change IsCubicNewtonStep g A M (yy k (st k)) (yy k (st k) + h (yy k (st k)) - yy k (st k))
    rw [add_sub_cancel_left]
    exact hh _

end Method

/-! ### The rate `O(1 / k³)` -/

section Rate

/-- The **scaling parameters** `A_k = k (k + 1) (k + 2) / 6` of [Nesterov, (4.2.44)][Nesterov]. -/
noncomputable def cubicWeight (k : ℕ) : ℝ := k * (k + 1) * (k + 2) / 6

/-- The first scaling parameter is `1`. -/
theorem cubicWeight_one : cubicWeight 1 = 1 := by norm_num [cubicWeight]

/-- The increments `a_k = (k + 1) (k + 2) / 2` of the scaling parameters. -/
theorem cubicWeight_succ_sub (k : ℕ) :
    cubicWeight (k + 1) - cubicWeight k = (k + 1) * (k + 2) / 2 := by
  simp only [cubicWeight]
  push_cast
  ring

/-- The scaling parameters are positive for `k ≥ 1`. -/
theorem cubicWeight_pos {k : ℕ} (hk : 1 ≤ k) : 0 < cubicWeight k := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold cubicWeight
  positivity

/-- The scaling parameters are nondecreasing. -/
theorem cubicWeight_le_succ (k : ℕ) : cubicWeight k ≤ cubicWeight (k + 1) := by
  rw [← sub_nonneg, cubicWeight_succ_sub]
  positivity

/-- The condition (4.2.43) for the scaling parameters (4.2.44), simplified. -/
theorem cubicWeight_condition_iff {K C : ℝ} (k : ℕ) :
    8 * K * (cubicWeight (k + 1) - cubicWeight k) ^ 3 ≤ 9 * C * cubicWeight (k + 1) ^ 2 ↔
      4 * K * ((k + 1) * (k + 2)) ≤ C * (k + 3) ^ 2 := by
  have h : 0 < (((k : ℝ) + 1) * (k + 2)) ^ 2 / 4 := by positivity
  have e1 : 8 * K * (cubicWeight (k + 1) - cubicWeight k) ^ 3 =
      4 * K * ((k + 1) * (k + 2)) * (((k + 1) * (k + 2)) ^ 2 / 4) := by
    rw [cubicWeight_succ_sub]; ring
  have e2 : 9 * C * cubicWeight (k + 1) ^ 2 =
      C * (k + 3) ^ 2 * (((k + 1) * (k + 2)) ^ 2 / 4) := by
    rw [cubicWeight]; push_cast; ring
  rw [e1, e2, mul_le_mul_iff_left₀ h]

/-- **The condition on the parameters**: the scaling parameters (4.2.44) satisfy (4.2.43) for all
`k ≥ 1` iff `4 (L + M) ≤ C` (here `K = L + M ≥ 0`), as in
[Nesterov 2008][Nesterov2008], (4.7) of the discussion paper. In the book, [Nesterov,
(4.2.45)][Nesterov] has `2 (L + M)`, which is not sufficient. -/
theorem forall_cubicWeight_condition_iff {K C : ℝ} (hK : 0 ≤ K) :
    (∀ k : ℕ, 1 ≤ k →
      8 * K * (cubicWeight (k + 1) - cubicWeight k) ^ 3 ≤ 9 * C * cubicWeight (k + 1) ^ 2) ↔
      4 * K ≤ C := by
  simp only [cubicWeight_condition_iff]
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (12 * K / (4 * K - C))
    rw [div_lt_iff₀ (by linarith)] at hn
    have h1 := h (n + 1) (by omega)
    push_cast at h1
    have h2 : (4 * K - C) * ((n : ℝ) + 1 + 3) ^ 2 ≤ 12 * K * ((n : ℝ) + 1 + 3) := by nlinarith
    have h3 : (4 * K - C) * ((n : ℝ) + 1 + 3) ≤ 12 * K := by
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < n + 1 + 3)
      linarith
    nlinarith
  · intro h k _
    calc 4 * K * (((k : ℝ) + 1) * (k + 2)) ≤ 4 * K * (k + 3) ^ 2 := by
          gcongr
          nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      _ ≤ _ := by gcongr

/-- **A counterexample to [Nesterov, (4.2.45)][Nesterov]**: these parameters do not satisfy the
condition (4.2.43), from which the book derives them; with `M = 2 L`, `C = 6 L`, `L > 0`, the
condition fails for `k = 3`. -/
theorem not_cubicWeight_condition {L : ℝ} (hL : 0 < L) :
    ¬ 8 * (L + 2 * L) * (cubicWeight (3 + 1) - cubicWeight 3) ^ 3 ≤
      9 * (6 * L) * cubicWeight (3 + 1) ^ 2 := by
  rw [cubicWeight_condition_iff]
  push_cast
  linarith

variable [CompleteSpace H] {f : H → ℝ} {g : H → H} {A : H → H →L[ℝ] H} {L : ℝ} {x y v : ℕ → H}

/-- **The accelerated cubic Newton method converges with the rate `O(1 / k³)`**
[Nesterov, Theorem 4.2.3][Nesterov], with the constant `14` of [Nesterov 2008][Nesterov2008],
Theorem 2 of the discussion paper: for a convex `f` with an `L`-Lipschitz Hessian, `M₀ = L`,
`M = 2 L`, `C = 12 L` and the scaling parameters (4.2.44),
`k (k + 1) (k + 2) (f (x k) - f z) ≤ 14 L ‖z - x 0‖³` for every `k ≥ 1` and every `z`. The book has
`C = 6 L` and the constant `8`, whose proof fails (`ConvexAnalysis.not_cubicWeight_condition`). -/
theorem IsAcceleratedCubicNewtonRun.mul_sub_le_fourteen
    (h : IsAcceleratedCubicNewtonRun f g A (12 * L) L (2 * L) cubicWeight x y v)
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ y z, ‖A y - A z‖ ≤ L * ‖y - z‖) (hL0 : 0 < L)
    {k : ℕ} (hk : 1 ≤ k) (z : H) :
    k * (k + 1) * (k + 2) * (f (x k) - f z) ≤ 14 * L * ‖z - x 0‖ ^ 3 := by
  have h1 := h.mul_sub_le hf hg hA hL hL0.le le_rfl le_rfl (by positivity) cubicWeight_one
    (fun k _ ↦ cubicWeight_le_succ k)
    ((forall_cubicWeight_condition_iff (by positivity)).2 (by linarith)) hk z
  rw [cubicWeight] at h1
  linarith

/-- The rate of `ConvexAnalysis.IsAcceleratedCubicNewtonRun.mul_sub_le_fourteen` as a quotient:
`f (x k) - f z ≤ 14 L ‖z - x 0‖³ / (k (k + 1) (k + 2))`. -/
theorem IsAcceleratedCubicNewtonRun.sub_le_div
    (h : IsAcceleratedCubicNewtonRun f g A (12 * L) L (2 * L) cubicWeight x y v)
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ y z, ‖A y - A z‖ ≤ L * ‖y - z‖) (hL0 : 0 < L)
    {k : ℕ} (hk : 1 ≤ k) (z : H) :
    f (x k) - f z ≤ 14 * L * ‖z - x 0‖ ^ 3 / (k * (k + 1) * (k + 2)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀' (by positivity)]
  exact h.mul_sub_le_fourteen hf hg hA hL hL0 hk z

end Rate

/-! ### Restarts -/

/-- **Existence of restarted runs** in finite dimension, for all stage lengths `m k` and all
positive parameters. -/
theorem exists_acceleratedCubicNewton_restart [FiniteDimensional ℝ H] {f : H → ℝ}
    {g : H → H} {A : H → H →L[ℝ] H} {C M₀ M : ℝ} {W : ℕ → ℝ}
    (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x) (hC : 0 < C)
    (hM₀ : 0 < M₀) (hM : 0 < M) (hW : ∀ k, 1 ≤ k → 0 < W k) (m : ℕ → ℕ) (u₀ : H) :
    ∃ u : ℕ → H, u 0 = u₀ ∧ ∀ k, ∃ x y v, IsAcceleratedCubicNewtonRun f g A C M₀ M W x y v ∧
      x 0 = u k ∧ x (m k) = u (k + 1) := by
  choose x y v h0 h using exists_isAcceleratedCubicNewtonRun hg hA hC hM₀ hM hW
  exact ⟨fun k ↦ k.rec u₀ fun k z ↦ x z (m k), rfl, fun k ↦ ⟨_, _, _, h _, h0 _, rfl⟩⟩

section Restart

variable [CompleteSpace H] {f : H → ℝ} {g : H → H} {A : H → H →L[ℝ] H} {C L M₀ M : ℝ}
  {W : ℕ → ℝ} {xs : H} {u : ℕ → H} {σ : ℝ}

/-- **The restarted accelerated cubic Newton method** [Nesterov, (4.2.54), Lemma 4.2.7][Nesterov],
with general parameters: let `f` be convex with an `L`-Lipschitz Hessian and grow as
`σ / 3 ‖y - x⋆‖³ ≤ f y - f x⋆`, which holds if `f` is uniformly convex of degree `3` and `x⋆`
minimizes `f`. If every `u (k + 1)` is the `m`-th iterate of a run from `u k` and
`L + M₀ + C ≤ 2 q σ W m`, then `‖u k - x⋆‖³` and `f (u k) - f x⋆` decrease at least by the factor
`q` in every stage. -/
theorem acceleratedCubicNewton_restart
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ y z, ‖A y - A z‖ ≤ L * ‖y - z‖) (hL0 : 0 ≤ L)
    (hM₀ : L ≤ M₀) (hM : 2 * L ≤ M) (hC : 0 < C) (hW1 : W 1 = 1)
    (hW : ∀ k, 1 ≤ k → W k ≤ W (k + 1))
    (hweight : ∀ k, 1 ≤ k → 8 * (L + M) * (W (k + 1) - W k) ^ 3 ≤ 9 * C * W (k + 1) ^ 2)
    (hσ : 0 < σ) (hgrow : ∀ y, σ / 3 * ‖y - xs‖ ^ 3 ≤ f y - f xs) {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    (hq : L + M₀ + C ≤ 2 * q * σ * W m)
    (hu : ∀ k, ∃ x y v, IsAcceleratedCubicNewtonRun f g A C M₀ M W x y v ∧ x 0 = u k ∧
      x m = u (k + 1)) (k : ℕ) :
    ‖u k - xs‖ ^ 3 ≤ q ^ k * ‖u 0 - xs‖ ^ 3 ∧ f (u k) - f xs ≤ q ^ k * (f (u 0) - f xs) := by
  have hWm : 0 < W m := by
    clear hq hu
    induction m, hm using Nat.le_induction with
    | base => exact hW1 ▸ one_pos
    | succ k hk ih => exact ih.trans_le (hW k hk)
  have hq0 : 0 ≤ q := by
    by_contra hq0
    have : 2 * q * σ * W m < 0 := by
      have := mul_neg_of_neg_of_pos (not_le.1 hq0) (mul_pos hσ hWm)
      linarith
    linarith
  have key : ∀ k, f (u (k + 1)) - f xs ≤ q * (σ / 3 * ‖u k - xs‖ ^ 3) := fun k ↦ by
    obtain ⟨x, y, v, h, h0, h1⟩ := hu k
    have h2 := h.mul_sub_le hf hg hA hL hL0 hM₀ hM hC hW1 hW hweight hm xs
    rw [h0, h1, norm_sub_rev] at h2
    refine le_of_mul_le_mul_left (h2.trans ?_) hWm
    calc (L + M₀ + C) / 6 * ‖u k - xs‖ ^ 3 ≤ 2 * q * σ * W m / 6 * ‖u k - xs‖ ^ 3 := by gcongr
      _ = _ := by ring
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · have h1 := (hgrow (u (k + 1))).trans (key k)
      have h2 : ‖u (k + 1) - xs‖ ^ 3 ≤ q * ‖u k - xs‖ ^ 3 := by
        refine le_of_mul_le_mul_left ?_ (by positivity : 0 < σ / 3)
        linarith
      calc _ ≤ q * ‖u k - xs‖ ^ 3 := h2
        _ ≤ q * (q ^ k * ‖u 0 - xs‖ ^ 3) := by gcongr; exact ih.1
        _ = _ := by ring
    · calc _ ≤ q * (σ / 3 * ‖u k - xs‖ ^ 3) := key k
        _ ≤ q * (f (u k) - f xs) := by gcongr; exact hgrow _
        _ ≤ q * (q ^ k * (f (u 0) - f xs)) := by gcongr; exact ih.2
        _ = _ := by ring

/-- **The restarted accelerated cubic Newton method** [Nesterov, Lemma 4.2.7][Nesterov] with the
parameters of `ConvexAnalysis.IsAcceleratedCubicNewtonRun.mul_sub_le_fourteen` and stages of the
length `m` with `42 e L ≤ σ m (m + 1) (m + 2)`: the factor per stage is `1 / e`. The book has
`m³ ≥ 24 e L / σ` from its constant `8`; Lemma 8 of the discussion paper [Nesterov
2008][Nesterov2008] uses `m³ ≥ 42 e L / σ`. -/
theorem acceleratedCubicNewton_restart_exp
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ y z, ‖A y - A z‖ ≤ L * ‖y - z‖) (hL0 : 0 < L)
    (hσ : 0 < σ) (hgrow : ∀ y, σ / 3 * ‖y - xs‖ ^ 3 ≤ f y - f xs) {m : ℕ}
    (hmσ : 42 * Real.exp 1 * L ≤ σ * (m * (m + 1) * (m + 2)))
    (hu : ∀ k, ∃ x y v, IsAcceleratedCubicNewtonRun f g A (12 * L) L (2 * L) cubicWeight x y v ∧
      x 0 = u k ∧ x m = u (k + 1)) (k : ℕ) :
    ‖u k - xs‖ ^ 3 ≤ Real.exp (-k) * ‖u 0 - xs‖ ^ 3 ∧
      f (u k) - f xs ≤ Real.exp (-k) * (f (u 0) - f xs) := by
  have hm : 1 ≤ m := by
    by_contra h
    obtain rfl : m = 0 := by omega
    have : 0 < 42 * Real.exp 1 * L := by positivity
    simp at hmσ
    linarith
  have h := acceleratedCubicNewton_restart (q := Real.exp (-1)) hf hg hA hL hL0.le le_rfl le_rfl
    (by positivity) cubicWeight_one (fun k _ ↦ cubicWeight_le_succ k)
    ((forall_cubicWeight_condition_iff (by positivity)).2 (by linarith)) hσ hgrow hm (by
      have h1 := Real.exp_pos 1
      rw [Real.exp_neg, cubicWeight]
      field_simp
      linarith) hu k
  rwa [← Real.exp_natCast_mul, mul_neg_one] at h

/-- The last step of the restart scheme, the display before [Nesterov, (4.2.56)][Nesterov]: a cubic
Newton step with `M = L` from a point `z` with `‖z - x⋆‖³ ≤ ρ`, for example
`ρ = e^(-k) ‖u 0 - x⋆‖³`, has `f (z + h) - f x⋆ ≤ L / 3 ρ`. -/
theorem IsCubicNewtonStep.sub_le_of_norm_pow_le (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ y z, ‖A y - A z‖ ≤ L * ‖y - z‖) (hL0 : 0 ≤ L)
    {z h : H} (hs : IsCubicNewtonStep g A L z h) {ρ : ℝ} (hz : ‖z - xs‖ ^ 3 ≤ ρ) :
    f (z + h) - f xs ≤ L / 3 * ρ := by
  have h1 := hs.apply_add_le_add (y := xs) hg hA (fun z _ ↦ hL z _) (fun z _ ↦ hL z _) le_rfl hL0
  rw [norm_sub_rev] at h1
  linarith [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ L / 3)]

/-- **Restarts for strongly convex functions** (after [Nesterov, Theorem 4.2.4][Nesterov],
(4.2.67)): let `f` be convex with an `L`-Lipschitz Hessian and grow as
`σ / 2 ‖y - x⋆‖² ≤ f y - f x⋆`, as for `σ`-strongly convex `f`, and let `‖u 0 - x⋆‖ ≤ R`. If the
stage `k` has the length `m k ≥ 1` with `112 L R ≤ 2 ^ k σ m (m + 1) (m + 2)`, then
`‖u k - x⋆‖ ≤ R / 2 ^ k` and `f (u k) - f x⋆ ≤ (f (u 0) - f x⋆) / 4 ^ k`. The stage lengths shrink
by the factor `2^(-1/3)`, but are integers here, which the book's rule `m (k + 1) = 2^(-1/3) m k`
does not give. The book starts at `T_L(x₀)` with `‖x₀ - x⋆‖ ≤ R`; the theorem starts at `x₀` itself,
since the step to `T_L(x₀)` can increase the distance to `x⋆`
(`ConvexAnalysis.exists_isCubicNewtonStep_norm_lt`). -/
theorem acceleratedCubicNewton_restart_of_strongConvex
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ y z, ‖A y - A z‖ ≤ L * ‖y - z‖) (hL0 : 0 < L)
    (hσ : 0 < σ) (hgrow : ∀ y, σ / 2 * ‖y - xs‖ ^ 2 ≤ f y - f xs) {m : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k)
    {R : ℝ} (hR : ‖u 0 - xs‖ ≤ R)
    (hmσ : ∀ k, 112 * L * R ≤ 2 ^ k * σ * (m k * (m k + 1) * (m k + 2)))
    (hu : ∀ k, ∃ x y v, IsAcceleratedCubicNewtonRun f g A (12 * L) L (2 * L) cubicWeight x y v ∧
      x 0 = u k ∧ x (m k) = u (k + 1)) (k : ℕ) :
    ‖u k - xs‖ ≤ R / 2 ^ k ∧ f (u k) - f xs ≤ (f (u 0) - f xs) / 4 ^ k := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  induction k with
  | zero => simpa using hR
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨x, y, v, h, h0, h1⟩ := hu k
    have h2 := h.mul_sub_le_fourteen hf hg hA hL hL0 (hm k) xs
    rw [h0, h1, norm_sub_rev] at h2
    have hmk : (0 : ℝ) < m k := by exact_mod_cast hm k
    have hN : (0 : ℝ) < m k * (m k + 1) * (m k + 2) := by positivity
    have h3 : 14 * L * (R / 2 ^ k) ≤ σ / 8 * (m k * (m k + 1) * (m k + 2)) := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith [hmσ k]
    -- one stage: `f (u (k + 1)) - f x⋆ ≤ σ / 8 ‖u k - x⋆‖²`
    have h4 : f (u (k + 1)) - f xs ≤ σ / 8 * ‖u k - xs‖ ^ 2 := by
      refine le_of_mul_le_mul_left (h2.trans ?_) hN
      calc 14 * L * ‖u k - xs‖ ^ 3 = 14 * L * ‖u k - xs‖ * ‖u k - xs‖ ^ 2 := by ring
        _ ≤ 14 * L * (R / 2 ^ k) * ‖u k - xs‖ ^ 2 := by gcongr
        _ ≤ σ / 8 * (m k * (m k + 1) * (m k + 2)) * ‖u k - xs‖ ^ 2 := by gcongr
        _ = _ := by ring
    constructor
    · have h5 : ‖u (k + 1) - xs‖ ^ 2 ≤ (‖u k - xs‖ / 2) ^ 2 := by
        refine le_of_mul_le_mul_left ?_ (by positivity : 0 < σ / 2)
        linarith [hgrow (u (k + 1))]
      have h6 := le_of_sq_le_sq h5 (by positivity)
      rw [pow_succ, ← div_div]
      linarith
    · rw [pow_succ, ← div_div]
      linarith [hgrow (u k)]

/-- The values of the restarts of `ConvexAnalysis.acceleratedCubicNewton_restart_of_strongConvex` in
terms of `R` alone: `f (u (k + 1)) - f x⋆ ≤ σ / 2 (R / 2 ^ (k + 1))²`. -/
theorem acceleratedCubicNewton_restart_of_strongConvex_apply_le
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ y z, ‖A y - A z‖ ≤ L * ‖y - z‖) (hL0 : 0 < L)
    (hσ : 0 < σ) (hgrow : ∀ y, σ / 2 * ‖y - xs‖ ^ 2 ≤ f y - f xs) {m : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k)
    {R : ℝ} (hR : ‖u 0 - xs‖ ≤ R)
    (hmσ : ∀ k, 112 * L * R ≤ 2 ^ k * σ * (m k * (m k + 1) * (m k + 2)))
    (hu : ∀ k, ∃ x y v, IsAcceleratedCubicNewtonRun f g A (12 * L) L (2 * L) cubicWeight x y v ∧
      x 0 = u k ∧ x (m k) = u (k + 1)) (k : ℕ) :
    f (u (k + 1)) - f xs ≤ σ / 2 * (R / 2 ^ (k + 1)) ^ 2 := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have ih := (acceleratedCubicNewton_restart_of_strongConvex hf hg hA hL hL0 hσ hgrow hm hR hmσ
    hu k).1
  obtain ⟨x, y, v, h, h0, h1⟩ := hu k
  have h2 := h.mul_sub_le_fourteen hf hg hA hL hL0 (hm k) xs
  rw [h0, h1, norm_sub_rev] at h2
  have hmk : (0 : ℝ) < m k := by exact_mod_cast hm k
  have hN : (0 : ℝ) < m k * (m k + 1) * (m k + 2) := by positivity
  refine le_of_mul_le_mul_left (h2.trans ?_) hN
  have h3 : 14 * L * (R / 2 ^ k) ≤ σ / 8 * (m k * (m k + 1) * (m k + 2)) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [hmσ k]
  calc _ ≤ 14 * L * (R / 2 ^ k) ^ 3 := by gcongr
    _ = 14 * L * (R / 2 ^ k) * (R / 2 ^ k) ^ 2 := by ring
    _ ≤ σ / 8 * (m k * (m k + 1) * (m k + 2)) * (R / 2 ^ k) ^ 2 := by gcongr
    _ = _ := by rw [pow_succ 2 k, ← div_div]; ring

end Restart

/-! ### A cubic step away from the minimizer -/

section Expansion

open InnerProductSpace (rankOne)

/-- The derivative of `(t⁺)² / 2` is `t⁺`. -/
private theorem hasDerivAt_max_sq (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max t 0 ^ 2 / 2) (max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [max_eq_right (mem_Iio.1 hs).le]
  · rw [hasDerivAt_iff_tendsto_slope, max_self]
    have h : Tendsto (fun s : ℝ ↦ max s 0 / 2) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ ↦ max s 0 / 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hs' : s ≠ 0 := hs
    rcases le_total s 0 with h0 | h0
    · simp [slope_def_field, h0]
    · simp only [slope_def_field, max_eq_left h0, max_self]; field_simp; ring
  · rw [max_eq_left ht.le]
    have h := ((hasDerivAt_id t).pow 2).div_const 2
    refine (h.congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp [max_eq_left (mem_Ioi.1 hs).le]

/-- The derivative of `(t⁺)³ / 6` is `(t⁺)² / 2`. -/
private theorem hasDerivAt_max_pow_three (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max t 0 ^ 3 / 6) (max t 0 ^ 2 / 2) t := by
  have h := ((hasDerivAt_max_sq t).mul (hasDerivAt_id t)).div_const 3
  have e : ∀ s : ℝ, max s 0 ^ 2 * s = max s 0 ^ 3 := fun s ↦ by
    rcases le_total s 0 with h0 | h0
    · simp [h0]
    · rw [max_eq_left h0]; ring
  have e' : max t 0 * t = max t 0 ^ 2 := by
    rcases le_total t 0 with h0 | h0
    · simp [h0]
    · rw [max_eq_left h0]; ring
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · simp only [id, mul_one, e']; ring
  · simp only [Pi.mul_apply, id]; rw [← e s]; ring

/-- The function `K / 2 ⟪a, y⟫² + N / 2 ⟪b, y⟫² + ((⟪d, y⟫ - c)⁺)³ / 6` of the example below. -/
private noncomputable def hingeCubic (a b d : H) (K N c : ℝ) (y : H) : ℝ :=
  K / 2 * ⟪a, y⟫_ℝ ^ 2 + N / 2 * ⟪b, y⟫_ℝ ^ 2 + max (⟪d, y⟫_ℝ - c) 0 ^ 3 / 6

/-- Its gradient. -/
private noncomputable def hingeCubicGrad (a b d : H) (K N c : ℝ) (y : H) : H :=
  (K * ⟪a, y⟫_ℝ) • a + (N * ⟪b, y⟫_ℝ) • b + (max (⟪d, y⟫_ℝ - c) 0 ^ 2 / 2) • d

/-- Its Hessian. -/
private noncomputable def hingeCubicHess (a b d : H) (K N c : ℝ) (y : H) : H →L[ℝ] H :=
  K • rankOne ℝ a a + N • rankOne ℝ b b + max (⟪d, y⟫_ℝ - c) 0 • rankOne ℝ d d

private theorem hasGradientAt_hingeCubic [CompleteSpace H] (a b d : H) (K N c : ℝ) (y : H) :
    HasGradientAt (hingeCubic a b d K N c) (hingeCubicGrad a b d K N c y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hl := fun e : H ↦ (innerSL ℝ e).hasFDerivAt (x := y)
  have h := ((((hl a).pow 2).const_mul (K / 2)).add (((hl b).pow 2).const_mul (N / 2))).add
    ((hasDerivAt_max_pow_three (⟪d, y⟫_ℝ - c)).comp_hasFDerivAt y ((hl d).sub_const c))
  refine h.congr_fderiv ?_
  ext v
  simp [hingeCubicGrad]
  ring

private theorem hasFDerivAt_hingeCubicGrad (a b d : H) (K N c : ℝ) (y : H) :
    HasFDerivAt (hingeCubicGrad a b d K N c) (hingeCubicHess a b d K N c y) y := by
  have hl := fun e : H ↦ (innerSL ℝ e).hasFDerivAt (x := y)
  have h := (((hl a).const_mul K).smul_const a).add (((hl b).const_mul N).smul_const b) |>.add
    (((hasDerivAt_max_sq (⟪d, y⟫_ℝ - c)).comp_hasFDerivAt y ((hl d).sub_const c)).smul_const d)
  refine h.congr_fderiv ?_
  ext1 v
  simp [hingeCubicHess, smul_smul]

private theorem norm_hingeCubicHess_sub_le (a b : H) {d : H} (hd : ‖d‖ = 1) (K N c : ℝ) (y z : H) :
    ‖hingeCubicHess a b d K N c y - hingeCubicHess a b d K N c z‖ ≤ 1 * ‖y - z‖ := by
  have e : hingeCubicHess a b d K N c y - hingeCubicHess a b d K N c z =
      (max (⟪d, y⟫_ℝ - c) 0 - max (⟪d, z⟫_ℝ - c) 0) • rankOne ℝ d d := by
    simp only [hingeCubicHess, sub_smul]; abel
  rw [e, norm_smul, InnerProductSpace.norm_rankOne, hd, mul_one, mul_one, Real.norm_eq_abs, one_mul]
  calc _ ≤ |(⟪d, y⟫_ℝ - c) - (⟪d, z⟫_ℝ - c)| := abs_max_sub_max_le_abs _ _ _
    _ = |⟪d, y - z⟫_ℝ| := by rw [inner_sub_right]; ring_nf
    _ ≤ ‖d‖ * ‖y - z‖ := abs_real_inner_le_norm _ _
    _ = _ := by rw [hd, one_mul]

/-- **A cubic Newton step can increase the distance to the minimizer.** For
`f x = 81/5450 x₁² + 4959/125 x₂² + ((3/5 x₁ + 4/5 x₂ - 41/5)⁺)³ / 6` on `ℝ²`, which is strongly
convex with the minimizer `0` and a `1`-Lipschitz Hessian, the step with `M = L = 1` leads from
`(12, 5)`, at the distance `13`, to `(327/25, 1/5)`, whose distance is larger. So the induction in
the proof of [Nesterov, Theorem 4.2.4][Nesterov], which starts at `y₀ = T_L(x₀)` and needs
`‖y₀ - x⋆‖ ≤ R`, does not follow from `‖x₀ - x⋆‖ ≤ R`. -/
theorem exists_isCubicNewtonStep_norm_lt :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (σ : ℝ) (x h : EuclideanSpace ℝ (Fin 2)),
      (∀ y, HasGradientAt f (g y) y) ∧ (∀ y, HasFDerivAt g (A y) y) ∧
      (∀ y z, ‖A y - A z‖ ≤ 1 * ‖y - z‖) ∧ 0 < σ ∧ (∀ y v, σ * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ) ∧
      IsMinOn f univ 0 ∧ IsCubicNewtonStep g A 1 x h ∧ ‖x - 0‖ < ‖x + h - 0‖ := by
  have hin : ∀ a b : EuclideanSpace ℝ (Fin 2), ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hns : ∀ a : EuclideanSpace ℝ (Fin 2), ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := fun a ↦ by
    rw [← real_inner_self_eq_norm_sq, hin]; ring
  have hd : ‖(!₂[3 / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, hns]; norm_num
  have hlow : ∀ y v : EuclideanSpace ℝ (Fin 2), 81 / 2725 * ‖v‖ ^ 2 ≤
      ⟪hingeCubicHess !₂[1, 0] !₂[0, 1] !₂[3 / 5, 4 / 5] (81 / 2725) (9918 / 125) (41 / 5) y v,
        v⟫_ℝ := fun y v ↦ by
    have hp : 0 ≤ max (⟪!₂[3 / 5, 4 / 5], y⟫_ℝ - 41 / 5) 0 := le_max_right _ _
    simp only [hingeCubicHess, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      inner_add_left, real_inner_smul_left, hns]
    have h := mul_nonneg hp (mul_self_nonneg ⟪(!₂[3 / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ)
    have h1 : ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ = v 0 := by rw [hin]; simp
    have h2 : ⟪(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ = v 1 := by rw [hin]; simp
    rw [h1, h2]
    nlinarith [sq_nonneg (v 1)]
  refine ⟨hingeCubic !₂[1, 0] !₂[0, 1] !₂[3 / 5, 4 / 5] (81 / 2725) (9918 / 125) (41 / 5), _, _,
    81 / 2725, !₂[12, 5], !₂[27 / 25, -24 / 5], hasGradientAt_hingeCubic _ _ _ _ _ _,
    hasFDerivAt_hingeCubicGrad _ _ _ _ _ _, norm_hingeCubicHess_sub_le _ _ hd _ _ _, by norm_num,
    hlow, fun y _ ↦ ?_, ⟨?_, fun v ↦ ?_⟩, ?_⟩
  · have h0 : hingeCubic (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] !₂[3 / 5, 4 / 5]
        (81 / 2725) (9918 / 125) (41 / 5) 0 = 0 := by
      simp only [hingeCubic, inner_zero_right]; norm_num
    have hp : 0 ≤ max (⟪!₂[3 / 5, 4 / 5], y⟫_ℝ - 41 / 5) 0 := le_max_right _ _
    change hingeCubic _ _ _ _ _ _ 0 ≤ hingeCubic _ _ _ _ _ _ y
    rw [h0, hingeCubic]
    positivity
  · have hr : ‖(!₂[27 / 25, -24 / 5] : EuclideanSpace ℝ (Fin 2))‖ = 123 / 25 := by
      rw [← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero, hns]; norm_num
    have hp :
        max (⟪(!₂[3 / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2)), !₂[12, 5]⟫_ℝ - 41 / 5) 0 = 3 := by
      rw [hin]; norm_num
    rw [hr]
    simp only [hingeCubicGrad, hingeCubicHess, add_apply, smul_apply,
      InnerProductSpace.rankOne_apply, hin]
    ext i
    fin_cases i <;> simp <;> norm_num
  · refine le_trans ?_ ((by positivity : (0 : ℝ) ≤ 81 / 2725 * ‖v‖ ^ 2).trans (hlow _ v))
    rw [neg_nonpos]; positivity
  · rw [sub_zero, sub_zero, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hns, hns]
    norm_num

end Expansion

end ConvexAnalysis
