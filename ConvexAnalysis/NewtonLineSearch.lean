/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.LineSearchRates
public import ConvexAnalysis.QuasiNewton
public import ConvexAnalysis.Kantorovich

/-!
# Newton's method in line search methods

Newton's method `x (k + 1) = x k - ∇²f (x k)⁻¹ ∇f (x k)` and Newton-like directions in line
search methods [NW, Sections 3.3, 3.4][NW]: the local quadratic convergence of Newton's method
and of the gradients, the acceptance of the unit step by the Armijo, Wolfe and Goldstein
conditions near a nondegenerate minimizer with superlinear convergence, and global convergence of
Newton's method with Hessian modification.

## Main statements

* `ConvexAnalysis.newton_quadratic`: **local quadratic convergence of Newton's method**
  [NW, Theorem 3.5 (i), (ii)][NW]: for `f' x⋆ = 0`, an invertible Hessian `A x⋆` with
  `‖A x⋆⁻¹‖ ≤ β`, an `L`-Lipschitz Hessian on `closedBall x⋆ ρ` and `β L ρ ≤ 1/2`, Newton's
  iterates from the ball converge to `x⋆` with `‖x (k + 1) - x⋆‖ ≤ β L ‖x k - x⋆‖²` (NW's (3.33)).
* `ConvexAnalysis.norm_apply_newtonSeq_succ_le`: **the gradients converge quadratically**
  [NW, Theorem 3.5 (iii)][NW], `‖f' (x (k + 1))‖ ≤ 2 L β² ‖f' (x k)‖²`.
* `ConvexAnalysis.eventually_armijoCondition_one`, `ConvexAnalysis.eventually_wolfeConditions_one`,
  `ConvexAnalysis.eventually_strongWolfeConditions_one`,
  `ConvexAnalysis.eventually_goldsteinConditions_one`: **the unit step is eventually admissible**
  [NW, Theorem 3.6 (i)][NW]: if `x k → x⋆`, `f' x⋆ = 0`, `f'` is strictly differentiable at `x⋆`
  with derivative `A`, `μ ‖z‖² ≤ ⟪A z, z⟫`, and `f' (x k) + A (p k) = o(‖p k‖)`, then the step `1`
  satisfies these conditions for `0 ≤ c₁ < 1/2` (and `c₂ > 0`) for all large `k`;
  `ConvexAnalysis.eventually_inner_le_of_isLittleO_add_apply`: the `p k` are eventually descent
  directions.
* `ConvexAnalysis.isLittleO_sub_of_eventually_eq_add`: **superlinear convergence with unit
  steps** [NW, Theorem 3.6 (ii)][NW]; `ConvexAnalysis.isLittleO_add_apply_of_tendsto` and
  `ConvexAnalysis.isLittleO_add_apply_of_newton`: NW's (3.35) with the Hessians at the iterates,
  and Newton's directions, satisfy the hypothesis.
* `ConvexAnalysis.inv_mul_le_neg_inner_of_apply_eq_neg`: `cos θ ≥ 1 / C` for directions
  `B p = -∇f` with `B` of condition number at most `C` [NW, (3.19)][NW];
  `ConvexAnalysis.modifiedNewton_tendsto_gradient_of_wolfeConditions`,
  `ConvexAnalysis.modifiedNewton_tendsto_gradient_of_goldsteinConditions`: **global convergence
  of Newton's method with Hessian modification** under the bounded modified factorization
  property [NW, (3.39)][NW], with Wolfe or Goldstein steps.

## Implementation notes

The gradient is a map `f' : H → H` and the Hessian a map `A : H → H →L[ℝ] H` with
`HasFDerivAt f' (A x) x`, as in `Kantorovich.lean`, whose local theorem
(`ConvexAnalysis.norm_newtonSeq_succ_sub_le_of_mem_closedBall`, for `F = f'`) gives Theorem 3.5;
Newton's iterates are `ConvexAnalysis.newtonSeq f' A x₀`. Only invertibility of `A x⋆` is used,
not positive definiteness (NW: the second-order sufficient conditions); NW choose
`‖x₀ - x⋆‖ ≤ min r (1 / (2 L ‖A x⋆⁻¹‖))` with `r` such that `‖A (x k)⁻¹‖ ≤ 2 ‖A x⋆⁻¹‖`, and
`β L ρ ≤ 1/2` gives both. The step bound `‖x (k + 1) - x k‖ ≤ 2 β ‖f' (x k)‖` is proved from
`A x⋆ p = A (x k) p + (A x⋆ - A (x k)) p` without inverting `A (x k)` again.

Theorem 3.6 is stated with NW's condition (3.35) in the form `f' (x k) + A (p k) = o(‖p k‖)` with
the Hessian `A` at `x⋆`, which is equivalent to (3.35) when the Hessian is continuous at `x⋆`
(`ConvexAnalysis.isLittleO_add_apply_of_tendsto`) and is (3.36) for quasi-Newton directions; `f'`
needs only a strict derivative at `x⋆` (NW: `f` twice continuously differentiable), and
`μ ‖z‖² ≤ ⟪A z, z⟫` replaces positive definiteness (equivalent in finite dimension). NW allow
`c₁ ≤ 1/2`; for `c₁ = 1/2` the unit step need not be admissible: for `f x = x² / 2 - x⁴ / 4` on `ℝ`
and Newton's directions it violates the Armijo condition at every `x ∈ (0, 1/2]`
(`verify/NonVacuity.lean`), since `f (x + p) - f x - ⟪f' x, p⟫ / 2 = -p³ (x + p / 4) > 0`. The
superlinear rate comes from `ConvexAnalysis.isLittleO_sub_of_isLittleO_add_apply` of
`QuasiNewton.lean`, the core of the Dennis–Moré theorem.

Hessian modification is stated for any matrices `B k` with `B k (p k) = -f' (x k)`,
`m k ‖z‖² ≤ ⟪B k z, z⟫`, `‖B k z‖ ≤ M k ‖z‖` and `M k ≤ C m k`, the bounded condition number of
(3.39), without a model of the modification `E k` (eigenvalue modification and modified Cholesky
factorizations are algorithms on matrices and are not formalized). NW's Theorem 3.8 is stated
for `f` twice continuously differentiable with a compact level set and the property "bounded
condition number whenever the Hessians are bounded", and proved by reference to
Moré–Sorensen; here the conclusion `f' (x k) → 0` is derived from Zoutendijk's theorem as in
NW's (3.19), (3.20), with a Lipschitz gradient on the level set (Wolfe steps) or on a convex set
containing it (Goldstein steps).

Left out: the modification strategies of [NW, Section 3.4][NW] (eigenvalue modification,
modified Cholesky and symmetric indefinite factorizations), the quadratic rate of Algorithm 3.2
when the modification eventually vanishes (it combines Theorems 3.5 and 3.6 with an assumption
on the strategy), and Newton's method with negative curvature directions.

Mathlib has Newton's method only for polynomials (`Polynomial.newtonMap`) and no line search
methods; no open Mathlib PR proposes Newton's method for optimization (searched on 2026-12-03 for
Newton method, Newton's method, quadratic convergence, Hessian: the open PRs #42957 and #43052
define Hessians on manifolds). optlib has no Newton method. ReasBook's formalization of
[Sun–Yuan][SunYuan2006] (branch v4.30.0) treats Newton's method and modified Newton methods in its
Chapter 3, with matrices on `EuclideanSpace ℝ (Fin n)`; nothing is adapted from it.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Sections
  3.2–3.4 ((3.19), (3.20), (3.30), (3.33), (3.35), (3.36), (3.39), Theorems 3.5, 3.6 and 3.8,
  Algorithm 3.2).
* [W. Sun, Y.-X. Yuan, *Optimization Theory and Methods: Nonlinear Programming*][SunYuan2006],
  Springer, 2006, Chapter 3.
* [J. E. Dennis, J. J. Moré, *A characterization of superlinear convergence and its application
  to quasi-Newton methods*][DennisMore1974], Math. Comp. 28 (1974), 549–560.

## Tags

Newton's method, quadratic convergence, superlinear convergence, unit step, Armijo condition,
Wolfe conditions, Goldstein conditions, Hessian modification, condition number
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Local quadratic convergence of Newton's method -/

section Newton

variable {f' : H → H} {A : H → H →L[ℝ] H} {xs x₀ : H} {ρ β L : ℝ}

section Hyp

variable (hfs : f' xs = 0) (hA : (A xs).IsInvertible) (hβ : ‖(A xs).inverse‖ ≤ β) (hL0 : 0 ≤ L)
  (hf : ∀ x ∈ closedBall xs ρ, HasFDerivAt f' (A x) x)
  (hL : ∀ x ∈ closedBall xs ρ, ∀ y ∈ closedBall xs ρ, ‖A x - A y‖ ≤ L * ‖x - y‖)
  (hρ : β * L * ρ ≤ 1 / 2) (hx₀ : x₀ ∈ closedBall xs ρ)

include hfs hA hβ hL0 hf hL hρ hx₀

/-- The hypotheses of the local theorem of `Kantorovich.lean` with `ω = β L`. -/
private theorem newton_aux :
    (∀ k, newtonSeq f' A x₀ k ∈ closedBall xs ρ) ∧
      (∀ k, (A (newtonSeq f' A x₀ k)).IsInvertible) ∧
      (∀ k, ‖newtonSeq f' A x₀ (k + 1) - xs‖ ≤ β * L * ‖newtonSeq f' A x₀ k - xs‖ ^ 2 /
        (2 * (1 - β * L * ‖newtonSeq f' A x₀ k - xs‖))) ∧
      Tendsto (newtonSeq f' A x₀) atTop (𝓝 xs) := by
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hω : 0 ≤ β * L := mul_nonneg hβ0 hL0
  have hF : ∀ x ∈ closedBall xs ρ, HasFDerivWithinAt f' (A x) (closedBall xs ρ) x :=
    fun x hx ↦ (hf x hx).hasFDerivWithinAt
  have hL' := norm_inverse_comp_sub_le (F' := A) (x₀ := xs) hβ hL
  have hρ' : β * L * ρ < 2 / 3 := by linarith
  exact ⟨newtonSeq_mem_closedBall_of_mem_closedBall hfs hA hω subset_rfl hF hL' hρ' hx₀,
    isInvertible_newtonSeq_of_mem_closedBall hfs hA hω subset_rfl hF hL' hρ' hx₀,
    norm_newtonSeq_succ_sub_le_of_mem_closedBall hfs hA hω subset_rfl hF hL' hρ' hx₀,
    tendsto_newtonSeq_of_mem_closedBall hfs hA hω subset_rfl hF hL' hρ' hx₀⟩

/-- **Newton's method converges quadratically** [NW, Theorem 3.5 (i), (ii)][NW]: let `f'` (the
gradient of `f`) vanish at `x⋆`, with derivative `A x` (the Hessian `∇²f x`) on
`closedBall x⋆ ρ`, `A x⋆` invertible with `‖A x⋆⁻¹‖ ≤ β`, `A` `L`-Lipschitz on the ball and
`β L ρ ≤ 1/2`. Then from every `x₀` in the ball the Newton iterates
`x (k + 1) = x k - A (x k)⁻¹ f' (x k)` stay in the ball, the matrices `A (x k)` are invertible, the
iterates converge to `x⋆`, and `‖x (k + 1) - x⋆‖ ≤ β L ‖x k - x⋆‖²`, NW's (3.33) with
`L̃ = L ‖∇²f x⋆⁻¹‖`. NW choose `‖x₀ - x⋆‖ ≤ min r (1 / (2 L̃))`, with `r` such that
`‖∇²f (x k)⁻¹‖ ≤ 2 ‖∇²f x⋆⁻¹‖`; here `β L ρ ≤ 1/2` gives both. No positive definiteness is needed,
only invertibility of `A x⋆`; the statement is the local theorem
`ConvexAnalysis.norm_newtonSeq_succ_sub_le_of_mem_closedBall` of `Kantorovich.lean` for
`F = f'`. -/
theorem newton_quadratic :
    (∀ k, newtonSeq f' A x₀ k ∈ closedBall xs ρ) ∧
      (∀ k, (A (newtonSeq f' A x₀ k)).IsInvertible) ∧
      Tendsto (newtonSeq f' A x₀) atTop (𝓝 xs) ∧
      ∀ k, ‖newtonSeq f' A x₀ (k + 1) - xs‖ ≤ β * L * ‖newtonSeq f' A x₀ k - xs‖ ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := newton_aux hfs hA hβ hL0 hf hL hρ hx₀
  refine ⟨h1, h2, h4, fun k ↦ (h3 k).trans ?_⟩
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have he := mem_closedBall_iff_norm.1 (h1 k)
  set e := ‖newtonSeq f' A x₀ k - xs‖
  have hωe : β * L * e ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left he (mul_nonneg hβ0 hL0)).trans hρ
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ β * L * e ^ 2 := by positivity
  nlinarith

/-- **The Newton step is bounded by the gradient**: under the hypotheses of
`ConvexAnalysis.newton_quadratic`, `‖x (k + 1) - x k‖ ≤ 2 β ‖f' (x k)‖`, from
`‖A (x k)⁻¹‖ ≤ 2 ‖A x⋆⁻¹‖`. -/
theorem norm_newtonSeq_succ_sub_le_mul_norm (k : ℕ) :
    ‖newtonSeq f' A x₀ (k + 1) - newtonSeq f' A x₀ k‖ ≤
      2 * β * ‖f' (newtonSeq f' A x₀ k)‖ := by
  obtain ⟨h1, h2, -, -⟩ := newton_aux hfs hA hβ hL0 hf hL hρ hx₀
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  set y := newtonSeq f' A x₀ k
  set p := newtonSeq f' A x₀ (k + 1) - y
  have hp : A y p = -f' y := by
    simp only [p, newtonSeq_succ]
    exact apply_newtonMap_sub (h2 k)
  have hL' := norm_inverse_comp_sub_le (F' := A) (x₀ := xs) hβ hL
  -- `p = A x⋆⁻¹ (-f' y) + A x⋆⁻¹ ((A x⋆ - A y) p)`
  have hdec : p = (A xs).inverse (-f' y) + ((A xs).inverse ∘L (A xs - A y)) p := by
    rw [ContinuousLinearMap.comp_apply, ← map_add, sub_apply, ← hp, add_sub_cancel,
      hA.inverse_apply_self]
  have hys : ‖y - xs‖ ≤ ρ := mem_closedBall_iff_norm.1 (h1 k)
  have h3 : ‖((A xs).inverse ∘L (A xs - A y)) p‖ ≤ 1 / 2 * ‖p‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))
    refine (hL' xs (mem_closedBall_self ((norm_nonneg _).trans hys)) y (h1 k)).trans ?_
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hys (mul_nonneg hβ0 hL0)).trans hρ
  have h4 : ‖(A xs).inverse (-f' y)‖ ≤ β * ‖f' y‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_right hβ (norm_nonneg _)
  have h5 : ‖p‖ ≤ β * ‖f' y‖ + 1 / 2 * ‖p‖ := by
    calc ‖p‖ = ‖(A xs).inverse (-f' y) + ((A xs).inverse ∘L (A xs - A y)) p‖ := by
          rw [← hdec]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h4 h3)
  linarith

/-- **The gradients converge quadratically to zero** [NW, Theorem 3.5 (iii)][NW]: under the
hypotheses of `ConvexAnalysis.newton_quadratic`,
`‖f' (x (k + 1))‖ ≤ 2 L β² ‖f' (x k)‖²`, as in NW's proof. -/
theorem norm_apply_newtonSeq_succ_le (k : ℕ) :
    ‖f' (newtonSeq f' A x₀ (k + 1))‖ ≤ 2 * L * β ^ 2 * ‖f' (newtonSeq f' A x₀ k)‖ ^ 2 := by
  obtain ⟨h1, h2, -, -⟩ := newton_aux hfs hA hβ hL0 hf hL hρ hx₀
  set y := newtonSeq f' A x₀ k
  set y' := newtonSeq f' A x₀ (k + 1)
  have hp : A y (y' - y) = -f' y := by
    simp only [y', newtonSeq_succ]
    exact apply_newtonMap_sub (h2 k)
  have hseg : segment ℝ y y' ⊆ closedBall xs ρ :=
    (convex_closedBall xs ρ).segment_subset (h1 k) (h1 (k + 1))
  have hrem := norm_sub_sub_apply_le_of_segment_subset hseg
    (fun z hz ↦ (hf z hz).hasFDerivWithinAt) (fun z hz ↦ hL z (hseg hz) y (h1 k))
  rw [hp, sub_neg_eq_add, sub_add_cancel] at hrem
  have hstep := norm_newtonSeq_succ_sub_le_mul_norm hfs hA hβ hL0 hf hL hρ hx₀ k
  refine hrem.trans ?_
  calc L / 2 * ‖y' - y‖ ^ 2 ≤ L / 2 * (2 * β * ‖f' y‖) ^ 2 := by
        gcongr
    _ = 2 * L * β ^ 2 * ‖f' y‖ ^ 2 := by ring

end Hyp

end Newton

/-! ### Acceptance of the unit step and superlinear convergence -/

section UnitStep

variable {f : H → ℝ} {f' : H → H} {A : H →L[ℝ] H} {xs : H} {x p : ℕ → H} {μ c c₁ c₂ : ℝ}

section Hyp

variable (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hA : HasStrictFDerivAt f' A xs)
  (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (hxs : f' xs = 0)
  (hlim : Tendsto x atTop (𝓝 xs)) (hres : (fun k ↦ f' (x k) + A (p k)) =o[atTop] p)

omit [CompleteSpace H] in
include hA hμ hAμ hxs hlim hres in
/-- Under the condition `f' (x k) + A (p k) = o(‖p k‖)` (NW's (3.35) with the Hessian at `x⋆`)
and `x k → x⋆`, the steps tend to `0`: eventually `‖p k‖ ≤ 2 / μ ‖f' (x k)‖`. -/
theorem tendsto_zero_of_isLittleO_add_apply : Tendsto p atTop (𝓝 0) := by
  have hg : Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) := by
    have := hA.continuousAt.tendsto.comp hlim
    rwa [hxs] at this
  refine squeeze_zero_norm' (a := fun k ↦ 2 / μ * ‖f' (x k)‖) ?_ ?_
  · filter_upwards [hres.def (half_pos hμ)] with k hk
    have h1 := mul_norm_le_norm_apply_of_mul_norm_sq_le hAμ (p k)
    have h2 : ‖A (p k)‖ ≤ ‖f' (x k) + A (p k)‖ + ‖f' (x k)‖ := by
      calc ‖A (p k)‖ = ‖(f' (x k) + A (p k)) - f' (x k)‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith
  · simpa using (tendsto_norm_zero.comp hg).const_mul (2 / μ)

include hf hA hμ hAμ hxs hlim hres in
/-- The estimates behind [NW, Theorem 3.6][NW]: for every `ε > 0`, eventually
`|f (x + p) - f x - ⟪f' x, p⟫ - ⟪A p, p⟫ / 2| ≤ ε ‖p‖²`, `|⟪f' x, p⟫ + ⟪A p, p⟫| ≤ ε ‖p‖²` and
`|⟪f' (x + p), p⟫| ≤ 2 ε ‖p‖²` along `x = x k`, `p = p k`. -/
theorem eventually_unitStep_estimates {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
    |f (x k + p k) - f (x k) - ⟪f' (x k), p k⟫_ℝ - ⟪A (p k), p k⟫_ℝ / 2| ≤ ε * ‖p k‖ ^ 2 ∧
      |⟪f' (x k), p k⟫_ℝ + ⟪A (p k), p k⟫_ℝ| ≤ ε * ‖p k‖ ^ 2 ∧
      |⟪f' (x k + p k), p k⟫_ℝ| ≤ 2 * ε * ‖p k‖ ^ 2 := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1 hf
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_forall_norm_sub_sub_le_of_hasStrictFDerivAt hA hε
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hs1 : ball xs δ ⊆ ball xs δ₁ := ball_subset_ball (min_le_left _ _)
  have hs2 : ball xs δ ⊆ ball xs δ₂ := ball_subset_ball (min_le_right _ _)
  have hp := tendsto_zero_of_isLittleO_add_apply hA hμ hAμ hxs hlim hres
  have hxp : Tendsto (fun k ↦ x k + p k) atTop (𝓝 xs) := by simpa using hlim.add hp
  filter_upwards [hlim (ball_mem_nhds xs hδ), hxp (ball_mem_nhds xs hδ), hres.def hε]
    with k hk1 hk2 hk3
  have hk1 : x k ∈ ball xs δ := hk1
  have hk2 : x k + p k ∈ ball xs δ := hk2
  refine ⟨?_, ?_, ?_⟩
  · have h := abs_sub_sub_inner_sub_le (convex_ball xs δ) (fun y hy ↦ h₁ y (hs1 hy))
      (fun y hy z hz ↦ h₂ y (hs2 hy) z (hs2 hz)) hk1 hk2
    rw [add_sub_cancel_left] at h
    nlinarith [sq_nonneg ‖p k‖]
  · rw [← inner_add_left]
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (p k)])
  · have h := h₂ _ (hs2 hk2) _ (hs2 hk1)
    rw [add_sub_cancel_left] at h
    have e : f' (x k + p k) = (f' (x k + p k) - f' (x k) - A (p k)) + (f' (x k) + A (p k)) := by
      abel
    have h3 : ‖f' (x k + p k)‖ ≤ 2 * ε * ‖p k‖ := by
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (p k)])

include hf hA hμ hAμ hxs hlim hres in
/-- **The directions are eventually descent directions** (part of [NW, Theorem 3.6][NW]): under
its hypotheses, eventually `⟪f' (x k), p k⟫ ≤ -μ / 2 ‖p k‖²`. -/
theorem eventually_inner_le_of_isLittleO_add_apply :
    ∀ᶠ k in atTop, ⟪f' (x k), p k⟫_ℝ ≤ -(μ / 2) * ‖p k‖ ^ 2 := by
  filter_upwards [eventually_unitStep_estimates hf hA hμ hAμ hxs hlim hres (half_pos hμ)]
    with k hk
  have := hAμ (p k)
  have := (abs_le.1 hk.2.1).2
  linarith

include hf hA hμ hAμ hxs hlim hres in
/-- **The unit step eventually satisfies the Armijo condition** [NW, Theorem 3.6 (i)][NW]: let
`f` have the gradient `f'` near `x⋆`, `f' x⋆ = 0`, `f'` strictly differentiable at `x⋆` with
derivative `A`, `μ ‖z‖² ≤ ⟪A z, z⟫` (`μ > 0`), `x k → x⋆` and
`f' (x k) + A (p k) = o(‖p k‖)`. Then for `0 ≤ c₁ < 1/2` the step `1` satisfies the Armijo
condition along `p k` for all large `k`. NW assume `c₁ ≤ 1/2`; for `c₁ = 1/2` the statement
fails (`f x = x² / 2 - x⁴ / 4` on `ℝ` with Newton's directions, in `verify/NonVacuity.lean`). -/
theorem eventually_armijoCondition_one (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ < 1 / 2) :
    ∀ᶠ k in atTop, ArmijoCondition f f' c₁ (x k) (p k) 1 := by
  have hε : 0 < (1 / 2 - c₁) * μ / 2 := by nlinarith
  filter_upwards [eventually_unitStep_estimates hf hA hμ hAμ hxs hlim hres hε] with k hk
  obtain ⟨h1, h2, -⟩ := hk
  have h1 := (abs_le.1 h1).2
  have h2 := (abs_le.1 h2).2
  have h3 := hAμ (p k)
  unfold ArmijoCondition
  rw [one_smul, mul_one]
  have hp0 := sq_nonneg ‖p k‖
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - c₁),
    mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 / 2 - c₁),
    mul_nonneg hc₁0 (mul_nonneg hε.le hp0)]

include hf hA hμ hAμ hxs hlim hres in
/-- **The unit step eventually satisfies the Goldstein conditions** (the remark before
[NW, Theorem 3.6][NW]): under the hypotheses of `ConvexAnalysis.eventually_armijoCondition_one`,
for `0 ≤ c < 1/2`. -/
theorem eventually_goldsteinConditions_one (hc0 : 0 ≤ c) (hc : c < 1 / 2) :
    ∀ᶠ k in atTop, GoldsteinConditions f f' c (x k) (p k) 1 := by
  have hε : 0 < (1 / 2 - c) * μ / 2 := by nlinarith
  filter_upwards [eventually_unitStep_estimates hf hA hμ hAμ hxs hlim hres hε,
    eventually_armijoCondition_one hf hA hμ hAμ hxs hlim hres hc0 hc] with k hk harm
  refine ⟨?_, harm⟩
  obtain ⟨h1, h2, -⟩ := hk
  have h1 := (abs_le.1 h1).1
  have h2 := (abs_le.1 h2).1
  have h3 := hAμ (p k)
  rw [one_smul, mul_one]
  have hp0 := sq_nonneg ‖p k‖
  nlinarith [mul_le_mul_of_nonneg_left h2 hc0,
    mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 / 2 - c),
    mul_nonneg hc0 (mul_nonneg hε.le hp0)]

include hf hA hμ hAμ hxs hlim hres in
/-- **The unit step eventually satisfies the strong Wolfe conditions** [NW, Theorem 3.6 (i)][NW]:
under the hypotheses of `ConvexAnalysis.eventually_armijoCondition_one`, for `0 ≤ c₁ < 1/2` and
`0 < c₂`, the step `1` satisfies the strong Wolfe conditions, and so the Wolfe conditions
(`ConvexAnalysis.StrongWolfeConditions.wolfeConditions`), for all large `k`. -/
theorem eventually_strongWolfeConditions_one (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ < 1 / 2)
    (hc₂ : 0 < c₂) : ∀ᶠ k in atTop, StrongWolfeConditions f f' c₁ c₂ (x k) (p k) 1 := by
  have hε : 0 < c₂ * μ / (2 * (2 + c₂)) := by positivity
  filter_upwards [eventually_unitStep_estimates hf hA hμ hAμ hxs hlim hres hε,
    eventually_armijoCondition_one hf hA hμ hAμ hxs hlim hres hc₁0 hc₁] with k hk harm
  refine ⟨harm, ?_⟩
  obtain ⟨-, h2, h3⟩ := hk
  rw [one_smul]
  have h4 := hAμ (p k)
  have h5 := (abs_le.1 h2).2
  -- `|⟪f' x, p⟫| ≥ (μ - ε) ‖p‖²`
  have h6 : (μ - c₂ * μ / (2 * (2 + c₂))) * ‖p k‖ ^ 2 ≤ |⟪f' (x k), p k⟫_ℝ| := by
    refine le_trans ?_ (neg_le_abs _)
    linarith
  refine h3.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h6 hc₂.le))
  have e : c₂ * ((μ - c₂ * μ / (2 * (2 + c₂))) * ‖p k‖ ^ 2) -
      2 * (c₂ * μ / (2 * (2 + c₂))) * ‖p k‖ ^ 2 = c₂ * μ / 2 * ‖p k‖ ^ 2 := by
    field_simp
    ring
  nlinarith [sq_nonneg ‖p k‖, mul_pos hc₂ hμ]

include hf hA hμ hAμ hxs hlim hres in
/-- **The unit step eventually satisfies the Wolfe conditions** [NW, Theorem 3.6 (i)][NW], for
`0 ≤ c₁ < 1/2` and `0 < c₂`. -/
theorem eventually_wolfeConditions_one (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ < 1 / 2) (hc₂ : 0 < c₂) :
    ∀ᶠ k in atTop, WolfeConditions f f' c₁ c₂ (x k) (p k) 1 := by
  filter_upwards [eventually_strongWolfeConditions_one hf hA hμ hAμ hxs hlim hres hc₁0 hc₁ hc₂,
    eventually_inner_le_of_isLittleO_add_apply hf hA hμ hAμ hxs hlim hres] with k h1 h2
  exact h1.wolfeConditions (h2.trans (by nlinarith [sq_nonneg ‖p k‖]))

omit [CompleteSpace H] in
include hA hμ hAμ hxs hlim hres in
/-- **Superlinear convergence with unit steps** [NW, Theorem 3.6 (ii)][NW]: under the hypotheses
of `ConvexAnalysis.eventually_armijoCondition_one` (the gradient of `f` is not needed), if
`x (k + 1) = x k + p k` for all large `k`, then `x (k + 1) - x⋆ = o(‖x k - x⋆‖)`. This is
`ConvexAnalysis.isLittleO_sub_of_isLittleO_add_apply` for `G = f'`. -/
theorem isLittleO_sub_of_eventually_eq_add (hx : ∀ᶠ k in atTop, x (k + 1) = x k + p k) :
    (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs :=
  isLittleO_sub_of_isLittleO_add_apply hA.hasFDerivAt hxs hx hlim hμ
    (mul_norm_le_norm_apply_of_mul_norm_sq_le hAμ) hres

end Hyp

omit [CompleteSpace H] in
/-- NW's condition (3.35) with the Hessians `B k → A` at the iterates implies the condition
with `A`: if `f' (x k) + B k (p k) = o(‖p k‖)` and `B k → A`, then
`f' (x k) + A (p k) = o(‖p k‖)`. For Newton's method `B k = ∇²f (x k)`,
`B k (p k) = -f' (x k)`, and `B k → A` follows from the continuity of the Hessian at `x⋆`. -/
theorem isLittleO_add_apply_of_tendsto {B : ℕ → H →L[ℝ] H} (hB : Tendsto B atTop (𝓝 A))
    (h : (fun k ↦ f' (x k) + B k (p k)) =o[atTop] p) :
    (fun k ↦ f' (x k) + A (p k)) =o[atTop] p := by
  have h2 : (fun k ↦ (A - B k) (p k)) =o[atTop] p := by
    rw [isLittleO_iff]
    intro c hc
    have hB' : Tendsto (fun k ↦ ‖A - B k‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := A)).sub hB).norm
    filter_upwards [hB'.eventually (ge_mem_nhds hc)] with k hk
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hk
      (norm_nonneg _))
  refine (h.add h2).congr_left fun k ↦ ?_
  rw [sub_apply]
  abel

omit [CompleteSpace H] in
/-- **Newton's directions satisfy (3.35)**: if `Hs (x k) (p k) = -f' (x k)` (Newton's equations
with the Hessian `Hs`), `Hs` is continuous at `x⋆` and `x k → x⋆`, then
`f' (x k) + Hs x⋆ (p k) = o(‖p k‖)`. With
`ConvexAnalysis.eventually_wolfeConditions_one` this is NW's remark after Theorem 3.5: line
searches that try the unit step first eventually take Newton's steps. -/
theorem isLittleO_add_apply_of_newton {Hs : H → H →L[ℝ] H} (hHs : ContinuousAt Hs xs)
    (hlim : Tendsto x atTop (𝓝 xs)) (hN : ∀ k, Hs (x k) (p k) = -f' (x k)) :
    (fun k ↦ f' (x k) + Hs xs (p k)) =o[atTop] p :=
  isLittleO_add_apply_of_tendsto (hHs.tendsto.comp hlim) <| by
    simp only [Function.comp_apply, hN, add_neg_cancel]
    exact isLittleO_zero _ _

end UnitStep

/-! ### Newton's method with Hessian modification -/

section Modification

variable {f : H → ℝ} {f' : H → H} {x p : ℕ → H} {α : ℕ → ℝ} {B : ℕ → H →L[ℝ] H}
  {m M : ℕ → ℝ} {C c₁ c₂ c L : ℝ}

omit [CompleteSpace H] in
/-- **The angle condition for directions from well-conditioned matrices** [NW, (3.19)][NW]: if
`B p = -g`, `m ‖z‖² ≤ ⟪B z, z⟫` and `‖B z‖ ≤ M ‖z‖` with `0 < m` and `M ≤ C m`, then
`‖g‖ ‖p‖ / C ≤ -⟪g, p⟫`, that is, `cos θ ≥ 1 / C` for the angle `θ` between `p` and `-g`
(NW: `cos θ ≥ 1 / κ(B)` with `κ(B) = ‖B‖ ‖B⁻¹‖ ≤ C`). -/
theorem inv_mul_le_neg_inner_of_apply_eq_neg {B : H →L[ℝ] H} {g p : H} {m M : ℝ}
    (hBp : B p = -g) (hm : 0 < m) (hBm : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪B z, z⟫_ℝ)
    (hBM : ∀ z, ‖B z‖ ≤ M * ‖z‖) (hC : M ≤ C * m) :
    C⁻¹ * (‖g‖ * ‖p‖) ≤ -⟪g, p⟫_ℝ := by
  have h1 : -⟪g, p⟫_ℝ = ⟪B p, p⟫_ℝ := by rw [hBp, inner_neg_left]
  have h2 : ‖g‖ ≤ C * m * ‖p‖ := by
    rw [← norm_neg, ← hBp]
    exact (hBM p).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hp' : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hC0 : 0 < C := by
    have := (mul_norm_le_norm_apply_of_mul_norm_sq_le hBm p).trans (hBM p)
    have hM : 0 < M := by nlinarith
    nlinarith
  rw [h1, inv_mul_le_iff₀ hC0]
  have := hBm p
  nlinarith [mul_le_mul_of_nonneg_right h2 hp'.le]

omit [CompleteSpace H] in
/-- **Global convergence of Newton's method with Hessian modification and Wolfe steps**
[NW, Section 3.4][NW]: for directions `B k (p k) = -f' (x k)` with matrices `B k` (for instance
`∇²f (x k) + E k`) of bounded condition number, `m k ‖z‖² ≤ ⟪B k z, z⟫`, `‖B k z‖ ≤ M k ‖z‖`,
`0 < m k`, `M k ≤ C m k` (NW's bounded modified factorization property (3.39)), Wolfe steps with
`0 < c₁`, `c₂ < 1`, values bounded below, `f' (x k) ≠ 0` and a gradient that is `L`-Lipschitz on
the level set, `f' (x k) → 0`. This is the argument of [NW, (3.19), (3.20)][NW] (Zoutendijk's
theorem with `cos θ k ≥ 1 / C`); NW's Theorem 3.8 assumes instead that `f` is `C²` with a compact
level set, and that the condition numbers are bounded whenever the Hessians are. -/
theorem modifiedNewton_tendsto_gradient_of_wolfeConditions
    (hBp : ∀ k, B k (p k) = -f' (x k)) (hm : ∀ k, 0 < m k)
    (hBm : ∀ k z, m k * ‖z‖ ^ 2 ≤ ⟪B k z, z⟫_ℝ) (hBM : ∀ k z, ‖B k z‖ ≤ M k * ‖z‖)
    (hC : ∀ k, M k ≤ C * m k) (hg : ∀ k, f' (x k) ≠ 0)
    (hx : ∀ k, x (k + 1) = x k + α k • p k) (hα : ∀ k, 0 ≤ α k)
    (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hL : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hbdd : BddBelow (range fun k ↦ f (x k))) :
    Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) := by
  have hcos := fun k ↦ inv_mul_le_neg_inner_of_apply_eq_neg (hBp k) (hm k) (hBm k) (hBM k) (hC k)
  have hp : ∀ k, ⟪f' (x k), p k⟫_ℝ < 0 := fun k ↦ by
    have hpk : p k ≠ 0 := fun h ↦ hg k (by simpa [h] using (hBp k).symm)
    have h1 : -⟪f' (x k), p k⟫_ℝ = ⟪B k (p k), p k⟫_ℝ := by
      rw [hBp k, inner_neg_left]
    have := (mul_pos (hm k) (pow_pos (norm_pos_iff.2 hpk) 2)).trans_le (hBm k (p k))
    linarith
  have hC0 : 0 < C := by
    obtain ⟨k⟩ : Nonempty ℕ := inferInstance
    have hpk : p k ≠ 0 := fun h ↦ hg k (by simpa [h] using (hBp k).symm)
    have := (mul_norm_le_norm_apply_of_mul_norm_sq_le (hBm k) (p k)).trans (hBM k (p k))
    have hp' : 0 < ‖p k‖ := norm_pos_iff.2 hpk
    have hM : 0 < M k := by nlinarith [hm k]
    nlinarith [hC k, hm k]
  exact tendsto_gradient_of_wolfeConditions hx hα hp hW hc₁ hc₂ hL hbdd (inv_pos.2 hC0) hcos

/-- **Global convergence of Newton's method with Hessian modification and Goldstein steps**
[NW, Section 3.4][NW]: as `ConvexAnalysis.modifiedNewton_tendsto_gradient_of_wolfeConditions`,
for Goldstein steps `α k > 0` with `c > 0`, `f` with the gradient `f'` on a convex set `s`
containing the level set `{y | f y ≤ f (x 0)}` and `f'` `L`-Lipschitz on `s`. -/
theorem modifiedNewton_tendsto_gradient_of_goldsteinConditions {s : Set H} (hs : Convex ℝ s)
    (hf' : ∀ y ∈ s, HasGradientWithinAt f (f' y) s y)
    (hL : ∀ y ∈ s, ∀ z ∈ s, ‖f' y - f' z‖ ≤ L * ‖y - z‖) (hlev : {y | f y ≤ f (x 0)} ⊆ s)
    (hBp : ∀ k, B k (p k) = -f' (x k)) (hm : ∀ k, 0 < m k)
    (hBm : ∀ k z, m k * ‖z‖ ^ 2 ≤ ⟪B k z, z⟫_ℝ) (hBM : ∀ k z, ‖B k z‖ ≤ M k * ‖z‖)
    (hC : ∀ k, M k ≤ C * m k) (hg : ∀ k, f' (x k) ≠ 0)
    (hx : ∀ k, x (k + 1) = x k + α k • p k) (hα : ∀ k, 0 < α k)
    (hG : ∀ k, GoldsteinConditions f f' c (x k) (p k) (α k)) (hc : 0 < c)
    (hbdd : BddBelow (range fun k ↦ f (x k))) :
    Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) := by
  have hcos := fun k ↦ inv_mul_le_neg_inner_of_apply_eq_neg (hBp k) (hm k) (hBm k) (hBM k) (hC k)
  have hp : ∀ k, ⟪f' (x k), p k⟫_ℝ < 0 := fun k ↦ by
    have hpk : p k ≠ 0 := fun h ↦ hg k (by simpa [h] using (hBp k).symm)
    have h1 : -⟪f' (x k), p k⟫_ℝ = ⟪B k (p k), p k⟫_ℝ := by
      rw [hBp k, inner_neg_left]
    have := (mul_pos (hm k) (pow_pos (norm_pos_iff.2 hpk) 2)).trans_le (hBm k (p k))
    linarith
  have hC0 : 0 < C := by
    have hpk : p 0 ≠ 0 := fun h ↦ hg 0 (by simpa [h] using (hBp 0).symm)
    have := (mul_norm_le_norm_apply_of_mul_norm_sq_le (hBm 0) (p 0)).trans (hBM 0 (p 0))
    have hp' : 0 < ‖p 0‖ := norm_pos_iff.2 hpk
    have hM : 0 < M 0 := by nlinarith [hm 0]
    nlinarith [hC 0, hm 0]
  exact tendsto_gradient_of_goldsteinConditions hs hf' hL hlev hx hα hp hG hc hbdd
    (inv_pos.2 hC0) hcos

end Modification

end ConvexAnalysis
