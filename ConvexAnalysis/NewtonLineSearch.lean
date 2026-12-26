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

* `ConvexAnalysis.tendsto_newtonSeq_of_mul_le_half`,
  `ConvexAnalysis.norm_newtonSeq_succ_sub_le_mul_sq`: **local quadratic convergence of Newton's
  method** [NW, Theorem 3.5 (i), (ii)][NW]: for `f' x⋆ = 0`, an invertible Hessian `A x⋆` with
  `‖A x⋆⁻¹‖ ≤ β`, an `L`-Lipschitz Hessian on `closedBall x⋆ ρ` and `β L ρ ≤ 1/2`, Newton's
  iterates from the ball stay there (`ConvexAnalysis.newtonSeq_mem_closedBall_and_isInvertible`)
  and converge to `x⋆` with `‖x (k + 1) - x⋆‖ ≤ β L ‖x k - x⋆‖²` (NW's (3.33)), in any real Banach
  space.
* `ConvexAnalysis.exists_forall_newtonSeq_quadratic`: **local quadratic convergence of Newton's
  method for equations** `F x = 0` [NW, Theorem 11.2][NW] with a Lipschitz derivative, in a
  Banach space.
* `ConvexAnalysis.norm_apply_newtonSeq_succ_le`: **the gradients converge quadratically**
  [NW, Theorem 3.5 (iii)][NW], `‖f' (x (k + 1))‖ ≤ 2 L β² ‖f' (x k)‖²`.
* `ConvexAnalysis.eventually_armijoCondition_one`, `ConvexAnalysis.eventually_wolfeConditions_one`,
  `ConvexAnalysis.eventually_strongWolfeConditions_one`,
  `ConvexAnalysis.eventually_goldsteinConditions_one`: **the unit step is eventually admissible**
  [NW, Theorem 3.6 (i)][NW]: if `x k → x⋆`, `f' x⋆ = 0`, `f'` is differentiable at `x⋆` with
  derivative `A`, `μ ‖z‖² ≤ ⟪A z, z⟫`, and `f' (x k) + A (p k) = o(‖p k‖)`, then the step `1`
  satisfies these conditions for `0 ≤ c₁ < 1/2` (and `c₂ > 0`) for all large `k`;
  `ConvexAnalysis.eventually_inner_le_of_isLittleO_add_apply`: the `p k` are eventually descent
  directions.
* `ConvexAnalysis.strongWolfeConditions_halving_and_not_armijoCondition_one`: **a counterexample
  to Theorem 3.6 with NW's `c₁ = 1/2`**: a run of Newton's method with strong Wolfe steps
  (`c₁ = 1/2`, `c₂ = 5/8`) for `x² / 2 - x⁴ / 4` that satisfies (3.35), along which the unit step
  never satisfies the Armijo condition with `c₁ = 1/2`.
* `ConvexAnalysis.isLittleO_sub_of_eventually_eq_add`: **superlinear convergence with unit
  steps** [NW, Theorem 3.6 (ii)][NW]; `ConvexAnalysis.isLittleO_add_apply_of_tendsto` and
  `ConvexAnalysis.isLittleO_add_apply_of_newton`: NW's (3.35) with the Hessians at the iterates,
  and Newton's directions, satisfy the hypothesis; `ConvexAnalysis.isLittleO_sub_of_newton` and
  `ConvexAnalysis.eventually_strongWolfeConditions_one_of_newton`: Newton's method eventually
  takes unit steps and converges superlinearly (NW's remark after Theorem 3.5).
* `ConvexAnalysis.inv_mul_le_neg_inner_of_apply_eq_neg`: `cos θ ≥ 1 / C` for directions
  `B p = -∇f` with `B` of condition number at most `C` [NW, (3.19)][NW];
  `ConvexAnalysis.modifiedNewton_tendsto_gradient_of_wolfeConditions`,
  `ConvexAnalysis.modifiedNewton_tendsto_gradient_of_goldsteinConditions`: **global convergence
  of Newton's method with Hessian modification** under the bounded modified factorization
  property [NW, (3.39)][NW], with Wolfe or Goldstein steps.

## Implementation notes

The gradient is a map `f'` and the Hessian a map `A : E → E →L[ℝ] E` with
`HasFDerivWithinAt f' (A x) (closedBall x⋆ ρ) x`, as in `Kantorovich.lean`, whose local theorem
(`ConvexAnalysis.norm_newtonSeq_succ_sub_le_of_mem_closedBall`, for `F = f'`) gives Theorem 3.5;
Newton's iterates are `ConvexAnalysis.newtonSeq f' A x₀`. Theorem 3.5 needs no inner product and
is stated in Banach spaces. Only invertibility of `A x⋆` is used, not positive definiteness (NW:
the second-order sufficient conditions); NW choose `‖x₀ - x⋆‖ ≤ min r (1 / (2 L ‖A x⋆⁻¹‖))` with
`r` such that `‖A (x k)⁻¹‖ ≤ 2 ‖A x⋆⁻¹‖`, and `β L ρ ≤ 1/2` gives both. The step bound
`‖x (k + 1) - x k‖ ≤ 2 β ‖f' (x k)‖` is proved from `A x⋆ p = A (x k) p + (A x⋆ - A (x k)) p`
without inverting `A (x k)` again.

Theorem 3.6 is stated with NW's condition (3.35) in the form `f' (x k) + A (p k) = o(‖p k‖)` with
the Hessian `A` at `x⋆`, which is equivalent to (3.35) when the Hessian is continuous at `x⋆`
(`ConvexAnalysis.isLittleO_add_apply_of_tendsto`) and is (3.36) for quasi-Newton directions. `f'`
needs only a derivative at `x⋆` (NW: `f` twice continuously differentiable): by coercivity,
`x k + p k - x⋆ = o(‖p k‖)`, so all expansions are taken at `x⋆`. `μ ‖z‖² ≤ ⟪A z, z⟫` replaces
positive definiteness (equivalent in finite dimension). NW allow `c₁ ≤ 1/2`; for `c₁ = 1/2` the
unit step need not be admissible
(`ConvexAnalysis.strongWolfeConditions_halving_and_not_armijoCondition_one`, from
`ConvexAnalysis.not_armijoCondition_one_half_of_newton`: for `x² / 2 - x⁴ / 4` and Newton's
directions, `f (x + p) - f x - ⟪f' x, p⟫ / 2 = -p³ (x + p / 4) > 0` at every `x ∈ (0, 1/2]`). The
superlinear rate comes from `ConvexAnalysis.isLittleO_sub_of_isLittleO_add_apply` of
`QuasiNewton.lean`, the core of the Dennis–Moré theorem.

Hessian modification is stated for any matrices `B k` with `B k (p k) = -f' (x k)`,
`m k ‖z‖² ≤ ⟪B k z, z⟫` and `‖B k z‖ ≤ C m k ‖z‖`, the bounded condition number of (3.39), without
a model of the modification `E k` (eigenvalue modification and modified Cholesky factorizations
are algorithms on matrices and are not formalized). NW's Theorem 3.8 is stated for `f` twice
continuously differentiable with a compact level set and the property "bounded condition number
whenever the Hessians are bounded", and proved by reference to Moré–Sorensen; here the
conclusion `f' (x k) → 0` is derived from Zoutendijk's theorem as in NW's (3.19), (3.20), with a
Lipschitz gradient on the level set (Wolfe steps) or on a convex set containing it (Goldstein
steps).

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
  Algorithm 3.2), and Theorem 11.2.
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

/-! ### Local quadratic convergence of Newton's method -/

section Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f' : E → E} {A : E → E →L[ℝ] E} {xs x₀ : E} {ρ β L : ℝ}

section Hyp

variable (hfs : f' xs = 0) (hA : (A xs).IsInvertible) (hβ : ‖(A xs).inverse‖ ≤ β) (hL0 : 0 ≤ L)
  (hf : ∀ x ∈ closedBall xs ρ, HasFDerivWithinAt f' (A x) (closedBall xs ρ) x)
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
  have hL' := norm_inverse_comp_sub_le (F' := A) (x₀ := xs) hβ hL
  have hρ' : β * L * ρ < 2 / 3 := by linarith
  exact ⟨newtonSeq_mem_closedBall_of_mem_closedBall hfs hA hω subset_rfl hf hL' hρ' hx₀,
    isInvertible_newtonSeq_of_mem_closedBall hfs hA hω subset_rfl hf hL' hρ' hx₀,
    norm_newtonSeq_succ_sub_le_of_mem_closedBall hfs hA hω subset_rfl hf hL' hρ' hx₀,
    tendsto_newtonSeq_of_mem_closedBall hfs hA hω subset_rfl hf hL' hρ' hx₀⟩

/-- **Newton's iterates stay in the ball and are defined** (part of [NW, Theorem 3.5][NW]): let
`f'` (the gradient of `f`; any map `E → E` of a Banach space) vanish at `x⋆`, with derivative
`A x` (the Hessian) on `closedBall x⋆ ρ`, `A x⋆` invertible with `‖A x⋆⁻¹‖ ≤ β`, `A` `L`-Lipschitz
on the ball and `β L ρ ≤ 1/2`. From every `x₀` in the ball, the Newton iterates stay in the ball
and `A (x k)` is invertible. -/
theorem newtonSeq_mem_closedBall_and_isInvertible (k : ℕ) :
    newtonSeq f' A x₀ k ∈ closedBall xs ρ ∧ (A (newtonSeq f' A x₀ k)).IsInvertible :=
  ⟨(newton_aux hfs hA hβ hL0 hf hL hρ hx₀).1 k, (newton_aux hfs hA hβ hL0 hf hL hρ hx₀).2.1 k⟩

/-- **Newton's method converges** [NW, Theorem 3.5 (i)][NW]: under the hypotheses of
`ConvexAnalysis.newtonSeq_mem_closedBall_and_isInvertible`, the Newton iterates from every `x₀`
in `closedBall x⋆ ρ` converge to `x⋆`. -/
theorem tendsto_newtonSeq_of_mul_le_half : Tendsto (newtonSeq f' A x₀) atTop (𝓝 xs) :=
  (newton_aux hfs hA hβ hL0 hf hL hρ hx₀).2.2.2

/-- **Newton's method converges quadratically** [NW, Theorem 3.5 (ii)][NW]: under the hypotheses
of `ConvexAnalysis.newtonSeq_mem_closedBall_and_isInvertible`,
`‖x (k + 1) - x⋆‖ ≤ β L ‖x k - x⋆‖²`, NW's (3.33) with `L̃ = L ‖∇²f x⋆⁻¹‖`. NW choose
`‖x₀ - x⋆‖ ≤ min r (1 / (2 L̃))`, with `r` such that `‖∇²f (x k)⁻¹‖ ≤ 2 ‖∇²f x⋆⁻¹‖`; here
`β L ρ ≤ 1/2` gives both. No positive definiteness is needed, only invertibility of `A x⋆`, and no
inner product; the statement comes from the local theorem
`ConvexAnalysis.norm_newtonSeq_succ_sub_le_of_mem_closedBall` of `Kantorovich.lean` for
`F = f'`. -/
theorem norm_newtonSeq_succ_sub_le_mul_sq (k : ℕ) :
    ‖newtonSeq f' A x₀ (k + 1) - xs‖ ≤ β * L * ‖newtonSeq f' A x₀ k - xs‖ ^ 2 := by
  obtain ⟨h1, -, h3, -⟩ := newton_aux hfs hA hβ hL0 hf hL hρ hx₀
  refine (h3 k).trans ?_
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have he := mem_closedBall_iff_norm.1 (h1 k)
  set e := ‖newtonSeq f' A x₀ k - xs‖
  have hωe : β * L * e ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left he (mul_nonneg hβ0 hL0)).trans hρ
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ β * L * e ^ 2 := by positivity
  nlinarith

/-- **The Newton step is bounded by the gradient**: under the hypotheses of
`ConvexAnalysis.newtonSeq_mem_closedBall_and_isInvertible`,
`‖x (k + 1) - x k‖ ≤ 2 β ‖f' (x k)‖`, from `‖A (x k)⁻¹‖ ≤ 2 ‖A x⋆⁻¹‖`. -/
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
hypotheses of `ConvexAnalysis.newtonSeq_mem_closedBall_and_isInvertible`,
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
  have hrem := norm_sub_sub_apply_le_of_segment_subset hseg hf
    (fun z hz ↦ hL z (hseg hz) y (h1 k))
  rw [hp, sub_neg_eq_add, sub_add_cancel] at hrem
  have hstep := norm_newtonSeq_succ_sub_le_mul_norm hfs hA hβ hL0 hf hL hρ hx₀ k
  refine hrem.trans ?_
  calc L / 2 * ‖y' - y‖ ^ 2 ≤ L / 2 * (2 * β * ‖f' y‖) ^ 2 := by
        gcongr
    _ = 2 * L * β ^ 2 * ‖f' y‖ ^ 2 := by ring

end Hyp

/-- **Local quadratic convergence of Newton's method** for a system of equations `F x = 0` in a
Banach space ([NW, Theorem 11.2][NW] with a Lipschitz derivative, the rate (11.9)): if
`F x⋆ = 0`, `F` has the derivative `A x` within `closedBall x⋆ r` at its points, `A` is
`L`-Lipschitz there and `A x⋆` is invertible, there are `0 < ρ ≤ r` and `C` such that from every
`x₀ ∈ closedBall x⋆ ρ` the Newton iterates stay in that ball, are defined (`A (x k)` invertible),
converge to `x⋆`, and satisfy `‖x (k + 1) - x⋆‖ ≤ C ‖x k - x⋆‖²`. NW assume `F` continuously
differentiable on an open convex set and, for (11.9), Lipschitz continuously differentiable near
`x⋆`; a corollary of `ConvexAnalysis.norm_newtonSeq_succ_sub_le_mul_sq`. -/
theorem exists_forall_newtonSeq_quadratic {r : ℝ} (hr : 0 < r) (hfs : f' xs = 0)
    (hA : (A xs).IsInvertible)
    (hf : ∀ x ∈ closedBall xs r, HasFDerivWithinAt f' (A x) (closedBall xs r) x)
    (hL : ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r, ‖A x - A y‖ ≤ L * ‖x - y‖) :
    ∃ ρ > 0, ρ ≤ r ∧ ∃ C, ∀ x₀ ∈ closedBall xs ρ, Tendsto (newtonSeq f' A x₀) atTop (𝓝 xs) ∧
      ∀ k, newtonSeq f' A x₀ k ∈ closedBall xs ρ ∧ (A (newtonSeq f' A x₀ k)).IsInvertible ∧
        ‖newtonSeq f' A x₀ (k + 1) - xs‖ ≤ C * ‖newtonSeq f' A x₀ k - xs‖ ^ 2 := by
  set β := ‖(A xs).inverse‖
  set L' := max L 0
  have hβ0 : 0 ≤ β := norm_nonneg _
  have hL'0 : 0 ≤ L' := le_max_right _ _
  set ρ := min r (1 / (2 * (β * L' + 1))) with hρdef
  have hρ0 : 0 < ρ := lt_min hr (by positivity)
  have hρr : closedBall xs ρ ⊆ closedBall xs r := closedBall_subset_closedBall (min_le_left _ _)
  have hρ : β * L' * ρ ≤ 1 / 2 := by
    have h1 : ρ ≤ 1 / (2 * (β * L' + 1)) := min_le_right _ _
    have h2 : 0 ≤ β * L' := mul_nonneg hβ0 hL'0
    calc β * L' * ρ ≤ β * L' * (1 / (2 * (β * L' + 1))) := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hf' : ∀ x ∈ closedBall xs ρ, HasFDerivWithinAt f' (A x) (closedBall xs ρ) x :=
    fun x hx ↦ (hf x (hρr hx)).mono hρr
  have hL' : ∀ x ∈ closedBall xs ρ, ∀ y ∈ closedBall xs ρ, ‖A x - A y‖ ≤ L' * ‖x - y‖ :=
    fun x hx y hy ↦ (hL x (hρr hx) y (hρr hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨ρ, hρ0, min_le_left _ _, β * L', fun x₀ hx₀ ↦ ⟨?_, fun k ↦ ⟨?_, ?_, ?_⟩⟩⟩
  · exact tendsto_newtonSeq_of_mul_le_half hfs hA le_rfl hL'0 hf' hL' hρ hx₀
  · exact (newtonSeq_mem_closedBall_and_isInvertible hfs hA le_rfl hL'0 hf' hL' hρ hx₀ k).1
  · exact (newtonSeq_mem_closedBall_and_isInvertible hfs hA le_rfl hL'0 hf' hL' hρ hx₀ k).2
  · exact norm_newtonSeq_succ_sub_le_mul_sq hfs hA le_rfl hL'0 hf' hL' hρ hx₀ k

end Newton

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Acceptance of the unit step and superlinear convergence -/

section UnitStep

variable {f : H → ℝ} {f' : H → H} {A : H →L[ℝ] H} {xs : H} {x p : ℕ → H} {μ c c₁ c₂ : ℝ}

omit [CompleteSpace H] in
/-- **The directions are eventually descent directions** (part of [NW, Theorem 3.6][NW]): if
`μ ‖z‖² ≤ ⟪A z, z⟫` with `μ > 0` and `f' (x k) + A (p k) = o(‖p k‖)`, then eventually
`⟪f' (x k), p k⟫ ≤ -μ / 2 ‖p k‖²`. -/
theorem eventually_inner_le_of_isLittleO_add_apply (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (hres : (fun k ↦ f' (x k) + A (p k)) =o[atTop] p) :
    ∀ᶠ k in atTop, ⟪f' (x k), p k⟫_ℝ ≤ -(μ / 2) * ‖p k‖ ^ 2 := by
  filter_upwards [hres.def (half_pos hμ)] with k hk
  have h1 := (real_inner_le_norm (f' (x k) + A (p k)) (p k)).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  rw [inner_add_left] at h1
  have := hAμ (p k)
  nlinarith

omit [CompleteSpace H] in
/-- Under the condition `f' (x k) + A (p k) = o(‖p k‖)` (NW's (3.35) with the Hessian at `x⋆`),
`μ ‖z‖² ≤ ⟪A z, z⟫`, `x k → x⋆`, `f' x⋆ = 0` and `f'` continuous at `x⋆`, the steps tend to `0`:
eventually `‖p k‖ ≤ 2 / μ ‖f' (x k)‖`. -/
theorem tendsto_zero_of_isLittleO_add_apply (hc : ContinuousAt f' xs) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (hxs : f' xs = 0) (hlim : Tendsto x atTop (𝓝 xs))
    (hres : (fun k ↦ f' (x k) + A (p k)) =o[atTop] p) : Tendsto p atTop (𝓝 0) := by
  have hg : Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) := by
    have := hc.tendsto.comp hlim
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

section Hyp

variable (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hA : HasFDerivAt f' A xs)
  (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (hxs : f' xs = 0)
  (hlim : Tendsto x atTop (𝓝 xs)) (hres : (fun k ↦ f' (x k) + A (p k)) =o[atTop] p)

include hf hA hμ hAμ hxs hlim hres in
/-- The estimates behind [NW, Theorem 3.6][NW]: for every `ε > 0`, eventually
`|f (x + p) - f x - ⟪f' x, p⟫ - ⟪A p, p⟫ / 2| ≤ ε ‖p‖²`, `|⟪f' x, p⟫ + ⟪A p, p⟫| ≤ ε ‖p‖²` and
`|⟪f' (x + p), p⟫| ≤ 2 ε ‖p‖²` along `x = x k`, `p = p k`. The proof expands at `x⋆`: by
coercivity of `A`, `r = x + p - x⋆ = o(‖p‖)` and `x - x⋆ = -p + o(‖p‖)`, so only the derivative
of `f'` at `x⋆` is used. -/
theorem eventually_unitStep_estimates {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
    |f (x k + p k) - f (x k) - ⟪f' (x k), p k⟫_ℝ - ⟪A (p k), p k⟫_ℝ / 2| ≤ ε * ‖p k‖ ^ 2 ∧
      |⟪f' (x k), p k⟫_ℝ + ⟪A (p k), p k⟫_ℝ| ≤ ε * ‖p k‖ ^ 2 ∧
      |⟪f' (x k + p k), p k⟫_ℝ| ≤ 2 * ε * ‖p k‖ ^ 2 := by
  set K := ‖A‖
  have hK : 0 ≤ K := norm_nonneg _
  set C₁ := 15 / 2 + 12 * K / μ
  have hC₁ : 1 ≤ C₁ := by
    have : 0 ≤ 12 * K / μ := by positivity
    simp only [C₁]
    linarith
  set η := min (μ / 2) (ε / C₁)
  have hη : 0 < η := lt_min (half_pos hμ) (div_pos hε (by linarith))
  have hημ : η ≤ μ / 2 := min_le_left _ _
  have hηε : η * C₁ ≤ ε := by
    have := min_le_right (μ / 2) (ε / C₁)
    rwa [le_div_iff₀ (by linarith)] at this
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1 hf
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_forall_norm_sub_sub_le_of_hasFDerivAt hA hη
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hs1 : ball xs δ ⊆ ball xs δ₁ := ball_subset_ball (min_le_left _ _)
  have hs2 : ball xs δ ⊆ ball xs δ₂ := ball_subset_ball (min_le_right _ _)
  have hxs_mem : xs ∈ ball xs δ := mem_ball_self hδ
  have hT := fun {y : H} (hy : y ∈ ball xs δ) ↦
    abs_sub_sub_inner_sub_le (convex_ball xs δ)
      (fun y hy ↦ HasGradientAt.hasGradientWithinAt (h₁ y (hs1 hy))) hxs_mem
      (fun z hz ↦ h₂ z (hs2 hz)) hy
  have hp := tendsto_zero_of_isLittleO_add_apply hA.continuousAt hμ hAμ hxs hlim hres
  have hxp : Tendsto (fun k ↦ x k + p k) atTop (𝓝 xs) := by simpa using hlim.add hp
  filter_upwards [hlim (ball_mem_nhds xs hδ), hxp (ball_mem_nhds xs hδ), hres.def hη]
    with k hk1 hk2 hk3
  have hk1 : x k ∈ ball xs δ := hk1
  have hk2 : x k + p k ∈ ball xs δ := hk2
  set e := x k - xs
  set r := x k + p k - xs
  set P := ‖p k‖
  have hP : 0 ≤ P := norm_nonneg _
  have her : e = r - p k := by simp only [e, r]; abel
  -- the linearizations at `x⋆`
  have hge : ‖f' (x k) - A e‖ ≤ η * ‖e‖ := by
    have := h₂ (x k) (hs2 hk1)
    rwa [hxs, sub_zero] at this
  have hgr : ‖f' (x k + p k) - A r‖ ≤ η * ‖r‖ := by
    have := h₂ (x k + p k) (hs2 hk2)
    rwa [hxs, sub_zero] at this
  -- `‖r‖ ≤ R ‖p‖` with `R = 4 η / μ`
  have heR : ‖e‖ ≤ ‖r‖ + P := by rw [her]; exact norm_sub_le _ _
  have hr : ‖r‖ ≤ 4 * η / μ * P := by
    have h1 := mul_norm_le_norm_apply_of_mul_norm_sq_le hAμ r
    have h2 : A r = (f' (x k) + A (p k)) - (f' (x k) - A e) := by
      rw [show r = e + p k by rw [her]; abel, map_add]
      abel
    have h3 : ‖A r‖ ≤ η * P + η * ‖e‖ := by
      rw [h2]
      exact (norm_sub_le _ _).trans (add_le_add hk3 hge)
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    nlinarith [norm_nonneg r]
  set R := 4 * η / μ
  have hR0 : 0 ≤ R := by positivity
  have hR2 : R ≤ 2 := by
    rw [div_le_iff₀ hμ]
    linarith
  have hrP : ‖r‖ ≤ R * P := hr
  have heP : ‖e‖ ≤ 3 * P := by nlinarith
  -- the three estimates
  have hB : |⟪f' (x k), p k⟫_ℝ + ⟪A (p k), p k⟫_ℝ| ≤ η * P ^ 2 := by
    rw [← inner_add_left]
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith)
  refine ⟨?_, hB.trans (mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_right hη.le hC₁).trans hηε) (sq_nonneg _)), ?_⟩
  · -- the Taylor expansions of `f` at `x⋆` in `x + p` and `x`
    have hT1 := hT hk2
    have hT2 := hT hk1
    rw [hxs, inner_zero_left, sub_zero] at hT1 hT2
    change |f (x k + p k) - f xs - ⟪A r, r⟫_ℝ / 2| ≤ η / 2 * ‖r‖ ^ 2 at hT1
    change |f (x k) - f xs - ⟪A e, e⟫_ℝ / 2| ≤ η / 2 * ‖e‖ ^ 2 at hT2
    have hT1 := abs_le.1 hT1
    have hT2 := abs_le.1 hT2
    have hexp : ⟪A e, e⟫_ℝ = ⟪A r, r⟫_ℝ - ⟪A r, p k⟫_ℝ - ⟪A (p k), r⟫_ℝ + ⟪A (p k), p k⟫_ℝ := by
      rw [her, map_sub]
      simp only [inner_sub_left, inner_sub_right]
      ring
    have hAr : ‖A r‖ ≤ K * (R * P) := (A.le_opNorm r).trans (mul_le_mul_of_nonneg_left hrP hK)
    have hb1 : |⟪A r, p k⟫_ℝ| ≤ K * R * P ^ 2 :=
      (abs_real_inner_le_norm _ _).trans (by
        calc ‖A r‖ * P ≤ K * (R * P) * P := mul_le_mul_of_nonneg_right hAr hP
          _ = K * R * P ^ 2 := by ring)
    have hb2 : |⟪A (p k), r⟫_ℝ| ≤ K * R * P ^ 2 :=
      (abs_real_inner_le_norm _ _).trans (by
        calc ‖A (p k)‖ * ‖r‖ ≤ (K * P) * (R * P) :=
              mul_le_mul (A.le_opNorm _) hrP (norm_nonneg _) (by positivity)
          _ = K * R * P ^ 2 := by ring)
    have hr2 : η / 2 * ‖r‖ ^ 2 ≤ η * R * P ^ 2 := by
      have h1 : ‖r‖ ^ 2 ≤ (R * P) ^ 2 := pow_le_pow_left₀ (norm_nonneg r) hrP 2
      have h2 : (R * P) ^ 2 ≤ 2 * R * P ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg P)
      have := mul_le_mul_of_nonneg_left (h1.trans h2) (half_pos hη).le
      linarith
    have he2 : η / 2 * ‖e‖ ^ 2 ≤ 9 / 2 * η * P ^ 2 := by
      have h1 : ‖e‖ ^ 2 ≤ (3 * P) ^ 2 := pow_le_pow_left₀ (norm_nonneg e) heP 2
      have := mul_le_mul_of_nonneg_left h1 (half_pos hη).le
      linarith
    have hB' := abs_le.1 hB
    have hb1' := abs_le.1 hb1
    have hb2' := abs_le.1 hb2
    have hfin : (η * R + 9 / 2 * η + K * R + η) * P ^ 2 ≤ ε * P ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg P)
      have : η * R ≤ 2 * η := by nlinarith
      have hC : η * C₁ = 15 / 2 * η + 12 * (η * K / μ) := by simp only [C₁]; ring
      have hKR' : K * R = 4 * (η * K / μ) := by simp only [R]; ring
      have : 0 ≤ η * K / μ := by positivity
      linarith
    have hfin' : η * R * P ^ 2 + 9 / 2 * η * P ^ 2 + K * R * P ^ 2 + η * P ^ 2 ≤ ε * P ^ 2 := by
      linarith
    rw [abs_le]
    constructor <;> linarith
  · have h3 : ‖f' (x k + p k)‖ ≤ (η + K) * (R * P) := by
      calc ‖f' (x k + p k)‖ = ‖(f' (x k + p k) - A r) + A r‖ := by rw [sub_add_cancel]
        _ ≤ ‖f' (x k + p k) - A r‖ + ‖A r‖ := norm_add_le _ _
        _ ≤ η * ‖r‖ + K * ‖r‖ := add_le_add hgr (A.le_opNorm r)
        _ = (η + K) * ‖r‖ := by ring
        _ ≤ (η + K) * (R * P) := mul_le_mul_of_nonneg_left hrP (by positivity)
    have h4 : (η + K) * R ≤ ε := by
      have : η * R ≤ 2 * η := by nlinarith
      have hC : η * C₁ = 15 / 2 * η + 12 * (η * K / μ) := by simp only [C₁]; ring
      have hKR' : K * R = 4 * (η * K / μ) := by simp only [R]; ring
      have : 0 ≤ η * K / μ := by positivity
      linarith
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖f' (x k + p k)‖ * P ≤ (η + K) * (R * P) * P :=
          mul_le_mul_of_nonneg_right h3 hP
      _ = (η + K) * R * P ^ 2 := by ring
      _ ≤ ε * P ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ ≤ 2 * ε * P ^ 2 := by nlinarith [sq_nonneg P]

include hf hA hμ hAμ hxs hlim hres in
/-- **The unit step eventually satisfies the Armijo condition** [NW, Theorem 3.6 (i)][NW]: let
`f` have the gradient `f'` near `x⋆`, `f' x⋆ = 0`, `f'` differentiable at `x⋆` with derivative
`A`, `μ ‖z‖² ≤ ⟪A z, z⟫` (`μ > 0`), `x k → x⋆` and `f' (x k) + A (p k) = o(‖p k‖)`. Then for
`0 ≤ c₁ < 1/2` the step `1` satisfies the Armijo condition along `p k` for all large `k`. NW
assume `c₁ ≤ 1/2`; for `c₁ = 1/2` the statement fails:
`ConvexAnalysis.strongWolfeConditions_halving_and_not_armijoCondition_one` is a run of Newton's
method with strong Wolfe steps (`c₁ = 1/2`) for `x² / 2 - x⁴ / 4` that satisfies (3.35), along
which the unit step never satisfies the Armijo condition with `c₁ = 1/2`. -/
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
    eventually_inner_le_of_isLittleO_add_apply hμ hAμ hres] with k h1 h2
  exact h1.wolfeConditions (h2.trans (by nlinarith [sq_nonneg ‖p k‖]))

omit [CompleteSpace H] in
include hA hμ hAμ hxs hlim hres in
/-- **Superlinear convergence with unit steps** [NW, Theorem 3.6 (ii)][NW]: under the hypotheses
of `ConvexAnalysis.eventually_armijoCondition_one` (the gradient of `f` is not needed), if
`x (k + 1) = x k + p k` for all large `k`, then `x (k + 1) - x⋆ = o(‖x k - x⋆‖)`. This is
`ConvexAnalysis.isLittleO_sub_of_isLittleO_add_apply` for `G = f'`. -/
theorem isLittleO_sub_of_eventually_eq_add (hx : ∀ᶠ k in atTop, x (k + 1) = x k + p k) :
    (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs :=
  isLittleO_sub_of_isLittleO_add_apply hA hxs hx hlim hμ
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

omit [CompleteSpace H] in
/-- **Newton's method eventually takes unit steps and converges superlinearly** (NW's remark after
Theorem 3.5, with [NW, Theorem 3.6][NW]): for Newton's directions `Hs (x k) (p k) = -f' (x k)`
with a Hessian `Hs` continuous at `x⋆`, `Hs x⋆` the derivative of `f'` at `x⋆` with
`μ ‖z‖² ≤ ⟪Hs x⋆ z, z⟫`, `f' x⋆ = 0` and `x k → x⋆`, if the method takes the unit steps
`x (k + 1) = x k + p k` for all large `k`, then `x (k + 1) - x⋆ = o(‖x k - x⋆‖)`. -/
theorem isLittleO_sub_of_newton {Hs : H → H →L[ℝ] H} (hA : HasFDerivAt f' (Hs xs) xs)
    (hHs : ContinuousAt Hs xs) (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪Hs xs z, z⟫_ℝ)
    (hxs : f' xs = 0) (hlim : Tendsto x atTop (𝓝 xs)) (hN : ∀ k, Hs (x k) (p k) = -f' (x k))
    (hx : ∀ᶠ k in atTop, x (k + 1) = x k + p k) :
    (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs :=
  isLittleO_sub_of_eventually_eq_add hA hμ hAμ hxs hlim (isLittleO_add_apply_of_newton hHs hlim hN)
    hx

/-- **Line searches that try the unit step first eventually take Newton's steps** (NW's remark
after Theorem 3.5): under the hypotheses of `ConvexAnalysis.isLittleO_sub_of_newton` (without the
unit steps) and a gradient `f'` of `f` near `x⋆`, the unit step satisfies the strong Wolfe
conditions, for `0 ≤ c₁ < 1/2` and `0 < c₂`, for all large `k`. -/
theorem eventually_strongWolfeConditions_one_of_newton {Hs : H → H →L[ℝ] H}
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hA : HasFDerivAt f' (Hs xs) xs)
    (hHs : ContinuousAt Hs xs) (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪Hs xs z, z⟫_ℝ)
    (hxs : f' xs = 0) (hlim : Tendsto x atTop (𝓝 xs)) (hN : ∀ k, Hs (x k) (p k) = -f' (x k))
    (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ < 1 / 2) (hc₂ : 0 < c₂) :
    ∀ᶠ k in atTop, StrongWolfeConditions f f' c₁ c₂ (x k) (p k) 1 :=
  eventually_strongWolfeConditions_one hf hA hμ hAμ hxs hlim
    (isLittleO_add_apply_of_newton hHs hlim hN) hc₁0 hc₁ hc₂

end UnitStep

/-! ### The unit step with `c₁ = 1/2`: a counterexample -/

section Counterexample

/-- **The unit Newton step violates the Armijo condition with `c₁ = 1/2`** for
`f x = x² / 2 - x⁴ / 4` at every `x ∈ (0, 1/2]`: with Newton's direction
`p = -(x - x³) / (1 - 3 x²)`, `f (x + p) - f x - ⟪f' x, p⟫ / 2 = -p³ (x + p / 4) > 0`. -/
theorem not_armijoCondition_one_half_of_newton {f f' : ℝ → ℝ}
    (hf : ∀ y, f y = y ^ 2 / 2 - y ^ 4 / 4) (hf' : ∀ y, f' y = y - y ^ 3) {x : ℝ} (hx0 : 0 < x)
    (hx : x ≤ 1 / 2) : ¬ ArmijoCondition f f' (1 / 2) x (-(x - x ^ 3) / (1 - 3 * x ^ 2)) 1 := by
  set p := -(x - x ^ 3) / (1 - 3 * x ^ 2)
  have hD : 0 < 1 - 3 * x ^ 2 := by nlinarith
  have hp : (x - x ^ 3) + (1 - 3 * x ^ 2) * p = 0 := by
    simp only [p]
    rw [mul_div_cancel₀ _ hD.ne']
    ring
  have hx1 : 0 < x - x ^ 3 := by nlinarith
  have hpneg : p < 0 := by nlinarith
  have h4 : 0 < 4 * x + p := by
    have : (1 - 3 * x ^ 2) * (4 * x + p) = x * (3 - 11 * x ^ 2) := by linear_combination hp
    have : 0 < x * (3 - 11 * x ^ 2) := mul_pos hx0 (by nlinarith)
    nlinarith
  intro h
  simp only [ArmijoCondition, Real.inner_apply, smul_eq_mul, one_mul, mul_one, hf, hf'] at h
  have e : (x + p) ^ 2 / 2 - (x + p) ^ 4 / 4 - (x ^ 2 / 2 - x ^ 4 / 4 + 1 / 2 * ((x - x ^ 3) * p)) =
      (-p) ^ 3 * (4 * x + p) / 4 + p / 2 * ((x - x ^ 3) + (1 - 3 * x ^ 2) * p) := by ring
  rw [hp, mul_zero, add_zero] at e
  have : 0 < (-p) ^ 3 * (4 * x + p) := mul_pos (pow_pos (by linarith) 3) h4
  linarith

/-- **A counterexample to [NW, Theorem 3.6][NW] with `c₁ = 1/2`**: for `f x = x² / 2 - x⁴ / 4`
(gradient `f' x = x - x³`, Hessian `1 - 3 x²`, `f' 0 = 0`, Hessian `1` at the minimizer `0`), the
iterates `x k = 2^(-(k + 1))` (from `x₀ = 1/2`) are a run of Newton's method with line search:
`p k = -(x k - x k³) / (1 - 3 x k²)` are Newton's directions, and the steps
`α k = x k / (2 |p k|)` (which halve the iterates) satisfy the strong Wolfe conditions with
`c₁ = 1/2`, `c₂ = 5/8`. NW's condition (3.35) holds (here `f' (x k) + p k = 3 x k² p k`), yet the
unit step violates the Armijo condition with `c₁ = 1/2` at every `k`. NW's Theorem 3.6 allows
`c₁ ≤ 1/2`; `ConvexAnalysis.eventually_armijoCondition_one` holds for `c₁ < 1/2`. -/
theorem strongWolfeConditions_halving_and_not_armijoCondition_one {f f' : ℝ → ℝ}
    {x p α : ℕ → ℝ} (hf : ∀ y, f y = y ^ 2 / 2 - y ^ 4 / 4) (hf' : ∀ y, f' y = y - y ^ 3)
    (hx : ∀ k, x k = (1 / 2) ^ (k + 1)) (hp : ∀ k, p k = -(x k - x k ^ 3) / (1 - 3 * x k ^ 2))
    (hα : ∀ k, α k = x k / (2 * |p k|)) :
    (∀ y, HasGradientAt f (f' y) y) ∧ HasFDerivAt f' (ContinuousLinearMap.id ℝ ℝ) 0 ∧
      f' 0 = 0 ∧ Tendsto x atTop (𝓝 0) ∧ (∀ k, (1 - 3 * x k ^ 2) * p k = -f' (x k)) ∧
      (fun k ↦ f' (x k) + ContinuousLinearMap.id ℝ ℝ (p k)) =o[atTop] p ∧
      (∀ k, x (k + 1) = x k + α k • p k) ∧
      (∀ k, StrongWolfeConditions f f' (1 / 2) (5 / 8) (x k) (p k) (α k)) ∧
      ∀ k, ¬ ArmijoCondition f f' (1 / 2) (x k) (p k) 1 := by
  have hfe : f = fun y ↦ y ^ 2 / 2 - y ^ 4 / 4 := funext hf
  have hfe' : f' = fun y ↦ y - y ^ 3 := funext hf'
  have hxpos : ∀ k, 0 < x k := fun k ↦ by rw [hx k]; positivity
  have hxle : ∀ k, x k ≤ 1 / 2 := fun k ↦ by
    rw [hx k, pow_succ]
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hD : ∀ k, 0 < 1 - 3 * x k ^ 2 := fun k ↦ by nlinarith [hxpos k, hxle k]
  have hN : ∀ k, (1 - 3 * x k ^ 2) * p k = -f' (x k) := fun k ↦ by
    rw [hp k, mul_div_cancel₀ _ (hD k).ne', hf']
  have hpneg : ∀ k, p k < 0 := fun k ↦ by
    have := hN k
    rw [hf'] at this
    nlinarith [hxpos k, hxle k, hD k]
  have hαp : ∀ k, α k * p k = -(x k / 2) := fun k ↦ by
    rw [hα k, abs_of_neg (hpneg k)]
    field_simp [(hpneg k).ne]
  have hlim : Tendsto x atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    exact this.congr fun k ↦ (hx k).symm
  refine ⟨fun y ↦ ?_, ?_, by simp [hf'], hlim, hN, ?_, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ hp k ▸ not_armijoCondition_one_half_of_newton hf hf' (hxpos k) (hxle k)⟩
  · have h : HasDerivAt f (y - y ^ 3) y := by
      rw [hfe]
      convert ((hasDerivAt_pow 2 y).div_const 2).sub ((hasDerivAt_pow 4 y).div_const 4) using 1
      push_cast
      ring
    rw [hf']
    exact h.hasGradientAt'
  · have h : HasDerivAt f' 1 0 := by
      rw [hfe']
      have h0 := (hasDerivAt_id' (0 : ℝ)).sub (hasDerivAt_pow 3 (0 : ℝ))
      norm_num at h0
      exact h0
    convert h.hasFDerivAt
    ext
    simp
  · -- `f' (x k) + p k = 3 x k² p k`
    have e : (fun k ↦ f' (x k) + ContinuousLinearMap.id ℝ ℝ (p k)) =
        fun k ↦ (3 * x k ^ 2) • p k := by
      funext k
      have := hN k
      simp only [ContinuousLinearMap.id_apply, smul_eq_mul]
      linarith
    rw [e]
    have h3 : Tendsto (fun k ↦ 3 * x k ^ 2) atTop (𝓝 0) := by
      simpa using (hlim.pow 2).const_mul 3
    have h4 : (fun k ↦ 3 * x k ^ 2) =o[atTop] (fun _ ↦ (1 : ℝ)) := (isLittleO_one_iff ℝ).2 h3
    simpa using h4.smul_isBigO (isBigO_refl p atTop)
  · rw [smul_eq_mul, hαp, hx, hx, pow_succ]
    ring
  · have hxk := hxpos k
    have hxk2 := hxle k
    have hsq : x k ^ 2 ≤ 1 / 4 := by nlinarith
    have hy : x k + α k • p k = x k / 2 := by rw [smul_eq_mul, hαp]; ring
    have h1 : 0 < x k / 2 - (x k / 2) ^ 3 := by
      have : x k / 2 - (x k / 2) ^ 3 = x k / 2 * (1 - x k ^ 2 / 4) := by ring
      rw [this]
      exact mul_pos (by linarith) (by linarith)
    have h2 : 0 < x k - x k ^ 3 := by
      have : x k - x k ^ 3 = x k * (1 - x k ^ 2) := by ring
      rw [this]
      exact mul_pos hxk (by linarith)
    refine ⟨?_, ?_⟩
    · unfold ArmijoCondition
      rw [hy, Real.inner_apply, mul_assoc,
        show α k * (f' (x k) * p k) = f' (x k) * (α k * p k) by ring, hαp, hf, hf, hf']
      nlinarith [pow_pos hxk 2, pow_pos hxk 4]
    · rw [hy, Real.inner_apply, Real.inner_apply, hf', hf', abs_mul, abs_mul, abs_of_pos h1,
        abs_of_pos h2]
      have : x k / 2 - (x k / 2) ^ 3 ≤ 5 / 8 * (x k - x k ^ 3) := by nlinarith
      nlinarith [abs_nonneg (p k)]

end Counterexample

/-! ### Newton's method with Hessian modification -/

section Modification

variable {f : H → ℝ} {f' : H → H} {x p : ℕ → H} {α : ℕ → ℝ} {B : ℕ → H →L[ℝ] H}
  {m : ℕ → ℝ} {C c₁ c₂ c L : ℝ}

omit [CompleteSpace H] in
/-- **The angle condition for directions from well-conditioned matrices** [NW, (3.19)][NW]: if
`B p = -g`, `m ‖z‖² ≤ ⟪B z, z⟫` and `‖B z‖ ≤ C m ‖z‖` with `0 < m`, then
`‖g‖ ‖p‖ / C ≤ -⟪g, p⟫`, that is, `cos θ ≥ 1 / C` for the angle `θ` between `p` and `-g`
(NW: `cos θ ≥ 1 / κ(B)` with `κ(B) = ‖B‖ ‖B⁻¹‖ ≤ C`). For symmetric positive definite `B`,
`m = λ_min` and `‖B‖ = λ_max` give `C = κ(B)`; for a nonsymmetric `B` a bounded condition number
alone gives no descent (a rotation by `90°` has `κ = 1`), so the coercivity constant `m` enters. -/
theorem inv_mul_le_neg_inner_of_apply_eq_neg {B : H →L[ℝ] H} {g p : H} {m : ℝ}
    (hBp : B p = -g) (hm : 0 < m) (hBm : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪B z, z⟫_ℝ)
    (hBC : ∀ z, ‖B z‖ ≤ C * m * ‖z‖) :
    C⁻¹ * (‖g‖ * ‖p‖) ≤ -⟪g, p⟫_ℝ := by
  have h1 : -⟪g, p⟫_ℝ = ⟪B p, p⟫_ℝ := by rw [hBp, inner_neg_left]
  have h2 : ‖g‖ ≤ C * m * ‖p‖ := by
    rw [← norm_neg, ← hBp]
    exact hBC p
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hp' : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hC0 : 0 < C := by
    have := (mul_norm_le_norm_apply_of_mul_norm_sq_le hBm p).trans (hBC p)
    have : m * ‖p‖ * 1 ≤ m * ‖p‖ * C := by nlinarith
    nlinarith [mul_pos hm hp']
  rw [h1, inv_mul_le_iff₀ hC0]
  have := hBm p
  nlinarith [mul_le_mul_of_nonneg_right h2 hp'.le]

omit [CompleteSpace H] in
/-- Matrices with `m k ‖z‖² ≤ ⟪B k z, z⟫`, `0 < m k`, `‖B k z‖ ≤ C m k ‖z‖` and
`B k (p k) = -f' (x k) ≠ 0` give descent directions `⟪f' (x k), p k⟫ < 0`, and `0 < C`. -/
private theorem modifiedNewton_aux (hBp : ∀ k, B k (p k) = -f' (x k)) (hm : ∀ k, 0 < m k)
    (hBm : ∀ k z, m k * ‖z‖ ^ 2 ≤ ⟪B k z, z⟫_ℝ) (hBC : ∀ k z, ‖B k z‖ ≤ C * m k * ‖z‖)
    (hg : ∀ k, f' (x k) ≠ 0) : (∀ k, ⟪f' (x k), p k⟫_ℝ < 0) ∧ 0 < C := by
  have hpk : ∀ k, p k ≠ 0 := fun k h ↦ hg k (by simpa [h] using (hBp k).symm)
  refine ⟨fun k ↦ ?_, ?_⟩
  · have h1 : -⟪f' (x k), p k⟫_ℝ = ⟪B k (p k), p k⟫_ℝ := by
      rw [hBp k, inner_neg_left]
    have := (mul_pos (hm k) (pow_pos (norm_pos_iff.2 (hpk k)) 2)).trans_le
      (hBm k (p k))
    linarith
  · have := (mul_norm_le_norm_apply_of_mul_norm_sq_le (hBm 0) (p 0)).trans (hBC 0 (p 0))
    have hp' : 0 < ‖p 0‖ := norm_pos_iff.2 (hpk 0)
    have : m 0 * ‖p 0‖ * 1 ≤ m 0 * ‖p 0‖ * C := by nlinarith
    nlinarith [mul_pos (hm 0) hp']

omit [CompleteSpace H] in
/-- **Global convergence of Newton's method with Hessian modification and Wolfe steps**
[NW, Section 3.4][NW]: for directions `B k (p k) = -f' (x k)` with matrices `B k` (for instance
`∇²f (x k) + E k`) of bounded condition number, `m k ‖z‖² ≤ ⟪B k z, z⟫`, `0 < m k`,
`‖B k z‖ ≤ C m k ‖z‖` (NW's bounded modified factorization property (3.39)), Wolfe steps with
`0 < c₁`, `c₂ < 1`, values bounded below, `f' (x k) ≠ 0` and a gradient that is `L`-Lipschitz on
the level set, `f' (x k) → 0`. This is the argument of [NW, (3.19), (3.20)][NW] (Zoutendijk's
theorem with `cos θ k ≥ 1 / C`); NW's Theorem 3.8 assumes instead that `f` is `C²` with a compact
level set, and that the condition numbers are bounded whenever the Hessians are. -/
theorem modifiedNewton_tendsto_gradient_of_wolfeConditions
    (hBp : ∀ k, B k (p k) = -f' (x k)) (hm : ∀ k, 0 < m k)
    (hBm : ∀ k z, m k * ‖z‖ ^ 2 ≤ ⟪B k z, z⟫_ℝ) (hBC : ∀ k z, ‖B k z‖ ≤ C * m k * ‖z‖)
    (hg : ∀ k, f' (x k) ≠ 0) (hx : ∀ k, x (k + 1) = x k + α k • p k) (hα : ∀ k, 0 ≤ α k)
    (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hL : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hbdd : BddBelow (range fun k ↦ f (x k))) :
    Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) := by
  obtain ⟨hp, hC0⟩ := modifiedNewton_aux hBp hm hBm hBC hg
  exact tendsto_gradient_of_wolfeConditions hx hα hp hW hc₁ hc₂ hL hbdd (inv_pos.2 hC0)
    fun k ↦ inv_mul_le_neg_inner_of_apply_eq_neg (hBp k) (hm k) (hBm k) (hBC k)

/-- **Global convergence of Newton's method with Hessian modification and Goldstein steps**
[NW, Section 3.4][NW]: as `ConvexAnalysis.modifiedNewton_tendsto_gradient_of_wolfeConditions`,
for Goldstein steps `α k > 0` with `c > 0`, `f` with the gradient `f'` on a convex set `s`
containing the level set `{y | f y ≤ f (x 0)}` and `f'` `L`-Lipschitz on `s`. -/
theorem modifiedNewton_tendsto_gradient_of_goldsteinConditions {s : Set H} (hs : Convex ℝ s)
    (hf' : ∀ y ∈ s, HasGradientWithinAt f (f' y) s y)
    (hL : ∀ y ∈ s, ∀ z ∈ s, ‖f' y - f' z‖ ≤ L * ‖y - z‖) (hlev : {y | f y ≤ f (x 0)} ⊆ s)
    (hBp : ∀ k, B k (p k) = -f' (x k)) (hm : ∀ k, 0 < m k)
    (hBm : ∀ k z, m k * ‖z‖ ^ 2 ≤ ⟪B k z, z⟫_ℝ) (hBC : ∀ k z, ‖B k z‖ ≤ C * m k * ‖z‖)
    (hg : ∀ k, f' (x k) ≠ 0) (hx : ∀ k, x (k + 1) = x k + α k • p k) (hα : ∀ k, 0 < α k)
    (hG : ∀ k, GoldsteinConditions f f' c (x k) (p k) (α k)) (hc : 0 < c)
    (hbdd : BddBelow (range fun k ↦ f (x k))) :
    Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) := by
  obtain ⟨hp, hC0⟩ := modifiedNewton_aux hBp hm hBm hBC hg
  exact tendsto_gradient_of_goldsteinConditions hs hf' hL hlev hx hα hp hG hc hbdd
    (inv_pos.2 hC0) fun k ↦ inv_mul_le_neg_inner_of_apply_eq_neg (hBp k) (hm k) (hBm k) (hBC k)

end Modification

end ConvexAnalysis
