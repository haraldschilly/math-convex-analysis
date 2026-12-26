/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
import ConvexAnalysis

/-!
# First steps: convex functions, subgradients, conjugates, proximal points

The library studies functions `f : H → EReal` on a real Hilbert space `H`. The value `⊤ = +∞`
encodes constraints. `ConvexFun f` says that such an `f` is convex. For a real-valued `f` it agrees
with Mathlib's `ConvexOn ℝ univ f`, so you can start from what Mathlib proves.

All examples live on `H = ℝ`, where the inner product is `⟪x, y⟫ = x * y`.
-/

open Set ConvexAnalysis
open scoped InnerProductSpace

namespace Examples.ConvexFunctions

/-! ### 1. From `ConvexOn` to `ConvexFun` and back -/

/-- Mathlib knows that `x ↦ x²` is convex. The coercion `ℝ → EReal` and `convexFun_coe_iff` turn
this into a statement of the library. -/
theorem convexFun_sq : ConvexFun fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal) :=
  convexFun_coe_iff.2 even_two.convexOn_pow

/-- The other direction of the same equivalence. -/
example : ConvexOn ℝ univ fun x : ℝ ↦ x ^ 2 := convexFun_coe_iff.1 convexFun_sq

/-- A constraint becomes part of the function: `convexIndicator C` is `0` on `C` and `⊤` outside.
`x³` is not convex on `ℝ`, but it is convex on `[0, ∞)`. So `x³ + ι_[0,∞)` is a convex function on
the whole line. -/
example : ConvexFun ((fun x : ℝ ↦ ((x ^ 3 : ℝ) : EReal)) + convexIndicator (Ici 0)) :=
  convexFun_coe_add_convexIndicator_iff.2 (convexOn_pow 3)

/-- The points where such a function is less than `⊤` form its `effectiveDomain`. -/
example : effectiveDomain (convexIndicator (Ici (0 : ℝ))) = Ici 0 :=
  effectiveDomain_convexIndicator _

/-! ### 2. Subgradients

`HasSubgradientAt f u x` says that `f x` is finite and `f x + ⟪y - x, u⟫ ≤ f y` for all `y`. The set
of these `u` is `subdifferential f x`. -/

/-- For a real-valued `f` the definition reduces to an inequality between real numbers. Here `1/2`
is a subgradient of `|x|` at `0`. -/
example : HasSubgradientAt (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) (1 / 2) 0 := by
  rw [hasSubgradientAt_coe_iff]
  intro y
  -- the inner product of `ℝ` is multiplication
  rw [Real.inner_apply, abs_zero]
  linarith [le_abs_self y, abs_nonneg y]

/-- The library has the whole subdifferential of `|x|` at `0`. -/
example : subdifferential (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 = Icc (-1) 1 :=
  subdifferential_abs_zero

/-- Where a convex function is differentiable, its gradient is the only subgradient. On `ℝ` the
gradient is the derivative (`HasDerivAt.hasGradientAt'`). -/
example : subdifferential (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 3 = {6} := by
  refine subdifferential_coe_eq_singleton_of_hasGradientAt even_two.convexOn_pow ?_
  refine HasDerivAt.hasGradientAt' ?_
  convert hasDerivAt_pow 2 (3 : ℝ) using 1
  norm_num

/-- **Fermat's rule**: `x` minimizes `f` if and only if `0` is a subgradient of `f` at `x`.
`IsProper` says that `f` never takes the value `⊥` and is finite somewhere. -/
example (f : ℝ → EReal) (hf : IsProper f) (x : ℝ) :
    0 ∈ subdifferential f x ↔ IsMinOn f univ x :=
  hf.zero_mem_subdifferential_iff

/-! ### 3. The conjugate

`fenchelConjugate f u` is the supremum of `⟪x, u⟫ - f x` over `x`. -/

/-- The conjugate of `3 x² / 2` is `u² / 6`. If `u` is a subgradient of `f` at `x`, then
`f* u = ⟪x, u⟫ - f x`. So it is enough to find a point `x` with slope `u`, here `x = u / 3`. -/
example (u : ℝ) :
    fenchelConjugate (fun x : ℝ ↦ ((3 * x ^ 2 / 2 : ℝ) : EReal)) u = ((u ^ 2 / 6 : ℝ) : EReal) := by
  have h : HasSubgradientAt (fun x : ℝ ↦ ((3 * x ^ 2 / 2 : ℝ) : EReal)) u (u / 3) := by
    rw [hasSubgradientAt_coe_iff]
    intro y
    rw [Real.inner_apply]
    nlinarith [sq_nonneg (3 * y - u)]
  rw [h.fenchelConjugate_eq, ← EReal.coe_sub, Real.inner_apply]
  congr 1
  ring

/-- The conjugate of a norm is the indicator function of the unit ball. -/
example : fenchelConjugate (fun x : ℝ ↦ ((‖x‖ : ℝ) : EReal)) =
    convexIndicator (Metric.closedBall 0 1) :=
  fenchelConjugate_norm

/-! ### 4. The proximal point

`prox f x` is the minimizer of `f y + ‖y - x‖² / 2` over `y`. It exists and is unique if `f` is
convex, lower semicontinuous and proper. -/

/-- `p = prox f x` holds as soon as `x - p` is a subgradient of `f` at `p`. For `f = |·|` and
`x = 3` this gives `p = 2`, since `3 - 2 = 1` is the slope of `|·|` at `2`. -/
example : prox (fun y : ℝ ↦ ((|y| : ℝ) : EReal)) 3 = 2 := by
  refine HasSubgradientAt.prox_eq ?_
  rw [← mem_subdifferential, subdifferential_abs_of_pos two_pos]
  norm_num

/-- The proximal point of an indicator function is the projection onto the set. -/
example : prox (convexIndicator (Icc (0 : ℝ) 1)) 5 = 1 := by
  refine prox_convexIndicator_eq_of_inner_le (by simp) fun y hy ↦ ?_
  rw [Real.inner_apply]
  linarith [hy.2]

/-- The proximal map of a convex, lower semicontinuous, proper function is `1`-Lipschitz. -/
example : LipschitzWith 1 (prox fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) := by
  refine convexFun_sq.lipschitzWith_prox ?_ ⟨fun x ↦ EReal.bot_lt_coe _, 0, EReal.coe_lt_top _⟩
  exact (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous

end Examples.ConvexFunctions
