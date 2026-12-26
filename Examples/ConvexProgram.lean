/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
import ConvexAnalysis

/-!
# A convex program with constraints

Two machines share a job of `3` units. The costs are `x₀²` and `2 x₁²`, and the first machine can do
at most `5/2` units:

minimize `x₀² + 2 x₁²` subject to `x₀ + x₁ ≥ 3` and `x₀ ≤ 5/2`.

We show that `(2, 1)` is a solution. The certificate is a multiplier for each constraint, `4` and
`0`. Then we use the multiplier `4` as a price for the work: with this price the constraint is not
needed any more, and gradient descent finds the solution, with a known error after `N` steps.

For convex programs the library writes the constraints as `g i x ≤ 0`, with multipliers `μ i ≥ 0`.
-/

open Set ConvexAnalysis
open scoped InnerProductSpace

namespace Examples.ConvexProgram

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ### 1. The problem -/

/-- The cost. -/
def f (x : Plane) : ℝ := x 0 ^ 2 + 2 * x 1 ^ 2

/-- The constraints `g i x ≤ 0`: the job is done, and the first machine is not overloaded. -/
noncomputable def g : Fin 2 → Plane → ℝ := ![fun x ↦ 3 - x 0 - x 1, fun x ↦ x 0 - 5 / 2]

/-- The solution. -/
def xs : Plane := !₂[2, 1]

/-- The multipliers. The second constraint is not active at `(2, 1)`, so its multiplier is `0`. -/
def μ : Fin 2 → ℝ := ![4, 0]

/-! ### 2. Optimality

If nonnegative multipliers balance the subgradients, `u₀ + ∑ i, μ i • u i = 0`, and
`μ i * g i x = 0` for all `i`, then `x` is optimal (`isMinOn_of_kkt_of_forall_le`). For the
subgradients it is enough to prove inequalities between real numbers. If you have gradients and
convexity already, use `isMinOn_of_kkt_of_hasGradientAt`. -/

/-- `(4, 4)` is a subgradient of the cost at `(2, 1)`. -/
theorem subgradient_f : !₂[4, 4] ∈ subdifferential (fun x ↦ (f x : EReal)) xs := by
  refine hasSubgradientAt_coe_iff.2 fun y ↦ ?_
  simp [f, xs, PiLp.inner_apply, Fin.sum_univ_two]
  nlinarith [sq_nonneg (y 0 - 2), sq_nonneg (y 1 - 1)]

/-- The constraints are affine, and their coefficients are subgradients. -/
theorem subgradient_g (i : Fin 2) :
    (![!₂[-1, -1], !₂[1, 0]] : Fin 2 → Plane) i ∈ subdifferential (fun x ↦ (g i x : EReal)) xs := by
  refine hasSubgradientAt_coe_iff.2 fun y ↦ ?_
  fin_cases i <;> simp [g, xs, PiLp.inner_apply, Fin.sum_univ_two]
  linarith

/-- `(2, 1)` is feasible. -/
theorem xs_feasible : ∀ i, g i xs ≤ 0 := by
  intro i
  fin_cases i <;> norm_num [g, xs]

/-- **No feasible point is cheaper than `(2, 1)`.** The balance is `(4, 4) + 4 • (-1, -1) = 0`. -/
theorem optimal : IsMinOn f {x | ∀ i, g i x ≤ 0} xs := by
  refine isMinOn_of_kkt_of_forall_le μ _ _ ?_ ?_ subgradient_f subgradient_g ?_
  · intro i
    fin_cases i <;> simp [μ]
  · intro i
    fin_cases i <;> norm_num [μ, g, xs]
  · ext j
    fin_cases j <;> simp [μ, Fin.sum_univ_two]

/-! ### 3. Gradient descent with the price `4`

The machines earn `4` for each unit of work and pay the fixed amount `12`. The total cost is then
`f x + 4 * (3 - x₀ - x₁)`, the Lagrangian of the problem, and there is no constraint. -/

/-- The cost with the price. -/
def L (x : Plane) : ℝ := f x + 4 * (3 - x 0 - x 1)

/-- Its gradient. -/
def L' (x : Plane) : Plane := !₂[2 * x 0 - 4, 4 * x 1 - 4]

/-- `L'` is the gradient of `L`: we compute the derivative in coordinates and compare. -/
theorem hasGradientAt_L (x : Plane) : HasGradientAt L (L' x) x := by
  have h (i : Fin 2) := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt (x := x)
  refine hasGradientAt_of_hasFDerivAt ((((h 0).pow 2).add (((h 1).pow 2).const_mul 2)).add
    ((((h 0).const_sub 3).sub (h 1)).const_mul 4)) fun v ↦ ?_
  simp [L', PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- `L` is convex, because its gradient is monotone. -/
theorem convexOn_L : ConvexOn ℝ univ L := by
  refine convexOn_of_inner_sub_sub_nonneg convex_univ
    (fun x _ ↦ (hasGradientAt_L x).hasGradientWithinAt) fun x _ y _ ↦ ?_
  simp [L', PiLp.inner_apply, Fin.sum_univ_two]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- The gradient is Lipschitz with the constant `4`. -/
theorem lipschitz_L' (x y : Plane) : ‖L' x - L' y‖ ≤ 4 * ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  simp [mul_pow, EuclideanSpace.real_norm_sq_eq, L', Fin.sum_univ_two]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- Gradient descent with the step size `1/4`, started at `0`. -/
noncomputable def x : ℕ → Plane
  | 0 => 0
  | k + 1 => x k - (1 / 4 : ℝ) • L' (x k)

/-- **After `N + 1` steps the cost is within `10 / (N + 1)` of the optimal value `6`.** The theorem
`gradientDescent_rate` compares the iterates with any point; we choose the solution `(2, 1)`. -/
theorem gradientDescent_bound (N : ℕ) : L (x (N + 1)) - 6 ≤ 10 / (N + 1) := by
  have h := gradientDescent_rate convexOn_L hasGradientAt_L lipschitz_L' (γ := 1 / 4) (by norm_num)
    (by norm_num) (x := x) (fun _ ↦ rfl) xs N
  have h0 : ‖x 0 - xs‖ ^ 2 = 5 := by
    norm_num [x, xs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h6 : L xs = 6 := by norm_num [L, f, xs]
  rw [h0, h6] at h
  refine h.trans_eq ?_
  field_simp
  norm_num

end Examples.ConvexProgram
