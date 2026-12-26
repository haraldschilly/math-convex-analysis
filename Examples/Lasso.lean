/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
import ConvexAnalysis

/-!
# A lasso problem

We minimize `F x = ‖A x - b‖² / 2 + 2 (|x₀| + |x₁|)` over `x ∈ ℝ²` with

`A = [1 0; 1 1; 1 2]`, `b = (0, 1, 3)`.

Without the penalty the solution is the least squares fit `(-1/6, 3/2)`. With the penalty a
solution is `(0, 1)`: the first coefficient is exactly zero. We prove this, compute the proximal
operator of the penalty, and bound the error of ISTA and FISTA after `N` steps.

Norms and inner products are Euclidean here, so points live in `EuclideanSpace ℝ (Fin n)`, written
`!₂[a, b]`, and not in `Fin n → ℝ`, whose norm in Mathlib is the maximum norm.
-/

open Set ConvexAnalysis

namespace Examples.Lasso

/-! ### 1. The problem -/

/-- The matrix. -/
def M : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 1, 2]

/-- The matrix as a bounded linear map between Euclidean spaces. -/
noncomputable def A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

/-- The right-hand side. -/
def b : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 3]

/-- The objective. -/
noncomputable def F (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖A x - b‖ ^ 2 / 2 + 2 * ∑ i, |x i|

/-- A solution. -/
def xs : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

/-! ### 2. Optimality

The smooth part has the gradient `A† (A x - b)`. So `x` is optimal if and only if `A† (b - A x)` is
a subgradient of the penalty at `x`. The subgradients of `μ ‖·‖₁` are known
(`hasSubgradientAt_mul_sum_abs_iff`), and `isMinOn_lasso_iff` puts both together: `x` is optimal if
and only if `u = A† (b - A x)` satisfies `|u i| ≤ μ` and `u i * x i = μ * |x i|` for every `i`. -/

/-- The adjoint of `A` is the transposed matrix. Here `A† (b - A xs) = (1, 2)`. -/
theorem adjoint_residual : A.adjoint (b - A xs) = !₂[1, 2] := by
  rw [A, adjoint_toEuclideanLin_apply]
  ext i
  fin_cases i <;>
    norm_num [M, b, xs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.toLpLin_apply]

/-- **`(0, 1)` minimizes `F`.** The first correlation, `1`, is below the penalty weight `2`, so the
first coefficient may be zero. The second correlation is `2`, as it must be for `x₁ > 0`. -/
theorem isMinOn_xs : IsMinOn F univ xs := by
  refine (isMinOn_lasso_iff A b (by norm_num)).2 fun i ↦ ?_
  rw [adjoint_residual]
  fin_cases i <;> norm_num [xs]

/-! ### 3. The proximal operator

The proximal operator of `τ ‖·‖₁` is soft thresholding in each coordinate: move by `τ` towards
zero, and stop at zero. -/

/-- With `τ = 1`, the point `(3, -1/2)` goes to `(2, 0)`. -/
example : prox (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((1 * ∑ i, |y i| : ℝ) : EReal)) !₂[3, -1 / 2] =
    !₂[2, 0] := by
  rw [prox_mul_sum_abs zero_le_one]
  ext i
  fin_cases i <;> norm_num [softThreshold]

/-! ### 4. ISTA and FISTA

Both methods repeat a gradient step for the smooth part and a proximal step for the penalty. The
theorems below assume a step size `γ` with `γ ‖A‖² ≤ 1`. The sum of the squares of the entries
bounds `‖A‖²`. -/

/-- `‖A‖² ≤ 8`, so the step size `1/8` is allowed. -/
theorem norm_A_sq_le : ‖A‖ ^ 2 ≤ 8 := by
  refine (norm_toEuclideanLin_sq_le M).trans_eq ?_
  norm_num [M, Fin.sum_univ_succ]

/-- One proximal gradient step with step size `1/8`; the threshold is `1/8 * 2`. -/
noncomputable def step (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ softThreshold (1 / 8 * 2) ((z - (1 / 8 : ℝ) • A.adjoint (A z - b)) i)

/-- The ISTA iterates, started at `0`. -/
noncomputable def ista : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | k + 1 => step (ista k)

/-- The start `0` has distance `1` from the solution. -/
theorem norm_zero_sub_xs : ‖(0 : EuclideanSpace ℝ (Fin 2)) - xs‖ ^ 2 = 1 := by
  simp [xs, EuclideanSpace.norm_sq_eq]

/-- **ISTA** is within `4 / (N + 1)` of the optimal value after `N + 1` steps. -/
theorem ista_bound (N : ℕ) : F (ista (N + 1)) - F xs ≤ 4 / (N + 1) := by
  have hγ : 1 / 8 * ‖A‖ ^ 2 ≤ 1 := by linarith [norm_A_sq_le]
  refine (ista_rate_lasso A b (μ := 2) (by norm_num) (by norm_num) hγ (x := ista) (fun _ ↦ rfl) xs
    N).trans_eq ?_
  rw [ista, norm_zero_sub_xs]
  field_simp
  norm_num

/-- **FISTA** adds momentum: the step starts at `y k`, a point beyond `x k`. Any sequences that
follow its rule are within `16 / (N + 2)²` of the optimal value after `N + 1` steps. -/
theorem fista_bound (x y : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) (hx0 : x 0 = 0)
    (hy0 : y 0 = x 0) (ht0 : t 0 = 1) (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hx : ∀ k, x (k + 1) = step (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) (N : ℕ) :
    F (x (N + 1)) - F xs ≤ 16 / ((N : ℝ) + 2) ^ 2 := by
  refine (fista_rate_lasso A b (μ := 2) (by norm_num) (L := 8) (by norm_num) norm_A_sq_le ht0 ht hy0
    (fun k ↦ by rw [hx, step, one_div]) hy xs N).trans_eq ?_
  rw [hx0, norm_zero_sub_xs]
  norm_num

end Examples.Lasso
