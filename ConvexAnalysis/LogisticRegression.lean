/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.DampedNewton
public import ConvexAnalysis.NewtonLineSearch
public import ConvexAnalysis.Recession
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# L2-penalised logistic regression and its Newton methods

The objective of **L2-penalised logistic regression** with sample weights `sᵢ ≥ 0` and an
unpenalised intercept is `f (w, b) = C ∑ᵢ sᵢ l (yᵢ, ⟪xᵢ, w⟫ + b) + ‖w‖² / 2` with the logistic
loss `l (y, η) = log (1 + e^η) - y η` and labels `yᵢ ∈ {0, 1}`. This file proves the properties of
the loss (derivatives, `l'' = σ (1 - σ) ∈ (0, 1/4]`, `|l'''| ≤ l''`, `|l'''| ≤ 1 / (6 √3)`), the
structure of the Hessian, existence and uniqueness of the minimiser exactly when both classes have
positive weight, error bounds from the gradient, and the convergence of Newton's method: locally
quadratic ([NW, Theorem 3.5][NW]) and, with backtracking, globally convergent with an eventually
quadratic phase ([BV, Section 9.5.3][BV], via `DampedNewton.lean`).

## Main definitions

* `ConvexAnalysis.logisticLoss y η = log (1 + e^η) - y η` and its curvature
  `ConvexAnalysis.logisticCurv η = σ η (1 - σ η)`, with Mathlib's `Real.sigmoid` `σ`.
* `ConvexAnalysis.logisticObjective C s y a Q z = C ∑ᵢ sᵢ l (yᵢ, ⟪aᵢ, z⟫) + ⟪Q z, z⟫ / 2` on a real
  inner product space, with its gradient `ConvexAnalysis.logisticGradient` and Hessian
  `ConvexAnalysis.logisticHessian` (`H z = C ∑ᵢ sᵢ l'' (⟪aᵢ, z⟫) aᵢ ⊗ aᵢ + Q`).
* `ConvexAnalysis.interceptFeature x = (x, 1)` and `ConvexAnalysis.interceptPenalty (w, b) = (w, 0)`
  on `WithLp 2 (E × ℝ)`: with `aᵢ = (xᵢ, 1)` and `Q` this projection, the objective is the one
  with an unpenalised intercept (`ConvexAnalysis.logisticObjective_intercept`).

## Main statements

* The loss: `ConvexAnalysis.hasDerivAt_logisticLoss`, `ConvexAnalysis.deriv_logisticLoss`
  (`l' = σ - y`), `ConvexAnalysis.hasDerivAt_deriv_logisticLoss` (`l'' = σ (1 - σ)`, which is
  Mathlib's `deriv Real.sigmoid` by `ConvexAnalysis.logisticCurv_eq_deriv_sigmoid`),
  `ConvexAnalysis.logisticCurv_pos`, `ConvexAnalysis.logisticCurv_le` (`l'' ≤ 1/4`),
  `ConvexAnalysis.abs_logisticCurv_mul_le` (`|l'''| ≤ l''`, generalised self-concordance with
  constant `1` [Bach2010, Section 3][Bach2010]), `ConvexAnalysis.abs_logisticCurv_mul_le_sqrt_three`
  (`|l'''| ≤ √3 / 18 = 1 / (6 √3)`), `ConvexAnalysis.exp_neg_abs_mul_le_logisticCurv_add`
  (`e^{-|t|} l'' (η) ≤ l'' (η + t)`), `ConvexAnalysis.strictConvexOn_logisticLoss`.
* The general objective: `ConvexAnalysis.hasGradientAt_logisticObjective`,
  `ConvexAnalysis.hasFDerivAt_logisticGradient`, `ConvexAnalysis.convexOn_logisticObjective`,
  the global bounds `ConvexAnalysis.norm_logisticHessian_le` and
  `ConvexAnalysis.norm_logisticHessian_sub_le` (the Hessian is `C √3 / 18 ∑ᵢ sᵢ ‖aᵢ‖³`-Lipschitz),
  **the exponential comparison of Hessians** `ConvexAnalysis.exp_neg_mul_le_inner_logisticHessian`
  (`e^{-R ‖w‖} H z ⪯ H (z + w)` for `‖aᵢ‖ ≤ R`, [Bach2010, Proposition 1][Bach2010]) and the
  **computable error bounds** `ConvexAnalysis.norm_sub_le_neg_log_of_logisticGradient` and
  `ConvexAnalysis.norm_sub_le_two_mul_of_logisticGradient` (`‖z - z⋆‖ ≤ 2 ‖∇f z‖ / μ` if
  `μ I ⪯ H z` and `2 R ‖∇f z‖ ≤ μ`).
* The intercept: `ConvexAnalysis.norm_fst_sq_le_inner_logisticHessian_intercept`
  (`H ⪰ blockdiag (I, 0)`), `ConvexAnalysis.min_mul_norm_sq_le_inner_logisticHessian_intercept`
  (an explicit lower eigenvalue bound),
  `ConvexAnalysis.forall_inner_logisticHessian_intercept_pos_iff` (`H ≻ 0` iff `∑ᵢ sᵢ > 0`),
  `ConvexAnalysis.isInvertible_logisticHessian_intercept`,
  `ConvexAnalysis.strictConvexOn_logisticObjective_intercept`.
* **Existence**: `ConvexAnalysis.isBounded_setOf_logisticObjective_intercept_le` and
  `ConvexAnalysis.tendsto_logisticObjective_intercept_cobounded` (coercivity if both classes have
  positive weight), `ConvexAnalysis.existsUnique_isMinOn_logisticObjective_intercept`,
  `ConvexAnalysis.not_exists_isMinOn_logisticObjective_intercept` (no minimiser if one class is
  missing), `ConvexAnalysis.exists_isMinOn_logisticObjective_intercept_iff` (a minimiser exists
  iff both classes have positive weight or all weights vanish) and
  `ConvexAnalysis.existsUnique_isMinOn_logisticObjective_intercept_iff` (it is unique iff both
  classes have positive weight).
* **The mean form**: `ConvexAnalysis.logisticObjective_div_eq`,
  `ConvexAnalysis.hasGradientAt_inv_mul_logisticObjective` and
  `ConvexAnalysis.norm_logisticGradient_eq_mul` (`‖∇f‖ = C ∑ᵢ sᵢ ‖∇f̄‖`).
* **Newton's method**: `ConvexAnalysis.norm_newtonSeq_logistic_succ_sub_le` (local quadratic
  convergence, [NW, Theorem 3.5][NW]) and
  `ConvexAnalysis.IsDampedNewtonRun.exists_quadratic_logistic_intercept` (damped Newton with
  backtracking has a damped phase of bounded length and then takes unit steps and converges
  quadratically, [BV, Section 9.5.3][BV]), also for runs on the mean form
  (`ConvexAnalysis.IsDampedNewtonRun.exists_quadratic_logistic_intercept_mean`).

## Implementation notes

The objective is stated for an arbitrary real inner product space `F`, features `aᵢ ∈ F` and a
positive semidefinite symmetric penalty operator `Q`; all calculus (gradient, Hessian, their
bounds) is done once there. Logistic regression without an intercept is `Q = id`; with an
unpenalised intercept, `F = WithLp 2 (E × ℝ)` (the Hilbert product used elsewhere in the
library), `aᵢ = (xᵢ, 1)` and `Q (w, b) = (w, 0)`. Hessian bounds are quadratic-form bounds
`m ‖v‖² ≤ ⟪H z v, v⟫`, so no matrices or eigenvalues appear and `E` may be any real Hilbert space.
The lower Hessian bound is genuinely local: in the intercept direction the curvature
`C ∑ᵢ sᵢ l'' (⟪xᵢ, w⟫ + b)` tends to `0` as `|b| → ∞`, while the gradient and the Hessian are
globally Lipschitz; this is the setting of `ConvexAnalysis.IsDampedNewtonRun.exists_quadratic`.

The objective is the one of scikit-learn's `newton-cholesky` solver for `LogisticRegression`
([Pedregosa et al.][PedregosaEtAl2011]), and the damped Newton theorems use its Armijo
parameters; as far as checked in its public source, the solver minimises the mean form
`f̄ = f / (C ∑ᵢ sᵢ)` (`ConvexAnalysis.logisticObjective_div_eq`), takes Newton directions from a
symmetric linear solve, and backtracks from the unit step with factor `1/2`, accepting a step by
the Armijo condition with constant `2⁻¹¹`; it stops when `max |∇f̄| ≤ tol` and half the squared
Newton decrement is at most `tol`. Damped Newton runs on `f̄` are the runs on `f`
(`ConvexAnalysis.isDampedNewtonRun_const_mul_iff`). By `ConvexAnalysis.norm_logisticGradient_eq_mul`
and `‖·‖₂ ≤ √d ‖·‖_∞`, the stopping rule bounds `‖∇f‖` and, with the error bounds above, the
distance to the minimiser.

Left out: the further acceptance tests of scikit-learn's line search, which the theorems do not
model: at the first trial, the unit step is accepted without the Armijo condition if the Armijo
term `|2⁻¹¹ ⟪∇f̄, p⟫|` and `max |∇f̄|` at the new point are at most `tol`; and when the change of
`f̄` is within `16` machine epsilons of `|f̄|`, a step is accepted by the approximate Armijo
condition of Hager and Zhang, `φ' (t) ≤ (2 · 2⁻¹¹ - 1) φ' (0)` for `φ (t) = f̄ (z + t p)`. Left
out are also its cap of 21 backtracking trials and its fallback to L-BFGS when the line search
fails, when the Newton direction is not a descent direction or when the Hessian is singular or
ill-conditioned (the theorems assume exact backtracking, which terminates), floating point and
the backward error of the
symmetric indefinite (Bunch–Kaufman) factorisation used for the linear solve
([Higham, Chapter 11][Higham2002]), statistical properties of the estimator (bias reduction by a
Jeffreys-prior penalty, [Firth1993]), the Newton-decrement form of Bach's local analysis
([Bach2010, Proposition 2][Bach2010], (7)–(9)) and the Newton methods for generalised
self-concordant functions of [Sun–Tran-Dinh][SunTranDinh2019], which measure distances in the
local norm of the Hessian; the Euclidean error bound
`ConvexAnalysis.norm_sub_le_neg_log_of_logisticGradient` is proved instead.

Mathlib has `Real.sigmoid` but no logistic loss, logistic regression, self-concordance or Newton
method for optimisation; no open Mathlib PR proposes them (searched on 2026-12-03 for logistic,
sigmoid, concordant, Newton, softplus, log-sum-exp, cross entropy; found only PRs on Newton
polygons and the Newton–Maclaurin inequalities). optlib contains no logistic regression and no
self-concordance. ReasBook has self-concordant functions and the damped Newton method after
[Nesterov, Chapter 5][Nesterov] (see `ConvexAnalysis.SelfConcordant`) and the conjugate of the
logistic loss ([BC, Example 13.2][BC]); a text search of its version branches (2026-12-26) found no
logistic regression. Nothing is adapted.

## References

* [F. Bach, *Self-concordant analysis for logistic regression*][Bach2010], Electron. J. Stat. 4
  (2010), Propositions 1 and 2, Section 3.
* [S. Boyd, L. Vandenberghe, *Convex Optimization*][BV], Cambridge University Press, 2004,
  Section 9.5.3.
* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006,
  Theorem 3.5.
* [N. J. Higham, *Accuracy and Stability of Numerical Algorithms*][Higham2002], 2nd ed., SIAM,
  2002, Chapter 11 (left out).
* [D. Firth, *Bias reduction of maximum likelihood estimates*][Firth1993], Biometrika 80 (1993)
  (left out).
* [T. Sun, Q. Tran-Dinh, *Generalized self-concordant functions: a recipe for Newton-type
  methods*][SunTranDinh2019], Math. Program. 178 (2019) (left out).
* [F. Pedregosa et al., *Scikit-learn: Machine Learning in Python*][PedregosaEtAl2011],
  J. Mach. Learn. Res. 12 (2011).

## Tags

logistic regression, logistic loss, sigmoid, L2 penalty, intercept, self-concordance, Newton's
method, damped Newton method, backtracking, error bound, coercivity
-/

@[expose] public section

open Set Filter Topology Real Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### The logistic loss -/

section Loss

/-- The **logistic loss** `l (y, η) = log (1 + e^η) - y η` of the linear predictor `η` for the
label `y` (the negative log-likelihood of `y ∈ {0, 1}` under `P (y = 1) = σ (η)`). -/
noncomputable def logisticLoss (y η : ℝ) : ℝ := log (1 + exp η) - y * η

/-- The **curvature of the logistic loss**, `l'' = σ (1 - σ)` with the sigmoid `σ`. -/
noncomputable def logisticCurv (η : ℝ) : ℝ := sigmoid η * (1 - sigmoid η)

variable {y η : ℝ}

private theorem one_add_exp_pos (η : ℝ) : 0 < 1 + exp η := by positivity

/-- The sigmoid as `e^η / (1 + e^η)`. -/
theorem sigmoid_eq_exp_div (η : ℝ) : sigmoid η = exp η / (1 + exp η) := by
  rw [sigmoid_def, exp_neg]
  field_simp
  ring

/-- The derivative of the logistic loss is `σ (η) - y`. -/
theorem hasDerivAt_logisticLoss (y η : ℝ) :
    HasDerivAt (logisticLoss y) (sigmoid η - y) η := by
  have h1 := ((hasDerivAt_exp η).const_add 1).log (one_add_exp_pos η).ne'
  have h2 := (hasDerivAt_id η).const_mul y
  convert h1.sub h2 using 1
  · rfl
  · rw [sigmoid_eq_exp_div]
    simp

/-- The logistic loss is continuous. -/
theorem continuous_logisticLoss (y : ℝ) : Continuous (logisticLoss y) :=
  continuous_iff_continuousAt.2 fun η ↦ (hasDerivAt_logisticLoss y η).continuousAt

/-- The curvature in closed form, `σ (1 - σ) = 1 / (2 + e^η + e^{-η})`. -/
theorem logisticCurv_eq (η : ℝ) : logisticCurv η = 1 / (2 + exp η + exp (-η)) := by
  rw [logisticCurv, sigmoid_eq_exp_div, exp_neg]
  have := exp_pos η
  field_simp
  ring

/-- The curvature is positive. -/
theorem logisticCurv_pos (η : ℝ) : 0 < logisticCurv η :=
  mul_pos (sigmoid_pos η) (sub_pos.2 (sigmoid_lt_one η))

/-- The curvature is at most `1/4`. -/
theorem logisticCurv_le (η : ℝ) : logisticCurv η ≤ 1 / 4 := by
  rw [logisticCurv]
  nlinarith [sq_nonneg (sigmoid η - 1 / 2)]

/-- The derivative of the curvature, the third derivative of the logistic loss, is
`σ (1 - σ) (1 - 2 σ)`. -/
theorem hasDerivAt_logisticCurv (η : ℝ) :
    HasDerivAt logisticCurv (logisticCurv η * (1 - 2 * sigmoid η)) η := by
  have h := hasDerivAt_sigmoid η
  convert h.mul (h.const_sub 1) using 1
  · rfl
  · rw [logisticCurv]
    ring

/-- The derivative of the logistic loss is `σ - y`. -/
theorem deriv_logisticLoss (y : ℝ) : deriv (logisticLoss y) = fun η ↦ sigmoid η - y :=
  funext fun η ↦ (hasDerivAt_logisticLoss y η).deriv

/-- The curvature is the derivative of the sigmoid (Mathlib's `Real.deriv_sigmoid`). -/
theorem logisticCurv_eq_deriv_sigmoid : logisticCurv = deriv sigmoid := by
  rw [deriv_sigmoid]
  rfl

/-- The logistic loss has the second derivative `σ (1 - σ)`: the derivative `σ - y` of the loss
(`ConvexAnalysis.deriv_logisticLoss`) has the derivative `logisticCurv`. -/
theorem hasDerivAt_deriv_logisticLoss (y η : ℝ) :
    HasDerivAt (deriv (logisticLoss y)) (logisticCurv η) η := by
  rw [deriv_logisticLoss]
  exact (hasDerivAt_sigmoid η).sub_const y

/-- **Generalised self-concordance of the logistic loss** with constant `1`
([Bach2010, Section 3][Bach2010]): `|l'''| ≤ l''`. -/
theorem abs_logisticCurv_mul_le (η : ℝ) :
    |logisticCurv η * (1 - 2 * sigmoid η)| ≤ logisticCurv η := by
  rw [abs_mul, abs_of_pos (logisticCurv_pos η)]
  refine mul_le_of_le_one_right (logisticCurv_pos η).le (abs_le.2 ⟨?_, ?_⟩)
  · linarith [sigmoid_lt_one η]
  · linarith [sigmoid_pos η]

/-- **The third derivative of the logistic loss is bounded**: `|l'''| ≤ 1 / (6 √3) = √3 / 18`. -/
theorem abs_logisticCurv_mul_le_sqrt_three (η : ℝ) :
    |logisticCurv η * (1 - 2 * sigmoid η)| ≤ √3 / 18 := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  set u := 1 - 2 * sigmoid η
  have hd : logisticCurv η = (1 - u ^ 2) / 4 := by
    simp only [logisticCurv, u]
    ring
  have hu1 : u ^ 2 ≤ 1 := by
    have := sigmoid_pos η
    have := sigmoid_lt_one η
    nlinarith
  have h3 : (√3 / 18) ^ 2 = 1 / 108 := by
    rw [div_pow, sq_sqrt (by norm_num)]
    norm_num
  rw [h3, hd, mul_pow]
  set v := u ^ 2
  have hv0 : 0 ≤ v := sq_nonneg u
  have key : v * (1 - v) ^ 2 ≤ 4 / 27 := by nlinarith [sq_nonneg (v - 1 / 3)]
  have : ((1 - v) / 4) ^ 2 * v = v * (1 - v) ^ 2 / 16 := by ring
  rw [this]
  linarith

/-- **The curvature is Lipschitz** with constant `√3 / 18`. -/
theorem abs_logisticCurv_sub_le (a b : ℝ) :
    |logisticCurv a - logisticCurv b| ≤ √3 / 18 * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := logisticCurv) (f' := fun η ↦ logisticCurv η * (1 - 2 * sigmoid η)) (s := univ)
    (fun η _ ↦ (hasDerivAt_logisticCurv η).hasDerivWithinAt)
    (fun η _ ↦ by rw [Real.norm_eq_abs]; exact abs_logisticCurv_mul_le_sqrt_three η)
    convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using h

/-- **The curvature changes at most exponentially** (generalised self-concordance in integrated
form, the one-dimensional case of (6) in [Bach2010, Proposition 1][Bach2010]):
`e^{-|t|} l'' (η) ≤ l'' (η + t)`. -/
theorem exp_neg_abs_mul_le_logisticCurv_add (η t : ℝ) :
    exp (-|t|) * logisticCurv η ≤ logisticCurv (η + t) := by
  rw [logisticCurv_eq, logisticCurv_eq, mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : exp (η + t) ≤ exp |t| * exp η := by
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith [le_abs_self t])
  have h2 : exp (-(η + t)) ≤ exp |t| * exp (-η) := by
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith [neg_abs_le t])
  have h3 : 1 ≤ exp |t| := one_le_exp (abs_nonneg t)
  have h4 : exp (-|t|) * exp |t| = 1 := by rw [← exp_add]; simp
  have hD : 2 + exp (η + t) + exp (-(η + t)) ≤ exp |t| * (2 + exp η + exp (-η)) := by
    rw [mul_add, mul_add]
    linarith
  calc exp (-|t|) * (2 + exp (η + t) + exp (-(η + t)))
      ≤ exp (-|t|) * (exp |t| * (2 + exp η + exp (-η))) := by gcongr
    _ = 2 + exp η + exp (-η) := by rw [← mul_assoc, h4, one_mul]

/-- The curvature is bounded below on bounded sets: `e^{-|η|} / 4 ≤ l'' (η)`. -/
theorem exp_neg_abs_div_le_logisticCurv (η : ℝ) : exp (-|η|) / 4 ≤ logisticCurv η := by
  have h := exp_neg_abs_mul_le_logisticCurv_add 0 η
  rw [zero_add, logisticCurv_eq 0] at h
  norm_num at h
  linarith

/-- The logistic loss is strictly convex in `η`. -/
theorem strictConvexOn_logisticLoss (y : ℝ) : StrictConvexOn ℝ univ (logisticLoss y) := by
  have hd : deriv (logisticLoss y) = fun η ↦ sigmoid η - y :=
    funext fun η ↦ (hasDerivAt_logisticLoss y η).deriv
  refine StrictMono.strictConvexOn_univ_of_deriv (continuous_logisticLoss y) ?_
  rw [hd]
  exact fun a b hab ↦ sub_lt_sub_right (sigmoid_strictMono hab) y

/-- The logistic loss for the label `0`, `log (1 + e^η)`, is at least `η`. -/
theorem le_logisticLoss_zero (η : ℝ) : η ≤ logisticLoss 0 η := by
  rw [logisticLoss, zero_mul, sub_zero]
  calc η = log (exp η) := (log_exp η).symm
    _ ≤ log (1 + exp η) := log_le_log (exp_pos η) (by linarith [exp_pos η])

/-- The logistic loss for the label `1` is at least `-η`. -/
theorem neg_le_logisticLoss_one (η : ℝ) : -η ≤ logisticLoss 1 η := by
  rw [logisticLoss, one_mul]
  have : 0 ≤ log (1 + exp η) := log_nonneg (by linarith [exp_pos η])
  linarith

/-- The logistic loss is positive for labels `y ∈ [0, 1]`. -/
theorem logisticLoss_pos (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (η : ℝ) : 0 < logisticLoss y η := by
  rw [logisticLoss]
  have h1 : 0 < log (1 + exp η) := log_pos (by linarith [exp_pos η])
  have h2 : η < log (1 + exp η) := by
    calc η = log (exp η) := (log_exp η).symm
      _ < log (1 + exp η) := log_lt_log (exp_pos η) (by linarith)
  rcases le_or_gt 0 η with h | h
  · nlinarith
  · nlinarith

/-- For a label `c ∈ {0, 1}`, `l (c, η) ≤ e^{(1 - 2 c) η}`: the loss of the label `1` tends to `0`
as `η → ∞`, that of the label `0` as `η → -∞`. -/
theorem logisticLoss_le_exp {c : ℝ} (hc : c = 0 ∨ c = 1) (η : ℝ) :
    logisticLoss c η ≤ exp ((1 - 2 * c) * η) := by
  rcases hc with rfl | rfl
  · rw [logisticLoss, zero_mul, sub_zero]
    norm_num
    linarith [log_le_sub_one_of_pos (one_add_exp_pos η)]
  · have e : logisticLoss 1 η = log (1 + exp (-η)) := by
      have h : 1 + exp (-η) = (1 + exp η) * exp (-η) := by
        rw [add_mul, one_mul, ← exp_add, add_neg_cancel, exp_zero, add_comm]
      rw [logisticLoss, h, log_mul (one_add_exp_pos η).ne' (exp_pos _).ne', log_exp]
      ring
    rw [e]
    norm_num
    linarith [log_le_sub_one_of_pos (one_add_exp_pos (-η))]

end Loss

/-! ### The objective, its gradient and Hessian -/

section Objective

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **L2-penalised logistic regression objective** in a general form,
`f z = C ∑ᵢ sᵢ l (yᵢ, ⟪aᵢ, z⟫) + ⟪Q z, z⟫ / 2`, with sample weights `s`, labels `y`, feature
vectors `a i` in a real inner product space `F` and a penalty operator `Q`. With an intercept,
`F = WithLp 2 (E × ℝ)`, `a i = (x i, 1)` and `Q (w, b) = (w, 0)`
(`ConvexAnalysis.logisticObjective_intercept`). -/
noncomputable def logisticObjective (C : ℝ) (s y : ι → ℝ) (a : ι → F) (Q : F →L[ℝ] F)
    (z : F) : ℝ :=
  C * ∑ i, s i * logisticLoss (y i) ⟪a i, z⟫_ℝ + ⟪Q z, z⟫_ℝ / 2

/-- The gradient of the objective, `C ∑ᵢ sᵢ (σ (⟪aᵢ, z⟫) - yᵢ) aᵢ + Q z`. -/
noncomputable def logisticGradient (C : ℝ) (s y : ι → ℝ) (a : ι → F) (Q : F →L[ℝ] F)
    (z : F) : F :=
  C • ∑ i, (s i * (sigmoid ⟪a i, z⟫_ℝ - y i)) • a i + Q z

/-- The Hessian of the objective, `C ∑ᵢ sᵢ σ (1 - σ) (⟪aᵢ, z⟫) aᵢ aᵢᵀ + Q`. -/
noncomputable def logisticHessian (C : ℝ) (s : ι → ℝ) (a : ι → F) (Q : F →L[ℝ] F) (z : F) :
    F →L[ℝ] F :=
  C • ∑ i, ((s i * logisticCurv ⟪a i, z⟫_ℝ) • innerSL ℝ (a i)).smulRight (a i) + Q

variable {C : ℝ} {s y : ι → ℝ} {a : ι → F} {Q : F →L[ℝ] F}

/-- The Hessian applied to a vector. -/
theorem logisticHessian_apply (z v : F) :
    logisticHessian C s a Q z v =
      C • ∑ i, (s i * logisticCurv ⟪a i, z⟫_ℝ * ⟪a i, v⟫_ℝ) • a i + Q v := by
  simp [logisticHessian, mul_assoc]

/-- The quadratic form of the Hessian,
`⟪H z v, v⟫ = C ∑ᵢ sᵢ σ (1 - σ) (⟪aᵢ, z⟫) ⟪aᵢ, v⟫² + ⟪Q v, v⟫`. -/
theorem inner_logisticHessian_apply (z v : F) :
    ⟪logisticHessian C s a Q z v, v⟫_ℝ =
      C * ∑ i, s i * logisticCurv ⟪a i, z⟫_ℝ * ⟪a i, v⟫_ℝ ^ 2 + ⟪Q v, v⟫_ℝ := by
  rw [logisticHessian_apply, inner_add_left, inner_smul_left, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **The gradient of the objective** for a symmetric penalty operator `Q`. -/
theorem hasGradientAt_logisticObjective [CompleteSpace F] (hQ : (Q : F →ₗ[ℝ] F).IsSymmetric)
    (z : F) : HasGradientAt (logisticObjective C s y a Q) (logisticGradient C s y a Q z) z := by
  have hloss : HasFDerivAt (fun z ↦ C * ∑ i, s i * logisticLoss (y i) ⟪a i, z⟫_ℝ)
      (C • ∑ i, s i • (sigmoid ⟪a i, z⟫_ℝ - y i) • innerSL ℝ (a i)) z := by
    refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun i _ ↦ ?_) C
    exact ((hasDerivAt_logisticLoss (y i) _).comp_hasFDerivAt z
      (innerSL ℝ (a i)).hasFDerivAt).const_mul (s i)
  have hq := hasGradientAt_quadratic (f := fun z ↦ ⟪Q z, z⟫_ℝ / 2) (b := 0) hQ
    (fun z ↦ by simp) z
  rw [sub_zero] at hq
  have hl : HasGradientAt (fun z ↦ C * ∑ i, s i * logisticLoss (y i) ⟪a i, z⟫_ℝ)
      (C • ∑ i, (s i * (sigmoid ⟪a i, z⟫_ℝ - y i)) • a i) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hloss using 1
    ext v
    simp [Finset.mul_sum, mul_assoc]
  exact HasGradientAt.add hl hq

/-- **The Hessian of the objective**: the gradient has the derivative `logisticHessian`. -/
theorem hasFDerivAt_logisticGradient (z : F) :
    HasFDerivAt (logisticGradient C s y a Q) (logisticHessian C s a Q z) z := by
  refine HasFDerivAt.add (HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum fun i _ ↦ ?_) C)
    Q.hasFDerivAt
  have h0 := hasDerivAt_deriv_logisticLoss (y i) (⟪a i, z⟫_ℝ)
  rw [deriv_logisticLoss] at h0
  have h := ((((h0).comp_hasFDerivAt z
    (innerSL ℝ (a i)).hasFDerivAt).const_mul (s i)).smul_const (a i))
  convert h using 2 <;> first | rfl | rw [smul_smul]

variable (hC : 0 ≤ C) (hs : ∀ i, 0 ≤ s i) (hQ0 : ∀ v, 0 ≤ ⟪Q v, v⟫_ℝ)
include hC hs

include hQ0 in
/-- The Hessian is positive semidefinite. -/
theorem inner_logisticHessian_nonneg (z v : F) : 0 ≤ ⟪logisticHessian C s a Q z v, v⟫_ℝ := by
  rw [inner_logisticHessian_apply]
  have : 0 ≤ ∑ i, s i * logisticCurv ⟪a i, z⟫_ℝ * ⟪a i, v⟫_ℝ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by have := logisticCurv_pos ⟪a i, z⟫_ℝ; have := hs i; positivity
  have := hQ0 v
  positivity

include hQ0 in
/-- **The objective is convex** for `C ≥ 0`, `s ≥ 0` and a positive semidefinite symmetric `Q`. -/
theorem convexOn_logisticObjective [CompleteSpace F] (hQ : (Q : F →ₗ[ℝ] F).IsSymmetric) :
    ConvexOn ℝ univ (logisticObjective C s y a Q) := by
  have h := strongConvexOn_of_hessian (m := 0) convex_univ
    (fun z _ ↦ hasGradientAt_logisticObjective (C := C) (s := s) (y := y) (a := a) hQ z)
    (fun z _ ↦ hasFDerivAt_logisticGradient z) fun z _ v ↦ by
      rw [zero_mul]
      exact inner_logisticHessian_nonneg hC hs hQ0 z v
  exact strongConvexOn_zero.1 h

/-- **The Hessian is bounded**: `‖H z‖ ≤ C / 4 ∑ᵢ sᵢ ‖aᵢ‖² + ‖Q‖`, since `σ (1 - σ) ≤ 1/4`. -/
theorem norm_logisticHessian_le (z : F) :
    ‖logisticHessian C s a Q z‖ ≤ C / 4 * ∑ i, s i * ‖a i‖ ^ 2 + ‖Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hs i) (sq_nonneg ‖a i‖)
    positivity) fun v ↦ ?_
  rw [logisticHessian_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hC, add_mul]
  refine add_le_add ?_ (Q.le_opNorm v)
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hs i),
    abs_of_pos (logisticCurv_pos _)]
  have h1 := logisticCurv_le ⟪a i, z⟫_ℝ
  have h2 := abs_real_inner_le_norm (a i) v
  have := hs i
  calc C * (s i * logisticCurv ⟪a i, z⟫_ℝ * |⟪a i, v⟫_ℝ| * ‖a i‖)
      ≤ C * (s i * (1 / 4) * (‖a i‖ * ‖v‖) * ‖a i‖) := by gcongr
    _ = C / 4 * (s i * ‖a i‖ ^ 2 * ‖v‖) := by ring

/-- **The gradient is Lipschitz** with constant `C / 4 ∑ᵢ sᵢ ‖aᵢ‖² + ‖Q‖`. -/
theorem norm_logisticGradient_sub_le (z z' : F) :
    ‖logisticGradient C s y a Q z - logisticGradient C s y a Q z'‖ ≤
      (C / 4 * ∑ i, s i * ‖a i‖ ^ 2 + ‖Q‖) * ‖z - z'‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ ↦ (hasFDerivAt_logisticGradient w).hasFDerivWithinAt)
    (fun w _ ↦ norm_logisticHessian_le hC hs w) convex_univ (mem_univ z') (mem_univ z)

/-- **The Hessian is Lipschitz** with constant `C √3 / 18 ∑ᵢ sᵢ ‖aᵢ‖³`, from the bound
`√3 / 18` on the third derivative of the logistic loss. -/
theorem norm_logisticHessian_sub_le (z z' : F) :
    ‖logisticHessian C s a Q z - logisticHessian C s a Q z'‖ ≤
      C * (√3 / 18) * (∑ i, s i * ‖a i‖ ^ 3) * ‖z - z'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hs i)
      (pow_nonneg (norm_nonneg (a i)) 3)
    positivity) fun v ↦ ?_
  have e : (logisticHessian C s a Q z - logisticHessian C s a Q z') v =
      C • ∑ i, (s i * (logisticCurv ⟪a i, z⟫_ℝ - logisticCurv ⟪a i, z'⟫_ℝ) * ⟪a i, v⟫_ℝ) •
        a i := by
    rw [sub_apply, logisticHessian_apply, logisticHessian_apply,
      add_sub_add_right_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul]
    ring_nf
  rw [e, norm_smul, Real.norm_of_nonneg hC]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hs i)]
  have h1 := abs_logisticCurv_sub_le ⟪a i, z⟫_ℝ ⟪a i, z'⟫_ℝ
  rw [← inner_sub_right] at h1
  have h2 := abs_real_inner_le_norm (a i) (z - z')
  have h3 := abs_real_inner_le_norm (a i) v
  have := hs i
  calc C * (s i * |logisticCurv ⟪a i, z⟫_ℝ - logisticCurv ⟪a i, z'⟫_ℝ| * |⟪a i, v⟫_ℝ| * ‖a i‖)
      ≤ C * (s i * (√3 / 18 * (‖a i‖ * ‖z - z'‖)) * (‖a i‖ * ‖v‖) * ‖a i‖) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = C * (√3 / 18) * (s i * ‖a i‖ ^ 3) * ‖z - z'‖ * ‖v‖ := by ring

include hQ0 in
/-- **The Hessian changes at most exponentially** (generalised self-concordance, the lower half of
(6) in [Bach2010, Proposition 1][Bach2010], for this objective): if `‖aᵢ‖ ≤ R` for all `i`, then
`e^{-R ‖w‖} ⟪H z v, v⟫ ≤ ⟪H (z + w) v, v⟫`. Exchanging `z` and `z + w` gives the upper half. -/
theorem exp_neg_mul_le_inner_logisticHessian {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, ‖a i‖ ≤ R)
    (z w v : F) :
    exp (-(R * ‖w‖)) * ⟪logisticHessian C s a Q z v, v⟫_ℝ ≤
      ⟪logisticHessian C s a Q (z + w) v, v⟫_ℝ := by
  rw [inner_logisticHessian_apply, inner_logisticHessian_apply, mul_add]
  have he : exp (-(R * ‖w‖)) ≤ 1 := exp_le_one_iff.2 (by have := norm_nonneg w; nlinarith)
  refine add_le_add ?_ (by nlinarith [hQ0 v, exp_pos (-(R * ‖w‖))])
  rw [← mul_assoc, mul_comm _ C, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [inner_add_right]
  have h1 := exp_neg_abs_mul_le_logisticCurv_add ⟪a i, z⟫_ℝ ⟪a i, w⟫_ℝ
  have h2 : exp (-(R * ‖w‖)) ≤ exp (-|⟪a i, w⟫_ℝ|) := by
    refine exp_le_exp.2 (neg_le_neg ?_)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hR i) (norm_nonneg w))
  have h3 : exp (-(R * ‖w‖)) * logisticCurv ⟪a i, z⟫_ℝ ≤
      logisticCurv (⟪a i, z⟫_ℝ + ⟪a i, w⟫_ℝ) :=
    (mul_le_mul_of_nonneg_right h2 (logisticCurv_pos _).le).trans h1
  have := hs i
  have := sq_nonneg ⟪a i, v⟫_ℝ
  calc exp (-(R * ‖w‖)) * (s i * logisticCurv ⟪a i, z⟫_ℝ * ⟪a i, v⟫_ℝ ^ 2)
      = s i * (exp (-(R * ‖w‖)) * logisticCurv ⟪a i, z⟫_ℝ) * ⟪a i, v⟫_ℝ ^ 2 := by ring
    _ ≤ s i * logisticCurv (⟪a i, z⟫_ℝ + ⟪a i, w⟫_ℝ) * ⟪a i, v⟫_ℝ ^ 2 := by gcongr

include hQ0 in
/-- The Hessian bound `μ I ⪯ H z` propagates along the segment from `z` to `z'` with the factor
`e^{-R t ‖z' - z‖}`, as needed by `ConvexAnalysis.mul_one_sub_exp_le_inner_of_hessian`. -/
theorem le_inner_logisticHessian_segment {R μ : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, ‖a i‖ ≤ R)
    {z z' : F} (hμ : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪logisticHessian C s a Q z v, v⟫_ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    μ * exp (-(R * ‖z' - z‖ * t)) * ‖z' - z‖ ^ 2 ≤
      ⟪logisticHessian C s a Q (z + t • (z' - z)) (z' - z), z' - z⟫_ℝ := by
  have h1 := exp_neg_mul_le_inner_logisticHessian hC hs hQ0 hR0 hR z (t • (z' - z)) (z' - z)
  rw [norm_smul, Real.norm_of_nonneg ht.1] at h1
  refine le_trans ?_ h1
  rw [show R * ‖z' - z‖ * t = R * (t * ‖z' - z‖) by ring, mul_comm μ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hμ _) (exp_pos _).le

include hQ0 in
/-- **A computable error bound from generalised self-concordance** (a Euclidean analogue of (7) in
[Bach2010, Proposition 2][Bach2010]): let `∇f z⋆ = 0`, `‖aᵢ‖ ≤ R` with `R > 0`, and
`μ ‖v‖² ≤ ⟪H z v, v⟫` at the current point `z` with `μ > 0`. If `R ‖∇f z‖ < μ`, then
`‖z - z⋆‖ ≤ -log (1 - R ‖∇f z‖ / μ) / R`. Everything on the right is computable at `z`. Bach
measures the distance in the local Hessian norm and his Proposition 2 also gives the existence
of `z⋆`; here `z⋆` is assumed. -/
theorem norm_sub_le_neg_log_of_logisticGradient {R μ : ℝ} (hR0 : 0 < R) (hR : ∀ i, ‖a i‖ ≤ R)
    {z zs : F} (hzs : logisticGradient C s y a Q zs = 0) (hμ0 : 0 < μ)
    (hμ : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪logisticHessian C s a Q z v, v⟫_ℝ)
    (hsmall : R * ‖logisticGradient C s y a Q z‖ < μ) :
    ‖z - zs‖ ≤ -log (1 - R * ‖logisticGradient C s y a Q z‖ / μ) / R := by
  set g := logisticGradient C s y a Q z
  set q := R * ‖g‖ / μ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [div_lt_one hμ0]; exact hsmall
  have hlog : 0 ≤ -log (1 - q) := neg_nonneg.2 (log_nonpos (by linarith) (by linarith))
  rw [← neg_sub, norm_neg]
  rcases eq_or_ne (zs - z) 0 with hd | hd
  · rw [hd, norm_zero]
    positivity
  have hdn : 0 < ‖zs - z‖ := norm_pos_iff.2 hd
  set r := R * ‖zs - z‖
  have hr : 0 < r := by positivity
  have key := mul_one_sub_exp_le_inner_of_hessian (f' := logisticGradient C s y a Q)
    (A := logisticHessian C s a Q) (x := z) (y := zs) (μ := μ) hr
    (fun w _ ↦ hasFDerivAt_logisticGradient w) fun t ht ↦
      le_inner_logisticHessian_segment hC hs hQ0 hR0.le hR hμ ht
  rw [hzs, zero_sub, inner_neg_left] at key
  have h2 : -⟪g, zs - z⟫_ℝ ≤ ‖g‖ * ‖zs - z‖ := by
    have := abs_real_inner_le_norm g (zs - z)
    linarith [neg_abs_le ⟪g, zs - z⟫_ℝ]
  -- `μ (1 - e^{-r}) ≤ R ‖∇f z‖`
  have h3 : μ * (1 - exp (-r)) ≤ R * ‖g‖ := by
    have h4 : μ * (1 - exp (-r)) / r * ‖zs - z‖ ^ 2 ≤ ‖g‖ * ‖zs - z‖ := key.trans h2
    have h5 : μ * (1 - exp (-r)) / r * ‖zs - z‖ ^ 2 = μ * (1 - exp (-r)) / R * ‖zs - z‖ := by
      simp only [r]
      field_simp
    rw [h5, mul_le_mul_iff_of_pos_right hdn, div_le_iff₀ hR0] at h4
    linarith
  have h6 : 1 - q ≤ exp (-r) := by
    have : 1 - exp (-r) ≤ q := by
      rw [le_div_iff₀ hμ0]
      linarith
    linarith
  have h7 : log (1 - q) ≤ -r := by
    rw [← log_exp (-r)]
    exact log_le_log (by linarith) h6
  rw [le_div_iff₀ hR0]
  simp only [r] at h7
  linarith

include hQ0 in
/-- **The error bound in a simple form**: under the hypotheses of
`ConvexAnalysis.norm_sub_le_neg_log_of_logisticGradient`, if `2 R ‖∇f z‖ ≤ μ`, then
`‖z - z⋆‖ ≤ 2 ‖∇f z‖ / μ`. (Bach's (7) has the constant `4`, under a condition of the same
kind in local norms, with `z⋆` not assumed.) -/
theorem norm_sub_le_two_mul_of_logisticGradient {R μ : ℝ} (hR0 : 0 < R) (hR : ∀ i, ‖a i‖ ≤ R)
    {z zs : F} (hzs : logisticGradient C s y a Q zs = 0) (hμ0 : 0 < μ)
    (hμ : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪logisticHessian C s a Q z v, v⟫_ℝ)
    (hsmall : 2 * R * ‖logisticGradient C s y a Q z‖ ≤ μ) :
    ‖z - zs‖ ≤ 2 * ‖logisticGradient C s y a Q z‖ / μ := by
  set g := logisticGradient C s y a Q z
  have hlt : R * ‖g‖ < μ := by linarith
  have h := norm_sub_le_neg_log_of_logisticGradient hC hs hQ0 hR0 hR hzs hμ0 hμ hlt
  set q := R * ‖g‖ / μ
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ 1 / 2 := by rw [div_le_iff₀ hμ0]; linarith
  -- `-log (1 - q) ≤ q / (1 - q) ≤ 2 q`
  have hl : -log (1 - q) ≤ 2 * q := by
    have h1 : 0 < 1 - q := by linarith
    have h2 := log_le_sub_one_of_pos (inv_pos.2 h1)
    rw [log_inv] at h2
    have h3 : (1 - q)⁻¹ - 1 ≤ 2 * q := by
      rw [inv_eq_one_div, div_sub_one h1.ne', div_le_iff₀ h1]
      nlinarith
    linarith
  refine h.trans ?_
  rw [div_le_div_iff₀ hR0 hμ0]
  calc -log (1 - q) * μ ≤ 2 * q * μ := by gcongr
    _ = 2 * ‖g‖ * R := by simp only [q]; field_simp

end Objective

/-! ### Logistic regression with an unpenalised intercept -/

section Intercept

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The penalty operator `(w, b) ↦ (w, 0)` of logistic regression with an unpenalised intercept
`b`, on the Hilbert product `E × ℝ`: `⟪Q z, z⟫ = ‖w‖²`. -/
noncomputable def interceptPenalty : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inl ℝ E ℝ).comp (WithLp.fstL 2 ℝ E ℝ))

/-- The feature vector `(x, 1)` of a sample `x`, whose inner product with `(w, b)` is the linear
predictor `⟪x, w⟫ + b`. -/
def interceptFeature (x : E) : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, 1)

/-- The penalty operator maps `(w, b)` to `(w, 0)`. -/
@[simp] theorem interceptPenalty_apply (v : WithLp 2 (E × ℝ)) :
    interceptPenalty v = WithLp.toLp 2 (v.fst, 0) := rfl

/-- `⟪Q v, w⟫` is the inner product of the weight parts. -/
theorem inner_interceptPenalty (v w : WithLp 2 (E × ℝ)) :
    ⟪interceptPenalty v, w⟫_ℝ = ⟪v.fst, w.fst⟫_ℝ := by
  simp [WithLp.prod_inner_apply]

/-- The penalty operator is symmetric. -/
theorem interceptPenalty_isSymmetric :
    ((interceptPenalty : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ)) :
      WithLp 2 (E × ℝ) →ₗ[ℝ] WithLp 2 (E × ℝ)).IsSymmetric := fun v w ↦ by
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_interceptPenalty, ← real_inner_comm v (interceptPenalty w), inner_interceptPenalty,
    real_inner_comm]

/-- The penalty is `‖w‖²`. -/
theorem inner_interceptPenalty_self (v : WithLp 2 (E × ℝ)) :
    ⟪interceptPenalty v, v⟫_ℝ = ‖v.fst‖ ^ 2 := by
  rw [inner_interceptPenalty, real_inner_self_eq_norm_sq]

/-- The inner product with a feature `(x, 1)` is the affine score `⟪x, w⟫ + b`. -/
theorem inner_interceptFeature (x : E) (v : WithLp 2 (E × ℝ)) :
    ⟪interceptFeature x, v⟫_ℝ = ⟪x, v.fst⟫_ℝ + v.snd := by
  simp [interceptFeature, WithLp.prod_inner_apply]

omit [InnerProductSpace ℝ E] in
/-- The squared norm of a feature `(x, 1)` is `‖x‖² + 1`. -/
theorem norm_interceptFeature_sq (x : E) : ‖interceptFeature x‖ ^ 2 = ‖x‖ ^ 2 + 1 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [interceptFeature]

omit [InnerProductSpace ℝ E] in
/-- A feature `(x, 1)` has norm at least `1`. -/
theorem one_le_norm_interceptFeature (x : E) : 1 ≤ ‖interceptFeature x‖ := by
  have h := norm_interceptFeature_sq x
  nlinarith [norm_nonneg (interceptFeature x), sq_nonneg ‖x‖]

/-- An elementary inequality: `c² / (t + 1) - a² / t ≤ (a + c)²` for `t > 0`. -/
private theorem sq_div_sub_sq_div_le {a c t : ℝ} (ht : 0 < t) :
    c ^ 2 / (t + 1) - a ^ 2 / t ≤ (a + c) ^ 2 := by
  have e : (a + c) ^ 2 - (c ^ 2 / (t + 1) - a ^ 2 / t) =
      ((t + 1) * a + t * c) ^ 2 / (t * (t + 1)) := by
    field_simp
    ring
  have : 0 ≤ ((t + 1) * a + t * c) ^ 2 / (t * (t + 1)) := by positivity
  linarith

variable (x : ι → E) {C : ℝ} {s y : ι → ℝ}

/-- **The objective with an intercept**, as minimised by scikit-learn's `LogisticRegression`
(up to the factor `1 / (C ∑ᵢ sᵢ)`): `f (w, b) = C ∑ᵢ sᵢ l (yᵢ, ⟪xᵢ, w⟫ + b) + ‖w‖² / 2`. -/
theorem logisticObjective_intercept (z : WithLp 2 (E × ℝ)) :
    logisticObjective C s y (interceptFeature ∘ x) interceptPenalty z =
      C * ∑ i, s i * logisticLoss (y i) (⟪x i, z.fst⟫_ℝ + z.snd) + ‖z.fst‖ ^ 2 / 2 := by
  simp only [logisticObjective, Function.comp_apply, inner_interceptFeature,
    inner_interceptPenalty_self]

/-- **The quadratic form of the Hessian with an intercept**: for `v = (u, c)`,
`⟪H z v, v⟫ = C ∑ᵢ sᵢ σ (1 - σ) (ηᵢ) (⟪xᵢ, u⟫ + c)² + ‖u‖²`. -/
theorem inner_logisticHessian_intercept (z v : WithLp 2 (E × ℝ)) :
    ⟪logisticHessian C s (interceptFeature ∘ x) interceptPenalty z v, v⟫_ℝ =
      C * ∑ i, s i * logisticCurv (⟪x i, z.fst⟫_ℝ + z.snd) * (⟪x i, v.fst⟫_ℝ + v.snd) ^ 2 +
        ‖v.fst‖ ^ 2 := by
  simp only [inner_logisticHessian_apply, Function.comp_apply, inner_interceptFeature,
    inner_interceptPenalty_self]

variable (hC : 0 ≤ C) (hs : ∀ i, 0 ≤ s i)
include hC hs

/-- **The Hessian dominates the penalty**: `H ⪰ blockdiag (I, 0)`, `‖u‖² ≤ ⟪H z v, v⟫` for
`v = (u, c)`. -/
theorem norm_fst_sq_le_inner_logisticHessian_intercept (z v : WithLp 2 (E × ℝ)) :
    ‖v.fst‖ ^ 2 ≤ ⟪logisticHessian C s (interceptFeature ∘ x) interceptPenalty z v, v⟫_ℝ := by
  rw [inner_logisticHessian_intercept]
  have : 0 ≤ ∑ i, s i * logisticCurv (⟪x i, z.fst⟫_ℝ + z.snd) * (⟪x i, v.fst⟫_ℝ + v.snd) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by
      have := logisticCurv_pos (⟪x i, z.fst⟫_ℝ + z.snd); have := hs i; positivity
  nlinarith

/-- **An explicit lower bound on the smallest eigenvalue of the Hessian**:
`min (1/2) (D / (2 (K + 1))) ‖v‖² ≤ ⟪H z v, v⟫` with `D = C ∑ᵢ sᵢ σ (1 - σ) (ηᵢ)` and
`K = C ∑ᵢ sᵢ σ (1 - σ) (ηᵢ) ‖xᵢ‖²`, where `ηᵢ = ⟪xᵢ, w⟫ + b`. -/
theorem min_mul_norm_sq_le_inner_logisticHessian_intercept (z v : WithLp 2 (E × ℝ)) :
    min (1 / 2) (C * (∑ i, s i * logisticCurv (⟪x i, z.fst⟫_ℝ + z.snd)) /
        (2 * (C * (∑ i, s i * logisticCurv (⟪x i, z.fst⟫_ℝ + z.snd) * ‖x i‖ ^ 2) + 1))) *
      ‖v‖ ^ 2 ≤ ⟪logisticHessian C s (interceptFeature ∘ x) interceptPenalty z v, v⟫_ℝ := by
  rw [inner_logisticHessian_intercept]
  set d : ι → ℝ := fun i ↦ s i * logisticCurv (⟪x i, z.fst⟫_ℝ + z.snd)
  have hd : ∀ i, 0 ≤ d i := fun i ↦ mul_nonneg (hs i) (logisticCurv_pos _).le
  set D := C * ∑ i, d i
  set K := C * ∑ i, d i * ‖x i‖ ^ 2
  set u := v.fst
  set c := v.snd
  have hK : 0 ≤ K := mul_nonneg hC (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _))
  have hD : 0 ≤ D := mul_nonneg hC (Finset.sum_nonneg fun i _ ↦ hd i)
  have ht : 0 < 2 * K + 1 := by linarith
  -- the sample terms
  have h1 : ∀ i, d i * (c ^ 2 / (2 * K + 1 + 1)) - d i * ‖x i‖ ^ 2 * ‖u‖ ^ 2 / (2 * K + 1) ≤
      d i * (⟪x i, u⟫_ℝ + c) ^ 2 := fun i ↦ by
    have h2 := sq_div_sub_sq_div_le (a := ⟪x i, u⟫_ℝ) (c := c) ht
    have h3 : ⟪x i, u⟫_ℝ ^ 2 ≤ ‖x i‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq' (by linarith [neg_abs_le ⟪x i, u⟫_ℝ, abs_real_inner_le_norm (x i) u])
        (by linarith [le_abs_self ⟪x i, u⟫_ℝ, abs_real_inner_le_norm (x i) u])
    have h4 : ⟪x i, u⟫_ℝ ^ 2 / (2 * K + 1) ≤ ‖x i‖ ^ 2 * ‖u‖ ^ 2 / (2 * K + 1) := by gcongr
    have h5 : d i * (⟪x i, u⟫_ℝ ^ 2 / (2 * K + 1)) ≤ d i * ‖x i‖ ^ 2 * ‖u‖ ^ 2 / (2 * K + 1) := by
      have := mul_le_mul_of_nonneg_left h4 (hd i)
      calc _ ≤ _ := this
        _ = _ := by ring
    have h6 := mul_le_mul_of_nonneg_left h2 (hd i)
    rw [mul_sub] at h6
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul] at hsum
  have hC' := mul_le_mul_of_nonneg_left hsum hC
  have hnorm : ‖v‖ ^ 2 = ‖u‖ ^ 2 + c ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have e1 : C * ((∑ i, d i) * (c ^ 2 / (2 * K + 1 + 1)) -
      (∑ i, d i * ‖x i‖ ^ 2) * ‖u‖ ^ 2 / (2 * K + 1)) =
      D * c ^ 2 / (2 * K + 1 + 1) - K * ‖u‖ ^ 2 / (2 * K + 1) := by
    simp only [D, K]
    ring
  rw [e1] at hC'
  have hKu : K * ‖u‖ ^ 2 / (2 * K + 1) ≤ ‖u‖ ^ 2 / 2 := by
    rw [div_le_div_iff₀ ht two_pos]
    nlinarith [sq_nonneg ‖u‖]
  have hm1 : min (1 / 2) (D / (2 * (K + 1))) ≤ 1 / 2 := min_le_left _ _
  have hm2 : min (1 / 2) (D / (2 * (K + 1))) ≤ D / (2 * (K + 1)) := min_le_right _ _
  have e2 : D * c ^ 2 / (2 * K + 1 + 1) = D / (2 * (K + 1)) * c ^ 2 := by ring
  rw [hnorm]
  have := sq_nonneg c
  have := sq_nonneg ‖u‖
  have hsd : ∑ i, s i * logisticCurv (⟪x i, z.fst⟫_ℝ + z.snd) * (⟪x i, u⟫_ℝ + c) ^ 2 =
      ∑ i, d i * (⟪x i, u⟫_ℝ + c) ^ 2 := rfl
  rw [hsd]
  nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_right hm2 (sq_nonneg c)]

omit hC in
/-- **The Hessian is positive definite iff some sample has positive weight** (for `C > 0`):
`0 < ⟪H z v, v⟫` for all `v ≠ 0` iff `0 < ∑ᵢ sᵢ`. -/
theorem forall_inner_logisticHessian_intercept_pos_iff (hC0 : 0 < C) (z : WithLp 2 (E × ℝ)) :
    (∀ v, v ≠ 0 → 0 < ⟪logisticHessian C s (interceptFeature ∘ x) interceptPenalty z v, v⟫_ℝ) ↔
      0 < ∑ i, s i := by
  constructor
  · intro h
    have h1 := h (WithLp.toLp 2 (0, 1)) (by
      intro h0
      have := congrArg WithLp.snd h0
      simp at this)
    rw [inner_logisticHessian_intercept] at h1
    simp only [WithLp.toLp_fst, inner_zero_right, WithLp.toLp_snd, zero_add, one_pow, mul_one,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1
    by_contra hle
    have h0 : ∀ i, s i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) ↦ hs i).1
        (le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun i _ ↦ hs i))
      exact fun i ↦ this i (Finset.mem_univ i)
    simp [h0] at h1
  · intro hsum v hv
    have hmin := min_mul_norm_sq_le_inner_logisticHessian_intercept x hC0.le hs z v
    refine lt_of_lt_of_le ?_ hmin
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    obtain ⟨j, -, hj⟩ :=
      Finset.exists_lt_of_sum_lt (show ∑ i, (0 : ℝ) < ∑ i, s i by simpa using hsum)
    have hD : 0 < ∑ i, s i * logisticCurv (⟪x i, z.fst⟫_ℝ + z.snd) :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hs i) (logisticCurv_pos _).le)
        ⟨j, Finset.mem_univ j, mul_pos hj (logisticCurv_pos _)⟩
    have hK : 0 ≤ ∑ i, s i * logisticCurv (⟪x i, z.fst⟫_ℝ + z.snd) * ‖x i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hs i) (logisticCurv_pos _).le)
        (sq_nonneg _)
    have : 0 < min (1 / 2) (C * (∑ i, s i * logisticCurv (⟪x i, z.fst⟫_ℝ + z.snd)) /
        (2 * (C * (∑ i, s i * logisticCurv (⟪x i, z.fst⟫_ℝ + z.snd) * ‖x i‖ ^ 2) + 1))) :=
      lt_min (by norm_num) (by positivity)
    positivity

omit hC in
/-- **Strict convexity** of the objective with an intercept, for `C > 0` and `∑ᵢ sᵢ > 0`. -/
theorem strictConvexOn_logisticObjective_intercept [CompleteSpace E] (hC0 : 0 < C)
    (hsum : 0 < ∑ i, s i) :
    StrictConvexOn ℝ univ (logisticObjective C s y (interceptFeature ∘ x) interceptPenalty) :=
  strictConvexOn_of_hessian convex_univ
    (fun z _ ↦ hasGradientAt_logisticObjective interceptPenalty_isSymmetric z)
    (fun z _ ↦ hasFDerivAt_logisticGradient z)
    fun z _ ↦ (forall_inner_logisticHessian_intercept_pos_iff x hs hC0 z).2 hsum

/-- A single sample bounds the objective from below: for labels in `[0, 1]`,
`C sⱼ l (yⱼ, ηⱼ) + ‖w‖² / 2 ≤ f (w, b)`. -/
theorem mul_logisticLoss_add_le_logisticObjective_intercept
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (j : ι) (z : WithLp 2 (E × ℝ)) :
    C * (s j * logisticLoss (y j) (⟪x j, z.fst⟫_ℝ + z.snd)) + ‖z.fst‖ ^ 2 / 2 ≤
      logisticObjective C s y (interceptFeature ∘ x) interceptPenalty z := by
  rw [logisticObjective_intercept]
  gcongr
  exact Finset.single_le_sum (f := fun i ↦ s i * logisticLoss (y i) (⟪x i, z.fst⟫_ℝ + z.snd))
    (fun i _ ↦ mul_nonneg (hs i) (logisticLoss_pos (hy i).1 (hy i).2 _).le) (Finset.mem_univ j)

omit hC in
/-- **Bounded sublevel sets** when both classes have positive weight: for `C > 0`, labels in
`{0, 1}` and samples `j`, `k` with `yⱼ = 1`, `y_k = 0`, `sⱼ, s_k > 0`, every sublevel set of the
objective is bounded. The penalty bounds `w` regardless of the data (even for separable data);
the two classes bound the intercept `b` from both sides. -/
theorem isBounded_setOf_logisticObjective_intercept_le (hC0 : 0 < C)
    (hy : ∀ i, y i = 0 ∨ y i = 1) (h1 : ∃ j, y j = 1 ∧ 0 < s j) (h0 : ∃ k, y k = 0 ∧ 0 < s k)
    (α : ℝ) :
    Bornology.IsBounded
      {z | logisticObjective C s y (interceptFeature ∘ x) interceptPenalty z ≤ α} := by
  obtain ⟨j, hyj, hsj⟩ := h1
  obtain ⟨k, hyk, hsk⟩ := h0
  have hy' : ∀ i, 0 ≤ y i ∧ y i ≤ 1 := fun i ↦ by rcases hy i with h | h <;> rw [h] <;> norm_num
  rw [isBounded_iff_forall_norm_le]
  refine ⟨(2 * |α| + 1) + (|α| / (C * s j) + |α| / (C * s k) +
    (‖x j‖ + ‖x k‖) * (2 * |α| + 1)), fun z hz ↦ ?_⟩
  simp only [mem_ofPred_eq] at hz
  set w := z.fst
  set b := z.snd
  have hj := mul_logisticLoss_add_le_logisticObjective_intercept x hC0.le hs hy' j z
  have hk := mul_logisticLoss_add_le_logisticObjective_intercept x hC0.le hs hy' k z
  rw [hyj] at hj
  rw [hyk] at hk
  have hlj := neg_le_logisticLoss_one (⟪x j, w⟫_ℝ + b)
  have hlk := le_logisticLoss_zero (⟪x k, w⟫_ℝ + b)
  have hpj : 0 ≤ logisticLoss 1 (⟪x j, w⟫_ℝ + b) := (logisticLoss_pos (by norm_num) le_rfl _).le
  have hpk : 0 ≤ logisticLoss 0 (⟪x k, w⟫_ℝ + b) := (logisticLoss_pos le_rfl (by norm_num) _).le
  have hCj : 0 < C * s j := mul_pos hC0 hsj
  have hCk : 0 < C * s k := mul_pos hC0 hsk
  have hα := le_abs_self α
  -- the penalty bounds `w`
  have hw2 : ‖w‖ ^ 2 ≤ 2 * |α| := by nlinarith [mul_nonneg hCj.le hpj]
  have hw : ‖w‖ ≤ 2 * |α| + 1 := by nlinarith [sq_nonneg (‖w‖ - 1)]
  -- the two classes bound `b`
  have hbj : -(⟪x j, w⟫_ℝ + b) ≤ |α| / (C * s j) := by
    rw [le_div_iff₀ hCj]
    nlinarith [sq_nonneg ‖w‖]
  have hbk : ⟪x k, w⟫_ℝ + b ≤ |α| / (C * s k) := by
    rw [le_div_iff₀ hCk]
    nlinarith [sq_nonneg ‖w‖]
  have hij := abs_real_inner_le_norm (x j) w
  have hik := abs_real_inner_le_norm (x k) w
  have hb : |b| ≤ |α| / (C * s j) + |α| / (C * s k) + (‖x j‖ + ‖x k‖) * (2 * |α| + 1) := by
    have e1 : ‖x j‖ * ‖w‖ ≤ ‖x j‖ * (2 * |α| + 1) := by gcongr
    have e2 : ‖x k‖ * ‖w‖ ≤ ‖x k‖ * (2 * |α| + 1) := by gcongr
    have := div_nonneg (abs_nonneg α) hCj.le
    have := div_nonneg (abs_nonneg α) hCk.le
    rw [abs_le]
    constructor <;> nlinarith [neg_abs_le ⟪x j, w⟫_ℝ, le_abs_self ⟪x k, w⟫_ℝ,
      neg_abs_le ⟪x k, w⟫_ℝ, le_abs_self ⟪x j, w⟫_ℝ]
  have hz2 : ‖z‖ ^ 2 ≤ (‖w‖ + |b|) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
    show ‖z.fst‖ ^ 2 + |z.snd| ^ 2 ≤ (‖z.fst‖ + |z.snd|) ^ 2
    nlinarith [norm_nonneg z.fst, abs_nonneg z.snd]
  have hz : ‖z‖ ≤ ‖w‖ + |b| := by
    have := abs_le_of_sq_le_sq hz2 (by positivity)
    rwa [abs_of_nonneg (norm_nonneg z)] at this
  linarith

omit hC in
/-- **Coercivity** when both classes have positive weight: under the hypotheses of
`ConvexAnalysis.isBounded_setOf_logisticObjective_intercept_le`, `f z → ∞` as `‖z‖ → ∞`. -/
theorem tendsto_logisticObjective_intercept_cobounded (hC0 : 0 < C)
    (hy : ∀ i, y i = 0 ∨ y i = 1) (h1 : ∃ j, y j = 1 ∧ 0 < s j) (h0 : ∃ k, y k = 0 ∧ 0 < s k) :
    Tendsto (logisticObjective C s y (interceptFeature ∘ x) interceptPenalty)
      (Bornology.cobounded _) atTop := by
  refine tendsto_atTop.2 fun r ↦ ?_
  have hb := isBounded_setOf_logisticObjective_intercept_le x hs hC0 hy h1 h0 r
  filter_upwards [Bornology.isBounded_def.1 hb] with z hz
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hz
  exact hz.le

omit hC in
/-- **No minimiser if one class is missing**: if `C > 0`, `∑ᵢ sᵢ > 0` and all samples of
positive weight carry the same label `c ∈ {0, 1}`, then the objective has no minimiser: it is
positive, and its infimum `0` is approached as `b → ±∞` with `w = 0`. -/
theorem not_exists_isMinOn_logisticObjective_intercept (hC0 : 0 < C) (hsum : 0 < ∑ i, s i)
    {c : ℝ} (hc : c = 0 ∨ c = 1) (hy : ∀ i, 0 < s i → y i = c) :
    ¬ ∃ z, IsMinOn (logisticObjective C s y (interceptFeature ∘ x) interceptPenalty) univ z := by
  rintro ⟨z, hz⟩
  have hc01 : 0 ≤ c ∧ c ≤ 1 := by rcases hc with rfl | rfl <;> norm_num
  -- only the label `c` matters
  have hsy : ∀ i (η : ℝ), s i * logisticLoss (y i) η = s i * logisticLoss c η := fun i η ↦ by
    rcases (hs i).lt_or_eq with h | h
    · rw [hy i h]
    · rw [← h, zero_mul, zero_mul]
  have hf : ∀ v : WithLp 2 (E × ℝ),
      logisticObjective C s y (interceptFeature ∘ x) interceptPenalty v =
        C * ∑ i, s i * logisticLoss c (⟪x i, v.fst⟫_ℝ + v.snd) + ‖v.fst‖ ^ 2 / 2 := fun v ↦ by
    rw [logisticObjective_intercept]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ hsy i _
  -- the objective is positive
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (show ∑ i, (0 : ℝ) < ∑ i, s i by simpa using hsum)
  have hpos : 0 < logisticObjective C s y (interceptFeature ∘ x) interceptPenalty z := by
    rw [hf]
    have : 0 < ∑ i, s i * logisticLoss c (⟪x i, z.fst⟫_ℝ + z.snd) :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hs i) (logisticLoss_pos hc01.1 hc01.2 _).le)
        ⟨j, Finset.mem_univ j, mul_pos hj (logisticLoss_pos hc01.1 hc01.2 _)⟩
    have := sq_nonneg ‖z.fst‖
    positivity
  -- along `w = 0`, `b = -(1 - 2 c) T`, the objective is at most `C ∑ sᵢ e^{-T}`
  set S := C * ∑ i, s i
  have hS : 0 < S := mul_pos hC0 hsum
  set T := S / logisticObjective C s y (interceptFeature ∘ x) interceptPenalty z
  have hT : 0 < T := div_pos hS hpos
  have hval := isMinOn_univ_iff.1 hz (WithLp.toLp 2 (0, -(1 - 2 * c) * T))
  rw [hf (WithLp.toLp 2 (0, -(1 - 2 * c) * T))] at hval
  simp only [WithLp.toLp_fst, inner_zero_right, WithLp.toLp_snd, zero_add, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at hval
  have hsq : (1 - 2 * c) * (-(1 - 2 * c) * T) = -T := by
    rcases hc with rfl | rfl <;> ring
  have hle : C * ∑ i, s i * logisticLoss c (-(1 - 2 * c) * T) ≤ S * exp (-T) := by
    have h1 : ∑ i, s i * logisticLoss c (-(1 - 2 * c) * T) ≤ ∑ i, s i * exp (-T) :=
      Finset.sum_le_sum fun i _ ↦ by
        have := logisticLoss_le_exp hc (-(1 - 2 * c) * T)
        rw [hsq] at this
        exact mul_le_mul_of_nonneg_left this (hs i)
    calc C * ∑ i, s i * logisticLoss c (-(1 - 2 * c) * T) ≤ C * ∑ i, s i * exp (-T) :=
          mul_le_mul_of_nonneg_left h1 hC0.le
      _ = S * exp (-T) := by rw [← Finset.sum_mul, ← mul_assoc]
  -- `S e^{-T} < S / T = f z`
  have hexp : S * exp (-T) < logisticObjective C s y (interceptFeature ∘ x) interceptPenalty z := by
    have h1 : T + 1 ≤ exp T := add_one_le_exp T
    have h2 : exp (-T) * exp T = 1 := by rw [← exp_add]; simp
    have h3 : S * exp (-T) * T < S := by
      have : S * exp (-T) * (T + 1) ≤ S := by
        calc S * exp (-T) * (T + 1) ≤ S * exp (-T) * exp T := by gcongr
          _ = S := by rw [mul_assoc, h2, mul_one]
      nlinarith [exp_pos (-T)]
    have e : logisticObjective C s y (interceptFeature ∘ x) interceptPenalty z = S / T := by
      simp only [T]
      field_simp
    rw [e, lt_div_iff₀ hT]
    exact h3
  linarith

omit hC in
/-- **Existence of a minimiser** when both classes have positive weight (for `C > 0` and labels
in `{0, 1}`), in any real Hilbert space `E`, from the bounded sublevel sets
(`ConvexAnalysis.ConvexFun.exists_isMinOn_of_isBounded_setOf_le`, [BC, Theorem 11.10][BC]). -/
theorem exists_isMinOn_logisticObjective_intercept [CompleteSpace E] (hC0 : 0 < C)
    (hy : ∀ i, y i = 0 ∨ y i = 1) (h1 : ∃ j, y j = 1 ∧ 0 < s j) (h0 : ∃ k, y k = 0 ∧ 0 < s k) :
    ∃ z, IsMinOn (logisticObjective C s y (interceptFeature ∘ x) interceptPenalty) univ z := by
  set f := logisticObjective C s y (interceptFeature ∘ x) interceptPenalty
  have hconv : ConvexOn ℝ univ f := convexOn_logisticObjective hC0.le hs
    (fun v ↦ by rw [inner_interceptPenalty_self]; positivity) interceptPenalty_isSymmetric
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun z ↦
    (hasGradientAt_logisticObjective interceptPenalty_isSymmetric z).hasFDerivAt.continuousAt
  have hne : {z | ((f z : ℝ) : EReal) ≤ ((f 0 : ℝ) : EReal)}.Nonempty :=
    ⟨0, show ((f 0 : ℝ) : EReal) ≤ ((f 0 : ℝ) : EReal) from le_rfl⟩
  have hb : Bornology.IsBounded {z | ((f z : ℝ) : EReal) ≤ ((f 0 : ℝ) : EReal)} := by
    simpa only [EReal.coe_le_coe_iff] using
      isBounded_setOf_logisticObjective_intercept_le x hs hC0 hy h1 h0 (f 0)
  obtain ⟨z, hz⟩ := ConvexFun.exists_isMinOn_of_isBounded_setOf_le (f := fun z ↦ (f z : EReal))
    (convexFun_coe_iff.2 hconv) (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
    hne hb
  exact ⟨z, isMinOn_univ_iff.2 fun v ↦ by exact_mod_cast isMinOn_univ_iff.1 hz v⟩

omit hC in
/-- **Existence and uniqueness of the minimiser** when both classes have positive weight. -/
theorem existsUnique_isMinOn_logisticObjective_intercept [CompleteSpace E] (hC0 : 0 < C)
    (hy : ∀ i, y i = 0 ∨ y i = 1) (h1 : ∃ j, y j = 1 ∧ 0 < s j) (h0 : ∃ k, y k = 0 ∧ 0 < s k) :
    ∃! z, IsMinOn (logisticObjective C s y (interceptFeature ∘ x) interceptPenalty) univ z := by
  obtain ⟨z, hz⟩ := exists_isMinOn_logisticObjective_intercept x hs hC0 hy h1 h0
  obtain ⟨j, -, hj⟩ := h1
  have hsum : 0 < ∑ i, s i :=
    Finset.sum_pos' (fun i _ ↦ hs i) ⟨j, Finset.mem_univ j, hj⟩
  exact ⟨z, hz, fun v hv ↦ (strictConvexOn_logisticObjective_intercept x hs hC0 hsum
    (y := y)).eq_of_isMinOn hv hz (mem_univ v) (mem_univ z)⟩

omit hC in
/-- **When the objective has a minimiser**: for `C > 0`, weights `s ≥ 0` and labels in `{0, 1}`,
a minimiser exists iff both classes have positive weight or all weights vanish (then
`f = ‖w‖² / 2`, minimised by every `(0, b)`). -/
theorem exists_isMinOn_logisticObjective_intercept_iff [CompleteSpace E] (hC0 : 0 < C)
    (hy : ∀ i, y i = 0 ∨ y i = 1) :
    (∃ z, IsMinOn (logisticObjective C s y (interceptFeature ∘ x) interceptPenalty) univ z) ↔
      ((∃ j, y j = 1 ∧ 0 < s j) ∧ (∃ k, y k = 0 ∧ 0 < s k)) ∨ ∑ i, s i = 0 := by
  constructor
  · intro hex
    by_contra hne
    push Not at hne
    obtain ⟨hboth, hsum⟩ := hne
    have hsum' : 0 < ∑ i, s i := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hs i) (Ne.symm hsum)
    by_cases h1 : ∃ j, y j = 1 ∧ 0 < s j
    · -- no sample of class `0` has positive weight
      have hy1 : ∀ i, 0 < s i → y i = 1 := fun i hi ↦ by
        rcases hy i with h | h
        · exact absurd hi (not_lt.2 (hboth h1 i h))
        · exact h
      exact not_exists_isMinOn_logisticObjective_intercept x hs hC0 hsum' (Or.inr rfl) hy1 hex
    · push Not at h1
      have hy0 : ∀ i, 0 < s i → y i = 0 := fun i hi ↦ by
        rcases hy i with h | h
        · exact h
        · exact absurd hi (not_lt.2 (h1 i h))
      exact not_exists_isMinOn_logisticObjective_intercept x hs hC0 hsum' (Or.inl rfl) hy0 hex
  · rintro (⟨h1, h0⟩ | hsum)
    · exact exists_isMinOn_logisticObjective_intercept x hs hC0 hy h1 h0
    · have h0 : ∀ i, s i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) ↦ hs i).1 hsum i
          (Finset.mem_univ i)
      refine ⟨0, isMinOn_univ_iff.2 fun v ↦ ?_⟩
      rw [logisticObjective_intercept, logisticObjective_intercept]
      simp [h0]
      positivity

omit hC in
/-- **When the minimiser is unique**: for `C > 0`, weights `s ≥ 0` and labels in `{0, 1}`, the
objective has a unique minimiser iff both classes have positive weight. If all weights vanish,
every `(0, b)` is a minimiser. -/
theorem existsUnique_isMinOn_logisticObjective_intercept_iff [CompleteSpace E] (hC0 : 0 < C)
    (hy : ∀ i, y i = 0 ∨ y i = 1) :
    (∃! z, IsMinOn (logisticObjective C s y (interceptFeature ∘ x) interceptPenalty) univ z) ↔
      (∃ j, y j = 1 ∧ 0 < s j) ∧ (∃ k, y k = 0 ∧ 0 < s k) := by
  refine ⟨fun h ↦ ?_, fun h ↦
    existsUnique_isMinOn_logisticObjective_intercept x hs hC0 hy h.1 h.2⟩
  rcases (exists_isMinOn_logisticObjective_intercept_iff x hs hC0 hy).1 h.exists with h' | hsum
  · exact h'
  exfalso
  have h0 : ∀ i, s i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) ↦ hs i).1 hsum i
      (Finset.mem_univ i)
  have hmin : ∀ b : ℝ, IsMinOn (logisticObjective C s y (interceptFeature ∘ x) interceptPenalty)
      univ (WithLp.toLp 2 ((0 : E), b)) := fun b ↦ isMinOn_univ_iff.2 fun v ↦ by
    rw [logisticObjective_intercept, logisticObjective_intercept]
    simp [h0]
    positivity
  have h01 := congrArg WithLp.snd (h.unique (hmin 0) (hmin 1))
  simp at h01

end Intercept

/-! ### The mean form of the objective -/

section MeanForm

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {C : ℝ} {s y : ι → ℝ} {a : ι → F} {Q : F →L[ℝ] F}

/-- **The mean form of the objective**: dividing by `C ∑ᵢ sᵢ` turns the objective into the
weighted mean loss plus `λ / 2 ⟪Q z, z⟫` with `λ = 1 / (C ∑ᵢ sᵢ)`, the form in which
scikit-learn states its objective. The two forms have the same minimisers. -/
theorem logisticObjective_div_eq (hC : C ≠ 0) (hsum : ∑ i, s i ≠ 0) (z : F) :
    (C * ∑ i, s i)⁻¹ * logisticObjective C s y a Q z =
      (∑ i, s i * logisticLoss (y i) ⟪a i, z⟫_ℝ) / (∑ i, s i) +
        1 / (C * ∑ i, s i) / 2 * ⟪Q z, z⟫_ℝ := by
  unfold logisticObjective
  field_simp

/-- The gradient of the mean form `c⁻¹ f` is `c⁻¹ ∇f`. -/
theorem hasGradientAt_inv_mul_logisticObjective [CompleteSpace F]
    (hQ : (Q : F →ₗ[ℝ] F).IsSymmetric) (c : ℝ) (z : F) :
    HasGradientAt (fun z ↦ c⁻¹ * logisticObjective C s y a Q z)
      (c⁻¹ • logisticGradient C s y a Q z) z := by
  have h := hasGradientAt_iff_hasFDerivAt.1
    (hasGradientAt_logisticObjective (C := C) (s := s) (y := y) (a := a) hQ z)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h.const_mul c⁻¹ using 1
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

/-- **Translation of the stopping tolerance**: the gradient of the sum form is `C ∑ᵢ sᵢ` times
the gradient of the mean form, `‖∇f z‖ = C ∑ᵢ sᵢ ‖∇f̄ z‖` with `f̄ = (C ∑ᵢ sᵢ)⁻¹ f`
(`ConvexAnalysis.hasGradientAt_inv_mul_logisticObjective`). A tolerance `‖∇f̄ z‖ ≤ τ` thus
gives `‖∇f z‖ ≤ C ∑ᵢ sᵢ τ`, and with the error bounds
(`ConvexAnalysis.norm_sub_le_of_hessian`, `ConvexAnalysis.norm_sub_le_two_mul_of_logisticGradient`)
a bound on the distance to the minimiser. -/
theorem norm_logisticGradient_eq_mul (hC : 0 < C) (hsum : 0 < ∑ i, s i) (z : F) :
    ‖logisticGradient C s y a Q z‖ =
      C * (∑ i, s i) * ‖(C * ∑ i, s i)⁻¹ • logisticGradient C s y a Q z‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

end MeanForm

/-! ### Newton's method for logistic regression -/

section Newton

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {C : ℝ} {s y : ι → ℝ} {a : ι → F} {Q : F →L[ℝ] F}

/-- **Local quadratic convergence of Newton's method** for logistic regression
([NW, Theorem 3.5][NW], `ConvexAnalysis.norm_newtonSeq_succ_sub_le_mul_sq`): let `∇f z⋆ = 0`
and `μ ‖v‖² ≤ ⟪H z⋆ v, v⟫` with `μ > 0`, and let `L = C √3 / 18 ∑ᵢ sᵢ ‖aᵢ‖³` be the Lipschitz
constant of the Hessian (`ConvexAnalysis.norm_logisticHessian_sub_le`). From every `z₀` with
`‖z₀ - z⋆‖ ≤ ρ`, `L ρ ≤ μ / 2`, Newton's iterates satisfy
`‖z (k + 1) - z⋆‖ ≤ L / μ ‖z k - z⋆‖²` (and converge to `z⋆`,
`ConvexAnalysis.tendsto_newtonSeq_of_mul_le_half`). -/
theorem norm_newtonSeq_logistic_succ_sub_le (hC : 0 ≤ C) (hs : ∀ i, 0 ≤ s i) {zs z₀ : F}
    {μ ρ : ℝ} (hzs : logisticGradient C s y a Q zs = 0) (hμ0 : 0 < μ)
    (hμ : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪logisticHessian C s a Q zs v, v⟫_ℝ)
    (hρ : C * (√3 / 18) * (∑ i, s i * ‖a i‖ ^ 3) * ρ ≤ μ / 2) (hz₀ : z₀ ∈ closedBall zs ρ)
    (k : ℕ) :
    ‖newtonSeq (logisticGradient C s y a Q) (logisticHessian C s a Q) z₀ (k + 1) - zs‖ ≤
      C * (√3 / 18) * (∑ i, s i * ‖a i‖ ^ 3) / μ *
        ‖newtonSeq (logisticGradient C s y a Q) (logisticHessian C s a Q) z₀ k - zs‖ ^ 2 := by
  have hL0 : 0 ≤ C * (√3 / 18) * (∑ i, s i * ‖a i‖ ^ 3) := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hs i)
      (pow_nonneg (norm_nonneg (a i)) 3)
    positivity
  have h := norm_newtonSeq_succ_sub_le_mul_sq (β := μ⁻¹) hzs
    (isInvertible_of_mul_norm_sq_le_inner hμ0 hμ) (norm_inverse_le_of_mul_norm_sq_le_inner hμ0 hμ)
    hL0 (fun z _ ↦ (hasFDerivAt_logisticGradient z).hasFDerivWithinAt)
    (fun z _ z' _ ↦ norm_logisticHessian_sub_le hC hs z z')
    (by rw [mul_assoc, inv_mul_le_iff₀ hμ0]; linarith) hz₀ k
  calc _ ≤ _ := h
    _ = _ := by rw [inv_mul_eq_div]

end Newton

section DampedNewtonIntercept

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (x : ι → E) {C : ℝ} {s y : ι → ℝ}

/-- On a ball `‖z‖ ≤ ρ`, the Hessian with an intercept is bounded below by an explicit
`m > 0` if `C > 0` and `∑ᵢ sᵢ > 0`: the curvature is at least `e^{-R ρ} / 4` with
`R = ∑ᵢ ‖(xᵢ, 1)‖` (`ConvexAnalysis.exp_neg_abs_div_le_logisticCurv`), and
`ConvexAnalysis.min_mul_norm_sq_le_inner_logisticHessian_intercept` applies. -/
theorem exists_pos_forall_le_inner_logisticHessian_intercept (hC0 : 0 < C)
    (hs : ∀ i, 0 ≤ s i) (hsum : 0 < ∑ i, s i) (ρ : ℝ) :
    ∃ m > 0, ∀ z ∈ closedBall (0 : WithLp 2 (E × ℝ)) ρ, ∀ v,
      m * ‖v‖ ^ 2 ≤ ⟪logisticHessian C s (interceptFeature ∘ x) interceptPenalty z v, v⟫_ℝ := by
  set R := ∑ i, ‖interceptFeature (x i)‖
  set δ := exp (-(R * |ρ|)) / 4
  have hδ : 0 < δ := by positivity
  set D₀ := C * ((∑ i, s i) * δ)
  set K₀ := C * (∑ i, s i * ‖x i‖ ^ 2) / 4
  have hD₀ : 0 < D₀ := by positivity
  have hK₀ : 0 ≤ K₀ := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hs i) (sq_nonneg ‖x i‖)
    positivity
  refine ⟨min (1 / 2) (D₀ / (2 * (K₀ + 1))), lt_min (by norm_num) (by positivity),
    fun z hz v ↦ ?_⟩
  refine le_trans ?_ (min_mul_norm_sq_le_inner_logisticHessian_intercept x hC0.le hs z v)
  refine mul_le_mul_of_nonneg_right (min_le_min le_rfl ?_) (sq_nonneg _)
  rw [mem_closedBall_zero_iff] at hz
  set d : ι → ℝ := fun i ↦ logisticCurv (⟪x i, z.fst⟫_ℝ + z.snd)
  have hdδ : ∀ i, δ ≤ d i := fun i ↦ by
    have h1 := exp_neg_abs_div_le_logisticCurv (⟪x i, z.fst⟫_ℝ + z.snd)
    have h2 : |⟪x i, z.fst⟫_ℝ + z.snd| ≤ R * |ρ| := by
      rw [← inner_interceptFeature]
      calc |⟪interceptFeature (x i), z⟫_ℝ| ≤ ‖interceptFeature (x i)‖ * ‖z‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ R * |ρ| := mul_le_mul
            (Finset.single_le_sum (f := fun i ↦ ‖interceptFeature (x i)‖)
              (fun i _ ↦ norm_nonneg _) (Finset.mem_univ i))
            (hz.trans (le_abs_self ρ)) (norm_nonneg _)
            (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
    calc δ ≤ exp (-|⟪x i, z.fst⟫_ℝ + z.snd|) / 4 := by
          show exp (-(R * |ρ|)) / 4 ≤ _
          gcongr
      _ ≤ d i := h1
  have hD : D₀ ≤ C * ∑ i, s i * d i := by
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hdδ i) (hs i)
  have hK : C * ∑ i, s i * d i * ‖x i‖ ^ 2 ≤ K₀ := by
    show _ ≤ C * (∑ i, s i * ‖x i‖ ^ 2) / 4
    rw [mul_div_assoc, Finset.sum_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hC0.le
    have := logisticCurv_le (⟪x i, z.fst⟫_ℝ + z.snd)
    have := hs i
    have := sq_nonneg ‖x i‖
    calc s i * d i * ‖x i‖ ^ 2 ≤ s i * (1 / 4) * ‖x i‖ ^ 2 := by gcongr
      _ = s i * ‖x i‖ ^ 2 / 4 := by ring
  have hK' : 0 ≤ C * ∑ i, s i * d i * ‖x i‖ ^ 2 := mul_nonneg hC0.le
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hs i) (logisticCurv_pos _).le)
      (sq_nonneg _))
  calc D₀ / (2 * (K₀ + 1)) ≤ (C * ∑ i, s i * d i) / (2 * (K₀ + 1)) := by gcongr
    _ ≤ (C * ∑ i, s i * d i) / (2 * (C * ∑ i, s i * d i * ‖x i‖ ^ 2 + 1)) := by
        gcongr
        exact hD₀.le.trans hD

/-- **Existence of damped Newton runs** for logistic regression with an intercept: the Hessian
is invertible everywhere if `C > 0` and `∑ᵢ sᵢ > 0`
(`ConvexAnalysis.exists_pos_forall_le_inner_logisticHessian_intercept`), so the iterates
`ConvexAnalysis.dampedNewtonSeq` form a run (`ConvexAnalysis.isDampedNewtonRun_dampedNewtonSeq`). -/
theorem isInvertible_logisticHessian_intercept [CompleteSpace E] (hC0 : 0 < C)
    (hs : ∀ i, 0 ≤ s i) (hsum : 0 < ∑ i, s i) (z : WithLp 2 (E × ℝ)) :
    (logisticHessian C s (interceptFeature ∘ x) interceptPenalty z).IsInvertible := by
  obtain ⟨m, hm0, hm⟩ := exists_pos_forall_le_inner_logisticHessian_intercept x hC0 hs hsum ‖z‖
  exact isInvertible_of_mul_norm_sq_le_inner hm0 (hm z (mem_closedBall_zero_iff.2 le_rfl))

/-- **Damped Newton for logistic regression converges quadratically** ([BV, Section 9.5.3][BV]
with `ConvexAnalysis.IsDampedNewtonRun.exists_quadratic`): for `C > 0`, labels in `{0, 1}` and
both classes of positive weight, every run of Newton's method with backtracking (`0 < α < 1/2`,
`0 < β < 1`; scikit-learn's Armijo parameters are `α = 2⁻¹¹`, `β = 1/2`) has a damped phase of
`k₀ ≤ (f (z 0) - p⋆) / γ` steps, after which it takes unit steps and converges quadratically:
`f (z (k₀ + j)) - p⋆ ≤ c (1/2)^(2^(j + 1))`. Here `γ = α β m η² / M²` and `c = 2 m³ / L²` with
`M = C / 4 ∑ᵢ sᵢ ‖(xᵢ, 1)‖² + ‖Q‖` (`ConvexAnalysis.norm_logisticGradient_sub_le`),
`L = C √3 / 18 ∑ᵢ sᵢ ‖(xᵢ, 1)‖³` (`ConvexAnalysis.norm_logisticHessian_sub_le`),
`η = min 1 (3 (1 - 2 α)) m² / L`, and `m > 0` the lower Hessian bound on a ball containing the
bounded initial sublevel set (`ConvexAnalysis.isBounded_setOf_logisticObjective_intercept_le`,
`ConvexAnalysis.exists_pos_forall_le_inner_logisticHessian_intercept`), whose radius is not
explicit. -/
theorem IsDampedNewtonRun.exists_quadratic_logistic_intercept [CompleteSpace E] (hC0 : 0 < C)
    (hs : ∀ i, 0 ≤ s i) (hy : ∀ i, y i = 0 ∨ y i = 1) (h1 : ∃ j, y j = 1 ∧ 0 < s j)
    (h0 : ∃ k, y k = 0 ∧ 0 < s k) {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) (hβ0 : 0 < β)
    (hβ1 : β < 1) {z p : ℕ → WithLp 2 (E × ℝ)} {t : ℕ → ℝ}
    (hrun : IsDampedNewtonRun (logisticObjective C s y (interceptFeature ∘ x) interceptPenalty)
      (logisticGradient C s y (interceptFeature ∘ x) interceptPenalty)
      (logisticHessian C s (interceptFeature ∘ x) interceptPenalty) α β z p t) :
    ∃ k₀ : ℕ, ∃ γ > 0, ∃ c > 0,
      k₀ * γ ≤ logisticObjective C s y (interceptFeature ∘ x) interceptPenalty (z 0) -
        ⨅ v, logisticObjective C s y (interceptFeature ∘ x) interceptPenalty v ∧
      ∀ j, t (k₀ + j) = 1 ∧
        logisticObjective C s y (interceptFeature ∘ x) interceptPenalty (z (k₀ + j)) -
          ⨅ v, logisticObjective C s y (interceptFeature ∘ x) interceptPenalty v ≤
            c * (1 / 2) ^ (2 ^ (j + 1)) := by
  set f := logisticObjective C s y (interceptFeature ∘ x) interceptPenalty
  obtain ⟨j₁, hyj, hsj⟩ := h1
  have hsum : 0 < ∑ i, s i := Finset.sum_pos' (fun i _ ↦ hs i) ⟨j₁, Finset.mem_univ j₁, hsj⟩
  obtain ⟨ρ, hρ⟩ := isBounded_iff_forall_norm_le.1
    (isBounded_setOf_logisticObjective_intercept_le x hs hC0 hy ⟨j₁, hyj, hsj⟩ h0
      (f (z 0)))
  obtain ⟨m, hm0, hm⟩ := exists_pos_forall_le_inner_logisticHessian_intercept x hC0 hs hsum ρ
  have hnorm : ∀ i, 0 < ‖interceptFeature (x i)‖ := fun i ↦
    lt_of_lt_of_le one_pos (one_le_norm_interceptFeature _)
  set L := C * (√3 / 18) * (∑ i, s i * ‖interceptFeature (x i)‖ ^ 3)
  have hL0 : 0 < L := by
    have : 0 < ∑ i, s i * ‖interceptFeature (x i)‖ ^ 3 :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hs i) (pow_nonneg (norm_nonneg _) 3))
        ⟨j₁, Finset.mem_univ j₁, mul_pos hsj (pow_pos (hnorm j₁) 3)⟩
    positivity
  set M := C / 4 * ∑ i, s i * ‖(interceptFeature ∘ x) i‖ ^ 2 +
    ‖(interceptPenalty : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ))‖
  have hM0 : 0 < M := by
    have : 0 < ∑ i, s i * ‖(interceptFeature ∘ x) i‖ ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hs i) (sq_nonneg _))
        ⟨j₁, Finset.mem_univ j₁, mul_pos hsj (pow_pos (hnorm j₁) 2)⟩
    positivity
  have hmin : 0 < min 1 (3 * (1 - 2 * α)) := lt_min one_pos (by linarith)
  obtain ⟨k₀, hk₀, hq⟩ := hrun.exists_quadratic hα0 hα hβ0 hβ1
    (fun v ↦ hasGradientAt_logisticObjective interceptPenalty_isSymmetric v)
    (fun v ↦ hasFDerivAt_logisticGradient v)
    (fun v w ↦ norm_logisticGradient_sub_le hC0.le hs v w) hL0
    (fun v w ↦ norm_logisticHessian_sub_le hC0.le hs v w) (convex_closedBall 0 ρ)
    (fun v hv ↦ mem_closedBall_zero_iff.2 (hρ v hv)) hm0 hm
    (η := min 1 (3 * (1 - 2 * α)) * m ^ 2 / L) (by positivity)
    (le_of_eq (by field_simp))
  exact ⟨k₀, _, by positivity, 2 * m ^ 3 / L ^ 2, by positivity, hk₀,
    fun j ↦ ⟨(hq j).1, (hq j).2.2⟩⟩

/-- **The mean form**: scikit-learn runs damped Newton on `f̄ = (C ∑ᵢ sᵢ)⁻¹ f` with the gradient
and the Hessian of `f̄`. These runs are the runs for `f`
(`ConvexAnalysis.isDampedNewtonRun_const_mul_iff`), so they eventually take unit steps, and
`f̄ (z (k₀ + j)) - inf f̄ ≤ c (1/2)^(2^(j + 1))`
(`ConvexAnalysis.IsDampedNewtonRun.exists_quadratic_logistic_intercept`, with `c` divided by
`C ∑ᵢ sᵢ`). -/
theorem IsDampedNewtonRun.exists_quadratic_logistic_intercept_mean [CompleteSpace E]
    (hC0 : 0 < C) (hs : ∀ i, 0 ≤ s i) (hy : ∀ i, y i = 0 ∨ y i = 1)
    (h1 : ∃ j, y j = 1 ∧ 0 < s j) (h0 : ∃ k, y k = 0 ∧ 0 < s k) {α β : ℝ} (hα0 : 0 < α)
    (hα : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) {z p : ℕ → WithLp 2 (E × ℝ)} {t : ℕ → ℝ}
    (hrun : IsDampedNewtonRun
      (fun v ↦ (C * ∑ i, s i)⁻¹ *
        logisticObjective C s y (interceptFeature ∘ x) interceptPenalty v)
      (fun v ↦ (C * ∑ i, s i)⁻¹ •
        logisticGradient C s y (interceptFeature ∘ x) interceptPenalty v)
      (fun v ↦ (C * ∑ i, s i)⁻¹ •
        logisticHessian C s (interceptFeature ∘ x) interceptPenalty v) α β z p t) :
    ∃ k₀ : ℕ, ∃ c > 0, ∀ j, t (k₀ + j) = 1 ∧
      (C * ∑ i, s i)⁻¹ *
          logisticObjective C s y (interceptFeature ∘ x) interceptPenalty (z (k₀ + j)) -
        ⨅ v, (C * ∑ i, s i)⁻¹ *
          logisticObjective C s y (interceptFeature ∘ x) interceptPenalty v ≤
            c * (1 / 2) ^ (2 ^ (j + 1)) := by
  obtain ⟨j, hyj, hj⟩ := h1
  have hsum : 0 < ∑ i, s i := Finset.sum_pos' (fun i _ ↦ hs i) ⟨j, Finset.mem_univ j, hj⟩
  have hr : 0 < (C * ∑ i, s i)⁻¹ := by positivity
  obtain ⟨k₀, -, -, c, hc, -, hq⟩ := IsDampedNewtonRun.exists_quadratic_logistic_intercept x hC0
    hs hy ⟨j, hyj, hj⟩ h0 hα0 hα hβ0 hβ1 ((isDampedNewtonRun_const_mul_iff hr).1 hrun)
  refine ⟨k₀, (C * ∑ i, s i)⁻¹ * c, by positivity, fun i ↦ ⟨(hq i).1, ?_⟩⟩
  rw [← Real.mul_iInf_of_nonneg hr.le, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i).2 hr.le

end DampedNewtonIntercept

end ConvexAnalysis
