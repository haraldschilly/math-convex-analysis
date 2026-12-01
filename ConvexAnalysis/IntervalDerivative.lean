/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.RadiiPolynomial
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Interval differentiation of arithmetic expressions

The mean value form, the interval Newton method and the Krawczyk test need enclosures of
derivatives or slopes. This file computes them automatically for arithmetic expressions
(`ConvexAnalysis.ArithExpr`): the symbolic partial derivative `ArithExpr.pderiv i e` is again an
arithmetic expression, so its natural interval extension, or any evaluation of it with outward
rounding, encloses the partial derivative of `e` on a box by the fundamental theorem of interval
arithmetic. With these derivative enclosures the mean value form encloses the range, interval
branch and bound with the mean value form converges, and the interval matrix of the computed
partial derivatives of a system encloses its slopes. So the interval Krawczyk test needs no
hypothesis besides the computed inclusion; the interval Newton test needs in addition that every
matrix of the interval matrix is invertible, and its operator is the exact Newton set, not a
computed hull. The Hansen–Sengupta test (`ConvexAnalysis.HansenSengupta`) computes an enclosure of
the Newton set and needs no regularity hypothesis.

## Main definitions

* `ConvexAnalysis.ArithExpr.pderiv i e`: the **symbolic partial derivative** of `e` with respect
  to the variable `x i` (sum, product, chain and power rules, `exp' = exp`, `log' = x⁻¹`,
  `√' = (2 √x)⁻¹`, `(x⁻¹)' = -(x⁻¹)²`), without simplification.
* `ConvexAnalysis.ArithExpr.IsSmoothAt x e`: no inverse, logarithm or square root in `e` has the
  argument `0` at `x`, a syntactic condition sufficient for smoothness.
* `ConvexAnalysis.ArithExpr.intervalGradient e X`: the natural interval extensions of the partial
  derivatives on the box `X`, used as derivative enclosures in branch and bound.

## Main statements

* `ConvexAnalysis.ArithExpr.hasFDerivAt_eval`: **correctness of the symbolic derivative**: where
  `e` is smooth, its real value is differentiable with the partial derivatives
  `ArithExpr.pderiv i e` (`ConvexAnalysis.ArithExpr.fderiv_eval_apply_single`,
  `ConvexAnalysis.ArithExpr.hasDerivAt_eval_update`); it is even smooth
  (`ConvexAnalysis.ArithExpr.contDiffAt_eval`).
* `ConvexAnalysis.ArithExpr.isSmoothAt_of_intervalEval_pderiv_eq_some`: if the natural interval
  extension of a partial derivative is defined on a box, then `e` is smooth on the box.
* `ConvexAnalysis.ArithExpr.fderiv_eval_apply_single_mem`,
  `ConvexAnalysis.ArithExpr.IsRoundedEval.fderiv_eval_apply_single_mem`: **derivative
  enclosures**: the natural interval extension of `ArithExpr.pderiv i e` on `X`, and every
  rounded evaluation of it, contains the partial derivative of `e` at every point of `X`.
* `ConvexAnalysis.ArithExpr.exists_length_intervalEval_pderiv_le`: the derivative enclosures
  **converge linearly** on the subboxes of a box on which they are defined, with no further
  condition on square roots (`ConvexAnalysis.ArithExpr.sqrtArgPos_of_intervalEval_pderiv_eq_some`).
* `ConvexAnalysis.ArithExpr.mem_meanValueForm_pderiv`: the **mean value form** with computed
  derivative enclosures encloses the range;
  `ConvexAnalysis.ArithExpr.exists_meanValueForm_pderiv_approx`: it approximates the range
  **quadratically**; `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_meanValue_pderiv`:
  **interval branch and bound** with it converges.
* `ConvexAnalysis.isSlopeEnclosure_of_isRoundedEval_pderiv`: the interval matrix of computed
  partial derivatives of a system `F : ι → ArithExpr ι` **encloses the slopes** on the box;
  `ConvexAnalysis.existsUnique_eq_zero_of_intervalKrawczyk_pderiv`: the **interval Krawczyk
  test** with automatically computed slopes and an enclosure of `F(x₀)`, whose hypotheses
  besides `x₀ ∈ X` are computed inclusions;
  `ConvexAnalysis.existsUnique_eq_zero_of_intervalNewton_subset_pderiv`: the **interval Newton
  test** with these slopes, which also assumes that every matrix of the interval matrix is
  invertible and that the exact Newton set lies in the box.

## Implementation notes

* Symbolic differentiation or automatic differentiation. Forward-mode automatic differentiation
  in interval arithmetic ([Rall1981]; the recursive differentiation of
  [Neumaier, Section 2.2][Neumaier1990]; for Taylor coefficients,
  [Moore–Kearfott–Cloud, Section 9.3][MooreKearfottCloud2009]) evaluates pairs (value,
  derivative) of intervals. The natural interval extension of `ArithExpr.pderiv i e` computes the
  same intervals as forward mode with the same differentiation rules, since its subexpressions
  are those of `e` and their derivatives; only the sharing of common subexpressions is lost,
  which costs time but does not change the results. The symbolic form is used because the
  derivative is again an `ArithExpr`: the fundamental theorem, inclusion isotonicity,
  outward rounding (`ConvexAnalysis.ArithExpr.IsRoundedEval`) and the convergence theory of
  `ConvexAnalysis.IntervalArithmetic` apply to it unchanged, with no second evaluator to verify.
* No simplification. `ArithExpr.pderiv` keeps every subexpression, also those with derivative
  `0` (`0 · …`): then a defined interval extension of a partial derivative certifies that `e` is
  smooth on the whole box, which the mean value theorem needs. The price is that, for example,
  `∂/∂x₁ √x₂` is defined only where the interval of `x₂` is positive. Multiplying by `[0, 0]` or
  adding it is exact in interval arithmetic, so no width is lost.
* Smoothness. `ArithExpr.eval` uses Mathlib's total functions, which are smooth on `ℝ \ {0}`
  (`Real.log x = log |x|`, `Real.sqrt x = 0` for `x < 0`), so `ArithExpr.IsSmoothAt` only asks
  for nonzero arguments; where `e` is defined (`ArithExpr.IsDefinedAt`), this means positive
  arguments of square roots. On a box with a defined derivative enclosure the arguments of square
  roots are positive anyway: the interval of `(2 √u)⁻¹` is defined only if that of `u` is.
* Derivatives are `fderiv ℝ (fun y ↦ e.eval y) x` applied to `Pi.single i 1`, as in the mean value
  form of `ConvexAnalysis.IntervalArithmetic`, and the derivative of the real value is
  `v ↦ ∑ i, ∂ᵢe(x) v i`.
* Computation. `ArithExpr.intervalEval` has real endpoints and is not computable; a verified
  computation needs an evaluator with dyadic or floating-point endpoints whose results are
  `ConvexAnalysis.ArithExpr.IsRoundedEval`. The theorems with `IsRoundedEval` hypotheses are
  stated for this use; `ConvexAnalysis.IntervalDyadic` provides such an evaluator
  (`ConvexAnalysis.RatArithExpr.dyadicEval`) and a Krawczyk test evaluated by the kernel
  (`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest`).
* `ConvexAnalysis.existsUnique_eq_zero_of_intervalNewton_subset_pderiv` asks for the inclusion
  of the exact Newton set and for the invertibility of every matrix of the interval matrix. The
  computable form is the Hansen–Sengupta operator, one interval Gauss–Seidel sweep, whose test
  certifies both (`ConvexAnalysis.existsUnique_eq_zero_of_hansenSengupta_pderiv`, and with dyadic
  intervals `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_hansenSenguptaTest`).
* Searches on 2026-12-01 (Mathlib `5a27f5e`): Mathlib has no automatic or symbolic
  differentiation of expressions and no derivative enclosures (`MvPolynomial.pderiv` is the
  algebraic derivative of polynomials); its `inclusion` tactic (`Mathlib/Tactic/Inclusion`)
  bounds values, not derivatives. No pull request (any state) matches "automatic
  differentiation", "interval derivative", "derivative enclosure" or "symbolic derivative";
  "slope" finds no interval slopes, "interval arithmetic" only the `inclusion` tactic PRs
  (#42850, #45638, #46487 merged, #46628 open) and #20636 (closed).

## References

* [L. B. Rall, *Automatic Differentiation: Techniques and Applications*][Rall1981], Lecture
  Notes in Computer Science 120, Springer, 1981.
* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990, Sections 2.2, 2.3 and 5.1.
* [R. E. Moore, R. B. Kearfott, M. J. Cloud, *Introduction to Interval
  Analysis*][MooreKearfottCloud2009], SIAM, 2009, Section 9.3.

## Tags

automatic differentiation, symbolic differentiation, interval arithmetic, derivative enclosure,
slope enclosure, mean value form, interval branch and bound, Krawczyk test, interval Newton
method
-/

@[expose] public section

open Set Filter Topology

namespace ConvexAnalysis

namespace ArithExpr

open IntervalArith

variable {ι : Type*}

section PDeriv

variable [DecidableEq ι]

/-- The **symbolic partial derivative** of an expression with respect to the variable `x i`, by
the rules of differentiation: `(e₁ e₂)' = e₁' e₂ + e₁ e₂'`, `(e⁻¹)' = -(e' (e⁻¹)²)`,
`(exp e)' = e' exp e`, `(log e)' = e' e⁻¹`, `(√e)' = e' (2 √e)⁻¹` and
`(e ^ k)' = e' (k e ^ (k - 1))`. No simplification is done, so every subexpression of `e` and its
derivative occur in the result (`ArithExpr.isSmoothAt_of_intervalEval_pderiv_eq_some`). -/
def pderiv (i : ι) : ArithExpr ι → ArithExpr ι
  | const _ => const 0
  | var j => const (if j = i then 1 else 0)
  | add e₁ e₂ => add (pderiv i e₁) (pderiv i e₂)
  | neg e => neg (pderiv i e)
  | mul e₁ e₂ => add (mul (pderiv i e₁) e₂) (mul e₁ (pderiv i e₂))
  | inv e => neg (mul (pderiv i e) (pow (inv e) 2))
  | exp e => mul (pderiv i e) (exp e)
  | log e => mul (pderiv i e) (inv e)
  | sqrt e => mul (pderiv i e) (inv (mul (const 2) (sqrt e)))
  | pow e k => mul (pderiv i e) (mul (const k) (pow e (k - 1)))

end PDeriv

/-- `e.IsSmoothAt x`: every inverse, logarithm and square root in `e` is applied to a nonzero
number at `x`. This syntactic condition is sufficient for smoothness, not necessary: then the real
value of `e` is smooth near `x` (`ArithExpr.contDiffAt_eval`), with the partial derivatives given
by `ArithExpr.pderiv` (`ArithExpr.hasFDerivAt_eval`), but for example `(x - x)⁻¹` is constant and
not `IsSmoothAt` anywhere. The real
value uses Mathlib's total functions, which are smooth away from `0` (`Real.log x = log |x|`, and
`Real.sqrt x = 0` for `x < 0`); where `e` is defined (`ArithExpr.IsDefinedAt`), the condition says
that every square root has a positive argument. -/
def IsSmoothAt (x : ι → ℝ) : ArithExpr ι → Prop
  | const _ => True
  | var _ => True
  | add e₁ e₂ => e₁.IsSmoothAt x ∧ e₂.IsSmoothAt x
  | neg e => e.IsSmoothAt x
  | mul e₁ e₂ => e₁.IsSmoothAt x ∧ e₂.IsSmoothAt x
  | inv e => e.IsSmoothAt x ∧ e.eval x ≠ 0
  | exp e => e.IsSmoothAt x
  | log e => e.IsSmoothAt x ∧ e.eval x ≠ 0
  | sqrt e => e.IsSmoothAt x ∧ e.eval x ≠ 0
  | pow e _ => e.IsSmoothAt x

variable {X X₀ : ι → NonemptyInterval ℝ} {G G₀ : NonemptyInterval ℝ} {e : ArithExpr ι}
  {x : ι → ℝ} {i : ι}

/-- The **real value is smooth** where no inverse, logarithm or square root has the argument
`0`. -/
theorem contDiffAt_eval [Fintype ι] {n : WithTop ℕ∞} (h : e.IsSmoothAt x) :
    ContDiffAt ℝ n (fun y ↦ e.eval y) x := by
  induction e with
  | const c => exact contDiffAt_const
  | var j => exact (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).contDiffAt
  | add e₁ e₂ ih₁ ih₂ => exact (ih₁ h.1).add (ih₂ h.2)
  | neg e ih => exact (ih h).neg
  | mul e₁ e₂ ih₁ ih₂ => exact (ih₁ h.1).mul (ih₂ h.2)
  | inv e ih => exact (ih h.1).inv h.2
  | exp e ih => exact (ih h).exp
  | log e ih => exact (ih h.1).log h.2
  | sqrt e ih => exact (ih h.1).sqrt h.2
  | pow e k ih => exact (ih h).pow k

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- The linear functional `v ↦ ∑ i, a i * v i`. -/
private theorem sum_smul_proj_apply [Fintype ι] (a v : ι → ℝ) :
    (∑ i, a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v = ∑ i, a i * v i := by
  simp

/-- **Correctness of the symbolic derivative**: if no inverse, logarithm or square root in `e` has
the argument `0` at `x`, then the real value of `e` is differentiable at `x`, and its derivative is
`v ↦ ∑ i, ∂ᵢe(x) v i` with the partial derivatives `∂ᵢe(x)` the values of `ArithExpr.pderiv i e`.
-/
theorem hasFDerivAt_eval [Fintype ι] (h : e.IsSmoothAt x) :
    HasFDerivAt (fun y ↦ e.eval y)
      (∑ i, (pderiv i e).eval x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
  induction e with
  | const c =>
    refine (hasFDerivAt_const c x).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [pderiv, eval]
  | var j =>
    refine (hasFDerivAt_apply j x).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [pderiv, eval]
  | add e₁ e₂ ih₁ ih₂ =>
    refine ((ih₁ h.1).add (ih₂ h.2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_add, Pi.add_apply, sum_smul_proj_apply]
    simp only [pderiv, eval,
      ← Finset.sum_add_distrib, add_mul]
  | neg e ih =>
    refine (ih h).neg.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_neg, Pi.neg_apply, sum_smul_proj_apply]
    simp only [pderiv, eval,
      ← Finset.sum_neg_distrib, neg_mul]
  | mul e₁ e₂ ih₁ ih₂ =>
    refine ((ih₁ h.1).mul (ih₂ h.2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      sum_smul_proj_apply]
    simp only [pderiv, eval, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  | inv e ih =>
    refine ((hasDerivAt_inv h.2).comp_hasFDerivAt x (ih h.1)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sum_smul_proj_apply]
    simp only [pderiv, eval,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow]; ring
  | exp e ih =>
    refine (ih h).exp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sum_smul_proj_apply]
    simp only [pderiv, eval,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  | log e ih =>
    refine ((ih h.1).log h.2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sum_smul_proj_apply]
    simp only [pderiv, eval,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  | sqrt e ih =>
    refine ((ih h.1).sqrt h.2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sum_smul_proj_apply]
    simp only [pderiv, eval,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  | pow e k ih =>
    refine ((ih h).pow k).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, sum_smul_proj_apply]
    simp only [pderiv, eval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The **partial derivatives** of the real value at `x` are the values of the symbolic partial
derivatives, where `e` is smooth. -/
theorem fderiv_eval_apply_single [Fintype ι] (h : e.IsSmoothAt x) (i : ι) :
    fderiv ℝ (fun y ↦ e.eval y) x (Pi.single i 1) = (pderiv i e).eval x := by
  rw [(hasFDerivAt_eval h).fderiv, sum_smul_proj_apply]
  simp [Pi.single_apply]

/-- The **partial derivative** of `e` in direction `i` at `x`, as the derivative of
`t ↦ e(x₁, …, t, …, xₙ)` at `t = x i`, is the value of `ArithExpr.pderiv i e`. -/
theorem hasDerivAt_eval_update [Fintype ι] (h : e.IsSmoothAt x) (i : ι) :
    HasDerivAt (fun t ↦ e.eval (Function.update x i t)) ((pderiv i e).eval x) (x i) := by
  have h' := (hasFDerivAt_eval h).comp_hasDerivAt_of_eq (x i) (hasDerivAt_update x i (x i))
    (Function.update_eq_self i x).symm
  refine h'.congr_deriv ?_
  rw [sum_smul_proj_apply]
  simp [Pi.single_apply]

/-! ### Derivative enclosures -/

/-- If the natural interval extension of a partial derivative of `e` is defined on `X`, then `e`
is smooth at every point of `X`: `ArithExpr.pderiv` keeps every subexpression of `e`, and the
interval extensions of the inverses in `ArithExpr.pderiv i e` exclude the argument `0` of every
inverse, logarithm and square root of `e`. -/
theorem isSmoothAt_of_intervalEval_pderiv_eq_some (h : (pderiv i e).intervalEval X = some G)
    (hx : x ∈ box X) : e.IsSmoothAt x := by
  induction e generalizing G with
  | const c => trivial
  | var j => trivial
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨G₁, G₂, h₁, h₂, -⟩ := intervalEval_add_eq_some.1 h
    exact ⟨ih₁ h₁, ih₂ h₂⟩
  | neg e ih =>
    obtain ⟨G', h', -⟩ := intervalEval_neg_eq_some.1 h
    exact ih h'
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨G₁, G₂, h₁, h₂, -⟩ := intervalEval_add_eq_some.1 h
    obtain ⟨G₁', -, h₁', -, -⟩ := intervalEval_mul_eq_some.1 h₁
    obtain ⟨-, G₂', -, h₂', -⟩ := intervalEval_mul_eq_some.1 h₂
    exact ⟨ih₁ h₁', ih₂ h₂'⟩
  | inv e ih =>
    obtain ⟨G', h', -⟩ := intervalEval_neg_eq_some.1 h
    obtain ⟨G₁, G₂, h₁, h₂, -⟩ := intervalEval_mul_eq_some.1 h'
    obtain ⟨G₃, h₃, -⟩ := intervalEval_pow_eq_some.1 h₂
    exact ⟨ih h₁, (isDefinedAt_of_intervalEval_eq_some h₃ hx).2⟩
  | exp e ih =>
    obtain ⟨G₁, G₂, h₁, -, -⟩ := intervalEval_mul_eq_some.1 h
    exact ih h₁
  | log e ih =>
    obtain ⟨G₁, G₂, h₁, h₂, -⟩ := intervalEval_mul_eq_some.1 h
    exact ⟨ih h₁, (isDefinedAt_of_intervalEval_eq_some h₂ hx).2⟩
  | sqrt e ih =>
    obtain ⟨G₁, G₂, h₁, h₂, -⟩ := intervalEval_mul_eq_some.1 h
    refine ⟨ih h₁, fun h0 ↦ (isDefinedAt_of_intervalEval_eq_some h₂ hx).2 ?_⟩
    simp [eval, h0]
  | pow e k ih =>
    obtain ⟨G₁, G₂, h₁, -, -⟩ := intervalEval_mul_eq_some.1 h
    exact ih h₁

/-- If the natural interval extension of a partial derivative of `e` is defined on `X`, then every
square root in `e` and in the derivative has an argument bounded away from `0` on `X`
(`ArithExpr.SqrtArgPos`): the derivative `(√u)' = u' (2 √u)⁻¹` is defined only if the interval
of `u` has a positive lower endpoint. -/
theorem sqrtArgPos_of_intervalEval_pderiv_eq_some (h : (pderiv i e).intervalEval X = some G) :
    e.SqrtArgPos X ∧ (pderiv i e).SqrtArgPos X := by
  induction e generalizing G with
  | const c => exact ⟨trivial, trivial⟩
  | var j => exact ⟨trivial, trivial⟩
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨G₁, G₂, h₁, h₂, -⟩ := intervalEval_add_eq_some.1 h
    obtain ⟨a₁, b₁⟩ := ih₁ h₁
    obtain ⟨a₂, b₂⟩ := ih₂ h₂
    exact ⟨⟨a₁, a₂⟩, b₁, b₂⟩
  | neg e ih =>
    obtain ⟨G', h', -⟩ := intervalEval_neg_eq_some.1 h
    exact ih h'
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨G₁, G₂, h₁, h₂, -⟩ := intervalEval_add_eq_some.1 h
    obtain ⟨G₁', -, h₁', -, -⟩ := intervalEval_mul_eq_some.1 h₁
    obtain ⟨-, G₂', -, h₂', -⟩ := intervalEval_mul_eq_some.1 h₂
    obtain ⟨a₁, b₁⟩ := ih₁ h₁'
    obtain ⟨a₂, b₂⟩ := ih₂ h₂'
    exact ⟨⟨a₁, a₂⟩, ⟨b₁, a₂⟩, a₁, b₂⟩
  | inv e ih =>
    obtain ⟨G', h', -⟩ := intervalEval_neg_eq_some.1 h
    obtain ⟨G₁, -, h₁, -, -⟩ := intervalEval_mul_eq_some.1 h'
    obtain ⟨a, b⟩ := ih h₁
    exact ⟨a, b, a⟩
  | exp e ih =>
    obtain ⟨G₁, -, h₁, -, -⟩ := intervalEval_mul_eq_some.1 h
    obtain ⟨a, b⟩ := ih h₁
    exact ⟨a, b, a⟩
  | log e ih =>
    obtain ⟨G₁, -, h₁, -, -⟩ := intervalEval_mul_eq_some.1 h
    obtain ⟨a, b⟩ := ih h₁
    exact ⟨a, b, a⟩
  | sqrt e ih =>
    obtain ⟨G₁, G₂, h₁, h₂, -⟩ := intervalEval_mul_eq_some.1 h
    obtain ⟨a, b⟩ := ih h₁
    obtain ⟨F₀, h0, h₃, -⟩ := intervalEval_inv_eq_some.1 h₂
    obtain ⟨T, S, hT, hS, rfl⟩ := intervalEval_mul_eq_some.1 h₃
    obtain ⟨F, hF0, hF, rfl⟩ := intervalEval_sqrt_eq_some.1 hS
    cases hT
    have hpos : ∀ F', e.intervalEval X = some F' → 0 < F'.fst := by
      intro F' hF'
      rw [hF] at hF'
      cases hF'
      refine lt_of_le_of_ne hF0 fun h0' ↦ h0 ?_
      have h2 := IntervalArith.mul_mem_mul (NonemptyInterval.mem_pure_self (2 : ℝ))
        (sqrt_mem_sqrt (fst_mem F))
      rwa [← h0', Real.sqrt_zero, mul_zero] at h2
    exact ⟨⟨a, hpos⟩, b, trivial, a, hpos⟩
  | pow e k ih =>
    obtain ⟨G₁, -, h₁, -, -⟩ := intervalEval_mul_eq_some.1 h
    obtain ⟨a, b⟩ := ih h₁
    exact ⟨a, b, trivial, a⟩

/-- **Linear convergence of derivative enclosures**: if the natural interval extension of
`ArithExpr.pderiv i e` is defined on `X₀`, its length on the subboxes `X` of `X₀` is at most
`C · width X`. This is `ArithExpr.exists_length_intervalEval_le`; its condition on square roots
holds by `ArithExpr.sqrtArgPos_of_intervalEval_pderiv_eq_some`. -/
theorem exists_length_intervalEval_pderiv_le [Fintype ι]
    (h₀ : (pderiv i e).intervalEval X₀ = some G₀) :
    ∃ C, 0 ≤ C ∧ ∀ X, X ≤ X₀ → ∀ G, (pderiv i e).intervalEval X = some G →
      G.length ≤ C * width X :=
  exists_length_intervalEval_le h₀ (sqrtArgPos_of_intervalEval_pderiv_eq_some h₀).2

/-- **Derivative enclosure by interval differentiation**: if the natural interval extension
`G` of `ArithExpr.pderiv i e` is defined on `X`, then `e` is differentiable at every point `x`
of the box `X`, and its partial derivative `∂ᵢe(x)` lies in `G`. This is the fundamental theorem
of interval arithmetic (`ArithExpr.eval_mem_of_intervalEval_eq_some`) for the symbolic
derivative, with `ArithExpr.fderiv_eval_apply_single`. The same intervals are computed by
forward-mode automatic differentiation in interval arithmetic, the recursive differentiation of
[Neumaier, Section 2.2][Neumaier1990] and [Rall1981]. -/
theorem fderiv_eval_apply_single_mem [Fintype ι] (h : (pderiv i e).intervalEval X = some G)
    (hx : x ∈ box X) : fderiv ℝ (fun y ↦ e.eval y) x (Pi.single i 1) ∈ G := by
  rw [fderiv_eval_apply_single (isSmoothAt_of_intervalEval_pderiv_eq_some h hx)]
  exact eval_mem_of_intervalEval_eq_some h hx

/-- **Derivative enclosure with outward rounding**: if `G` is a rounded evaluation of
`ArithExpr.pderiv i e` on `X` (`ArithExpr.IsRoundedEval`, for example an interval computed with
dyadic or floating-point endpoints and directed rounding), then the partial derivative `∂ᵢe(x)`
lies in `G` for every `x` in the box `X`. -/
theorem IsRoundedEval.fderiv_eval_apply_single_mem [Fintype ι]
    (h : IsRoundedEval X (pderiv i e) G) (hx : x ∈ box X) :
    fderiv ℝ (fun y ↦ e.eval y) x (Pi.single i 1) ∈ G :=
  let ⟨_, hF, hle⟩ := h.exists_intervalEval_le
  IntervalArith.mem_of_le_of_mem hle (ArithExpr.fderiv_eval_apply_single_mem hF hx)

/-- If a rounded evaluation of a partial derivative of `e` on `X` exists, then `e` is smooth at
every point of the box `X`. -/
theorem IsRoundedEval.isSmoothAt_of_pderiv (h : IsRoundedEval X (pderiv i e) G)
    (hx : x ∈ box X) : e.IsSmoothAt x :=
  let ⟨_, hF, _⟩ := h.exists_intervalEval_le
  isSmoothAt_of_intervalEval_pderiv_eq_some hF hx

/-- `e` is differentiable at the points of a box on which all partial derivatives of `e` have
rounded evaluations; the derivative within any set is `fderiv`. (Without variables, every function
is differentiable.) -/
private theorem hasFDerivWithinAt_of_isRoundedEval [Fintype ι] {G : ι → NonemptyInterval ℝ}
    (h : ∀ i, IsRoundedEval X (pderiv i e) (G i)) (hx : x ∈ box X) {s : Set (ι → ℝ)} :
    HasFDerivWithinAt (fun y ↦ e.eval y) (fderiv ℝ (fun y ↦ e.eval y) x) s x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact differentiable_of_subsingleton.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  · exact (hasFDerivAt_eval ((h (Classical.arbitrary ι)).isSmoothAt_of_pderiv
      hx)).differentiableAt.hasFDerivAt.hasFDerivWithinAt

/-! ### The mean value form with automatic derivative enclosures -/

/-- **The mean value form with interval derivatives encloses the range**
([Neumaier, Theorem 2.3.3][Neumaier1990] with derivative enclosures by recursive
differentiation, [Neumaier, Section 2.2][Neumaier1990]): if the intervals `G i` are rounded
evaluations of the partial derivatives `ArithExpr.pderiv i e` on `X` (for example their natural
interval extensions, `ArithExpr.isRoundedEval_of_intervalEval_eq_some`) and `c ∈ X`, then
`e(x) ∈ e(c) + ∑ i, G i · (X i - c i)` for all `x ∈ X`. No condition on `e` itself is needed:
the derivative enclosures make `e` differentiable on `X`. -/
theorem mem_meanValueForm_pderiv [Fintype ι] {G : ι → NonemptyInterval ℝ}
    {c : ι → ℝ} (hG : ∀ i, IsRoundedEval X (pderiv i e) (G i)) (hc : c ∈ box X)
    (hx : x ∈ box X) : e.eval x ∈ meanValueForm (e.eval c) G X c :=
  mem_meanValueForm (f := fun y ↦ e.eval y)
    (fun _ hy ↦ hasFDerivWithinAt_of_isRoundedEval hG hy)
    (fun _ hy i ↦ (hG i).fderiv_eval_apply_single_mem hy) hc hx

/-- **Quadratic convergence of the mean value form with interval derivatives**
([Neumaier, Corollary 2.3.4][Neumaier1990] for this choice of derivative enclosures): if the
natural interval extensions of the partial derivatives of `e` are defined on `X₀`, there is `L`
such that on every subbox `X` of `X₀` both endpoints of the mean value form with the natural
interval extensions `G i` of the partial derivatives on `X` are within `n L (width X)²` of values
of `e` on `X`. The derivative enclosures converge linearly
(`ArithExpr.exists_length_intervalEval_pderiv_le`), with no condition on square roots. -/
theorem exists_meanValueForm_pderiv_approx [Fintype ι]
    {G₀ : ι → NonemptyInterval ℝ} (h₀ : ∀ i, (pderiv i e).intervalEval X₀ = some (G₀ i)) :
    ∃ L, ∀ X ≤ X₀, ∀ G : ι → NonemptyInterval ℝ,
      (∀ i, (pderiv i e).intervalEval X = some (G i)) → ∀ c ∈ box X,
        (∃ y ∈ box X, e.eval y ≤
          (meanValueForm (e.eval c) G X c).fst + Fintype.card ι * L * width X ^ 2) ∧
        ∃ y ∈ box X, (meanValueForm (e.eval c) G X c).snd - Fintype.card ι * L * width X ^ 2 ≤
          e.eval y := by
  choose C hC0 hC using fun i ↦ exists_length_intervalEval_pderiv_le (h₀ i)
  refine ⟨∑ i, C i, fun X hX G hG c hc ↦ ?_⟩
  have hGw : ∀ i, (G i).length ≤ (∑ i, C i) * width X := fun i ↦
    (hC i X hX (G i) (hG i)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ i)) (width_nonneg X))
  have hf := fun y (hy : y ∈ box X) ↦ hasFDerivWithinAt_of_isRoundedEval (s := box X)
    (fun i ↦ isRoundedEval_of_intervalEval_eq_some (hG i)) hy
  have hG' := fun y (hy : y ∈ box X) i ↦ fderiv_eval_apply_single_mem (hG i) hy
  exact ⟨exists_le_fst_meanValueForm hf hG' hc hGw, exists_snd_meanValueForm_le hf hG' hc hGw⟩

/-- The **natural interval extension of the gradient** of `e` on `X`: the natural interval
extension of `ArithExpr.pderiv i e`, and the junk value `[0, 0]` where it is undefined. It
encloses the partial derivatives of `e` on `X` where it is defined
(`ArithExpr.fderiv_eval_apply_single_mem`). -/
noncomputable def intervalGradient (e : ArithExpr ι) (X : ι → NonemptyInterval ℝ) (i : ι) :
    NonemptyInterval ℝ :=
  ((pderiv i e).intervalEval X).getD (NonemptyInterval.pure 0)

/-- On the subboxes of a box on which they are defined, the natural interval extensions of the
partial derivatives are `ArithExpr.intervalGradient`. -/
theorem intervalEval_pderiv_eq_intervalGradient (hX : X ≤ X₀)
    (h₀ : (pderiv i e).intervalEval X₀ = some G₀) :
    (pderiv i e).intervalEval X = some (e.intervalGradient X i) := by
  obtain ⟨F, hF, -⟩ := intervalEval_mono hX h₀
  simp [intervalGradient, hF]

end ArithExpr

namespace BranchAndBound

open IntervalArith ArithExpr

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {a b : ι → ℝ} {e : ArithExpr ι}

/-- **Convergence of interval branch and bound with the mean value form and automatic
derivative enclosures**: if the natural interval extensions of the partial derivatives of `e`
are defined on the box `Icc a b`, then `e` has a minimizer `z` on the box, and with the mean
value forms built from the natural interval extensions of the partial derivatives on each box
(`ArithExpr.intervalGradient`), the lower bounds of the selected boxes and the incumbent values
at their centers tend to `e(z)`. This is
`ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_meanValue`; its hypotheses hold by
`ArithExpr.fderiv_eval_apply_single_mem` and the linear convergence of the derivative
enclosures (`ArithExpr.exists_length_intervalEval_pderiv_le`). -/
theorem exists_isMinOn_and_tendsto_meanValue_pderiv (hab : a ≤ b)
    {G₀ : ι → NonemptyInterval ℝ}
    (h₀ : ∀ i, (pderiv i e).intervalEval (ofCorners a b) = some (G₀ i)) :
    ∃ z ∈ Icc a b, IsMinOn (fun x ↦ e.eval x) (Icc a b) z ∧
      Tendsto (fun k ↦ meanValueBound (fun x ↦ e.eval x) e.intervalGradient a b
        (meanValueNode (fun x ↦ e.eval x) e.intervalGradient a b k)) atTop (𝓝 (e.eval z)) ∧
      Tendsto (incumbent (fun x ↦ e.eval x) fun k ↦
        bisectionCenter a b (meanValueNode (fun x ↦ e.eval x) e.intervalGradient a b k)) atTop
        (𝓝 (e.eval z)) := by
  have hG : ∀ X ≤ ofCorners a b, ∀ i, (pderiv i e).intervalEval X = some (e.intervalGradient X i) :=
    fun X hX i ↦ intervalEval_pderiv_eq_intervalGradient hX (h₀ i)
  choose C hC0 hC using fun i ↦ exists_length_intervalEval_pderiv_le (h₀ i)
  refine exists_isMinOn_and_tendsto_meanValue (L := ∑ i, C i) hab (fun x hx ↦ ?_)
    (fun X hX x hx i ↦ fderiv_eval_apply_single_mem (hG X hX i) hx) (fun X hX i ↦ ?_)
  · rw [← box_ofCorners hab] at hx
    exact ((hasFDerivAt_eval (isSmoothAt_of_intervalEval_pderiv_eq_some
      (h₀ (Classical.arbitrary ι)) hx)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
  · exact (hC i X hX _ (hG X hX i)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ i)) (width_nonneg X))

end BranchAndBound

/-! ### Slope enclosures and the Krawczyk test with automatic derivatives -/

section Slope

open IntervalArith ArithExpr

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → ArithExpr ι}
  {M : ι → ι → NonemptyInterval ℝ} {X : ι → NonemptyInterval ℝ} {x₀ : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- An interval matrix `M` of `NonemptyInterval`s, as a set of matrices, is the interval matrix
`ConvexAnalysis.matrixIcc` of its lower and upper endpoints. -/
theorem setOf_forall_mem_eq_matrixIcc (M : ι → ι → NonemptyInterval ℝ) :
    {A : Matrix ι ι ℝ | ∀ k j, A k j ∈ M k j} =
      matrixIcc (fun k j ↦ (M k j).fst) (fun k j ↦ (M k j).snd) := by
  ext A
  exact ⟨fun h ↦ mem_matrixIcc.2 fun k j ↦ NonemptyInterval.mem_def.1 (h k j),
    fun h k j ↦ NonemptyInterval.mem_def.2 (mem_matrixIcc.1 h k j)⟩

/-- **Slope enclosure by interval differentiation**: for a system `F : ι → ArithExpr ι` (the map
`x ↦ (F k (x))ₖ`), if every `M k j` is a rounded evaluation on `X` of the partial derivative
`ArithExpr.pderiv j (F k)` (for example its natural interval extension,
`ArithExpr.isRoundedEval_of_intervalEval_eq_some`), then the interval matrix `M` encloses the
slopes of the map on the box `X`. This is
`ConvexAnalysis.isSlopeEnclosure_matrixIcc_of_hasFDerivWithinAt` with the Jacobian enclosure of
`ConvexAnalysis.ArithExpr.IsRoundedEval.fderiv_eval_apply_single_mem`
([Neumaier, Corollary 5.1.5][Neumaier1990], with an interval Jacobian computed by recursive
differentiation, [Neumaier, Section 2.2][Neumaier1990]). -/
theorem isSlopeEnclosure_of_isRoundedEval_pderiv
    (hM : ∀ k j, IsRoundedEval X (pderiv j (F k)) (M k j)) :
    IsSlopeEnclosure {A | ∀ k j, A k j ∈ M k j} (fun x k ↦ (F k).eval x) (box X) := by
  have hd : ∀ x ∈ box X, HasFDerivWithinAt (fun x k ↦ (F k).eval x)
      (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun y ↦ (F k).eval y) x) (box X) x :=
    fun x hx ↦ (hasFDerivAt_pi.2 fun k ↦ (hasFDerivAt_eval
      ((hM k k).isSmoothAt_of_pderiv hx)).differentiableAt.hasFDerivAt).hasFDerivWithinAt
  rw [setOf_forall_mem_eq_matrixIcc]
  refine isSlopeEnclosure_matrixIcc_of_hasFDerivWithinAt (convex_Icc _ _) hd fun x hx ↦
    mem_matrixIcc.2 fun k j ↦ ?_
  rw [LinearMap.toMatrix'_apply]
  exact (hM k j).fderiv_eval_apply_single_mem hx

/-- The map of a system `F : ι → ArithExpr ι` is continuous on a box on which its partial
derivatives have rounded evaluations. -/
theorem continuousOn_of_isRoundedEval_pderiv
    (hM : ∀ k j, IsRoundedEval X (pderiv j (F k)) (M k j)) :
    ContinuousOn (fun x k ↦ (F k).eval x) (box X) :=
  continuousOn_pi.2 fun k _ hx ↦
    (hasFDerivAt_eval ((hM k k).isSmoothAt_of_pderiv hx)).continuousAt.continuousWithinAt

/-- **The interval Krawczyk test with automatic derivatives**: let `F : ι → ArithExpr ι` be a
system of expressions, `M k j` a rounded evaluation on the box `X` of the partial derivative
`ArithExpr.pderiv j (F k)` (for example its natural interval extension), `x₀ ∈ X`, `Fx₀` an
interval vector enclosing `F(x₀)` (for example rounded evaluations of `F k` on the point box of
`x₀`, by `ConvexAnalysis.ArithExpr.IsRoundedEval.eval_mem`) and `Y` any matrix. If the interval
Krawczyk operator `ConvexAnalysis.intervalKrawczyk` with `Fx₀` and the interval matrix `M` lies in
the interior of `X`, side by side, then the system `F x = 0` has exactly one solution in `X`.
Besides `x₀ ∈ X` and the computed inclusions, nothing is assumed: differentiability and the
slope enclosure follow (`ConvexAnalysis.isSlopeEnclosure_of_isRoundedEval_pderiv`). This is the
strict Krawczyk test ([Neumaier, Theorem 5.1.8 (iii)][Neumaier1990], see
`ConvexAnalysis.existsUnique_eq_zero_of_krawczyk_subset_interior`) with the operator in real
interval arithmetic, which is not computable itself; with dyadic endpoints it is computed by
`ConvexAnalysis.RatArithExpr.krawczykTest`, and
`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest` is the form for a computed
result. -/
theorem existsUnique_eq_zero_of_intervalKrawczyk_pderiv {Fx₀ : ι → NonemptyInterval ℝ}
    {Y : Matrix ι ι ℝ} (hM : ∀ k j, IsRoundedEval X (pderiv j (F k)) (M k j))
    (hx₀ : x₀ ∈ box X) (hFx₀ : ∀ k, (F k).eval x₀ ∈ Fx₀ k)
    (hK : ∀ i, (X i).fst < (intervalKrawczyk Fx₀ M Y x₀ X i).fst ∧
      (intervalKrawczyk Fx₀ M Y x₀ X i).snd < (X i).snd) :
    ∃! x, x ∈ box X ∧ (fun k ↦ (F k).eval x) = 0 :=
  existsUnique_eq_zero_of_intervalKrawczyk (continuousOn_of_isRoundedEval_pderiv hM)
    (isSlopeEnclosure_of_isRoundedEval_pderiv hM) hx₀ hFx₀ hK

/-- **The interval Newton test with automatic derivatives**: with `M` as in
`ConvexAnalysis.existsUnique_eq_zero_of_intervalKrawczyk_pderiv`, if every matrix in the interval
matrix `M` is invertible, `x₀ ∈ X` and the interval Newton operator
`ConvexAnalysis.intervalNewton` of `M` lies in `X`, then the system `F x = 0` has exactly one
solution in `X`. This is `ConvexAnalysis.existsUnique_eq_zero_of_intervalNewton_subset` with the
slope enclosure `ConvexAnalysis.isSlopeEnclosure_of_isRoundedEval_pderiv`. Unlike the Krawczyk
test, the invertibility `hunit` is a hypothesis, and `hN` is the inclusion of the exact Newton
set, not of a computed hull. The Hansen–Sengupta test
`ConvexAnalysis.existsUnique_eq_zero_of_hansenSengupta_pderiv` computes an enclosure of the Newton
set and certifies the invertibility. -/
theorem existsUnique_eq_zero_of_intervalNewton_subset_pderiv
    (hM : ∀ k j, IsRoundedEval X (pderiv j (F k)) (M k j))
    (hunit : ∀ A : Matrix ι ι ℝ, (∀ k j, A k j ∈ M k j) → IsUnit A) (hx₀ : x₀ ∈ box X)
    (hN : intervalNewton (fun x k ↦ (F k).eval x) {A | ∀ k j, A k j ∈ M k j} x₀ ⊆ box X) :
    ∃! x, x ∈ box X ∧ (fun k ↦ (F k).eval x) = 0 := by
  rw [setOf_forall_mem_eq_matrixIcc] at hN
  have hunit' : ∀ A ∈ matrixIcc (fun k j ↦ (M k j).fst) (fun k j ↦ (M k j).snd), IsUnit A :=
    fun A hA ↦ hunit A (by rwa [← setOf_forall_mem_eq_matrixIcc] at hA)
  have hs := isSlopeEnclosure_of_isRoundedEval_pderiv hM
  rw [setOf_forall_mem_eq_matrixIcc] at hs
  exact existsUnique_eq_zero_of_intervalNewton_subset (fun i ↦ (X i).fst_le_snd)
    (continuousOn_of_isRoundedEval_pderiv hM)
    (isCompact_matrixIcc (fun k j ↦ (M k j).fst) (fun k j ↦ (M k j).snd))
    (convex_matrixIcc _ _) hunit' hs hx₀ hN

end Slope

end ConvexAnalysis
