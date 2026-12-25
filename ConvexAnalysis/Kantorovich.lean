/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The Kantorovich theorem for Newton's method

Let `F : E → G` be a map between real Banach spaces with derivative `F'`. Newton's method
`x (k + 1) = x k - F'(x k)⁻¹ F(x k)` converges from `x₀` to a zero of `F` if `F' x₀` is
invertible, `‖F'(x₀)⁻¹‖ ≤ β`, `‖F'(x₀)⁻¹ F(x₀)‖ ≤ η`, `F'` is `L`-Lipschitz on a set
`D ⊇ closedBall x₀ t⋆`, and `h = β L η ≤ 1 / 2`. The theorem is semilocal: no zero is assumed
to exist, the hypotheses concern `x₀` and the ball around it, and the zero is part of the
conclusion. The proof compares the iterates with Newton's method for the scalar majorant
`φ t = β L / 2 t² - t + η`, which starts at `0` and increases to the smaller zero
`t⋆ = (1 - √(1 - 2 h)) / (β L)` of `φ` (Kantorovich's majorant method).

Everything is proved in the affine covariant form of [Deuflhard], with the single Lipschitz
condition `‖F'(x₀)⁻¹ (F' x - F' y)‖ ≤ ω ‖x - y‖` and `h = ω η`; the classical form is the case
`ω = β L` (`ConvexAnalysis.norm_inverse_comp_sub_le`).

## Main definitions

* `ConvexAnalysis.newtonMap F F'`: Newton's map `x ↦ x - F'(x)⁻¹ F(x)`, with
  `ContinuousLinearMap.inverse` (`0` where `F' x` is not invertible).
* `ConvexAnalysis.newtonSeq F F' x₀`: the Newton iterates from `x₀`.
* `ConvexAnalysis.kantorovichRadius ω η`: `t⋆ = 2 η / (1 + √(1 - 2 ω η))`.
* `ConvexAnalysis.kantorovichSeq ω η`: the majorant sequence, Newton's method for `φ` from `0`.

## Main statements

* `ConvexAnalysis.newton_kantorovich`: the **Newton–Kantorovich theorem**
  [Ortega–Rheinboldt, Theorem 12.6.2][OrtegaRheinboldt1970]: the iterates are defined, stay in
  `closedBall x₀ t⋆`, satisfy `‖x (k + 1) - x k‖ ≤ t (k + 1) - t k`, and converge to a zero `x'`
  of `F` with `‖x' - x k‖ ≤ t⋆ - t k` and `‖x' - x k‖ ≤ 2 (2 h)^(2^k - 1) η / 2^k`; for convex `D`,
  `x'` is the only zero of `F` in `D ∩ (closedBall x₀ t⋆ ∪ ball x₀ t⋆⋆)` with
  `t⋆⋆ = (1 + √(1 - 2 h)) / (β L)`.
* `ConvexAnalysis.newton_kantorovich_affine`: the same in affine covariant form.
* The parts one by one, in affine covariant form: `ConvexAnalysis.isInvertible_newtonSeq`,
  `ConvexAnalysis.newtonSeq_mem_closedBall`, `ConvexAnalysis.norm_newtonSeq_succ_sub_le`,
  `ConvexAnalysis.exists_tendsto_newtonSeq`, `ConvexAnalysis.apply_eq_zero_of_tendsto_newtonSeq`,
  `ConvexAnalysis.norm_sub_newtonSeq_le`, the error bounds
  `ConvexAnalysis.norm_sub_newtonSeq_le_pow` and `ConvexAnalysis.norm_sub_newtonSeq_le_pow_div`
  (the form `(2 h)^(2^k) η / (2^k h)` for `h > 0`, the estimate (5) of
  [Ortega–Rheinboldt, Theorem 12.6.2][OrtegaRheinboldt1970]), and uniqueness
  `ConvexAnalysis.eq_of_tendsto_newtonSeq`, `ConvexAnalysis.eq_of_tendsto_newtonSeq_of_mem_union`.
* **Local quadratic convergence** near a zero `xs` with `F' xs` invertible and `F'(xs)⁻¹ F'`
  `ω`-Lipschitz on `closedBall xs ρ`, `ω ρ < 2 / 3` ([TW, Theorem 2.1, Corollary 2.1][TW],
  [Rheinboldt][Rheinboldt1978]): from every `x₀ ∈ closedBall xs ρ` the iterates stay in the ball
  (`ConvexAnalysis.newtonSeq_mem_closedBall_of_mem_closedBall`), are defined
  (`ConvexAnalysis.isInvertible_newtonSeq_of_mem_closedBall`), satisfy
  `‖x (k + 1) - xs‖ ≤ ω ‖x k - xs‖² / (2 (1 - ω ‖x k - xs‖))`
  (`ConvexAnalysis.norm_newtonSeq_succ_sub_le_of_mem_closedBall`) and
  `‖x k - xs‖ ≤ q ^ k ‖x₀ - xs‖` (`ConvexAnalysis.norm_newtonSeq_sub_le_of_mem_closedBall`), and
  converge to `xs` (`ConvexAnalysis.tendsto_newtonSeq_of_mem_closedBall`). For `ω ρ < 2`, `xs` is
  the only zero in `closedBall xs ρ` (`ConvexAnalysis.eq_of_mem_closedBall_of_apply_eq_zero`).
* `ConvexAnalysis.newtonMap_equiv_comp`, `ConvexAnalysis.newtonSeq_equiv_comp`: affine covariance,
  Newton's method for `A ∘ F` is Newton's method for `F`.
* `ConvexAnalysis.isInvertible_of_norm_one_sub_lt`,
  `ConvexAnalysis.norm_inverse_le_of_norm_one_sub_lt`,
  `ConvexAnalysis.isInvertible_and_norm_inverse_le`: Banach's perturbation lemma.
* `ConvexAnalysis.norm_sub_sub_apply_le_of_segment_subset`: the linearization error
  `‖F b - F a - F' a (b - a)‖ ≤ ω / 2 ‖b - a‖²` for `F'` Lipschitz at `a` on a segment;
  `ConvexAnalysis.norm_sub_sub_apply_le_of_lipschitz` is the case of a globally Lipschitz `F'`;
  `ConvexAnalysis.norm_sub_sub_apply_le_of_norm_sub_le` the secant error
  `‖F b - F a - F' x⋆ (b - a)‖` for `F'` Lipschitz at `x⋆`, and
  `ConvexAnalysis.norm_sub_sub_apply_le_of_monotoneOn` for a modulus of continuity at `x⋆`.
* Scalar facts on the majorant sequence, among them the error bound
  `ConvexAnalysis.kantorovichRadius_sub_kantorovichSeq_le_pow`.

Minimization, for `F = ∇f` on a real Hilbert space:
* `ConvexAnalysis.eventually_le_of_hasFDerivAt_gradient`,
  `ConvexAnalysis.eventually_lt_of_hasFDerivAt_gradient`: the **second-order sufficient
  condition**. If `∇f x = 0` and the Hessian `B` at `x` satisfies `B ⪰ μ I` with `μ > 0`, then
  `f x + c ‖y - x‖² ≤ f y` near `x` for every `c < μ / 2`, so `x` is a strict local minimizer.
* `ConvexAnalysis.newton_kantorovich_eventually_lt`: if moreover the Hessian at `x₀` satisfies
  `A x₀ ⪰ μ I` and `L η < μ / 2`, then Newton's method converges to a strict local minimizer;
  `ConvexAnalysis.newton_kantorovich_isLocalMin` states this with `IsLocalMin`. `A x₀` is
  invertible by Lax–Milgram (`ConvexAnalysis.isInvertible_of_mul_norm_sq_le_inner`,
  `ConvexAnalysis.norm_inverse_le_of_mul_norm_sq_le_inner`).

## Implementation notes

* The radius is defined as `2 η / (1 + √(1 - 2 ω η))` rather than `(1 - √(1 - 2 ω η)) / ω`, so that
  the theorem also holds for `ω = 0` (`F'` constant on `D`), where `t⋆ = η`.
* `F'` is a derivative within `D` (`HasFDerivWithinAt F (F' x) D x` for `x ∈ D`), so `D` may be the
  closed ball itself. The existence part needs nothing of `D` besides `closedBall x₀ t⋆ ⊆ D`;
  uniqueness needs `D` convex.
* The uniqueness region is stated without division as `‖y - x₀‖ ≤ t⋆ ∨ ω ‖y - x₀‖ < 1 + √(1 - 2 h)`,
  which is `closedBall x₀ t⋆ ∪ ball x₀ t⋆⋆` for `ω > 0` and all of `D` for `ω = 0`. This covers both
  cases of the literature: the open ball of radius `t⋆⋆` for `h < 1 / 2`, the closed ball of radius
  `t⋆ = t⋆⋆` for `h = 1 / 2`. The closed ball of radius `t⋆⋆` is wrong for `h < 1 / 2`.
* The error bound `2 (2 h)^(2^k - 1) η / 2^k` equals `(2 h)^(2^k) η / (2^k h)` for `h > 0` and also
  holds for `h = 0`; it holds for `h = 1 / 2`, where it is exact.
* The proof reduces to `F' x₀ = 1` by affine covariance, replacing `F` by `F'(x₀)⁻¹ ∘ F`, and works
  in the Banach algebra `E →L[ℝ] E`, where `1 - T` is invertible for `‖T‖ < 1` (Neumann series).
  The induction of the majorant argument is `‖x k - x₀‖ ≤ t k` and
  `‖F'(x₀)⁻¹ F (x k)‖ ≤ φ (t k)`; it gives `‖F'(x k)⁻¹ F'(x₀)‖ ≤ 1 / (1 - ω t k)` and
  `‖x (k + 1) - x k‖ ≤ t (k + 1) - t k`. Uniqueness uses
  `‖y - x (k + 1)‖ ≤ ω ‖y - x k‖² / (2 (1 - ω t k))`, compared with the recursions of `t⋆ - t k`
  and `t⋆⋆ - t k`.
* The local theorem assumes `‖F'(xs)⁻¹ (F' x - F' y)‖ ≤ ω ‖x - y‖` with the inverse at the zero
  `xs`, and `ω ρ < 2 / 3`; this is the condition `A₂ Γ < 1 / 3` of [TW, Corollary 2.1][TW] in
  their notation `A₂ = ω / 2`, `Γ = ρ` (their `A₂` is a supremum over the ball, here the bound is
  assumed on `D ⊇ closedBall xs ρ`). The contraction factor `q = ω ρ / (2 (1 - ω ρ))` is the `q`
  of [TW, Theorem 2.1][TW] with equality in their (2.3), and the one-step bound
  `‖x (k + 1) - xs‖ ≤ ω ‖x k - xs‖² / (2 (1 - ω ‖x k - xs‖))` is their (2.6). Traub and
  Woźniakowski credit the sufficiency of `A₂ Γ < 1 / 3`, that is, the radius `2 / (3 β L)` for the
  classical condition, to Rheinboldt (the 1975 report version of [Rheinboldt1978]) and its
  sharpness to den Heijer. The Newton attraction theorem
  [Ortega–Rheinboldt, Theorem 10.2.2][OrtegaRheinboldt1970] gives local convergence of order two
  without an explicit radius. Deuflhard's
  local theorem [Deuflhard, Chapter 2][Deuflhard] uses a different, affine covariant Lipschitz
  condition with the inverse at varying points. Uniqueness of the zero needs only `ω ρ < 2`: the
  linearization error at `xs` gives `‖y - xs‖ ≤ ω / 2 ‖y - xs‖²` for every zero `y`.
* The second-order sufficient condition is proved from the Fréchet derivative of the gradient at
  the critical point alone (Peano remainder), so no Lipschitz condition near the minimizer is
  needed; in `ConvexAnalysis.newton_kantorovich_eventually_lt` the Lipschitz condition on `D`
  transports `A x₀ ⪰ μ I` to `A x⋆ ⪰ (μ - L t⋆) I`, and `L t⋆ < μ` follows from `L η < μ / 2`.
  On 2026-11-30 Mathlib had second derivative tests only in dimension one
  (`isLocalMin_of_deriv_deriv_pos`); the open PR #26803 proves `second_derivative_test`
  (`IsLocalMin` for a `C²` function on a finite-dimensional space with positive definite second
  derivative). The statements here are for gradients on Hilbert spaces, use only the derivative
  of the gradient at the point, and give quadratic growth and strict minimality.
* Mathlib has Newton's method only for polynomials (`Polynomial.newtonMap`) and no Kantorovich
  theorem; on 2026-11-30 no Mathlib PR mentioned "Kantorovich" except the closed PR #15212
  (fundamental theorem of calculus in Banach spaces), and optlib has no Newton method. Nothing is
  adapted from other libraries.

## References

* [L. V. Kantorovich, G. P. Akilov, *Functional Analysis*][KantorovichAkilov1982], 2nd ed., Pergamon
  1982, Chapter XVIII.
* [J. M. Ortega, W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*][OrtegaRheinboldt1970], Academic Press 1970, Theorems 10.2.2 and 12.6.2.
* [J. M. Ortega, *The Newton–Kantorovich theorem*][Ortega1968], Amer. Math. Monthly 75 (1968),
  658–660.
* [P. Deuflhard, *Newton Methods for Nonlinear Problems: Affine Invariance and Adaptive
  Algorithms*][Deuflhard], Springer 2004, Chapter 2.
* [J. F. Traub, H. Woźniakowski, *Convergence and complexity of Newton iteration for operator
  equations*][TW], J. ACM 26 (1979), 250–258, Theorem 2.1 and Corollary 2.1.
* [W. C. Rheinboldt, *An adaptive continuation process for solving systems of nonlinear
  equations*][Rheinboldt1978], Banach Center Publ. 3 (1978), 129–142.

## Tags

Newton's method, Kantorovich theorem, majorant, quadratic convergence, affine covariance
-/

@[expose] public section

open Set Filter Topology Metric

namespace ConvexAnalysis

section Scalar

/-- The radius `t⋆ = 2 η / (1 + √(1 - 2 ω η))` of the Kantorovich theorem, the smaller zero of the
majorant `φ t = ω / 2 t² - t + η` for `0 ≤ ω`, `0 ≤ η`, `ω η ≤ 1 / 2`. For `ω ≠ 0` it is
`(1 - √(1 - 2 ω η)) / ω` (`ConvexAnalysis.kantorovichRadius_eq_div`); the form used here is also
right for `ω = 0`, where `t⋆ = η`. -/
noncomputable def kantorovichRadius (ω η : ℝ) : ℝ := 2 * η / (1 + √(1 - 2 * (ω * η)))

/-- The **majorant sequence** of the Kantorovich theorem: Newton's method
`t (k + 1) = t k - φ (t k) / φ' (t k)` for the majorant `φ t = ω / 2 t² - t + η`, from `t 0 = 0`.
Since `φ' t = ω t - 1`, the step is `t (k + 1) = t k + φ (t k) / (1 - ω t k)`. -/
noncomputable def kantorovichSeq (ω η : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => kantorovichSeq ω η k + (ω / 2 * kantorovichSeq ω η k ^ 2 - kantorovichSeq ω η k + η) /
      (1 - ω * kantorovichSeq ω η k)

variable {ω η : ℝ}

/-- The majorant sequence starts at `0`. -/
@[simp] theorem kantorovichSeq_zero : kantorovichSeq ω η 0 = 0 := rfl

/-- The step of the majorant sequence. -/
theorem kantorovichSeq_succ (k : ℕ) : kantorovichSeq ω η (k + 1) = kantorovichSeq ω η k +
    (ω / 2 * kantorovichSeq ω η k ^ 2 - kantorovichSeq ω η k + η) /
      (1 - ω * kantorovichSeq ω η k) := rfl

/-- The majorant sequence is Newton's method for `φ t = ω / 2 t² - t + η`, `φ' t = ω t - 1`. -/
theorem kantorovichSeq_succ_eq_sub_div (k : ℕ) : kantorovichSeq ω η (k + 1) =
    kantorovichSeq ω η k - (ω / 2 * kantorovichSeq ω η k ^ 2 - kantorovichSeq ω η k + η) /
      (ω * kantorovichSeq ω η k - 1) := by
  rw [kantorovichSeq_succ, ← neg_sub (1 : ℝ), div_neg, sub_neg_eq_add]

private theorem sqrt_facts (hω : 0 ≤ ω) (hη : 0 ≤ η) (hh : ω * η ≤ 1 / 2) :
    0 ≤ √(1 - 2 * (ω * η)) ∧ √(1 - 2 * (ω * η)) ≤ 1 ∧
      √(1 - 2 * (ω * η)) ^ 2 = 1 - 2 * (ω * η) := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by nlinarith [mul_nonneg hω hη]),
    Real.sq_sqrt (by linarith)⟩

/-- `t⋆ (1 + r) = 2 η` and `ω t⋆ = 1 - r` with `r = √(1 - 2 ω η)`. -/
private theorem kantorovichRadius_facts (hh : ω * η ≤ 1 / 2) :
    kantorovichRadius ω η * (1 + √(1 - 2 * (ω * η))) = 2 * η ∧
      ω * kantorovichRadius ω η = 1 - √(1 - 2 * (ω * η)) := by
  have hr2 : √(1 - 2 * (ω * η)) ^ 2 = 1 - 2 * (ω * η) := Real.sq_sqrt (by linarith)
  set r := √(1 - 2 * (ω * η))
  have hpos : 0 < 1 + r := by positivity
  refine ⟨div_mul_cancel₀ _ hpos.ne', ?_⟩
  rw [kantorovichRadius, mul_div_assoc', div_eq_iff hpos.ne']
  nlinarith

/-- `1 - ω tₖ = r + ω (t⋆ - tₖ)` with `r = √(1 - 2 ω η)`. -/
private theorem one_sub_mul_eq (hh : ω * η ≤ 1 / 2) (t : ℝ) :
    1 - ω * t = √(1 - 2 * (ω * η)) + ω * (kantorovichRadius ω η - t) := by
  linear_combination -(kantorovichRadius_facts hh).2

/-- The majorant in terms of `s = t⋆ - t`: `φ t = ω / 2 s² + r s`. -/
private theorem majorant_eq (hh : ω * η ≤ 1 / 2) (t : ℝ) :
    ω / 2 * t ^ 2 - t + η = ω / 2 * (kantorovichRadius ω η - t) ^ 2 +
      √(1 - 2 * (ω * η)) * (kantorovichRadius ω η - t) := by
  obtain ⟨e2, e1⟩ := kantorovichRadius_facts hh
  linear_combination (kantorovichRadius ω η / 2 - (kantorovichRadius ω η - t)) * e1 - 1 / 2 * e2

private theorem sub_kantorovichSeq_succ_eq (hh : ω * η ≤ 1 / 2) (k : ℕ)
    (hd : 1 - ω * kantorovichSeq ω η k ≠ 0) :
    kantorovichRadius ω η - kantorovichSeq ω η (k + 1) =
      ω / 2 * (kantorovichRadius ω η - kantorovichSeq ω η k) ^ 2 /
        (1 - ω * kantorovichSeq ω η k) := by
  rw [kantorovichSeq_succ, majorant_eq hh, eq_div_iff hd, sub_add_eq_sub_sub, sub_mul,
    div_mul_cancel₀ _ hd]
  linear_combination (kantorovichRadius ω η - kantorovichSeq ω η k) *
    one_sub_mul_eq hh (kantorovichSeq ω η k)

private theorem kantorovichSeq_aux (hω : 0 ≤ ω) (hη : 0 ≤ η) (hh : ω * η ≤ 1 / 2) (k : ℕ) :
    0 ≤ kantorovichRadius ω η - kantorovichSeq ω η k ∧
      (1 / 2) ^ k ≤ 1 - ω * kantorovichSeq ω η k := by
  obtain ⟨hr0, -, -⟩ := sqrt_facts hω hη hh
  induction k with
  | zero =>
    refine ⟨?_, by simp⟩
    simp only [kantorovichSeq_zero, sub_zero, kantorovichRadius]
    positivity
  | succ k ih =>
    obtain ⟨hs, hd⟩ := ih
    have hdpos : 0 < 1 - ω * kantorovichSeq ω η k := lt_of_lt_of_le (by positivity) hd
    have hrec := sub_kantorovichSeq_succ_eq hh k hdpos.ne'
    have hs' : 0 ≤ kantorovichRadius ω η - kantorovichSeq ω η (k + 1) := by
      rw [hrec]; positivity
    refine ⟨hs', ?_⟩
    rw [one_sub_mul_eq hh, hrec]
    rw [one_sub_mul_eq hh] at hd hdpos ⊢
    set r := √(1 - 2 * (ω * η))
    set s := kantorovichRadius ω η - kantorovichSeq ω η k
    have key : r + ω * (ω / 2 * s ^ 2 / (r + ω * s)) - (r + ω * s) / 2 =
        r ^ 2 / (2 * (r + ω * s)) := by
      field_simp
      ring
    have : 0 ≤ r ^ 2 / (2 * (r + ω * s)) := by positivity
    calc (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k / 2 := by ring
      _ ≤ (r + ω * s) / 2 := by gcongr
      _ ≤ _ := by linarith

section Hyp

variable (hω : 0 ≤ ω) (hη : 0 ≤ η) (hh : ω * η ≤ 1 / 2)
include hω hη hh

/-- The majorant sequence stays below `t⋆`. -/
theorem kantorovichSeq_le_kantorovichRadius (k : ℕ) :
    kantorovichSeq ω η k ≤ kantorovichRadius ω η :=
  sub_nonneg.1 (kantorovichSeq_aux hω hη hh k).1

/-- The majorant sequence is well defined: `φ' (t k) = ω t k - 1 < 0`. -/
theorem one_sub_mul_kantorovichSeq_pos (k : ℕ) : 0 < 1 - ω * kantorovichSeq ω η k :=
  lt_of_lt_of_le (by positivity) (kantorovichSeq_aux hω hη hh k).2

/-- The error recursion of the majorant sequence:
`t⋆ - t (k + 1) = ω / 2 (t⋆ - t k)² / (1 - ω t k)`. -/
theorem kantorovichRadius_sub_kantorovichSeq_succ (k : ℕ) :
    kantorovichRadius ω η - kantorovichSeq ω η (k + 1) =
      ω / 2 * (kantorovichRadius ω η - kantorovichSeq ω η k) ^ 2 /
        (1 - ω * kantorovichSeq ω η k) :=
  sub_kantorovichSeq_succ_eq hh k (one_sub_mul_kantorovichSeq_pos hω hη hh k).ne'

/-- The error of the majorant sequence at least halves in each step. -/
theorem kantorovichRadius_sub_kantorovichSeq_succ_le (k : ℕ) :
    kantorovichRadius ω η - kantorovichSeq ω η (k + 1) ≤
      (kantorovichRadius ω η - kantorovichSeq ω η k) / 2 := by
  rw [kantorovichRadius_sub_kantorovichSeq_succ hω hη hh,
    div_le_div_iff₀ (one_sub_mul_kantorovichSeq_pos hω hη hh k) two_pos,
    one_sub_mul_eq hh]
  have := (kantorovichSeq_aux hω hη hh k).1
  have := (sqrt_facts hω hη hh).1
  nlinarith [mul_nonneg this ‹0 ≤ kantorovichRadius ω η - kantorovichSeq ω η k›]

/-- The majorant sequence is increasing. -/
theorem kantorovichSeq_le_succ (k : ℕ) : kantorovichSeq ω η k ≤ kantorovichSeq ω η (k + 1) := by
  have := kantorovichRadius_sub_kantorovichSeq_succ_le hω hη hh k
  have := (kantorovichSeq_aux hω hη hh k).1
  linarith

/-- The majorant sequence is monotone. -/
theorem monotone_kantorovichSeq : Monotone (kantorovichSeq ω η) :=
  monotone_nat_of_le_succ (kantorovichSeq_le_succ hω hη hh)

/-- The majorant sequence is nonnegative. -/
theorem kantorovichSeq_nonneg (k : ℕ) : 0 ≤ kantorovichSeq ω η k :=
  monotone_kantorovichSeq hω hη hh (Nat.zero_le k)

/-- Linear convergence of the majorant sequence: `t⋆ - t k ≤ t⋆ / 2^k`. -/
theorem kantorovichRadius_sub_kantorovichSeq_le_div_pow (k : ℕ) :
    kantorovichRadius ω η - kantorovichSeq ω η k ≤ kantorovichRadius ω η / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc _ ≤ (kantorovichRadius ω η - kantorovichSeq ω η k) / 2 :=
          kantorovichRadius_sub_kantorovichSeq_succ_le hω hη hh k
      _ ≤ kantorovichRadius ω η / 2 ^ k / 2 := by gcongr
      _ = _ := by ring

/-- The majorant sequence converges to `t⋆`. -/
theorem tendsto_kantorovichSeq :
    Tendsto (kantorovichSeq ω η) atTop (𝓝 (kantorovichRadius ω η)) := by
  have h : Tendsto (fun k : ℕ ↦ kantorovichRadius ω η / 2 ^ k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul
        (kantorovichRadius ω η)
  have h2 : Tendsto (fun k ↦ kantorovichRadius ω η - kantorovichSeq ω η k) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (kantorovichSeq_aux hω hη hh k).1)
      (kantorovichRadius_sub_kantorovichSeq_le_div_pow hω hη hh) h
  have := h2.const_sub (kantorovichRadius ω η)
  simpa using this

/-- Along the majorant sequence, `φ (t (k + 1)) = ω / 2 (t (k + 1) - t k)²`. -/
theorem majorant_kantorovichSeq_succ (k : ℕ) :
    ω / 2 * kantorovichSeq ω η (k + 1) ^ 2 - kantorovichSeq ω η (k + 1) + η =
      ω / 2 * (kantorovichSeq ω η (k + 1) - kantorovichSeq ω η k) ^ 2 := by
  have hd := (one_sub_mul_kantorovichSeq_pos hω hη hh k).ne'
  have h := kantorovichSeq_succ (ω := ω) (η := η) k
  set t := kantorovichSeq ω η k
  set d := 1 - ω * t
  set Δ := kantorovichSeq ω η (k + 1) - t
  have hΔ : (ω / 2 * t ^ 2 - t + η) = d * Δ := by
    simp only [Δ, h]; field_simp; ring
  have : kantorovichSeq ω η (k + 1) = t + Δ := by ring
  rw [this]
  linear_combination hΔ

/-- The majorant is nonnegative along the majorant sequence. -/
theorem majorant_kantorovichSeq_nonneg (k : ℕ) :
    0 ≤ ω / 2 * kantorovichSeq ω η k ^ 2 - kantorovichSeq ω η k + η := by
  cases k with
  | zero => simpa using hη
  | succ k => rw [majorant_kantorovichSeq_succ hω hη hh]; positivity

private theorem pow_mul_kantorovichRadius_sub_le (k : ℕ) :
    2 ^ k * (ω * (kantorovichRadius ω η - kantorovichSeq ω η k)) ≤ (2 * (ω * η)) ^ 2 ^ k := by
  obtain ⟨hr0, hr1, hr2⟩ := sqrt_facts hω hη hh
  induction k with
  | zero =>
    rw [kantorovichSeq_zero, sub_zero, (kantorovichRadius_facts hh).2, pow_zero, pow_zero,
      pow_one, one_mul]
    nlinarith
  | succ k ih =>
    have hd := (kantorovichSeq_aux hω hη hh k).2
    have hdpos := one_sub_mul_kantorovichSeq_pos hω hη hh k
    have hs := (kantorovichSeq_aux hω hη hh k).1
    rw [kantorovichRadius_sub_kantorovichSeq_succ hω hη hh]
    set s := kantorovichRadius ω η - kantorovichSeq ω η k
    set d := 1 - ω * kantorovichSeq ω η k
    have h1 : 1 ≤ 2 ^ k * d := by
      calc (1 : ℝ) = 2 ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
        _ ≤ 2 ^ k * d := by gcongr
    have hv : 0 ≤ 2 ^ k * (ω * s) := by positivity
    calc 2 ^ (k + 1) * (ω * (ω / 2 * s ^ 2 / d)) = (2 ^ k * (ω * s)) ^ 2 / (2 ^ k * d) := by
          field_simp; ring
      _ ≤ (2 ^ k * (ω * s)) ^ 2 / 1 := by gcongr
      _ ≤ ((2 * (ω * η)) ^ 2 ^ k) ^ 2 := by rw [div_one]; gcongr
      _ = (2 * (ω * η)) ^ 2 ^ (k + 1) := by rw [← pow_mul, pow_succ]

/-- **Error bound for the majorant sequence**: `t⋆ - t k ≤ 2 (2 h)^(2^k - 1) η / 2^k` with
`h = ω η`; it is quadratic for `h < 1 / 2` and exact for `h = 1 / 2`. -/
theorem kantorovichRadius_sub_kantorovichSeq_le_pow (k : ℕ) :
    kantorovichRadius ω η - kantorovichSeq ω η k ≤
      2 * (2 * (ω * η)) ^ (2 ^ k - 1) * η / 2 ^ k := by
  rcases hω.eq_or_lt with hω0 | hωpos
  · subst hω0
    cases k with
    | zero => simp [kantorovichRadius]; linarith
    | succ k =>
      rw [kantorovichRadius_sub_kantorovichSeq_succ hω hη hh]
      simp only [zero_div, zero_mul]
      positivity
  · rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hωpos
    have h := pow_mul_kantorovichRadius_sub_le hω hη hh k
    rw [← pow_sub_one_mul (pow_ne_zero k two_ne_zero)] at h
    linarith

/-- `η ≤ t⋆`. -/
theorem le_kantorovichRadius : η ≤ kantorovichRadius ω η := by
  simpa [kantorovichSeq_succ] using kantorovichSeq_le_kantorovichRadius hω hη hh 1

/-- `t⋆ ≤ 2 η`. -/
theorem kantorovichRadius_le : kantorovichRadius ω η ≤ 2 * η := by
  simpa using kantorovichRadius_sub_kantorovichSeq_le_pow hω hη hh 0


/-- A sequence with `ρ (k + 1) ≤ ω / 2 ρ k² / (1 - ω t k)` and `ρ 0 ≤ t⋆` stays below `t⋆ - t k`. -/
private theorem le_sub_of_rec {ρ : ℕ → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (h0 : ρ 0 ≤ kantorovichRadius ω η)
    (hrec : ∀ k, ρ (k + 1) ≤ ω / 2 * ρ k ^ 2 / (1 - ω * kantorovichSeq ω η k)) (k : ℕ) :
    ρ k ≤ kantorovichRadius ω η - kantorovichSeq ω η k := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hpos := one_sub_mul_kantorovichSeq_pos hω hη hh k
    rw [kantorovichRadius_sub_kantorovichSeq_succ hω hη hh]
    refine (hrec k).trans ?_
    have := hρ k
    gcongr

/-- A sequence with `ρ (k + 1) ≤ ω / 2 ρ k² / (1 - ω t k)` and `ω ρ 0 < 1 + √(1 - 2 ω η)`
(that is, `ρ 0 < t⋆⋆` for `ω > 0`) tends to `0`. -/
private theorem tendsto_zero_of_rec {ρ : ℕ → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (h0 : ω * ρ 0 < 1 + √(1 - 2 * (ω * η)))
    (hrec : ∀ k, ρ (k + 1) ≤ ω / 2 * ρ k ^ 2 / (1 - ω * kantorovichSeq ω η k)) :
    Tendsto ρ atTop (𝓝 0) := by
  obtain ⟨hr0, -, -⟩ := sqrt_facts hω hη hh
  set r := √(1 - 2 * (ω * η))
  rcases hω.eq_or_lt with hω0 | hωpos
  · subst hω0
    have h1 : ∀ k, ρ (k + 1) = 0 := fun k ↦ le_antisymm (by simpa using hrec k) (hρ _)
    rw [← tendsto_add_atTop_iff_nat 1]
    simp [h1]
  set l := ω * ρ 0 / (1 + r)
  have hl0 : 0 ≤ l := by have := hρ 0; positivity
  have hl1 : l < 1 := by rw [div_lt_one (by positivity)]; exact h0
  have hR := (kantorovichRadius_facts hh).2
  have key : ∀ k, ω * ρ k ≤
      l ^ 2 ^ k * (ω * (kantorovichRadius ω η - kantorovichSeq ω η k) + 2 * r) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, pow_one, kantorovichSeq_zero, sub_zero, hR, l]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    | succ k ih =>
      have hpos := one_sub_mul_kantorovichSeq_pos hω hη hh k
      have hs := (kantorovichSeq_aux hω hη hh k).1
      rw [kantorovichRadius_sub_kantorovichSeq_succ hω hη hh]
      set s := kantorovichRadius ω η - kantorovichSeq ω η k
      set d := 1 - ω * kantorovichSeq ω η k
      have hd : d = r + ω * s := one_sub_mul_eq hh (kantorovichSeq ω η k)
      have hB : (ω * s + 2 * r) ^ 2 / (2 * d) = ω * (ω / 2 * s ^ 2 / d) + 2 * r := by
        have hne : r + ω * s ≠ 0 := hd ▸ hpos.ne'
        rw [hd]; field_simp; ring
      calc ω * ρ (k + 1) ≤ ω * (ω / 2 * ρ k ^ 2 / d) := by gcongr; exact hrec k
        _ = (ω * ρ k) ^ 2 / (2 * d) := by field_simp
        _ ≤ (l ^ 2 ^ k * (ω * s + 2 * r)) ^ 2 / (2 * d) := by
            have := hρ k
            gcongr
        _ = l ^ 2 ^ (k + 1) * ((ω * s + 2 * r) ^ 2 / (2 * d)) := by
            rw [show 2 ^ (k + 1) = 2 ^ k * 2 by ring, pow_mul]; ring
        _ = _ := by rw [hB]
  have hb : ∀ k, ρ k ≤ l ^ k * ((1 + r) / ω) := by
    intro k
    have hs := (kantorovichSeq_aux hω hη hh k).1
    have hle : ω * (kantorovichRadius ω η - kantorovichSeq ω η k) + 2 * r ≤ 1 + r := by
      have := kantorovichSeq_nonneg hω hη hh k
      nlinarith
    have hpow : l ^ 2 ^ k ≤ l ^ k := pow_le_pow_of_le_one hl0 hl1.le (Nat.lt_two_pow_self).le
    rw [mul_div_assoc', le_div_iff₀ hωpos, mul_comm]
    calc ω * ρ k ≤ l ^ 2 ^ k * (ω * (kantorovichRadius ω η - kantorovichSeq ω η k) + 2 * r) :=
          key k
      _ ≤ l ^ k * (1 + r) := by gcongr
  refine squeeze_zero hρ hb ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl1).mul_const ((1 + r) / ω)

end Hyp

/-- `0 ≤ t⋆`. -/
theorem kantorovichRadius_nonneg (hη : 0 ≤ η) : 0 ≤ kantorovichRadius ω η := by
  unfold kantorovichRadius
  positivity

/-- `t⋆` is a zero of the majorant `φ t = ω / 2 t² - t + η`. -/
theorem majorant_kantorovichRadius (hh : ω * η ≤ 1 / 2) :
    ω / 2 * kantorovichRadius ω η ^ 2 - kantorovichRadius ω η + η = 0 := by
  simpa using majorant_eq hh (kantorovichRadius ω η)

/-- For `ω ≠ 0`, `t⋆ = (1 - √(1 - 2 ω η)) / ω`, the form in the literature. -/
theorem kantorovichRadius_eq_div (hω : ω ≠ 0) (hh : ω * η ≤ 1 / 2) :
    kantorovichRadius ω η = (1 - √(1 - 2 * (ω * η))) / ω := by
  have hr2 : √(1 - 2 * (ω * η)) ^ 2 = 1 - 2 * (ω * η) := Real.sq_sqrt (by linarith)
  have hpos : 0 < 1 + √(1 - 2 * (ω * η)) := by positivity
  rw [kantorovichRadius, div_eq_div_iff hpos.ne' hω]
  linear_combination hr2

end Scalar

section NewtonMap

variable {𝕜 E G G' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup G'] [NormedSpace 𝕜 G']

/-- **Newton's map** `x ↦ x - F'(x)⁻¹ F(x)` for `F : E → G` with derivative `F'`. Where `F' x` is
not invertible, `ContinuousLinearMap.inverse (F' x) = 0` and the map fixes `x`. -/
noncomputable def newtonMap (F : E → G) (F' : E → E →L[𝕜] G) (x : E) : E :=
  x - (F' x).inverse (F x)

/-- The **Newton iterates** `x (k + 1) = x k - F'(x k)⁻¹ F(x k)` from `x 0 = x₀`. -/
noncomputable def newtonSeq (F : E → G) (F' : E → E →L[𝕜] G) (x₀ : E) (k : ℕ) : E :=
  (newtonMap F F')^[k] x₀

variable {F : E → G} {F' : E → E →L[𝕜] G} {x x₀ : E}

/-- The Newton iterates start at `x₀`. -/
@[simp] theorem newtonSeq_zero : newtonSeq F F' x₀ 0 = x₀ := rfl

/-- The Newton iterates are the iterates of Newton's map. -/
theorem newtonSeq_succ (k : ℕ) :
    newtonSeq F F' x₀ (k + 1) = newtonMap F F' (newtonSeq F F' x₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Where `F' x` is invertible, the Newton step `d = newtonMap F F' x - x` solves
`F' x d = - F x`. -/
theorem apply_newtonMap_sub (hx : (F' x).IsInvertible) : F' x (newtonMap F F' x - x) = -F x := by
  simp [newtonMap, hx]

/-- Where `F' x` is invertible, `x` is a fixed point of Newton's map iff `F x = 0`. -/
theorem isFixedPt_newtonMap_iff (hx : (F' x).IsInvertible) :
    Function.IsFixedPt (newtonMap F F') x ↔ F x = 0 := by
  rw [Function.IsFixedPt, newtonMap, sub_eq_self, hx.inverse_apply_eq, map_zero, eq_comm]

/-- **Affine covariance** of Newton's method: replacing `F` by `A ∘ F` for a continuous linear
equivalence `A` does not change Newton's map [Deuflhard, Chapter 2][Deuflhard]. -/
theorem newtonMap_equiv_comp (A : G ≃L[𝕜] G') :
    newtonMap (fun x ↦ A (F x)) (fun x ↦ (A : G →L[𝕜] G').comp (F' x)) = newtonMap F F' := by
  funext x
  simp [newtonMap, ContinuousLinearMap.inverse_equiv_comp]

/-- **Affine covariance** of Newton's method: replacing `F` by `A ∘ F` for a continuous linear
equivalence `A` does not change the Newton iterates. -/
theorem newtonSeq_equiv_comp (A : G ≃L[𝕜] G') :
    newtonSeq (fun x ↦ A (F x)) (fun x ↦ (A : G →L[𝕜] G').comp (F' x)) = newtonSeq F F' := by
  funext x₀ k
  simp [newtonSeq, newtonMap_equiv_comp]

/-- **Banach's perturbation lemma**: in a Banach space, `T` with `‖1 - T‖ < 1` is invertible. -/
theorem isInvertible_of_norm_one_sub_lt [CompleteSpace E] {T : E →L[𝕜] E} (hT : ‖1 - T‖ < 1) :
    T.IsInvertible := by
  obtain ⟨u, hu⟩ : IsUnit T := by simpa using isUnit_one_sub_of_norm_lt_one hT
  exact ⟨ContinuousLinearEquiv.unitsEquiv 𝕜 E u, by ext; simp [← hu]⟩

/-- **Banach's perturbation lemma**: in a Banach space, `‖T⁻¹‖ ≤ 1 / (1 - ‖1 - T‖)` when
`‖1 - T‖ < 1`. -/
theorem norm_inverse_le_of_norm_one_sub_lt [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : ‖1 - T‖ < 1) : ‖T.inverse‖ ≤ (1 - ‖1 - T‖)⁻¹ := by
  have h := geom_series_eq_inverse (1 - T) hT
  rw [sub_sub_cancel, ContinuousLinearMap.ringInverse_eq_inverse] at h
  rw [← h]
  refine (tsum_geometric_le_of_norm_lt_one _ hT).trans ?_
  have : ‖(1 : E →L[𝕜] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith

/-- **Banach's perturbation lemma** for a perturbation of an invertible `A`: if
`‖A⁻¹‖ ≤ β` and `β ‖B - A‖ ≤ θ < 1`, then `B` is invertible with `‖B⁻¹‖ ≤ β / (1 - θ)`. -/
theorem isInvertible_and_norm_inverse_le [CompleteSpace E] {A B : E →L[𝕜] E}
    (hA : A.IsInvertible) {β θ : ℝ} (hβ : ‖A.inverse‖ ≤ β) (hθ : β * ‖B - A‖ ≤ θ)
    (hθ1 : θ < 1) : B.IsInvertible ∧ ‖B.inverse‖ ≤ β / (1 - θ) := by
  set T := A.inverse ∘L B
  have hT : 1 - T = A.inverse ∘L (A - B) := by
    rw [ContinuousLinearMap.comp_sub, hA.inverse_comp_self]
    rfl
  have h1 : ‖1 - T‖ ≤ θ := by
    rw [hT]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_trans ?_ hθ)
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hβ (norm_nonneg _)
  have h2 : ‖1 - T‖ < 1 := h1.trans_lt hθ1
  have hTi := isInvertible_of_norm_one_sub_lt h2
  have hB : B = A ∘L T := by
    rw [← ContinuousLinearMap.comp_assoc, hA.self_comp_inverse, ContinuousLinearMap.id_comp]
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  refine ⟨hB ▸ hA.comp hTi, ?_⟩
  rw [hB, hA.inverse_comp_of_left]
  calc ‖T.inverse ∘L A.inverse‖ ≤ ‖T.inverse‖ * ‖A.inverse‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - θ)⁻¹ * β := by
        refine mul_le_mul ((norm_inverse_le_of_norm_one_sub_lt h2).trans ?_) hβ
          (norm_nonneg _) (by have : 0 < 1 - θ := by linarith
                              positivity)
        exact inv_anti₀ (by linarith) (by linarith)
    _ = β / (1 - θ) := by rw [div_eq_inv_mul]

end NewtonMap

section Remainder

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {F : E → G} {F' : E → E →L[ℝ] G} {D : Set E} {a b : E} {ω : ℝ}

/-- The linearization error of `F` on a segment where `F'` is `ω`-Lipschitz at `a`:
`‖F b - F a - F' a (b - a)‖ ≤ ω / 2 ‖b - a‖²`. -/
theorem norm_sub_sub_apply_le_of_segment_subset (hab : segment ℝ a b ⊆ D)
    (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
    (hL : ∀ x ∈ segment ℝ a b, ‖F' x - F' a‖ ≤ ω * ‖x - a‖) :
    ‖F b - F a - F' a (b - a)‖ ≤ ω / 2 * ‖b - a‖ ^ 2 := by
  set d := b - a
  have hp : ∀ s ∈ Icc (0 : ℝ) 1, a + s • d ∈ segment ℝ a b := fun s hs ↦ by
    rw [segment_eq_image']
    exact ⟨s, hs, rfl⟩
  set g : ℝ → G := fun s ↦ F (a + s • d) - F a - s • F' a d
  have hg : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g (F' (a + s • d) d - F' a d) (Icc 0 1) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ a + s • d) d (Icc 0 1) s := by
      simpa using (((hasDerivAt_id s).smul_const d).const_add a).hasDerivWithinAt
    have h2 := (hF _ (hab (hp s hs))).comp_hasDerivWithinAt s h1 (fun t ht ↦ hab (hp t ht))
    have h3 : HasDerivWithinAt (fun s : ℝ ↦ s • F' a d) (F' a d) (Icc 0 1) s := by
      simpa using ((hasDerivAt_id s).smul_const (F' a d)).hasDerivWithinAt
    exact (h2.sub_const (F a)).sub h3
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := g) (f' := fun s ↦ F' (a + s • d) d - F' a d)
    (B := fun s ↦ ω / 2 * s ^ 2 * ‖d‖ ^ 2) (B' := fun s ↦ ω * s * ‖d‖ ^ 2)
    (fun s hs ↦ (hg s hs).continuousWithinAt)
    (fun s hs ↦ (hg s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (by simp [g])
    (fun s ↦ by
      have := (((hasDerivAt_pow 2 s).const_mul (ω / 2)).mul_const (‖d‖ ^ 2))
      convert this using 1
      push_cast
      ring)
    (fun s hs ↦ by
      rw [← sub_apply]
      calc ‖(F' (a + s • d) - F' a) d‖ ≤ ‖F' (a + s • d) - F' a‖ * ‖d‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ω * ‖a + s • d - a‖ * ‖d‖ :=
            mul_le_mul_of_nonneg_right (hL _ (hp s (Ico_subset_Icc_self hs))) (norm_nonneg d)
        _ = ω * s * ‖d‖ ^ 2 := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
            ring)
    (right_mem_Icc.2 zero_le_one)
  simpa [g, d] using key

/-- The linearization error of a map `F` with an `ω`-Lipschitz derivative `F'`:
`‖F (x + h) - F x - F' x h‖ ≤ ω / 2 ‖h‖²`. This is
`ConvexAnalysis.norm_sub_sub_apply_le_of_segment_subset` for `D = univ`. -/
theorem norm_sub_sub_apply_le_of_lipschitz (hF : ∀ x, HasFDerivAt F (F' x) x)
    (hL : ∀ x y, ‖F' x - F' y‖ ≤ ω * ‖x - y‖) (x h : E) :
    ‖F (x + h) - F x - F' x h‖ ≤ ω / 2 * ‖h‖ ^ 2 := by
  simpa using norm_sub_sub_apply_le_of_segment_subset (subset_univ (segment ℝ x (x + h)))
    (fun y _ ↦ (hF y).hasFDerivWithinAt) (fun y _ ↦ hL y x)

/-- **The secant error near a point, for a modulus of continuity of the derivative there**: if
`F` has the derivative `F' y` at every `y ∈ ball x⋆ ρ` and `‖F' y - F' x⋆‖ ≤ ω ‖y - x⋆‖` there,
with `ω` monotone on `[0, ∞)`, then for `a, b ∈ ball x⋆ ρ`,
`‖F b - F a - F' x⋆ (b - a)‖ ≤ ω (max ‖a - x⋆‖ ‖b - x⋆‖) ‖b - a‖`. -/
theorem norm_sub_sub_apply_le_of_monotoneOn {xs : E} {ρ : ℝ} {ω : ℝ → ℝ}
    (hF : ∀ y ∈ ball xs ρ, HasFDerivAt F (F' y) y)
    (hω : ∀ y ∈ ball xs ρ, ‖F' y - F' xs‖ ≤ ω ‖y - xs‖) (hωm : MonotoneOn ω (Ici 0))
    (ha : a ∈ ball xs ρ) (hb : b ∈ ball xs ρ) :
    ‖F b - F a - F' xs (b - a)‖ ≤ ω (max ‖a - xs‖ ‖b - xs‖) * ‖b - a‖ := by
  set r := max ‖a - xs‖ ‖b - xs‖
  have hseg : segment ℝ a b ⊆ ball xs ρ := (convex_ball xs ρ).segment_subset ha hb
  have hseg' : segment ℝ a b ⊆ closedBall xs r := (convex_closedBall xs r).segment_subset
    (by rw [mem_closedBall, dist_eq_norm]; exact le_max_left _ _)
    (by rw [mem_closedBall, dist_eq_norm]; exact le_max_right _ _)
  have h := (convex_segment a b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z ↦ F z - F' xs z) (f' := fun z ↦ F' z - F' xs) (C := ω r)
    (fun z hz ↦ ((hF z (hseg hz)).sub (F' xs).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz ↦ by
      have h2 : ‖z - xs‖ ≤ r := by
        have := hseg' hz
        rwa [mem_closedBall, dist_eq_norm] at this
      exact (hω z (hseg hz)).trans (hωm (norm_nonneg _) ((norm_nonneg _).trans h2) h2))
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  have e : F b - F a - F' xs (b - a) = (F b - F' xs b) - (F a - F' xs a) := by
    rw [map_sub]
    abel
  rw [e]
  exact h

/-- **The secant error near a point at which the derivative is Lipschitz** ([NW, (6.54)][NW]
before the change of variables): if `F` has the derivative `F' y` at every `y ∈ ball x⋆ ρ` and
`‖F' y - F' x⋆‖ ≤ L ‖y - x⋆‖` there (NW's Assumption 6.2 for `F = ∇f`), then for
`a, b ∈ ball x⋆ ρ`, `‖F b - F a - F' x⋆ (b - a)‖ ≤ |L| max (‖a - x⋆‖, ‖b - x⋆‖) ‖b - a‖`. -/
theorem norm_sub_sub_apply_le_of_norm_sub_le {xs : E} {ρ L : ℝ}
    (hF : ∀ y ∈ ball xs ρ, HasFDerivAt F (F' y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖F' y - F' xs‖ ≤ L * ‖y - xs‖) (ha : a ∈ ball xs ρ)
    (hb : b ∈ ball xs ρ) :
    ‖F b - F a - F' xs (b - a)‖ ≤ |L| * max ‖a - xs‖ ‖b - xs‖ * ‖b - a‖ :=
  norm_sub_sub_apply_le_of_monotoneOn (ω := fun t ↦ |L| * t) hF
    (fun y hy ↦ (hL y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)))
    (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h (abs_nonneg L)) ha hb

end Remainder

section Normalized

/-! ### The theorem for `F'(x₀) = 1`

The general statements reduce to this case by affine covariance. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : E → E} {F' : E → E →L[ℝ] E} {x₀ : E} {D : Set E} {ω η : ℝ}

section Hyp

variable (hF₀ : F' x₀ = 1) (hη : ‖F x₀‖ ≤ η) (hω : 0 ≤ ω) (hh : ω * η ≤ 1 / 2)
  (hD : closedBall x₀ (kantorovichRadius ω η) ⊆ D)
  (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
  (hL : ∀ x ∈ D, ∀ y ∈ D, ‖F' x - F' y‖ ≤ ω * ‖x - y‖)

include hF₀ hη hω hh hD hL in
/-- At a point `x` with `‖x - x₀‖ ≤ t k`, `F' x` is invertible with
`‖F'(x)⁻¹‖ ≤ 1 / (1 - ω t k)`. -/
private theorem isInvertible_aux {x : E} {k : ℕ} (hx : ‖x - x₀‖ ≤ kantorovichSeq ω η k) :
    (F' x).IsInvertible ∧ ‖(F' x).inverse‖ ≤ (1 - ω * kantorovichSeq ω η k)⁻¹ := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hxD : x ∈ D := hD (mem_closedBall_iff_norm.2
    (hx.trans (kantorovichSeq_le_kantorovichRadius hω hη0 hh k)))
  have hx₀D : x₀ ∈ D := hD (mem_closedBall_self (kantorovichRadius_nonneg hη0))
  have hpos := one_sub_mul_kantorovichSeq_pos hω hη0 hh k
  have h1 : ‖1 - F' x‖ ≤ ω * kantorovichSeq ω η k := by
    rw [← hF₀]
    calc ‖F' x₀ - F' x‖ ≤ ω * ‖x₀ - x‖ := hL _ hx₀D _ hxD
      _ ≤ ω * kantorovichSeq ω η k := by rw [norm_sub_rev]; gcongr
  have h2 : ‖1 - F' x‖ < 1 := by linarith
  refine ⟨isInvertible_of_norm_one_sub_lt h2,
    (norm_inverse_le_of_norm_one_sub_lt h2).trans (inv_anti₀ hpos (by linarith))⟩

include hF₀ hη hω hh hD hL in
/-- One Newton step from a point `x` with `‖x - x₀‖ ≤ t k` and `‖F x‖ ≤ φ (t k)`. -/
private theorem step_aux {x : E} {k : ℕ} (hx : ‖x - x₀‖ ≤ kantorovichSeq ω η k)
    (hFx : ‖F x‖ ≤ ω / 2 * kantorovichSeq ω η k ^ 2 - kantorovichSeq ω η k + η) :
    ‖newtonMap F F' x - x‖ ≤ kantorovichSeq ω η (k + 1) - kantorovichSeq ω η k := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  obtain ⟨-, hnorm⟩ := isInvertible_aux hF₀ hη hω hh hD hL hx
  have hpos := one_sub_mul_kantorovichSeq_pos hω hη0 hh k
  rw [newtonMap, sub_sub_cancel_left, norm_neg]
  calc ‖(F' x).inverse (F x)‖ ≤ ‖(F' x).inverse‖ * ‖F x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 - ω * kantorovichSeq ω η k)⁻¹ *
          (ω / 2 * kantorovichSeq ω η k ^ 2 - kantorovichSeq ω η k + η) :=
        mul_le_mul hnorm hFx (norm_nonneg _) (inv_nonneg.2 hpos.le)
    _ = kantorovichSeq ω η (k + 1) - kantorovichSeq ω η k := by
        rw [kantorovichSeq_succ]; ring

include hF₀ hη hω hh hD hF hL in
/-- The induction behind the theorem: `‖x k - x₀‖ ≤ t k` and `‖F (x k)‖ ≤ φ (t k)`. -/
private theorem newtonSeq_aux (k : ℕ) :
    ‖newtonSeq F F' x₀ k - x₀‖ ≤ kantorovichSeq ω η k ∧
      ‖F (newtonSeq F F' x₀ k)‖ ≤
        ω / 2 * kantorovichSeq ω η k ^ 2 - kantorovichSeq ω η k + η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  induction k with
  | zero => simpa using hη
  | succ k ih =>
    obtain ⟨hx, hFx⟩ := ih
    set x := newtonSeq F F' x₀ k
    set t := kantorovichSeq ω η
    obtain ⟨hinv, -⟩ := isInvertible_aux hF₀ hη hω hh hD hL hx
    have hstep : ‖newtonSeq F F' x₀ (k + 1) - x‖ ≤ t (k + 1) - t k := by
      rw [newtonSeq_succ]; exact step_aux hF₀ hη hω hh hD hL hx hFx
    have hx' : ‖newtonSeq F F' x₀ (k + 1) - x₀‖ ≤ t (k + 1) := by
      calc _ ≤ ‖newtonSeq F F' x₀ (k + 1) - x‖ + ‖x - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ t (k + 1) := by linarith
    refine ⟨hx', ?_⟩
    have hball : closedBall x₀ (t (k + 1)) ⊆ D :=
      (closedBall_subset_closedBall (kantorovichSeq_le_kantorovichRadius hω hη0 hh _)).trans hD
    have hxb : x ∈ closedBall x₀ (t (k + 1)) := mem_closedBall_iff_norm.2
      (hx.trans (kantorovichSeq_le_succ hω hη0 hh k))
    have hseg : segment ℝ x (newtonSeq F F' x₀ (k + 1)) ⊆ D :=
      ((convex_closedBall x₀ _).segment_subset hxb (mem_closedBall_iff_norm.2 hx')).trans hball
    have hrem := norm_sub_sub_apply_le_of_segment_subset hseg hF
      (fun z hz ↦ hL z (hseg hz) x (hball hxb))
    have happ : F' x (newtonSeq F F' x₀ (k + 1) - x) = -F x := by
      rw [newtonSeq_succ]; exact apply_newtonMap_sub hinv
    rw [happ, sub_neg_eq_add, sub_add_cancel] at hrem
    rw [majorant_kantorovichSeq_succ hω hη0 hh]
    refine hrem.trans ?_
    gcongr

include hF₀ hη hω hh hD hF hL in
private theorem norm_newtonSeq_succ_sub_aux (k : ℕ) :
    ‖newtonSeq F F' x₀ (k + 1) - newtonSeq F F' x₀ k‖ ≤
      kantorovichSeq ω η (k + 1) - kantorovichSeq ω η k := by
  obtain ⟨hx, hFx⟩ := newtonSeq_aux hF₀ hη hω hh hD hF hL k
  rw [newtonSeq_succ]
  exact step_aux hF₀ hη hω hh hD hL hx hFx

include hF₀ hη hω hh hD hF hL in
private theorem dist_newtonSeq_le_aux {n m : ℕ} (hnm : n ≤ m) :
    dist (newtonSeq F F' x₀ n) (newtonSeq F F' x₀ m) ≤
      kantorovichSeq ω η m - kantorovichSeq ω η n := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have := norm_newtonSeq_succ_sub_aux hF₀ hη hω hh hD hF hL m
    rw [← dist_eq_norm] at this
    linarith [dist_triangle (newtonSeq F F' x₀ n) (newtonSeq F F' x₀ m) (newtonSeq F F' x₀ (m + 1)),
      dist_comm (newtonSeq F F' x₀ (m + 1)) (newtonSeq F F' x₀ m)]

include hF₀ hη hω hh hD hF hL in
private theorem exists_tendsto_aux : ∃ x', Tendsto (newtonSeq F F' x₀) atTop (𝓝 x') := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0'
    (fun n ↦ kantorovichRadius ω η - kantorovichSeq ω η n) (fun n m hnm ↦ ?_) ?_)
  · linarith [dist_newtonSeq_le_aux hF₀ hη hω hh hD hF hL hnm,
      kantorovichSeq_le_kantorovichRadius hω hη0 hh m]
  · simpa using (tendsto_kantorovichSeq hω hη0 hh).const_sub (kantorovichRadius ω η)

variable {x' : E} (hx' : Tendsto (newtonSeq F F' x₀) atTop (𝓝 x'))

include hF₀ hη hω hh hD hF hL hx' in
private theorem norm_sub_newtonSeq_le_aux (k : ℕ) :
    ‖x' - newtonSeq F F' x₀ k‖ ≤ kantorovichRadius ω η - kantorovichSeq ω η k := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  rw [← dist_eq_norm, dist_comm]
  refine le_of_tendsto (tendsto_const_nhds.dist hx') ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  linarith [dist_newtonSeq_le_aux hF₀ hη hω hh hD hF hL hm,
    kantorovichSeq_le_kantorovichRadius hω hη0 hh m]

include hF₀ hη hω hh hD hF hL hx' in
private theorem apply_eq_zero_aux : F x' = 0 := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hx'D : x' ∈ D := hD (mem_closedBall_iff_norm.2 (by
    simpa using norm_sub_newtonSeq_le_aux hF₀ hη hω hh hD hF hL hx' 0))
  have hxD : ∀ k, newtonSeq F F' x₀ k ∈ D := fun k ↦ hD (mem_closedBall_iff_norm.2
    ((newtonSeq_aux hF₀ hη hω hh hD hF hL k).1.trans
      (kantorovichSeq_le_kantorovichRadius hω hη0 hh k)))
  have h1 : Tendsto (fun k ↦ F (newtonSeq F F' x₀ k)) atTop (𝓝 (F x')) :=
    ((hF x' hx'D).continuousWithinAt.tendsto).comp
      (tendsto_nhdsWithin_iff.2 ⟨hx', Eventually.of_forall hxD⟩)
  have hφ : Tendsto (fun k ↦ ω / 2 * kantorovichSeq ω η k ^ 2 - kantorovichSeq ω η k + η) atTop
      (𝓝 0) := by
    have ht := tendsto_kantorovichSeq hω hη0 hh
    rw [← majorant_kantorovichRadius hh]
    exact (((ht.pow 2).const_mul (ω / 2)).sub ht).add_const η
  have h2 : Tendsto (fun k ↦ F (newtonSeq F F' x₀ k)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ (newtonSeq_aux hF₀ hη hω hh hD hF hL k).2) hφ
  exact tendsto_nhds_unique h1 h2

include hF₀ hη hω hh hD hF hL hx' in
private theorem eq_aux (hDc : Convex ℝ D) {y : E} (hyD : y ∈ D) (hFy : F y = 0)
    (hy : ‖y - x₀‖ ≤ kantorovichRadius ω η ∨ ω * ‖y - x₀‖ < 1 + √(1 - 2 * (ω * η))) :
    y = x' := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  set ρ : ℕ → ℝ := fun k ↦ ‖y - newtonSeq F F' x₀ k‖
  have hrec : ∀ k, ρ (k + 1) ≤ ω / 2 * ρ k ^ 2 / (1 - ω * kantorovichSeq ω η k) := by
    intro k
    obtain ⟨hx, -⟩ := newtonSeq_aux hF₀ hη hω hh hD hF hL k
    obtain ⟨hinv, hnorm⟩ := isInvertible_aux hF₀ hη hω hh hD hL hx
    have hpos := one_sub_mul_kantorovichSeq_pos hω hη0 hh k
    set x := newtonSeq F F' x₀ k
    have hxD : x ∈ D := hD (mem_closedBall_iff_norm.2
      (hx.trans (kantorovichSeq_le_kantorovichRadius hω hη0 hh k)))
    have hseg : segment ℝ x y ⊆ D := hDc.segment_subset hxD hyD
    have hrem := norm_sub_sub_apply_le_of_segment_subset hseg hF
      (fun z hz ↦ hL z (hseg hz) x hxD)
    have happ : F' x (newtonSeq F F' x₀ (k + 1) - x) = -F x := by
      rw [newtonSeq_succ]; exact apply_newtonMap_sub hinv
    have heq : y - newtonSeq F F' x₀ (k + 1) = (F' x).inverse (-(F y - F x - F' x (y - x))) := by
      rw [eq_comm, hinv.inverse_apply_eq,
        show y - newtonSeq F F' x₀ (k + 1) = (y - x) - (newtonSeq F F' x₀ (k + 1) - x) by abel,
        map_sub (F' x) (y - x), happ, hFy]
      abel
    simp only [ρ]
    rw [heq]
    calc _ ≤ ‖(F' x).inverse‖ * ‖-(F y - F x - F' x (y - x))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 - ω * kantorovichSeq ω η k)⁻¹ * (ω / 2 * ‖y - x‖ ^ 2) := by
          rw [norm_neg]
          exact mul_le_mul hnorm hrem (norm_nonneg _) (inv_nonneg.2 hpos.le)
      _ = _ := by ring
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    rcases hy with hy | hy
    · have hle := le_sub_of_rec hω hη0 hh (ρ := ρ) (fun k ↦ norm_nonneg _) (by simpa [ρ] using hy)
        hrec
      refine squeeze_zero (fun k ↦ norm_nonneg _) hle ?_
      simpa using (tendsto_kantorovichSeq hω hη0 hh).const_sub (kantorovichRadius ω η)
    · exact tendsto_zero_of_rec hω hη0 hh (ρ := ρ) (fun k ↦ norm_nonneg _) (by simpa [ρ] using hy)
        hrec
  have : Tendsto (newtonSeq F F' x₀) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [ρ, norm_sub_rev] using hρ
  exact tendsto_nhds_unique this hx'

end Hyp

/-- One Newton step near a zero `xs` with `F' xs = 1`. -/
private theorem local_aux {xs : E} {ρ : ℝ} (hF₀ : F' xs = 1) (hFs : F xs = 0) (hω : 0 ≤ ω)
    (hD : closedBall xs ρ ⊆ D) (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ‖F' x - F' y‖ ≤ ω * ‖x - y‖) (hρ : ω * ρ < 1) {x : E}
    (hx : x ∈ closedBall xs ρ) :
    (F' x).IsInvertible ∧
      ‖newtonMap F F' x - xs‖ ≤ ω * ‖x - xs‖ ^ 2 / (2 * (1 - ω * ‖x - xs‖)) := by
  have hxD := hD hx
  have hρ0 : 0 ≤ ρ := dist_nonneg.trans (mem_closedBall.1 hx)
  have hsD := hD (mem_closedBall_self hρ0)
  have he : ‖x - xs‖ ≤ ρ := mem_closedBall_iff_norm.1 hx
  have h1 : ‖1 - F' x‖ ≤ ω * ‖x - xs‖ := by
    rw [← hF₀, norm_sub_rev]; exact hL _ hxD _ hsD
  have hlt : ω * ‖x - xs‖ < 1 := lt_of_le_of_lt (by gcongr) hρ
  have h2 : ‖1 - F' x‖ < 1 := h1.trans_lt hlt
  have hinv := isInvertible_of_norm_one_sub_lt h2
  have hnorm : ‖(F' x).inverse‖ ≤ (1 - ω * ‖x - xs‖)⁻¹ :=
    (norm_inverse_le_of_norm_one_sub_lt h2).trans (inv_anti₀ (by linarith) (by linarith))
  refine ⟨hinv, ?_⟩
  have hseg : segment ℝ x xs ⊆ D := ((convex_closedBall xs ρ).segment_subset hx
    (mem_closedBall_self hρ0)).trans hD
  have hrem := norm_sub_sub_apply_le_of_segment_subset hseg hF (fun z hz ↦ hL z (hseg hz) x hxD)
  have heq : newtonMap F F' x - xs = (F' x).inverse (F xs - F x - F' x (xs - x)) := by
    rw [eq_comm, hinv.inverse_apply_eq,
      show newtonMap F F' x - xs = (newtonMap F F' x - x) - (xs - x) by abel,
      map_sub (F' x) (newtonMap F F' x - x), apply_newtonMap_sub hinv, hFs]
    abel
  rw [heq]
  calc _ ≤ ‖(F' x).inverse‖ * ‖F xs - F x - F' x (xs - x)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 - ω * ‖x - xs‖)⁻¹ * (ω / 2 * ‖xs - x‖ ^ 2) :=
        mul_le_mul hnorm hrem (norm_nonneg _) (inv_nonneg.2 (by linarith))
    _ = _ := by rw [norm_sub_rev]; field_simp

end Normalized

section Kantorovich

/-! ### The Newton–Kantorovich theorem -/

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → G} {F' : E → E →L[ℝ] G} {x₀ : E} {D : Set E} {ω η : ℝ}

/-- The reduction to `F' x₀ = 1`: replace `F` by `F'(x₀)⁻¹ ∘ F`. -/
private theorem normalize_aux (hA : (F' x₀).IsInvertible) (hη : ‖(F' x₀).inverse (F x₀)‖ ≤ η)
    (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ‖(F' x₀).inverse ∘L (F' x - F' y)‖ ≤ ω * ‖x - y‖) :
    ∃ A : G ≃L[ℝ] E, (A : G →L[ℝ] E) ∘L F' x₀ = 1 ∧ ‖A (F x₀)‖ ≤ η ∧
      (∀ x ∈ D, HasFDerivWithinAt (fun x ↦ A (F x)) ((A : G →L[ℝ] E) ∘L F' x) D x) ∧
      ∀ x ∈ D, ∀ y ∈ D,
        ‖(A : G →L[ℝ] E) ∘L F' x - (A : G →L[ℝ] E) ∘L F' y‖ ≤ ω * ‖x - y‖ := by
  obtain ⟨B, hB⟩ := hA
  have hinv : (F' x₀).inverse = (B.symm : G →L[ℝ] E) := by
    rw [← hB, ContinuousLinearMap.inverse_equiv]
  rw [hinv] at hη hL
  refine ⟨B.symm, ?_, hη, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [← hB, ContinuousLinearEquiv.coe_symm_comp_coe, ContinuousLinearMap.one_def]
  · exact (B.symm : G →L[ℝ] E).hasFDerivAt.comp_hasFDerivWithinAt x (hF x hx)
  · rw [← ContinuousLinearMap.comp_sub]
    exact hL x hx y hy

section Hyp

variable [CompleteSpace E]
  (hA : (F' x₀).IsInvertible) (hη : ‖(F' x₀).inverse (F x₀)‖ ≤ η) (hω : 0 ≤ ω)
  (hh : ω * η ≤ 1 / 2) (hD : closedBall x₀ (kantorovichRadius ω η) ⊆ D)
  (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
  (hL : ∀ x ∈ D, ∀ y ∈ D, ‖(F' x₀).inverse ∘L (F' x - F' y)‖ ≤ ω * ‖x - y‖)

include hA hη hω hh hD hF hL

/-- Under the hypotheses of the Kantorovich theorem, `‖x k - x₀‖ ≤ t k`. -/
theorem norm_newtonSeq_sub_le_kantorovichSeq (k : ℕ) :
    ‖newtonSeq F F' x₀ k - x₀‖ ≤ kantorovichSeq ω η k := by
  obtain ⟨A, h1, h2, h3, h4⟩ := normalize_aux hA hη hF hL
  simpa [newtonSeq_equiv_comp] using (newtonSeq_aux h1 h2 hω hh hD h3 h4 k).1

/-- Under the hypotheses of the Kantorovich theorem, the Newton iterates stay in
`closedBall x₀ t⋆`. -/
theorem newtonSeq_mem_closedBall (k : ℕ) :
    newtonSeq F F' x₀ k ∈ closedBall x₀ (kantorovichRadius ω η) :=
  mem_closedBall_iff_norm.2 ((norm_newtonSeq_sub_le_kantorovichSeq hA hη hω hh hD hF hL k).trans
    (kantorovichSeq_le_kantorovichRadius hω ((norm_nonneg _).trans hη) hh k))

/-- Under the hypotheses of the Kantorovich theorem, the Newton iterates are defined: `F'` is
invertible at every iterate. -/
theorem isInvertible_newtonSeq (k : ℕ) : (F' (newtonSeq F F' x₀ k)).IsInvertible := by
  obtain ⟨A, h1, h2, h3, h4⟩ := normalize_aux hA hη hF hL
  have h := (isInvertible_aux (F := fun x ↦ A (F x)) h1 h2 hω hh hD h4
    (newtonSeq_aux h1 h2 hω hh hD h3 h4 k).1).1
  rw [newtonSeq_equiv_comp] at h
  exact ContinuousLinearMap.isInvertible_equiv_comp.1 h

/-- Under the hypotheses of the Kantorovich theorem, the majorant sequence bounds the Newton
steps: `‖x (k + 1) - x k‖ ≤ t (k + 1) - t k`. -/
theorem norm_newtonSeq_succ_sub_le (k : ℕ) :
    ‖newtonSeq F F' x₀ (k + 1) - newtonSeq F F' x₀ k‖ ≤
      kantorovichSeq ω η (k + 1) - kantorovichSeq ω η k := by
  obtain ⟨A, h1, h2, h3, h4⟩ := normalize_aux hA hη hF hL
  simpa [newtonSeq_equiv_comp] using norm_newtonSeq_succ_sub_aux h1 h2 hω hh hD h3 h4 k

/-- Under the hypotheses of the Kantorovich theorem, the Newton iterates converge. -/
theorem exists_tendsto_newtonSeq : ∃ x', Tendsto (newtonSeq F F' x₀) atTop (𝓝 x') := by
  obtain ⟨A, h1, h2, h3, h4⟩ := normalize_aux hA hη hF hL
  simpa [newtonSeq_equiv_comp] using exists_tendsto_aux h1 h2 hω hh hD h3 h4

variable {x' : E} (hx' : Tendsto (newtonSeq F F' x₀) atTop (𝓝 x'))
include hx'

/-- Under the hypotheses of the Kantorovich theorem, the limit `x'` of the Newton iterates
satisfies the majorant bound `‖x' - x k‖ ≤ t⋆ - t k`. -/
theorem norm_sub_newtonSeq_le (k : ℕ) :
    ‖x' - newtonSeq F F' x₀ k‖ ≤ kantorovichRadius ω η - kantorovichSeq ω η k := by
  obtain ⟨A, h1, h2, h3, h4⟩ := normalize_aux hA hη hF hL
  rw [← newtonSeq_equiv_comp A] at hx' ⊢
  exact norm_sub_newtonSeq_le_aux h1 h2 hω hh hD h3 h4 hx' k

/-- Under the hypotheses of the Kantorovich theorem, the limit of the Newton iterates is a zero
of `F`. -/
theorem apply_eq_zero_of_tendsto_newtonSeq : F x' = 0 := by
  obtain ⟨A, h1, h2, h3, h4⟩ := normalize_aux hA hη hF hL
  rw [← newtonSeq_equiv_comp A] at hx'
  exact A.map_eq_zero_iff.1 (apply_eq_zero_aux h1 h2 hω hh hD h3 h4 hx')

/-- **Error bound** of the Kantorovich theorem: with `h = ω η ≤ 1 / 2`,
`‖x' - x k‖ ≤ 2 (2 h)^(2^k - 1) η / 2^k = (2 h)^(2^k - 1) η / 2^(k - 1)`, quadratic convergence
for `h < 1 / 2`. -/
theorem norm_sub_newtonSeq_le_pow (k : ℕ) :
    ‖x' - newtonSeq F F' x₀ k‖ ≤ 2 * (2 * (ω * η)) ^ (2 ^ k - 1) * η / 2 ^ k :=
  (norm_sub_newtonSeq_le hA hη hω hh hD hF hL hx' k).trans
    (kantorovichRadius_sub_kantorovichSeq_le_pow hω ((norm_nonneg _).trans hη) hh k)

/-- **Error bound** of the Kantorovich theorem in the form `‖x' - x k‖ ≤ (2 h)^(2^k) η / (2^k h)`,
for `0 < h = ω η ≤ 1 / 2`; with `ω = β γ` and `h = α` this is the estimate (5) of
[Ortega–Rheinboldt, Theorem 12.6.2][OrtegaRheinboldt1970]. -/
theorem norm_sub_newtonSeq_le_pow_div (hh₀ : 0 < ω * η) (k : ℕ) :
    ‖x' - newtonSeq F F' x₀ k‖ ≤ (2 * (ω * η)) ^ 2 ^ k * η / (2 ^ k * (ω * η)) := by
  have hω0 : ω ≠ 0 := left_ne_zero_of_mul hh₀.ne'
  convert norm_sub_newtonSeq_le_pow hA hη hω hh hD hF hL hx' k using 1
  rw [← pow_sub_one_mul (pow_ne_zero k two_ne_zero)]
  field_simp

/-- **Uniqueness** in the Kantorovich theorem: on a convex `D`, the limit `x'` of the Newton
iterates is the only zero `y` of `F` with `‖y - x₀‖ ≤ t⋆` or `ω ‖y - x₀‖ < 1 + √(1 - 2 ω η)`,
that is, in `closedBall x₀ t⋆ ∪ ball x₀ t⋆⋆` with `t⋆⋆ = (1 + √(1 - 2 ω η)) / ω` (`t⋆⋆ = ∞` for
`ω = 0`). For `h < 1 / 2` the closed ball of radius `t⋆⋆` would be wrong: for `E = G = ℝ` and
`F = φ` the majorant itself, `t⋆⋆` is a second zero at distance `t⋆⋆` from `x₀ = 0`. -/
theorem eq_of_tendsto_newtonSeq (hDc : Convex ℝ D) {y : E} (hyD : y ∈ D) (hFy : F y = 0)
    (hy : ‖y - x₀‖ ≤ kantorovichRadius ω η ∨ ω * ‖y - x₀‖ < 1 + √(1 - 2 * (ω * η))) :
    y = x' := by
  obtain ⟨A, h1, h2, h3, h4⟩ := normalize_aux hA hη hF hL
  rw [← newtonSeq_equiv_comp A] at hx'
  exact eq_aux h1 h2 hω hh hD h3 h4 hx' hDc hyD (by simp [hFy]) hy

/-- **Uniqueness** in the Kantorovich theorem for `ω > 0`: the limit of the Newton iterates is the
only zero of `F` in `D ∩ (closedBall x₀ t⋆ ∪ ball x₀ t⋆⋆)`, `t⋆⋆ = (1 + √(1 - 2 ω η)) / ω`. -/
theorem eq_of_tendsto_newtonSeq_of_mem_union (hDc : Convex ℝ D) (hω' : 0 < ω) {y : E}
    (hyD : y ∈ D) (hFy : F y = 0)
    (hy : y ∈ closedBall x₀ (kantorovichRadius ω η) ∪ ball x₀ ((1 + √(1 - 2 * (ω * η))) / ω)) :
    y = x' := by
  refine eq_of_tendsto_newtonSeq hA hη hω hh hD hF hL hx' hDc hyD hFy ?_
  rcases hy with hy | hy
  · exact Or.inl (mem_closedBall_iff_norm.1 hy)
  · right
    rw [mem_ball_iff_norm, lt_div_iff₀ hω'] at hy
    linarith

end Hyp

section Local

/-! ### Local quadratic convergence -/

variable [CompleteSpace E] {xs : E} {ρ : ℝ} (hFs : F xs = 0) (hA : (F' xs).IsInvertible)
  (hω : 0 ≤ ω) (hD : closedBall xs ρ ⊆ D) (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
  (hL : ∀ x ∈ D, ∀ y ∈ D, ‖(F' xs).inverse ∘L (F' x - F' y)‖ ≤ ω * ‖x - y‖)
  (hρ : ω * ρ < 2 / 3) (hx₀ : x₀ ∈ closedBall xs ρ)

include hFs hA hω hD hF hL hρ

/-- One Newton step from a point of `closedBall xs ρ`. -/
private theorem local_step_aux {x : E} (hx : x ∈ closedBall xs ρ) :
    (F' x).IsInvertible ∧
      ‖newtonMap F F' x - xs‖ ≤ ω * ‖x - xs‖ ^ 2 / (2 * (1 - ω * ‖x - xs‖)) := by
  obtain ⟨A, h1, -, h3, h4⟩ := normalize_aux (η := ‖(F' xs).inverse (F xs)‖) hA le_rfl hF hL
  have hFs' : A (F xs) = 0 := by simp [hFs]
  have h := local_aux (F := fun x ↦ A (F x)) h1 hFs' hω hD h3 h4 (by linarith) hx
  rw [newtonMap_equiv_comp] at h
  exact ⟨ContinuousLinearMap.isInvertible_equiv_comp.1 h.1, h.2⟩

include hx₀

/-- **Local convergence of Newton's method**, the iterates stay in the ball: let `xs` be a zero
of `F` with `F' xs` invertible and `‖F'(xs)⁻¹ (F' x - F' y)‖ ≤ ω ‖x - y‖` on
`D ⊇ closedBall xs ρ`, `ω ρ < 2 / 3` [TW, Theorem 2.1, Corollary 2.1][TW]. From any
`x₀ ∈ closedBall xs ρ`, the Newton iterates stay in `closedBall xs ρ`. -/
theorem newtonSeq_mem_closedBall_of_mem_closedBall (k : ℕ) :
    newtonSeq F F' x₀ k ∈ closedBall xs ρ := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [newtonSeq_succ, mem_closedBall_iff_norm]
    have he := mem_closedBall_iff_norm.1 ih
    have hpos : 0 < 1 - ω * ‖newtonSeq F F' x₀ k - xs‖ := by
      nlinarith [mul_le_mul_of_nonneg_left he hω]
    refine (local_step_aux hFs hA hω hD hF hL hρ ih).2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he hω, norm_nonneg (newtonSeq F F' x₀ k - xs),
      mul_nonneg hω (norm_nonneg (newtonSeq F F' x₀ k - xs))]

/-- **Local convergence of Newton's method**, the iterates are defined: under the hypotheses of
`ConvexAnalysis.newtonSeq_mem_closedBall_of_mem_closedBall`, `F'` is invertible at every
iterate. -/
theorem isInvertible_newtonSeq_of_mem_closedBall (k : ℕ) :
    (F' (newtonSeq F F' x₀ k)).IsInvertible :=
  (local_step_aux hFs hA hω hD hF hL hρ
    (newtonSeq_mem_closedBall_of_mem_closedBall hFs hA hω hD hF hL hρ hx₀ k)).1

/-- **Local quadratic convergence of Newton's method** [TW, Theorem 2.1][TW]: under the
hypotheses of `ConvexAnalysis.newtonSeq_mem_closedBall_of_mem_closedBall`,
`‖x (k + 1) - xs‖ ≤ ω ‖x k - xs‖² / (2 (1 - ω ‖x k - xs‖))`, which is (2.6) of [TW] with
`A₂ = ω / 2`. -/
theorem norm_newtonSeq_succ_sub_le_of_mem_closedBall (k : ℕ) :
    ‖newtonSeq F F' x₀ (k + 1) - xs‖ ≤
      ω * ‖newtonSeq F F' x₀ k - xs‖ ^ 2 / (2 * (1 - ω * ‖newtonSeq F F' x₀ k - xs‖)) := by
  rw [newtonSeq_succ]
  exact (local_step_aux hFs hA hω hD hF hL hρ
    (newtonSeq_mem_closedBall_of_mem_closedBall hFs hA hω hD hF hL hρ hx₀ k)).2

/-- **Local convergence of Newton's method**, linear rate: under the hypotheses of
`ConvexAnalysis.newtonSeq_mem_closedBall_of_mem_closedBall`, `‖x k - xs‖ ≤ q ^ k ‖x₀ - xs‖` with
`q = ω ρ / (2 (1 - ω ρ)) < 1`, the `q` of [TW, Theorem 2.1][TW] with equality in their (2.3)
(`A₂ Γ = q / (1 + 2 q)`), and (2.5) there. -/
theorem norm_newtonSeq_sub_le_of_mem_closedBall (k : ℕ) :
    ‖newtonSeq F F' x₀ k - xs‖ ≤ (ω * ρ / (2 * (1 - ω * ρ))) ^ k * ‖x₀ - xs‖ := by
  have hρ1 : 0 < 1 - ω * ρ := by linarith
  have hq0 : 0 ≤ ω * ρ / (2 * (1 - ω * ρ)) := by
    have : 0 ≤ ρ := dist_nonneg.trans (mem_closedBall.1 hx₀)
    positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem := newtonSeq_mem_closedBall_of_mem_closedBall hFs hA hω hD hF hL hρ hx₀ k
    have hstep := norm_newtonSeq_succ_sub_le_of_mem_closedBall hFs hA hω hD hF hL hρ hx₀ k
    set e := ‖newtonSeq F F' x₀ k - xs‖
    have he : e ≤ ρ := mem_closedBall_iff_norm.1 hmem
    have he0 : 0 ≤ e := norm_nonneg _
    have hpos : 0 < 1 - ω * e := by nlinarith [mul_le_mul_of_nonneg_left he hω]
    refine hstep.trans ?_
    calc ω * e ^ 2 / (2 * (1 - ω * e)) = ω * e / (2 * (1 - ω * e)) * e := by ring
      _ ≤ ω * ρ / (2 * (1 - ω * ρ)) * e := by
          gcongr
          · nlinarith [mul_le_mul_of_nonneg_left he hω]
      _ ≤ ω * ρ / (2 * (1 - ω * ρ)) * ((ω * ρ / (2 * (1 - ω * ρ))) ^ k * ‖x₀ - xs‖) :=
          mul_le_mul_of_nonneg_left ih hq0
      _ = _ := by ring

/-- **Local convergence of Newton's method** [TW, Theorem 2.1][TW]: under the hypotheses of
`ConvexAnalysis.newtonSeq_mem_closedBall_of_mem_closedBall`, the Newton iterates converge to
`xs`. -/
theorem tendsto_newtonSeq_of_mem_closedBall : Tendsto (newtonSeq F F' x₀) atTop (𝓝 xs) := by
  have hρ1 : 0 < 1 - ω * ρ := by linarith
  have hq0 : 0 ≤ ω * ρ / (2 * (1 - ω * ρ)) := by
    have : 0 ≤ ρ := dist_nonneg.trans (mem_closedBall.1 hx₀)
    positivity
  have hq1 : ω * ρ / (2 * (1 - ω * ρ)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _)
    (norm_newtonSeq_sub_le_of_mem_closedBall hFs hA hω hD hF hL hρ hx₀) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖x₀ - xs‖

end Local

/-- **Uniqueness of a regular zero**: let `xs` be a zero of `F` with `F' xs` invertible and
`‖F'(xs)⁻¹ (F' x - F' y)‖ ≤ ω ‖x - y‖` on `D ⊇ closedBall xs ρ`. If `ω ρ < 2`, then `xs` is the
only zero of `F` in `closedBall xs ρ`. This covers the ball of the local convergence theorem
(`ω ρ < 2 / 3`, `ConvexAnalysis.tendsto_newtonSeq_of_mem_closedBall`). -/
theorem eq_of_mem_closedBall_of_apply_eq_zero {xs : E} {ρ : ℝ} (hFs : F xs = 0)
    (hA : (F' xs).IsInvertible) (hD : closedBall xs ρ ⊆ D)
    (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ‖(F' xs).inverse ∘L (F' x - F' y)‖ ≤ ω * ‖x - y‖) (hρ : ω * ρ < 2)
    {y : E} (hy : y ∈ closedBall xs ρ) (hFy : F y = 0) : y = xs := by
  obtain ⟨A, h1, -, h3, h4⟩ := normalize_aux (η := ‖(F' xs).inverse (F xs)‖) hA le_rfl hF hL
  have hρ0 : 0 ≤ ρ := dist_nonneg.trans (mem_closedBall.1 hy)
  have hsD : xs ∈ D := hD (mem_closedBall_self hρ0)
  have hseg : segment ℝ xs y ⊆ D :=
    ((convex_closedBall xs ρ).segment_subset (mem_closedBall_self hρ0) hy).trans hD
  have hrem := norm_sub_sub_apply_le_of_segment_subset hseg h3
    (fun z hz ↦ h4 z (hseg hz) xs hsD)
  rw [h1] at hrem
  simp only [hFy, hFs, map_zero, sub_zero, zero_sub, norm_neg, one_apply_eq_self] at hrem
  have he : ‖y - xs‖ ≤ ρ := mem_closedBall_iff_norm.1 hy
  have he0 : 0 ≤ ‖y - xs‖ := norm_nonneg _
  by_contra hne
  have hpos : 0 < ‖y - xs‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h2 : 1 ≤ ω / 2 * ‖y - xs‖ := by
    have := hrem.trans_eq (by ring : ω / 2 * ‖y - xs‖ ^ 2 = (ω / 2 * ‖y - xs‖) * ‖y - xs‖)
    nlinarith
  have hω : 0 < ω := by
    by_contra! h
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left he hω.le]

/-- The classical Lipschitz condition `‖F' x - F' y‖ ≤ L ‖x - y‖` with `‖F'(x₀)⁻¹‖ ≤ β` gives the
affine covariant one with `ω = β L`. -/
theorem norm_inverse_comp_sub_le {β L : ℝ} (hβ : ‖(F' x₀).inverse‖ ≤ β)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ‖F' x - F' y‖ ≤ L * ‖x - y‖) :
    ∀ x ∈ D, ∀ y ∈ D, ‖(F' x₀).inverse ∘L (F' x - F' y)‖ ≤ β * L * ‖x - y‖ := fun x hx y hy ↦
  calc _ ≤ ‖(F' x₀).inverse‖ * ‖F' x - F' y‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ β * (L * ‖x - y‖) :=
        mul_le_mul hβ (hL x hx y hy) (norm_nonneg _) ((norm_nonneg _).trans hβ)
    _ = _ := by ring

/-- **Newton–Kantorovich theorem**, affine covariant form [Deuflhard, Chapter 2][Deuflhard]. Let
`F'` be the derivative of `F : E → G` on `D ⊇ closedBall x₀ t⋆`, `F' x₀` invertible,
`‖F'(x₀)⁻¹ F(x₀)‖ ≤ η`, `‖F'(x₀)⁻¹ (F' x - F' y)‖ ≤ ω ‖x - y‖` on `D` and `h = ω η ≤ 1 / 2`. Then
the Newton iterates are defined, stay in `closedBall x₀ t⋆` and converge to a zero `x'` of `F`, with
the majorant bounds and the error bound `‖x' - x k‖ ≤ 2 (2 h)^(2^k - 1) η / 2^k`; for convex `D`,
`x'` is the only zero in `D ∩ (closedBall x₀ t⋆ ∪ ball x₀ t⋆⋆)`. The theorem is semilocal: no zero
of `F` is assumed to exist. -/
theorem newton_kantorovich_affine [CompleteSpace E] (hA : (F' x₀).IsInvertible)
    (hη : ‖(F' x₀).inverse (F x₀)‖ ≤ η) (hω : 0 ≤ ω) (hh : ω * η ≤ 1 / 2)
    (hD : closedBall x₀ (kantorovichRadius ω η) ⊆ D)
    (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ‖(F' x₀).inverse ∘L (F' x - F' y)‖ ≤ ω * ‖x - y‖) :
    ∃ x', F x' = 0 ∧ x' ∈ closedBall x₀ (kantorovichRadius ω η) ∧
      Tendsto (newtonSeq F F' x₀) atTop (𝓝 x') ∧
      (∀ k, (F' (newtonSeq F F' x₀ k)).IsInvertible ∧
        newtonSeq F F' x₀ k ∈ closedBall x₀ (kantorovichRadius ω η)) ∧
      (∀ k, ‖newtonSeq F F' x₀ (k + 1) - newtonSeq F F' x₀ k‖ ≤
        kantorovichSeq ω η (k + 1) - kantorovichSeq ω η k) ∧
      (∀ k, ‖x' - newtonSeq F F' x₀ k‖ ≤ kantorovichRadius ω η - kantorovichSeq ω η k) ∧
      (∀ k, ‖x' - newtonSeq F F' x₀ k‖ ≤ 2 * (2 * (ω * η)) ^ (2 ^ k - 1) * η / 2 ^ k) ∧
      (Convex ℝ D → ∀ y ∈ D, F y = 0 →
        (‖y - x₀‖ ≤ kantorovichRadius ω η ∨ ω * ‖y - x₀‖ < 1 + √(1 - 2 * (ω * η))) →
          y = x') := by
  obtain ⟨x', hx'⟩ := exists_tendsto_newtonSeq hA hη hω hh hD hF hL
  have hb := norm_sub_newtonSeq_le hA hη hω hh hD hF hL hx'
  refine ⟨x', apply_eq_zero_of_tendsto_newtonSeq hA hη hω hh hD hF hL hx',
    mem_closedBall_iff_norm.2 (by simpa using hb 0), hx',
    fun k ↦ ⟨isInvertible_newtonSeq hA hη hω hh hD hF hL k,
      newtonSeq_mem_closedBall hA hη hω hh hD hF hL k⟩,
    norm_newtonSeq_succ_sub_le hA hη hω hh hD hF hL, hb,
    norm_sub_newtonSeq_le_pow hA hη hω hh hD hF hL hx',
    fun hDc y hyD hFy hy ↦ eq_of_tendsto_newtonSeq hA hη hω hh hD hF hL hx' hDc hyD hFy hy⟩

/-- **Newton–Kantorovich theorem** [Kantorovich–Akilov, Chapter XVIII][KantorovichAkilov1982],
[Ortega–Rheinboldt, Theorem 12.6.2][OrtegaRheinboldt1970] (there on `ℝⁿ`, with `γ = L` and
`α = h`). Let `F : E → G` between Banach spaces have
the derivative `F'` on `D ⊇ closedBall x₀ t⋆`, with `F' x₀` invertible, `‖F'(x₀)⁻¹‖ ≤ β`,
`‖F'(x₀)⁻¹ F(x₀)‖ ≤ η`, `‖F' x - F' y‖ ≤ L ‖x - y‖` on `D`, and `h = β L η ≤ 1 / 2`. Here
`t⋆ = (1 - √(1 - 2 h)) / (β L) = kantorovichRadius (β * L) η` and `t k = kantorovichSeq (β * L) η k`
is Newton's method for the majorant `φ t = β L / 2 t² - t + η`. Then:
* every Newton iterate `x k` is defined (`F' (x k)` is invertible) and lies in `closedBall x₀ t⋆`;
* `‖x (k + 1) - x k‖ ≤ t (k + 1) - t k`;
* the iterates converge to a zero `x'` of `F`, with `‖x' - x k‖ ≤ t⋆ - t k` and
  `‖x' - x k‖ ≤ 2 (2 h)^(2^k - 1) η / 2^k`;
* for convex `D`, `x'` is the only zero of `F` in `D` with `‖y - x₀‖ ≤ t⋆` or
  `‖y - x₀‖ < t⋆⋆ = (1 + √(1 - 2 h)) / (β L)` (no bound if `β L = 0`).

The theorem is semilocal: no zero of `F` is assumed to exist. -/
theorem newton_kantorovich [CompleteSpace E] {β L : ℝ} (hA : (F' x₀).IsInvertible)
    (hβ : ‖(F' x₀).inverse‖ ≤ β) (hη : ‖(F' x₀).inverse (F x₀)‖ ≤ η) (hL₀ : 0 ≤ L)
    (hh : β * L * η ≤ 1 / 2) (hD : closedBall x₀ (kantorovichRadius (β * L) η) ⊆ D)
    (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ‖F' x - F' y‖ ≤ L * ‖x - y‖) :
    ∃ x', F x' = 0 ∧ x' ∈ closedBall x₀ (kantorovichRadius (β * L) η) ∧
      Tendsto (newtonSeq F F' x₀) atTop (𝓝 x') ∧
      (∀ k, (F' (newtonSeq F F' x₀ k)).IsInvertible ∧
        newtonSeq F F' x₀ k ∈ closedBall x₀ (kantorovichRadius (β * L) η)) ∧
      (∀ k, ‖newtonSeq F F' x₀ (k + 1) - newtonSeq F F' x₀ k‖ ≤
        kantorovichSeq (β * L) η (k + 1) - kantorovichSeq (β * L) η k) ∧
      (∀ k, ‖x' - newtonSeq F F' x₀ k‖ ≤
        kantorovichRadius (β * L) η - kantorovichSeq (β * L) η k) ∧
      (∀ k, ‖x' - newtonSeq F F' x₀ k‖ ≤ 2 * (2 * (β * L * η)) ^ (2 ^ k - 1) * η / 2 ^ k) ∧
      (Convex ℝ D → ∀ y ∈ D, F y = 0 →
        (‖y - x₀‖ ≤ kantorovichRadius (β * L) η ∨
          β * L * ‖y - x₀‖ < 1 + √(1 - 2 * (β * L * η))) → y = x') :=
  newton_kantorovich_affine hA hη (mul_nonneg ((norm_nonneg _).trans hβ) hL₀) hh hD hF
    (norm_inverse_comp_sub_le hβ hL)

end Kantorovich

section Minimization

/-! ### Newton's method for minimization -/

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {g : H → H}

/-- **Second-order sufficient condition**, quadratic growth: let `g` be the gradient of `f` near
`x` with `g x = 0`, and let the derivative `B` of `g` at `x` (the Hessian of `f` at `x`) satisfy
`B ⪰ μ I`, that is `μ ‖v‖² ≤ ⟪B v, v⟫` for all `v`. Then `f x + c ‖y - x‖² ≤ f y` for all `y`
near `x`, for every `c < μ / 2`. Only the derivative of `g` at `x` itself is used. -/
theorem eventually_le_of_hasFDerivAt_gradient {x : H} {B : H →L[ℝ] H} {μ c : ℝ}
    (hg : ∀ᶠ y in 𝓝 x, HasGradientAt f (g y) y) (hB : HasFDerivAt g B x) (hgx : g x = 0)
    (hμ : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ) (hc : c < μ / 2) :
    ∀ᶠ y in 𝓝 x, f x + c * ‖y - x‖ ^ 2 ≤ f y := by
  set ε := μ / 2 - c with hε_def
  have hε : 0 < ε := by linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and (hB.isLittleO.def hε))
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  set h := y - x with hh_def
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ ball x r := by
    intro t ht
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖h‖ ≤ 1 * ‖h‖ := by gcongr; exact ht.2
      _ < r := by rw [one_mul]; exact mem_ball_iff_norm.1 hy
  set ψ : ℝ → ℝ := fun t ↦ f (x + t • h) - t ^ 2 / 2 * ⟪B h, h⟫_ℝ
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt ψ ⟪g (x + t • h) - B (t • h), h⟫_ℝ (Icc 0 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 := (hball _ (hmem t ht)).1.hasFDerivAt.comp_hasDerivAt t h1
    rw [InnerProductSpace.toDual_apply_apply] at h2
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * ⟪B h, h⟫_ℝ) (t * ⟪B h, h⟫_ℝ) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).mul_const ⟪B h, h⟫_ℝ
      convert this using 1
      push_cast
      ring
    refine ((h2.sub h3).congr_deriv ?_).hasDerivWithinAt
    rw [map_smul, inner_sub_left, real_inner_smul_left]
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖⟪g (x + t • h) - B (t • h), h⟫_ℝ‖ ≤ ε * ‖h‖ ^ 2 := by
    intro t ht
    have hz := (hball _ (hmem t (Ico_subset_Icc_self ht))).2
    rw [hgx, sub_zero, add_sub_cancel_left] at hz
    rw [Real.norm_eq_abs]
    calc _ ≤ ‖g (x + t • h) - B (t • h)‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ ε * ‖t • h‖ * ‖h‖ := by gcongr
      _ ≤ ε * ‖h‖ * ‖h‖ := by
          gcongr
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg h) ht.2.le
      _ = ε * ‖h‖ ^ 2 := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hψ hbound
  have hy' : x + h = y := by rw [hh_def, add_sub_cancel]
  simp only [ψ, zero_smul, add_zero, one_smul, hy', Real.norm_eq_abs] at key
  have h4 := (abs_le.1 key).1
  have h5 := hμ h
  rw [hε_def] at h4
  nlinarith

/-- **Second-order sufficient condition**: let `g` be the gradient of `f` near `x` with `g x = 0`,
and let the derivative `B` of `g` at `x` satisfy `B ⪰ μ I` with `μ > 0`. Then `x` is a strict local
minimizer of `f`: `f x < f y` for all `y ≠ x` near `x`. -/
theorem eventually_lt_of_hasFDerivAt_gradient {x : H} {B : H →L[ℝ] H} {μ : ℝ}
    (hg : ∀ᶠ y in 𝓝 x, HasGradientAt f (g y) y) (hB : HasFDerivAt g B x) (hgx : g x = 0)
    (hμ0 : 0 < μ) (hμ : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ) : ∀ᶠ y in 𝓝[≠] x, f x < f y := by
  filter_upwards [nhdsWithin_le_nhds (eventually_le_of_hasFDerivAt_gradient hg hB hgx hμ
    (show μ / 4 < μ / 2 by linarith)), self_mem_nhdsWithin] with y hy hne
  have : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have : 0 < μ / 4 * ‖y - x‖ ^ 2 := by positivity
  linarith

/-- **Lax–Milgram** for an operator: a coercive `T`, `μ ‖v‖² ≤ ⟪T v, v⟫` for all `v` with
`μ > 0`, on a real Hilbert space is invertible (Mathlib's
`IsCoercive.continuousLinearEquivOfBilin` for the bilinear form `⟪T ·, ·⟫`). -/
theorem isInvertible_of_mul_norm_sq_le_inner {T : H →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    (hT : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) : T.IsInvertible := by
  let B : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp T
  have hB : IsCoercive B := ⟨μ, hμ, fun u ↦ by
    have := hT u
    simp only [B, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    nlinarith⟩
  refine ⟨hB.continuousLinearEquivOfBilin, ?_⟩
  ext v
  exact ext_inner_right ℝ fun w ↦ by simp [B]

/-- In a proper space, that is in finite dimension, a positive definite operator is coercive. -/
theorem exists_mul_norm_sq_le_of_inner_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [ProperSpace H] {B : H →L[ℝ] H}
    (h : ∀ u, u ≠ 0 → 0 < ⟪B u, u⟫_ℝ) : ∃ μ : ℝ, 0 < μ ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact ⟨1, one_pos, fun v ↦ by simp [Subsingleton.elim v 0]⟩
  have hc : ContinuousOn (fun v : H ↦ ⟪B v, v⟫_ℝ) (Metric.sphere 0 1) := by fun_prop
  obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : H) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hc
  have hv0 : v₀ ≠ 0 := by
    rintro rfl
    simp at hv₀
  refine ⟨⟪B v₀, v₀⟫_ℝ, h v₀ hv0, fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 : ⟪B v₀, v₀⟫_ℝ ≤ ⟪B (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫_ℝ :=
    hmin (by simp [norm_smul, hn.ne'])
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h1
  calc _ ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪B v, v⟫_ℝ) * ‖v‖ ^ 2 := by gcongr
    _ = _ := by field_simp

/-- The inverse of a coercive operator, `μ ‖v‖² ≤ ⟪T v, v⟫` for all `v` with `μ > 0`, on a real
Hilbert space has norm at most `μ⁻¹`. -/
theorem norm_inverse_le_of_mul_norm_sq_le_inner {T : H →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    (hT : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) : ‖T.inverse‖ ≤ μ⁻¹ := by
  have hinv := isInvertible_of_mul_norm_sq_le_inner hμ hT
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hμ.le) fun w ↦ ?_
  set v := T.inverse w
  have hv : T v = w := ((hinv.inverse_apply_eq (x := v) (y := w)).1 rfl).symm
  have h1 := hT v
  rw [hv] at h1
  have h2 : ⟪w, v⟫_ℝ ≤ ‖w‖ * ‖v‖ := real_inner_le_norm w v
  rw [inv_mul_eq_div, le_div_iff₀ hμ]
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact norm_nonneg w
  · nlinarith

/-- **Newton's method for minimization**, the Kantorovich theorem for `F = ∇f`: let `f` have the
gradient `g` on a real Hilbert space, let `g` have the derivative `A` (the Hessian) at the points
of `D ⊇ closedBall x₀ t⋆`, `A` `L`-Lipschitz on `D`, `A x₀ ⪰ μ I` for some `μ > 0`,
`‖A(x₀)⁻¹ g(x₀)‖ ≤ η` and `h = L η / μ < 1 / 2`. Then the Newton iterates converge to a critical
point `x⋆ ∈ closedBall x₀ t⋆` of `f`, which is a strict local minimizer of `f`:
`f x⋆ < f y` for all `y ≠ x⋆` near `x⋆`. Here `t⋆ = kantorovichRadius (L / μ) η`. `A x₀` is
invertible by Lax–Milgram (`ConvexAnalysis.isInvertible_of_mul_norm_sq_le_inner`). Without the
condition `A x₀ ⪰ μ I`, `ConvexAnalysis.newton_kantorovich` applied to `g` gives convergence to a
critical point. `ConvexAnalysis.newton_kantorovich_isLocalMin` states the conclusion with
`IsLocalMin`. -/
theorem newton_kantorovich_eventually_lt {A : H → H →L[ℝ] H} {x₀ : H}
    {D : Set H} {L μ η : ℝ} (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x ∈ D, HasFDerivAt g (A x) x) (hμ : 0 < μ)
    (hAμ : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x₀ v, v⟫_ℝ) (hη : ‖(A x₀).inverse (g x₀)‖ ≤ η) (hL₀ : 0 ≤ L)
    (hh : L * η < μ / 2) (hD : closedBall x₀ (kantorovichRadius (L / μ) η) ⊆ D)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ‖A x - A y‖ ≤ L * ‖x - y‖) :
    ∃ x', g x' = 0 ∧ x' ∈ closedBall x₀ (kantorovichRadius (L / μ) η) ∧
      Tendsto (newtonSeq g A x₀) atTop (𝓝 x') ∧ ∀ᶠ y in 𝓝[≠] x', f x' < f y := by
  have hinv : (A x₀).IsInvertible := isInvertible_of_mul_norm_sq_le_inner hμ hAμ
  have hβ : ‖(A x₀).inverse‖ ≤ μ⁻¹ := norm_inverse_le_of_mul_norm_sq_le_inner hμ hAμ
  have hω : μ⁻¹ * L = L / μ := inv_mul_eq_div μ L
  have hω0 : 0 ≤ L / μ := div_nonneg hL₀ hμ.le
  have hh' : L / μ * η < 1 / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hμ]
    linarith
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  obtain ⟨x', hgx', hx'mem, hx'lim, -⟩ := newton_kantorovich hinv hβ hη hL₀
    (by rw [hω]; exact hh'.le) (by rwa [hω]) (fun x hx ↦ (hA x hx).hasFDerivWithinAt) hL
  rw [hω] at hx'mem
  refine ⟨x', hgx', hx'mem, hx'lim, ?_⟩
  set t := kantorovichRadius (L / μ) η
  -- `L t⋆ < μ`
  have hLt : L * t < μ := by
    have h1 := (kantorovichRadius_facts hh'.le).2
    have h2 : 0 < √(1 - 2 * (L / μ * η)) := Real.sqrt_pos.2 (by linarith)
    have h3 : L / μ * t < 1 := by linarith
    rwa [div_mul_eq_mul_div, div_lt_one hμ] at h3
  have hx₀D : x₀ ∈ D := hD (mem_closedBall_self (kantorovichRadius_nonneg hη0))
  have hx'D : x' ∈ D := hD hx'mem
  -- `A x⋆ ⪰ (μ - L t⋆) I`
  have hcoer : ∀ v, (μ - L * t) * ‖v‖ ^ 2 ≤ ⟪A x' v, v⟫_ℝ := by
    intro v
    have h1 : |⟪(A x' - A x₀) v, v⟫_ℝ| ≤ L * t * ‖v‖ ^ 2 := by
      calc _ ≤ ‖(A x' - A x₀) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖A x' - A x₀‖ * ‖v‖ * ‖v‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * ‖x' - x₀‖ * ‖v‖ * ‖v‖ := by
            gcongr
            exact hL _ hx'D _ hx₀D
        _ ≤ L * t * ‖v‖ * ‖v‖ := by
            gcongr
            exact mem_closedBall_iff_norm.1 hx'mem
        _ = L * t * ‖v‖ ^ 2 := by ring
    rw [sub_apply, inner_sub_left] at h1
    linarith [(abs_le.1 h1).1, hAμ v]
  exact eventually_lt_of_hasFDerivAt_gradient (Eventually.of_forall hg) (hA x' hx'D) hgx'
    (sub_pos.2 hLt) hcoer

/-- **Newton's method for minimization** with the conclusion `IsLocalMin`: under the hypotheses
of `ConvexAnalysis.newton_kantorovich_eventually_lt`, the Newton iterates converge to a critical
point `x⋆ ∈ closedBall x₀ t⋆` of `f` that is a local minimizer of `f`; the theorem cited proves
that it is a strict local minimizer. -/
theorem newton_kantorovich_isLocalMin {A : H → H →L[ℝ] H} {x₀ : H}
    {D : Set H} {L μ η : ℝ} (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x ∈ D, HasFDerivAt g (A x) x) (hμ : 0 < μ)
    (hAμ : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x₀ v, v⟫_ℝ) (hη : ‖(A x₀).inverse (g x₀)‖ ≤ η) (hL₀ : 0 ≤ L)
    (hh : L * η < μ / 2) (hD : closedBall x₀ (kantorovichRadius (L / μ) η) ⊆ D)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ‖A x - A y‖ ≤ L * ‖x - y‖) :
    ∃ x', g x' = 0 ∧ x' ∈ closedBall x₀ (kantorovichRadius (L / μ) η) ∧
      Tendsto (newtonSeq g A x₀) atTop (𝓝 x') ∧ IsLocalMin f x' := by
  obtain ⟨x', h1, h2, h3, h4⟩ :=
    newton_kantorovich_eventually_lt hg hA hμ hAμ hη hL₀ hh hD hL
  refine ⟨x', h1, h2, h3, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.1 h4] with y hy
  rcases eq_or_ne y x' with rfl | hne
  · exact le_rfl
  · exact (hy hne).le

end Minimization

end ConvexAnalysis
