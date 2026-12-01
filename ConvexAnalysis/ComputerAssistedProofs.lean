/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.BallArithmetic
public import ConvexAnalysis.HansenSengupta
public import ConvexAnalysis.IntervalDyadic
public import ConvexAnalysis.RadiiPolynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

/-!
# Computer-assisted existence proofs checked by Lean

A computer-assisted proof of existence in rigorous numerics has two parts: a theorem that turns
numerical bounds into existence and uniqueness of a solution (here the radii polynomial theorem
of `ConvexAnalysis.RadiiPolynomial`), and a rigorous computation of the bounds, usually with
interval or ball arithmetic in floating point. In this file Lean checks both parts. The
numbers `x₀`, `A`, `Y`, `Z` were found with ordinary floating-point arithmetic outside Lean and
written into the statements as decimal literals; inside Lean they are exact rationals.

* The bounds on the defect `|A F(x₀)| ≤ Y` and on `|1 - A F'(x)| ≤ Z` over the ball involve `exp`
  in the first example. They are checked by Mathlib's `dyadic_interval` tactic, the interval
  arithmetic instance (with dyadic endpoints) of the `inclusion` tactic: it evaluates the
  expression in interval arithmetic, with `x` ranging over the interval of the ball, and the
  kernel checks the computation by reflection (no native code, no floating point; the proofs
  use only the axioms `propext`, `Classical.choice`, `Quot.sound`).
* For polynomial equations the bounds are rational inequalities, which `norm_num` and `linarith`
  check (second example); the operator norm bound of the system in the third example is checked
  entrywise by `dyadic_interval`. The fourth example computes the bound on `|1 - a f'(x)|` over
  the ball in ball arithmetic (`ConvexAnalysis.Ball`): `1 - a (2 x)` lies in the ball
  `1 - a • (2 * B)` for every `x ∈ B`, whose center and radius are numbers.

## Main definitions

* `ConvexAnalysis.matrixFinEquiv α m n`: matrices `Matrix (Fin m) (Fin n) α` as vectors
  `Fin (m * n) → α`, row by row.
* `ConvexAnalysis.RatArithExpr.eigenSystem A`: the eigenpair system `A v - λ v = 0` with
  `v 0 = 1` of a rational matrix, in the unknowns `λ, v 1, …, v n`.
* `ConvexAnalysis.RatArithExpr.mulSelfSystem A`: the system `X * X - A = 0` of a rational square
  matrix, in the entries of `X`, flattened by `ConvexAnalysis.matrixFinEquiv`.

## Main statements

* `ConvexAnalysis.existsUnique_sub_exp_neg_eq_zero`: the equation `x = exp (-x)` has exactly one
  solution in `[0.5671432903, 0.5671432905]`, which encloses the omega constant
  `Ω = W(1) = 0.56714329040…` to within `10⁻¹⁰`.
* `ConvexAnalysis.existsUnique_sq_sub_two_eq_zero`: `x² = 2` has exactly one solution in
  `[1.41421355, 1.41421357]`.
* `ConvexAnalysis.existsUnique_circle_inter_hyperbola`: the system `x² + y² = 4`, `x y = 1` has
  exactly one solution `(x, y)` with `|x - 1.93185165| ≤ 10⁻⁸` and `|y - 0.51763809| ≤ 10⁻⁸`.
* `ConvexAnalysis.existsUnique_mem_ball_sq_eq_two`: `x² = 2` has exactly one solution in the ball
  `⟨1.41421356, 10⁻⁸⟩`, with the derivative bound computed in ball arithmetic.
* `ConvexAnalysis.existsUnique_eq_exp_neg_krawczyk`,
  `ConvexAnalysis.existsUnique_mul_log_eq_one_krawczyk`,
  `ConvexAnalysis.existsUnique_circle_inter_hyperbola_krawczyk`: `x = exp (-x)` within `10⁻¹⁵`,
  `x log x = 1` within `10⁻¹⁴` and the circle and the hyperbola within `10⁻¹³`, by the dyadic
  Krawczyk test `ConvexAnalysis.RatArithExpr.krawczykTest`, evaluated by the kernel: the
  derivatives are computed symbolically, and no bound is proved by hand.
* `ConvexAnalysis.existsUnique_circle_inter_hyperbola_hansenSengupta`: the circle and the
  hyperbola in the box of half-widths `1/2` and `1/20`, by the dyadic Hansen–Sengupta test
  `ConvexAnalysis.RatArithExpr.hansenSenguptaTest`; the Krawczyk test with the same data fails
  there (`ConvexAnalysis.krawczykTest_circle_inter_hyperbola_eq_false`).
* `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest_complex`,
  `ConvexAnalysis.RatArithExpr.existsUnique_eigenpair_of_krawczykTest`,
  `ConvexAnalysis.RatArithExpr.existsUnique_mul_self_eq_of_krawczykTest`: the dyadic Krawczyk
  test proves that a function `f : ℂ → ℂ` has exactly one zero in a rectangle `[a, b] ×ℂ [c, d]`,
  that a matrix has exactly one eigenpair `(λ, v)` with `v 0 = 1` in a box, and that a matrix has
  exactly one square root in a box, stated with Mathlib's `ℂ`, `Matrix`, `*ᵥ` and `*`.
* `ConvexAnalysis.existsUnique_cubic_complex_root`: `z³ - 2 z + 2` has exactly one root in the
  square of radius `10⁻¹⁴` around `0.8846461771193157 + 0.5897428050222055 i`.
* `ConvexAnalysis.existsUnique_eigenpair_three`: the matrix `[[2, 1, 0], [1, 3, 1], [0, 1, 4]]`
  has exactly one eigenpair with `v 0 = 1` within `10⁻¹⁴` of `λ = 3 + √3`,
  `v = (1, 1 + √3, 2 + √3)`.
* `ConvexAnalysis.existsUnique_matrix_sqrt`: the matrix `[[4, 1], [2, 3]]` has exactly one square
  root within `10⁻¹⁴` (entrywise) of its principal square root.

## Implementation notes

* The first two examples use the scalar form
  `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_real`, the third the form for finite
  dimension, `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_of_finiteDimensional`, on
  `ℝ × ℝ` with the sup norm, where the injectivity of `A` follows from `‖1 - A F'(x₀)‖ < 1`.
* The precision of `dyadic_interval` is set by hand: `prec := 50` (dyadic numbers with
  resolution `2⁻⁵⁰`) resolves the tight defect bound `Y = 10⁻¹¹`, since
  `|a f(x₀)| ≈ 0.98 · 10⁻¹¹` (the tactic proves `9.7 · 10⁻¹² ≤ |a f(x₀)|` and refutes
  `|a f(x₀)| ≤ 9 · 10⁻¹²`). The whole file is checked in a few seconds.
* Ball arithmetic. `ConvexAnalysis.Ball ℝ` has real centers and radii, so a ball computation is
  checked by `norm_num` on its center and radius, not by the kernel's dyadic evaluation of
  `dyadic_interval`; there is no `inclusion` extension for balls yet.
* `dyadic_interval` has no division for `ℝ` yet, so the approximate inverses are written as
  decimal numbers (`a = 0.63810374 ≈ 1 / (1 + exp (-Ω))`), not as quotients.
* The last three examples use `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest`
  (`ConvexAnalysis.IntervalDyadic`): the system is written as expressions with rational
  constants, the test evaluates it and its symbolic Jacobian in dyadic interval arithmetic with
  precision `2⁻⁶⁰`, and `decide +kernel` checks the result; `simp` translates the expressions
  into the usual notation. The kernel checks of the six examples take between `0.03` seconds (one
  variable) and `0.35` seconds (the matrix square root, four variables).
* The Hansen–Sengupta example uses
  `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_hansenSenguptaTest`
  (`ConvexAnalysis.HansenSengupta`) in the same way; its kernel check takes about `0.11` seconds,
  the failing Krawczyk test about `0.06` seconds.
* Complex zeros are found by the test on the real system of the real and imaginary parts; the
  expressions for them are written by hand and checked by `simp` and `ring` against `f`. The
  conclusion is a rectangle `Complex.reProdIm`, the natural shape for a box in `ℝ²`, not a disc.
* Eigenpairs. The unknowns are the eigenvalue and the eigenvector with one component fixed,
  `v 0 = 1`, which makes the system square and its solution locally unique for a simple
  eigenvalue; this is the formulation going back to Krawczyk ([Rump, Section 13.4][Rump2010]).
* Matrix square roots. The unknowns are the entries of `X`, flattened row by row
  (`ConvexAnalysis.matrixFinEquiv`, by `finProdFinEquiv`), since the test works on `Fin n`.

## References

* [J. B. van den Berg, J.-P. Lessard, *Rigorous numerics in dynamics*][vandenBergLessard2015],
  Notices Amer. Math. Soc. 62 (2015), 1057–1061.
* [S. M. Rump, *Verification methods: Rigorous results using floating-point arithmetic*][Rump2010],
  Acta Numerica 19 (2010), 287–449.

## Tags

computer-assisted proof, rigorous numerics, radii polynomial, interval arithmetic, ball
arithmetic, `dyadic_interval`, Krawczyk test, Hansen–Sengupta test, omega constant, complex root,
eigenpair, matrix square root
-/

@[expose] public section

open Set Metric
open scoped Matrix

namespace ConvexAnalysis

/-- **The omega constant to within `10⁻¹⁰`**: the equation `x = exp (-x)` has exactly one
solution in `[x₀ - r, x₀ + r]` for `x₀ = 0.5671432904` and `r = 10⁻¹⁰`. The radii polynomial
theorem is applied to `f x = x - exp (-x)` with `f' x = 1 + exp (-x)`, the approximate inverse
`a = 0.63810374` of `f'(x₀)`, `Y = 10⁻¹¹ ≥ |a f(x₀)|` and `Z = 10⁻⁶ ≥ |1 - a f'(x)|` on the
interval; `Y + Z r ≤ r` holds by `norm_num`, the two bounds by `dyadic_interval`. -/
theorem existsUnique_sub_exp_neg_eq_zero :
    ∃! x : ℝ, x ∈ Icc (0.5671432904 - 1e-10) (0.5671432904 + 1e-10) ∧ x - Real.exp (-x) = 0 := by
  refine existsUnique_eq_zero_of_radii_polynomial_real (f' := fun x ↦ 1 + Real.exp (-x))
    (a := 0.63810374) (Y := 1e-11) (Z := 1e-6) (fun x _ ↦ ?_) ?_ (fun x hx ↦ ?_)
    (by norm_num) (by norm_num)
  · have h := (hasDerivAt_id' x).sub (hasDerivAt_neg x).exp
    rw [mul_neg_one, sub_neg_eq_add] at h
    exact h.hasDerivWithinAt
  · -- the defect `|a (x₀ - exp (-x₀))| ≤ 10⁻¹¹`
    dyadic_interval [prec := 50]
  · -- `|1 - a (1 + exp (-x))| ≤ 10⁻⁶` for all `x` in the interval
    dyadic_interval [prec := 50]

/-- **`√2` to within `10⁻⁸`**: `x² = 2` has exactly one solution in `[x₀ - r, x₀ + r]` for
`x₀ = 1.41421356` and `r = 10⁻⁸`. The radii polynomial theorem is applied with the approximate
inverse `a = 0.35355339` of `f'(x₀) = 2 x₀`, `Y = 3 · 10⁻⁹` and `Z = 10⁻⁷`; all bounds are
rational inequalities, checked by `norm_num` and `linarith`. -/
theorem existsUnique_sq_sub_two_eq_zero :
    ∃! x : ℝ, x ∈ Icc (1.41421356 - 1e-8) (1.41421356 + 1e-8) ∧ x ^ 2 - 2 = 0 := by
  refine existsUnique_eq_zero_of_radii_polynomial_real (f' := fun x ↦ 2 * x)
    (a := 0.35355339) (Y := 3e-9) (Z := 1e-7) (fun x _ ↦ ?_) ?_ (fun x hx ↦ ?_)
    (by norm_num) (by norm_num)
  · simpa using ((hasDerivAt_pow 2 x).sub_const 2).hasDerivWithinAt
  · norm_num [abs_le]
  · rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]

/-- **`√2` to within `10⁻⁸`, with ball arithmetic**: `x² = 2` has exactly one solution in the
ball `B = ⟨1.41421356, 10⁻⁸⟩`. As in `ConvexAnalysis.existsUnique_sq_sub_two_eq_zero`, the radii
polynomial theorem is applied with `a = 0.35355339`, `Y = 3 · 10⁻⁹` and `Z = 10⁻⁷`; the bound
`|1 - a f'(x)| ≤ Z` for all `x ∈ B` comes from ball arithmetic: `1 - a (2 x)` lies in the ball
`1 - a • (2 * B)` (`ConvexAnalysis.Ball.sub_mem_sub`, `ConvexAnalysis.Ball.smul_mem_smul`,
`ConvexAnalysis.Ball.mul_mem_mul`), whose center `1 - 2 a x₀` and radius `2 |a| 10⁻⁸` are
numbers, and `|y| ≤ |c| + r` for `y` in a ball `⟨c, r⟩`. -/
theorem existsUnique_mem_ball_sq_eq_two :
    ∃! x : ℝ, x ∈ (⟨1.41421356, (1e-8 : ℝ).toNNReal⟩ : Ball ℝ) ∧ x ^ 2 - 2 = 0 := by
  set B : Ball ℝ := ⟨1.41421356, (1e-8 : ℝ).toNNReal⟩
  have hIcc : ∀ x, x ∈ B ↔ x ∈ Icc (1.41421356 - 1e-8) (1.41421356 + 1e-8) := fun x ↦ by
    rw [Ball.mem_iff_mem_Icc]
    simp only [B, Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 1e-8)]
  simp_rw [hIcc]
  refine existsUnique_eq_zero_of_radii_polynomial_real (f' := fun x ↦ 2 * x)
    (a := 0.35355339) (Y := 3e-9) (Z := 1e-7) (fun x _ ↦ ?_) ?_ (fun x hx ↦ ?_)
    (by norm_num) (by norm_num)
  · simpa using ((hasDerivAt_pow 2 x).sub_const 2).hasDerivWithinAt
  · norm_num [abs_le]
  · -- ball arithmetic: `1 - a (2 x) ∈ 1 - a • (2 * B)`
    have h := Ball.sub_mem_sub (Ball.mem_point (1 : ℝ)) (Ball.smul_mem_smul (0.35355339 : ℝ)
      (Ball.mul_mem_mul (Ball.mem_point (2 : ℝ)) ((hIcc x).2 hx)))
    rw [Ball.mem_iff] at h
    have hc : (Ball.point 1 - (0.35355339 : ℝ) • (Ball.point 2 * B)).center =
        1 - 0.35355339 * (2 * 1.41421356) := rfl
    have hr : ((Ball.point 1 - (0.35355339 : ℝ) • (Ball.point 2 * B)).radius : ℝ) =
        0.35355339 * (2 * 1e-8) := by
      simp [B, Ball.point, Real.coe_toNNReal']
      norm_num
    rw [hc, hr, smul_eq_mul, Real.norm_eq_abs] at h
    have h' := abs_sub_abs_le_abs_sub (1 - 0.35355339 * (2 * x)) (1 - 0.35355339 * (2 * 1.41421356))
    norm_num [abs_of_neg] at h h' ⊢
    linarith

/-- The sup norm of `(m₁₁ v₁ + m₁₂ v₂, m₂₁ v₁ + m₂₂ v₂)` is at most the largest absolute row sum
of the matrix times `‖v‖`, the operator norm bound of a `2 × 2` matrix on `ℝ × ℝ`. -/
private theorem norm_mulVec_two_le (m₁₁ m₁₂ m₂₁ m₂₂ : ℝ) (v : ℝ × ℝ) :
    ‖(m₁₁ * v.1 + m₁₂ * v.2, m₂₁ * v.1 + m₂₂ * v.2)‖ ≤
      max (|m₁₁| + |m₁₂|) (|m₂₁| + |m₂₂|) * ‖v‖ := by
  have h1 : |v.1| ≤ ‖v‖ := by simpa using norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := by simpa using norm_snd_le v
  have hb : ∀ a b : ℝ, |a * v.1 + b * v.2| ≤ (|a| + |b|) * ‖v‖ := fun a b ↦
    calc |a * v.1 + b * v.2| ≤ |a| * |v.1| + |b| * |v.2| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ |a| * ‖v‖ + |b| * ‖v‖ := by gcongr
      _ = _ := by ring
  rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ((hb _ _).trans ?_) ((hb _ _).trans ?_)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)

/-- **A polynomial system**: the circle `x² + y² = 4` and the hyperbola `x y = 1` meet in exactly
one point of the ball of radius `10⁻⁸` around `(1.93185165, 0.51763809)` in `ℝ × ℝ` with the sup
norm (the exact point is `(√(2 + √3), √(2 - √3))`). The radii polynomial theorem is applied to
`F (x, y) = (x² + y² - 4, x y - 1)` with the Jacobian `F'` and the approximate inverse
`A = [[0.27883877, -0.14942925], [-0.07471462, 0.55767754]]` of `F'(x₀)`, `Y = 3 · 10⁻⁹` and
`Z = 10⁻⁶`. The defect bound is checked by `norm_num`; `‖1 - A F'(p)‖ ≤ Z` is reduced to the
absolute row sums of the matrix `1 - A F'(p)`, which `dyadic_interval` bounds for all `p` in the
ball. -/
theorem existsUnique_circle_inter_hyperbola :
    ∃! p : ℝ × ℝ, p ∈ closedBall ((1.93185165 : ℝ), (0.51763809 : ℝ)) 1e-8 ∧
      p.1 ^ 2 + p.2 ^ 2 = 4 ∧ p.1 * p.2 = 1 := by
  set fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  set snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  set F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 ^ 2 + p.2 ^ 2 - 4, p.1 * p.2 - 1)
  set F' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun p ↦
    ((2 * p.1) • fst + (2 * p.2) • snd).prod (p.2 • fst + p.1 • snd)
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((0.27883877 : ℝ) • fst + (-0.14942925 : ℝ) • snd).prod
    ((-0.07471462 : ℝ) • fst + (0.55767754 : ℝ) • snd)
  have hF : ∀ p, HasFDerivAt F (F' p) p := by
    intro p
    have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) fst p := hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) snd p := hasFDerivAt_snd
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 - 4)
        ((2 * p.1) • fst + (2 * p.2) • snd) p := by
      convert ((hfst.pow 2).add (hsnd.pow 2)).sub_const 4 using 1
      ext <;> simp [fst, snd]
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2 - 1) (p.2 • fst + p.1 • snd) p := by
      convert (hfst.mul hsnd).sub_const 1 using 1
      ext <;> simp [fst, snd]
    exact h1.prodMk h2
  have hZ : ∀ p ∈ closedBall ((1.93185165 : ℝ), (0.51763809 : ℝ)) 1e-8,
      ‖1 - A ∘L F' p‖ ≤ 1e-6 := by
    intro p hp
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_sub_le_iff,
      abs_sub_le_iff] at hp
    have hp1 : p.1 ∈ Icc (1.93185165 - 1e-8 : ℝ) (1.93185165 + 1e-8) :=
      ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
    have hp2 : p.2 ∈ Icc (0.51763809 - 1e-8 : ℝ) (0.51763809 + 1e-8) :=
      ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hv : (1 - A ∘L F' p) v =
        ((1 - (0.27883877 * (2 * p.1) + -0.14942925 * p.2)) * v.1 +
            -(0.27883877 * (2 * p.2) + -0.14942925 * p.1) * v.2,
          -(-0.07471462 * (2 * p.1) + 0.55767754 * p.2) * v.1 +
            (1 - (-0.07471462 * (2 * p.2) + 0.55767754 * p.1)) * v.2) := by
      ext <;> simp [A, F', fst, snd] <;> ring
    rw [hv]
    refine (norm_mulVec_two_le _ _ _ _ v).trans
      (mul_le_mul_of_nonneg_right (max_le ?_ ?_) (norm_nonneg v))
    · dyadic_interval [prec := 50]
    · dyadic_interval [prec := 50]
  have key := existsUnique_eq_zero_of_radii_polynomial_of_finiteDimensional (F := F) (F' := F')
    (A := A) (x₀ := ((1.93185165 : ℝ), (0.51763809 : ℝ))) (r := 1e-8) (Y := 3e-9) (Z := 1e-6)
    (fun p _ ↦ (hF p).hasFDerivWithinAt) ?_ hZ (by norm_num) (by norm_num)
  · simpa [F, Prod.ext_iff, sub_eq_zero] using key
  · simp only [A, F, ContinuousLinearMap.prod_apply, add_apply, smul_apply, Prod.norm_mk,
      Real.norm_eq_abs, fst, snd, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    norm_num [abs_le]

/-! ### Krawczyk tests computed in the kernel

The following examples need no bound proved by hand: the dyadic Krawczyk test
`ConvexAnalysis.RatArithExpr.krawczykTest` evaluates the system and its symbolic partial
derivatives in dyadic interval arithmetic, and `decide +kernel` checks that it returns `true`.
Only the translation of the expression trees into the usual notation is done by `simp`. -/

/-- **The omega constant to within `10⁻¹⁵`, by a Krawczyk test computed in the kernel**: the
equation `x = exp (-x)` has exactly one solution in `[x₀ - 10⁻¹⁵, x₀ + 10⁻¹⁵]` for
`x₀ = 0.5671432904097838`. The derivative `1 + exp (-x)` is computed symbolically, the slopes
are enclosed in dyadic interval arithmetic with precision `2⁻⁶⁰`, and the Krawczyk operator with
`y = 0.63810374 ≈ 1 / (1 + exp (-x₀))` lies inside the interval
(`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest_real`). -/
theorem existsUnique_eq_exp_neg_krawczyk :
    ∃! x : ℝ, x ∈ Icc (0.5671432904097838 - 1e-15) (0.5671432904097838 + 1e-15) ∧
      x = Real.exp (-x) := by
  have h := RatArithExpr.existsUnique_eq_zero_of_krawczykTest_real (prec := 60)
    (e := .var 0 - .exp (-.var 0)) (lo := 0.5671432904097838 - 1e-15)
    (hi := 0.5671432904097838 + 1e-15) (x₀ := 0.5671432904097838) (y := 0.63810374)
    (by decide +kernel)
  simpa [RatArithExpr.toArithExpr, RatArithExpr.sub, ArithExpr.eval, sub_eq_add_neg,
    add_neg_eq_zero] using h

/-- **`x log x = 1` by a Krawczyk test computed in the kernel**: the equation has exactly one
solution in `[x₀ - 10⁻¹⁴, x₀ + 10⁻¹⁴]` for `x₀ = 1.763222834351897` (the solution is
`1 / W(1) = e^Ω`). The symbolic derivative `log x + x x⁻¹` uses the logarithm and the inverse in
dyadic interval arithmetic; `y = 0.63817 ≈ 1 / (1 + log x₀)`. -/
theorem existsUnique_mul_log_eq_one_krawczyk :
    ∃! x : ℝ, x ∈ Icc (1.763222834351897 - 1e-14) (1.763222834351897 + 1e-14) ∧
      x * Real.log x = 1 := by
  have h := RatArithExpr.existsUnique_eq_zero_of_krawczykTest_real (prec := 60)
    (e := .var 0 * .log (.var 0) - 1) (lo := 1.763222834351897 - 1e-14)
    (hi := 1.763222834351897 + 1e-14) (x₀ := 1.763222834351897) (y := 0.63817)
    (by decide +kernel)
  simpa [RatArithExpr.toArithExpr, RatArithExpr.sub, ArithExpr.eval, sub_eq_add_neg,
    add_neg_eq_zero] using h

/-- **The circle and the hyperbola, by a Krawczyk test computed in the kernel**: the system
`x² + y² = 4`, `x y = 1` has exactly one solution in the box of radius `10⁻¹³` around
`(1.93185165257814, 0.51763809020504)` (the exact point is `(√(2 + √3), √(2 - √3))`). The
Jacobian is computed symbolically and enclosed in dyadic interval arithmetic, with the
approximate inverse `Y = [[0.27883877, -0.14942925], [-0.07471462, 0.55767754]]` of the Jacobian
at the center (`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest`). Compare
`ConvexAnalysis.existsUnique_circle_inter_hyperbola`, where the derivative and the bound on
`‖1 - A F'(p)‖` are written by hand. -/
theorem existsUnique_circle_inter_hyperbola_krawczyk :
    ∃! x : Fin 2 → ℝ, (x 0 ∈ Icc (1.93185165257814 - 1e-13) (1.93185165257814 + 1e-13) ∧
      x 1 ∈ Icc (0.51763809020504 - 1e-13) (0.51763809020504 + 1e-13)) ∧
      x 0 ^ 2 + x 1 ^ 2 = 4 ∧ x 0 * x 1 = 1 := by
  have h := RatArithExpr.existsUnique_eq_zero_of_krawczykTest (prec := 60)
    (F := ![.var 0 ^ 2 + .var 1 ^ 2 - 4, .var 0 * .var 1 - 1])
    (lo := ![1.93185165257814 - 1e-13, 0.51763809020504 - 1e-13])
    (hi := ![1.93185165257814 + 1e-13, 0.51763809020504 + 1e-13])
    (x₀ := ![1.93185165257814, 0.51763809020504])
    (Y := !![0.27883877, -0.14942925; -0.07471462, 0.55767754]) (by decide +kernel)
  refine (existsUnique_congr fun x ↦ ?_).1 h
  simp [RatArithExpr.toArithExpr, RatArithExpr.sub, ArithExpr.eval, funext_iff,
    Fin.forall_fin_two, Pi.le_def, sub_eq_add_neg, add_neg_eq_zero]
  tauto

/-- **The circle and the hyperbola on a larger box, by the Hansen–Sengupta test**: the system
`x² + y² = 4`, `x y = 1` has exactly one solution with `|x - 1.93185165257814| ≤ 1/2` and
`|y - 0.51763809020504| ≤ 1/20`. The dyadic Hansen–Sengupta test
`ConvexAnalysis.RatArithExpr.hansenSenguptaTest` succeeds with the center and the preconditioner
`Y` of `ConvexAnalysis.existsUnique_circle_inter_hyperbola_krawczyk`, where the Krawczyk test with
the same data fails (`ConvexAnalysis.krawczykTest_circle_inter_hyperbola_eq_false`): the
Gauss–Seidel sweep first narrows the side of `x` to about `[1.9247, 1.9390]` and then uses it in
the row of `y`, while the Krawczyk operator keeps the full width `1/2` of `x` in the row of `y`
(`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_hansenSenguptaTest`). -/
theorem existsUnique_circle_inter_hyperbola_hansenSengupta :
    ∃! x : Fin 2 → ℝ, (x 0 ∈ Icc (1.93185165257814 - 0.5) (1.93185165257814 + 0.5) ∧
      x 1 ∈ Icc (0.51763809020504 - 0.05) (0.51763809020504 + 0.05)) ∧
      x 0 ^ 2 + x 1 ^ 2 = 4 ∧ x 0 * x 1 = 1 := by
  have h := RatArithExpr.existsUnique_eq_zero_of_hansenSenguptaTest (prec := 60)
    (F := ![.var 0 ^ 2 + .var 1 ^ 2 - 4, .var 0 * .var 1 - 1])
    (lo := ![1.93185165257814 - 0.5, 0.51763809020504 - 0.05])
    (hi := ![1.93185165257814 + 0.5, 0.51763809020504 + 0.05])
    (x₀ := ![1.93185165257814, 0.51763809020504])
    (Y := !![0.27883877, -0.14942925; -0.07471462, 0.55767754]) (by decide +kernel)
  refine (existsUnique_congr fun x ↦ ?_).1 h
  simp [RatArithExpr.toArithExpr, RatArithExpr.sub, ArithExpr.eval, funext_iff,
    Fin.forall_fin_two, Pi.le_def, sub_eq_add_neg, add_neg_eq_zero]
  tauto

/-- **The Krawczyk test fails where the Hansen–Sengupta test succeeds**: on the box of
`ConvexAnalysis.existsUnique_circle_inter_hyperbola_hansenSengupta`, with the same center,
preconditioner and precision, the dyadic Krawczyk test returns `false`; its operator in the row
of `y` is about `[0.452, 0.583]`, wider than the side `[0.4676, 0.5676]` of the box. -/
theorem krawczykTest_circle_inter_hyperbola_eq_false :
    RatArithExpr.krawczykTest 60 ![.var 0 ^ 2 + .var 1 ^ 2 - 4, .var 0 * .var 1 - 1]
      ![1.93185165257814 - 0.5, 0.51763809020504 - 0.05]
      ![1.93185165257814 + 0.5, 0.51763809020504 + 0.05] ![1.93185165257814, 0.51763809020504]
      !![0.27883877, -0.14942925; -0.07471462, 0.55767754] = false := by
  decide +kernel

/-! ### Complex zeros, eigenpairs and matrix square roots

The dyadic Krawczyk test works on `Fin n → ℝ`. The following theorems carry its result over to
problems stated in `ℂ` and with Mathlib's `Matrix`: a zero of a function `f : ℂ → ℂ` in a
rectangle, from the system of its real and imaginary parts; an eigenpair `(λ, v)` of a rational
matrix with the normalization `v 0 = 1`; a square root `X * X = A` of a rational matrix. Each
bridge is proved once, so an example needs only the test, checked by `decide +kernel`, and a
translation of the statement by `simp`. -/

/-- Matrices with rows in `Fin m` and columns in `Fin n` as vectors indexed by `Fin (m * n)`,
row by row: the entry `M i j` is the coordinate `finProdFinEquiv (i, j) = n i + j`. -/
def matrixFinEquiv (α : Type*) (m n : ℕ) : Matrix (Fin m) (Fin n) α ≃ (Fin (m * n) → α) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl α))

/-- The coordinate `finProdFinEquiv (i, j)` of `ConvexAnalysis.matrixFinEquiv α m n M` is the entry
`M i j`. -/
@[simp] theorem matrixFinEquiv_apply_finProdFinEquiv {α : Type*} {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) α) (i : Fin m) (j : Fin n) :
    matrixFinEquiv α m n M (finProdFinEquiv (i, j)) = M i j := by
  change Function.uncurry M (finProdFinEquiv.symm (finProdFinEquiv (i, j))) = M i j
  rw [Equiv.symm_apply_apply]
  rfl

namespace RatArithExpr

variable {n prec : ℕ}

/-- **The dyadic Krawczyk test for a zero in `ℂ`**: let `P` and `Q` be expressions in two real
variables that give the real and imaginary parts of `f : ℂ → ℂ`, as functions of the real and
imaginary parts of `z`. If the dyadic Krawczyk test succeeds for the system `(P, Q)` on the box
`[lo, hi]`, then `f` has exactly one zero in the rectangle `[lo 0, hi 0] ×ℂ [lo 1, hi 1]`.
For holomorphic `f` the Jacobian of `(P, Q)` is the matrix `[[a, -b], [b, a]]` of
multiplication by `f'(z) = a + b i`, so `Y` can be taken as the matrix of an approximation of
`1 / f'(z₀)`. -/
theorem existsUnique_eq_zero_of_krawczykTest_complex {f : ℂ → ℂ}
    {P Q : RatArithExpr (Fin 2)} {lo hi x₀ : Fin 2 → ℚ} {Y : Matrix (Fin 2) (Fin 2) ℚ}
    (hP : ∀ z : ℂ, P.toArithExpr.eval ![z.re, z.im] = (f z).re)
    (hQ : ∀ z : ℂ, Q.toArithExpr.eval ![z.re, z.im] = (f z).im)
    (h : krawczykTest prec ![P, Q] lo hi x₀ Y = true) :
    ∃! z : ℂ, z ∈ Icc (lo 0 : ℝ) (hi 0) ×ℂ Icc (lo 1 : ℝ) (hi 1) ∧ f z = 0 := by
  refine (((finTwoArrowEquiv ℝ).trans Complex.equivRealProd.symm).existsUnique_congr
    fun x ↦ ?_).1 (existsUnique_eq_zero_of_krawczykTest h)
  have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  simp [Complex.mem_reProdIm, Complex.ext_iff, funext_iff, Fin.forall_fin_two, Pi.le_def,
    ← hP, ← hQ, hx]
  tauto

/-- The coordinate `v j` of the eigenvector in `ConvexAnalysis.RatArithExpr.eigenSystem`: the
constant `1` for `j = 0` (the normalization `v 0 = 1`), the variable `x j` otherwise. -/
def eigenVecVar (j : Fin (n + 1)) : RatArithExpr (Fin (n + 1)) :=
  if j = 0 then const 1 else var j

/-- The value of `ConvexAnalysis.RatArithExpr.eigenVecVar j` at `x`. -/
theorem eval_eigenVecVar (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (eigenVecVar j).toArithExpr.eval x = if j = 0 then 1 else x j := by
  unfold eigenVecVar
  split_ifs <;> simp [toArithExpr, ArithExpr.eval]

/-- **The eigenpair system** of a rational matrix `A` of size `n + 1`: the equations
`(A v)ᵢ - λ vᵢ = 0` for `i : Fin (n + 1)` in the variables `x : Fin (n + 1) → ℝ`, where
`x 0 = λ` is the eigenvalue and `x j` for `j ≠ 0` are the coordinates of the eigenvector `v`,
normalized by `v 0 = 1` (`ConvexAnalysis.RatArithExpr.eval_eigenSystem`). -/
def eigenSystem (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (i : Fin (n + 1)) :
    RatArithExpr (Fin (n + 1)) :=
  sub ((List.finRange (n + 1)).foldr (fun j acc ↦ add (mul (const (A i j)) (eigenVecVar j)) acc)
    (const 0)) (mul (var 0) (eigenVecVar i))

/-- The value of the eigenpair system `ConvexAnalysis.RatArithExpr.eigenSystem A` at `x` is
`(A v)ᵢ - λ vᵢ` for `λ = x 0` and `v = (1, x 1, …, x n)`. -/
theorem eval_eigenSystem (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    (eigenSystem A i).toArithExpr.eval x =
      (A.map (Rat.cast : ℚ → ℝ) *ᵥ fun j ↦ if j = 0 then 1 else x j) i -
        x 0 * if i = 0 then 1 else x i := by
  have key : ∀ l : List (Fin (n + 1)),
      (l.foldr (fun j acc ↦ add (mul (const (A i j)) (eigenVecVar j)) acc)
        (const 0)).toArithExpr.eval x =
        (l.map fun j ↦ (A i j : ℝ) * (eigenVecVar j).toArithExpr.eval x).sum := by
    intro l
    induction l with
    | nil => simp [toArithExpr, ArithExpr.eval]
    | cons j l ih => simp [toArithExpr, ArithExpr.eval, ih]
  simp only [eigenSystem, sub, toArithExpr, ArithExpr.eval, key, eval_eigenVecVar]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_def, sub_eq_add_neg]

/-- **The dyadic Krawczyk test for an eigenpair**: if the test succeeds for the eigenpair system
`ConvexAnalysis.RatArithExpr.eigenSystem A` on the box `[lo, hi]` (coordinate `0` for the
eigenvalue, coordinates `i ≠ 0` for the eigenvector), then the matrix `A` has exactly one
eigenpair `(λ, v)` with `λ ∈ [lo 0, hi 0]`, `v i ∈ [lo i, hi i]` for `i ≠ 0` and `v 0 = 1`. This
is the verification of an eigenpair by a nonlinear system with one frozen component of the
eigenvector ([Rump, Section 13.4][Rump2010]). -/
theorem existsUnique_eigenpair_of_krawczykTest {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ}
    {lo hi x₀ : Fin (n + 1) → ℚ} {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ}
    (h : krawczykTest prec (eigenSystem A) lo hi x₀ Y = true) :
    ∃! p : ℝ × (Fin (n + 1) → ℝ), (p.1 ∈ Icc (lo 0 : ℝ) (hi 0) ∧
      ∀ i, i ≠ 0 → p.2 i ∈ Icc (lo i : ℝ) (hi i)) ∧ p.2 0 = 1 ∧
      A.map (Rat.cast : ℚ → ℝ) *ᵥ p.2 = p.1 • p.2 := by
  obtain ⟨x, ⟨hx, hF⟩, huniq⟩ := existsUnique_eq_zero_of_krawczykTest h
  set v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun x j ↦ if j = 0 then 1 else x j with hv
  have hsys : ∀ x : Fin (n + 1) → ℝ, (fun k ↦ (eigenSystem A k).toArithExpr.eval x) = 0 ↔
      A.map (Rat.cast : ℚ → ℝ) *ᵥ v x = x 0 • v x := fun x ↦ by
    simp only [funext_iff, eval_eigenSystem, Pi.zero_apply, sub_eq_zero, Pi.smul_apply,
      smul_eq_mul, hv]
  refine ⟨(x 0, v x), ⟨⟨⟨hx.1 0, hx.2 0⟩, fun i hi ↦ ?_⟩, by simp [v], (hsys x).1 hF⟩, ?_⟩
  · simpa [v, hi] using And.intro (hx.1 i) (hx.2 i)
  · rintro ⟨μ, w⟩ ⟨⟨hμ, hw⟩, hw0, hA⟩
    dsimp only at hμ hw hw0 hA
    set y : Fin (n + 1) → ℝ := fun j ↦ if j = 0 then μ else w j with hy
    have hvy : v y = w := funext fun j ↦ by
      by_cases hj : j = 0
      · subst hj; simp [v, hw0]
      · simp [v, y, hj]
    have hyx : y = x := by
      refine huniq y ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, (hsys y).2 ?_⟩
      · by_cases hi : i = 0
        · subst hi; simpa [y] using hμ.1
        · simpa [y, hi] using (hw i hi).1
      · by_cases hi : i = 0
        · subst hi; simpa [y] using hμ.2
        · simpa [y, hi] using (hw i hi).2
      · rw [hvy]; simpa [y] using hA
    subst hyx
    simp only [Prod.mk.injEq]
    exact ⟨by simp [y], hvy.symm⟩

/-- **The matrix square root system** of a rational `m × m` matrix `A`: the equations
`(X * X) i j - A i j = 0` in the variables `x : Fin (m * m) → ℝ`, the entries of `X` row by row
(`ConvexAnalysis.matrixFinEquiv`, `ConvexAnalysis.RatArithExpr.eval_mulSelfSystem`); the
equation for the entry `(i, j)` has the index `finProdFinEquiv (i, j)`. -/
def mulSelfSystem {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (k : Fin (m * m)) :
    RatArithExpr (Fin (m * m)) :=
  sub ((List.finRange m).foldr (fun l acc ↦ add (mul (var (finProdFinEquiv
    ((finProdFinEquiv.symm k).1, l))) (var (finProdFinEquiv (l, (finProdFinEquiv.symm k).2)))) acc)
    (const 0)) (const (A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))

/-- The value of the matrix square root system `ConvexAnalysis.RatArithExpr.mulSelfSystem A` at
the entries of `X` is `(X * X) i j - A i j`. -/
theorem eval_mulSelfSystem {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (X : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (mulSelfSystem A (finProdFinEquiv (i, j))).toArithExpr.eval (matrixFinEquiv ℝ m m X) =
      (X * X) i j - A i j := by
  have key : ∀ l : List (Fin m),
      (l.foldr (fun l acc ↦ add (mul (var (finProdFinEquiv (i, l)))
        (var (finProdFinEquiv (l, j)))) acc) (const 0)).toArithExpr.eval
          (matrixFinEquiv ℝ m m X) = (l.map fun l ↦ X i l * X l j).sum := by
    intro l
    induction l with
    | nil => simp [toArithExpr, ArithExpr.eval]
    | cons j l ih => simp [toArithExpr, ArithExpr.eval, ih]
  simp only [mulSelfSystem, Equiv.symm_apply_apply, sub, toArithExpr, ArithExpr.eval, key]
  simp [Matrix.mul_apply, Fin.sum_univ_def, sub_eq_add_neg]

/-- **The dyadic Krawczyk test for a matrix square root**: if the test succeeds for the system
`ConvexAnalysis.RatArithExpr.mulSelfSystem A` on the box of the matrices `lo ≤ X ≤ hi` (entrywise,
flattened by `ConvexAnalysis.matrixFinEquiv`), with the center `X₀` and the approximate inverse
`Y` of the Jacobian `H ↦ X₀ H + H X₀` (in the flattened coordinates), then `A` has exactly one
square root `X * X = A` with `lo i j ≤ X i j ≤ hi i j` for all `i`, `j`. -/
theorem existsUnique_mul_self_eq_of_krawczykTest {m : ℕ} {A lo hi X₀ : Matrix (Fin m) (Fin m) ℚ}
    {Y : Matrix (Fin (m * m)) (Fin (m * m)) ℚ}
    (h : krawczykTest prec (mulSelfSystem A) (matrixFinEquiv ℚ m m lo) (matrixFinEquiv ℚ m m hi)
      (matrixFinEquiv ℚ m m X₀) Y = true) :
    ∃! X : Matrix (Fin m) (Fin m) ℝ, (∀ i j, X i j ∈ Icc (lo i j : ℝ) (hi i j)) ∧
      X * X = A.map (Rat.cast : ℚ → ℝ) := by
  refine ((matrixFinEquiv ℝ m m).existsUnique_congr fun X ↦ ?_).2
    (existsUnique_eq_zero_of_krawczykTest h)
  simp only [mem_Icc, Pi.le_def, funext_iff, Pi.zero_apply, ← forall_and,
    ← finProdFinEquiv.forall_congr_right, Prod.forall, eval_mulSelfSystem,
    matrixFinEquiv_apply_finProdFinEquiv, sub_eq_zero, Matrix.ext_iff.symm, Matrix.map_apply]

end RatArithExpr

/-- **A complex root of a real cubic, by a Krawczyk test computed in the kernel**: the
polynomial `z³ - 2 z + 2` has exactly one root in the square of side `2 · 10⁻¹⁴` around
`0.8846461771193157 + 0.5897428050222055 i`. (It has one real root, near `-1.7693`, since its
discriminant `-76` is negative, and this root and its conjugate.) The test is applied to the
real and imaginary parts `x³ - 3 x y² - 2 x + 2` and `3 x² y - y³ - 2 y` with the matrix of
`1 / f'(z₀) ≈ -0.06764814 - 0.30442763 i` as `Y`
(`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest_complex`). -/
theorem existsUnique_cubic_complex_root :
    ∃! z : ℂ, z ∈ Icc (0.8846461771193157 - 1e-14) (0.8846461771193157 + 1e-14) ×ℂ
      Icc (0.5897428050222055 - 1e-14) (0.5897428050222055 + 1e-14) ∧ z ^ 3 - 2 * z + 2 = 0 := by
  have h := RatArithExpr.existsUnique_eq_zero_of_krawczykTest_complex (prec := 60)
    (f := fun z ↦ z ^ 3 - 2 * z + 2)
    (P := .var 0 ^ 3 - 3 * .var 0 * .var 1 ^ 2 - 2 * .var 0 + 2)
    (Q := 3 * .var 0 ^ 2 * .var 1 - .var 1 ^ 3 - 2 * .var 1)
    (lo := ![0.8846461771193157 - 1e-14, 0.5897428050222055 - 1e-14])
    (hi := ![0.8846461771193157 + 1e-14, 0.5897428050222055 + 1e-14])
    (x₀ := ![0.8846461771193157, 0.5897428050222055])
    (Y := !![-0.06764814, 0.30442763; -0.30442763, -0.06764814])
    (fun z ↦ by
      simp [RatArithExpr.toArithExpr, RatArithExpr.sub, ArithExpr.eval, pow_succ]
      ring)
    (fun z ↦ by
      simp [RatArithExpr.toArithExpr, RatArithExpr.sub, ArithExpr.eval, pow_succ]
      ring)
    (by decide +kernel)
  simpa using h

/-- **An eigenpair with an irrational eigenvalue, by a Krawczyk test computed in the kernel**:
the matrix `A = [[2, 1, 0], [1, 3, 1], [0, 1, 4]]` has exactly one eigenpair `(λ, v)`,
`A v = λ v`, with `v 0 = 1`, `λ` within `10⁻¹⁴` of `4.732050807568877` and `v 1`, `v 2` within
`10⁻¹⁴` of `2.732050807568877` and `3.732050807568877`. (The exact eigenpair is `λ = 3 + √3`,
`v = (1, 1 + √3, 2 + √3)`; the other eigenvalues are `3` and `3 - √3`.) The test is applied to
`ConvexAnalysis.RatArithExpr.eigenSystem A`
(`ConvexAnalysis.RatArithExpr.existsUnique_eigenpair_of_krawczykTest`). -/
theorem existsUnique_eigenpair_three :
    ∃! p : ℝ × (Fin 3 → ℝ),
      (p.1 ∈ Icc (4.732050807568877 - 1e-14) (4.732050807568877 + 1e-14) ∧
        p.2 1 ∈ Icc (2.732050807568877 - 1e-14) (2.732050807568877 + 1e-14) ∧
        p.2 2 ∈ Icc (3.732050807568877 - 1e-14) (3.732050807568877 + 1e-14)) ∧
      p.2 0 = 1 ∧ !![2, 1, 0; 1, 3, 1; 0, 1, 4] *ᵥ p.2 = p.1 • p.2 := by
  have h := RatArithExpr.existsUnique_eigenpair_of_krawczykTest (prec := 60)
    (A := !![2, 1, 0; 1, 3, 1; 0, 1, 4])
    (lo := ![4.732050807568877 - 1e-14, 2.732050807568877 - 1e-14, 3.732050807568877 - 1e-14])
    (hi := ![4.732050807568877 + 1e-14, 2.732050807568877 + 1e-14, 3.732050807568877 + 1e-14])
    (x₀ := ![4.732050807568877, 2.732050807568877, 3.732050807568877])
    (Y := !![-0.04465820, -0.12200847, -0.16666667; 0.95534180, -0.12200847, -0.16666667;
      1.53269207, 0.45534180, -0.74401694])
    (by decide +kernel)
  have hA : (!![2, 1, 0; 1, 3, 1; 0, 1, 4] : Matrix (Fin 3) (Fin 3) ℚ).map (Rat.cast : ℚ → ℝ) =
      !![2, 1, 0; 1, 3, 1; 0, 1, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hA] at h
  refine (existsUnique_congr fun p ↦ ?_).1 h
  simp [Fin.forall_fin_succ]

/-- **A matrix square root, by a Krawczyk test computed in the kernel**: the matrix
`A = [[4, 1], [2, 3]]` has exactly one square root `X * X = A` whose entries lie within `10⁻¹⁴`
of those of `[[1.962116505790891, 0.2739514717088982], [0.5479029434177964, 1.688165034081993]]`.
(This is the principal square root `(√5 (A - 2) - √2 (A - 5)) / 3`, with the eigenvalues `√5`
and `√2`.) The test is applied to `ConvexAnalysis.RatArithExpr.mulSelfSystem A` in four
variables (`ConvexAnalysis.RatArithExpr.existsUnique_mul_self_eq_of_krawczykTest`). -/
theorem existsUnique_matrix_sqrt :
    ∃! X : Matrix (Fin 2) (Fin 2) ℝ,
      (X 0 0 ∈ Icc (1.962116505790891 - 1e-14) (1.962116505790891 + 1e-14) ∧
        X 0 1 ∈ Icc (0.2739514717088982 - 1e-14) (0.2739514717088982 + 1e-14) ∧
        X 1 0 ∈ Icc (0.5479029434177964 - 1e-14) (0.5479029434177964 + 1e-14) ∧
        X 1 1 ∈ Icc (1.688165034081993 - 1e-14) (1.688165034081993 + 1e-14)) ∧
      X * X = !![4, 1; 2, 3] := by
  have h := RatArithExpr.existsUnique_mul_self_eq_of_krawczykTest (prec := 60)
    (A := !![4, 1; 2, 3])
    (lo := !![1.962116505790891 - 1e-14, 0.2739514717088982 - 1e-14;
      0.5479029434177964 - 1e-14, 1.688165034081993 - 1e-14])
    (hi := !![1.962116505790891 + 1e-14, 0.2739514717088982 + 1e-14;
      0.5479029434177964 + 1e-14, 1.688165034081993 + 1e-14])
    (X₀ := !![1.962116505790891, 0.2739514717088982; 0.5479029434177964, 1.688165034081993])
    (Y := !![0.26042072, -0.04006473, -0.02003236, 0.00650161;
      -0.02003236, 0.28045308, 0.00325080, -0.02328317;
      -0.04006473, 0.01300322, 0.28045308, -0.04656634;
      0.00650161, -0.04656634, -0.02328317, 0.30373625])
    (by decide +kernel)
  have hA : (!![4, 1; 2, 3] : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.cast : ℚ → ℝ) =
      !![4, 1; 2, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hA] at h
  refine (existsUnique_congr fun X ↦ ?_).1 h
  simp [Fin.forall_fin_two, and_assoc]

end ConvexAnalysis
