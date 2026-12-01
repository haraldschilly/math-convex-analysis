/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.BallArithmetic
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
* `ConvexAnalysis.existsUnique_sub_exp_neg_eq_zero_krawczyk`,
  `ConvexAnalysis.existsUnique_mul_log_eq_one`,
  `ConvexAnalysis.existsUnique_circle_inter_hyperbola_krawczyk`: `x = exp (-x)` within `10⁻¹⁵`,
  `x log x = 1` within `10⁻¹⁴` and the circle and the hyperbola within `10⁻¹³`, by the dyadic
  Krawczyk test `ConvexAnalysis.RatArithExpr.krawczykTest`, evaluated by the kernel: the
  derivatives are computed symbolically, and no bound is proved by hand.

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
  precision `2⁻⁶⁰`, and `decide +kernel` checks the result (about `0.1`–`0.2` seconds each);
  `simp` translates the expressions into the usual notation.

## References

* [J. B. van den Berg, J.-P. Lessard, *Rigorous numerics in dynamics*][vandenBergLessard2015],
  Notices Amer. Math. Soc. 62 (2015), 1057–1061.
* [S. M. Rump, *Verification methods: Rigorous results using floating-point arithmetic*][Rump2010],
  Acta Numerica 19 (2010), 287–449.

## Tags

computer-assisted proof, rigorous numerics, radii polynomial, interval arithmetic, ball
arithmetic, `dyadic_interval`, Krawczyk test, omega constant
-/

@[expose] public section

open Set Metric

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
theorem existsUnique_sub_exp_neg_eq_zero_krawczyk :
    ∃! x : ℝ, x ∈ Icc (0.5671432904097838 - 1e-15) (0.5671432904097838 + 1e-15) ∧
      x - Real.exp (-x) = 0 := by
  have h := RatArithExpr.existsUnique_eq_zero_of_krawczykTest_real (prec := 60)
    (e := .var 0 - .exp (-.var 0)) (lo := 0.5671432904097838 - 1e-15)
    (hi := 0.5671432904097838 + 1e-15) (x₀ := 0.5671432904097838) (y := 0.63810374)
    (by decide +kernel)
  simpa [RatArithExpr.toArithExpr, RatArithExpr.sub, ArithExpr.eval, sub_eq_add_neg] using h

/-- **`x log x = 1` by a Krawczyk test computed in the kernel**: the equation has exactly one
solution in `[x₀ - 10⁻¹⁴, x₀ + 10⁻¹⁴]` for `x₀ = 1.763222834351897` (the solution is
`1 / W(1) = e^Ω`). The symbolic derivative `log x + x x⁻¹` uses the logarithm and the inverse in
dyadic interval arithmetic; `y = 0.63817 ≈ 1 / (1 + log x₀)`. -/
theorem existsUnique_mul_log_eq_one :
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

end ConvexAnalysis
