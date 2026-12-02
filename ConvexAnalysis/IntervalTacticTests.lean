/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

import ConvexAnalysis.IntervalTactic

/-!
# Tests of the tactics `dyadic_bound` and `dyadic_unique_zero`

Examples of the goal shapes and functions that the tactics of `ConvexAnalysis.IntervalTactic`
handle, and of the errors they report on unsupported terms, false bounds, irrational endpoints
and boxes without a unique zero. The library builds this file, so the tests run in CI; each
kernel check here takes well under a second.

## Tags

interval arithmetic, tactic, tests
-/

open Set

namespace ConvexAnalysis.IntervalTacticTests

/-- A definition that the reification unfolds. -/
noncomputable def g (x : ℝ) : ℝ := x ^ 2 + 1

/-- A definition that unfolds to an unsupported term. -/
noncomputable def h (x : ℝ) : ℝ := x ^ 2 + Real.sin x

/-! ### `dyadic_bound` -/

example : ∀ x ∈ Icc (0 : ℝ) 10, x * Real.exp (-x) < 0.37 := by dyadic_bound

example : ∀ x ∈ Icc (1 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 1, x * y ≤ x ^ 2 + y / 2 ∧ √x > 0.9 := by
  dyadic_bound

example : ∀ x ∈ Icc (-2 : ℝ) 2, 1 ≤ g x := by dyadic_bound

example : ∀ x ∈ Icc (0.5 : ℝ) 2, x⁻¹ + x ^ (-2 : ℤ) ≥ 0.74 ∧ x ^ (3 : ℝ) / 9 ≤ 1 := by
  dyadic_bound

example : ∀ x ∈ Icc (-1 : ℝ) 1, |x| ≤ 1 ∧ Real.log (2 + x) < 1.1 := by dyadic_bound

example : ∀ x ∈ Icc (0.1 : ℝ) 1, Real.exp x ≤ 1 + x + x ^ 2 := by dyadic_bound

example : ∀ x : Fin 2 → ℝ, x ∈ Icc (fun _ ↦ -1) (fun _ ↦ 1) → x 0 * x 1 ≠ 2 := by dyadic_bound

example : ∀ x : Fin 2 → ℝ, x ∈ Icc ![-1, -1] ![1, 1] → x 0 ^ 2 + x 1 ^ 2 + 1 / 10 ≠ 0 := by
  dyadic_bound

example : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ¬ (x ^ 2 + y ^ 2 = 3 ∧ x = y) := by
  dyadic_bound (mvfWidth := 0)

example : ∀ x : Fin 2 → ℝ, x ∈ Icc 0 1 → x 0 * x 1 ≤ 1.01 := by dyadic_bound

example : ∀ x : Fin 2 → ℝ, x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1 →
    ¬ (x 0 ^ 2 + x 1 ^ 2 = 3 ∧ x 0 = x 1) := by
  dyadic_bound

example : ∀ x ∈ Icc (1 : ℝ) 2, x ^ (-1 : ℝ) ≤ 1 ∧ x ^ (2 : ℝ) ≥ 1 := by dyadic_bound

example : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
    max x y ≥ -1.01 ∧ min x (y ^ 2) ≤ 1.01 ∧ max (x - y) 0 ≤ 2.01 := by
  dyadic_bound

example : ∀ x : Fin 2 → ℝ, x ∈ Icc ![-1, -1] ![1, 1] →
    max (x 0 + x 1) 0 - max (x 0 - x 1) 0 ≥ -2.01 := by
  dyadic_bound

/-! Empty boxes: the bounds hold vacuously, and no counterexample is reported. -/

example : ∀ x ∈ Icc (1 : ℝ) 0, x ≤ -5 := by dyadic_bound

example : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0.5 : ℝ) 0.25, x * y ≥ 3 := by dyadic_bound

example : ∀ x : Fin 2 → ℝ, x ∈ Icc ![0, 1] ![1, 0] → x 0 + x 1 > 7 := by dyadic_bound

example : ∀ x : Fin 2 → ℝ, x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 2 1 → Real.exp (x 0) < 0 := by
  dyadic_bound

/-! ### `dyadic_unique_zero` -/

example : ∃! x ∈ Icc (1 : ℝ) 2, x ^ 2 = 2 := by dyadic_unique_zero

example : ∃! x ∈ Icc (0 : ℝ) 1, Real.exp x = 3 * x := by dyadic_unique_zero

example : ∃! x : ℝ, x ∈ Icc (1.324717957244746 - 1e-14) (1.324717957244746 + 1e-14) ∧
    x ^ 3 = x + 1 := by
  dyadic_unique_zero

example : ∃! x ∈ Icc (0.4 : ℝ) 0.5, √x = 1 / (x + 1) := by dyadic_unique_zero

example : ∃! x : Fin 3 → ℝ, x ∈ Icc ![0.3, 0.12, 0.55] ![0.32, 0.14, 0.57] ∧
    x 0 + x 1 + x 2 = 1 ∧ x 0 * x 1 = 0.04 ∧ x 2 ^ 2 = x 0 := by
  dyadic_unique_zero

/-! ### Errors -/

/--
error: the bound was not proved at the precision 2^-30 (mean value form on pieces of width at most
10): a box at the maximal depth 40 remained (option `depth`); it failed on the box [0.979361,
0.979361].
The bound is false: at the point [0.980225, 0.980225] the value lies in [0.367807, 0.367807].
-/
#guard_msgs (whitespace := lax) in
example : ∀ x ∈ Icc (0 : ℝ) 10, x * Real.exp (-x) < 0.3678 := by dyadic_bound

/--
error: the bound was not proved at the precision 2^-30 (mean value form on pieces of width at most
1): a box at the maximal depth 40 remained (option `depth`); it failed on the box [0.000000,
0.000000].
Try a larger `depth`, `maxBoxes` or `prec`, or a tighter form of the expression. A bound that is
attained (with equality) cannot be proved this way.
-/
#guard_msgs (whitespace := lax) in
example : ∀ x ∈ Icc (0 : ℝ) 1, Real.exp x ≤ 1 + x + x ^ 2 := by dyadic_bound

/--
error: unsupported term
  Real.sin x
The tactic handles rational constants, the variables, `+`, `-`, `*`, `/`, `⁻¹`, `^` with numeral
exponents, `Real.exp`, `Real.log`, `√`, `|·|`, `max` and `min`.
-/
#guard_msgs (whitespace := lax) in
example : ∀ x ∈ Icc (0 : ℝ) 1, Real.sin x ≤ 1 := by dyadic_bound

/-- error: the upper endpoint Real.pi is not a rational number -/
#guard_msgs (whitespace := lax) in
example : ∀ x ∈ Icc (0 : ℝ) Real.pi, x ≤ 4 := by dyadic_bound

/--
error: unsupported bound
  x ≤ 1 → x < 2
Expected `<`, `≤`, `>`, `≥`, `≠`, a conjunction of these, or the negation `¬ (l₁ = r₁ ∧ …)` of a
system of equations.
-/
#guard_msgs (whitespace := lax) in
example : ∀ x ∈ Icc (0 : ℝ) 1, x ≤ 1 → x < 2 := by dyadic_bound

/--
error: unknown option foo; the options are [prec, depth, mvfWidth, maxBoxes]
-/
#guard_msgs (whitespace := lax) in
example : ∀ x ∈ Icc (0 : ℝ) 1, x ^ 2 ≤ 1 := by dyadic_bound (foo := 1)

/--
error: unknown option depth; the options are [prec]
-/
#guard_msgs (whitespace := lax) in
example : ∃! x ∈ Icc (1 : ℝ) 2, x ^ 2 = 2 := by dyadic_unique_zero (depth := 3)

/--
error: unsupported term
  h x
After unfolding: unsupported term
  Real.sin x
The tactic handles rational constants, the variables, `+`, `-`, `*`, `/`, `⁻¹`, `^` with numeral
exponents, `Real.exp`, `Real.log`, `√`, `|·|`, `max` and `min`.
-/
#guard_msgs (whitespace := lax) in
example : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ 2 := by dyadic_bound

/--
error: the bound was not proved at the precision 2^-30 (mean value form on pieces of width at most
7/10): a box at the maximal depth 40 remained (option `depth`); it failed on the box [0.300000,
0.300000].
Try a larger `depth`, `maxBoxes` or `prec`, or a tighter form of the expression. A bound that is
attained (with equality) cannot be proved this way.
-/
#guard_msgs (whitespace := lax) in
example : ∀ x ∈ Icc (0.3 : ℝ) 1, 0.3 ≤ x := by dyadic_bound

/--
error: the box is degenerate: a lower endpoint is not below the upper one
-/
#guard_msgs (whitespace := lax) in
example : ∃! x ∈ Icc (1 : ℝ) 1, x = 1 := by dyadic_unique_zero

/--
error: the box is degenerate: a lower endpoint is not below the upper one
-/
#guard_msgs (whitespace := lax) in
example : ∃! x ∈ Icc (1 : ℝ) 0, x = 1 := by dyadic_unique_zero

/--
error: the bound was not proved at the precision 2^-30 (mean value form on pieces of width at most
1): a box at the maximal depth 3 remained (option `depth`); it failed on the box [0.375000,
0.500000].
Try a larger `depth`, `maxBoxes` or `prec`, or a tighter form of the expression. A bound that is
attained (with equality) cannot be proved this way.
-/
#guard_msgs (whitespace := lax) in
example : ∀ x ∈ Icc (0 : ℝ) 1, x * (1 - x) ≤ 0.25 := by dyadic_bound (depth := 3)

/--
error: no unique zero was proved: the Jacobian is singular at [0.000000] (in floating point
arithmetic); the box may contain several zeros or a multiple zero
-/
#guard_msgs (whitespace := lax) in
example : ∃! x ∈ Icc (-1 : ℝ) 1, x ^ 2 = 1 / 4 := by dyadic_unique_zero

/--
error: no unique zero was proved: the Krawczyk and the Hansen–Sengupta tests fail at the precision
2^-53, 2^-83 with x₀ = [-0.050000] (Newton's method from the midpoint left the box) and Y ≈
[[133.333333]]. The box may contain no zero or several, or be too wide; try a smaller box around a
simple zero.
-/
#guard_msgs (whitespace := lax) in
example : ∃! x ∈ Icc (-1 : ℝ) 0.9, x ^ 3 = 1 := by dyadic_unique_zero

/--
error: unsupported term
  Real.cos x
The tactic handles rational constants, the variables, `+`, `-`, `*`, `/`, `⁻¹`, `^` with numeral
exponents, `Real.exp`, `Real.log`, `√`, `|·|`, `max` and `min`.
-/
#guard_msgs (whitespace := lax) in
example : ∃! x ∈ Icc (0 : ℝ) 1, x = Real.cos x := by dyadic_unique_zero

end ConvexAnalysis.IntervalTacticTests
