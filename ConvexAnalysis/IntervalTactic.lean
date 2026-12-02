/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.HansenSengupta
public import ConvexAnalysis.IntervalBranchAndBound
public meta import ConvexAnalysis.HansenSengupta
public meta import ConvexAnalysis.IntervalBranchAndBound
public meta import Mathlib.Tactic.NormNum.Core

/-!
# Tactics for verified bounds and unique zeros

The tests of `ConvexAnalysis.IntervalBranchAndBound`, `ConvexAnalysis.IntervalDyadic` and
`ConvexAnalysis.HansenSengupta` work with expressions `ConvexAnalysis.RatArithExpr`, which a
statement about real numbers does not contain. This file translates real terms into such
expressions, with a proof that the value of the expression is the term (**reification**), and
builds two tactics on top, which turn a goal into a test, find its parameters outside the kernel
and let the kernel check it with `decide +kernel`:

* `dyadic_bound` proves `∀ x ∈ Set.Icc a b, f x < c` (also `≤`, `>`, `≥`, `≠`, conjunctions,
  and `¬ (f₁ x = g₁ x ∧ …)`), for one or several real variables or a vector `x : Fin n → ℝ`, by
  the bound and exclusion tests of dyadic branch and bound;
* `dyadic_unique_zero` proves `∃! x ∈ Set.Icc a b, f x = g x` and square systems on boxes in
  `Fin n → ℝ` by the dyadic Krawczyk test or, if it fails, the Hansen–Sengupta test.

```
example : ∀ x ∈ Set.Icc (0 : ℝ) 10, x * Real.exp (-x) < 0.3679 := by dyadic_bound
example : ∃! x ∈ Set.Icc (1 : ℝ) 2, x ^ 2 = 2 := by dyadic_unique_zero
```

## Main definitions

* `ConvexAnalysis.IntervalTactic.reify`: the reification of a real term built from rational
  constants, the variables, `+`, `-`, `*`, `/`, `⁻¹`, powers with numeral exponents (natural or
  integer, also as real exponents), `Real.exp`, `Real.log`, `√`, `|·|` (as `√(x²)`), `max` and
  `min` (as `(x + y ± |x - y|) / 2`), unfolding other definitions.
* The tactics `dyadic_bound` and `dyadic_unique_zero`, with the options
  `ConvexAnalysis.IntervalTactic.Config` (`prec`, `depth`, `mvfWidth`, `maxBoxes`).

## Main statements

* `ConvexAnalysis.RatArithExpr.eval_add_of`, `ConvexAnalysis.RatArithExpr.eval_exp_of`, …: the
  value of an expression from the values of its parts, the steps of the proof that the
  reification builds.
* `ConvexAnalysis.IntervalTactic.lt_of_strictUpperBoundTest`, …,
  `ConvexAnalysis.IntervalTactic.not_of_exclusionTest`,
  `ConvexAnalysis.IntervalTactic.existsUnique_of_hasUniqueZero`: the conclusions of the tests in
  the form of the goals, with the user's terms related to the expressions and the rational box.

## Implementation notes

* Reification produces proofs. For each node it returns the expression as a value (for the
  computations in the elaborator), as a term, and a proof of `e.toArithExpr.eval v = t` from the
  lemmas `ConvexAnalysis.RatArithExpr.eval_add_of`, …; a variable is `rfl` (`v` is
  `![x₀, …, xₙ₋₁]` for real variables and `x` itself for a vector). A closed subterm whose value
  `norm_num` computes as a rational `q` becomes the constant `q`, with a proof of `(q : ℝ) = t` by
  `norm_num`; so `0.3679`, `1 / 3`, `2⁻¹` and `(3 : ℝ) ^ 2` are constants and the user's numerals
  stay in the statement. This was chosen over building the expression first and proving the
  equation by `simp` and `ring`: the proof follows the term, needs no normal form, and the kernel
  checks only applications of the lemmas. Definitions outside the namespaces `Real`, `Complex`,
  `Classical`, `NNReal`, `Nat`, `Int` and `Rat` are unfolded when no rule applies.
* Equations `l = r` become `l - r`, or `l` if `r` is `0`; a bound with a rational constant on one
  side bounds the other side, otherwise the difference is compared with `0`.
* Search outside the kernel. The tests are ordinary computable functions, so the elaborator runs
  them in compiled code (`meta import` of the test modules) before the kernel does, which is
  hundreds of times faster: `dyadic_bound` reruns the bisection with counts and a budget of
  boxes (`maxBoxes`), tries the widths `W, W/4, …, W/256, 0` of the mean value form for the
  widest side `W` of the box and takes the one with the fewest evaluations (a mean value form
  counted as `n + 2` natural extensions), and on failure reports the box and, if the enclosure at
  a point of a grid refutes the bound, the counterexample. `dyadic_unique_zero` computes `x₀` by
  Newton's method from the midpoint and `Y` as the inverse Jacobian at `x₀` in floating point
  (rounded to `12` digits), and the precision as about `20` bits below the smallest half-width
  of the box (at least `53` bits); it tries the Krawczyk test, then the Hansen–Sengupta test,
  then both `30` bits finer. Floating point arithmetic enters only this search: the kernel checks
  the test with the rational data in exact dyadic arithmetic, so a wrong guess can only make the
  tactic fail.
* The kernel evaluates exactly the test that succeeded in the elaborator, so its cost is the
  one measured in `ConvexAnalysis.ComputerAssistedProofs` for hand-written tests (about `0.5`
  milliseconds per dyadic operation); the reification proof costs a few milliseconds.
* Not supported: trigonometric functions (`ConvexAnalysis.ArithExpr` has none), real powers with
  non-integer exponents, open or half-open boxes, boxes whose endpoints depend on other variables,
  several separate variables in `∃!` (use `Fin n → ℝ`), and a tactic for global minima (the test
  `ConvexAnalysis.RatArithExpr.minimumTest` is applied by hand).
* Searches on 2026-12-01 (Mathlib `5a27f5e`): Mathlib's `inclusion` tactic (`dyadic_interval`)
  proves bounds by proof-producing interval evaluation of the goal term itself, operation by
  operation, with uniform splitting (`binSplit`); it has no expression type, no derivatives, no
  mean value form and no existence tests, and its reification is not reusable for
  `RatArithExpr`. `Mathlib.Tactic.Bound` proves inequalities by monotonicity lemmas, `polyrith`
  and `linear_combination` prove equalities in rings; neither evaluates numerically. No Mathlib
  pull request (any state) matches "reify interval", "interval_bound", "verified bound tactic",
  "Krawczyk" or "unique root tactic". The library LeanCert (`alerad/leancert`, Apache 2.0)
  reifies real terms into its own expression type with `sin`, `cos`, `atan`, … and proves bounds,
  root existence and uniqueness, global bounds and integrals; by default its checks trust compiled
  code (the axiom `Lean.ofReduceBool`), with a mode that uses the kernel only. Nothing was
  adapted from it. The names `dyadic_bound` and `dyadic_unique_zero` follow Mathlib's
  `dyadic_interval` and avoid LeanCert's `interval_*` tactics and Mathlib's `interval_cases`.

## References

* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990.

## Tags

reification, tactic, interval arithmetic, branch and bound, Krawczyk test, Hansen–Sengupta test,
verified computation, computer-assisted proof
-/

@[expose] public section

open Set

namespace ConvexAnalysis

namespace RatArithExpr

/-! ### Reification lemmas

Each lemma computes the value of an expression from the values of its parts. The reification
metaprogram `ConvexAnalysis.IntervalTactic.reify` builds the expression and chains these lemmas
into a proof that its value is the given real term. -/

variable {ι : Type*} {x : ι → ℝ} {a b : RatArithExpr ι} {s t : ℝ}

/-- The value of a constant, from the value of the rational number in `ℝ`. -/
theorem eval_const_of (x : ι → ℝ) {q : ℚ} {c : ℝ} (h : (q : ℝ) = c) :
    (const q).toArithExpr.eval x = c := h

/-- The value of the variable `x i`. -/
theorem eval_var (x : ι → ℝ) (i : ι) : (var i).toArithExpr.eval x = x i := rfl

/-- The value of a sum. -/
theorem eval_add_of (ha : a.toArithExpr.eval x = s) (hb : b.toArithExpr.eval x = t) :
    (add a b).toArithExpr.eval x = s + t := by
  rw [← ha, ← hb]; rfl

/-- The value of a difference. -/
theorem eval_sub_of (ha : a.toArithExpr.eval x = s) (hb : b.toArithExpr.eval x = t) :
    (sub a b).toArithExpr.eval x = s - t := by
  rw [← ha, ← hb, sub_eq_add_neg]; rfl

/-- The value of a negative. -/
theorem eval_neg_of (ha : a.toArithExpr.eval x = s) : (neg a).toArithExpr.eval x = -s := by
  rw [← ha]; rfl

/-- The value of a product. -/
theorem eval_mul_of (ha : a.toArithExpr.eval x = s) (hb : b.toArithExpr.eval x = t) :
    (mul a b).toArithExpr.eval x = s * t := by
  rw [← ha, ← hb]; rfl

/-- The value of an inverse. -/
theorem eval_inv_of (ha : a.toArithExpr.eval x = s) : (inv a).toArithExpr.eval x = s⁻¹ := by
  rw [← ha]; rfl

/-- The value of a quotient. -/
theorem eval_div_of (ha : a.toArithExpr.eval x = s) (hb : b.toArithExpr.eval x = t) :
    (div a b).toArithExpr.eval x = s / t := by
  rw [← ha, ← hb, div_eq_mul_inv]; rfl

/-- The value of a natural power. -/
theorem eval_pow_of (ha : a.toArithExpr.eval x = s) (k : ℕ) :
    (pow a k).toArithExpr.eval x = s ^ k := by
  rw [← ha]; rfl

/-- The value of an integer power with a nonnegative exponent. -/
theorem eval_zpow_of (ha : a.toArithExpr.eval x = s) {k : ℕ} {m : ℤ} (hk : (k : ℤ) = m) :
    (pow a k).toArithExpr.eval x = s ^ m := by
  rw [← ha, ← hk, zpow_natCast]; rfl

/-- The value of an integer power with a negative exponent. -/
theorem eval_zpow_neg_of (ha : a.toArithExpr.eval x = s) {k : ℕ} {m : ℤ} (hk : -(k : ℤ) = m) :
    (inv (pow a k)).toArithExpr.eval x = s ^ m := by
  rw [← ha, ← hk, zpow_neg, zpow_natCast]; rfl

/-- The value of a real power with a natural number as exponent. -/
theorem eval_rpow_of (ha : a.toArithExpr.eval x = s) {k : ℕ} {m : ℝ} (hk : (k : ℝ) = m) :
    (pow a k).toArithExpr.eval x = s ^ m := by
  rw [← ha, ← hk, Real.rpow_natCast]; rfl

/-- The value of a real power with a negative integer as exponent. -/
theorem eval_rpow_neg_of (ha : a.toArithExpr.eval x = s) {k : ℕ} {m : ℝ} (hk : -(k : ℝ) = m) :
    (inv (pow a k)).toArithExpr.eval x = s ^ m := by
  have hm : m = ((-(k : ℤ) : ℤ) : ℝ) := by rw [← hk]; push_cast; rfl
  rw [← ha, hm, Real.rpow_intCast, zpow_neg, zpow_natCast]; rfl

/-- The value of an exponential. -/
theorem eval_exp_of (ha : a.toArithExpr.eval x = s) :
    (exp a).toArithExpr.eval x = Real.exp s := by
  rw [← ha]; rfl

/-- The value of a logarithm. -/
theorem eval_log_of (ha : a.toArithExpr.eval x = s) :
    (log a).toArithExpr.eval x = Real.log s := by
  rw [← ha]; rfl

/-- The value of a square root. -/
theorem eval_sqrt_of (ha : a.toArithExpr.eval x = s) : (sqrt a).toArithExpr.eval x = √s := by
  rw [← ha]; rfl

/-- The absolute value `|s| = √(s²)`. `ConvexAnalysis.ArithExpr` has no absolute value, so the
reification writes it in this form, whose natural interval extension encloses the interval
absolute value (up to the outward rounding of the square and of the root); its symbolic
derivative is undefined where `s = 0`. -/
theorem eval_abs_of (ha : a.toArithExpr.eval x = s) :
    (sqrt (pow a 2)).toArithExpr.eval x = |s| := by
  rw [← Real.sqrt_sq_eq_abs, ← ha]; rfl

/-- The maximum `max e₁ e₂ = (e₁ + e₂ + |e₁ - e₂|) / 2`, with the absolute value written as in
`ConvexAnalysis.RatArithExpr.eval_abs_of`. `ConvexAnalysis.ArithExpr` has no maximum; this form
lets the reification handle `max`, for example ReLU `max t 0`. -/
protected def max (e₁ e₂ : RatArithExpr ι) : RatArithExpr ι :=
  mul (const (1 / 2)) (add (add e₁ e₂) (sqrt (pow (sub e₁ e₂) 2)))

/-- The minimum `min e₁ e₂ = (e₁ + e₂ - |e₁ - e₂|) / 2`. -/
protected def min (e₁ e₂ : RatArithExpr ι) : RatArithExpr ι :=
  mul (const (1 / 2)) (sub (add e₁ e₂) (sqrt (pow (sub e₁ e₂) 2)))

/-- The value of a maximum. -/
theorem eval_max_of (ha : a.toArithExpr.eval x = s) (hb : b.toArithExpr.eval x = t) :
    (RatArithExpr.max a b).toArithExpr.eval x = max s t := by
  rw [RatArithExpr.max, eval_mul_of (eval_const_of x (c := 1 / 2) (by norm_num))
    (eval_add_of (eval_add_of ha hb) (eval_abs_of (eval_sub_of ha hb)))]
  rcases le_total s t with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring

/-- The value of a minimum. -/
theorem eval_min_of (ha : a.toArithExpr.eval x = s) (hb : b.toArithExpr.eval x = t) :
    (RatArithExpr.min a b).toArithExpr.eval x = min s t := by
  rw [RatArithExpr.min, eval_mul_of (eval_const_of x (c := 1 / 2) (by norm_num))
    (eval_sub_of (eval_add_of ha hb) (eval_abs_of (eval_sub_of ha hb)))]
  rcases le_total s t with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

/-- An equation `l = r` as the zero of the difference. -/
theorem eval_sub_eq_zero_iff_of (ha : a.toArithExpr.eval x = s) (hb : b.toArithExpr.eval x = t) :
    (sub a b).toArithExpr.eval x = 0 ↔ s = t := by
  rw [eval_sub_of ha hb, sub_eq_zero]

/-- An equation `l = r` with `r = 0` as the zero of `l`; the right side is related to `0` as a
rational number, in the form in which the reification proves that constants are rational. -/
theorem eval_eq_zero_iff_of (ha : a.toArithExpr.eval x = s) (ht : ((0 : ℚ) : ℝ) = t) :
    a.toArithExpr.eval x = 0 ↔ s = t := by
  rw [ha, ← ht, Rat.cast_zero]

end RatArithExpr

namespace IntervalTactic

open RatArithExpr Matrix

/-! ### Boxes with rational endpoints -/

variable {n m : ℕ}

/-- The empty vector of rationals in `ℝ`. -/
theorem cast_vecEmpty : (fun i ↦ (((![] : Fin 0 → ℚ) i : ℚ) : ℝ)) = ![] :=
  funext fun i ↦ i.elim0

/-- The vector `vecCons q lo` of rationals in `ℝ`. -/
theorem cast_vecCons {q : ℚ} {a : ℝ} {lo : Fin n → ℚ} {w : Fin n → ℝ} (hq : (q : ℝ) = a)
    (h : (fun i ↦ (lo i : ℝ)) = w) : (fun i ↦ ((vecCons q lo i : ℚ) : ℝ)) = vecCons a w := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using hq
  · simpa using congrFun h j

/-- A constant vector of rationals in `ℝ`. -/
theorem cast_const {q : ℚ} {a : ℝ} (hq : (q : ℝ) = a) :
    (fun i : Fin n ↦ (((fun _ : Fin n ↦ q) i : ℚ) : ℝ)) = fun _ ↦ a :=
  funext fun _ ↦ hq

/-- Membership in a box `[L, H]` whose endpoints are the rational vectors `lo` and `hi`. -/
theorem mem_Icc_cast_iff {lo hi : Fin n → ℚ} {L H : Fin n → ℝ}
    (hL : (fun i ↦ (lo i : ℝ)) = L) (hH : (fun i ↦ (hi i : ℝ)) = H) (x : Fin n → ℝ) :
    x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)) ↔ x ∈ Icc L H := by
  rw [hL, hH]

/-- The empty vector lies in the empty box. -/
theorem vecEmpty_mem_Icc :
    (![] : Fin 0 → ℝ) ∈ Icc (fun i ↦ (((![] : Fin 0 → ℚ) i : ℚ) : ℝ))
      (fun i ↦ (((![] : Fin 0 → ℚ) i : ℚ) : ℝ)) :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- A vector `vecCons y v` lies in the box with the rational endpoints `vecCons q lo` and
`vecCons r hi` if `y ∈ [q, r]` and `v ∈ [lo, hi]`. -/
theorem vecCons_mem_Icc {y : ℝ} {v : Fin n → ℝ} {q r : ℚ} {a b : ℝ} {lo hi : Fin n → ℚ}
    (hq : (q : ℝ) = a) (hr : (r : ℝ) = b) (hy : y ∈ Icc a b)
    (hv : v ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ))) :
    vecCons y v ∈
      Icc (fun i ↦ ((vecCons q lo i : ℚ) : ℝ)) (fun i ↦ ((vecCons r hi i : ℚ) : ℝ)) := by
  subst hq hr
  refine ⟨fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i, fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
  · simpa using hy.1
  · simpa using hv.1 j
  · simpa using hy.2
  · simpa using hv.2 j

/-- A box with rational endpoints and `hi i < lo i` for some `i` is empty: `dyadic_bound` proves
bounds on such a box vacuously. -/
theorem false_of_mem_Icc_of_lt {lo hi : Fin n → ℚ} {v : Fin n → ℝ}
    (hv : v ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ))) (i : Fin n) (h : hi i < lo i) :
    False :=
  (not_le.2 (Rat.cast_lt.2 h)) ((hv.1 i).trans (hv.2 i))

/-- Membership in a box of dimension one, by its coordinate. -/
theorem mem_Icc_vecCons_iff_one {q r : ℚ} {a b : ℝ} (hq : (q : ℝ) = a) (hr : (r : ℝ) = b)
    (x : Fin 1 → ℝ) :
    x ∈ Icc (fun i ↦ (((![q] : Fin 1 → ℚ) i : ℚ) : ℝ)) (fun i ↦ (((![r] : Fin 1 → ℚ) i : ℚ) : ℝ)) ↔
      x 0 ∈ Icc a b := by
  subst hq hr
  simp [Pi.le_def, Fin.forall_fin_one]

/-- Membership in a box, by its first coordinate and the others (`Fin.tail`). -/
theorem mem_Icc_vecCons_iff {q r : ℚ} {a b : ℝ} {lo hi : Fin n → ℚ} {Q : Prop}
    (hq : (q : ℝ) = a) (hr : (r : ℝ) = b) {x : Fin (n + 1) → ℝ}
    (h : Fin.tail x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)) ↔ Q) :
    x ∈ Icc (fun i ↦ ((vecCons q lo i : ℚ) : ℝ)) (fun i ↦ ((vecCons r hi i : ℚ) : ℝ)) ↔
      x 0 ∈ Icc a b ∧ Q := by
  subst hq hr
  rw [← h]
  simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.tail]
  tauto

/-! ### Systems of equations -/

/-- A system of one equation. -/
theorem system_eq_zero_iff_one {a : RatArithExpr (Fin m)} {x : Fin m → ℝ} {P : Prop}
    (h : a.toArithExpr.eval x = 0 ↔ P) :
    (fun k ↦ ((![a] : Fin 1 → RatArithExpr (Fin m)) k).toArithExpr.eval x) = 0 ↔ P := by
  rw [← h, funext_iff, Fin.forall_fin_one]
  rfl

/-- A system of equations `vecCons a F`, by its first equation and the others. -/
theorem system_eq_zero_iff_cons {a : RatArithExpr (Fin m)} {F : Fin (n + 1) → RatArithExpr (Fin m)}
    {x : Fin m → ℝ} {P Q : Prop} (ha : a.toArithExpr.eval x = 0 ↔ P)
    (h : (fun k ↦ (F k).toArithExpr.eval x) = 0 ↔ Q) :
    (fun k ↦ (vecCons a F k).toArithExpr.eval x) = 0 ↔ P ∧ Q := by
  rw [← ha, ← h, funext_iff, funext_iff, Fin.forall_fin_succ]
  simp

/-! ### Bounds and unique zeros in the form of the goals -/

variable {prec depth : ℕ} {mvfWidth : ℚ} {e : RatArithExpr (Fin n)} {lo hi : Fin n → ℚ} {c : ℚ}
  {x : Fin n → ℝ} {s t : ℝ}

/-- `s < t` from the strict upper bound test, for `s` the value of `e` at a point of the box and
`t` the bound. -/
theorem lt_of_strictUpperBoundTest (h : strictUpperBoundTest prec e lo hi c depth mvfWidth = true)
    (hx : x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)))
    (he : e.toArithExpr.eval x = s) (hc : (c : ℝ) = t) : s < t :=
  he ▸ hc ▸ eval_lt_of_strictUpperBoundTest h x hx

/-- `s ≤ t` from the upper bound test. -/
theorem le_of_upperBoundTest (h : upperBoundTest prec e lo hi c depth mvfWidth = true)
    (hx : x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)))
    (he : e.toArithExpr.eval x = s) (hc : (c : ℝ) = t) : s ≤ t :=
  he ▸ hc ▸ eval_le_of_upperBoundTest h x hx

/-- `t < s` from the strict lower bound test. -/
theorem lt_of_strictLowerBoundTest (h : strictLowerBoundTest prec e lo hi c depth mvfWidth = true)
    (hx : x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)))
    (he : e.toArithExpr.eval x = s) (hc : (c : ℝ) = t) : t < s :=
  he ▸ hc ▸ lt_eval_of_strictLowerBoundTest h x hx

/-- `t ≤ s` from the lower bound test. -/
theorem le_of_lowerBoundTest (h : lowerBoundTest prec e lo hi c depth mvfWidth = true)
    (hx : x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)))
    (he : e.toArithExpr.eval x = s) (hc : (c : ℝ) = t) : t ≤ s :=
  he ▸ hc ▸ le_eval_of_lowerBoundTest h x hx

/-- `s ≠ t` from the test `ConvexAnalysis.RatArithExpr.neTest`. -/
theorem ne_of_neTest (h : neTest prec e lo hi c depth mvfWidth = true)
    (hx : x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)))
    (he : e.toArithExpr.eval x = s) (hc : (c : ℝ) = t) : s ≠ t :=
  he ▸ hc ▸ eval_ne_of_neTest h x hx

/-- `¬ P` for a system of equations `P` from the exclusion test, at a point of the box. -/
theorem not_of_exclusionTest {m : ℕ} {F : Fin m → RatArithExpr (Fin n)} {P : Prop}
    (h : exclusionTest prec F lo hi depth mvfWidth = true)
    (hx : x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)))
    (hP : (fun k ↦ (F k).toArithExpr.eval x) = 0 ↔ P) : ¬ P := fun hp ↦ by
  obtain ⟨k, hk⟩ := forall_exists_ne_zero_of_exclusionTest h x hx
  exact hk (congrFun (hP.2 hp) k)

/-- A unique zero of one equation in one real variable, in the form of the goal: the box and
the equation are given by the user's terms, related to the test's data by `ha`, `hb` and `hP`. -/
theorem existsUnique_of_hasUniqueZero_real {e : RatArithExpr (Fin 1)} {lo hi : ℚ} {a b : ℝ}
    {P : ℝ → Prop} (ha : (lo : ℝ) = a) (hb : (hi : ℝ) = b)
    (hP : ∀ x : ℝ, e.toArithExpr.eval (fun _ ↦ x) = 0 ↔ P x)
    (h : HasUniqueZero (fun _ ↦ e) (fun _ ↦ lo) (fun _ ↦ hi)) : ∃! x, x ∈ Icc a b ∧ P x := by
  subst ha hb
  exact (existsUnique_congr fun x ↦ and_congr Iff.rfl (hP x)).1
    (existsUnique_eq_zero_real_of_hasUniqueZero h)

/-- A unique zero of a system in a box, in the form of the goal: the box and the equations are
given by the user's terms `B` and `P`, related to the test's data by `hB` and `hP`. -/
theorem existsUnique_of_hasUniqueZero {F : Fin n → RatArithExpr (Fin n)} {lo hi : Fin n → ℚ}
    {B P : (Fin n → ℝ) → Prop}
    (hB : ∀ x, x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)) ↔ B x)
    (hP : ∀ x, (fun k ↦ (F k).toArithExpr.eval x) = 0 ↔ P x)
    (h : HasUniqueZero F lo hi) : ∃! x, B x ∧ P x :=
  (existsUnique_congr fun x ↦ and_congr (hB x) (hP x)).1 h

end IntervalTactic

end ConvexAnalysis

/-! ### The metaprograms -/

meta section

open Lean Meta Elab Tactic Qq

namespace ConvexAnalysis.IntervalTactic

open RatArithExpr DyadicInterval

initialize registerTraceClass `IntervalTactic

/-- Options of the tactics `dyadic_bound` and `dyadic_unique_zero`, given as
`dyadic_bound (depth := 50) (mvfWidth := 1/64)`. -/
structure Config where
  /-- The precision `2⁻ᵖʳᵉᶜ` of the dyadic arithmetic; `0` (the default) chooses `30` for bounds
  and a precision about `20` bits finer than the box for unique zeros. -/
  prec : ℕ := 0
  /-- The maximal depth of the bisection of the bound tests. -/
  depth : ℕ := 40
  /-- The width of the pieces on which the bound tests use the mean value form; `none` (the
  default) tries several widths and takes the cheapest that succeeds. -/
  mvfWidth : Option ℚ := none
  /-- The largest number of boxes the bound tests may examine; a test that needs more fails
  before the kernel is called. The kernel needs about `5`–`50` milliseconds per box, and its
  memory grows with the time of the check. -/
  maxBoxes : ℕ := 300

/-- An option `(name := value)` of the tactics `dyadic_bound` and `dyadic_unique_zero`. -/
syntax dyadicOption := " (" ident " := " term ")"

/-- Elaborates the options of the tactics: `prec`, `depth` and `maxBoxes` are natural numbers,
`mvfWidth` is a rational number. -/
def elabConfig (opts : Array (TSyntax ``dyadicOption))
    (allowed : List Name := [`prec, `depth, `mvfWidth, `maxBoxes]) : TacticM Config := do
  let mut cfg : Config := {}
  for opt in opts do
    let `(dyadicOption| ($name:ident := $val:term)) := opt | throwUnsupportedSyntax
    unless allowed.contains name.getId do
      throwErrorAt name "unknown option {name}; the options are {allowed}"
    let nat : TacticM ℕ := do
      let e ← Term.elabTermEnsuringType val (some (mkConst ``Nat))
      let some k ← (evalNat (← instantiateMVars e)).run | throwErrorAt val "not a numeral: {e}"
      return k
    match name.getId with
    | `prec => cfg := { cfg with prec := ← nat }
    | `depth => cfg := { cfg with depth := ← nat }
    | `maxBoxes => cfg := { cfg with maxBoxes := ← nat }
    | `mvfWidth =>
      let e ← Term.elabTermEnsuringType val (some (mkConst ``Rat))
      let r ← Mathlib.Meta.NormNum.derive (u := 0) (α := q(ℚ)) (← instantiateMVars e)
      let some w := r.toRat | throwErrorAt val "not a rational number: {e}"
      cfg := { cfg with mvfWidth := some w }
    | _ => throwErrorAt name "unknown option {name}"
  return cfg

/-! #### Floating point helpers for the search of parameters -/

/-- A rational number as a floating point number. -/
def ratToFloat (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- An integral floating point number as an integer. -/
def floatToInt (x : Float) : Int :=
  if x < 0 then -((-x).toUInt64.toNat : Int) else (x.toUInt64.toNat : Int)

/-- `2 ^ k` for an integer `k`, as a rational number. -/
def twoPow (k : Int) : ℚ :=
  if 0 ≤ k then ((2 ^ k.toNat : ℕ) : ℚ) else 1 / ((2 ^ (-k).toNat : ℕ) : ℚ)

/-- `10 ^ k` for an integer `k`, as a rational number. -/
def tenPow (k : Int) : ℚ :=
  if 0 ≤ k then ((10 ^ k.toNat : ℕ) : ℚ) else 1 / ((10 ^ (-k).toNat : ℕ) : ℚ)

/-- The exact rational value of a finite floating point number. -/
def floatToRat? (x : Float) : Option ℚ :=
  if x.isNaN || x.isInf then none else
    let (m, e) := x.frExp
    some (floatToInt (m.scaleB 53) * twoPow (e - 53))

/-- `q` rounded to `d` significant decimal digits. -/
def roundSig (q : ℚ) (d : ℕ) : ℚ :=
  if (ratToFloat q).abs == 0 || (ratToFloat q).isInf then q else
    let k : Int := d - 1 - floatToInt (Float.log10 (ratToFloat q).abs).floor
    (q * tenPow k + 1 / 2).floor / tenPow k

/-- The value of an expression in floating point arithmetic. -/
def evalFloat {N : ℕ} (v : Fin N → Float) : RatArithExpr (Fin N) → Float
  | .const c => ratToFloat c
  | .var i => v i
  | .add a b => evalFloat v a + evalFloat v b
  | .neg a => -evalFloat v a
  | .mul a b => evalFloat v a * evalFloat v b
  | .inv a => 1 / evalFloat v a
  | .exp a => (evalFloat v a).exp
  | .log a => (evalFloat v a).log
  | .sqrt a => (evalFloat v a).sqrt
  | .pow a k => (evalFloat v a).pow (Float.ofNat k)

/-- The solution of the linear system `A d = b` by Gaussian elimination with partial pivoting,
or `none` if a pivot vanishes. -/
def solve (A : Array (Array Float)) (b : Array Float) : Option (Array Float) := Id.run do
  let n := b.size
  let mut M : Array (Array Float) := (A.zip b).map fun (r, y) ↦ r.push y
  for k in [0:n] do
    let mut p := k
    for i in [k + 1:n] do
      if (M[i]!)[k]!.abs > (M[p]!)[k]!.abs then p := i
    if (M[p]!)[k]! == 0 then return none
    let rp := M[p]!
    M := (M.set! p M[k]!).set! k rp
    for i in [k + 1:n] do
      let f := (M[i]!)[k]! / rp[k]!
      M := M.set! i ((M[i]!).zipWith (fun a c ↦ a - f * c) rp)
  let mut d : Array Float := Array.replicate n 0
  for k' in [0:n] do
    let k := n - 1 - k'
    let mut acc := (M[k]!)[n]!
    for j in [k + 1:n] do
      acc := acc - (M[k]!)[j]! * d[j]!
    d := d.set! k (acc / (M[k]!)[k]!)
  return some d

/-- The inverse of a matrix in floating point arithmetic, row by row. -/
def inverse (A : Array (Array Float)) : Option (Array (Array Float)) := do
  let n := A.size
  let cols ← (List.range n).mapM fun j ↦
    solve A ((Array.range n).map fun i ↦ if i == j then 1 else 0)
  return (Array.range n).map fun i ↦ (cols.toArray.map fun c ↦ c[i]!)

/-- The Jacobian of a system at a point, in floating point arithmetic. -/
def jacobian {N : ℕ} (F : Array (RatArithExpr (Fin N))) (x : Array Float) :
    Array (Array Float) :=
  F.map fun f ↦ (Array.ofFn fun j : Fin N ↦ evalFloat (fun i ↦ x[i]!) (f.pderiv j))

/-- Newton's method in floating point arithmetic, from `x`, with at most `40` steps. -/
def newton {N : ℕ} (F : Array (RatArithExpr (Fin N))) (x : Array Float) : Array Float :=
  Id.run do
    let mut x := x
    for _ in [0:40] do
      let f := F.map (evalFloat fun i ↦ x[i]!)
      match solve (jacobian F x) f with
      | some d =>
        let x' := x.zipWith (· - ·) d
        if x'.any fun y ↦ y.isNaN || y.isInf then break
        if x' == x then break
        x := x'
      | none => break
    return x

/-! #### Running the tests outside the kernel -/

/-- Counts of a run of a bound test. -/
structure Stats (N : ℕ) where
  /-- The number of boxes examined. -/
  boxes : ℕ := 0
  /-- The number of natural interval extensions computed. -/
  natEvals : ℕ := 0
  /-- The number of mean value forms computed. -/
  mvfEvals : ℕ := 0
  /-- A box on which the test failed at the maximal depth or when the budget ran out. -/
  failBox : Option (Fin N → NonemptyInterval Dyadic) := none
  /-- Whether the budget of boxes ran out. -/
  aborted : Bool := false

/-- `ConvexAnalysis.RatArithExpr.boxTest` with counts. -/
def boxTestCounted {N : ℕ} (prec : ℕ) (e : RatArithExpr (Fin N)) (ok : Dyadic → Dyadic → Bool)
    (w : ℚ) (X : Fin N → NonemptyInterval Dyadic) : StateM (Stats N) Bool := do
  modify fun s ↦ { s with natEvals := s.natEvals + 1 }
  if (e.dyadicEval prec X).any fun D ↦ ok D.fst D.snd then return true
  if isNarrow w X then
    modify fun s ↦ { s with mvfEvals := s.mvfEvals + 1 }
    return (meanValueEval prec e X).any fun D ↦ ok D.fst D.snd
  return false

/-- `ConvexAnalysis.DyadicInterval.allPieces` with counts and a budget of boxes; it visits the
boxes in the same order. -/
def allPiecesCounted {N : ℕ} (P : (Fin N → NonemptyInterval Dyadic) → StateM (Stats N) Bool)
    (budget : ℕ) : ℕ → (Fin N → NonemptyInterval Dyadic) → StateM (Stats N) Bool
  | d, X => do
    let s ← get
    if s.aborted then return false
    if s.boxes ≥ budget then
      set { s with aborted := true, failBox := some X }
      return false
    set { s with boxes := s.boxes + 1 }
    if ← P X then return true
    match d with
    | 0 =>
      modify fun s ↦ { s with failBox := some X }
      return false
    | d + 1 =>
      if ← allPiecesCounted P budget d (bisect X).1 then
        allPiecesCounted P budget d (bisect X).2
      else return false

/-- The kinds of bounds. -/
inductive BoundKind where
  /-- `e ≤ c`. -/
  | upper
  /-- `e < c`. -/
  | strictUpper
  /-- `c ≤ e`. -/
  | lower
  /-- `c < e`. -/
  | strictLower
  /-- `e ≠ c`. -/
  | ne

/-- The predicate on the enclosure `[a, b]` of the test of a bound, as in the tests of
`ConvexAnalysis.IntervalBranchAndBound`. -/
def BoundKind.ok (c : ℚ) : BoundKind → Dyadic → Dyadic → Bool
  | .upper => fun _ b ↦ decide (b.toRat ≤ c)
  | .strictUpper => fun _ b ↦ decide (b.toRat < c)
  | .lower => fun a _ ↦ decide (c ≤ a.toRat)
  | .strictLower => fun a _ ↦ decide (c < a.toRat)
  | .ne => fun a b ↦ decide (c < a.toRat ∨ b.toRat < c)

/-- Whether an enclosure `[a, b]` of a value of the expression shows that the bound is false. -/
def BoundKind.refuted (c : ℚ) : BoundKind → Dyadic → Dyadic → Bool
  | .upper => fun a _ ↦ decide (c < a.toRat)
  | .strictUpper => fun a _ ↦ decide (c ≤ a.toRat)
  | .lower => fun _ b ↦ decide (b.toRat < c)
  | .strictLower => fun _ b ↦ decide (b.toRat ≤ c)
  | .ne => fun a b ↦ decide (a.toRat = c ∧ b.toRat = c)

/-- The test of a bound, computed outside the kernel. -/
def BoundKind.test {N : ℕ} (prec : ℕ) (e : RatArithExpr (Fin N)) (lo hi : Fin N → ℚ) (c : ℚ)
    (depth : ℕ) (w : ℚ) : BoundKind → Bool
  | .upper => upperBoundTest prec e lo hi c depth w
  | .strictUpper => strictUpperBoundTest prec e lo hi c depth w
  | .lower => lowerBoundTest prec e lo hi c depth w
  | .strictLower => strictLowerBoundTest prec e lo hi c depth w
  | .ne => neTest prec e lo hi c depth w

/-- The name of the test of a bound. -/
def BoundKind.testName : BoundKind → Name
  | .upper => ``upperBoundTest
  | .strictUpper => ``strictUpperBoundTest
  | .lower => ``lowerBoundTest
  | .strictLower => ``strictLowerBoundTest
  | .ne => ``neTest

/-- The name of the theorem that turns a successful test into the bound. -/
def BoundKind.lemmaName : BoundKind → Name
  | .upper => ``le_of_upperBoundTest
  | .strictUpper => ``lt_of_strictUpperBoundTest
  | .lower => ``le_of_lowerBoundTest
  | .strictLower => ``lt_of_strictLowerBoundTest
  | .ne => ``IntervalTactic.ne_of_neTest

/-- A dyadic interval for messages. -/
def showInterval (D : NonemptyInterval Dyadic) : String :=
  s!"[{ratToFloat D.fst.toRat}, {ratToFloat D.snd.toRat}]"

/-- A box of dyadic intervals for messages. -/
def showBox {N : ℕ} (X : Fin N → NonemptyInterval Dyadic) : String :=
  " × ".intercalate ((List.finRange N).map fun i ↦ showInterval (X i))

/-- A point at which the dyadic enclosure of `e` refutes the bound, with the enclosure: the
midpoint of the box `X` or a point of a grid of at most about `4096` points in `[lo, hi]`. -/
def counterexample {N : ℕ} (prec : ℕ) (kind : BoundKind) (e : RatArithExpr (Fin N))
    (lo hi : Fin N → ℚ) (c : ℚ) (X : Fin N → NonemptyInterval Dyadic) :
    Option ((Fin N → NonemptyInterval Dyadic) × NonemptyInterval Dyadic) := Id.run do
  let check := fun (P : Fin N → NonemptyInterval Dyadic) ↦ match e.dyadicEval prec P with
    | some D => if kind.refuted c D.fst D.snd then some (P, D) else none
    | none => none
  let mid := fun i ↦ splitPoint (X i)
  if (List.finRange N).all (fun i ↦ lo i ≤ (mid i).toRat && (mid i).toRat ≤ hi i) then
    if let some r := check fun i ↦ NonemptyInterval.pure (mid i) then return some r
  let m := Nat.max 1 (Nat.min 4096 (Nat.pow 2 (12 / Nat.max 1 N)))
  let total := Nat.pow m N
  for k in [0:Nat.min total 4096] do
    let P := fun i : Fin N ↦
      let j := (k / Nat.pow m i.val) % m
      let q := lo i + (hi i - lo i) * ((2 * j + 1 : ℕ) : ℚ) / ((2 * m : ℕ) : ℚ)
      ofRat q q prec
    if let some r := check P then return some r
  return none

/-- Searches the width of the mean value form for a bisection test outside the kernel: the
width from the options or, by default, the cheapest of several widths. `P w` is the counted box
predicate for the width `w`, `test w` the test itself (run once more on the result), and
`refute X` describes a counterexample near a box `X` where the test failed, if one is found.
Returns the width, or throws an error that describes the failure. -/
def searchWidth {N : ℕ} (cfg : Config) (prec : ℕ) (what : String) (lo hi : Fin N → ℚ)
    (P : ℚ → (Fin N → NonemptyInterval Dyadic) → StateM (Stats N) Bool) (test : ℚ → Bool)
    (refute : (Fin N → NonemptyInterval Dyadic) → Option MessageData) : MetaM ℚ := do
  let W := (List.finRange N).foldl (fun m i ↦ max m (hi i - lo i)) 0
  let widths := match cfg.mvfWidth with
    | some w => [w]
    | none => [W, W / 4, W / 16, W / 64, W / 256, 0]
  let mut best : Option (ℚ × ℕ) := none
  let mut failure : Option (ℚ × Stats N) := none
  for w in widths do
    let (r, s) := (allPiecesCounted (P w) cfg.maxBoxes cfg.depth (ratBox prec lo hi)).run {}
    trace[IntervalTactic] "width {w}: {if r then "success" else "failure"}, {s.boxes} boxes, \
      {s.natEvals} natural extensions, {s.mvfEvals} mean value forms"
    if r then
      let cost := s.natEvals + (N + 2) * s.mvfEvals
      if best.all fun (_, c') ↦ cost < c' then best := some (w, cost)
    else if failure.isNone then failure := some (w, s)
  match best with
  | some (w, _) =>
    unless test w do
      throwError "internal error: the test fails although its simulation succeeded"
    return w
  | none =>
    let some (w, s) := failure | throwError "no width to try"
    let some X := s.failBox | throwError "the test failed"
    let reason := if s.aborted then
        m!"the budget of {cfg.maxBoxes} boxes ran out (option `maxBoxes`)"
      else m!"a box at the maximal depth {cfg.depth} remained (option `depth`)"
    let hint := (refute X).getD m!"\nTry a larger `depth`, `maxBoxes` or `prec`, or a \
      tighter form of the expression. A bound that is attained (with equality) cannot be proved \
      this way."
    throwError m!"the {what} was not proved at the precision 2^-{prec} (mean value form on \
      pieces of width at most {w}): {reason}; it failed on the box {showBox X}.{hint}"

/-- Searches the parameters of the test of a bound (`ConvexAnalysis.IntervalTactic.searchWidth`)
and looks for a counterexample if it fails. -/
def searchBound {N : ℕ} (cfg : Config) (prec : ℕ) (kind : BoundKind) (e : RatArithExpr (Fin N))
    (lo hi : Fin N → ℚ) (c : ℚ) : MetaM ℚ :=
  searchWidth cfg prec "bound" lo hi (fun w ↦ boxTestCounted prec e (kind.ok c) w)
    (fun w ↦ kind.test prec e lo hi c cfg.depth w) fun X ↦
      (counterexample prec kind e lo hi c X).map fun (P, D) ↦
        m!"\nThe bound is false: at the point {showBox P} the value lies in {showInterval D}."

/-- Searches the parameters of the exclusion test (`ConvexAnalysis.IntervalTactic.searchWidth`)
for the system `F`. -/
def searchExclusion {N m : ℕ} (cfg : Config) (prec : ℕ) (F : Fin m → RatArithExpr (Fin N))
    (lo hi : Fin N → ℚ) : MetaM ℚ :=
  searchWidth cfg prec "exclusion" lo hi
    (fun w X ↦ (List.finRange m).anyM fun k ↦
      boxTestCounted prec (F k) (fun a b ↦ decide (0 < a ∨ b < 0)) w X)
    (fun w ↦ exclusionTest prec F lo hi cfg.depth w) fun _ ↦ none

/-! #### Reification -/

/-- The variables of a goal: real variables `x₀, …, xₙ₋₁` (evaluated at `![x₀, …, xₙ₋₁]`) or
one vector `x : Fin n → ℝ` (with the atoms `x i`). -/
inductive Vars where
  /-- Real variables, as free variables. -/
  | scalars (xs : Array Expr)
  /-- A vector variable `x : Fin n → ℝ`, as a free variable, with `n`. -/
  | vector (x : Expr) (n : ℕ)

/-- Whether a term contains none of the variables. -/
def Vars.isClosed (vars : Vars) (t : Expr) : Bool :=
  match vars with
  | .scalars xs => !xs.any fun x ↦ t.containsFVar x.fvarId!
  | .vector x _ => !t.containsFVar x.fvarId!

/-- The numeral `i : Fin n`. -/
def finLit (n i : ℕ) : MetaM Expr :=
  mkNumeral (mkApp (mkConst ``Fin) (mkNatLit n)) i

/-- The index of a variable atom: a real variable `xᵢ`, or `x i` for the vector `x`. Returns the
index and the term of type `Fin n` for it. -/
def Vars.atom? (vars : Vars) (N : ℕ) (t : Expr) : MetaM (Option (ℕ × Expr)) := do
  match vars with
  | .scalars xs =>
    match xs.findIdx? (· == t) with
    | some i => return some (i, ← finLit N i)
    | none => return none
  | .vector x n =>
    unless t.isApp && t.appFn! == x do return none
    let iE := t.appArg!
    for i in [0:n] do
      if ← isDefEq iE (← finLit n i) then return some (i, iE)
    throwError "the index {iE} of {t} is not a numeral"

/-- Runs a tactic on a new goal of type `p` and returns the proof. -/
def proveWith (p : Expr) (tac : TacticM Unit) : TacticM Expr := do
  let m ← mkFreshExprMVar p
  let gs ← Tactic.run m.mvarId! tac
  unless gs.isEmpty do throwError "could not prove {p}"
  instantiateMVars m

/-- The rational value `q` of a closed real term `t`, by `norm_num`: the number, its term and a
proof of `(q : ℝ) = t`. -/
def ratOf? (t : Expr) : TacticM (Option (ℚ × Expr × Expr)) := do
  let some r ← (try some <$> Mathlib.Meta.NormNum.derive (u := 0) (α := q(ℝ)) t
    catch _ => pure none) | return none
  let some q := r.toRat | return none
  let qE := toExpr q
  let castE ← mkAppOptM ``Rat.cast #[mkConst ``Real, none, qE]
  let pf ← proveWith (← mkEq castE t) do evalTactic (← `(tactic| norm_num))
  return some (q, qE, pf)

/-- The rational value of a closed real term, or an error. -/
def ratOf (t : Expr) (what : String) : TacticM (ℚ × Expr × Expr) := do
  let some r ← ratOf? t | throwError "{what} {t} is not a rational number"
  return r

/-- Constants whose definitions are not unfolded by the reification. -/
def noUnfold (c : Name) : Bool :=
  [`Real, `Complex, `Classical, `NNReal, `Nat, `Int, `Rat].any (·.isPrefixOf c)

/-- Whether a term has type `ℝ`. -/
def isReal (t : Expr) : MetaM Bool := do
  return (← whnfR (← inferType t)).isConstOf ``Real

/-- **Reification**: for a real term `t` built from the variables, rational constants, `+`, `-`,
`*`, `/`, `⁻¹`, natural, integer and (with natural exponents) real powers, `Real.exp`,
`Real.log`, `Real.sqrt`, `|·|`, `max` and `min`, an expression `e : RatArithExpr (Fin N)` (its
value and its term) and a proof of `e.toArithExpr.eval v = t`. Closed subterms with a rational
value become constants; other definitions are unfolded. -/
partial def reify (N : ℕ) (vars : Vars) (v : Expr) (t : Expr) (fuel : ℕ := 64) :
    TacticM (RatArithExpr (Fin N) × Expr × Expr) := do
  let t := (← instantiateMVars t).consumeMData.headBeta
  let finTy := mkApp (mkConst ``Fin) (mkNatLit N)
  if let some (i, iE) ← vars.atom? N t then
    let e ← mkAppM ``RatArithExpr.var #[iE]
    let pf0 ← mkAppM ``RatArithExpr.eval_var #[v, iE]
    let some (_, lhs, _) := (← inferType pf0).eq? | throwError "internal error: not an equation"
    let pf ← mkExpectedTypeHint pf0 (← mkEq lhs t)
    if h : i < N then return (.var ⟨i, h⟩, e, pf) else throwError "internal error: index"
  if vars.isClosed t then
    if let some (q, qE, hq) ← ratOf? t then
      return (.const q, ← mkAppOptM ``RatArithExpr.const #[finTy, qE],
        ← mkAppM ``RatArithExpr.eval_const_of #[v, hq])
  let unsupported {α : Type} : TacticM α :=
    throwError m!"unsupported term{indentExpr t}\nThe tactic handles rational constants, the \
      variables, `+`, `-`, `*`, `/`, `⁻¹`, `^` with numeral exponents, `Real.exp`, `Real.log`, \
      `√`, `|·|`, `max` and `min`."
  let bin (op : RatArithExpr (Fin N) → RatArithExpr (Fin N) → RatArithExpr (Fin N))
      (opN lemN : Name) (a b : Expr) := do
    unless (← isReal a) && (← isReal b) do unsupported
    let (va, ea, pa) ← reify N vars v a fuel
    let (vb, eb, pb) ← reify N vars v b fuel
    return (op va vb, ← mkAppM opN #[ea, eb], ← mkAppM lemN #[pa, pb])
  let un (op : RatArithExpr (Fin N) → RatArithExpr (Fin N)) (opN lemN : Name) (a : Expr) := do
    unless ← isReal a do unsupported
    let (va, ea, pa) ← reify N vars v a fuel
    return (op va, ← mkAppM opN #[ea], ← mkAppM lemN #[pa])
  match t.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    bin .add ``RatArithExpr.add ``RatArithExpr.eval_add_of a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    bin RatArithExpr.sub ``RatArithExpr.sub ``RatArithExpr.eval_sub_of a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    bin .mul ``RatArithExpr.mul ``RatArithExpr.eval_mul_of a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
    bin RatArithExpr.div ``RatArithExpr.div ``RatArithExpr.eval_div_of a b
  | (``Neg.neg, #[_, _, a]) => un .neg ``RatArithExpr.neg ``RatArithExpr.eval_neg_of a
  | (``Inv.inv, #[_, _, a]) => un .inv ``RatArithExpr.inv ``RatArithExpr.eval_inv_of a
  | (``Real.exp, #[a]) => un .exp ``RatArithExpr.exp ``RatArithExpr.eval_exp_of a
  | (``Real.log, #[a]) => un .log ``RatArithExpr.log ``RatArithExpr.eval_log_of a
  | (``Real.sqrt, #[a]) => un .sqrt ``RatArithExpr.sqrt ``RatArithExpr.eval_sqrt_of a
  | (``abs, #[_, _, _, a]) => do
    unless ← isReal a do unsupported
    let (va, ea, pa) ← reify N vars v a fuel
    return (.sqrt (.pow va 2), ← mkAppM ``RatArithExpr.sqrt
      #[← mkAppM ``RatArithExpr.pow #[ea, mkNatLit 2]], ← mkAppM ``RatArithExpr.eval_abs_of #[pa])
  | (``Max.max, #[_, _, a, b]) =>
    -- the value of `RatArithExpr.max`, which is not available at `meta` level
    bin (fun e₁ e₂ ↦ .mul (.const (1 / 2)) (.add (.add e₁ e₂) (.sqrt (.pow (e₁.sub e₂) 2))))
      ``RatArithExpr.max ``RatArithExpr.eval_max_of a b
  | (``Min.min, #[_, _, a, b]) =>
    bin (fun e₁ e₂ ↦ .mul (.const (1 / 2)) ((e₁.add e₂).sub (.sqrt (.pow (e₁.sub e₂) 2))))
      ``RatArithExpr.min ``RatArithExpr.eval_min_of a b
  | (``HPow.hPow, #[_, β, _, _, a, k]) => do
    unless ← isReal a do unsupported
    let β ← whnfR β
    if β.isConstOf ``Nat then
      let some kv ← (evalNat k).run | throwError "the exponent {k} is not a numeral"
      let (va, ea, pa) ← reify N vars v a fuel
      return (.pow va kv, ← mkAppM ``RatArithExpr.pow #[ea, k],
        ← mkAppM ``RatArithExpr.eval_pow_of #[pa, k])
    let some r ← (try some <$> (if β.isConstOf ``Int then
          (·.toRat) <$> Mathlib.Meta.NormNum.derive (u := 0) (α := q(ℤ)) k
        else if β.isConstOf ``Real then
          (·.toRat) <$> Mathlib.Meta.NormNum.derive (u := 0) (α := q(ℝ)) k
        else pure none) catch _ => pure none) | unsupported
    let some (r : ℚ) := r | unsupported
    unless r.den == 1 do throwError "the exponent {k} is not an integer"
    let m := r.num
    let (va, ea, pa) ← reify N vars v a fuel
    let kE := mkNatLit m.natAbs
    let powE ← mkAppM ``RatArithExpr.pow #[ea, kE]
    if β.isConstOf ``Int then
      let castE ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, kE]
      if 0 ≤ m then
        let hk ← proveWith (← mkEq castE k) do evalTactic (← `(tactic| norm_num))
        return (.pow va m.natAbs, powE, ← mkAppM ``RatArithExpr.eval_zpow_of #[pa, hk])
      else
        let hk ← proveWith (← mkEq (← mkAppM ``Neg.neg #[castE]) k) do
          evalTactic (← `(tactic| norm_num))
        return (.inv (.pow va m.natAbs), ← mkAppM ``RatArithExpr.inv #[powE],
          ← mkAppM ``RatArithExpr.eval_zpow_neg_of #[pa, hk])
    else
      let castE ← mkAppOptM ``Nat.cast #[mkConst ``Real, none, kE]
      if 0 ≤ m then
        let hk ← proveWith (← mkEq castE k) do evalTactic (← `(tactic| norm_num))
        return (.pow va m.natAbs, powE, ← mkAppM ``RatArithExpr.eval_rpow_of #[pa, hk])
      else
        let hk ← proveWith (← mkEq (← mkAppM ``Neg.neg #[castE]) k) do
          evalTactic (← `(tactic| norm_num))
        return (.inv (.pow va m.natAbs), ← mkAppM ``RatArithExpr.inv #[powE],
          ← mkAppM ``RatArithExpr.eval_rpow_neg_of #[pa, hk])
  | _ =>
    let .const c _ := t.getAppFn | unsupported
    if noUnfold c then unsupported
    let some t' ← unfoldDefinition? t | unsupported
    if fuel = 0 then throwError m!"unsupported term{indentExpr t}\ntoo many definitions unfolded"
    try reify N vars v t' (fuel - 1) catch ex =>
      throwError m!"unsupported term{indentExpr t}\nAfter unfolding: {ex.toMessageData}"

/-! #### Boxes -/

/-- The parts `(y, a, b)` of a proposition `y ∈ Set.Icc a b`. -/
def iccMem? (p : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let p ← whnfR (← instantiateMVars p)
  let (``Membership.mem, #[_, _, _, s, y]) := p.getAppFnArgs | return none
  let (``Set.Icc, #[_, _, a, b]) := (← whnfR s).getAppFnArgs | return none
  return some (y, a, b)

/-- A box with rational endpoints: their values, their terms (vectors `Fin N → ℚ`), the point
`v : Fin N → ℝ` at which the expressions are evaluated, and a proof that `v` lies in the box
(`v ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ))`). -/
structure Box (N : ℕ) where
  /-- The lower endpoints. -/
  lo : Fin N → ℚ
  /-- The upper endpoints. -/
  hi : Fin N → ℚ
  /-- The term of the lower endpoints. -/
  loE : Expr
  /-- The term of the upper endpoints. -/
  hiE : Expr
  /-- The point. -/
  v : Expr
  /-- The proof that the point lies in the box. -/
  hv : Expr

/-- The vector `![a₀, …, aₙ₋₁]` of terms of type `α`. -/
def mkVec (α : Expr) (as : List Expr) : MetaM Expr := do
  as.foldrM (fun a t ↦ mkAppM ``Matrix.vecCons #[a, t])
    (← mkAppOptM ``Matrix.vecEmpty #[α])

/-- The box of real variables `xᵢ ∈ Set.Icc aᵢ bᵢ` (with the hypotheses `hᵢ`), evaluated at
`![x₀, …, xₙ₋₁]`. -/
def scalarBox (xs : Array (Expr × Expr × Expr × Expr)) : TacticM (Σ N, Box N) := do
  let mut los : Array (ℚ × Expr × Expr) := #[]
  let mut his : Array (ℚ × Expr × Expr) := #[]
  for (_, a, b, _) in xs do
    los := los.push (← ratOf a "the lower endpoint")
    his := his.push (← ratOf b "the upper endpoint")
  let N := xs.size
  let q := mkConst ``Rat
  let loE ← mkVec q (los.toList.map (·.2.1))
  let hiE ← mkVec q (his.toList.map (·.2.1))
  let v ← mkVec (mkConst ``Real) (xs.toList.map (·.1))
  let mut hv := mkConst ``vecEmpty_mem_Icc
  for k' in [0:N] do
    let k := N - 1 - k'
    hv ← mkAppM ``vecCons_mem_Icc #[los[k]!.2.2, his[k]!.2.2, xs[k]!.2.2.2, hv]
  return ⟨N, { lo := fun i ↦ (los[i]!).1, hi := fun i ↦ (his[i]!).1, loE, hiE, v, hv }⟩

/-- The rational values of a closed vector `L : Fin n → ℝ` such as `0`, `1` or `-1`, computed by
`norm_num` coordinate by coordinate, its term as a vector of rationals `lo`, and a proof of
`(fun i ↦ (lo i : ℝ)) = L` by `norm_num` on each coordinate. -/
def vecOfClosed (n : ℕ) (L : Expr) : TacticM (Array ℚ × Expr × Expr) := do
  let err {α : Type} : TacticM α := throwError "the endpoint {L} of the box is not a \
    vector with rational coordinates (`![a₀, …]`, `fun _ ↦ a` or a numeral)"
  if L.hasFVar || L.hasMVar then err
  let mut qs : Array ℚ := #[]
  for i in [0:n] do
    let r ← (try simpOnlyNames [``Pi.zero_apply, ``Pi.one_apply, ``Pi.ofNat_apply,
        ``Pi.neg_apply, ``Pi.add_apply, ``Pi.sub_apply, ``Pi.mul_apply, ``Pi.div_apply,
        ``Pi.inv_apply, ``Function.const_apply] (mkApp L (← finLit n i))
      catch _ => err)
    let some (q, _, _) ← ratOf? r.expr | err
    qs := qs.push q
  let loE ← mkVec (mkConst ``Rat) (qs.toList.map toExpr)
  let finN := mkApp (mkConst ``Fin) (mkNatLit n)
  let castE ← withLocalDeclD `i finN fun i ↦ do
    mkLambdaFVars #[i] (← mkAppOptM ``Rat.cast #[mkConst ``Real, none, mkApp loE i])
  let hL ← (try proveWith (← mkEq castE L) do
      evalTactic (← `(tactic| (funext i; fin_cases i <;> norm_num)))
    catch _ => err)
  return (qs, loE, hL)

/-- The rational values of a vector `L : Fin n → ℝ` given as `![a₀, …]` or `fun _ ↦ a`, its
term as a vector of rationals `lo`, and a proof of `(fun i ↦ (lo i : ℝ)) = L`. -/
partial def vecOf (n : ℕ) (L : Expr) : TacticM (Array ℚ × Expr × Expr) := do
  let L ← instantiateMVars L
  match L.getAppFnArgs with
  | (``Matrix.vecCons, #[_, _, a, rest]) =>
    let (q, qE, hq) ← ratOf a "the endpoint"
    let (qs, restE, hrest) ← vecOf (n - 1) rest
    return (#[q] ++ qs, ← mkAppM ``Matrix.vecCons #[qE, restE],
      ← mkAppM ``cast_vecCons #[hq, hrest])
  | (``Matrix.vecEmpty, _) =>
    return (#[], ← mkAppOptM ``Matrix.vecEmpty #[mkConst ``Rat], mkConst ``cast_vecEmpty)
  | _ =>
    match L with
    | .lam nm ty body bi =>
      if body.hasLooseBVars then return ← vecOfClosed n L
      let (q, qE, hq) ← ratOf body "the endpoint"
      return (Array.replicate n q, .lam nm ty qE bi,
        ← mkAppOptM ``cast_const #[mkNatLit n, none, none, hq])
    | _ => vecOfClosed n L

/-- The dimension `n` of a type `Fin n → ℝ`. -/
def vecDim? (ty : Expr) : MetaM (Option ℕ) := do
  let ty ← whnfR (← instantiateMVars ty)
  let .forallE _ dom cod _ := ty | return none
  unless !cod.hasLooseBVars && (← whnfR cod).isConstOf ``Real do return none
  let (``Fin, #[nE]) := (← whnfR dom).getAppFnArgs | return none
  (evalNat nE).run

/-- The conjuncts `p₁ ∧ (p₂ ∧ … ∧ pₙ)` of a proposition, split `n - 1` times. -/
partial def splitAnd (n : ℕ) (p : Expr) : MetaM (List Expr) := do
  if n ≤ 1 then return [p]
  let (``And, #[a, b]) := (← instantiateMVars p).getAppFnArgs |
    throwError "expected {n} conjuncts in {p}"
  return a :: (← splitAnd (n - 1) b)

/-- The box of a vector `x : Fin n → ℝ` given as `x ∈ Set.Icc L H` or as the conjunction
`x 0 ∈ Set.Icc a₀ b₀ ∧ … ∧ x (n - 1) ∈ Set.Icc aₙ₋₁ bₙ₋₁`: the endpoints and a proof of
`x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)) ↔ B`. -/
def vectorBoxIff (n : ℕ) (x B : Expr) :
    TacticM (Array ℚ × Array ℚ × Expr × Expr × Expr) := do
  if let some (y, L, H) ← iccMem? B then
    unless y == x do throwError "expected `{x} ∈ Set.Icc L H`, not {B}"
    let (los, loE, hL) ← vecOf n L
    let (his, hiE, hH) ← vecOf n H
    unless los.size == n && his.size == n do throwError "the box has the wrong dimension"
    return (los, his, loE, hiE, ← mkAppM ``mem_Icc_cast_iff #[hL, hH, x])
  let parts ← splitAnd n B
  let mut data : Array ((ℚ × Expr × Expr) × (ℚ × Expr × Expr)) := #[]
  for i in [0:n], part in parts do
    let some (y, a, b) ← iccMem? part |
      throwError "expected `{x} {i} ∈ Set.Icc a b`, not {part}"
    unless y.isApp && y.appFn! == x && (← isDefEq y.appArg! (← finLit n i)) do
      throwError "expected `{x} {i} ∈ Set.Icc a b`, not {part}"
    data := data.push (← ratOf a "the lower endpoint", ← ratOf b "the upper endpoint")
  -- the last coordinate, then the others from the back, on `Fin.tail` of the vector
  let mut tails : Array Expr := #[x]
  for _ in [1:n] do
    tails := tails.push (← mkAppM ``Fin.tail #[tails.back!])
  let ((_, qE, hq), (_, rE, hr)) := data[n - 1]!
  let mut loE ← mkVec (mkConst ``Rat) [qE]
  let mut hiE ← mkVec (mkConst ``Rat) [rE]
  let mut h ← mkAppM ``mem_Icc_vecCons_iff_one #[hq, hr, tails[n - 1]!]
  for k' in [1:n] do
    let k := n - 1 - k'
    let ((_, qE, hq), (_, rE, hr)) := data[k]!
    loE ← mkAppM ``Matrix.vecCons #[qE, loE]
    hiE ← mkAppM ``Matrix.vecCons #[rE, hiE]
    h ← mkAppM ``mem_Icc_vecCons_iff #[hq, hr, h]
  return (data.map (·.1.1), data.map (·.2.1), loE, hiE, h)

/-- Introduces the variables of a goal `∀ x ∈ Set.Icc a b, …` (several real variables, or one
vector `x : Fin n → ℝ` with `x ∈ Set.Icc L H` or `x 0 ∈ Set.Icc a₀ b₀ ∧ …`) and returns them with
the box. -/
def introBox (g : MVarId) : TacticM (Vars × (Σ N, Box N) × MVarId) := do
  let mut g := g
  let mut xs : Array (Expr × Expr × Expr × Expr) := #[]
  repeat
    let tgt ← whnfR (← instantiateMVars (← g.getType))
    let .forallE _ ty _ _ := tgt | break
    let ty ← whnfR ty
    if ty.isConstOf ``Real then
      let (x, g1) ← g.intro1P
      let (a, b) ← g1.withContext do
        let tgt1 ← whnfR (← instantiateMVars (← g1.getType))
        let .forallE _ hty _ _ := tgt1 |
          throwError "expected a hypothesis `{Expr.fvar x} ∈ Set.Icc a b`"
        let some (y, a, b) ← iccMem? hty |
          throwError "expected a hypothesis `{Expr.fvar x} ∈ Set.Icc a b`, not{indentExpr hty}"
        unless y == .fvar x do throwError "expected a hypothesis `{Expr.fvar x} ∈ Set.Icc a b`"
        return (a, b)
      let (h, g2) ← g1.intro1P
      xs := xs.push (.fvar x, a, b, .fvar h)
      g := g2
    else if xs.isEmpty then
      let some n ← vecDim? ty | break
      let (x, g1) ← g.intro1P
      let (h, g2) ← g1.intro1P
      let box : Box n ← g2.withContext do
        let (los, his, loE, hiE, hB) ← vectorBoxIff n (.fvar x) (← inferType (.fvar h))
        let hv ← mkAppM ``Iff.mpr #[hB, .fvar h]
        return { lo := fun i ↦ los[i]!, hi := fun i ↦ his[i]!, loE, hiE, v := .fvar x, hv }
      return (.vector (.fvar x) n, ⟨n, box⟩, g2)
    else break
  if xs.isEmpty then
    throwError "the goal does not start with `∀ x ∈ Set.Icc a b` for a real variable `x` or a \
      vector `x : Fin n → ℝ`"
  let box ← g.withContext (scalarBox xs)
  return (.scalars (xs.map (·.1)), box, g)

/-! #### `dyadic_bound` -/

/-- Runs `decide +kernel` on a new goal `p`. -/
def proveByKernel (p : Expr) : TacticM Expr :=
  proveWith p do evalTactic (← `(tactic| decide +kernel))

/-- Proves one bound `l < r`, `l ≤ r` or `l ≠ r` (`rel` is `0`, `1` or `2`) at the point of the
box. -/
def proveRel (cfg : Config) (vars : Vars) {N : ℕ} (box : Box N) (rel : ℕ) (l r : Expr) :
    TacticM Expr := do
  let prec := if cfg.prec = 0 then 30 else cfg.prec
  let run (kind : BoundKind) (e : RatArithExpr (Fin N)) (eE he : Expr) (c : ℚ) (cE hc : Expr) :
      TacticM Expr := do
    let w ← searchBound cfg prec kind e box.lo box.hi c
    let testE ← mkAppM kind.testName
      #[mkNatLit prec, eE, box.loE, box.hiE, cE, mkNatLit cfg.depth, toExpr w]
    let hTest ← proveByKernel (← mkEq testE (mkConst ``Bool.true))
    mkAppM kind.lemmaName #[hTest, box.hv, he, hc]
  let rClosed ← if vars.isClosed r then ratOf? r else pure none
  let lClosed ← if rClosed.isNone && vars.isClosed l then ratOf? l else pure none
  match rClosed, lClosed with
  | some (c, cE, hc), _ =>
    let (e, eE, he) ← reify N vars box.v l
    let kind := match rel with | 0 => BoundKind.strictUpper | 1 => .upper | _ => .ne
    run kind e eE he c cE hc
  | none, some (c, cE, hc) =>
    let (e, eE, he) ← reify N vars box.v r
    let kind := match rel with | 0 => BoundKind.strictLower | 1 => .lower | _ => .ne
    let pf ← run kind e eE he c cE hc
    if rel == 2 then mkAppM ``Ne.symm #[pf] else return pf
  | none, none =>
    let (el, eEl, hel) ← reify N vars box.v l
    let (er, eEr, her) ← reify N vars box.v r
    let e := RatArithExpr.sub el er
    let eE ← mkAppM ``RatArithExpr.sub #[eEl, eEr]
    let he ← mkAppM ``RatArithExpr.eval_sub_of #[hel, her]
    let some (_, cE, hc) ← ratOf? q((0 : ℝ)) | throwError "internal error: zero"
    let kind := match rel with | 0 => BoundKind.strictUpper | 1 => .upper | _ => .ne
    let pf ← run kind e eE he 0 cE hc
    match rel with
    | 0 => mkAppM ``lt_of_sub_neg #[pf]
    | 1 => mkAppM ``le_of_sub_nonpos #[pf]
    | _ => mkAppM ``Iff.mp #[← mkAppOptM ``sub_ne_zero #[mkConst ``Real, none, l, r], pf]

/-- An equation `l = r` at the point `v`: the expression `e` (`l - r`, or `l` if `r` is `0`) and a
proof of `e.toArithExpr.eval v = 0 ↔ l = r`. -/
def reifyEq (N : ℕ) (vars : Vars) (v p : Expr) :
    TacticM (RatArithExpr (Fin N) × Expr × Expr) := do
  let (``Eq, #[ty, l, r]) := (← instantiateMVars p).getAppFnArgs |
    throwError "expected an equation, not {p}"
  unless (← whnfR ty).isConstOf ``Real do throwError "expected an equation of real numbers: {p}"
  if vars.isClosed r then
    if let some (q, _, hr) ← ratOf? r then
      if q == 0 then
        let (e, eE, he) ← reify N vars v l
        return (e, eE, ← mkAppM ``RatArithExpr.eval_eq_zero_iff_of #[he, hr])
  let (el, eEl, hel) ← reify N vars v l
  let (er, eEr, her) ← reify N vars v r
  return (RatArithExpr.sub el er, ← mkAppM ``RatArithExpr.sub #[eEl, eEr],
    ← mkAppM ``RatArithExpr.eval_sub_eq_zero_iff_of #[hel, her])

/-- The conjuncts `p₁, …, pₙ` of `p₁ ∧ (p₂ ∧ … ∧ pₙ)` (the whole right spine). -/
partial def andList (p : Expr) : MetaM (List Expr) := do
  match (← instantiateMVars p).getAppFnArgs with
  | (``And, #[a, b]) => return a :: (← andList b)
  | _ => return [p]

/-- The equations `pₖ` (`lₖ = rₖ`) of a system at the point `v`: the system `F` (its values and
its term) and a proof of `(fun k ↦ (F k).toArithExpr.eval v) = 0 ↔ p₁ ∧ … ∧ pₘ`. -/
def reifySystem (N : ℕ) (vars : Vars) (v : Expr) (eqs : List Expr) :
    TacticM (Array (RatArithExpr (Fin N)) × Expr × Expr) := do
  let mut Fs : Array (RatArithExpr (Fin N)) := #[]
  let mut FEs : Array Expr := #[]
  let mut iffs : Array Expr := #[]
  for eq in eqs do
    let (e, eE, hP) ← reifyEq N vars v eq
    Fs := Fs.push e; FEs := FEs.push eE; iffs := iffs.push hP
  let FE ← mkVec (← mkAppM ``RatArithExpr #[mkApp (mkConst ``Fin) (mkNatLit N)]) FEs.toList
  let m := iffs.size
  let mut hP ← mkAppM ``system_eq_zero_iff_one #[iffs.back!]
  for k' in [1:m] do
    hP ← mkAppM ``system_eq_zero_iff_cons #[iffs[m - 1 - k']!, hP]
  return (Fs, FE, hP)

/-- Proves `¬ (l₁ = r₁ ∧ … ∧ lₘ = rₘ)` at the point of the box by the exclusion test. -/
def proveExclusion (cfg : Config) (vars : Vars) {N : ℕ} (box : Box N) (eqs : List Expr) :
    TacticM Expr := do
  let prec := if cfg.prec = 0 then 30 else cfg.prec
  let (Fs, FE, hP) ← reifySystem N vars box.v eqs
  let w ← searchExclusion cfg prec (fun k : Fin Fs.size ↦ Fs[k]) box.lo box.hi
  let testE ← mkAppM ``exclusionTest
    #[mkNatLit prec, FE, box.loE, box.hiE, mkNatLit cfg.depth, toExpr w]
  let hTest ← proveByKernel (← mkEq testE (mkConst ``Bool.true))
  mkAppM ``not_of_exclusionTest #[hTest, box.hv, hP]

/-- Proves a conjunction of bounds at the point of the box. -/
partial def proveBody (cfg : Config) (vars : Vars) {N : ℕ} (box : Box N) (g : MVarId) :
    TacticM Unit := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let rel (k : ℕ) (l r : Expr) : TacticM Unit := do
    unless ← isReal l do throwError "the bound {tgt} is not an inequality of real numbers"
    let pf ← proveRel cfg vars box k l r
    unless ← isDefEq (← inferType pf) tgt do
      throwError "internal error: the proof of {tgt} has the type {← inferType pf}"
    g.assign pf
  match tgt.getAppFnArgs with
  | (``And, #[p, q]) =>
    let g₁ ← mkFreshExprSyntheticOpaqueMVar p
    let g₂ ← mkFreshExprSyntheticOpaqueMVar q
    g.assign (mkApp4 (mkConst ``And.intro) p q g₁ g₂)
    proveBody cfg vars box g₁.mvarId!
    proveBody cfg vars box g₂.mvarId!
  | (``LT.lt, #[_, _, l, r]) => rel 0 l r
  | (``LE.le, #[_, _, l, r]) => rel 1 l r
  | (``GT.gt, #[_, _, l, r]) => rel 0 r l
  | (``GE.ge, #[_, _, l, r]) => rel 1 r l
  | (``Ne, #[_, l, r]) => rel 2 l r
  | (``Not, #[p]) =>
    match p.getAppFnArgs with
    | (``Eq, #[_, l, r]) => rel 2 l r
    | (``And, _) =>
      let pf ← proveExclusion cfg vars box (← andList p)
      unless ← isDefEq (← inferType pf) tgt do
        throwError "internal error: the proof of {tgt} has the type {← inferType pf}"
      g.assign pf
    | _ => throwError m!"unsupported bound{indentExpr tgt}"
  | _ => throwError m!"unsupported bound{indentExpr tgt}\nExpected `<`, `≤`, `>`, `≥`, `≠`, a \
      conjunction of these, or the negation `¬ (l₁ = r₁ ∧ …)` of a system of equations."

/-- `dyadic_bound` proves bounds of real expressions on boxes with rational endpoints by
branch and bound in dyadic interval arithmetic, checked by the kernel (`decide +kernel`). Goals:
```
∀ x ∈ Set.Icc a b, f x < c                       -- also `≤`, `>`, `≥`, `≠`, and `∧` of these
∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, f x y ≤ g x y
∀ x : Fin n → ℝ, x ∈ Set.Icc ![a₁, …] ![b₁, …] → f x ≠ c   -- atoms `x i`
∀ x : Fin n → ℝ, x 0 ∈ Set.Icc a₀ b₀ ∧ … → ¬ (f₁ x = g₁ x ∧ f₂ x = g₂ x)
```
The endpoints must have rational values (`norm_num` computes them; vectors may also be
`fun _ ↦ a` or numerals such as `0`, `1`, `-1`). On an empty box (`b < a` in some coordinate)
the goal holds vacuously and is proved so. The expressions may use rational constants,
`+`, `-`, `*`, `/`, `⁻¹`, `^` with numeral exponents (natural or integer, also as real
exponents), `Real.exp`, `Real.log`, `√`, `|·|`, `max`, `min` and definitions that unfold to
these. If one side is a rational constant, the other side is bounded; otherwise their difference
is compared with `0`. A negated system of equations is proved by the exclusion test.

The test of `ConvexAnalysis.IntervalBranchAndBound` bisects the box until the natural interval
extension or the mean value form proves the bound on every piece. It is first run outside the
kernel to choose the width of the mean value form and to report failures; then the kernel
checks it. Options: `dyadic_bound (prec := 40) (depth := 50) (mvfWidth := 1/64)
(maxBoxes := 2000)`; by default the precision is `2⁻³⁰`, the depth `40`, the budget `300`
boxes, and the cheapest of several widths of the mean value form is taken. -/
syntax (name := dyadicBound) "dyadic_bound" (dyadicOption)* : tactic

elab_rules : tactic
  | `(tactic| dyadic_bound $opts:dyadicOption*) => do
    let cfg ← elabConfig opts
    let g ← getMainGoal
    let (vars, ⟨N, box⟩, g) ← introBox g
    -- an empty box: the goal holds vacuously
    if let some i := (List.finRange N).find? (fun i ↦ box.hi i < box.lo i) then
      g.withContext do
        let iE ← finLit N i.val
        let h ← proveByKernel (← mkAppM ``LT.lt #[mkApp box.hiE iE, mkApp box.loE iE])
        let pf ← mkAppOptM ``false_of_mem_Icc_of_lt
          #[mkNatLit N, box.loE, box.hiE, box.v, box.hv, iE, h]
        g.assign (← mkFalseElim (← g.getType) pf)
    else
      proveBody cfg vars box g
    replaceMainGoal []

/-! #### `dyadic_unique_zero` -/

/-- The data of the existence tests found outside the kernel: the precision, the point `x₀`,
the preconditioner `Y` and whether the Hansen–Sengupta test is used. -/
structure ZeroData (N : ℕ) where
  /-- The precision. -/
  prec : ℕ
  /-- The point `x₀`. -/
  x₀ : Fin N → ℚ
  /-- An approximate inverse of the Jacobian at `x₀`. -/
  Y : Fin N → Fin N → ℚ
  /-- Whether the Hansen–Sengupta test is used instead of the Krawczyk test. -/
  hansenSengupta : Bool

/-- Finds the data of an existence test outside the kernel: `x₀` by Newton's method from the
midpoint of the box (or the midpoint), `Y` as the inverse of the Jacobian at `x₀` in floating
point arithmetic, rounded to `12` digits, the precision from the options or about `20` bits finer
than the box; tries the Krawczyk test, then the Hansen–Sengupta test, then both at a finer
precision. -/
def searchZero {N : ℕ} (cfg : Config) (F : Array (RatArithExpr (Fin N))) (lo hi : Fin N → ℚ) :
    MetaM (ZeroData N) := do
  unless (List.finRange N).all fun i ↦ lo i < hi i do
    throwError "the box is degenerate: a lower endpoint is not below the upper one"
  let mid : Array Float := (Array.ofFn fun i : Fin N ↦ ratToFloat ((lo i + hi i) / 2))
  let xf := newton F mid
  let inside := (List.finRange N).all fun i ↦
    match floatToRat? xf[i]! with
    | some q => lo i ≤ q && q ≤ hi i
    | none => false
  let x₀ : Fin N → ℚ := fun i ↦
    if inside then (floatToRat? xf[i]!).getD 0 else (lo i + hi i) / 2
  let x₀f : Array Float := Array.ofFn fun i ↦ ratToFloat (x₀ i)
  let some Yf := inverse (jacobian F x₀f) |
    throwError "no unique zero was proved: the Jacobian is singular at {x₀f} (in floating point \
      arithmetic); the box may contain several zeros or a multiple zero"
  let Y : Fin N → Fin N → ℚ := fun i j ↦ ((floatToRat? (Yf[i]!)[j]!).map (roundSig · 12)).getD 0
  let r := (List.finRange N).foldl (fun m i ↦ min m ((hi i - lo i) / 2))
    ((List.finRange N).foldl (fun m i ↦ max m ((hi i - lo i) / 2)) 0)
  -- `⌈log₂ (1 / r)⌉`, up to one, computed exactly
  let bits := Nat.log2 (r.den / r.num.toNat) + 1
  let prec₀ := if cfg.prec = 0 then Nat.min 2000 (Nat.max 53 (bits + 20)) else cfg.prec
  let Fn : Fin N → RatArithExpr (Fin N) := fun k ↦ F.getD k.val (.const 0)
  let precs := if cfg.prec = 0 then [prec₀, prec₀ + 30] else [prec₀]
  trace[IntervalTactic] "x₀ = {x₀f}, Y ≈ {Yf}, precision 2^-{prec₀}"
  for prec in precs do
    if krawczykTest prec Fn lo hi x₀ (Matrix.of Y) then
      trace[IntervalTactic] "the Krawczyk test succeeds at the precision 2^-{prec}"
      return ⟨prec, x₀, Y, false⟩
    trace[IntervalTactic] "the Krawczyk test fails at the precision 2^-{prec}"
    if hansenSenguptaTest prec Fn lo hi x₀ (Matrix.of Y) then
      trace[IntervalTactic] "the Hansen–Sengupta test succeeds at the precision 2^-{prec}"
      return ⟨prec, x₀, Y, true⟩
  let precsMsg := ", ".intercalate (precs.map (s!"2^-{·}"))
  throwError m!"no unique zero was proved: the Krawczyk and the Hansen–Sengupta tests fail at \
    the precision {precsMsg} with x₀ = {x₀f} (Newton's method from the midpoint \
    {if inside then "ended in the box" else "left the box"}) and Y ≈ {Yf}. The box may \
    contain no zero or several, or be too wide; try a smaller box around a simple zero."

/-- Builds the dyadic test for the data and proves it by `decide +kernel`; returns the theorem
`HasUniqueZero F lo hi`. -/
def proveHasUniqueZero {N : ℕ} (d : ZeroData N) (FE loE hiE : Expr) : TacticM Expr := do
  let q := mkConst ``Rat
  let x₀E ← mkVec q ((List.finRange N).map fun i ↦ toExpr (d.x₀ i))
  let rows ← (List.finRange N).mapM fun i ↦ mkVec q ((List.finRange N).map fun j ↦ toExpr (d.Y i j))
  let rowTy ← mkArrow (mkApp (mkConst ``Fin) (mkNatLit N)) q
  let finN := mkApp (mkConst ``Fin) (mkNatLit N)
  let YE ← mkAppM ``DFunLike.coe #[← mkAppOptM ``Matrix.of #[finN, finN, q], ← mkVec rowTy rows]
  let (testN, thmN) := if d.hansenSengupta then
      (``hansenSenguptaTest, ``existsUnique_eq_zero_of_hansenSenguptaTest)
    else (``krawczykTest, ``existsUnique_eq_zero_of_krawczykTest)
  let testE ← mkAppM testN #[mkNatLit d.prec, FE, loE, hiE, x₀E, YE]
  let hTest ← proveByKernel (← mkEq testE (mkConst ``Bool.true))
  mkAppM thmN #[hTest]

/-- `dyadic_unique_zero` proves that an equation or a square system of equations has exactly one
solution in a box with rational endpoints, by the dyadic Krawczyk test (or, if it fails, the
Hansen–Sengupta test), checked by the kernel (`decide +kernel`). Goals:
```
∃! x ∈ Set.Icc a b, f x = g x                           -- x : ℝ
∃! x : Fin n → ℝ, x ∈ Set.Icc ![a₀, …] ![b₀, …] ∧ f₀ x = g₀ x ∧ … ∧ fₙ₋₁ x = gₙ₋₁ x
∃! x : Fin n → ℝ, (x 0 ∈ Set.Icc a₀ b₀ ∧ … ∧ x (n - 1) ∈ Set.Icc aₙ₋₁ bₙ₋₁) ∧ f₀ x = g₀ x ∧ …
```
with expressions as for `dyadic_bound`. The point `x₀` (Newton's method from the midpoint of the
box) and the preconditioner `Y` (the inverse of the Jacobian at `x₀`) are computed in floating
point arithmetic outside the kernel, and the test is run there first; the kernel checks it with
these data in exact dyadic arithmetic. The derivatives are symbolic. The only option used is
`(prec := p)`; by default the precision is about `20` bits finer than the smallest half-width of
the box, and at least `53` bits. -/
syntax (name := dyadicUniqueZero) "dyadic_unique_zero" (dyadicOption)* : tactic

elab_rules : tactic
  | `(tactic| dyadic_unique_zero $opts:dyadicOption*) => do
    let cfg ← elabConfig opts [`prec]
    let g ← getMainGoal
    g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let (``ExistsUnique, #[α, p]) := tgt.getAppFnArgs |
      throwError "the goal is not of the form `∃! x, x ∈ Set.Icc a b ∧ …`"
    let .lam nm _ _ _ := p | throwError "the goal is not of the form `∃! x, …`"
    let proof ← withLocalDeclD nm α fun x ↦ do
      let body ← whnfR (mkApp p x).headBeta
      let (``And, #[B, P]) := body.getAppFnArgs |
        throwError "the goal is not of the form `∃! x, x ∈ Set.Icc a b ∧ …`"
      if (← whnfR α).isConstOf ``Real then
        let some (y, a, b) ← iccMem? B | throwError "expected `{x} ∈ Set.Icc a b`, not {B}"
        unless y == x do throwError "expected `{x} ∈ Set.Icc a b`, not {B}"
        let (lo, loE, ha) ← ratOf a "the lower endpoint"
        let (hi, hiE, hb) ← ratOf b "the upper endpoint"
        let v := Expr.lam `i (mkApp (mkConst ``Fin) (mkNatLit 1)) x .default
        let (e, eE, hP) ← reifyEq 1 (.scalars #[x]) v P
        let d ← searchZero cfg #[e] (fun _ ↦ lo) (fun _ ↦ hi)
        let fin1 := mkApp (mkConst ``Fin) (mkNatLit 1)
        let FE := Expr.lam `k fin1 eE .default
        let h ← proveHasUniqueZero d FE (.lam `i fin1 loE .default) (.lam `i fin1 hiE .default)
        mkAppOptM ``existsUnique_of_hasUniqueZero_real #[none, none, none, none, none,
          ← mkLambdaFVars #[x] P, ha, hb, ← mkLambdaFVars #[x] hP, h]
      else
        let some n ← vecDim? α |
          throwError "the variable has type {α}, not `ℝ` or `Fin n → ℝ`"
        let (lo, hi, loE, hiE, hB) ← vectorBoxIff n x B
        let eqs ← andList P
        unless eqs.length == n do
          throwError "expected {n} equations for {n} unknowns, found {eqs.length}"
        let (Fs, FE, hP) ← reifySystem n (.vector x n) x eqs
        let d ← searchZero cfg Fs (fun i ↦ lo[i]!) (fun i ↦ hi[i]!)
        let h ← proveHasUniqueZero d FE loE hiE
        mkAppOptM ``existsUnique_of_hasUniqueZero #[none, none, none, none,
          ← mkLambdaFVars #[x] B, ← mkLambdaFVars #[x] P, ← mkLambdaFVars #[x] hB,
          ← mkLambdaFVars #[x] hP, h]
    unless ← isDefEq (← inferType proof) tgt do
      throwError "internal error: the proof has the type {← inferType proof}"
    g.assign proof
    replaceMainGoal []

end ConvexAnalysis.IntervalTactic

end
