/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.BranchAndBound
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.Interval.Basic

/-!
# Interval arithmetic

Interval arithmetic computes with closed intervals `[a, b]` instead of real numbers. Every
operation returns an interval that contains the results of the operation on all points of its
arguments, so evaluating an expression in interval arithmetic on a box gives guaranteed bounds
for its range over the box (the fundamental theorem of interval arithmetic). This file develops
the theory of [Moore][Moore1966] and [Neumaier, Chapters 1–2][Neumaier1990] for real intervals:
the interval operations, the natural interval extension of arithmetic expressions, its inclusion
isotonicity and linear convergence, the mean value form with its quadratic convergence, outward
rounding, and interval branch and bound (the Moore–Skelboe algorithm) as a corollary of
`ConvexAnalysis.BranchAndBound`.

Intervals are Mathlib's `NonemptyInterval ℝ` (`X.fst ≤ X.snd`, denoting `Icc X.fst X.snd`, ordered
by inclusion), whose `+`, `-` (negation and subtraction), `pure` and `length` are used as they are.

## Main definitions

* `ConvexAnalysis.IntervalArith.mul`, `ConvexAnalysis.IntervalArith.inv`,
  `ConvexAnalysis.IntervalArith.exp`, `ConvexAnalysis.IntervalArith.log`,
  `ConvexAnalysis.IntervalArith.sqrt`, `ConvexAnalysis.IntervalArith.pow`: the product, the inverse
  of an interval not containing `0`, the exponential, the logarithm of a positive interval, the
  square root and natural powers of intervals. `ConvexAnalysis.IntervalArith.mag` and
  `ConvexAnalysis.IntervalArith.mig` are the largest and the least absolute value of a point of an
  interval. `ConvexAnalysis.IntervalArith.div` is the quotient `X Y⁻¹` (`0` if `0 ∈ Y`).
* `ConvexAnalysis.IntervalArith.box X`, `ConvexAnalysis.IntervalArith.width X`,
  `ConvexAnalysis.IntervalArith.ofCorners a b`: the box of an interval vector
  `X : ι → NonemptyInterval ℝ`, its width (the largest length of a side), and the interval vector of
  `Icc a b`.
* `ConvexAnalysis.IntervalArith.intervalHull S`: the **interval hull** of a bounded set of reals, an
  element of Mathlib's lattice `Interval ℝ` (`⊥` for the empty set).
* `ConvexAnalysis.ArithExpr ι`: arithmetic expressions in the variables `ι` with constants, `+`,
  `-`, `*`, `⁻¹`, `exp`, `log`, `√` and natural powers; `ConvexAnalysis.ArithExpr.eval` is the real
  value, `ConvexAnalysis.ArithExpr.IsDefinedAt` the domain condition, and
  `ConvexAnalysis.ArithExpr.intervalEval` the **natural interval extension**, which is undefined
  (`none`) where a domain condition may fail.
* `ConvexAnalysis.ArithExpr.IsRoundedEval X e G`: `G` is a result of evaluating `e` on `X` in
  interval arithmetic with **outward rounding**.
* `ConvexAnalysis.ArithExpr.IsSingleUse`: every variable occurs at most once.
  `ConvexAnalysis.ArithExpr.SqrtArgPos`: every square root has an argument bounded away from `0`.
* `ConvexAnalysis.IntervalArith.meanValueForm`: the **mean value form**
  `f(c) + ∑ i, G i · (X i - c i)`.
* `ConvexAnalysis.BranchAndBound.intervalBound`, `ConvexAnalysis.BranchAndBound.intervalNode`,
  `ConvexAnalysis.BranchAndBound.intervalPoint`: **interval branch and bound** on the bisection tree
  of a box, with the lower endpoints of the natural interval extension as bounds;
  `ConvexAnalysis.BranchAndBound.meanValueBound`, `ConvexAnalysis.BranchAndBound.meanValueNode`: the
  same with the mean value form.
* `ConvexAnalysis.IntervalArith.ofInclusion f I`: the real interval that an interval `I` of
  Mathlib's `inclusion` tactic with finite endpoints denotes under `f` (for the tactic,
  `Dyadic.toReal`).

## Main statements

* `ConvexAnalysis.IntervalArith.mul_mem_mul`, `ConvexAnalysis.IntervalArith.inv_mem_inv`, …: the
  **inclusion property** of the operations; `ConvexAnalysis.IntervalArith.coe_add`,
  `ConvexAnalysis.IntervalArith.coe_mul`, `ConvexAnalysis.IntervalArith.coe_inv`,
  `ConvexAnalysis.IntervalArith.coe_pow`, …: they are **exact**, the interval result is the set of
  all results; `ConvexAnalysis.IntervalArith.add_mono`, `ConvexAnalysis.IntervalArith.mul_mono`, …:
  **inclusion isotonicity**; `ConvexAnalysis.IntervalArith.mul_le_iff`, …: the exact result is the
  least interval with the inclusion property. `ConvexAnalysis.IntervalArith.length_mul_le`,
  `ConvexAnalysis.IntervalArith.length_inv_le`, … bound the lengths.
* `ConvexAnalysis.ArithExpr.eval_mem_of_intervalEval_eq_some`,
  `ConvexAnalysis.ArithExpr.image_eval_subset`: the **fundamental theorem of interval arithmetic**
  ([Neumaier, Theorem 1.4.1][Neumaier1990]): the range of `e` over the box `X` lies in the natural
  interval extension, whenever it is defined; then `e` is defined on the box
  (`ConvexAnalysis.ArithExpr.isDefinedAt_of_intervalEval_eq_some`).
* `ConvexAnalysis.ArithExpr.intervalEval_mono`: **inclusion isotonicity** of the natural interval
  extension.
* `ConvexAnalysis.ArithExpr.IsRoundedEval.eval_mem`, `ConvexAnalysis.ArithExpr.isRoundedEval_iff`:
  the fundamental theorem holds **with outward rounding**: the rounded results are exactly the
  intervals that contain the natural interval extension.
* `ConvexAnalysis.ArithExpr.intervalEval_sub_var_self`: the **dependency problem**: `x - x` on
  `[0, 1]` gives `[-1, 1]`. `ConvexAnalysis.ArithExpr.coe_intervalEval_of_isSingleUse`: **Moore's
  single-use theorem**: if every variable occurs at most once, the natural interval extension is the
  exact range.
* `ConvexAnalysis.ArithExpr.exists_length_intervalEval_le_modulus`: **convergence** of the natural
  interval extension: on the subboxes `X` of a box `X₀` on which it is defined, its length is at
  most `ω (width X)` with `ω t → 0`; hence `e` is uniformly continuous on `X₀`
  (`ConvexAnalysis.ArithExpr.exists_abs_eval_sub_le`, `ConvexAnalysis.ArithExpr.continuousOn_eval`).
* `ConvexAnalysis.ArithExpr.exists_length_intervalEval_le`: **linear convergence**: if every square
  root has an argument away from `0`, the length is at most `C · width X`, and `e` is Lipschitz on
  `X₀` (`ConvexAnalysis.ArithExpr.exists_lipschitzOnWith_eval`). The condition cannot be dropped
  (`ConvexAnalysis.ArithExpr.not_exists_length_intervalEval_sqrt_var_le`: `√x` on `[0, 1]`).
* `ConvexAnalysis.IntervalArith.mem_meanValueForm`: the mean value form encloses the range;
  `ConvexAnalysis.IntervalArith.exists_le_fst_meanValueForm_add_sum`: its **a posteriori
  overestimation bound** `∑ i, length (G i) · |X i - c i|`;
  `ConvexAnalysis.IntervalArith.exists_le_fst_meanValueForm`,
  `ConvexAnalysis.IntervalArith.exists_snd_meanValueForm_le`: **quadratic convergence of the mean
  value form**: if the derivative enclosures have length `O(width X)`, both endpoints are within
  `n L (width X)²` of values of `f` on `X`.
* `ConvexAnalysis.BranchAndBound.isLowerBound_intervalBound`,
  `ConvexAnalysis.BranchAndBound.isConsistent_intervalBound`,
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_interval`,
  `ConvexAnalysis.BranchAndBound.exists_incumbent_sub_intervalBound_le`: **convergence of interval
  branch and bound** for every expression whose natural interval extension is defined on the box:
  the bounds are consistent, and the bounds and the incumbent values converge to the minimum;
  `ConvexAnalysis.BranchAndBound.isConsistent_meanValueBound`,
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_meanValue` and their `_of_length_le`
  versions for bounded derivative enclosures: the same with the mean value form.
* `ConvexAnalysis.IntervalArith.ofInclusion_add`, `ConvexAnalysis.IntervalArith.ofInclusion_neg`,
  `ConvexAnalysis.IntervalArith.ofInclusion_sub`,
  `ConvexAnalysis.IntervalArith.mul_le_of_ofInclusion`: on finite intervals, `+`, `-` of Mathlib's
  `inclusion` tactic are exact and its `*` contains the exact product, so its results are outward
  roundings in the sense of `ConvexAnalysis.ArithExpr.IsRoundedEval`.

## Implementation notes

* Intervals. Mathlib's `NonemptyInterval α` has the exact sum, negative and difference for ordered
  additive groups, the `SetLike` coercion to `Icc`, and the inclusion order. Its `*`, `⁻¹`, `/` and
  `^` multiply endpoints and need monotone multiplication (`MulLeftMono`, ordered groups), so they
  do not apply to `ℝ`: the product of intervals with signed endpoints needs the least and the
  largest of the four endpoint products. Mathlib PR #20636 (multiplication of intervals in rings)
  was closed unmerged. The real operations are therefore functions in the namespace `IntervalArith`,
  not instances, so that a later Mathlib instance cannot clash.
* Partial operations. `ConvexAnalysis.IntervalArith.inv` and `ConvexAnalysis.IntervalArith.log` take
  the domain condition (`0 ∉ X`, `0 < X.fst`) as an argument, and
  `ConvexAnalysis.ArithExpr.intervalEval` returns an `Option`. The real value
  `ConvexAnalysis.ArithExpr.eval` uses Mathlib's total functions (`0⁻¹ = 0`); the fundamental
  theorem needs no domain hypothesis, since a defined natural interval extension excludes the junk
  values. The square root is defined in the natural interval extension for arguments with
  `0 ≤ X.fst`; it is not Lipschitz at `0` (the length of `ConvexAnalysis.IntervalArith.sqrt [0, h]`
  is `√h`), so linear convergence assumes `ConvexAnalysis.ArithExpr.SqrtArgPos`, the analogue of
  Neumaier's condition that `f` is Lipschitz at `X₀`. Convergence without a rate, and with it
  interval branch and bound, needs no such condition, since `√b - √a ≤ √(b - a)`.
* Exactness. Every operation is exact (the image of the box under the operation), by the
  intermediate value theorem and connectedness. Inclusion isotonicity, the characterizations
  `ConvexAnalysis.IntervalArith.mul_le_iff` and Moore's single-use theorem follow from exactness.
* Outward rounding. An implementation with floating-point or dyadic endpoints returns, for each
  operation, an interval that contains the exact interval result on its (rounded) arguments; by
  `ConvexAnalysis.IntervalArith.mul_le_iff` and its analogues, this is the same as the inclusion
  property of the implemented operation. `ConvexAnalysis.ArithExpr.IsRoundedEval` describes such
  evaluations inductively.
* The `inclusion` tactic of Mathlib (`Mathlib/Tactic/Inclusion`; PRs #42850, #45638, #46487,
  #46628, #46311 and #45432 merged, #45720 open) is an engine that proves numerical bounds on closed
  real terms. Its class `Inclusion.ToSet Iα α` (`toSet : Iα → Set α`) is how a computational
  interval type denotes sets; its `Inclusion.Interval α` has endpoints in `WithBot α` and
  `WithTop α`, computes with `α = Dyadic` for `ℝ`, and its correctness lemmas
  (`Inclusion.Interval.mul_mem`, …) are inclusion properties stated for any map `f : α → ℝ` of the
  endpoints. `ConvexAnalysis.IntervalArith.ofInclusion f` converts its finite intervals to
  `NonemptyInterval ℝ`; the conversion of the tactic's sum, negative and difference is the exact
  interval result, and the conversion of its product contains `ConvexAnalysis.IntervalArith.mul`.
  The other operations of the tactic (`exp`, `log`, `√`, powers) are bridged in
  `ConvexAnalysis.IntervalDyadic`, which also builds a computable evaluator from them. No
  `Inclusion.ToSet` instance is declared for `NonemptyInterval ℝ`: the tactic's generic `Membership`
  instance for `ToSet` types would duplicate the `SetLike` membership. The tactic has no inclusion
  isotonicity, single-use theorem or convergence theory, which this file supplies for the exact
  operations.
* Boxes are interval vectors `X : ι → NonemptyInterval ℝ`, ordered coordinatewise by inclusion;
  `ConvexAnalysis.IntervalArith.box X` is an `Icc` in `ι → ℝ`, and its width is its diameter in the
  sup norm (`ConvexAnalysis.IntervalArith.diam_box`), the convention of `ConvexAnalysis.Box`.
* Mean value form. It is stated for any function `G` of boxes that encloses the partial derivatives
  `f' x (Pi.single i 1)`; `ConvexAnalysis.IntervalDerivative` computes such a `G` from an
  expression by interval differentiation. A rounded value of `f c` may be used
  (`ConvexAnalysis.IntervalArith.mem_add_sum_of_mem`).
* Branch and bound. The boxes are those of longest-edge bisection
  (`ConvexAnalysis.Box.bisectionSet`), and the points evaluated are their centers
  (`ConvexAnalysis.BranchAndBound.bisectionCenter`). The bounds of the natural interval extension do
  not decrease from a box to its halves, by inclusion isotonicity, so the lower bounds increase
  along the run; the mean value bounds need not.
* Searches on 2026-11-30 (Mathlib `d747d52`): Mathlib has no multiplication or inverse of real
  intervals, no natural interval extension, centered or mean value form, and no interval branch and
  bound; no pull request (any state) matches "interval extension", "centered form", "Moore interval"
  or "mean value form interval"; "interval arithmetic" finds the `inclusion` tactic PRs and #20636.

## References

* [R. E. Moore, *Interval Analysis*][Moore1966], Prentice-Hall, 1966.
* [R. E. Moore, R. B. Kearfott, M. J. Cloud, *Introduction to Interval
  Analysis*][MooreKearfottCloud2009], SIAM, 2009.
* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990, Sections 1.4, 2.1 and 2.3.
* [R. Krawczyk, K. Nickel, *Die zentrische Form in der Intervallarithmetik, ihre quadratische
  Konvergenz und ihre Inklusionsisotonie*][KrawczykNickel1982], Computing 28 (1982), 117–137.
* [H. Ratschek, J. Rokne, *Computer Methods for the Range of Functions*][RatschekRokne1984], Ellis
  Horwood, 1984.
* [H. Ratschek, J. Rokne, *New Computer Methods for Global Optimization*][RatschekRokne1988],
  Ellis Horwood, 1988.
* [S. Skelboe, *Computation of rational interval functions*][Skelboe1974], BIT 14 (1974), 87–95.

## Tags

interval arithmetic, interval analysis, natural interval extension, inclusion function,
inclusion isotonicity, dependency problem, single-use expression, mean value form, centered
form, outward rounding, interval branch and bound, Moore–Skelboe algorithm
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace ConvexAnalysis

namespace IntervalArith

/-! ### Operations on intervals -/

section Operations

variable {X X' Y Y' G : NonemptyInterval ℝ} {x y : ℝ}

/-- The lower endpoint is a point of the interval. -/
theorem fst_mem (X : NonemptyInterval ℝ) : X.fst ∈ X := ⟨le_rfl, X.fst_le_snd⟩

/-- The upper endpoint is a point of the interval. -/
theorem snd_mem (X : NonemptyInterval ℝ) : X.snd ∈ X := ⟨X.fst_le_snd, le_rfl⟩

/-- A point of `X` is a point of every interval containing `X`. -/
protected theorem mem_of_le_of_mem (h : X ≤ Y) (hx : x ∈ X) : x ∈ Y :=
  NonemptyInterval.coe_subset_coe.2 h hx

/-- `X ≤ Y` if every point of `X` is a point of `Y`. -/
theorem le_of_forall_mem (h : ∀ x ∈ X, x ∈ Y) : X ≤ Y :=
  NonemptyInterval.coe_subset_coe.1 h

/-- Two points of an interval differ by at most its length. -/
theorem abs_sub_le_length (hx : x ∈ X) (hy : y ∈ X) : |x - y| ≤ X.length :=
  Real.dist_le_of_mem_Icc hx hy

/-- A subinterval is not longer than the interval. -/
theorem length_mono (h : X ≤ Y) : X.length ≤ Y.length := by
  rw [NonemptyInterval.length, NonemptyInterval.length]
  linarith [h.1, h.2]

/-- **Addition is exact**: the interval sum is the set of all sums. -/
theorem coe_add (X Y : NonemptyInterval ℝ) :
    ((X + Y : NonemptyInterval ℝ) : Set ℝ) = (X : Set ℝ) + (Y : Set ℝ) :=
  (Icc_add_Icc X.fst_le_snd Y.fst_le_snd).symm

/-- The **inclusion property** of interval addition. -/
theorem add_mem_add (hx : x ∈ X) (hy : y ∈ Y) : x + y ∈ X + Y :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- **Inclusion isotonicity** of interval addition. -/
theorem add_mono (hX : X ≤ X') (hY : Y ≤ Y') : X + Y ≤ X' + Y' :=
  ⟨add_le_add hX.1 hY.1, add_le_add hX.2 hY.2⟩

/-- The interval sum is the least interval with the inclusion property: an interval contains it
iff it contains all sums. Any interval operation with the inclusion property therefore returns an
outward rounding of the exact one (`ArithExpr.IsRoundedEval`). -/
protected theorem add_le_iff : X + Y ≤ G ↔ ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ G := by
  rw [← NonemptyInterval.coe_subset_coe, coe_add, ← image2_add, image2_subset_iff]
  rfl

/-- Negation is exact. -/
theorem coe_neg (X : NonemptyInterval ℝ) : ((-X : NonemptyInterval ℝ) : Set ℝ) = -(X : Set ℝ) :=
  (neg_Icc _ _).symm

/-- **Inclusion isotonicity** of interval negation. -/
theorem neg_mono (hX : X ≤ X') : -X ≤ -X' :=
  ⟨neg_le_neg hX.2, neg_le_neg hX.1⟩

/-- The interval negative is the least interval containing all negatives. -/
theorem neg_le_iff : -X ≤ G ↔ ∀ x ∈ X, -x ∈ G := by
  rw [← NonemptyInterval.coe_subset_coe, coe_neg, ← image_neg_eq_neg, image_subset_iff]
  rfl

/-- The **product of two intervals**: the least and the largest of the four products of the
endpoints. -/
noncomputable def mul (X Y : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd)),
    max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd))),
    (min_le_left _ _).trans ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))⟩

/-- A product `x y` with `x ∈ [a, b]` lies between `a y` and `b y`. -/
private theorem min_le_mul_and_mul_le_max {a b x : ℝ} (hx : x ∈ Icc a b) (y : ℝ) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hy),
      (mul_le_mul_of_nonneg_right hx.2 hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hy),
      (mul_le_mul_of_nonpos_right hx.1 hy).trans (le_max_left _ _)⟩

/-- The **inclusion property** of interval multiplication. -/
theorem mul_mem_mul (hx : x ∈ X) (hy : y ∈ Y) : x * y ∈ mul X Y := by
  obtain ⟨h1, h2⟩ := min_le_mul_and_mul_le_max hx y
  obtain ⟨h3, h4⟩ := min_le_mul_and_mul_le_max (a := Y.fst) (b := Y.snd) hy X.fst
  obtain ⟨h5, h6⟩ := min_le_mul_and_mul_le_max (a := Y.fst) (b := Y.snd) hy X.snd
  simp only [mul_comm _ X.fst, mul_comm _ X.snd] at h3 h4 h5 h6
  exact ⟨(min_le_min h3 h5).trans h1, h2.trans (max_le_max h4 h6)⟩

/-- **Multiplication is exact**: the interval product is the set of all products. -/
theorem coe_mul (X Y : NonemptyInterval ℝ) :
    (mul X Y : Set ℝ) = image2 (· * ·) (X : Set ℝ) (Y : Set ℝ) := by
  refine Subset.antisymm ?_ ?_
  · have hc : IsPreconnected (image2 (· * ·) (X : Set ℝ) (Y : Set ℝ)) := by
      rw [← image_prod]
      exact (isPreconnected_Icc.prod isPreconnected_Icc).image _
        (continuous_fst.mul continuous_snd).continuousOn
    have hmem : ∀ x ∈ ({X.fst, X.snd} : Set ℝ), ∀ y ∈ ({Y.fst, Y.snd} : Set ℝ),
        x * y ∈ image2 (· * ·) (X : Set ℝ) (Y : Set ℝ) := by
      rintro x hx y hy
      refine mem_image2_of_mem ?_ ?_
      · rcases hx with rfl | rfl
        exacts [fst_mem X, snd_mem X]
      · rcases hy with rfl | rfl
        exacts [fst_mem Y, snd_mem Y]
    refine hc.Icc_subset ?_ ?_
    · rcases min_choice (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd))
        with h | h <;> rw [show (mul X Y).fst = _ from h]
      · rcases min_choice (X.fst * Y.fst) (X.fst * Y.snd) with h' | h' <;> rw [h'] <;>
          exact hmem _ (by simp) _ (by simp)
      · rcases min_choice (X.snd * Y.fst) (X.snd * Y.snd) with h' | h' <;> rw [h'] <;>
          exact hmem _ (by simp) _ (by simp)
    · rcases max_choice (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd))
        with h | h <;> rw [show (mul X Y).snd = _ from h]
      · rcases max_choice (X.fst * Y.fst) (X.fst * Y.snd) with h' | h' <;> rw [h'] <;>
          exact hmem _ (by simp) _ (by simp)
      · rcases max_choice (X.snd * Y.fst) (X.snd * Y.snd) with h' | h' <;> rw [h'] <;>
          exact hmem _ (by simp) _ (by simp)
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mul_mem_mul hx hy

/-- **Inclusion isotonicity** of interval multiplication. -/
theorem mul_mono (hX : X ≤ X') (hY : Y ≤ Y') : mul X Y ≤ mul X' Y' := by
  rw [← NonemptyInterval.coe_subset_coe, coe_mul, coe_mul]
  exact image2_subset (NonemptyInterval.coe_subset_coe.2 hX) (NonemptyInterval.coe_subset_coe.2 hY)

/-- The interval product is the least interval with the inclusion property. -/
theorem mul_le_iff : mul X Y ≤ G ↔ ∀ x ∈ X, ∀ y ∈ Y, x * y ∈ G := by
  rw [← NonemptyInterval.coe_subset_coe, coe_mul, image2_subset_iff]
  rfl

/-- The **magnitude** `|X| = max |a| |b|` of `X = [a, b]`, the largest absolute value of a point
of `X`. -/
noncomputable def mag (X : NonemptyInterval ℝ) : ℝ := max |X.fst| |X.snd|

/-- The **mignitude** `⟨X⟩` of `X = [a, b]`, the least absolute value of a point of `X`: `a` if
`0 ≤ a`, `-b` if `b ≤ 0`, and `0` if `0 ∈ X`. -/
noncomputable def mig (X : NonemptyInterval ℝ) : ℝ := max 0 (max X.fst (-X.snd))

/-- The magnitude is nonnegative. -/
theorem mag_nonneg (X : NonemptyInterval ℝ) : 0 ≤ mag X := (abs_nonneg _).trans (le_max_left _ _)

/-- Every point of `X` has absolute value at most `|X|`. -/
theorem abs_le_mag (hx : x ∈ X) : |x| ≤ mag X := by
  rw [abs_le, mag]
  have := NonemptyInterval.mem_def.1 hx
  constructor
  · linarith [neg_abs_le X.fst, le_max_left |X.fst| |X.snd|]
  · linarith [le_abs_self X.snd, le_max_right |X.fst| |X.snd|]

/-- The magnitude is monotone in the interval. -/
theorem mag_mono (h : X ≤ Y) : mag X ≤ mag Y :=
  max_le (abs_le_mag (IntervalArith.mem_of_le_of_mem h (fst_mem X)))
    (abs_le_mag (IntervalArith.mem_of_le_of_mem h (snd_mem X)))

/-- The mignitude is nonnegative. -/
theorem mig_nonneg (X : NonemptyInterval ℝ) : 0 ≤ mig X := le_max_left _ _

/-- Every point of `X` has absolute value at least `⟨X⟩`. -/
theorem mig_le_abs (hx : x ∈ X) : mig X ≤ |x| :=
  max_le (abs_nonneg x)
    (max_le (hx.1.trans (le_abs_self x)) ((neg_le_neg hx.2).trans (neg_le_abs x)))

/-- The mignitude is antitone in the interval. -/
theorem mig_anti (h : X ≤ Y) : mig Y ≤ mig X :=
  max_le_max le_rfl (max_le_max h.1 (neg_le_neg h.2))

/-- The mignitude is at most the magnitude. -/
theorem mig_le_mag (X : NonemptyInterval ℝ) : mig X ≤ mag X :=
  (mig_le_abs (fst_mem X)).trans (abs_le_mag (fst_mem X))

/-- `0 ∉ [a, b]` iff `0 < a` or `b < 0`. -/
protected theorem zero_notMem_iff : (0 : ℝ) ∉ X ↔ 0 < X.fst ∨ X.snd < 0 := by
  rw [NonemptyInterval.mem_def, not_and_or, not_le, not_le]

/-- An interval not containing `0` has positive mignitude. -/
theorem mig_pos (h : (0 : ℝ) ∉ X) : 0 < mig X := by
  rcases IntervalArith.zero_notMem_iff.1 h with h | h
  · exact h.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  · exact (neg_pos.2 h).trans_le ((le_max_right _ _).trans (le_max_right _ _))

/-- The absolute values of the points of `X` fill the interval `[⟨X⟩, |X|]`. -/
theorem image_abs (X : NonemptyInterval ℝ) : abs '' (X : Set ℝ) = Icc (mig X) (mag X) := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ ⟨mig_le_abs hx, abs_le_mag hx⟩) ?_
  have hc : IsPreconnected (abs '' (X : Set ℝ)) :=
    isPreconnected_Icc.image _ continuous_abs.continuousOn
  refine hc.Icc_subset ?_ ?_
  · rcases max_choice 0 (max X.fst (-X.snd)) with h | h <;> rw [mig, h]
    · refine ⟨0, ⟨?_, ?_⟩, abs_zero⟩ <;>
        linarith [le_max_left X.fst (-X.snd), le_max_right X.fst (-X.snd),
          le_max_right 0 (max X.fst (-X.snd))]
    · rcases max_choice X.fst (-X.snd) with h' | h' <;> rw [h'] <;> rw [h'] at h
      · refine ⟨X.fst, fst_mem X, abs_of_nonneg ?_⟩
        rw [← h]
        exact le_max_left _ _
      · refine ⟨X.snd, snd_mem X, abs_of_nonpos ?_⟩
        linarith [le_max_left 0 (-X.snd)]
  · rcases max_choice |X.fst| |X.snd| with h | h <;> rw [mag, h]
    exacts [mem_image_of_mem _ (fst_mem X), mem_image_of_mem _ (snd_mem X)]

/-- The **length of a product**: `length (X Y) ≤ |X| length Y + |Y| length X`. -/
theorem length_mul_le (X Y : NonemptyInterval ℝ) :
    (mul X Y).length ≤ mag X * Y.length + mag Y * X.length := by
  have h1 : (mul X Y).fst ∈ image2 (· * ·) (X : Set ℝ) (Y : Set ℝ) := coe_mul X Y ▸ fst_mem _
  have h2 : (mul X Y).snd ∈ image2 (· * ·) (X : Set ℝ) (Y : Set ℝ) := coe_mul X Y ▸ snd_mem _
  obtain ⟨x₁, hx₁, y₁, hy₁, h1⟩ := h1
  obtain ⟨x₂, hx₂, y₂, hy₂, h2⟩ := h2
  have e : (mul X Y).length = x₂ * (y₂ - y₁) + y₁ * (x₂ - x₁) := by
    rw [NonemptyInterval.length, ← h1, ← h2]
    ring
  have k1 : x₂ * (y₂ - y₁) ≤ mag X * Y.length := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le_mag hx₂) (abs_sub_le_length hy₂ hy₁) (abs_nonneg _) (mag_nonneg X)
  have k2 : y₁ * (x₂ - x₁) ≤ mag Y * X.length := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le_mag hy₁) (abs_sub_le_length hx₂ hx₁) (abs_nonneg _) (mag_nonneg Y)
  linarith

/-- The lower endpoint of a product is a product of points of the factors. -/
theorem exists_mul_eq_fst (X Y : NonemptyInterval ℝ) : ∃ x ∈ X, ∃ y ∈ Y, x * y = (mul X Y).fst := by
  have h : (mul X Y).fst ∈ image2 (· * ·) (X : Set ℝ) (Y : Set ℝ) := coe_mul X Y ▸ fst_mem _
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, hx, y, hy, h⟩

/-- The upper endpoint of a product is a product of points of the factors. -/
theorem exists_mul_eq_snd (X Y : NonemptyInterval ℝ) : ∃ x ∈ X, ∃ y ∈ Y, x * y = (mul X Y).snd := by
  have h : (mul X Y).snd ∈ image2 (· * ·) (X : Set ℝ) (Y : Set ℝ) := coe_mul X Y ▸ snd_mem _
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, hx, y, hy, h⟩

/-- The points of `X - c` are the numbers `x - c` with `x ∈ X`. -/
theorem mem_sub_pure_iff {c : ℝ} : x ∈ X - NonemptyInterval.pure c ↔ x + c ∈ X := by
  simp only [NonemptyInterval.mem_def, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub]
  simp only [NonemptyInterval.pure]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- If `0 ∉ [a, b]`, then `1 / b ≤ 1 / a`. -/
theorem inv_snd_le_inv_fst (h : (0 : ℝ) ∉ X) : X.snd⁻¹ ≤ X.fst⁻¹ := by
  rcases IntervalArith.zero_notMem_iff.1 h with h | h
  · exact inv_anti₀ h X.fst_le_snd
  · exact (inv_le_inv_of_neg h (X.fst_le_snd.trans_lt h)).2 X.fst_le_snd

/-- The **inverse** `[1 / b, 1 / a]` of an interval `X = [a, b]` with `0 ∉ X`. -/
noncomputable def inv (X : NonemptyInterval ℝ) (h : (0 : ℝ) ∉ X) : NonemptyInterval ℝ :=
  ⟨(X.snd⁻¹, X.fst⁻¹), inv_snd_le_inv_fst h⟩

/-- **The inverse is exact**: for `0 ∉ X`, `X⁻¹` is the set of inverses of the points of `X`. -/
theorem coe_inv (X : NonemptyInterval ℝ) (h : (0 : ℝ) ∉ X) :
    (inv X h : Set ℝ) = Inv.inv '' (X : Set ℝ) := by
  have hne : ∀ x ∈ (X : Set ℝ), x ≠ 0 := fun x hx hx0 ↦ h (hx0 ▸ hx)
  refine ((continuousOn_inv₀.mono fun x hx ↦ hne x hx).image_Icc_of_antitoneOn X.fst_le_snd
    ?_).symm
  intro x hx y hy hxy
  rcases IntervalArith.zero_notMem_iff.1 h with h | h
  · exact inv_anti₀ (h.trans_le hx.1) hxy
  · exact (inv_le_inv_of_neg (hy.2.trans_lt h) (hx.2.trans_lt h)).2 hxy

/-- The **inclusion property** of the interval inverse. -/
theorem inv_mem_inv (h : (0 : ℝ) ∉ X) (hx : x ∈ X) : x⁻¹ ∈ inv X h := by
  rw [← SetLike.mem_coe, coe_inv]
  exact mem_image_of_mem _ hx

/-- **Inclusion isotonicity** of the interval inverse. -/
theorem inv_mono (h : (0 : ℝ) ∉ X) (h' : (0 : ℝ) ∉ X') (hX : X ≤ X') : inv X h ≤ inv X' h' := by
  rw [← NonemptyInterval.coe_subset_coe, coe_inv, coe_inv]
  exact image_mono (NonemptyInterval.coe_subset_coe.2 hX)

/-- The interval inverse is the least interval containing all inverses. -/
theorem inv_le_iff (h : (0 : ℝ) ∉ X) : inv X h ≤ G ↔ ∀ x ∈ X, x⁻¹ ∈ G := by
  rw [← NonemptyInterval.coe_subset_coe, coe_inv, image_subset_iff]
  rfl

/-- The length of the inverse: `length X⁻¹ ≤ length X / ⟨X⟩²`. -/
theorem length_inv_le (h : (0 : ℝ) ∉ X) : (inv X h).length ≤ X.length / mig X ^ 2 := by
  have hm := mig_pos h
  have hpos : 0 < X.fst * X.snd := by
    rcases IntervalArith.zero_notMem_iff.1 h with h | h
    · exact mul_pos h (h.trans_le X.fst_le_snd)
    · exact mul_pos_of_neg_of_neg (X.fst_le_snd.trans_lt h) h
  have hab : mig X ^ 2 ≤ X.fst * X.snd := by
    rw [← abs_of_pos hpos, abs_mul, sq]
    exact mul_le_mul (mig_le_abs (fst_mem X)) (mig_le_abs (snd_mem X)) hm.le (abs_nonneg _)
  have e : (inv X h).length = X.length / (X.fst * X.snd) := by
    have ha : X.fst ≠ 0 := left_ne_zero_of_mul hpos.ne'
    have hb : X.snd ≠ 0 := right_ne_zero_of_mul hpos.ne'
    simp only [NonemptyInterval.length, inv]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_left (sub_nonneg.2 X.fst_le_snd) (by positivity) hab

/-- The **exponential** `[exp a, exp b]` of `X = [a, b]`. -/
noncomputable def exp (X : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(Real.exp X.fst, Real.exp X.snd), Real.exp_le_exp.2 X.fst_le_snd⟩

/-- The interval exponential is exact. -/
theorem coe_exp (X : NonemptyInterval ℝ) : (exp X : Set ℝ) = Real.exp '' (X : Set ℝ) :=
  (Real.continuous_exp.continuousOn.image_Icc_of_monotoneOn X.fst_le_snd
    (Real.exp_monotone.monotoneOn _)).symm

/-- The **inclusion property** of the interval exponential. -/
theorem exp_mem_exp (hx : x ∈ X) : Real.exp x ∈ exp X :=
  ⟨Real.exp_le_exp.2 hx.1, Real.exp_le_exp.2 hx.2⟩

/-- **Inclusion isotonicity** of the interval exponential. -/
theorem exp_mono (hX : X ≤ X') : exp X ≤ exp X' :=
  ⟨Real.exp_le_exp.2 hX.1, Real.exp_le_exp.2 hX.2⟩

/-- The interval exponential is the least interval containing all exponentials. -/
theorem exp_le_iff : exp X ≤ G ↔ ∀ x ∈ X, Real.exp x ∈ G := by
  rw [← NonemptyInterval.coe_subset_coe, coe_exp, image_subset_iff]
  rfl

/-- `exp` is Lipschitz with constant `exp b` on `X = [a, b]`. -/
theorem length_exp_le (X : NonemptyInterval ℝ) :
    (exp X).length ≤ Real.exp X.snd * X.length := by
  have h := Real.add_one_le_exp (X.fst - X.snd)
  have e : Real.exp X.fst = Real.exp X.snd * Real.exp (X.fst - X.snd) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [NonemptyInterval.length, exp]
  rw [e]
  nlinarith [Real.exp_pos X.snd]

/-- The **logarithm** `[log a, log b]` of `X = [a, b]` with `0 < a`. -/
noncomputable def log (X : NonemptyInterval ℝ) (h : 0 < X.fst) : NonemptyInterval ℝ :=
  ⟨(Real.log X.fst, Real.log X.snd), Real.log_le_log h X.fst_le_snd⟩

/-- The interval logarithm is exact. -/
theorem coe_log (X : NonemptyInterval ℝ) (h : 0 < X.fst) :
    (log X h : Set ℝ) = Real.log '' (X : Set ℝ) :=
  (Real.image_log_Icc h X.fst_le_snd).symm

/-- The **inclusion property** of the interval logarithm. -/
theorem log_mem_log (h : 0 < X.fst) (hx : x ∈ X) : Real.log x ∈ log X h :=
  ⟨Real.log_le_log h hx.1, Real.log_le_log (h.trans_le hx.1) hx.2⟩

/-- **Inclusion isotonicity** of the interval logarithm. -/
theorem log_mono (h : 0 < X.fst) (h' : 0 < X'.fst) (hX : X ≤ X') : log X h ≤ log X' h' :=
  ⟨Real.log_le_log h' hX.1, Real.log_le_log (h.trans_le X.fst_le_snd) hX.2⟩

/-- The interval logarithm is the least interval containing all logarithms. -/
theorem log_le_iff (h : 0 < X.fst) : log X h ≤ G ↔ ∀ x ∈ X, Real.log x ∈ G := by
  rw [← NonemptyInterval.coe_subset_coe, coe_log, image_subset_iff]
  rfl

/-- `log` is Lipschitz with constant `1 / a` on `X = [a, b]`, `0 < a`. -/
theorem length_log_le (h : 0 < X.fst) : (log X h).length ≤ X.length / X.fst := by
  have hb := h.trans_le X.fst_le_snd
  simp only [NonemptyInterval.length, log]
  rw [← Real.log_div hb.ne' h.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hb h)).trans (le_of_eq ?_)
  field_simp

/-- The **square root** `[√a, √b]` of `X = [a, b]`. Mathlib's `Real.sqrt` is `0` on negative
numbers; the interval extension of expressions (`ConvexAnalysis.ArithExpr.intervalEval`) uses it
only for `0 ≤ a`. -/
noncomputable def sqrt (X : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(√X.fst, √X.snd), Real.sqrt_le_sqrt X.fst_le_snd⟩

/-- The interval square root is exact. -/
theorem coe_sqrt (X : NonemptyInterval ℝ) : (sqrt X : Set ℝ) = Real.sqrt '' (X : Set ℝ) :=
  (Real.continuous_sqrt.continuousOn.image_Icc_of_monotoneOn X.fst_le_snd
    fun _ _ _ _ h ↦ Real.sqrt_le_sqrt h).symm

/-- The **inclusion property** of the interval square root. -/
theorem sqrt_mem_sqrt (hx : x ∈ X) : √x ∈ sqrt X :=
  ⟨Real.sqrt_le_sqrt hx.1, Real.sqrt_le_sqrt hx.2⟩

/-- **Inclusion isotonicity** of the interval square root. -/
theorem sqrt_mono (hX : X ≤ X') : sqrt X ≤ sqrt X' :=
  ⟨Real.sqrt_le_sqrt hX.1, Real.sqrt_le_sqrt hX.2⟩

/-- The interval square root is the least interval containing all square roots. -/
theorem sqrt_le_iff : sqrt X ≤ G ↔ ∀ x ∈ X, √x ∈ G := by
  rw [← NonemptyInterval.coe_subset_coe, coe_sqrt, image_subset_iff]
  rfl

/-- `√` is Lipschitz with constant `1 / √a` on `X = [a, b]`, `0 < a`. It is not Lipschitz on
`[0, b]`: the length of `sqrt [0, h]` is `√h`. -/
theorem length_sqrt_le (h : 0 < X.fst) : (sqrt X).length ≤ X.length / √X.fst := by
  have ha := Real.sqrt_pos.2 h
  have hb : 0 ≤ X.snd := h.le.trans X.fst_le_snd
  simp only [NonemptyInterval.length, sqrt]
  rw [le_div_iff₀ ha]
  have h1 : √X.fst ≤ √X.snd := Real.sqrt_le_sqrt X.fst_le_snd
  have h2 : (√X.snd - √X.fst) * (√X.snd + √X.fst) = X.snd - X.fst := by
    rw [show (√X.snd - √X.fst) * (√X.snd + √X.fst) = √X.snd ^ 2 - √X.fst ^ 2 by ring,
      Real.sq_sqrt hb, Real.sq_sqrt h.le]
  nlinarith [Real.sqrt_nonneg X.snd]

/-- `√` is uniformly continuous with modulus `√`: the length of `sqrt X` is at most `√(length X)`,
since `√b - √a ≤ √(b - a)`. This holds for every interval, also for `X = [0, h]`, where `√` is not
Lipschitz. -/
theorem length_sqrt_le_sqrt_length (X : NonemptyInterval ℝ) : (sqrt X).length ≤ √X.length := by
  simp only [NonemptyInterval.length, sqrt]
  rcases le_or_gt 0 X.fst with ha | ha
  · have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt (sub_nonneg.2 X.fst_le_snd)
    have h3 : √X.snd ≤ √X.fst + √(X.snd - X.fst) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sqrt_nonneg X.fst, Real.sqrt_nonneg (X.snd - X.fst)]
    linarith
  · rw [Real.sqrt_eq_zero'.2 ha.le, sub_zero]
    exact Real.sqrt_le_sqrt (by linarith)

/-- The **power** `X ^ k` of an interval: `[a ^ k, b ^ k]` for odd `k`, and `[⟨X⟩ ^ k, |X| ^ k]`
for even `k`. -/
noncomputable def pow (X : NonemptyInterval ℝ) (k : ℕ) : NonemptyInterval ℝ :=
  if h : Even k then ⟨(mig X ^ k, mag X ^ k), pow_le_pow_left₀ (mig_nonneg X) (mig_le_mag X) k⟩
  else ⟨(X.fst ^ k, X.snd ^ k), (Nat.not_even_iff_odd.1 h).strictMono_pow.monotone X.fst_le_snd⟩

/-- The interval power is exact. -/
theorem coe_pow (X : NonemptyInterval ℝ) (k : ℕ) :
    (pow X k : Set ℝ) = (· ^ k) '' (X : Set ℝ) := by
  by_cases h : Even k
  · have e : (fun x : ℝ ↦ x ^ k) = (fun x ↦ x ^ k) ∘ abs := funext fun x ↦ (h.pow_abs x).symm
    rw [e, image_comp, image_abs]
    simp only [pow, h, dite_true]
    exact ((continuous_pow k).continuousOn.image_Icc_of_monotoneOn (mig_le_mag X)
      fun x hx y _ hxy ↦ pow_le_pow_left₀ ((mig_nonneg X).trans hx.1) hxy k).symm
  · simp only [pow, h, dite_false]
    exact ((continuous_pow k).continuousOn.image_Icc_of_monotoneOn X.fst_le_snd
      ((Nat.not_even_iff_odd.1 h).strictMono_pow.monotone.monotoneOn _)).symm

/-- The **inclusion property** of the interval power. -/
theorem pow_mem_pow (hx : x ∈ X) (k : ℕ) : x ^ k ∈ pow X k := by
  rw [← SetLike.mem_coe, coe_pow]
  exact mem_image_of_mem (· ^ k) hx

/-- **Inclusion isotonicity** of the interval power. -/
theorem pow_mono (hX : X ≤ X') (k : ℕ) : pow X k ≤ pow X' k := by
  rw [← NonemptyInterval.coe_subset_coe, coe_pow, coe_pow]
  exact image_mono (NonemptyInterval.coe_subset_coe.2 hX)

/-- The interval power is the least interval containing all powers. -/
theorem pow_le_iff (k : ℕ) : pow X k ≤ G ↔ ∀ x ∈ X, x ^ k ∈ G := by
  rw [← NonemptyInterval.coe_subset_coe, coe_pow, image_subset_iff]
  rfl

/-- `x ↦ x ^ k` is Lipschitz with constant `k |X| ^ (k - 1)` on `X`. -/
theorem length_pow_le (X : NonemptyInterval ℝ) (k : ℕ) :
    (pow X k).length ≤ k * mag X ^ (k - 1) * X.length := by
  by_cases h : Even k
  · simp only [NonemptyInterval.length, pow, h, dite_true]
    have h1 := abs_pow_sub_pow_le (mag X) (mig X) k
    rw [abs_of_nonneg (mag_nonneg X), abs_of_nonneg (mig_nonneg X),
      max_eq_left (mig_le_mag X), abs_of_nonneg (sub_nonneg.2 (mig_le_mag X))] at h1
    have h2 : mag X - mig X ≤ X.length := by
      have hmag : mag X ∈ abs '' (X : Set ℝ) := (image_abs X).symm ▸ right_mem_Icc.2 (mig_le_mag X)
      have hmig : mig X ∈ abs '' (X : Set ℝ) := (image_abs X).symm ▸ left_mem_Icc.2 (mig_le_mag X)
      obtain ⟨u, hu, hu'⟩ := hmag
      obtain ⟨v, hv, hv'⟩ := hmig
      rw [← hu', ← hv']
      exact (abs_sub_abs_le_abs_sub u v).trans (abs_sub_le_length hu hv)
    refine (le_abs_self _).trans (h1.trans ?_)
    calc (mag X - mig X) * k * mag X ^ (k - 1) = k * mag X ^ (k - 1) * (mag X - mig X) := by ring
      _ ≤ k * mag X ^ (k - 1) * X.length :=
        mul_le_mul_of_nonneg_left h2 (by have := mag_nonneg X; positivity)
  · simp only [NonemptyInterval.length, pow, h, dite_false]
    have h1 := abs_pow_sub_pow_le X.snd X.fst k
    rw [abs_of_nonneg (sub_nonneg.2 X.fst_le_snd), max_comm] at h1
    refine (le_abs_self _).trans (h1.trans (le_of_eq ?_))
    rw [mag]
    ring

/-- The product of an interval with `1`. -/
@[simp]
theorem mul_one_right (X : NonemptyInterval ℝ) : mul X 1 = X := by
  ext <;> simp [mul, X.fst_le_snd]

/-- The product of `1` with an interval. -/
@[simp]
theorem mul_one_left (X : NonemptyInterval ℝ) : mul 1 X = X := by
  ext <;> simp [mul, X.fst_le_snd]

/-- The product of an interval with `0`. -/
@[simp]
theorem mul_zero_right (X : NonemptyInterval ℝ) : mul X 0 = 0 := by
  ext <;> simp [mul]

/-- The product of `0` with an interval. -/
@[simp]
theorem mul_zero_left (X : NonemptyInterval ℝ) : mul 0 X = 0 := by
  ext <;> simp [mul]

/-- Inclusion isotonicity of interval subtraction. -/
theorem sub_mono {X X' Y Y' : NonemptyInterval ℝ} (hX : X ≤ X') (hY : Y ≤ Y') :
    X - Y ≤ X' - Y' := by
  rw [NonemptyInterval.le_def] at hX hY ⊢
  rw [NonemptyInterval.fst_sub, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
    NonemptyInterval.snd_sub]
  constructor <;> linarith [hX.1, hX.2, hY.1, hY.2]

/-- The magnitude is at most `r` if every point has absolute value at most `r`. -/
theorem mag_le_of_forall {X : NonemptyInterval ℝ} {r : ℝ} (h : ∀ y ∈ X, |y| ≤ r) : mag X ≤ r :=
  max_le (h _ (fst_mem X)) (h _ (snd_mem X))

/-- The product of thin intervals is thin. -/
theorem mul_pure_pure (a c : ℝ) : mul (.pure a) (.pure c) = .pure (a * c) := by
  ext <;> simp [mul]

/-- `X (-Y) = -(X Y)`. -/
theorem mul_neg_right (X Y : NonemptyInterval ℝ) : mul X (-Y) = -mul X Y := by
  refine le_antisymm (mul_le_iff.2 fun x hx y hy ↦ ?_) (neg_le_iff.2 fun z hz ↦ ?_)
  · have : -y ∈ Y := by
      rw [NonemptyInterval.mem_def, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg] at hy
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := mul_mem_mul hx this
    rw [NonemptyInterval.mem_def, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · rw [← SetLike.mem_coe, coe_mul] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    have : -y ∈ -Y := by
      rw [NonemptyInterval.mem_def, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [← mul_neg]
    exact mul_mem_mul hx this

/-- `(-X) Y = -(X Y)`. -/
theorem mul_neg_left (X Y : NonemptyInterval ℝ) : mul (-X) Y = -mul X Y := by
  refine le_antisymm (mul_le_iff.2 fun x hx y hy ↦ ?_) (neg_le_iff.2 fun z hz ↦ ?_)
  · have : -x ∈ X := by
      rw [NonemptyInterval.mem_def, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg] at hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := mul_mem_mul this hy
    rw [NonemptyInterval.mem_def, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · rw [← SetLike.mem_coe, coe_mul] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    have : -x ∈ -X := by
      rw [NonemptyInterval.mem_def, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [← neg_mul]
    exact mul_mem_mul this hy

/-- The product of two nonpositive intervals: its lower endpoint. -/
theorem fst_mul_of_nonpos_of_nonpos (hX : X.snd ≤ 0) (hY : Y.snd ≤ 0) :
    (mul X Y).fst = X.snd * Y.snd := by
  have h1 := X.fst_le_snd
  have h2 := Y.fst_le_snd
  refine le_antisymm ((min_le_right _ _).trans (min_le_right _ _)) ?_
  change _ ≤ min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd))
  simp only [le_min_iff]
  refine ⟨⟨?_, ?_⟩, ?_, le_rfl⟩ <;> nlinarith

/-- The product of two nonpositive intervals: its upper endpoint. -/
theorem snd_mul_of_nonpos_of_nonpos (hX : X.snd ≤ 0) (hY : Y.snd ≤ 0) :
    (mul X Y).snd = X.fst * Y.fst := by
  have h1 := X.fst_le_snd
  have h2 := Y.fst_le_snd
  refine le_antisymm ?_ ((le_max_left _ _).trans (le_max_left _ _))
  change max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd)) ≤ _
  simp only [max_le_iff]
  refine ⟨⟨le_rfl, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The product of a nonpositive and a nonnegative interval: its lower endpoint. -/
theorem fst_mul_of_nonpos_of_nonneg (hX : X.snd ≤ 0) (hY : 0 ≤ Y.fst) :
    (mul X Y).fst = X.fst * Y.snd := by
  have h1 := X.fst_le_snd
  have h2 := Y.fst_le_snd
  refine le_antisymm ((min_le_left _ _).trans (min_le_right _ _)) ?_
  change _ ≤ min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd))
  simp only [le_min_iff]
  refine ⟨⟨?_, le_rfl⟩, ?_, ?_⟩ <;> nlinarith

/-- The product of a nonpositive and a nonnegative interval: its upper endpoint. -/
theorem snd_mul_of_nonpos_of_nonneg (hX : X.snd ≤ 0) (hY : 0 ≤ Y.fst) :
    (mul X Y).snd = X.snd * Y.fst := by
  have h1 := X.fst_le_snd
  have h2 := Y.fst_le_snd
  refine le_antisymm ?_ ((le_max_left _ _).trans (le_max_right _ _))
  change max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd)) ≤ _
  simp only [max_le_iff]
  refine ⟨⟨?_, ?_⟩, le_rfl, ?_⟩ <;> nlinarith

/-- The product of a nonnegative interval `P` and an interval `Y`: its lower endpoint is
`inf P (inf Y)⁺ - sup P (inf Y)⁻`. -/
theorem fst_mul_of_nonneg (hP : 0 ≤ X.fst) (Y : NonemptyInterval ℝ) :
    (mul X Y).fst = X.fst * max Y.fst 0 - X.snd * max (-Y.fst) 0 := by
  have h1 := X.fst_le_snd
  have h2 := Y.fst_le_snd
  change min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd)) = _
  rcases le_total 0 Y.fst with hY | hY
  · have e : X.fst * max Y.fst 0 - X.snd * max (-Y.fst) 0 = X.fst * Y.fst := by
      rw [max_eq_left hY, max_eq_right (by linarith : -Y.fst ≤ 0), mul_zero, sub_zero]
    rw [e]
    refine le_antisymm ((min_le_left _ _).trans (min_le_left _ _)) ?_
    simp only [le_min_iff]
    refine ⟨⟨le_rfl, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · have e : X.fst * max Y.fst 0 - X.snd * max (-Y.fst) 0 = X.snd * Y.fst := by
      rw [max_eq_right hY, max_eq_left (by linarith : 0 ≤ -Y.fst), mul_zero, zero_sub, mul_neg,
        neg_neg]
    rw [e]
    refine le_antisymm ((min_le_right _ _).trans (min_le_left _ _)) ?_
    simp only [le_min_iff]
    refine ⟨⟨?_, ?_⟩, le_rfl, ?_⟩ <;> nlinarith

/-- The product of a nonnegative interval `P` and an interval `Y`: its upper endpoint is
`sup P (sup Y)⁺ - inf P (sup Y)⁻`. -/
theorem snd_mul_of_nonneg (hP : 0 ≤ X.fst) (Y : NonemptyInterval ℝ) :
    (mul X Y).snd = X.snd * max Y.snd 0 - X.fst * max (-Y.snd) 0 := by
  have h1 := X.fst_le_snd
  have h2 := Y.fst_le_snd
  change max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd)) = _
  rcases le_total 0 Y.snd with hY | hY
  · have e : X.snd * max Y.snd 0 - X.fst * max (-Y.snd) 0 = X.snd * Y.snd := by
      rw [max_eq_left hY, max_eq_right (by linarith : -Y.snd ≤ 0), mul_zero, sub_zero]
    rw [e]
    refine le_antisymm ?_ ((le_max_right _ _).trans (le_max_right _ _))
    simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, le_rfl⟩ <;> nlinarith
  · have e : X.snd * max Y.snd 0 - X.fst * max (-Y.snd) 0 = X.fst * Y.snd := by
      rw [max_eq_right hY, max_eq_left (by linarith : 0 ≤ -Y.snd), mul_zero, zero_sub, mul_neg,
        neg_neg]
    rw [e]
    refine le_antisymm ?_ ((le_max_right _ _).trans (le_max_left _ _))
    simp only [max_le_iff]
    refine ⟨⟨?_, le_rfl⟩, ?_, ?_⟩ <;> nlinarith

/-- `|X - Y| ≤ |X| + |Y|`. -/
theorem mag_sub_le (X Y : NonemptyInterval ℝ) : mag (X - Y) ≤ mag X + mag Y := by
  refine mag_le_of_forall fun z hz ↦ ?_
  rw [NonemptyInterval.mem_def, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub] at hz
  have h1 := abs_le.1 (abs_le_mag (fst_mem X))
  have h2 := abs_le.1 (abs_le_mag (snd_mem X))
  have h3 := abs_le.1 (abs_le_mag (fst_mem Y))
  have h4 := abs_le.1 (abs_le_mag (snd_mem Y))
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `|X Y| ≤ |X| |Y|`. -/
theorem mag_mul_le (X Y : NonemptyInterval ℝ) : mag (mul X Y) ≤ mag X * mag Y := by
  refine mag_le_of_forall fun z hz ↦ ?_
  rw [← SetLike.mem_coe, coe_mul] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  rw [abs_mul]
  exact mul_le_mul (abs_le_mag hx) (abs_le_mag hy) (abs_nonneg _) (mag_nonneg _)

end Operations

/-! ### Interval division -/

section Div

variable {X X' Y Y' : NonemptyInterval ℝ} {x y : ℝ}

open Classical in
/-- The **quotient** `X / Y = {x / y | x ∈ X, y ∈ Y}` of intervals with `0 ∉ Y`, computed as
`X Y⁻¹`; it is `0` if `0 ∈ Y` (a junk value). -/
noncomputable def div (X Y : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  if h : (0 : ℝ) ∈ Y then 0 else mul X (inv Y h)

/-- The quotient for `0 ∉ Y` is the product with the inverse. -/
theorem div_of_notMem (h : (0 : ℝ) ∉ Y) : div X Y = mul X (inv Y h) := by
  simp [div, h]

/-- The **inclusion property** of interval division. -/
theorem div_mem_div (h : (0 : ℝ) ∉ Y) (hx : x ∈ X) (hy : y ∈ Y) : x / y ∈ div X Y := by
  rw [div_of_notMem h, div_eq_mul_inv]
  exact mul_mem_mul hx (inv_mem_inv h hy)

/-- **Division is exact**: every point of `X / Y` is a quotient of points of `X` and `Y`. -/
theorem exists_eq_div_of_mem (h : (0 : ℝ) ∉ Y) {z : ℝ} (hz : z ∈ div X Y) :
    ∃ x ∈ X, ∃ y ∈ Y, z = x / y := by
  rw [div_of_notMem h, ← SetLike.mem_coe, coe_mul, coe_inv] at hz
  obtain ⟨x, hx, w, ⟨y, hy, rfl⟩, rfl⟩ := hz
  exact ⟨x, hx, y, hy, (div_eq_mul_inv x y).symm⟩

/-- **Inclusion isotonicity** of interval division. -/
theorem div_mono (h : (0 : ℝ) ∉ Y') (hX : X ≤ X') (hY : Y ≤ Y') : div X Y ≤ div X' Y' := by
  have h' : (0 : ℝ) ∉ Y := fun h0 ↦ h (IntervalArith.mem_of_le_of_mem hY h0)
  rw [div_of_notMem h, div_of_notMem h']
  exact mul_mono hX (inv_mono h' h hY)

/-- The quotient of thin intervals is thin. -/
theorem div_pure_pure (a c : ℝ) :
    div (.pure a) (.pure c) = .pure (a / c) := by
  by_cases hc : c = 0
  · subst hc
    simp only [div, NonemptyInterval.mem_pure_self, dite_true, div_zero]
    rfl
  · have h : (0 : ℝ) ∉ NonemptyInterval.pure c := fun h0 ↦
      hc ((NonemptyInterval.mem_pure.1 h0).symm)
    refine le_antisymm ?_ ?_
    · rw [div_of_notMem h]
      refine (mul_le_iff).2 fun x hx y hy ↦ ?_
      rw [NonemptyInterval.mem_pure] at hx ⊢
      rw [← SetLike.mem_coe, coe_inv, NonemptyInterval.coe_pure, Set.image_singleton,
        Set.mem_singleton_iff] at hy
      rw [hx, hy, div_eq_mul_inv]
    · refine NonemptyInterval.le_def.2 ?_
      have := div_mem_div h (NonemptyInterval.mem_pure_self a) (NonemptyInterval.mem_pure_self c)
      exact ⟨this.1, this.2⟩

/-- The quotient of a nonpositive by a positive interval: its lower endpoint. -/
theorem fst_div_of_nonpos_of_pos (hX : X.snd ≤ 0) (hY : 0 < Y.fst) :
    (div X Y).fst = X.fst / Y.fst := by
  have h : (0 : ℝ) ∉ Y := fun h ↦ (h.1.trans_lt hY).false
  rw [div_of_notMem h, fst_mul_of_nonpos_of_nonneg hX (inv_nonneg.2 (hY.le.trans Y.fst_le_snd)),
    div_eq_mul_inv]
  rfl

/-- The quotient of a nonpositive by a positive interval: its upper endpoint. -/
theorem snd_div_of_nonpos_of_pos (hX : X.snd ≤ 0) (hY : 0 < Y.fst) :
    (div X Y).snd = X.snd / Y.snd := by
  have h : (0 : ℝ) ∉ Y := fun h ↦ (h.1.trans_lt hY).false
  rw [div_of_notMem h, snd_mul_of_nonpos_of_nonneg hX (inv_nonneg.2 (hY.le.trans Y.fst_le_snd)),
    div_eq_mul_inv]
  rfl

/-- `(-X) / Y = -(X / Y)`. -/
theorem div_neg_left (X Y : NonemptyInterval ℝ) : div (-X) Y = -div X Y := by
  by_cases h : (0 : ℝ) ∈ Y
  · simp [div, h]
  · rw [div_of_notMem h, div_of_notMem h, mul_neg_left]

/-- `|X / Y| ≤ |X| / ⟨Y⟩` for `0 ∉ Y`. -/
theorem mag_div_le (h : (0 : ℝ) ∉ Y) : mag (div X Y) ≤ mag X / mig Y := by
  refine mag_le_of_forall fun z hz ↦ ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_eq_div_of_mem h hz
  rw [abs_div]
  have hm := mig_pos h
  exact div_le_div₀ (mag_nonneg _) (abs_le_mag hx) hm (mig_le_abs hy)

end Div


/-! ### Boxes -/

section Box

variable {ι : Type*} {X Y : ι → NonemptyInterval ℝ} {x y a b : ι → ℝ}

/-- The **box** of an interval vector `X`: the points `x` with `x i ∈ X i` for all `i`. -/
def box (X : ι → NonemptyInterval ℝ) : Set (ι → ℝ) :=
  Icc (fun i ↦ (X i).fst) (fun i ↦ (X i).snd)

/-- Membership in a box is membership of every coordinate in its side. -/
theorem mem_box : x ∈ box X ↔ ∀ i, x i ∈ X i := by
  simp only [box, mem_Icc, Pi.le_def, NonemptyInterval.mem_def]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- The box is monotone in the interval vector. -/
theorem box_mono (h : X ≤ Y) : box X ⊆ box Y :=
  fun _ hx ↦ mem_box.2 fun i ↦ IntervalArith.mem_of_le_of_mem (h i) (mem_box.1 hx i)

/-- Boxes are nonempty. -/
theorem box_nonempty (X : ι → NonemptyInterval ℝ) : (box X).Nonempty :=
  ⟨fun i ↦ (X i).fst, mem_box.2 fun _ ↦ fst_mem _⟩

/-- The interval vector of the box with corners `a` and `b`: its sides are the intervals
`[min (a i) (b i), max (a i) (b i)]`. -/
noncomputable def ofCorners (a b : ι → ℝ) : ι → NonemptyInterval ℝ :=
  fun i ↦ ⟨(min (a i) (b i), max (a i) (b i)), min_le_max⟩

/-- For `a ≤ b`, the box of `ofCorners a b` is `Icc a b`. -/
theorem box_ofCorners (hab : a ≤ b) : box (ofCorners a b) = Icc a b := by
  simp only [box, ofCorners, min_eq_left (hab _), max_eq_right (hab _)]

/-- The smallest box containing two points of a box lies in that box. -/
theorem ofCorners_le (hx : x ∈ box X) (hy : y ∈ box X) : ofCorners x y ≤ X := fun i ↦
  ⟨le_min (mem_box.1 hx i).1 (mem_box.1 hy i).1, max_le (mem_box.1 hx i).2 (mem_box.1 hy i).2⟩

/-- A corner lies in the box it spans. -/
theorem left_mem_box_ofCorners (x y : ι → ℝ) : x ∈ box (ofCorners x y) :=
  mem_box.2 fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩

/-- A corner lies in the box it spans. -/
theorem right_mem_box_ofCorners (x y : ι → ℝ) : y ∈ box (ofCorners x y) :=
  mem_box.2 fun _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩

/-- Inclusion of boxes `Icc a b ⊆ Icc a' b'` (with `a ≤ b`) is inclusion of the interval vectors. -/
theorem ofCorners_mono {a' b' : ι → ℝ} (hab : a ≤ b) (h : Icc a b ⊆ Icc a' b') :
    ofCorners a b ≤ ofCorners a' b' := by
  have ha := (h (left_mem_Icc.2 hab)).1
  have hb := (h (right_mem_Icc.2 hab)).2
  have hab' := ha.trans (hab.trans hb)
  intro i
  simp only [ofCorners, NonemptyInterval.le_def, min_eq_left (hab i), max_eq_right (hab i),
    min_eq_left (hab' i), max_eq_right (hab' i)]
  exact ⟨ha i, hb i⟩

variable [Fintype ι]

/-- The **width** of an interval vector: the largest length of its sides, the sup norm of the
vector of lengths. -/
noncomputable def width (X : ι → NonemptyInterval ℝ) : ℝ := ‖fun i ↦ (X i).length‖

/-- The width is nonnegative. -/
theorem width_nonneg (X : ι → NonemptyInterval ℝ) : 0 ≤ width X := norm_nonneg _

/-- Every side of a box is at most as long as its width. -/
theorem length_le_width (X : ι → NonemptyInterval ℝ) (i : ι) : (X i).length ≤ width X :=
  (le_abs_self _).trans (norm_le_pi_norm (fun i ↦ (X i).length) i)

/-- A box whose sides have length at most `c ≥ 0` has width at most `c`. -/
theorem width_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, (X i).length ≤ c) : width X ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).2 fun i ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (X i).length_nonneg]
    exact h i

/-- The width is monotone. -/
theorem width_mono (h : X ≤ Y) : width X ≤ width Y :=
  width_le (width_nonneg Y) fun i ↦ (length_mono (h i)).trans (length_le_width Y i)

/-- The width of a box is its diameter in the sup norm of `ι → ℝ`. -/
theorem diam_box (X : ι → NonemptyInterval ℝ) : Metric.diam (box X) = width X := by
  rw [box, diam_Icc_eq_norm_sub fun i ↦ (X i).fst_le_snd]
  rfl

/-- The smallest box containing `x` and `y` has width `‖x - y‖` (sup norm). -/
theorem width_ofCorners (x y : ι → ℝ) : width (ofCorners x y) = ‖x - y‖ := by
  refine le_antisymm (width_le (norm_nonneg _) fun i ↦ ?_) ((pi_norm_le_iff_of_nonneg
    (width_nonneg _)).2 fun i ↦ ?_)
  · refine le_trans (le_of_eq ?_) (norm_le_pi_norm (x - y) i)
    simp only [NonemptyInterval.length, ofCorners, Pi.sub_apply, Real.norm_eq_abs,
      max_sub_min_eq_abs']
  · refine le_trans (le_of_eq ?_) (length_le_width _ i)
    simp only [NonemptyInterval.length, ofCorners, Pi.sub_apply, Real.norm_eq_abs,
      max_sub_min_eq_abs']

end Box

end IntervalArith

/-! ### Arithmetic expressions and their natural interval extension -/

/-- **Arithmetic expressions** in the variables `ι`: constants, variables, sums, negatives,
products, inverses, and the elementary functions `exp`, `log`, `√` and natural powers. -/
inductive ArithExpr (ι : Type*) : Type _
  /-- A real constant. -/
  | const (c : ℝ)
  /-- The variable `x i`. -/
  | var (i : ι)
  /-- The sum `e₁ + e₂`. -/
  | add (e₁ e₂ : ArithExpr ι)
  /-- The negative `-e`. -/
  | neg (e : ArithExpr ι)
  /-- The product `e₁ * e₂`. -/
  | mul (e₁ e₂ : ArithExpr ι)
  /-- The inverse `e⁻¹`. -/
  | inv (e : ArithExpr ι)
  /-- The exponential `exp e`. -/
  | exp (e : ArithExpr ι)
  /-- The logarithm `log e`. -/
  | log (e : ArithExpr ι)
  /-- The square root `√e`. -/
  | sqrt (e : ArithExpr ι)
  /-- The power `e ^ k`. -/
  | pow (e : ArithExpr ι) (k : ℕ)

namespace ArithExpr

open IntervalArith

variable {ι : Type*}

/-- The difference `e₁ - e₂ = e₁ + (-e₂)`. -/
def sub (e₁ e₂ : ArithExpr ι) : ArithExpr ι := add e₁ (neg e₂)

/-- The quotient `e₁ / e₂ = e₁ * e₂⁻¹`. -/
def div (e₁ e₂ : ArithExpr ι) : ArithExpr ι := mul e₁ (inv e₂)

/-- The notation `e₁ + e₂` for `ArithExpr.add`. -/
instance : Add (ArithExpr ι) := ⟨add⟩
/-- The notation `-e` for `ArithExpr.neg`. -/
instance : Neg (ArithExpr ι) := ⟨neg⟩
/-- The notation `e₁ - e₂` for `ArithExpr.sub`. -/
instance : Sub (ArithExpr ι) := ⟨sub⟩
/-- The notation `e₁ * e₂` for `ArithExpr.mul`. -/
instance : Mul (ArithExpr ι) := ⟨mul⟩
/-- The notation `e⁻¹` for `ArithExpr.inv`. -/
instance : Inv (ArithExpr ι) := ⟨inv⟩
/-- The notation `e₁ / e₂` for `ArithExpr.div`. -/
instance : Div (ArithExpr ι) := ⟨div⟩
/-- The notation `e ^ k` for `ArithExpr.pow`. -/
instance : Pow (ArithExpr ι) ℕ := ⟨pow⟩
/-- Numerals `(n : ArithExpr ι)` are constants. -/
instance {n : ℕ} : OfNat (ArithExpr ι) n := ⟨const n⟩

/-- `e₁ + e₂` is `ArithExpr.add e₁ e₂`. -/
@[simp] protected theorem add_eq (e₁ e₂ : ArithExpr ι) : e₁ + e₂ = add e₁ e₂ := rfl
/-- `-e` is `ArithExpr.neg e`. -/
@[simp] protected theorem neg_eq (e : ArithExpr ι) : -e = neg e := rfl
/-- `e₁ - e₂` is `ArithExpr.sub e₁ e₂`. -/
@[simp] protected theorem sub_eq (e₁ e₂ : ArithExpr ι) : e₁ - e₂ = sub e₁ e₂ := rfl
/-- `e₁ * e₂` is `ArithExpr.mul e₁ e₂`. -/
@[simp] protected theorem mul_eq (e₁ e₂ : ArithExpr ι) : e₁ * e₂ = mul e₁ e₂ := rfl
/-- `e⁻¹` is `ArithExpr.inv e`. -/
@[simp] protected theorem inv_eq (e : ArithExpr ι) : e⁻¹ = inv e := rfl
/-- `e₁ / e₂` is `ArithExpr.div e₁ e₂`. -/
@[simp] protected theorem div_eq (e₁ e₂ : ArithExpr ι) : e₁ / e₂ = div e₁ e₂ := rfl
/-- `e ^ k` is `ArithExpr.pow e k`. -/
@[simp] protected theorem pow_eq (e : ArithExpr ι) (k : ℕ) : e ^ k = pow e k := rfl
/-- A numeral is a constant. -/
protected theorem ofNat_eq (n : ℕ) : (OfNat.ofNat n : ArithExpr ι) = const n := rfl

/-- The **real value** of an expression at `x : ι → ℝ`. The operations are Mathlib's total
functions (`0⁻¹ = 0`, `Real.log` and `Real.sqrt` on all of `ℝ`); `ArithExpr.IsDefinedAt` is the
domain condition. -/
noncomputable def eval (x : ι → ℝ) : ArithExpr ι → ℝ
  | const c => c
  | var i => x i
  | add e₁ e₂ => e₁.eval x + e₂.eval x
  | neg e => -e.eval x
  | mul e₁ e₂ => e₁.eval x * e₂.eval x
  | inv e => (e.eval x)⁻¹
  | exp e => Real.exp (e.eval x)
  | log e => Real.log (e.eval x)
  | sqrt e => √(e.eval x)
  | pow e k => e.eval x ^ k

/-- The **domain condition**: every inverse is applied to a nonzero number, every logarithm to a
positive one, and every square root to a nonnegative one. -/
def IsDefinedAt (x : ι → ℝ) : ArithExpr ι → Prop
  | const _ => True
  | var _ => True
  | add e₁ e₂ => e₁.IsDefinedAt x ∧ e₂.IsDefinedAt x
  | neg e => e.IsDefinedAt x
  | mul e₁ e₂ => e₁.IsDefinedAt x ∧ e₂.IsDefinedAt x
  | inv e => e.IsDefinedAt x ∧ e.eval x ≠ 0
  | exp e => e.IsDefinedAt x
  | log e => e.IsDefinedAt x ∧ 0 < e.eval x
  | sqrt e => e.IsDefinedAt x ∧ 0 ≤ e.eval x
  | pow e _ => e.IsDefinedAt x

open scoped Classical in
/-- The **natural interval extension** of an expression, evaluated on the interval vector `X`:
every operation is replaced by its interval version. It is undefined (`none`) if an inverse is
applied to an interval containing `0`, a logarithm to an interval with a nonpositive point, or
a square root to an interval with a negative point. -/
noncomputable def intervalEval (X : ι → NonemptyInterval ℝ) :
    ArithExpr ι → Option (NonemptyInterval ℝ)
  | const c => some (NonemptyInterval.pure c)
  | var i => some (X i)
  | add e₁ e₂ => (e₁.intervalEval X).bind fun F₁ ↦ (e₂.intervalEval X).map (F₁ + ·)
  | neg e => (e.intervalEval X).map (-·)
  | mul e₁ e₂ => (e₁.intervalEval X).bind fun F₁ ↦ (e₂.intervalEval X).map (IntervalArith.mul F₁)
  | inv e => (e.intervalEval X).bind fun F ↦
      if h : (0 : ℝ) ∈ F then none else some (IntervalArith.inv F h)
  | exp e => (e.intervalEval X).map IntervalArith.exp
  | log e => (e.intervalEval X).bind fun F ↦
      if h : 0 < F.fst then some (IntervalArith.log F h) else none
  | sqrt e => (e.intervalEval X).bind fun F ↦
      if 0 ≤ F.fst then some (IntervalArith.sqrt F) else none
  | pow e k => (e.intervalEval X).map (IntervalArith.pow · k)

variable {X X' : ι → NonemptyInterval ℝ} {F F' G : NonemptyInterval ℝ} {e e₁ e₂ : ArithExpr ι}
  {x : ι → ℝ} {c : ℝ} {i : ι} {k : ℕ}

/-- The natural interval extension of a constant `c` is `[c, c]`. -/
@[simp] theorem intervalEval_const : (const c).intervalEval X = some (.pure c) := rfl

/-- The natural interval extension of the variable `x i` is `X i`. -/
@[simp] theorem intervalEval_var : (var i).intervalEval X = some (X i) := rfl

/-- The natural interval extension of a sum is the sum of the extensions. -/
theorem intervalEval_add_eq_some : (add e₁ e₂).intervalEval X = some G ↔
    ∃ F₁ F₂, e₁.intervalEval X = some F₁ ∧ e₂.intervalEval X = some F₂ ∧ F₁ + F₂ = G := by
  simp [intervalEval, Option.bind_eq_some_iff, Option.map_eq_some_iff]

/-- The natural interval extension of a negative is the negative of the extension. -/
theorem intervalEval_neg_eq_some : (neg e).intervalEval X = some G ↔
    ∃ F, e.intervalEval X = some F ∧ -F = G := by
  simp [intervalEval, Option.map_eq_some_iff]

/-- The natural interval extension of a product is the product of the extensions. -/
theorem intervalEval_mul_eq_some : (mul e₁ e₂).intervalEval X = some G ↔
    ∃ F₁ F₂, e₁.intervalEval X = some F₁ ∧ e₂.intervalEval X = some F₂ ∧
      IntervalArith.mul F₁ F₂ = G := by
  simp [intervalEval, Option.bind_eq_some_iff, Option.map_eq_some_iff]

/-- The natural interval extension of an inverse is defined iff the extension of the argument is
defined and does not contain `0`. -/
theorem intervalEval_inv_eq_some : (inv e).intervalEval X = some G ↔
    ∃ F h, e.intervalEval X = some F ∧ IntervalArith.inv F h = G := by
  simp only [intervalEval, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨F, hF, hG⟩
    split_ifs at hG with h
    exact ⟨F, h, hF, Option.some.inj hG⟩
  · rintro ⟨F, h, hF, rfl⟩
    exact ⟨F, hF, by simp [h]⟩

/-- The natural interval extension of `exp e`. -/
theorem intervalEval_exp_eq_some : (exp e).intervalEval X = some G ↔
    ∃ F, e.intervalEval X = some F ∧ IntervalArith.exp F = G := by
  simp [intervalEval, Option.map_eq_some_iff]

/-- The natural interval extension of a logarithm is defined iff the extension of the argument is
defined and positive. -/
theorem intervalEval_log_eq_some : (log e).intervalEval X = some G ↔
    ∃ F h, e.intervalEval X = some F ∧ IntervalArith.log F h = G := by
  simp only [intervalEval, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨F, hF, hG⟩
    split_ifs at hG with h
    exact ⟨F, h, hF, Option.some.inj hG⟩
  · rintro ⟨F, h, hF, rfl⟩
    exact ⟨F, hF, by simp [h]⟩

/-- The natural interval extension of a square root is defined iff the extension of the argument is
defined and nonnegative. -/
theorem intervalEval_sqrt_eq_some : (sqrt e).intervalEval X = some G ↔
    ∃ F, 0 ≤ F.fst ∧ e.intervalEval X = some F ∧ IntervalArith.sqrt F = G := by
  simp only [intervalEval, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨F, hF, hG⟩
    split_ifs at hG with h
    exact ⟨F, h, hF, Option.some.inj hG⟩
  · rintro ⟨F, h, hF, rfl⟩
    exact ⟨F, hF, by simp [h]⟩

/-- The natural interval extension of `e ^ k`. -/
theorem intervalEval_pow_eq_some : (pow e k).intervalEval X = some G ↔
    ∃ F, e.intervalEval X = some F ∧ IntervalArith.pow F k = G := by
  simp [intervalEval, Option.map_eq_some_iff]

/-- The **fundamental theorem of interval arithmetic** ([Neumaier, Theorem 1.4.1][Neumaier1990],
due to Moore; [Moore–Kearfott–Cloud, Theorem 5.1][MooreKearfottCloud2009]): if the natural
interval extension of `e` is defined on `X`, then it contains the value of `e` at every point of
the box `X`. -/
theorem eval_mem_of_intervalEval_eq_some (h : e.intervalEval X = some F) (hx : x ∈ box X) :
    e.eval x ∈ F := by
  induction e generalizing F with
  | const c =>
    cases h
    exact NonemptyInterval.mem_pure_self c
  | var i =>
    cases h
    exact mem_box.1 hx i
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨F₁, F₂, h₁, h₂, rfl⟩ := intervalEval_add_eq_some.1 h
    exact add_mem_add (ih₁ h₁) (ih₂ h₂)
  | neg e ih =>
    obtain ⟨F, h₁, rfl⟩ := intervalEval_neg_eq_some.1 h
    exact NonemptyInterval.neg_mem_neg _ _ (ih h₁)
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨F₁, F₂, h₁, h₂, rfl⟩ := intervalEval_mul_eq_some.1 h
    exact mul_mem_mul (ih₁ h₁) (ih₂ h₂)
  | inv e ih =>
    obtain ⟨F, h₀, h₁, rfl⟩ := intervalEval_inv_eq_some.1 h
    exact inv_mem_inv h₀ (ih h₁)
  | exp e ih =>
    obtain ⟨F, h₁, rfl⟩ := intervalEval_exp_eq_some.1 h
    exact exp_mem_exp (ih h₁)
  | log e ih =>
    obtain ⟨F, h₀, h₁, rfl⟩ := intervalEval_log_eq_some.1 h
    exact log_mem_log h₀ (ih h₁)
  | sqrt e ih =>
    obtain ⟨F, -, h₁, rfl⟩ := intervalEval_sqrt_eq_some.1 h
    exact sqrt_mem_sqrt (ih h₁)
  | pow e k ih =>
    obtain ⟨F, h₁, rfl⟩ := intervalEval_pow_eq_some.1 h
    exact pow_mem_pow (ih h₁) k

/-- The **fundamental theorem of interval arithmetic**, range form: the range of `e` over the
box `X` lies in the natural interval extension, whenever the latter is defined. -/
theorem image_eval_subset (h : e.intervalEval X = some F) :
    (fun x ↦ e.eval x) '' box X ⊆ F := by
  rintro _ ⟨x, hx, rfl⟩
  exact eval_mem_of_intervalEval_eq_some h hx

/-- If the natural interval extension is defined on `X`, then `e` is defined at every point of
`X`: no inverse of `0`, no logarithm of a nonpositive number and no square root of a negative
number occurs. -/
theorem isDefinedAt_of_intervalEval_eq_some (h : e.intervalEval X = some F) (hx : x ∈ box X) :
    e.IsDefinedAt x := by
  induction e generalizing F with
  | const c => trivial
  | var i => trivial
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨F₁, F₂, h₁, h₂, -⟩ := intervalEval_add_eq_some.1 h
    exact ⟨ih₁ h₁, ih₂ h₂⟩
  | neg e ih =>
    obtain ⟨F, h₁, -⟩ := intervalEval_neg_eq_some.1 h
    exact ih h₁
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨F₁, F₂, h₁, h₂, -⟩ := intervalEval_mul_eq_some.1 h
    exact ⟨ih₁ h₁, ih₂ h₂⟩
  | inv e ih =>
    obtain ⟨F, h₀, h₁, -⟩ := intervalEval_inv_eq_some.1 h
    refine ⟨ih h₁, fun h0 ↦ h₀ ?_⟩
    rw [← h0]
    exact eval_mem_of_intervalEval_eq_some h₁ hx
  | exp e ih =>
    obtain ⟨F, h₁, -⟩ := intervalEval_exp_eq_some.1 h
    exact ih h₁
  | log e ih =>
    obtain ⟨F, h₀, h₁, -⟩ := intervalEval_log_eq_some.1 h
    exact ⟨ih h₁, h₀.trans_le (eval_mem_of_intervalEval_eq_some h₁ hx).1⟩
  | sqrt e ih =>
    obtain ⟨F, h₀, h₁, -⟩ := intervalEval_sqrt_eq_some.1 h
    exact ⟨ih h₁, h₀.trans (eval_mem_of_intervalEval_eq_some h₁ hx).1⟩
  | pow e k ih =>
    obtain ⟨F, h₁, -⟩ := intervalEval_pow_eq_some.1 h
    exact ih h₁

/-- The **dependency problem**: the natural interval extension of `x i - x i` on `X` is
`X i - X i`, of twice the length of `X i`, although the expression is `0` everywhere. For
`X i = [0, 1]` it is `[-1, 1]`. Each occurrence of a variable is treated as an independent
variable. -/
theorem intervalEval_sub_var_self (X : ι → NonemptyInterval ℝ) (i : ι) :
    ((var i).sub (var i)).intervalEval X = some (X i - X i) ∧
      (X i - X i).length = 2 * (X i).length ∧ ∀ x, ((var i).sub (var i)).eval x = 0 := by
  refine ⟨intervalEval_add_eq_some.2 ⟨X i, -X i, rfl, rfl, (sub_eq_add_neg _ _).symm⟩, ?_,
    fun x ↦ add_neg_cancel (x i)⟩
  rw [NonemptyInterval.length_sub]
  ring

/-! ### Outward rounding -/

/-- `IsRoundedEval X e G`: `G` is a result of evaluating `e` on `X` in interval arithmetic with
**outward rounding**. Every operation may return any interval that contains the exact interval
result of the operation on the computed arguments, and inputs and constants may be enclosed in
larger intervals. This models interval arithmetic with floating-point or dyadic endpoints and
directed rounding abstractly. -/
inductive IsRoundedEval (X : ι → NonemptyInterval ℝ) : ArithExpr ι → NonemptyInterval ℝ → Prop
  /-- A constant is enclosed in any interval containing it. -/
  | const {c : ℝ} {G : NonemptyInterval ℝ} : c ∈ G → IsRoundedEval X (ArithExpr.const c) G
  /-- A variable is enclosed in any interval containing its input interval. -/
  | var {i : ι} {G : NonemptyInterval ℝ} : X i ≤ G → IsRoundedEval X (ArithExpr.var i) G
  /-- Rounded addition. -/
  | add {e₁ e₂ : ArithExpr ι} {F₁ F₂ G : NonemptyInterval ℝ} : IsRoundedEval X e₁ F₁ →
      IsRoundedEval X e₂ F₂ → F₁ + F₂ ≤ G → IsRoundedEval X (ArithExpr.add e₁ e₂) G
  /-- Rounded negation. -/
  | neg {e : ArithExpr ι} {F G : NonemptyInterval ℝ} : IsRoundedEval X e F → -F ≤ G →
      IsRoundedEval X (ArithExpr.neg e) G
  /-- Rounded multiplication. -/
  | mul {e₁ e₂ : ArithExpr ι} {F₁ F₂ G : NonemptyInterval ℝ} : IsRoundedEval X e₁ F₁ →
      IsRoundedEval X e₂ F₂ → IntervalArith.mul F₁ F₂ ≤ G → IsRoundedEval X (ArithExpr.mul e₁ e₂) G
  /-- Rounded inverse, of an interval not containing `0`. -/
  | inv {e : ArithExpr ι} {F G : NonemptyInterval ℝ} (h : (0 : ℝ) ∉ F) : IsRoundedEval X e F →
      IntervalArith.inv F h ≤ G → IsRoundedEval X (ArithExpr.inv e) G
  /-- Rounded exponential. -/
  | exp {e : ArithExpr ι} {F G : NonemptyInterval ℝ} : IsRoundedEval X e F →
      IntervalArith.exp F ≤ G → IsRoundedEval X (ArithExpr.exp e) G
  /-- Rounded logarithm, of an interval of positive numbers. -/
  | log {e : ArithExpr ι} {F G : NonemptyInterval ℝ} (h : 0 < F.fst) : IsRoundedEval X e F →
      IntervalArith.log F h ≤ G → IsRoundedEval X (ArithExpr.log e) G
  /-- Rounded square root, of an interval of nonnegative numbers. -/
  | sqrt {e : ArithExpr ι} {F G : NonemptyInterval ℝ} : 0 ≤ F.fst → IsRoundedEval X e F →
      IntervalArith.sqrt F ≤ G → IsRoundedEval X (ArithExpr.sqrt e) G
  /-- Rounded power. -/
  | pow {e : ArithExpr ι} {F G : NonemptyInterval ℝ} {k : ℕ} : IsRoundedEval X e F →
      IntervalArith.pow F k ≤ G → IsRoundedEval X (ArithExpr.pow e k) G

/-- The exact natural interval extension is a rounded evaluation (with no rounding). -/
theorem isRoundedEval_of_intervalEval_eq_some (h : e.intervalEval X = some F) :
    IsRoundedEval X e F := by
  induction e generalizing F with
  | const c =>
    cases h
    exact .const (NonemptyInterval.mem_pure_self c)
  | var i =>
    cases h
    exact .var le_rfl
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨F₁, F₂, h₁, h₂, rfl⟩ := intervalEval_add_eq_some.1 h
    exact .add (ih₁ h₁) (ih₂ h₂) le_rfl
  | neg e ih =>
    obtain ⟨F, h₁, rfl⟩ := intervalEval_neg_eq_some.1 h
    exact .neg (ih h₁) le_rfl
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨F₁, F₂, h₁, h₂, rfl⟩ := intervalEval_mul_eq_some.1 h
    exact .mul (ih₁ h₁) (ih₂ h₂) le_rfl
  | inv e ih =>
    obtain ⟨F, h₀, h₁, rfl⟩ := intervalEval_inv_eq_some.1 h
    exact .inv h₀ (ih h₁) le_rfl
  | exp e ih =>
    obtain ⟨F, h₁, rfl⟩ := intervalEval_exp_eq_some.1 h
    exact .exp (ih h₁) le_rfl
  | log e ih =>
    obtain ⟨F, h₀, h₁, rfl⟩ := intervalEval_log_eq_some.1 h
    exact .log h₀ (ih h₁) le_rfl
  | sqrt e ih =>
    obtain ⟨F, h₀, h₁, rfl⟩ := intervalEval_sqrt_eq_some.1 h
    exact .sqrt h₀ (ih h₁) le_rfl
  | pow e k ih =>
    obtain ⟨F, h₁, rfl⟩ := intervalEval_pow_eq_some.1 h
    exact .pow (ih h₁) le_rfl

/-- **Outward rounding is safe**: every interval containing a rounded result is a rounded
result. -/
theorem IsRoundedEval.mono (h : IsRoundedEval X e G) {G' : NonemptyInterval ℝ} (hG : G ≤ G') :
    IsRoundedEval X e G' := by
  cases h with
  | const hc => exact .const (IntervalArith.mem_of_le_of_mem hG hc)
  | var h => exact .var (h.trans hG)
  | add h₁ h₂ h => exact .add h₁ h₂ (h.trans hG)
  | neg h₁ h => exact .neg h₁ (h.trans hG)
  | mul h₁ h₂ h => exact .mul h₁ h₂ (h.trans hG)
  | inv h₀ h₁ h => exact .inv h₀ h₁ (h.trans hG)
  | exp h₁ h => exact .exp h₁ (h.trans hG)
  | log h₀ h₁ h => exact .log h₀ h₁ (h.trans hG)
  | sqrt h₀ h₁ h => exact .sqrt h₀ h₁ (h.trans hG)
  | pow h₁ h => exact .pow h₁ (h.trans hG)

/-- A rounded evaluation contains the exact natural interval extension, which is therefore
defined: the domain conditions checked on the rounded arguments hold for the exact ones. -/
theorem IsRoundedEval.exists_intervalEval_le (h : IsRoundedEval X e G) :
    ∃ F, e.intervalEval X = some F ∧ F ≤ G := by
  induction h with
  | const hc => exact ⟨_, rfl, le_of_forall_mem fun y hy ↦ (NonemptyInterval.mem_pure.1 hy) ▸ hc⟩
  | var h => exact ⟨_, rfl, h⟩
  | add _ _ h ih₁ ih₂ =>
    obtain ⟨F₁, h₁, hle₁⟩ := ih₁
    obtain ⟨F₂, h₂, hle₂⟩ := ih₂
    exact ⟨_, intervalEval_add_eq_some.2 ⟨F₁, F₂, h₁, h₂, rfl⟩, (add_mono hle₁ hle₂).trans h⟩
  | neg _ h ih =>
    obtain ⟨F, h₁, hle⟩ := ih
    exact ⟨_, intervalEval_neg_eq_some.2 ⟨F, h₁, rfl⟩, (neg_mono hle).trans h⟩
  | mul _ _ h ih₁ ih₂ =>
    obtain ⟨F₁, h₁, hle₁⟩ := ih₁
    obtain ⟨F₂, h₂, hle₂⟩ := ih₂
    exact ⟨_, intervalEval_mul_eq_some.2 ⟨F₁, F₂, h₁, h₂, rfl⟩, (mul_mono hle₁ hle₂).trans h⟩
  | inv h₀ _ h ih =>
    obtain ⟨F, h₁, hle⟩ := ih
    have h₀' : (0 : ℝ) ∉ F := fun h0 ↦ h₀ (IntervalArith.mem_of_le_of_mem hle h0)
    exact ⟨_, intervalEval_inv_eq_some.2 ⟨F, h₀', h₁, rfl⟩, (inv_mono h₀' h₀ hle).trans h⟩
  | exp _ h ih =>
    obtain ⟨F, h₁, hle⟩ := ih
    exact ⟨_, intervalEval_exp_eq_some.2 ⟨F, h₁, rfl⟩, (exp_mono hle).trans h⟩
  | log h₀ _ h ih =>
    obtain ⟨F, h₁, hle⟩ := ih
    have h₀' : 0 < F.fst := h₀.trans_le hle.1
    exact ⟨_, intervalEval_log_eq_some.2 ⟨F, h₀', h₁, rfl⟩, (log_mono h₀' h₀ hle).trans h⟩
  | sqrt h₀ _ h ih =>
    obtain ⟨F, h₁, hle⟩ := ih
    exact ⟨_, intervalEval_sqrt_eq_some.2 ⟨F, h₀.trans hle.1, h₁, rfl⟩, (sqrt_mono hle).trans h⟩
  | pow _ h ih =>
    obtain ⟨F, h₁, hle⟩ := ih
    exact ⟨_, intervalEval_pow_eq_some.2 ⟨F, h₁, rfl⟩, (pow_mono hle _).trans h⟩

/-- The **fundamental theorem of interval arithmetic with outward rounding**: a rounded
evaluation of `e` on `X` contains the value of `e` at every point of the box `X`. -/
theorem IsRoundedEval.eval_mem (h : IsRoundedEval X e G) (hx : x ∈ box X) : e.eval x ∈ G := by
  obtain ⟨F, hF, hle⟩ := h.exists_intervalEval_le
  exact IntervalArith.mem_of_le_of_mem hle (eval_mem_of_intervalEval_eq_some hF hx)

/-- The **rounded results** of `e` on `X` are exactly the intervals that contain the natural
interval extension: `G` is a rounded result iff the natural extension is defined and `≤ G`. -/
theorem isRoundedEval_iff : IsRoundedEval X e G ↔ ∃ F, e.intervalEval X = some F ∧ F ≤ G :=
  ⟨IsRoundedEval.exists_intervalEval_le, fun ⟨_, hF, hle⟩ ↦
    (isRoundedEval_of_intervalEval_eq_some hF).mono hle⟩

/-- A rounded evaluation on a box `X'` is a rounded evaluation on every smaller box `X ≤ X'`. -/
theorem IsRoundedEval.of_box_le (hX : X ≤ X') (h : IsRoundedEval X' e G) :
    IsRoundedEval X e G := by
  induction h with
  | const hc => exact .const hc
  | var h => exact .var ((hX _).trans h)
  | add _ _ h ih₁ ih₂ => exact .add ih₁ ih₂ h
  | neg _ h ih => exact .neg ih h
  | mul _ _ h ih₁ ih₂ => exact .mul ih₁ ih₂ h
  | inv h₀ _ h ih => exact .inv h₀ ih h
  | exp _ h ih => exact .exp ih h
  | log h₀ _ h ih => exact .log h₀ ih h
  | sqrt h₀ _ h ih => exact .sqrt h₀ ih h
  | pow _ h ih => exact .pow ih h

/-- **Inclusion isotonicity** of the natural interval extension
([Neumaier, Theorem 1.4.1][Neumaier1990], due to Moore): if it is defined on `X'` and `X ≤ X'`
(that is, `X i ⊆ X' i` for all `i`), then it is defined on `X`, with a smaller value. -/
theorem intervalEval_mono (hX : X ≤ X') (h : e.intervalEval X' = some F') :
    ∃ F, e.intervalEval X = some F ∧ F ≤ F' :=
  ((isRoundedEval_of_intervalEval_eq_some h).of_box_le hX).exists_intervalEval_le

/-! ### Moore's single-use theorem -/

/-- The set of variables that occur in `e`. -/
def vars : ArithExpr ι → Set ι
  | const _ => ∅
  | var i => {i}
  | add e₁ e₂ => e₁.vars ∪ e₂.vars
  | neg e => e.vars
  | mul e₁ e₂ => e₁.vars ∪ e₂.vars
  | inv e => e.vars
  | exp e => e.vars
  | log e => e.vars
  | sqrt e => e.vars
  | pow e _ => e.vars

/-- `e` is **single use**: every variable occurs at most once in `e`. -/
def IsSingleUse : ArithExpr ι → Prop
  | const _ => True
  | var _ => True
  | add e₁ e₂ => e₁.IsSingleUse ∧ e₂.IsSingleUse ∧ Disjoint e₁.vars e₂.vars
  | neg e => e.IsSingleUse
  | mul e₁ e₂ => e₁.IsSingleUse ∧ e₂.IsSingleUse ∧ Disjoint e₁.vars e₂.vars
  | inv e => e.IsSingleUse
  | exp e => e.IsSingleUse
  | log e => e.IsSingleUse
  | sqrt e => e.IsSingleUse
  | pow e _ => e.IsSingleUse

/-- The value of `e` depends only on the variables that occur in `e`. -/
theorem eval_congr {y : ι → ℝ} (h : ∀ i ∈ e.vars, x i = y i) : e.eval x = e.eval y := by
  induction e with
  | const c => rfl
  | var i => exact h i rfl
  | add e₁ e₂ ih₁ ih₂ =>
    exact congr_arg₂ (· + ·) (ih₁ fun i hi ↦ h i (Or.inl hi)) (ih₂ fun i hi ↦ h i (Or.inr hi))
  | neg e ih => exact congr_arg (-·) (ih h)
  | mul e₁ e₂ ih₁ ih₂ =>
    exact congr_arg₂ (· * ·) (ih₁ fun i hi ↦ h i (Or.inl hi)) (ih₂ fun i hi ↦ h i (Or.inr hi))
  | inv e ih => exact congr_arg (·⁻¹) (ih h)
  | exp e ih => exact congr_arg Real.exp (ih h)
  | log e ih => exact congr_arg Real.log (ih h)
  | sqrt e ih => exact congr_arg Real.sqrt (ih h)
  | pow e k ih => exact congr_arg (· ^ k) (ih h)

/-- For expressions without common variables, the pairs of values on a box are all pairs of
values: a binary operation of their ranges is the range of the operation. -/
theorem image2_image_eval (hd : Disjoint e₁.vars e₂.vars) (op : ℝ → ℝ → ℝ) :
    image2 op ((fun x ↦ e₁.eval x) '' box X) ((fun x ↦ e₂.eval x) '' box X) =
      (fun x ↦ op (e₁.eval x) (e₂.eval x)) '' box X := by
  classical
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨fun i ↦ if i ∈ e₁.vars then x i else y i,
      mem_box.2 fun i ↦ ?_, ?_⟩
    · split_ifs
      exacts [mem_box.1 hx i, mem_box.1 hy i]
    · simp only
      rw [eval_congr (e := e₁) (y := x) fun i hi ↦ by simp [hi],
        eval_congr (e := e₂) (y := y) fun i hi ↦ by simp [hd.notMem_of_mem_right hi]]
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_image2_of_mem (mem_image_of_mem _ hx) (mem_image_of_mem _ hx)

/-- **Moore's single-use theorem** ([Neumaier, Theorem 1.4.3][Neumaier1990] and
[Neumaier, Corollary 1.4.4][Neumaier1990]): if every variable occurs at most once in `e`, then the
natural interval extension of `e` on `X` (if defined) is exactly the range of `e` on the box `X`;
there is no overestimation. -/
theorem coe_intervalEval_of_isSingleUse (hs : e.IsSingleUse) (h : e.intervalEval X = some F) :
    (F : Set ℝ) = (fun x ↦ e.eval x) '' box X := by
  induction e generalizing F with
  | const c =>
    cases h
    rw [NonemptyInterval.coe_pure]
    exact ((box_nonempty X).image_const c).symm
  | var i =>
    cases h
    refine Subset.antisymm (fun t ht ↦ ?_) (image_subset_iff.2 fun x hx ↦ mem_box.1 hx i)
    classical
    refine ⟨Function.update (fun j ↦ (X j).fst) i t, mem_box.2 fun j ↦ ?_, by simp [eval]⟩
    rcases eq_or_ne j i with rfl | hj
    · simpa using ht
    · simpa [hj] using fst_mem (X j)
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨F₁, F₂, h₁, h₂, rfl⟩ := intervalEval_add_eq_some.1 h
    rw [coe_add, ih₁ hs.1 h₁, ih₂ hs.2.1 h₂, ← image2_add, image2_image_eval hs.2.2]
    rfl
  | neg e ih =>
    obtain ⟨F, h₁, rfl⟩ := intervalEval_neg_eq_some.1 h
    rw [coe_neg, ih hs h₁, ← image_neg_eq_neg, image_image]
    rfl
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨F₁, F₂, h₁, h₂, rfl⟩ := intervalEval_mul_eq_some.1 h
    rw [coe_mul, ih₁ hs.1 h₁, ih₂ hs.2.1 h₂, image2_image_eval hs.2.2]
    rfl
  | inv e ih =>
    obtain ⟨F, h₀, h₁, rfl⟩ := intervalEval_inv_eq_some.1 h
    rw [coe_inv, ih hs h₁, image_image]
    rfl
  | exp e ih =>
    obtain ⟨F, h₁, rfl⟩ := intervalEval_exp_eq_some.1 h
    rw [coe_exp, ih hs h₁, image_image]
    rfl
  | log e ih =>
    obtain ⟨F, h₀, h₁, rfl⟩ := intervalEval_log_eq_some.1 h
    rw [coe_log, ih hs h₁, image_image]
    rfl
  | sqrt e ih =>
    obtain ⟨F, h₀, h₁, rfl⟩ := intervalEval_sqrt_eq_some.1 h
    rw [coe_sqrt, ih hs h₁, image_image]
    rfl
  | pow e k ih =>
    obtain ⟨F, h₁, rfl⟩ := intervalEval_pow_eq_some.1 h
    rw [coe_pow, ih hs h₁, image_image]
    rfl


/-! ### Linear convergence of the natural interval extension -/

/-- `e.SqrtArgPos X₀`: every square root in `e` is applied to a subexpression whose natural
interval extension on `X₀` has a positive lower endpoint. The square root is Lipschitz away from
`0` only, and the natural extension of `√x` on `[0, h]` has length `√h`, not `O(h)`
(`ArithExpr.not_exists_length_intervalEval_sqrt_var_le`). This is the analogue for `√` of
Neumaier's condition "`f` is Lipschitz at `x°`" [Neumaier, Section 2.1][Neumaier1990]; only the
linear rate needs it, convergence of the natural extension holds without it
(`ArithExpr.exists_length_intervalEval_le_modulus`). -/
def SqrtArgPos (X₀ : ι → NonemptyInterval ℝ) : ArithExpr ι → Prop
  | const _ => True
  | var _ => True
  | add e₁ e₂ => e₁.SqrtArgPos X₀ ∧ e₂.SqrtArgPos X₀
  | neg e => e.SqrtArgPos X₀
  | mul e₁ e₂ => e₁.SqrtArgPos X₀ ∧ e₂.SqrtArgPos X₀
  | inv e => e.SqrtArgPos X₀
  | exp e => e.SqrtArgPos X₀
  | log e => e.SqrtArgPos X₀
  | sqrt e => e.SqrtArgPos X₀ ∧ ∀ F, e.intervalEval X₀ = some F → 0 < F.fst
  | pow e _ => e.SqrtArgPos X₀

/-- If the natural interval extension is defined on `X₀` and `X ≤ X₀`, then its value on `X`
lies in its value on `X₀`. -/
theorem le_of_intervalEval_eq_some {X₀ : ι → NonemptyInterval ℝ} {F₀ : NonemptyInterval ℝ}
    (hX : X ≤ X₀) (h₀ : e.intervalEval X₀ = some F₀) (h : e.intervalEval X = some F) : F ≤ F₀ := by
  obtain ⟨F', hF', hle⟩ := intervalEval_mono hX h₀
  rwa [Option.some.inj (h.symm.trans hF')]

/-- **Linear convergence of the natural interval extension**
([Neumaier, Theorem 2.1.1][Neumaier1990] and [Neumaier, Corollary 2.1.2][Neumaier1990];
[Moore–Kearfott–Cloud, Lemma 6.1][MooreKearfottCloud2009] for rational expressions): if the
natural interval extension of `e` is defined on `X₀` and every square root in `e` has an
argument bounded away from `0` on `X₀`, then it is Lipschitz in the width on the subboxes of
`X₀`: `length (e(X)) ≤ C · width X` for all `X ≤ X₀`. The overestimation of the range is
therefore `O(width X)`. Neumaier states this for expressions "Lipschitz at `X₀`", the same
condition for the elementary functions here; the hypothesis on square roots cannot be dropped
(`ArithExpr.not_exists_length_intervalEval_sqrt_var_le`), but convergence without a rate holds
without it (`ArithExpr.exists_length_intervalEval_le_modulus`). -/
theorem exists_length_intervalEval_le [Fintype ι] {X₀ : ι → NonemptyInterval ℝ}
    {F₀ : NonemptyInterval ℝ} (h₀ : e.intervalEval X₀ = some F₀) (hs : e.SqrtArgPos X₀) :
    ∃ C, 0 ≤ C ∧ ∀ X, X ≤ X₀ → ∀ F, e.intervalEval X = some F → F.length ≤ C * width X := by
  induction e generalizing F₀ with
  | const c =>
    refine ⟨0, le_rfl, fun X _ F h ↦ ?_⟩
    cases h
    simp
  | var i =>
    refine ⟨1, zero_le_one, fun X _ F h ↦ ?_⟩
    cases h
    simpa using length_le_width X i
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨F₁₀, F₂₀, h₁₀, h₂₀, -⟩ := intervalEval_add_eq_some.1 h₀
    obtain ⟨C₁, hC₁, hb₁⟩ := ih₁ h₁₀ hs.1
    obtain ⟨C₂, hC₂, hb₂⟩ := ih₂ h₂₀ hs.2
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, F₂, h₁, h₂, rfl⟩ := intervalEval_add_eq_some.1 h
    rw [NonemptyInterval.length_add, add_mul]
    exact add_le_add (hb₁ X hX F₁ h₁) (hb₂ X hX F₂ h₂)
  | neg e ih =>
    obtain ⟨F₁₀, h₁₀, -⟩ := intervalEval_neg_eq_some.1 h₀
    obtain ⟨C, hC, hb⟩ := ih h₁₀ hs
    refine ⟨C, hC, fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, h₁, rfl⟩ := intervalEval_neg_eq_some.1 h
    rw [NonemptyInterval.length_neg]
    exact hb X hX F₁ h₁
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨F₁₀, F₂₀, h₁₀, h₂₀, -⟩ := intervalEval_mul_eq_some.1 h₀
    obtain ⟨C₁, hC₁, hb₁⟩ := ih₁ h₁₀ hs.1
    obtain ⟨C₂, hC₂, hb₂⟩ := ih₂ h₂₀ hs.2
    have hm₁ := mag_nonneg F₁₀
    have hm₂ := mag_nonneg F₂₀
    refine ⟨mag F₁₀ * C₂ + mag F₂₀ * C₁, by positivity, fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, F₂, h₁, h₂, rfl⟩ := intervalEval_mul_eq_some.1 h
    have k₁ : mag F₁ * F₂.length ≤ mag F₁₀ * (C₂ * width X) :=
      mul_le_mul (mag_mono (le_of_intervalEval_eq_some hX h₁₀ h₁)) (hb₂ X hX F₂ h₂)
        F₂.length_nonneg (mag_nonneg _)
    have k₂ : mag F₂ * F₁.length ≤ mag F₂₀ * (C₁ * width X) :=
      mul_le_mul (mag_mono (le_of_intervalEval_eq_some hX h₂₀ h₂)) (hb₁ X hX F₁ h₁)
        F₁.length_nonneg (mag_nonneg _)
    refine (length_mul_le F₁ F₂).trans ?_
    linarith
  | inv e ih =>
    obtain ⟨F₁₀, h0, h₁₀, -⟩ := intervalEval_inv_eq_some.1 h₀
    obtain ⟨C, hC, hb⟩ := ih h₁₀ hs
    have hm := mig_pos h0
    refine ⟨C / mig F₁₀ ^ 2, by positivity, fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, h0', h₁, rfl⟩ := intervalEval_inv_eq_some.1 h
    have hle := le_of_intervalEval_eq_some hX h₁₀ h₁
    refine (length_inv_le h0').trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg hC (width_nonneg X)) (hb X hX F₁ h₁) (by positivity)
      (pow_le_pow_left₀ hm.le (mig_anti hle) 2)
  | exp e ih =>
    obtain ⟨F₁₀, h₁₀, -⟩ := intervalEval_exp_eq_some.1 h₀
    obtain ⟨C, hC, hb⟩ := ih h₁₀ hs
    refine ⟨Real.exp F₁₀.snd * C, by positivity, fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, h₁, rfl⟩ := intervalEval_exp_eq_some.1 h
    have hle := le_of_intervalEval_eq_some hX h₁₀ h₁
    refine (length_exp_le F₁).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.2 hle.2) (hb X hX F₁ h₁) F₁.length_nonneg
      (Real.exp_pos _).le
  | log e ih =>
    obtain ⟨F₁₀, h0, h₁₀, -⟩ := intervalEval_log_eq_some.1 h₀
    obtain ⟨C, hC, hb⟩ := ih h₁₀ hs
    refine ⟨C / F₁₀.fst, by positivity, fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, h0', h₁, rfl⟩ := intervalEval_log_eq_some.1 h
    have hle := le_of_intervalEval_eq_some hX h₁₀ h₁
    refine (length_log_le h0').trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg hC (width_nonneg X)) (hb X hX F₁ h₁) h0 hle.1
  | sqrt e ih =>
    obtain ⟨F₁₀, -, h₁₀, -⟩ := intervalEval_sqrt_eq_some.1 h₀
    obtain ⟨C, hC, hb⟩ := ih h₁₀ hs.1
    have h0 := hs.2 F₁₀ h₁₀
    have hr := Real.sqrt_pos.2 h0
    refine ⟨C / √F₁₀.fst, by positivity, fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, -, h₁, rfl⟩ := intervalEval_sqrt_eq_some.1 h
    have hle := le_of_intervalEval_eq_some hX h₁₀ h₁
    refine (length_sqrt_le (h0.trans_le hle.1)).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg hC (width_nonneg X)) (hb X hX F₁ h₁) hr
      (Real.sqrt_le_sqrt hle.1)
  | pow e k ih =>
    obtain ⟨F₁₀, h₁₀, -⟩ := intervalEval_pow_eq_some.1 h₀
    obtain ⟨C, hC, hb⟩ := ih h₁₀ hs
    refine ⟨k * mag F₁₀ ^ (k - 1) * C, by have := mag_nonneg F₁₀; positivity,
      fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, h₁, rfl⟩ := intervalEval_pow_eq_some.1 h
    have hle := le_of_intervalEval_eq_some hX h₁₀ h₁
    refine (length_pow_le F₁ k).trans ?_
    rw [mul_assoc _ C]
    have hm : (k : ℝ) * mag F₁ ^ (k - 1) ≤ k * mag F₁₀ ^ (k - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mag_nonneg _) (mag_mono hle) _) k.cast_nonneg
    exact mul_le_mul hm (hb X hX F₁ h₁) F₁.length_nonneg
      (by have := mag_nonneg F₁₀; positivity)

/-- An expression whose natural interval extension is Lipschitz in the width on the subboxes of
`X₀` (`ArithExpr.exists_length_intervalEval_le`) is Lipschitz on the box `X₀`, in the sup norm.
For `x, y ∈ X₀`, both values lie in the natural extension on the smallest box containing `x` and
`y`, whose width is `‖x - y‖`. -/
theorem exists_lipschitzOnWith_eval [Fintype ι] {X₀ : ι → NonemptyInterval ℝ}
    {F₀ : NonemptyInterval ℝ} (h₀ : e.intervalEval X₀ = some F₀) (hs : e.SqrtArgPos X₀) :
    ∃ K : NNReal, LipschitzOnWith K (fun x ↦ e.eval x) (box X₀) := by
  obtain ⟨C, hC, hb⟩ := exists_length_intervalEval_le h₀ hs
  refine ⟨Real.toNNReal C, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hX := ofCorners_le hx hy
  obtain ⟨F, hF, -⟩ := intervalEval_mono hX h₀
  rw [Real.coe_toNNReal C hC, Real.dist_eq, dist_eq_norm, ← width_ofCorners]
  exact (abs_sub_le_length (eval_mem_of_intervalEval_eq_some hF (left_mem_box_ofCorners x y))
    (eval_mem_of_intervalEval_eq_some hF (right_mem_box_ofCorners x y))).trans
    (hb _ hX F hF)

/-- **Convergence of the natural interval extension**, without a rate and without
`ArithExpr.SqrtArgPos`: if the natural interval extension of `e` is defined on `X₀`, its length on
the subboxes `X` of `X₀` is at most `ω (width X)` for a function `ω` with `ω t → 0` as `t → 0`.
Square roots contribute `√(ω t)` (`IntervalArith.length_sqrt_le_sqrt_length`); the other
operations are Lipschitz on the bounded range, and the arguments of inverses and logarithms stay
away from `0` by inclusion isotonicity. -/
theorem exists_length_intervalEval_le_modulus [Fintype ι] {X₀ : ι → NonemptyInterval ℝ}
    {F₀ : NonemptyInterval ℝ} (h₀ : e.intervalEval X₀ = some F₀) :
    ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ X, X ≤ X₀ → ∀ F, e.intervalEval X = some F → F.length ≤ ω (width X) := by
  induction e generalizing F₀ with
  | const c =>
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun X _ F h ↦ ?_⟩
    cases h
    simp
  | var i =>
    refine ⟨id, tendsto_id, fun X _ F h ↦ ?_⟩
    cases h
    exact length_le_width X i
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨F₁₀, F₂₀, h₁₀, h₂₀, -⟩ := intervalEval_add_eq_some.1 h₀
    obtain ⟨ω₁, hω₁, hb₁⟩ := ih₁ h₁₀
    obtain ⟨ω₂, hω₂, hb₂⟩ := ih₂ h₂₀
    refine ⟨fun t ↦ ω₁ t + ω₂ t, by simpa using hω₁.add hω₂, fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, F₂, h₁, h₂, rfl⟩ := intervalEval_add_eq_some.1 h
    rw [NonemptyInterval.length_add]
    exact add_le_add (hb₁ X hX F₁ h₁) (hb₂ X hX F₂ h₂)
  | neg e ih =>
    obtain ⟨F₁₀, h₁₀, -⟩ := intervalEval_neg_eq_some.1 h₀
    obtain ⟨ω, hω, hb⟩ := ih h₁₀
    refine ⟨ω, hω, fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, h₁, rfl⟩ := intervalEval_neg_eq_some.1 h
    rw [NonemptyInterval.length_neg]
    exact hb X hX F₁ h₁
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨F₁₀, F₂₀, h₁₀, h₂₀, -⟩ := intervalEval_mul_eq_some.1 h₀
    obtain ⟨ω₁, hω₁, hb₁⟩ := ih₁ h₁₀
    obtain ⟨ω₂, hω₂, hb₂⟩ := ih₂ h₂₀
    refine ⟨fun t ↦ mag F₁₀ * ω₂ t + mag F₂₀ * ω₁ t,
      by simpa using (hω₂.const_mul (mag F₁₀)).add (hω₁.const_mul (mag F₂₀)), fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, F₂, h₁, h₂, rfl⟩ := intervalEval_mul_eq_some.1 h
    have k₁ : mag F₁ * F₂.length ≤ mag F₁₀ * ω₂ (width X) :=
      mul_le_mul (mag_mono (le_of_intervalEval_eq_some hX h₁₀ h₁)) (hb₂ X hX F₂ h₂)
        F₂.length_nonneg (mag_nonneg _)
    have k₂ : mag F₂ * F₁.length ≤ mag F₂₀ * ω₁ (width X) :=
      mul_le_mul (mag_mono (le_of_intervalEval_eq_some hX h₂₀ h₂)) (hb₁ X hX F₁ h₁)
        F₁.length_nonneg (mag_nonneg _)
    exact (length_mul_le F₁ F₂).trans (add_le_add k₁ k₂)
  | inv e ih =>
    obtain ⟨F₁₀, h0, h₁₀, -⟩ := intervalEval_inv_eq_some.1 h₀
    obtain ⟨ω, hω, hb⟩ := ih h₁₀
    have hm := mig_pos h0
    refine ⟨fun t ↦ ω t / mig F₁₀ ^ 2, by simpa using hω.div_const (mig F₁₀ ^ 2),
      fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, h0', h₁, rfl⟩ := intervalEval_inv_eq_some.1 h
    have hle := le_of_intervalEval_eq_some hX h₁₀ h₁
    have hb₁ := hb X hX F₁ h₁
    exact (length_inv_le h0').trans (div_le_div₀ (F₁.length_nonneg.trans hb₁) hb₁ (by positivity)
      (pow_le_pow_left₀ hm.le (mig_anti hle) 2))
  | exp e ih =>
    obtain ⟨F₁₀, h₁₀, -⟩ := intervalEval_exp_eq_some.1 h₀
    obtain ⟨ω, hω, hb⟩ := ih h₁₀
    refine ⟨fun t ↦ Real.exp F₁₀.snd * ω t, by simpa using hω.const_mul (Real.exp F₁₀.snd),
      fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, h₁, rfl⟩ := intervalEval_exp_eq_some.1 h
    have hle := le_of_intervalEval_eq_some hX h₁₀ h₁
    exact (length_exp_le F₁).trans (mul_le_mul (Real.exp_le_exp.2 hle.2) (hb X hX F₁ h₁)
      F₁.length_nonneg (Real.exp_pos _).le)
  | log e ih =>
    obtain ⟨F₁₀, h0, h₁₀, -⟩ := intervalEval_log_eq_some.1 h₀
    obtain ⟨ω, hω, hb⟩ := ih h₁₀
    refine ⟨fun t ↦ ω t / F₁₀.fst, by simpa using hω.div_const F₁₀.fst, fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, h0', h₁, rfl⟩ := intervalEval_log_eq_some.1 h
    have hle := le_of_intervalEval_eq_some hX h₁₀ h₁
    have hb₁ := hb X hX F₁ h₁
    exact (length_log_le h0').trans (div_le_div₀ (F₁.length_nonneg.trans hb₁) hb₁ h0 hle.1)
  | sqrt e ih =>
    obtain ⟨F₁₀, -, h₁₀, -⟩ := intervalEval_sqrt_eq_some.1 h₀
    obtain ⟨ω, hω, hb⟩ := ih h₁₀
    have hω' := (Real.continuous_sqrt.tendsto 0).comp hω
    rw [Real.sqrt_zero] at hω'
    refine ⟨fun t ↦ √(ω t), hω', fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, -, h₁, rfl⟩ := intervalEval_sqrt_eq_some.1 h
    exact (length_sqrt_le_sqrt_length F₁).trans (Real.sqrt_le_sqrt (hb X hX F₁ h₁))
  | pow e k ih =>
    obtain ⟨F₁₀, h₁₀, -⟩ := intervalEval_pow_eq_some.1 h₀
    obtain ⟨ω, hω, hb⟩ := ih h₁₀
    refine ⟨fun t ↦ k * mag F₁₀ ^ (k - 1) * ω t,
      by simpa using hω.const_mul (k * mag F₁₀ ^ (k - 1)), fun X hX F h ↦ ?_⟩
    obtain ⟨F₁, h₁, rfl⟩ := intervalEval_pow_eq_some.1 h
    have hle := le_of_intervalEval_eq_some hX h₁₀ h₁
    have hm : (k : ℝ) * mag F₁ ^ (k - 1) ≤ k * mag F₁₀ ^ (k - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mag_nonneg _) (mag_mono hle) _) k.cast_nonneg
    exact (length_pow_le F₁ k).trans (mul_le_mul hm (hb X hX F₁ h₁) F₁.length_nonneg
      (by have := mag_nonneg F₁₀; positivity))

/-- A **modulus of continuity** of `e` on the box `X₀` from its natural interval extension: if the
latter is defined on `X₀`, then `|e x - e y| ≤ ω ‖x - y‖` on `X₀` (sup norm) for a function `ω`
with `ω t → 0` as `t → 0`, so `e` is uniformly continuous on `X₀`. -/
theorem exists_abs_eval_sub_le [Fintype ι] {X₀ : ι → NonemptyInterval ℝ}
    {F₀ : NonemptyInterval ℝ} (h₀ : e.intervalEval X₀ = some F₀) :
    ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ x ∈ box X₀, ∀ y ∈ box X₀, |e.eval x - e.eval y| ≤ ω ‖x - y‖ := by
  obtain ⟨ω, hω, hb⟩ := exists_length_intervalEval_le_modulus h₀
  refine ⟨ω, hω, fun x hx y hy ↦ ?_⟩
  have hX := ofCorners_le hx hy
  obtain ⟨F, hF, -⟩ := intervalEval_mono hX h₀
  rw [← width_ofCorners]
  exact (abs_sub_le_length (eval_mem_of_intervalEval_eq_some hF (left_mem_box_ofCorners x y))
    (eval_mem_of_intervalEval_eq_some hF (right_mem_box_ofCorners x y))).trans (hb _ hX F hF)

/-- An expression whose natural interval extension is defined on the box `X₀` is continuous on
`X₀` (`ArithExpr.exists_abs_eval_sub_le`). -/
theorem continuousOn_eval [Fintype ι] {X₀ : ι → NonemptyInterval ℝ} {F₀ : NonemptyInterval ℝ}
    (h₀ : e.intervalEval X₀ = some F₀) : ContinuousOn (fun x ↦ e.eval x) (box X₀) := by
  obtain ⟨ω, hω, hb⟩ := exists_abs_eval_sub_le h₀
  intro x hx
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (g := fun y ↦ ω ‖y - x‖)
    (Eventually.of_forall fun _ ↦ dist_nonneg) (eventually_nhdsWithin_of_forall fun y hy ↦ ?_) ?_)
  · rw [Real.dist_eq]
    exact hb y hy x hx
  · exact hω.comp (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_id.mono_left nhdsWithin_le_nhds))

/-- **`ArithExpr.SqrtArgPos` cannot be dropped from linear convergence**: for `√x` on
`X₀ = [0, 1]` there is no `C` with `length (e(X)) ≤ C · width X` for all `X ≤ X₀`, since the
natural extension on `[0, h]` is `[0, √h]`. Convergence without a rate still holds
(`ArithExpr.exists_length_intervalEval_le_modulus`). -/
theorem not_exists_length_intervalEval_sqrt_var_le :
    ¬ ∃ C : ℝ, ∀ X ≤ (fun _ : Unit ↦ (⟨(0, 1), zero_le_one⟩ : NonemptyInterval ℝ)), ∀ F,
      (sqrt (var ())).intervalEval X = some F → F.length ≤ C * width X := by
  rintro ⟨C, hC⟩
  set c := max C 0 + 1
  have hc : 0 < c := by positivity
  set h := 1 / c ^ 2 with hh_def
  have hh : 0 < h := by positivity
  have hh1 : h ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [le_max_right C 0]
  set X : Unit → NonemptyInterval ℝ := fun _ ↦ ⟨(0, h), hh.le⟩
  have hX : X ≤ fun _ ↦ ⟨(0, 1), zero_le_one⟩ := fun _ ↦ ⟨le_rfl, hh1⟩
  have hw : width X ≤ h := width_le hh.le fun _ ↦ by simp [X, NonemptyInterval.length]
  have hlen := hC X hX _ (intervalEval_sqrt_eq_some.2 ⟨X (), le_rfl, rfl, rfl⟩)
  have hsq : √h = 1 / c := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), hh_def]
    field_simp
  have e1 : (IntervalArith.sqrt (X ())).length = 1 / c := by
    simp [IntervalArith.sqrt, NonemptyInterval.length, X, hsq]
  rw [e1] at hlen
  have h2 : C * width X ≤ max C 0 * h :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (width_nonneg X)).trans
      (mul_le_mul_of_nonneg_left hw (le_max_right C 0))
  have h3 : max C 0 * h < 1 / c := by
    have : c * h = 1 / c := by
      rw [hh_def]
      field_simp
    nlinarith
  linarith


end ArithExpr

/-! ### The mean value form -/

namespace IntervalArith

section MeanValueForm

variable {ι : Type*}

/-- The **inclusion property** of interval sums over a finite set. -/
theorem sum_mem_sum {s : Finset ι} {a : ι → ℝ} {F : ι → NonemptyInterval ℝ}
    (h : ∀ i ∈ s, a i ∈ F i) : ∑ i ∈ s, a i ∈ ∑ i ∈ s, F i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact NonemptyInterval.zero_mem_zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact add_mem_add (h j (Finset.mem_insert_self j s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The lower endpoint of a sum of intervals is the sum of the lower endpoints. -/
theorem fst_sum (s : Finset ι) (F : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, F i).fst = ∑ i ∈ s, (F i).fst :=
  map_sum (⟨⟨fun F : NonemptyInterval ℝ ↦ F.fst, rfl⟩, fun _ _ ↦ rfl⟩ :
    NonemptyInterval ℝ →+ ℝ) F s

/-- The upper endpoint of a sum of intervals is the sum of the upper endpoints. -/
theorem snd_sum (s : Finset ι) (F : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, F i).snd = ∑ i ∈ s, (F i).snd :=
  map_sum (⟨⟨fun F : NonemptyInterval ℝ ↦ F.snd, rfl⟩, fun _ _ ↦ rfl⟩ :
    NonemptyInterval ℝ →+ ℝ) F s

/-- A point of a finite sum of intervals is a sum of points of the summands: interval addition is
exact. -/
theorem exists_eq_sum_of_mem_sum [DecidableEq ι] {s : Finset ι}
    {F : ι → NonemptyInterval ℝ} {y : ℝ} (h : y ∈ ∑ j ∈ s, F j) :
    ∃ f : ι → ℝ, (∀ j ∈ s, f j ∈ F j) ∧ ∑ j ∈ s, f j = y := by
  induction s using Finset.induction_on generalizing y with
  | empty =>
    rw [Finset.sum_empty, show (0 : NonemptyInterval ℝ) = .pure 0 from rfl,
      NonemptyInterval.mem_pure] at h
    exact ⟨0, by simp, by simp [h]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← SetLike.mem_coe, coe_add] at h
    obtain ⟨x, hx, y', hy', rfl⟩ := Set.mem_add.1 h
    obtain ⟨f, hf, hfs⟩ := ih hy'
    have hne : ∀ j ∈ s, j ≠ a := fun j hj hja ↦ ha (hja ▸ hj)
    refine ⟨Function.update f a x, fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]
        exact hx
      · rw [Function.update_of_ne (hne j hj)]
        exact hf j hj
    · rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl fun j hj ↦
        Function.update_of_ne (hne j hj) x f, hfs]

/-- Finite sums of intervals are inclusion isotone. -/
theorem sum_mono {s : Finset ι} {F G : ι → NonemptyInterval ℝ}
    (h : ∀ k ∈ s, F k ≤ G k) : ∑ k ∈ s, F k ≤ ∑ k ∈ s, G k := by
  rw [NonemptyInterval.le_def, fst_sum, fst_sum, snd_sum, snd_sum]
  exact ⟨Finset.sum_le_sum fun k hk ↦ (NonemptyInterval.le_def.1 (h k hk)).1,
    Finset.sum_le_sum fun k hk ↦ (NonemptyInterval.le_def.1 (h k hk)).2⟩

/-- `|∑ Fₖ| ≤ ∑ |Fₖ|`. -/
theorem mag_sum_le [DecidableEq ι] (s : Finset ι) (F : ι → NonemptyInterval ℝ) :
    mag (∑ k ∈ s, F k) ≤ ∑ k ∈ s, mag (F k) := by
  refine mag_le_of_forall fun z hz ↦ ?_
  obtain ⟨f, hf, rfl⟩ := exists_eq_sum_of_mem_sum hz
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ abs_le_mag (hf k hk))

variable [Fintype ι]

/-- A linear functional on `ι → ℝ` is the sum of the coordinates weighted by its values on the
standard basis (the partial derivatives, for a derivative). -/
theorem apply_eq_sum [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ)) (v : ι → ℝ) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [map_sum, map_smul]

/-- The **mean value form** `f(c) + ∑ i, G i · (X i - c i)` on the interval vector `X` with
center `c`, for the value `fc = f c` and intervals `G i` that enclose the partial derivatives of
`f` on `X`. -/
noncomputable def meanValueForm (fc : ℝ) (G X : ι → NonemptyInterval ℝ) (c : ι → ℝ) :
    NonemptyInterval ℝ :=
  NonemptyInterval.pure fc + ∑ i, mul (G i) (X i - NonemptyInterval.pure (c i))

variable [DecidableEq ι] {f : (ι → ℝ) → ℝ} {f' : (ι → ℝ) → StrongDual ℝ (ι → ℝ)}
  {G X : ι → NonemptyInterval ℝ} {c : ι → ℝ}

/-- The **mean value theorem in interval form**: the difference of two values of `f` on a box is
the sum of the coordinate differences weighted by partial derivatives at a point of the box. -/
theorem exists_sub_eq_sum (hf : ∀ x ∈ box X, HasFDerivWithinAt f (f' x) (box X) x) {x y : ι → ℝ}
    (hx : x ∈ box X) (hy : y ∈ box X) :
    ∃ z ∈ box X, f y - f x = ∑ i, (y i - x i) * f' z (Pi.single i 1) := by
  obtain ⟨z, hz, h⟩ := domain_mvt hf (convex_Icc _ _) hx hy
  exact ⟨z, (convex_Icc _ _).segment_subset hx hy hz, by rw [h, apply_eq_sum]; rfl⟩

/-- The **mean value form encloses the range** ([Neumaier, Theorem 2.3.3][Neumaier1990], with
`s = G` and `z = c`): if `f` is differentiable on the box `X`, the intervals `G i` enclose the
partial derivatives of `f` on `X`, and the center `c` lies in `X`, then
`f x ∈ f(c) + ∑ i, G i · (X i - c i)` for all `x ∈ X`. -/
theorem mem_meanValueForm (hf : ∀ x ∈ box X, HasFDerivWithinAt f (f' x) (box X) x)
    (hG : ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G i) (hc : c ∈ box X) {x : ι → ℝ}
    (hx : x ∈ box X) : f x ∈ meanValueForm (f c) G X c := by
  obtain ⟨z, hz, h⟩ := exists_sub_eq_sum hf hc hx
  rw [show f x = f c + ∑ i, f' z (Pi.single i 1) * (x i - c i) by
    rw [← sub_eq_iff_eq_add', h]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
  refine add_mem_add (NonemptyInterval.mem_pure_self _) (sum_mem_sum fun i _ ↦ ?_)
  exact mul_mem_mul (hG z hz i) (NonemptyInterval.sub_mem_sub _ _ (mem_box.1 hx i)
    (NonemptyInterval.mem_pure_self _))

/-- The mean value form with an **enclosure `Fc` of `f c`** instead of the exact value, as computed
in rounded arithmetic: `f x ∈ Fc + ∑ i, G i · (X i - c i)` for all `x ∈ X`. -/
theorem mem_add_sum_of_mem (hf : ∀ x ∈ box X, HasFDerivWithinAt f (f' x) (box X) x)
    (hG : ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G i) (hc : c ∈ box X)
    {Fc : NonemptyInterval ℝ} (hFc : f c ∈ Fc) {x : ι → ℝ} (hx : x ∈ box X) :
    f x ∈ Fc + ∑ i, mul (G i) (X i - NonemptyInterval.pure (c i)) :=
  IntervalArith.mem_of_le_of_mem (add_mono (le_of_forall_mem fun _ hy ↦
    (NonemptyInterval.mem_pure.1 hy) ▸ hFc) le_rfl) (mem_meanValueForm hf hG hc hx)

/-- The **a posteriori bound of the mean value form**, lower endpoint
([Neumaier, Theorem 2.3.3][Neumaier1990], (7)): under the hypotheses of
`IntervalArith.mem_meanValueForm`, some value of `f` on `X` lies within
`∑ i, length (G i) · |X i - c i|` of the lower endpoint. With `c` the midpoint, this is
Neumaier's bound `2 rad(G) rad(X)` of [Neumaier, Corollary 2.3.4(i)][Neumaier1990]. -/
theorem exists_le_fst_meanValueForm_add_sum
    (hf : ∀ x ∈ box X, HasFDerivWithinAt f (f' x) (box X) x)
    (hG : ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G i) (hc : c ∈ box X) :
    ∃ y ∈ box X, f y ≤ (meanValueForm (f c) G X c).fst +
      ∑ i, (G i).length * mag (X i - NonemptyInterval.pure (c i)) := by
  have hex : ∀ i, ∃ γ s, γ ∈ G i ∧ s ∈ X i - NonemptyInterval.pure (c i) ∧
      γ * s = (mul (G i) (X i - NonemptyInterval.pure (c i))).fst := fun i ↦ by
    obtain ⟨γ, hγ, s, hs, h⟩ := exists_mul_eq_fst (G i) (X i - NonemptyInterval.pure (c i))
    exact ⟨γ, s, hγ, hs, h⟩
  choose γ s hγ hs heq using hex
  have hy : (fun i ↦ s i + c i) ∈ box X := mem_box.2 fun i ↦ mem_sub_pure_iff.1 (hs i)
  obtain ⟨z, hz, h⟩ := exists_sub_eq_sum hf hc hy
  refine ⟨_, hy, ?_⟩
  have hterm : ∀ i, s i * f' z (Pi.single i 1) ≤
      γ i * s i + (G i).length * mag (X i - NonemptyInterval.pure (c i)) := fun i ↦ by
    have h3 : s i * (f' z (Pi.single i 1) - γ i) ≤
        mag (X i - NonemptyInterval.pure (c i)) * (G i).length := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (abs_le_mag (hs i)) (abs_sub_le_length (hG z hz i) (hγ i)) (abs_nonneg _)
        (mag_nonneg _)
    nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_add_distrib] at hsum
  simp only [add_sub_cancel_right] at h
  rw [meanValueForm, NonemptyInterval.fst_add, fst_sum]
  simp only [← heq]
  simp only [NonemptyInterval.pure, Finset.sum_congr rfl fun i _ ↦ mul_comm (γ i) (s i)] at hsum ⊢
  linarith

/-- The **a posteriori bound of the mean value form**, upper endpoint
([Neumaier, Theorem 2.3.3][Neumaier1990]): some value of `f` on `X` lies within
`∑ i, length (G i) · |X i - c i|` of the upper endpoint. -/
theorem exists_snd_meanValueForm_sub_sum_le
    (hf : ∀ x ∈ box X, HasFDerivWithinAt f (f' x) (box X) x)
    (hG : ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G i) (hc : c ∈ box X) :
    ∃ y ∈ box X, (meanValueForm (f c) G X c).snd -
      ∑ i, (G i).length * mag (X i - NonemptyInterval.pure (c i)) ≤ f y := by
  have hex : ∀ i, ∃ γ s, γ ∈ G i ∧ s ∈ X i - NonemptyInterval.pure (c i) ∧
      γ * s = (mul (G i) (X i - NonemptyInterval.pure (c i))).snd := fun i ↦ by
    obtain ⟨γ, hγ, s, hs, h⟩ := exists_mul_eq_snd (G i) (X i - NonemptyInterval.pure (c i))
    exact ⟨γ, s, hγ, hs, h⟩
  choose γ s hγ hs heq using hex
  have hy : (fun i ↦ s i + c i) ∈ box X := mem_box.2 fun i ↦ mem_sub_pure_iff.1 (hs i)
  obtain ⟨z, hz, h⟩ := exists_sub_eq_sum hf hc hy
  refine ⟨_, hy, ?_⟩
  have hterm : ∀ i, γ i * s i - (G i).length * mag (X i - NonemptyInterval.pure (c i)) ≤
      s i * f' z (Pi.single i 1) := fun i ↦ by
    have h3 : s i * (γ i - f' z (Pi.single i 1)) ≤
        mag (X i - NonemptyInterval.pure (c i)) * (G i).length := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (abs_le_mag (hs i)) (abs_sub_le_length (hγ i) (hG z hz i)) (abs_nonneg _)
        (mag_nonneg _)
    nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_sub_distrib] at hsum
  simp only [add_sub_cancel_right] at h
  rw [meanValueForm, NonemptyInterval.snd_add, snd_sum]
  simp only [← heq]
  simp only [NonemptyInterval.pure, Finset.sum_congr rfl fun i _ ↦ mul_comm (γ i) (s i)] at hsum ⊢
  linarith

omit [DecidableEq ι] in
/-- `|X i - c i| ≤ width X` for a point `c` of the box `X`. -/
private theorem mag_sub_pure_le_width (hc : c ∈ box X) (i : ι) :
    mag (X i - NonemptyInterval.pure (c i)) ≤ width X := by
  refine max_le ?_ ?_ <;>
  · refine (abs_sub_le_length (X := X i) ?_ (mem_box.1 hc i)).trans (length_le_width X i)
    first | exact fst_mem _ | exact snd_mem _

omit [DecidableEq ι] in
/-- `∑ i, length (G i) · |X i - c i| ≤ n L (width X)²` if `length (G i) ≤ L · width X`. -/
private theorem sum_length_mul_mag_le (hc : c ∈ box X) {L : ℝ}
    (hGw : ∀ i, (G i).length ≤ L * width X) :
    ∑ i, (G i).length * mag (X i - NonemptyInterval.pure (c i)) ≤
      Fintype.card ι * L * width X ^ 2 := by
  have : ∀ i ∈ Finset.univ, (G i).length * mag (X i - NonemptyInterval.pure (c i)) ≤
      L * width X ^ 2 := fun i _ ↦ by
    rw [sq, ← mul_assoc]
    exact mul_le_mul (hGw i) (mag_sub_pure_le_width hc i) (mag_nonneg _)
      ((G i).length_nonneg.trans (hGw i))
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Quadratic approximation by the mean value form** ([Krawczyk–Nickel][KrawczykNickel1982],
[Neumaier, Corollary 2.3.4][Neumaier1990]): if the intervals `G i` enclose the partial derivatives
of `f` on `X` and have length at most `L · width X`, then the lower endpoint of the mean value form
is within `n L (width X)²` of a value of `f` on `X` (and below all of them, by
`IntervalArith.mem_meanValueForm`), `n` the dimension. -/
theorem exists_le_fst_meanValueForm (hf : ∀ x ∈ box X, HasFDerivWithinAt f (f' x) (box X) x)
    (hG : ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G i) (hc : c ∈ box X) {L : ℝ}
    (hGw : ∀ i, (G i).length ≤ L * width X) :
    ∃ y ∈ box X, f y ≤ (meanValueForm (f c) G X c).fst + Fintype.card ι * L * width X ^ 2 := by
  obtain ⟨y, hy, h⟩ := exists_le_fst_meanValueForm_add_sum hf hG hc
  exact ⟨y, hy, h.trans (add_le_add le_rfl (sum_length_mul_mag_le hc hGw))⟩

/-- **Quadratic approximation by the mean value form**, upper endpoint: under the hypotheses of
`IntervalArith.exists_le_fst_meanValueForm`, the upper endpoint is within `n L (width X)²` of a
value of `f` on `X`. -/
theorem exists_snd_meanValueForm_le (hf : ∀ x ∈ box X, HasFDerivWithinAt f (f' x) (box X) x)
    (hG : ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G i) (hc : c ∈ box X) {L : ℝ}
    (hGw : ∀ i, (G i).length ≤ L * width X) :
    ∃ y ∈ box X, (meanValueForm (f c) G X c).snd - Fintype.card ι * L * width X ^ 2 ≤ f y := by
  obtain ⟨y, hy, h⟩ := exists_snd_meanValueForm_sub_sum_le hf hG hc
  exact ⟨y, hy, (sub_le_sub_left (sum_length_mul_mag_le hc hGw) _).trans h⟩

/-- **Bounded variation from a derivative enclosure**: if the intervals `G i` enclose the
partial derivatives of `f` on `X`, then `|f y - f x| ≤ (∑ i, |G i|) · width X` on `X`. -/
theorem abs_sub_le_sum_mag_mul_width (hf : ∀ x ∈ box X, HasFDerivWithinAt f (f' x) (box X) x)
    (hG : ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G i) {x y : ι → ℝ} (hx : x ∈ box X)
    (hy : y ∈ box X) : |f y - f x| ≤ (∑ i, mag (G i)) * width X := by
  obtain ⟨z, hz, h⟩ := exists_sub_eq_sum hf hx hy
  rw [h, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_comm (mag (G i))]
  exact mul_le_mul ((abs_sub_le_length (mem_box.1 hy i) (mem_box.1 hx i)).trans
    (length_le_width X i)) (abs_le_mag (hG z hz i)) (abs_nonneg _) (width_nonneg X)

end MeanValueForm

/-! ### Points of interval operations -/

section Points

variable {ι : Type*}

/-- Interval multiplication is commutative. -/
protected theorem mul_comm (X Y : NonemptyInterval ℝ) : mul X Y = mul Y X :=
  SetLike.coe_injective <| by
    rw [coe_mul, coe_mul, Set.image2_swap]
    simp only [mul_comm]

/-- `|mag X| = mag X`. -/
theorem abs_mag (X : NonemptyInterval ℝ) : |mag X| = mag X := abs_of_nonneg (mag_nonneg X)

/-- The mignitude of an interval containing `0` is `0`. -/
theorem mig_eq_zero_of_zero_mem {X : NonemptyInterval ℝ} (h : (0 : ℝ) ∈ X) : mig X = 0 :=
  le_antisymm ((mig_le_abs h).trans_eq abs_zero) (mig_nonneg X)

/-- A thin interval lies in `X` iff its point does. -/
theorem pure_le_iff_mem {X : NonemptyInterval ℝ} {x : ℝ} : NonemptyInterval.pure x ≤ X ↔ x ∈ X := by
  rw [NonemptyInterval.le_def, NonemptyInterval.mem_def]
  rfl

/-- An interval all of whose points equal `c` lies in the thin interval `[c, c]`. -/
theorem le_pure_of_forall {X : NonemptyInterval ℝ} {c : ℝ} (h : ∀ y ∈ X, y = c) :
    X ≤ NonemptyInterval.pure c :=
  NonemptyInterval.le_def.2 ⟨(h _ (fst_mem X)).ge, (h _ (snd_mem X)).le⟩

/-- Every interval `X` lies in `P + (X - P)`. -/
theorem le_add_sub (X P : NonemptyInterval ℝ) : X ≤ P + (X - P) :=
  le_of_forall_mem fun x hx ↦ by
    have := add_mem_add (fst_mem P) (NonemptyInterval.sub_mem_sub _ _ hx (fst_mem P))
    rwa [add_sub_cancel] at this

/-- **Subtraction is exact**: a point of `X - Y` is a difference of points of `X` and `Y`. -/
theorem exists_eq_sub_of_mem_sub {X Y : NonemptyInterval ℝ} {y : ℝ} (h : y ∈ X - Y) :
    ∃ x ∈ X, ∃ z ∈ Y, y = x - z := by
  rw [NonemptyInterval.mem_def, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub] at h
  refine ⟨y + max Y.fst (X.fst - y), ⟨?_, ?_⟩, max Y.fst (X.fst - y), ⟨le_max_left _ _, ?_⟩,
    by ring⟩
  · linarith [le_max_right Y.fst (X.fst - y)]
  · rcases max_cases Y.fst (X.fst - y) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;>
      linarith [X.fst_le_snd]
  · exact max_le Y.fst_le_snd (by linarith)

/-- A point of a finite sum of interval products is a sum of products of points. -/
theorem exists_eq_sum_mul_of_mem [DecidableEq ι] {s : Finset ι} {F G : ι → NonemptyInterval ℝ}
    {y : ℝ} (h : y ∈ ∑ k ∈ s, mul (F k) (G k)) :
    ∃ f g : ι → ℝ, (∀ k, f k ∈ F k ∧ g k ∈ G k) ∧ y = ∑ k ∈ s, f k * g k := by
  obtain ⟨p, hp, rfl⟩ := exists_eq_sum_of_mem_sum h
  have : ∀ k, ∃ f ∈ F k, ∃ g ∈ G k, k ∈ s → f * g = p k := fun k ↦ by
    by_cases hk : k ∈ s
    · have := hp k hk
      rw [← SetLike.mem_coe, coe_mul] at this
      obtain ⟨f, hf, g, hg, hfg⟩ := this
      exact ⟨f, hf, g, hg, fun _ ↦ hfg⟩
    · exact ⟨_, fst_mem _, _, fst_mem _, fun h ↦ absurd h hk⟩
  choose f hf g hg hfg using this
  exact ⟨f, g, fun k ↦ ⟨hf k, hg k⟩, Finset.sum_congr rfl fun k hk ↦ (hfg k hk).symm⟩

/-- For `X ≤ 0`, the upper endpoint of `X Z` is `β inf Z` for some `β ∈ X`. -/
theorem exists_snd_mul_eq_of_snd_nonpos {X' Z' : NonemptyInterval ℝ} (hX : X'.snd ≤ 0) :
    ∃ β ∈ X', (mul X' Z').snd = β * Z'.fst := by
  have hs := snd_mem (mul X' Z')
  rw [← SetLike.mem_coe, coe_mul] at hs
  obtain ⟨β, hβ, ζ, hζ, he⟩ := hs
  refine ⟨β, hβ, le_antisymm ?_ (NonemptyInterval.mem_def.1 (mul_mem_mul hβ (fst_mem Z'))).2⟩
  rw [← he]
  exact mul_le_mul_of_nonpos_left (NonemptyInterval.mem_def.1 hζ).1
    ((NonemptyInterval.mem_def.1 hβ).2.trans hX)

/-- For `X ≤ 0`, the lower endpoint of `X Z` is `β sup Z` for some `β ∈ X`. -/
theorem exists_fst_mul_eq_of_snd_nonpos {X' Z' : NonemptyInterval ℝ} (hX : X'.snd ≤ 0) :
    ∃ β ∈ X', (mul X' Z').fst = β * Z'.snd := by
  have hs := fst_mem (mul X' Z')
  rw [← SetLike.mem_coe, coe_mul] at hs
  obtain ⟨β, hβ, ζ, hζ, he⟩ := hs
  refine ⟨β, hβ, le_antisymm (NonemptyInterval.mem_def.1 (mul_mem_mul hβ (snd_mem Z'))).1 ?_⟩
  rw [← he]
  exact mul_le_mul_of_nonpos_left (NonemptyInterval.mem_def.1 hζ).2
    ((NonemptyInterval.mem_def.1 hβ).2.trans hX)

/-- For `a > 0`, the lower endpoint of `R / a` is `inf R / α` for some `α ∈ a`. -/
theorem exists_fst_div_eq_of_pos {R a : NonemptyInterval ℝ} (ha : 0 < a.fst) :
    ∃ α ∈ a, (div R a).fst = R.fst / α := by
  have h0 : (0 : ℝ) ∉ a := fun h ↦ (NonemptyInterval.mem_def.1 h).1.not_gt ha
  obtain ⟨γ, hγ, α, hα, he⟩ := exists_eq_div_of_mem h0 (fst_mem (div R a))
  have hαpos : 0 < α := ha.trans_le (NonemptyInterval.mem_def.1 hα).1
  refine ⟨α, hα, le_antisymm (NonemptyInterval.mem_def.1 (div_mem_div h0 (fst_mem R) hα)).1 ?_⟩
  rw [he]
  exact (div_le_div_iff_of_pos_right hαpos).2 (NonemptyInterval.mem_def.1 hγ).1

/-- For `a > 0`, the upper endpoint of `R / a` is `sup R / α` for some `α ∈ a`. -/
theorem exists_snd_div_eq_of_pos {R a : NonemptyInterval ℝ} (ha : 0 < a.fst) :
    ∃ α ∈ a, (div R a).snd = R.snd / α := by
  have h0 : (0 : ℝ) ∉ a := fun h ↦ (NonemptyInterval.mem_def.1 h).1.not_gt ha
  obtain ⟨γ, hγ, α, hα, he⟩ := exists_eq_div_of_mem h0 (snd_mem (div R a))
  have hαpos : 0 < α := ha.trans_le (NonemptyInterval.mem_def.1 hα).1
  refine ⟨α, hα, le_antisymm ?_ (NonemptyInterval.mem_def.1 (div_mem_div h0 (snd_mem R) hα)).2⟩
  rw [he]
  exact (div_le_div_iff_of_pos_right hαpos).2 (NonemptyInterval.mem_def.1 hγ).2

end Points

/-! ### The interval hull of a bounded set of reals -/

section Hull

variable {S T : Set ℝ} {x : ℝ}

/-- A point of a nonempty interval, seen in `Interval ℝ`. -/
@[simp]
theorem mem_interval_coe {J : NonemptyInterval ℝ} : x ∈ (J : _root_.Interval ℝ) ↔ x ∈ J := by
  simp

/-- The empty interval has no points. -/
theorem notMem_interval_bot : x ∉ (⊥ : _root_.Interval ℝ) := by
  rw [← SetLike.mem_coe, Interval.coe_bot]
  exact Set.notMem_empty x

open Classical in
/-- The **interval hull** `□S` of a set of reals: the least closed interval containing `S`, as an
element of Mathlib's lattice `Interval ℝ` (`⊥` for the empty set). For an unbounded set the value
is `⊥` (a junk value; the hull is only used for subsets of an interval). -/
noncomputable def intervalHull (S : Set ℝ) : _root_.Interval ℝ :=
  if h : S.Nonempty ∧ BddBelow S ∧ BddAbove S then
    ↑(⟨(sInf S, sSup S), csInf_le_csSup h.1 h.2.1 h.2.2⟩ : NonemptyInterval ℝ)
  else ⊥

/-- A bounded set lies in its interval hull. -/
theorem subset_intervalHull (hb : BddBelow S) (ha : BddAbove S) :
    S ⊆ (intervalHull S : Set ℝ) := by
  intro x hx
  have h : S.Nonempty ∧ BddBelow S ∧ BddAbove S := ⟨⟨x, hx⟩, hb, ha⟩
  rw [intervalHull, dite_eq_left h, Interval.coe_coe, NonemptyInterval.coe_def]
  exact ⟨csInf_le hb hx, le_csSup ha hx⟩

/-- **The hull is the least interval containing the set**: for a bounded set `S` and an interval
`I`, `□S ⊆ I` iff `S ⊆ I`. -/
theorem intervalHull_le_iff (hb : BddBelow S) (ha : BddAbove S) {I : _root_.Interval ℝ} :
    intervalHull S ≤ I ↔ S ⊆ I := by
  refine ⟨fun h ↦ (subset_intervalHull hb ha).trans (Interval.coe_subset_coe.2 h), fun h ↦ ?_⟩
  by_cases hS : S.Nonempty
  · have h' : S.Nonempty ∧ BddBelow S ∧ BddAbove S := ⟨hS, hb, ha⟩
    rw [intervalHull, dite_eq_left h']
    induction I using Interval.recBotCoe with
    | bot =>
      obtain ⟨x, hx⟩ := hS
      exact absurd (h hx) notMem_interval_bot
    | coe J =>
      refine WithBot.coe_le_coe.2 (NonemptyInterval.le_def.2 ⟨?_, ?_⟩)
      · exact le_csInf hS fun x hx ↦ (h hx).1
      · exact csSup_le hS fun x hx ↦ (h hx).2
  · rw [intervalHull, dite_eq_right fun h' ↦ hS h'.1]
    exact bot_le

/-- The hull of a bounded set is empty iff the set is. -/
theorem intervalHull_eq_bot_iff (hb : BddBelow S) (ha : BddAbove S) :
    intervalHull S = ⊥ ↔ S = ∅ := by
  constructor
  · intro h
    have := subset_intervalHull hb ha
    rw [h, Interval.coe_bot] at this
    exact Set.subset_empty_iff.1 this
  · rintro rfl
    exact le_bot_iff.1 ((intervalHull_le_iff hb ha).2 (Set.empty_subset _))

/-- The hull is monotone on bounded sets. -/
theorem intervalHull_mono (hb : BddBelow T) (ha : BddAbove T) (h : S ⊆ T) :
    intervalHull S ≤ intervalHull T :=
  (intervalHull_le_iff (hb.mono h) (ha.mono h)).2 (h.trans (subset_intervalHull hb ha))

/-- The hull of an interval is the interval itself. -/
theorem intervalHull_coe (I : _root_.Interval ℝ) : intervalHull I = I := by
  induction I using Interval.recBotCoe with
  | bot =>
    have h := (intervalHull_le_iff (S := ((⊥ : _root_.Interval ℝ) : Set ℝ)) (I := ⊥)
      (by rw [Interval.coe_bot]; exact bddBelow_empty)
      (by rw [Interval.coe_bot]; exact bddAbove_empty)).2 subset_rfl
    exact le_bot_iff.1 h
  | coe J =>
    have hb : BddBelow (((J : _root_.Interval ℝ) : Set ℝ)) := by
      rw [Interval.coe_coe, NonemptyInterval.coe_def]; exact bddBelow_Icc
    have ha : BddAbove (((J : _root_.Interval ℝ) : Set ℝ)) := by
      rw [Interval.coe_coe, NonemptyInterval.coe_def]; exact bddAbove_Icc
    refine le_antisymm ((intervalHull_le_iff hb ha).2 subset_rfl) ?_
    exact Interval.coe_subset_coe.1 (subset_intervalHull hb ha)

/-- An element of `Interval ℝ` is `⊥` iff it has no points. -/
theorem interval_eq_bot_iff {I : _root_.Interval ℝ} : I = ⊥ ↔ (I : Set ℝ) = ∅ := by
  induction I using Interval.recBotCoe with
  | bot => simp [Interval.coe_bot]
  | coe J =>
    refine ⟨fun h ↦ absurd h WithBot.coe_ne_bot, fun h ↦ ?_⟩
    have : J.fst ∈ ((J : _root_.Interval ℝ) : Set ℝ) := by
      rw [SetLike.mem_coe, mem_interval_coe]; exact fst_mem J
    rw [h] at this
    exact absurd this (Set.notMem_empty _)

/-- A point of an element of `Interval ℝ` lies in a nonempty interval it equals. -/
theorem exists_eq_coe_of_mem {I : _root_.Interval ℝ} {t : ℝ} (h : t ∈ I) :
    ∃ Z : NonemptyInterval ℝ, I = Z ∧ t ∈ Z := by
  induction I using Interval.recBotCoe with
  | bot => exact absurd h notMem_interval_bot
  | coe J => exact ⟨J, rfl, mem_interval_coe.1 h⟩

/-- If an interval `I` contains a nonempty interval `V`, it is a nonempty interval. -/
theorem exists_eq_coe_of_coe_le {I : _root_.Interval ℝ} {V : NonemptyInterval ℝ}
    (h : (V : _root_.Interval ℝ) ≤ I) : ∃ V' : NonemptyInterval ℝ, I = V' ∧ V ≤ V' := by
  obtain ⟨V', hV', -⟩ := exists_eq_coe_of_mem ((Interval.coe_subset_coe.2 h)
    (by rw [SetLike.mem_coe, mem_interval_coe]; exact fst_mem V))
  rw [hV'] at h
  exact ⟨V', hV', WithBot.coe_le_coe.1 h⟩

end Hull

end IntervalArith

/-! ### Interval branch and bound -/

namespace BranchAndBound

open IntervalArith Box

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {a b : ι → ℝ}

/-- The interval vector of the box at the node `p` of the bisection tree of `Icc a b`. -/
noncomputable def intervalBox (a b : ι → ℝ) (p : List Bool) : ι → NonemptyInterval ℝ :=
  ofCorners (bisectionTree a b p).1 (bisectionTree a b p).2

/-- The center of the box at the node `p` of the bisection tree of `Icc a b`, the point at which
interval branch and bound evaluates the objective. -/
noncomputable def bisectionCenter (a b : ι → ℝ) (p : List Bool) : ι → ℝ :=
  midpoint ℝ (bisectionTree a b p).1 (bisectionTree a b p).2

/-- The box of `intervalBox a b p` is the box of the node `p` of the bisection tree. -/
theorem box_intervalBox (hab : a ≤ b) (p : List Bool) :
    box (intervalBox a b p) = bisectionSet a b p :=
  box_ofCorners (bisectionTree_fst_le_snd hab p)

/-- The boxes of the bisection tree lie in the root box. -/
theorem intervalBox_le (hab : a ≤ b) (p : List Bool) : intervalBox a b p ≤ ofCorners a b :=
  ofCorners_mono (bisectionTree_fst_le_snd hab p) (bisectionSet_subset hab p)

/-- The box of a child lies in the box of its parent. -/
theorem intervalBox_cons_le (hab : a ≤ b) (p : List Bool) (c : Bool) :
    intervalBox a b (c :: p) ≤ intervalBox a b p :=
  ofCorners_mono (bisectionTree_fst_le_snd hab _)
    ((isSubdivision_bisectionSet hab).subset_parent p c)

/-- The width of the box of a node is its diameter. -/
theorem width_intervalBox (hab : a ≤ b) (p : List Bool) :
    width (intervalBox a b p) = Metric.diam (bisectionSet a b p) := by
  rw [← diam_box, box_intervalBox hab]

/-- The center of the box of a node is a feasible point of the node. -/
theorem bisectionCenter_mem (hab : a ≤ b) (p : List Bool) :
    bisectionCenter a b p ∈ bisectionSet a b p ∩ Icc a b :=
  ⟨midpoint_mem_Icc (bisectionTree_fst_le_snd hab p),
    bisectionSet_subset hab p (midpoint_mem_Icc (bisectionTree_fst_le_snd hab p))⟩

section NaturalExtension

variable {e : ArithExpr ι} {F₀ : NonemptyInterval ℝ}

/-- The **interval lower bound** of the node `p` for the expression `e`: the lower endpoint of the
natural interval extension of `e` on the box of `p`, or `0` if it is undefined there (which does
not happen if it is defined on the root box, by `ArithExpr.intervalEval_mono`). -/
noncomputable def intervalBound (e : ArithExpr ι) (a b : ι → ℝ) (p : List Bool) : ℝ :=
  ((e.intervalEval (intervalBox a b p)).map fun F ↦ F.fst).getD 0

/-- The upper endpoint of the natural interval extension of `e` on the box of `p`, or `0`. -/
noncomputable def intervalUpperBound (e : ArithExpr ι) (a b : ι → ℝ) (p : List Bool) : ℝ :=
  ((e.intervalEval (intervalBox a b p)).map fun F ↦ F.snd).getD 0

/-- If the natural interval extension of `e` is defined on the root box, then it is defined on the
box of every node, and the interval bounds are its endpoints. -/
theorem exists_intervalEval_intervalBox (hab : a ≤ b)
    (h₀ : e.intervalEval (ofCorners a b) = some F₀) (p : List Bool) :
    ∃ F, e.intervalEval (intervalBox a b p) = some F ∧ F ≤ F₀ ∧
      intervalBound e a b p = F.fst ∧ intervalUpperBound e a b p = F.snd := by
  obtain ⟨F, hF, hle⟩ := ArithExpr.intervalEval_mono (intervalBox_le hab p) h₀
  exact ⟨F, hF, hle, by simp [intervalBound, hF], by simp [intervalUpperBound, hF]⟩

/-- The natural interval extension encloses the values of `e` on every box of the bisection
tree. -/
theorem eval_mem_Icc_intervalBound (hab : a ≤ b) (h₀ : e.intervalEval (ofCorners a b) = some F₀)
    (p : List Bool) {y : ι → ℝ} (hy : y ∈ bisectionSet a b p) :
    e.eval y ∈ Icc (intervalBound e a b p) (intervalUpperBound e a b p) := by
  obtain ⟨F, hF, -, hlo, hhi⟩ := exists_intervalEval_intervalBox hab h₀ p
  rw [hlo, hhi]
  exact ArithExpr.eval_mem_of_intervalEval_eq_some hF ((box_intervalBox hab p).symm ▸ hy)

/-- The interval bounds are lower bounds. -/
theorem isLowerBound_intervalBound (hab : a ≤ b)
    (h₀ : e.intervalEval (ofCorners a b) = some F₀) :
    IsLowerBound (Icc a b) (fun x ↦ e.eval x) (bisectionSet a b) (intervalBound e a b) :=
  fun p _ hy ↦ (eval_mem_Icc_intervalBound hab h₀ p hy.1).1

/-- The interval bounds do not decrease from a node to its children, by inclusion
isotonicity. -/
theorem intervalBound_le_cons (hab : a ≤ b) (h₀ : e.intervalEval (ofCorners a b) = some F₀)
    (p : List Bool) (c : Bool) : intervalBound e a b p ≤ intervalBound e a b (c :: p) := by
  obtain ⟨F, hF, -, hlo, -⟩ := exists_intervalEval_intervalBox hab h₀ p
  obtain ⟨F', hF', -, hlo', -⟩ := exists_intervalEval_intervalBox hab h₀ (c :: p)
  rw [hlo, hlo']
  exact (ArithExpr.le_of_intervalEval_eq_some (intervalBox_cons_le hab p c) hF hF').1

/-- **Consistency of the interval bounds**: by the convergence of the natural interval extension
(`ArithExpr.exists_length_intervalEval_le_modulus`), the gap between `e` and the interval bound on
a box is at most `ω d`, `d` its diameter, with `ω d → 0` as `d → 0`. No condition on square roots
is needed; with `ArithExpr.SqrtArgPos` the gap is `O(d)`
(`ArithExpr.exists_length_intervalEval_le`). -/
theorem isConsistent_intervalBound (hab : a ≤ b)
    (h₀ : e.intervalEval (ofCorners a b) = some F₀) :
    IsConsistent (Icc a b) (fun x ↦ e.eval x) (bisectionSet a b) (intervalBound e a b) := by
  obtain ⟨ω, hω, hb⟩ := ArithExpr.exists_length_intervalEval_le_modulus h₀
  refine (isLowerBound_and_isConsistent_of_mem_Icc (hi := intervalUpperBound e a b)
    (fun p y hy ↦ eval_mem_Icc_intervalBound hab h₀ p hy.1) hω fun p _ ↦ ?_).2
  obtain ⟨F, hF, -, hlo, hhi⟩ := exists_intervalEval_intervalBox hab h₀ p
  rw [hlo, hhi, ← width_intervalBox hab]
  exact hb _ (intervalBox_le hab p) F hF

/-- The node selected at step `k` of the **interval branch and bound method** (the
Moore–Skelboe algorithm) for `e` on `Icc a b`: best-first selection on the bisection tree with
the interval bounds `BranchAndBound.intervalBound`. -/
noncomputable def intervalNode (e : ArithExpr ι) (a b : ι → ℝ) (k : ℕ) : List Bool :=
  bestFirstNode (intervalBound e a b) k

/-- The point at which the interval branch and bound method evaluates `e` at step `k`: the
center of the selected box. -/
noncomputable def intervalPoint (e : ArithExpr ι) (a b : ι → ℝ) (k : ℕ) : ι → ℝ :=
  bisectionCenter a b (intervalNode e a b k)

/-- The interval branch and bound method is a branch and bound run. -/
theorem isRun_interval (hab : a ≤ b) :
    IsRun (Icc a b) (fun x ↦ e.eval x) (bisectionSet a b) (intervalBound e a b)
      (bestFirstPartition (intervalBound e a b)) (intervalNode e a b) (intervalPoint e a b) :=
  isRun_bestFirst (pt := bisectionCenter a b) (bisectionCenter_mem hab)

/-- The lower bounds of the interval branch and bound method increase. -/
theorem monotone_intervalBound_intervalNode (hab : a ≤ b)
    (h₀ : e.intervalEval (ofCorners a b) = some F₀) :
    Monotone fun k ↦ intervalBound e a b (intervalNode e a b k) :=
  (isRun_interval hab).monotone_bound fun p c _ ↦ intervalBound_le_cons hab h₀ p c

/-- **Convergence of interval branch and bound** (the Moore–Skelboe algorithm with bisection;
[Ratschek–Rokne][RatschekRokne1988]): if the natural interval extension of `e` is defined on
`Icc a b`, then `e` has a minimizer `z` on the box, and the interval lower bounds of the selected
boxes (which increase) and the incumbent values at the centers (which decrease) tend to `e z`. -/
theorem exists_isMinOn_and_tendsto_interval (hab : a ≤ b)
    (h₀ : e.intervalEval (ofCorners a b) = some F₀) :
    ∃ z ∈ Icc a b, IsMinOn (fun x ↦ e.eval x) (Icc a b) z ∧
      Tendsto (fun k ↦ intervalBound e a b (intervalNode e a b k)) atTop (𝓝 (e.eval z)) ∧
      Tendsto (incumbent (fun x ↦ e.eval x) (intervalPoint e a b)) atTop (𝓝 (e.eval z)) := by
  have hc := ArithExpr.continuousOn_eval h₀
  rw [box_ofCorners hab] at hc
  exact (isRun_interval hab).exists_isMinOn_and_tendsto (isSubdivision_bisectionSet hab)
    (isExhaustive_bisectionSet hab) (isLowerBound_intervalBound hab h₀)
    (isConsistent_intervalBound hab h₀) isCompact_Icc hc.lowerSemicontinuousOn

/-- **Finite termination of interval branch and bound**: for every `ε > 0`, the stopping test
`incumbent - bound ≤ ε` holds at some step `k`, and one of the centers evaluated up to step `k` is
`ε`-optimal. -/
theorem exists_incumbent_sub_intervalBound_le (hab : a ≤ b)
    (h₀ : e.intervalEval (ofCorners a b) = some F₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, incumbent (fun x ↦ e.eval x) (intervalPoint e a b) k -
        intervalBound e a b (intervalNode e a b k) ≤ ε ∧
      ∃ j ≤ k, ∀ y ∈ Icc a b, e.eval (intervalPoint e a b j) ≤ e.eval y + ε :=
  (isRun_interval hab).exists_incumbent_sub_bound_le (isSubdivision_bisectionSet hab)
    (isExhaustive_bisectionSet hab) (isLowerBound_intervalBound hab h₀)
    (isConsistent_intervalBound hab h₀) hε

end NaturalExtension

section MeanValueForm

variable {f : (ι → ℝ) → ℝ} {f' : (ι → ℝ) → StrongDual ℝ (ι → ℝ)}
  {G : (ι → NonemptyInterval ℝ) → ι → NonemptyInterval ℝ} {L : ℝ}

/-- The **mean value lower bound** of the node `p`: the lower endpoint of the mean value form of
`f` on the box of `p`, centered at its center, with the enclosure `G X` of the partial
derivatives on a box `X`. -/
noncomputable def meanValueBound (f : (ι → ℝ) → ℝ)
    (G : (ι → NonemptyInterval ℝ) → ι → NonemptyInterval ℝ) (a b : ι → ℝ) (p : List Bool) : ℝ :=
  (meanValueForm (f (bisectionCenter a b p)) (G (intervalBox a b p)) (intervalBox a b p)
    (bisectionCenter a b p)).fst

/-- The hypotheses on `f` restricted to the box of a node. -/
private theorem hasFDerivWithinAt_intervalBox (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasFDerivWithinAt f (f' x) (Icc a b) x) (p : List Bool) :
    ∀ x ∈ box (intervalBox a b p), HasFDerivWithinAt f (f' x) (box (intervalBox a b p)) x := by
  rw [box_intervalBox hab]
  exact fun x hx ↦ (hf x (bisectionSet_subset hab p hx)).mono (bisectionSet_subset hab p)

/-- The mean value bounds are lower bounds. -/
theorem isLowerBound_meanValueBound (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasFDerivWithinAt f (f' x) (Icc a b) x)
    (hG : ∀ X ≤ ofCorners a b, ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G X i) :
    IsLowerBound (Icc a b) f (bisectionSet a b) (meanValueBound f G a b) := fun p _ hy ↦
  (mem_meanValueForm (hasFDerivWithinAt_intervalBox hab hf p) (hG _ (intervalBox_le hab p))
    ((box_intervalBox hab p).symm ▸ (bisectionCenter_mem hab p).1)
    ((box_intervalBox hab p).symm ▸ hy.1)).1

omit [DecidableEq ι] [Nonempty ι] in
/-- Enclosures of length at most `L · width X` on the subboxes `X` of `Icc a b` have length at most
`|L| · width (Icc a b)`. -/
private theorem length_le_of_le_mul_width
    (hGw : ∀ X ≤ ofCorners a b, ∀ i, (G X i).length ≤ L * width X) :
    ∀ X ≤ ofCorners a b, ∀ i, (G X i).length ≤ |L| * width (ofCorners a b) :=
  fun X hX i ↦ (hGw X hX i).trans <| (mul_le_mul_of_nonneg_right (le_abs_self L)
    (width_nonneg X)).trans (mul_le_mul_of_nonneg_left (width_mono hX) (abs_nonneg L))

/-- **Consistency of the mean value bounds for bounded derivative enclosures**: if `G` encloses
the partial derivatives of `f` on the subboxes `X` of `Icc a b` and `length (G X i) ≤ K` (for
example if `G` is inclusion isotone), then the gap between `f` and the mean value bound on a box
is at most `(M + n K) d`, `d` its diameter, by the a posteriori bound
`IntervalArith.exists_le_fst_meanValueForm_add_sum`. No rate `length (G X i) = O(width X)` is
needed. -/
theorem isConsistent_meanValueBound_of_length_le (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasFDerivWithinAt f (f' x) (Icc a b) x)
    (hG : ∀ X ≤ ofCorners a b, ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G X i) {K : ℝ}
    (hGb : ∀ X ≤ ofCorners a b, ∀ i, (G X i).length ≤ K) :
    IsConsistent (Icc a b) f (bisectionSet a b) (meanValueBound f G a b) := by
  set M := ∑ i, mag (G (ofCorners a b) i)
  refine (isLowerBound_meanValueBound hab hf hG).isConsistent
    (ω := fun t ↦ (M + Fintype.card ι * K) * t) ?_ fun p _ y hy ↦ ?_
  · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (M + Fintype.card ι * K)
  have hX := intervalBox_le hab p
  have hc : bisectionCenter a b p ∈ box (intervalBox a b p) :=
    (box_intervalBox hab p).symm ▸ (bisectionCenter_mem hab p).1
  have hy' : y ∈ box (intervalBox a b p) := (box_intervalBox hab p).symm ▸ hy.1
  obtain ⟨y', hy'X, hle⟩ := exists_le_fst_meanValueForm_add_sum
    (hasFDerivWithinAt_intervalBox hab hf p) (hG _ hX) hc
  have hvar := abs_sub_le_sum_mag_mul_width (hasFDerivWithinAt_intervalBox hab hf p)
    (G := G (ofCorners a b)) (fun x hx i ↦ hG _ le_rfl x (box_mono hX hx) i) hy'X hy'
  have hsum : ∑ i, (G (intervalBox a b p) i).length *
      mag (intervalBox a b p i - NonemptyInterval.pure (bisectionCenter a b p i)) ≤
      Fintype.card ι * K * width (intervalBox a b p) := by
    have hK : ∀ i ∈ Finset.univ, (G (intervalBox a b p) i).length *
        mag (intervalBox a b p i - NonemptyInterval.pure (bisectionCenter a b p i)) ≤
        K * width (intervalBox a b p) := fun i _ ↦
      mul_le_mul (hGb _ hX i) (mag_sub_pure_le_width hc i) (mag_nonneg _)
        ((G _ i).length_nonneg.trans (hGb _ hX i))
    refine (Finset.sum_le_sum hK).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [← width_intervalBox hab]
  have := le_abs_self (f y - f y')
  have e : (M + Fintype.card ι * K) * width (intervalBox a b p) =
      M * width (intervalBox a b p) + Fintype.card ι * K * width (intervalBox a b p) := by ring
  simp only [meanValueBound]
  linarith

/-- **Consistency of the mean value bounds**: if `G` encloses the partial derivatives of `f` on
the subboxes `X` of `Icc a b`, with `length (G X i) ≤ L · width X`, then the mean value bounds are
consistent: the case `K = |L| · width (Icc a b)` of
`ConvexAnalysis.BranchAndBound.isConsistent_meanValueBound_of_length_le`. For such enclosures the
lower endpoint of the mean value form on a box of diameter `d` is within `n L d²` of a value of `f`
(`ConvexAnalysis.IntervalArith.exists_le_fst_meanValueForm`). -/
theorem isConsistent_meanValueBound (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasFDerivWithinAt f (f' x) (Icc a b) x)
    (hG : ∀ X ≤ ofCorners a b, ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G X i)
    (hGw : ∀ X ≤ ofCorners a b, ∀ i, (G X i).length ≤ L * width X) :
    IsConsistent (Icc a b) f (bisectionSet a b) (meanValueBound f G a b) :=
  isConsistent_meanValueBound_of_length_le hab hf hG (length_le_of_le_mul_width hGw)

/-- The node selected at step `k` of interval branch and bound with the **mean value form**. -/
noncomputable def meanValueNode (f : (ι → ℝ) → ℝ)
    (G : (ι → NonemptyInterval ℝ) → ι → NonemptyInterval ℝ) (a b : ι → ℝ) (k : ℕ) : List Bool :=
  bestFirstNode (meanValueBound f G a b) k

/-- **Convergence of interval branch and bound with the mean value form for bounded derivative
enclosures**: for `f` differentiable on `Icc a b` and an enclosure `G` of its partial derivatives
on the subboxes whose length is at most `K` (for example an inclusion isotone `G`), `f` has a
minimizer `z` on the box, and the mean value lower bounds of the selected boxes and the incumbent
values at their centers tend to `f z`. -/
theorem exists_isMinOn_and_tendsto_meanValue_of_length_le (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasFDerivWithinAt f (f' x) (Icc a b) x)
    (hG : ∀ X ≤ ofCorners a b, ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G X i) {K : ℝ}
    (hGb : ∀ X ≤ ofCorners a b, ∀ i, (G X i).length ≤ K) :
    ∃ z ∈ Icc a b, IsMinOn f (Icc a b) z ∧
      Tendsto (fun k ↦ meanValueBound f G a b (meanValueNode f G a b k)) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f fun k ↦ bisectionCenter a b (meanValueNode f G a b k)) atTop
        (𝓝 (f z)) :=
  (isRun_bestFirst (D := Icc a b) (f := f) (pt := bisectionCenter a b)
    (bisectionCenter_mem hab)).exists_isMinOn_and_tendsto (isSubdivision_bisectionSet hab)
    (isExhaustive_bisectionSet hab) (isLowerBound_meanValueBound hab hf hG)
    (isConsistent_meanValueBound_of_length_le hab hf hG hGb)
    isCompact_Icc (show ContinuousOn f (Icc a b) from
      fun x hx ↦ (hf x hx).continuousWithinAt).lowerSemicontinuousOn

/-- **Convergence of interval branch and bound with the mean value form**: for `f`
differentiable on `Icc a b` and an enclosure `G` of its partial derivatives on the subboxes whose
length is at most `L` times the width, `f` has a minimizer `z` on the box, and the mean value
lower bounds of the selected boxes and the incumbent values at their centers tend to `f z`. The
case `K = |L| · width (Icc a b)` of
`ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_meanValue_of_length_le`. -/
theorem exists_isMinOn_and_tendsto_meanValue (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasFDerivWithinAt f (f' x) (Icc a b) x)
    (hG : ∀ X ≤ ofCorners a b, ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G X i)
    (hGw : ∀ X ≤ ofCorners a b, ∀ i, (G X i).length ≤ L * width X) :
    ∃ z ∈ Icc a b, IsMinOn f (Icc a b) z ∧
      Tendsto (fun k ↦ meanValueBound f G a b (meanValueNode f G a b k)) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f fun k ↦ bisectionCenter a b (meanValueNode f G a b k)) atTop
        (𝓝 (f z)) :=
  exists_isMinOn_and_tendsto_meanValue_of_length_le hab hf hG (length_le_of_le_mul_width hGw)

end MeanValueForm

end BranchAndBound

/-! ### Relation with Mathlib's `inclusion` tactic -/

namespace IntervalArith

/-- The interval `X` as an interval `Inclusion.Interval ℝ` of Mathlib's `inclusion` tactic, whose
endpoints may be infinite. -/
def toInclusion (X : NonemptyInterval ℝ) : Inclusion.Interval ℝ := ⟨X.fst, X.snd⟩

/-- An interval of the `inclusion` tactic with finite endpoints denotes the same set
(`Inclusion.ToSet.toSet`) as the corresponding `NonemptyInterval ℝ`. -/
theorem toSet_toInclusion (X : NonemptyInterval ℝ) :
    Inclusion.ToSet.toSet (toInclusion X) = (X : Set ℝ) := by
  ext x
  simp [Inclusion.ToSet.toSet, Inclusion.Interval.toSet, toInclusion, NonemptyInterval.mem_def]

/-- The multiplication of the `inclusion` tactic (`Inclusion.Interval.mul`, which selects the
products of endpoints by the signs of the endpoints) contains the exact product
`IntervalArith.mul`: it has the inclusion property, and the exact product is the set of all
products (`IntervalArith.mul_le_iff`). See `IntervalArith.mul_le_of_ofInclusion` for intervals
with endpoints in any ordered type, such as the dyadic numbers of the tactic. -/
theorem coe_mul_subset_inclusion_mul (X Y : NonemptyInterval ℝ) :
    (mul X Y : Set ℝ) ⊆ Inclusion.ToSet.toSet ((toInclusion X).mul (toInclusion Y)) := by
  have e : ⇑(RelEmbedding.refl (· ≤ ·) : ℝ ↪o ℝ) = id := rfl
  rw [coe_mul]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have := Inclusion.Interval.mul_mem (RelEmbedding.refl (· ≤ ·) : ℝ ↪o ℝ) rfl (fun _ _ ↦ rfl)
    (x := x) (y := y) (I := toInclusion X) (J := toInclusion Y) ?_ ?_
  · rw [e, Inclusion.Interval.map_id] at this
    exact this
  · rw [e, Inclusion.Interval.map_id, Inclusion.ToSet.mem_def, toSet_toInclusion]
    exact hx
  · rw [e, Inclusion.Interval.map_id, Inclusion.ToSet.mem_def, toSet_toInclusion]
    exact hy

section OfInclusion

variable {α : Type*} {f : α → ℝ} {I J K : Inclusion.Interval α} {X Y Z : NonemptyInterval ℝ}

/-- The real interval `[f a, f b]` that an interval `I = [a, b]` of the `inclusion` tactic with
finite endpoints in `α` denotes under `f : α → ℝ` (for the tactic on `ℝ`, `α` is `Dyadic` and `f`
the inclusion `Dyadic.toReal`); `none` if an endpoint is infinite or `f b < f a`. -/
noncomputable def ofInclusion (f : α → ℝ) : Inclusion.Interval α → Option (NonemptyInterval ℝ)
  | ⟨Option.some a, Option.some b⟩ => if h : f a ≤ f b then some ⟨(f a, f b), h⟩ else none
  | _ => none

/-- `ofInclusion` of an interval with finite endpoints. -/
theorem ofInclusion_mk (f : α → ℝ) (a b : α) :
    ofInclusion f ⟨(a : WithBot α), (b : WithTop α)⟩ =
      if h : f a ≤ f b then some ⟨(f a, f b), h⟩ else none := rfl

/-- An interval unbounded below has no conversion. -/
theorem ofInclusion_bot (f : α → ℝ) (ub : WithTop α) : ofInclusion f ⟨⊥, ub⟩ = none := rfl

/-- An interval unbounded above has no conversion. -/
theorem ofInclusion_top (f : α → ℝ) (lb : WithBot α) : ofInclusion f ⟨lb, ⊤⟩ = none := by
  induction lb using WithBot.recBotCoe <;> rfl

/-- `ofInclusion f I` is defined iff `I` has finite endpoints `a`, `b` with `f a ≤ f b`, and then
it is `[f a, f b]`. -/
theorem ofInclusion_eq_some_iff : ofInclusion f I = some X ↔
    ∃ a b : α, I = ⟨(a : WithBot α), (b : WithTop α)⟩ ∧ X.fst = f a ∧ X.snd = f b := by
  obtain ⟨lb, ub⟩ := I
  induction lb using WithBot.recBotCoe with
  | bot => simp [ofInclusion_bot]
  | coe a =>
    induction ub using WithTop.recTopCoe with
    | top => simp [ofInclusion_top]
    | coe b =>
      rw [ofInclusion_mk]
      constructor
      · intro h
        split_ifs at h with hab
        cases h
        exact ⟨a, b, rfl, rfl, rfl⟩
      · rintro ⟨a', b', h, h1, h2⟩
        simp only [Inclusion.Interval.mk.injEq, WithBot.coe_inj, WithTop.coe_inj] at h
        obtain ⟨rfl, rfl⟩ := h
        have hab : f a ≤ f b := by
          rw [← h1, ← h2]
          exact X.fst_le_snd
        simp only [hab, ↓reduceDIte]
        exact congrArg some (NonemptyInterval.ext (Prod.ext h1.symm h2.symm))

/-- The interval `ofInclusion f I` has the points of `I` under `f`: the real numbers `x` with
`x ∈ I.map f`, the membership of the `inclusion` tactic. -/
theorem mem_ofInclusion_iff (h : ofInclusion f I = some X) {x : ℝ} : x ∈ X ↔ x ∈ I.map f := by
  obtain ⟨a, b, rfl, h1, h2⟩ := ofInclusion_eq_some_iff.1 h
  rw [Inclusion.Interval.mem_map_iff, NonemptyInterval.mem_def, h1, h2]
  simp

/-- A finite interval `X` of reals is the conversion of `toInclusion X`. -/
theorem ofInclusion_toInclusion (X : NonemptyInterval ℝ) :
    ofInclusion id (toInclusion X) = some X :=
  ofInclusion_eq_some_iff.2 ⟨X.fst, X.snd, rfl, rfl, rfl⟩

/-- The conversion of an interval with finite endpoints that contains a point is defined. -/
theorem exists_ofInclusion_eq_some {a b : α} (hK : K = ⟨(a : WithBot α), (b : WithTop α)⟩)
    {x : ℝ} (hx : x ∈ K.map f) : ∃ Z, ofInclusion f K = some Z := by
  subst hK
  have hab : f a ≤ f b := by
    rw [Inclusion.Interval.mem_map_iff] at hx
    exact (hx.1 a rfl).trans (hx.2 b rfl)
  exact ⟨⟨(f a, f b), hab⟩, by rw [ofInclusion_mk]; simp only [hab, ↓reduceDIte]⟩

/-- **Addition of the `inclusion` tactic is exact** on finite intervals: for an additive `f`, the
conversion of `I.add J` is the interval sum of the conversions of `I` and `J`. -/
theorem ofInclusion_add [AddZero α] (f : α →+ ℝ) (hI : ofInclusion f I = some X)
    (hJ : ofInclusion f J = some Y) : ofInclusion f (I.add J) = some (X + Y) := by
  obtain ⟨a, b, rfl, h1, h2⟩ := ofInclusion_eq_some_iff.1 hI
  obtain ⟨c, d, rfl, h3, h4⟩ := ofInclusion_eq_some_iff.1 hJ
  refine ofInclusion_eq_some_iff.2 ⟨a + c, b + d, rfl, ?_, ?_⟩
  · rw [NonemptyInterval.fst_add, h1, h3, map_add]
  · rw [NonemptyInterval.snd_add, h2, h4, map_add]

/-- **Negation of the `inclusion` tactic is exact** on finite intervals. -/
theorem ofInclusion_neg [AddGroup α] (f : α →+ ℝ) (hI : ofInclusion f I = some X) :
    ofInclusion f I.neg = some (-X) := by
  obtain ⟨a, b, rfl, h1, h2⟩ := ofInclusion_eq_some_iff.1 hI
  refine ofInclusion_eq_some_iff.2 ⟨-b, -a, rfl, ?_, ?_⟩
  · rw [NonemptyInterval.fst_neg, h2, map_neg]
  · rw [NonemptyInterval.snd_neg, h1, map_neg]

/-- **Subtraction of the `inclusion` tactic is exact** on finite intervals. -/
theorem ofInclusion_sub [AddGroup α] (f : α →+ ℝ) (hI : ofInclusion f I = some X)
    (hJ : ofInclusion f J = some Y) : ofInclusion f (I.sub J) = some (X - Y) := by
  obtain ⟨a, b, rfl, h1, h2⟩ := ofInclusion_eq_some_iff.1 hI
  obtain ⟨c, d, rfl, h3, h4⟩ := ofInclusion_eq_some_iff.1 hJ
  refine ofInclusion_eq_some_iff.2 ⟨a - d, b - c, rfl, ?_, ?_⟩
  · rw [NonemptyInterval.fst_sub, h1, h4, map_sub]
  · rw [NonemptyInterval.snd_sub, h2, h3, map_sub]

/-- **Multiplication of the `inclusion` tactic is an outward rounding** of the exact product: for
an order embedding `f : α ↪o ℝ` that preserves `0` and products (as `Dyadic.toReal`), finite
intervals `I`, `J` have a finite product `I.mul J`, and its conversion contains
`IntervalArith.mul` of the conversions. So the tactic's results for `+`, `-` and `*` are rounded
evaluations in the sense of `ConvexAnalysis.ArithExpr.IsRoundedEval`. -/
theorem mul_le_of_ofInclusion [Mul α] [Zero α] [LinearOrder α] (f : α ↪o ℝ) (map_zero : f 0 = 0)
    (map_mul : ∀ a b, f (a * b) = f a * f b) (hI : ofInclusion f I = some X)
    (hJ : ofInclusion f J = some Y) : ∃ Z, ofInclusion f (I.mul J) = some Z ∧ mul X Y ≤ Z := by
  have hmem : ∀ x ∈ X, ∀ y ∈ Y, x * y ∈ (I.mul J).map f := fun x hx y hy ↦
    Inclusion.Interval.mul_mem f map_zero map_mul ((mem_ofInclusion_iff hI).1 hx)
      ((mem_ofInclusion_iff hJ).1 hy)
  obtain ⟨a, b, rfl, -, -⟩ := ofInclusion_eq_some_iff.1 hI
  obtain ⟨c, d, rfl, -, -⟩ := ofInclusion_eq_some_iff.1 hJ
  have hfin : ∃ p q : α, Inclusion.Interval.mul (⟨(a : WithBot α), (b : WithTop α)⟩ :
      Inclusion.Interval α) ⟨(c : WithBot α), (d : WithTop α)⟩ =
        ⟨(p : WithBot α), (q : WithTop α)⟩ := by
    unfold Inclusion.Interval.mul
    split_ifs <;> exact ⟨_, _, rfl⟩
  obtain ⟨p, q, hpq⟩ := hfin
  obtain ⟨Z, hZ⟩ := exists_ofInclusion_eq_some hpq (hmem _ (fst_mem X) _ (fst_mem Y))
  exact ⟨Z, hZ, mul_le_iff.2 fun x hx y hy ↦ (mem_ofInclusion_iff hZ).2 (hmem x hx y hy)⟩

end OfInclusion

end IntervalArith

end ConvexAnalysis
