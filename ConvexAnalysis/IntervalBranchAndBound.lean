/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IntervalDyadic

/-!
# Verified bounds and global minima by dyadic branch and bound

With the dyadic evaluator of `ConvexAnalysis.IntervalDyadic`, a bound `c ≤ e(x)` for all `x` in
a box is a computation: enclose the range of `e` on the box in interval arithmetic and compare
the lower endpoint with `c`. If the enclosure is too wide, bisect the box and test the halves.
This file makes this a `Bool`-valued function that the kernel evaluates, with a bound on
the depth of the bisection, and proves that its result `true` implies the bound. From a lower
bound on a box and an upper bound at a point of the box follows a verified enclosure `[L, U]` of
the global minimum of `e` on the box, and the same bisection proves that a system of equations
has no zero in a box.

## Main definitions

* `ConvexAnalysis.DyadicInterval.bisect X`: the two halves of a box `X` of dyadic intervals,
  split at the midpoint of a widest side.
* `ConvexAnalysis.DyadicInterval.allPieces P d X`: the **bisection test**: `P X`, or else, if
  `d > 0`, `allPieces P (d - 1)` for both halves of `X`; so `true` means that `P` holds on every
  piece of a subdivision of `X` of depth at most `d`.
* `ConvexAnalysis.RatArithExpr.meanValueEval prec e X`: the **mean value form**
  `e(c) + ∑ i, ∂ᵢe(X) (Xᵢ - cᵢ)` at the center `c` of `X`, computed in dyadic interval
  arithmetic with the symbolic partial derivatives `ConvexAnalysis.RatArithExpr.pderiv`.
* `ConvexAnalysis.RatArithExpr.boxTest prec e ok mvfWidth X`: the predicate `ok` holds for the
  endpoints of the natural interval extension of `e` on `X` or, on boxes whose sides have width at
  most `mvfWidth`, for those of the mean value form, so the better of the two enclosures is
  used.
* `ConvexAnalysis.RatArithExpr.lowerBoundTest`, `ConvexAnalysis.RatArithExpr.strictLowerBoundTest`,
  `ConvexAnalysis.RatArithExpr.upperBoundTest`, `ConvexAnalysis.RatArithExpr.strictUpperBoundTest`:
  the **bound tests** for `c ≤ e`, `c < e`, `e ≤ c` and `e < c` on a rational box, by bisection;
  `ConvexAnalysis.RatArithExpr.neTest` for `e ≠ c`.
* `ConvexAnalysis.RatArithExpr.exclusionTest`: the **exclusion test** for a system of equations:
  on every piece some component of the system has an enclosure without `0`.
* `ConvexAnalysis.RatArithExpr.minimumTest`: the **verified global minimum test**: a point
  `p` of the box with `e(p) ≤ U` and the lower bound test for `L`.

## Main statements

* `ConvexAnalysis.DyadicInterval.forall_of_allPieces`: a property that follows from `P X` on
  every box `X` holds on the whole box if `allPieces P d X` returns `true`.
* `ConvexAnalysis.RatArithExpr.eval_mem_of_meanValueEval`: the computed mean value form
  encloses the range ([Neumaier, Theorem 2.3.3][Neumaier1990] with computed enclosures).
* `ConvexAnalysis.RatArithExpr.le_eval_of_lowerBoundTest`,
  `ConvexAnalysis.RatArithExpr.lt_eval_of_strictLowerBoundTest`,
  `ConvexAnalysis.RatArithExpr.eval_le_of_upperBoundTest`,
  `ConvexAnalysis.RatArithExpr.eval_lt_of_strictUpperBoundTest`: if a bound test returns `true`,
  the bound holds at every point of the box; `ConvexAnalysis.RatArithExpr.eval_ne_of_neTest` for
  `e ≠ c`.
* `ConvexAnalysis.RatArithExpr.forall_exists_ne_zero_of_exclusionTest`: if the exclusion test
  returns `true`, the system has no zero in the box.
* `ConvexAnalysis.RatArithExpr.exists_isMinOn_of_minimumTest`,
  `ConvexAnalysis.RatArithExpr.sInf_mem_Icc_of_minimumTest`: if the minimum test returns `true`,
  `e` attains its minimum on the box, and the minimum lies in `[L, U]`.

## Implementation notes

* Bisection. `ConvexAnalysis.DyadicInterval.bisect` splits a widest side (the first one) at the
  midpoint of its dyadic endpoints, which is again dyadic, so the pieces need no rounding. The
  soundness proofs use only that the two halves cover the box, not where the split is.
* Depth-first, with fuel. `ConvexAnalysis.DyadicInterval.allPieces` is defined by structural
  recursion on the depth, so the kernel evaluates it (`decide +kernel`); `||` and `&&` are
  evaluated lazily, so a piece is split only if its test fails, and the run stops at the first
  piece of depth `d` whose test fails. Bisection along a widest side halves the largest width at
  least every `n` steps, so after `d` bisections every side of a piece is at most `2^(-⌊d / n⌋)`
  times the largest side of the box. The depth is only a bound: the pieces actually tested are
  those of an adaptive subdivision, fine where the bound is tight and coarse elsewhere.
* The better of two enclosures. The natural interval extension overestimates the range of `e` on
  a box of width `w` by `O(w)` if every square root has an argument away from `0`
  (`ConvexAnalysis.ArithExpr.exists_length_intervalEval_le`), the mean value form by `O(w²)`
  (`ConvexAnalysis.ArithExpr.exists_meanValueForm_pderiv_approx`), but it is wider on large boxes
  and needs the derivatives. `ConvexAnalysis.RatArithExpr.boxTest` tries the natural extension
  first and computes the mean value form only if the natural extension fails; for the tests of
  this file this is the same as testing the intersection of the two enclosures. Near a
  nondegenerate minimum the lower bound of the mean value form is `e(c) - O(w²)`, so a tolerance
  `ε` needs boxes of width `O(√ε)` there instead of `O(ε)`. On a wide box the mean value form
  almost always fails, and computing it there costs about three evaluations of `e` (the center
  and the partial derivatives); so it is computed only on pieces whose sides have width at most
  `mvfWidth` (a negative value turns it off). For the six-hump camel function on
  `[0, 2] × [-1, 1]` with the lower bound `-1.035`, `mvfWidth = 1/64` cuts the kernel time from
  about `9` to about `3` seconds compared with the mean value form on every piece, and for
  tolerances near `10⁻⁴` on `[-2, 2] × [-1, 1]` the mean value form cuts the number of boxes
  tested from about `25000` (natural extension only) to about `700`.
* Kernel cost. Interval operations in dyadic arithmetic take about `0.5` ms each in the kernel
  (`Int` arithmetic is not accelerated, only `Nat`), so a piece costs `10`–`50` ms for a
  polynomial of degree six in two variables, and the kernel's caches grow by about `0.2` GB per
  second of evaluation. Writing `e` so that its natural extension is tight matters more than the
  depth: the six-hump camel function as
  `x² ((x² - 63/20)² / 3 + 277/400) + x y + 4 (y² - 1/2)² - 1` needs `201` boxes for the lower
  bound `-1.035` on `[0, 2] × [-1, 1]` with `mvfWidth = 1/64`, in the expanded form
  `4 x² - 2.1 x⁴ + x⁶ / 3 + x y - 4 y² + 4 y⁴` `3229`. The depth itself costs
  nothing: a piece at depth `d` is a term with `d` nested bisections, but its evaluation is as
  fast as that of the same box given directly (the kernel caches the shared subterms).
* Examples. `ConvexAnalysis.ComputerAssistedProofs` encloses the global minimum of the six-hump
  camel function (`ConvexAnalysis.exists_isMinOn_sixHumpCamel`), proves two strict bounds
  (`ConvexAnalysis.mul_exp_neg_lt`,
  `ConvexAnalysis.lt_sub_one_mul_sub_two_mul_sub_three_mul_sub_four`) and excludes the solutions
  of a near-miss system (`ConvexAnalysis.not_exists_sq_add_sq_eq_one_and_mul_eq`), each in `1`–`3.5`
  seconds of kernel time.
* Relation to `ConvexAnalysis.BranchAndBound`. The minimum test is the bound part of a branch
  and bound run (compare the breadth-first list of Algorithm 11.1 of
  [Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009]: bisection in a direction of
  maximum width, deletion of boxes whose lower bound exceeds an upper bound from a point
  evaluation; the best-first method of Moore and Skelboe is Algorithm 6.1 of
  [Moore–Kearfott–Cloud, Section 6.4][MooreKearfottCloud2009]), processed depth-first: every
  piece is deleted, here by its bound `L`, and the incumbent is the upper bound `U` at the point
  `p`, which is found outside Lean. Why the test
  succeeds for every `L` below the minimum at a large enough depth, up to the rounding at the
  precision `2⁻ᵖʳᵉᶜ`, is the uniform convergence of the enclosures on small boxes:
  `ConvexAnalysis.ArithExpr.exists_length_intervalEval_le` for the natural extension (defined on
  the whole box, square roots of arguments away from `0`) and
  `ConvexAnalysis.ArithExpr.exists_meanValueForm_pderiv_approx` for the mean value form; the
  convergence of best-first branch and bound with these bounds is
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_interval` and
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_meanValue_pderiv`, that of the
  breadth-first list `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_intervalCutoffList`.
  None of this is needed for soundness, and it is not connected formally.
* Searches on 2026-12-01 (Mathlib `5a27f5e`): Mathlib's `dyadic_interval [binSplit := n]` splits
  each interval of the goal uniformly into `2ⁿ` pieces and takes the hull of the results; there
  is no adaptive subdivision, no mean value form and no global optimization in Mathlib. No pull
  request (any state) matches "branch and bound", "global optimization", "interval bound",
  "global minimum interval" or "bisection interval".

## References

* [R. E. Moore, R. B. Kearfott, M. J. Cloud, *Introduction to Interval
  Analysis*][MooreKearfottCloud2009], SIAM, 2009, Sections 6.4 and 11.2.1.
* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990, Section 2.3.

## Tags

interval arithmetic, dyadic numbers, branch and bound, bisection, global optimization, verified
global minimum, exclusion test, mean value form, computer-assisted proof
-/

@[expose] public section

open Set Inclusion Inclusion.IntervalDyadicReal

namespace ConvexAnalysis

/-! ### Bisection of dyadic boxes -/

namespace DyadicInterval

variable {n : ℕ} {D : NonemptyInterval Dyadic} {X : Fin n → NonemptyInterval Dyadic}
  {x : Fin n → ℝ}

/-- The point where a dyadic interval `D = [a, b]` is split: the midpoint of `a` and `b`
(`Inclusion.IntervalDyadicReal.midpoint`), kept in `[a, b]`. -/
def splitPoint (D : NonemptyInterval Dyadic) : Dyadic :=
  max D.fst (min (IntervalDyadicReal.midpoint D.fst D.snd) D.snd)

/-- The split point lies above the lower endpoint. -/
theorem fst_le_splitPoint (D : NonemptyInterval Dyadic) : D.fst ≤ splitPoint D :=
  le_max_left _ _

/-- The split point lies below the upper endpoint. -/
theorem splitPoint_le_snd (D : NonemptyInterval Dyadic) : splitPoint D ≤ D.snd :=
  max_le D.fst_le_snd (min_le_right _ _)

/-- The lower half `[a, m]` of `D = [a, b]`, for the split point `m`. -/
def lowerHalf (D : NonemptyInterval Dyadic) : NonemptyInterval Dyadic :=
  ⟨(D.fst, splitPoint D), fst_le_splitPoint D⟩

/-- The upper half `[m, b]` of `D = [a, b]`, for the split point `m`. -/
def upperHalf (D : NonemptyInterval Dyadic) : NonemptyInterval Dyadic :=
  ⟨(splitPoint D, D.snd), splitPoint_le_snd D⟩

/-- The two halves cover the interval. -/
theorem mem_lowerHalf_or_mem_upperHalf {y : ℝ} (hy : y ∈ toReal D) :
    y ∈ toReal (lowerHalf D) ∨ y ∈ toReal (upperHalf D) := by
  rcases le_total y (Dyadic.toReal (splitPoint D)) with h | h
  · exact .inl ⟨hy.1, h⟩
  · exact .inr ⟨h, hy.2⟩

/-- The width `b - a` of a dyadic interval `[a, b]`. -/
def width (D : NonemptyInterval Dyadic) : Dyadic := D.snd - D.fst

/-- Every side of the box `X` has width at most `w`. -/
def isNarrow (w : ℚ) (X : Fin n → NonemptyInterval Dyadic) : Bool :=
  (List.finRange n).all fun i ↦ decide ((width (X i)).toRat ≤ w)

/-- The index of a widest side of a box of dyadic intervals (the first one), or `none` if the
box has no sides. -/
def widest (X : Fin n → NonemptyInterval Dyadic) : Option (Fin n) :=
  (List.finRange n).foldl (fun acc i ↦ match acc with
    | none => some i
    | some j => if width (X j) < width (X i) then some i else some j) none

/-- The **bisection** of a box `X` of dyadic intervals: the two boxes obtained by splitting a
widest side (`ConvexAnalysis.DyadicInterval.widest`) at its midpoint. -/
def bisect (X : Fin n → NonemptyInterval Dyadic) :
    (Fin n → NonemptyInterval Dyadic) × (Fin n → NonemptyInterval Dyadic) :=
  match widest X with
  | none => (X, X)
  | some i => (fun j ↦ if j = i then lowerHalf (X i) else X j,
      fun j ↦ if j = i then upperHalf (X i) else X j)

/-- The two halves of a bisection cover the box. -/
theorem mem_box_bisect (hx : x ∈ IntervalArith.box fun i ↦ toReal (X i)) :
    x ∈ IntervalArith.box (fun i ↦ toReal ((bisect X).1 i)) ∨
      x ∈ IntervalArith.box fun i ↦ toReal ((bisect X).2 i) := by
  rw [IntervalArith.mem_box] at hx
  unfold bisect
  rcases widest X with _ | i
  · exact .inl (IntervalArith.mem_box.2 hx)
  · rcases mem_lowerHalf_or_mem_upperHalf (hx i) with h | h
    · refine .inl (IntervalArith.mem_box.2 fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj; simpa using h
      · simpa [hj] using hx j
    · refine .inr (IntervalArith.mem_box.2 fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj; simpa using h
      · simpa [hj] using hx j

/-- The **bisection test** `allPieces P d X`: `P X` holds, or `d > 0` and the bisection test
with depth `d - 1` succeeds on both halves of `X` (`ConvexAnalysis.DyadicInterval.bisect`). So
`true` means that `P` holds on every piece of a subdivision of `X` by at most `d` successive
bisections. -/
def allPieces (P : (Fin n → NonemptyInterval Dyadic) → Bool) :
    ℕ → (Fin n → NonemptyInterval Dyadic) → Bool
  | 0, X => P X
  | d + 1, X => P X || (allPieces P d (bisect X).1 && allPieces P d (bisect X).2)

/-- **Soundness of the bisection test**: if `P X` implies a property `Q` at every point of the
box `X`, for every box `X`, and the bisection test `allPieces P d X` succeeds, then `Q` holds at
every point of the box `X`. -/
theorem forall_of_allPieces {P : (Fin n → NonemptyInterval Dyadic) → Bool}
    {Q : (Fin n → ℝ) → Prop}
    (hP : ∀ X, P X = true → ∀ x ∈ IntervalArith.box (fun i ↦ toReal (X i)), Q x)
    {d : ℕ} {X : Fin n → NonemptyInterval Dyadic} (h : allPieces P d X = true) :
    ∀ x ∈ IntervalArith.box (fun i ↦ toReal (X i)), Q x := by
  induction d generalizing X with
  | zero => exact hP X h
  | succ d ih =>
    intro x hx
    simp only [allPieces, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h₁, h₂⟩
    · exact hP X h x hx
    · rcases mem_box_bisect hx with hx | hx
      · exact ih h₁ x hx
      · exact ih h₂ x hx

/-- The box of dyadic intervals `[⌊lo i⌋, ⌈hi i⌉]` containing the rational box `[lo, hi]`
(`ConvexAnalysis.DyadicInterval.ofRat`). -/
def ratBox (prec : ℕ) (lo hi : Fin n → ℚ) : Fin n → NonemptyInterval Dyadic :=
  fun i ↦ ofRat (lo i) (hi i) prec

/-- The rational box `[lo, hi]` lies in the box `ConvexAnalysis.DyadicInterval.ratBox`. -/
theorem mem_box_ratBox {prec : ℕ} {lo hi : Fin n → ℚ}
    (hx : x ∈ Icc (fun i ↦ (lo i : ℝ)) fun i ↦ (hi i : ℝ)) :
    x ∈ IntervalArith.box fun i ↦ toReal (ratBox prec lo hi i) :=
  IntervalArith.mem_box.2 fun i ↦ mem_toReal_ofRat prec (hx.1 i) (hx.2 i)

end DyadicInterval

/-! ### Enclosures on a box: the natural extension and the mean value form -/

namespace RatArithExpr

open DyadicInterval

variable {n : ℕ} {prec : ℕ} {e : RatArithExpr (Fin n)} {X : Fin n → NonemptyInterval Dyadic}
  {D : NonemptyInterval Dyadic} {x : Fin n → ℝ}

/-- The **mean value form** of `e` on the box `X` of dyadic intervals, computed in dyadic
interval arithmetic at the precision `2⁻ᵖʳᵉᶜ`: `F(c) + ∑ i, Gᵢ (Xᵢ - cᵢ)`, where `c` is the center
of `X` (the split points), `F(c)` the dyadic evaluation of `e` at `c` and `Gᵢ` the dyadic
evaluation of the symbolic partial derivative `ConvexAnalysis.RatArithExpr.pderiv i e` on `X`.
It is `none` if one of these evaluations fails or the result is unbounded. -/
def meanValueEval (prec : ℕ) (e : RatArithExpr (Fin n)) (X : Fin n → NonemptyInterval Dyadic) :
    Option (NonemptyInterval Dyadic) :=
  let c := fun i ↦ splitPoint (X i)
  let G := fun i ↦ (e.pderiv i).dyadicEval prec X
  if (List.finRange n).all fun i ↦ (G i).isSome then
    (e.dyadicEval prec fun i ↦ NonemptyInterval.pure (c i)).bind fun Fc ↦
      ofInterval ((toInterval Fc).add (DyadicInterval.sum fun i ↦
        roundOut (((G i).elim (Interval.univ Dyadic) toInterval).mul
          ((toInterval (X i)).sub (toInterval (NonemptyInterval.pure (c i))))) prec))
  else none

/-- **The computed mean value form encloses the range** ([Neumaier, Theorem 2.3.3][Neumaier1990],
with derivative enclosures by interval differentiation and all operations rounded outward): if
`ConvexAnalysis.RatArithExpr.meanValueEval prec e X = some D`, the value of `e` at every point of
the box `X` lies in `D`. This is `ConvexAnalysis.ArithExpr.mem_meanValueForm_pderiv` with the
computed enclosures. -/
theorem eval_mem_of_meanValueEval (h : meanValueEval prec e X = some D)
    (hx : x ∈ IntervalArith.box fun i ↦ toReal (X i)) : e.toArithExpr.eval x ∈ toReal D := by
  simp only [meanValueEval] at h
  split_ifs at h with hG
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hG
  have hG' : ∀ i, ∃ G, (e.pderiv i).dyadicEval prec X = some G := fun i ↦
    Option.isSome_iff_exists.1 (hG i)
  choose G hG using hG'
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨Fc, hFc, h⟩ := h
  simp only [hG, Option.elim] at h
  set c : Fin n → ℝ := fun i ↦ Dyadic.toReal (splitPoint (X i)) with hc
  have hcX : c ∈ IntervalArith.box fun i ↦ toReal (X i) := IntervalArith.mem_box.2 fun i ↦
    ⟨Dyadic.toReal_le_toReal.2 (fst_le_splitPoint _),
      Dyadic.toReal_le_toReal.2 (splitPoint_le_snd _)⟩
  have hGr : ∀ i, ArithExpr.IsRoundedEval (fun i ↦ toReal (X i))
      (ArithExpr.pderiv i e.toArithExpr) (toReal (G i)) := fun i ↦ by
    rw [← toArithExpr_pderiv]
    exact isRoundedEval_dyadicEval_toReal (hG i)
  have hFcm : e.toArithExpr.eval c ∈ toReal Fc :=
    eval_mem_of_dyadicEval (fun _ ↦ le_rfl) hFc
      (IntervalArith.mem_box.2 fun i ↦ ⟨le_rfl, le_rfl⟩)
  have hmem := ArithExpr.mem_meanValueForm_pderiv hGr hcX hx
  refine (mem_toReal_iff_of_ofInterval h).2 (forall_mem_add (fun y hy ↦ ?_)
    (forall_mem_sum fun i ↦ forall_mem_roundOut_mul prec (fun y hy ↦ mem_toReal_iff.1 hy)
      (forall_mem_sub (fun y hy ↦ mem_toReal_iff.1 hy) fun y hy ↦ ?_)) _ hmem)
  · rw [NonemptyInterval.mem_pure.1 hy]
    exact mem_toReal_iff.1 hFcm
  · rw [NonemptyInterval.mem_pure.1 hy]
    exact mem_toReal_iff.1 ⟨le_rfl, le_rfl⟩

/-- The **box test** `boxTest prec e ok mvfWidth X`: the predicate `ok a b` holds for the
endpoints `[a, b]` of the dyadic natural interval extension
`ConvexAnalysis.RatArithExpr.dyadicEval` of `e` on `X`, or, if not and every side of `X` has width
at most `mvfWidth`, for those of the mean value form
`ConvexAnalysis.RatArithExpr.meanValueEval`. -/
def boxTest (prec : ℕ) (e : RatArithExpr (Fin n)) (ok : Dyadic → Dyadic → Bool)
    (mvfWidth : ℚ) (X : Fin n → NonemptyInterval Dyadic) : Bool :=
  (e.dyadicEval prec X).any (fun D ↦ ok D.fst D.snd) ||
    (isNarrow mvfWidth X && (meanValueEval prec e X).any fun D ↦ ok D.fst D.snd)

/-- **Soundness of the box test**: if `ok a b` implies a property `Q` of all reals in `[a, b]`
and the box test succeeds on `X`, then `Q (e x)` holds at every point `x` of the box `X`. -/
theorem forall_of_boxTest {mvfWidth : ℚ} {ok : Dyadic → Dyadic → Bool} {Q : ℝ → Prop}
    (hok : ∀ a b, ok a b = true → ∀ y, Dyadic.toReal a ≤ y → y ≤ Dyadic.toReal b → Q y)
    (h : boxTest prec e ok mvfWidth X = true) (hx : x ∈ IntervalArith.box fun i ↦ toReal (X i)) :
    Q (e.toArithExpr.eval x) := by
  simp only [boxTest, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true] at h
  rcases h with ⟨D, hD, h⟩ | ⟨-, D, hD, h⟩
  · have hm := eval_mem_of_dyadicEval (fun _ ↦ le_rfl) hD hx
    exact hok _ _ h _ hm.1 hm.2
  · have hm := eval_mem_of_meanValueEval hD hx
    exact hok _ _ h _ hm.1 hm.2

/-! ### Bound tests and the exclusion test -/

/-- The **bound test** with the predicate `ok` on the rational box `[lo, hi]`: the bisection test
`ConvexAnalysis.DyadicInterval.allPieces` with the box test `ConvexAnalysis.RatArithExpr.boxTest`,
of depth `depth`, on the dyadic box `ConvexAnalysis.DyadicInterval.ratBox prec lo hi`. -/
def boundTest (prec : ℕ) (e : RatArithExpr (Fin n)) (ok : Dyadic → Dyadic → Bool)
    (lo hi : Fin n → ℚ) (depth : ℕ) (mvfWidth : ℚ) : Bool :=
  allPieces (boxTest prec e ok mvfWidth) depth (ratBox prec lo hi)

/-- **Soundness of the bound test**: if `ok a b` implies `Q` on `[a, b]` and the bound test
succeeds, then `Q (e x)` holds for every `x` in the box `[lo, hi]`. -/
theorem forall_of_boundTest {ok : Dyadic → Dyadic → Bool} {Q : ℝ → Prop} {lo hi : Fin n → ℚ}
    {depth : ℕ} {mvfWidth : ℚ}
    (hok : ∀ a b, ok a b = true → ∀ y, Dyadic.toReal a ≤ y → y ≤ Dyadic.toReal b → Q y)
    (h : boundTest prec e ok lo hi depth mvfWidth = true) :
    ∀ x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)), Q (e.toArithExpr.eval x) :=
  fun x hx ↦ forall_of_allPieces (Q := fun x ↦ Q (e.toArithExpr.eval x))
    (fun _ hX _ hx ↦ forall_of_boxTest hok hX hx) h x (mem_box_ratBox hx)

/-- The **lower bound test** for `c ≤ e(x)` on the box `[lo, hi]`, by bisection of depth at most
`depth` (`ConvexAnalysis.RatArithExpr.le_eval_of_lowerBoundTest`). -/
def lowerBoundTest (prec : ℕ) (e : RatArithExpr (Fin n)) (lo hi : Fin n → ℚ) (c : ℚ)
    (depth : ℕ) (mvfWidth : ℚ) : Bool :=
  boundTest prec e (fun a _ ↦ decide (c ≤ a.toRat)) lo hi depth mvfWidth

/-- The **strict lower bound test** for `c < e(x)` on the box `[lo, hi]`
(`ConvexAnalysis.RatArithExpr.lt_eval_of_strictLowerBoundTest`). -/
def strictLowerBoundTest (prec : ℕ) (e : RatArithExpr (Fin n)) (lo hi : Fin n → ℚ) (c : ℚ)
    (depth : ℕ) (mvfWidth : ℚ) : Bool :=
  boundTest prec e (fun a _ ↦ decide (c < a.toRat)) lo hi depth mvfWidth

/-- The **upper bound test** for `e(x) ≤ c` on the box `[lo, hi]`
(`ConvexAnalysis.RatArithExpr.eval_le_of_upperBoundTest`). -/
def upperBoundTest (prec : ℕ) (e : RatArithExpr (Fin n)) (lo hi : Fin n → ℚ) (c : ℚ)
    (depth : ℕ) (mvfWidth : ℚ) : Bool :=
  boundTest prec e (fun _ b ↦ decide (b.toRat ≤ c)) lo hi depth mvfWidth

/-- The **strict upper bound test** for `e(x) < c` on the box `[lo, hi]`
(`ConvexAnalysis.RatArithExpr.eval_lt_of_strictUpperBoundTest`). -/
def strictUpperBoundTest (prec : ℕ) (e : RatArithExpr (Fin n)) (lo hi : Fin n → ℚ) (c : ℚ)
    (depth : ℕ) (mvfWidth : ℚ) : Bool :=
  boundTest prec e (fun _ b ↦ decide (b.toRat < c)) lo hi depth mvfWidth

variable {lo hi : Fin n → ℚ} {c : ℚ} {depth : ℕ} {mvfWidth : ℚ}

/-- **A verified lower bound**: if the lower bound test
`ConvexAnalysis.RatArithExpr.lowerBoundTest` succeeds, then `c ≤ e(x)` for every `x` in the box
`[lo, hi]`. -/
theorem le_eval_of_lowerBoundTest
    (h : lowerBoundTest prec e lo hi c depth mvfWidth = true) :
    ∀ x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)), (c : ℝ) ≤ e.toArithExpr.eval x :=
  forall_of_boundTest (fun _ _ ha _ hy _ ↦
    (Rat.cast_le.2 (of_decide_eq_true ha)).trans hy) h

/-- **A verified strict lower bound**: if the test
`ConvexAnalysis.RatArithExpr.strictLowerBoundTest` succeeds, then `c < e(x)` for every `x` in the
box `[lo, hi]`. -/
theorem lt_eval_of_strictLowerBoundTest
    (h : strictLowerBoundTest prec e lo hi c depth mvfWidth = true) :
    ∀ x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)), (c : ℝ) < e.toArithExpr.eval x :=
  forall_of_boundTest (fun _ _ ha _ hy _ ↦
    (Rat.cast_lt.2 (of_decide_eq_true ha)).trans_le hy) h

/-- **A verified upper bound**: if the upper bound test
`ConvexAnalysis.RatArithExpr.upperBoundTest` succeeds, then `e(x) ≤ c` for every `x` in the box
`[lo, hi]`. -/
theorem eval_le_of_upperBoundTest
    (h : upperBoundTest prec e lo hi c depth mvfWidth = true) :
    ∀ x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)), e.toArithExpr.eval x ≤ c :=
  forall_of_boundTest (fun _ _ hb _ _ hy ↦
    hy.trans (Rat.cast_le.2 (of_decide_eq_true hb))) h

/-- **A verified strict upper bound**: if the test
`ConvexAnalysis.RatArithExpr.strictUpperBoundTest` succeeds, then `e(x) < c` for every `x` in the
box `[lo, hi]`. -/
theorem eval_lt_of_strictUpperBoundTest
    (h : strictUpperBoundTest prec e lo hi c depth mvfWidth = true) :
    ∀ x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)), e.toArithExpr.eval x < c :=
  forall_of_boundTest (fun _ _ hb _ _ hy ↦
    hy.trans_lt (Rat.cast_lt.2 (of_decide_eq_true hb))) h

/-- The **test for `e(x) ≠ c`** on the box `[lo, hi]`: the bisection test in which a piece passes
if the enclosure of `e` lies strictly on one side of `c`
(`ConvexAnalysis.RatArithExpr.eval_ne_of_neTest`). -/
def neTest (prec : ℕ) (e : RatArithExpr (Fin n)) (lo hi : Fin n → ℚ) (c : ℚ) (depth : ℕ)
    (mvfWidth : ℚ) : Bool :=
  boundTest prec e (fun a b ↦ decide (c < a.toRat ∨ b.toRat < c)) lo hi depth mvfWidth

/-- **A verified exclusion of a value**: if the test `ConvexAnalysis.RatArithExpr.neTest`
succeeds, then `e(x) ≠ c` for every `x` in the box `[lo, hi]`. -/
theorem eval_ne_of_neTest (h : neTest prec e lo hi c depth mvfWidth = true) :
    ∀ x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)), e.toArithExpr.eval x ≠ c :=
  forall_of_boundTest (Q := fun y ↦ y ≠ c) (fun a b hab y hay hyb hyc ↦ by
    rcases of_decide_eq_true hab with h | h
    · exact (Rat.cast_lt.2 h).not_ge (hyc ▸ hay)
    · exact (Rat.cast_lt.2 h).not_ge (hyc ▸ hyb)) h

/-- The **exclusion test** for the system `F : Fin m → RatArithExpr (Fin n)` on the box
`[lo, hi]`: the bisection test of depth `depth` in which a piece passes if the enclosure of some
component `F k` (the natural interval extension, or the mean value form on pieces of width at
most `mvfWidth`, `ConvexAnalysis.RatArithExpr.boxTest`) does not contain `0`
(`ConvexAnalysis.RatArithExpr.forall_exists_ne_zero_of_exclusionTest`). -/
def exclusionTest {m : ℕ} (prec : ℕ) (F : Fin m → RatArithExpr (Fin n)) (lo hi : Fin n → ℚ)
    (depth : ℕ) (mvfWidth : ℚ) : Bool :=
  allPieces (fun X ↦ (List.finRange m).any fun k ↦
    boxTest prec (F k) (fun a b ↦ decide (0 < a ∨ b < 0)) mvfWidth X) depth
      (ratBox prec lo hi)

/-- **A verified exclusion of zeros**: if the exclusion test
`ConvexAnalysis.RatArithExpr.exclusionTest` succeeds, the system `(F k).toArithExpr.eval x = 0`
has no solution `x` in the box `[lo, hi]`: at every point some equation fails. -/
theorem forall_exists_ne_zero_of_exclusionTest {m : ℕ} {F : Fin m → RatArithExpr (Fin n)}
    (h : exclusionTest prec F lo hi depth mvfWidth = true) :
    ∀ x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)), ∃ k, (F k).toArithExpr.eval x ≠ 0 := by
  refine fun x hx ↦ forall_of_allPieces (Q := fun x ↦ ∃ k, (F k).toArithExpr.eval x ≠ 0)
    (fun X hX x hx ↦ ?_) h x (mem_box_ratBox hx)
  simp only [List.any_eq_true, List.mem_finRange, true_and] at hX
  obtain ⟨k, hk⟩ := hX
  refine ⟨k, forall_of_boxTest (Q := fun y ↦ y ≠ 0) (fun a b hab y ha hb ↦ ?_) hk hx⟩
  rcases of_decide_eq_true hab with hab | hab
  · have := Dyadic.toReal_lt_toReal.2 hab
    rw [Dyadic.toReal_zero] at this
    exact (this.trans_le ha).ne'
  · have := Dyadic.toReal_lt_toReal.2 hab
    rw [Dyadic.toReal_zero] at this
    exact (hb.trans_lt this).ne

/-! ### Verified global minima -/

/-- The **global minimum test** for `e` on the box `[lo, hi]` with a rational point `p`, the
bounds `L` and `U` and the depth `depth`: `p` lies in the box, the natural interval extension of
`e` is defined on the box, the dyadic evaluation of `e` at `p` is at most `U`, and the lower bound
test for `L` succeeds (`ConvexAnalysis.RatArithExpr.exists_isMinOn_of_minimumTest`). The
condition on the natural extension gives the continuity of `e` on the box; it can fail for a
continuous `e` whose natural extension on the whole box overestimates too much, for example
`(x² - x + 1)⁻¹` on `[0, 1]`, where the extension of the denominator is `[0, 2]`. -/
def minimumTest (prec : ℕ) (e : RatArithExpr (Fin n)) (lo hi p : Fin n → ℚ) (L U : ℚ)
    (depth : ℕ) (mvfWidth : ℚ) : Bool :=
  (List.finRange n).all (fun i ↦ decide (lo i ≤ p i ∧ p i ≤ hi i)) &&
    (e.dyadicEval prec (ratBox prec lo hi)).isSome &&
    (e.dyadicEval prec (ratBox prec p p)).any (fun D ↦ decide (D.snd.toRat ≤ U)) &&
    lowerBoundTest prec e lo hi L depth mvfWidth

variable {p : Fin n → ℚ} {L U : ℚ}

/-- **A verified global minimum**: if the minimum test `ConvexAnalysis.RatArithExpr.minimumTest`
succeeds, then `e` attains its minimum on the box `[lo, hi]`, and the minimum value lies in
`[L, U]`. The upper bound comes from the point `p` (`e(p) ≤ U`), the lower bound from the lower
bound test (`ConvexAnalysis.RatArithExpr.le_eval_of_lowerBoundTest`); the minimum is attained since
`e` is continuous on the box, where its natural interval extension is defined
(`ConvexAnalysis.ArithExpr.continuousOn_eval`). -/
theorem exists_isMinOn_of_minimumTest
    (h : minimumTest prec e lo hi p L U depth mvfWidth = true) :
    ∃ x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)),
      IsMinOn (fun x ↦ e.toArithExpr.eval x) (Icc (fun i ↦ (lo i : ℝ)) fun i ↦ (hi i : ℝ)) x ∧
        e.toArithExpr.eval x ∈ Icc (L : ℝ) U := by
  simp only [minimumTest, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, Option.any_eq_true] at h
  obtain ⟨⟨⟨hp, hdef⟩, D, hD, hU⟩, hL⟩ := h
  set B := Icc (fun i ↦ (lo i : ℝ)) fun i ↦ (hi i : ℝ)
  have hpB : (fun i ↦ (p i : ℝ)) ∈ B :=
    ⟨fun i ↦ Rat.cast_le.2 (hp i).1, fun i ↦ Rat.cast_le.2 (hp i).2⟩
  have hpU : e.toArithExpr.eval (fun i ↦ (p i : ℝ)) ≤ U := by
    have hm := eval_mem_of_dyadicEval (fun _ ↦ le_rfl) hD
      (mem_box_ratBox (prec := prec) ⟨le_refl (fun i ↦ (p i : ℝ)), le_rfl⟩)
    exact hm.2.trans (by simpa [Dyadic.toReal] using Rat.cast_le (K := ℝ).2 hU)
  obtain ⟨F, hF⟩ := Option.isSome_iff_exists.1 hdef
  obtain ⟨Fr, hFr, -⟩ := (isRoundedEval_dyadicEval_toReal hF).exists_intervalEval_le
  have hcont : ContinuousOn (fun x ↦ e.toArithExpr.eval x) B :=
    (ArithExpr.continuousOn_eval hFr).mono fun x hx ↦ mem_box_ratBox hx
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_, hpB⟩ hcont
  exact ⟨x, hx, hmin, le_eval_of_lowerBoundTest hL x hx, (hmin hpB).trans hpU⟩

/-- **A verified enclosure of the infimum**: if the minimum test
`ConvexAnalysis.RatArithExpr.minimumTest` succeeds, the infimum of `e` on the box `[lo, hi]`
lies in `[L, U]` (and is a minimum, `ConvexAnalysis.RatArithExpr.exists_isMinOn_of_minimumTest`). -/
theorem sInf_mem_Icc_of_minimumTest
    (h : minimumTest prec e lo hi p L U depth mvfWidth = true) :
    sInf ((fun x ↦ e.toArithExpr.eval x) '' Icc (fun i ↦ (lo i : ℝ)) fun i ↦ (hi i : ℝ)) ∈
      Icc (L : ℝ) U := by
  obtain ⟨x, hx, hmin, hLU⟩ := exists_isMinOn_of_minimumTest h
  rwa [IsLeast.csInf_eq ⟨mem_image_of_mem _ hx, forall_mem_image.2 fun _ hy ↦ hmin hy⟩]

end RatArithExpr

end ConvexAnalysis
