/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IntervalArithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Interval branch and bound: inclusion functions of order `α`

An **inclusion function** `F` of `f` on a box `Icc a b` assigns to every subbox `B` an interval
`F B` that contains the values of `f` on `B`. Interval branch and bound bisects the box, bounds
`f` on each piece below by the lower endpoint of `F`, and keeps the pieces whose lower endpoint
does not exceed an upper bound of the minimum. This file proves the convergence theory of this
method for an abstract inclusion function with a modulus `ω → 0` or of order `α`, the topic of
Ratschek and Rokne ([Ratschek–Rokne][RatschekRokne1984], [Ratschek–Rokne][RatschekRokne1988]):
the convergence of the boxes to the global minimizers for the best-first method of Moore and
Skelboe and for the breadth-first list with the cut-off test of Moore, Kearfott and Cloud, a
counterexample that shows why the second is needed, and the rates in the order of the inclusion
function. The natural interval extension of an `ConvexAnalysis.ArithExpr` (order `1`) and the
mean value form (order `2`, isotone) are instances.

## Main definitions

* `ConvexAnalysis.BranchAndBound.IsInclusionFunction f a b F`: `F B` contains `f y` for every
  subbox `Icc B.1 B.2 ⊆ Icc a b` and every `y` in it;
  `ConvexAnalysis.BranchAndBound.IsInclusionIsotone F a b`: `F B' ≤ F B` for subboxes
  `B' ⊆ B` (inclusion isotone, [Moore–Kearfott–Cloud, Definition 5.4][MooreKearfottCloud2009]).
* `ConvexAnalysis.BranchAndBound.HasInclusionModulus f a b F ω`: the **modulus `ω`** in the
  endpoint form: on every subbox of width `w` some value of `f` is at most `(F B).fst + ω w` and
  some value is at least `(F B).snd - ω w`; `ConvexAnalysis.BranchAndBound.HasInclusionOrder f a b
  F C α` is the **order `α`**, the modulus `C t ^ α`.
* `ConvexAnalysis.BranchAndBound.HasWidthModulus F a b ω`,
  `ConvexAnalysis.BranchAndBound.HasWidthOrder F a b C α`: the width form `(F B).length ≤ ω w`,
  and `≤ C w ^ α` (for `α = 1` the Lipschitz interval extension of
  [Moore–Kearfott–Cloud, Definition 6.1][MooreKearfottCloud2009]).
* `ConvexAnalysis.BranchAndBound.inclusionBound F a b`,
  `ConvexAnalysis.BranchAndBound.inclusionUpperBound F a b`: the endpoints of `F` on the boxes of
  the bisection tree `ConvexAnalysis.Box.bisectionSet a b`.
* `ConvexAnalysis.BranchAndBound.inclusionCutoffList F D a b`,
  `ConvexAnalysis.BranchAndBound.inclusionCutoffUpper F D a b`: the breadth-first method with the
  cut-off test for these bounds (`ConvexAnalysis.BranchAndBound.cutoffNodes`), with the upper
  bounds `ConvexAnalysis.BranchAndBound.cutoffUpper` from the upper endpoints.
* `ConvexAnalysis.BranchAndBound.naturalInclusion e`,
  `ConvexAnalysis.BranchAndBound.meanValueInclusion f G`: the natural interval extension and the
  mean value form as inclusion functions.

## Main statements

* `ConvexAnalysis.BranchAndBound.isConsistent_inclusionBound`,
  `ConvexAnalysis.BranchAndBound.IsInclusionFunction.isBoxRelaxation`,
  `ConvexAnalysis.BranchAndBound.HasWidthModulus.isBoxRelaxation`: the lower endpoints of an
  inclusion function with a modulus `ω → 0` of a continuous `f` are consistent lower bounds, and
  they are a box relaxation in the sense of `ConvexAnalysis.BranchAndBound.IsBoxRelaxation`.
* `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_inclusion`: **the Moore–Skelboe
  algorithm with an inclusion function with a modulus `ω → 0`** (best-first, Algorithm 6.1 of
  [Moore–Kearfott–Cloud, Section 6.4][MooreKearfottCloud2009]): the lower endpoints of the leading
  boxes, their upper endpoints and the least upper endpoint so far all tend to the minimum, which
  they enclose; `ConvexAnalysis.BranchAndBound.eventually_forall_infDist_lt_inclusion`: **the
  leading boxes converge to the set of global minimizers**.
* `ConvexAnalysis.BranchAndBound.sub_inclusionBound_le`: **rate of the lower bounds** for an
  isotone inclusion function of order `α` on the box: `f* - β (sel k) = O(k ^ (-α / n))`;
  `ConvexAnalysis.BranchAndBound.sub_inclusionBound_le_of_hasWidthOrder` for the width form on
  any feasible set; `ConvexAnalysis.BranchAndBound.sub_meanValueBound_le`: `O(k ^ (-2 / n))` for
  the mean value form; `ConvexAnalysis.BranchAndBound.exists_lt_incumbent_sub_inclusionBound_le`:
  **iteration bound** for the width form.
* `ConvexAnalysis.BranchAndBound.exists_isRun_not_tendsto_hausdorffDist`: **the other boxes of the
  best-first method need not converge**, even with deletion by the cut-off rule: an isotone
  inclusion function of order `1` (in both forms) of the continuous `f y = y 0` on `[0, 1]`, for
  which the box `[1/2, 1]`, whose bound is the minimum `0`, is never selected and never
  deleted.
* `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_inclusionCutoffList`,
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_intervalCutoffList`: **convergence of
  the breadth-first list with the cut-off test** (Algorithm 11.1 of
  [Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009]; the idea is from
  [Ichida–Fujii][IchidaFujii1979]): no global minimizer is lost, the upper bounds decrease to the
  minimum, the boxes of generation `k` have diameter at most `‖b - a‖ / 2 ^ ⌊k / n⌋`, and the union
  of the listed boxes, all of which have a feasible point, tends to the set of global minimizers in
  the Hausdorff distance. The theorems of `ConvexAnalysis.BranchAndBound.IsCutoffList` cover the
  other forms of the list.
* `ConvexAnalysis.BranchAndBound.isInclusionFunction_naturalInclusion`,
  `ConvexAnalysis.BranchAndBound.isInclusionIsotone_naturalInclusion`,
  `ConvexAnalysis.BranchAndBound.exists_hasWidthModulus_naturalInclusion`,
  `ConvexAnalysis.BranchAndBound.exists_hasWidthOrder_naturalInclusion`: the natural interval
  extension is an isotone inclusion function with a modulus in the width form, and of order `1`
  if the arguments of square roots stay away from `0`;
  `ConvexAnalysis.BranchAndBound.isInclusionFunction_meanValueInclusion`,
  `ConvexAnalysis.BranchAndBound.hasInclusionOrder_meanValueInclusion`,
  `ConvexAnalysis.BranchAndBound.isInclusionIsotone_meanValueInclusion`: the mean value form is an
  inclusion function of order `2` in the endpoint form, isotone if the derivative enclosures
  are.
* `ConvexAnalysis.BranchAndBound.IsInclusionFunction.mem_of_le`,
  `ConvexAnalysis.BranchAndBound.isInclusionFunction_of_box`,
  `ConvexAnalysis.BranchAndBound.isInclusionIsotone_of_box`: the bridge between boxes as pairs of
  corners and boxes as interval vectors `ι → NonemptyInterval ℝ`.

## Implementation notes

* Terms. An inclusion function in the sense here is what the fundamental theorem of interval
  analysis gives for an inclusion isotone interval extension
  ([Moore–Kearfott–Cloud, Theorem 5.1][MooreKearfottCloud2009]; interval extensions are their
  Definition 5.3); the term is that of Ratschek and Rokne. Their books are not available here and
  are cited for the topic only.
* Order. The order can be measured by the excess width `w (F B) - w (f (B))`
  ([Moore–Kearfott–Cloud, Definition 6.4][MooreKearfottCloud2009]) or by the distance
  `max (|f_min - (F B).fst|, |f_max - (F B).snd|)` of (6.3) there; the two agree up to a factor
  `2`. The endpoint form `ConvexAnalysis.BranchAndBound.HasInclusionModulus` is the distance form
  when `f` attains its extrema on the box, and the form in which the library has the mean value
  form (`ConvexAnalysis.IntervalArith.exists_le_fst_meanValueForm`,
  `ConvexAnalysis.IntervalArith.exists_snd_meanValueForm_le`). The width form implies the
  endpoint form (`ConvexAnalysis.BranchAndBound.HasWidthModulus.hasInclusionModulus`); for an
  inclusion function and `α > 1` the width order forces `f` to be constant on the box, so it is
  used with `α ≤ 1`. Only the lower endpoint matters for the lower bounds; the upper endpoint
  gives the upper bounds of the cut-off test. The convergence theorems take a modulus `ω → 0`;
  only the rates and the iteration bound take `C` and `α`. The predicates are structures, and
  the orders are abbreviations of the moduli `C t ^ α`.
* Boxes. A box is a pair of corners `B : (ι → ℝ) × (ι → ℝ)`, as in
  `ConvexAnalysis.BranchAndBound.IsBoxRelaxation`, with the sup norm, so the width of `B` is
  `‖B.2 - B.1‖ = diam (Icc B.1 B.2)`. The conditions are asked only on subboxes of `Icc a b`, so
  `F` may be anything outside; `ConvexAnalysis.BranchAndBound.naturalInclusion` takes the point
  interval `0` where the evaluation fails.
* Best-first versus breadth-first. In the best-first method only the leading boxes converge to
  the minimizers. A box that is never selected and never deleted by the cut-off rule has a lower
  bound equal to the minimum (`ConvexAnalysis.BranchAndBound.IsRun.bound_eq_of_eventually_mem`:
  the bounds of the leading boxes rise to the minimum, the incumbent values fall to it), and such
  a box may contain no minimizer
  (`ConvexAnalysis.BranchAndBound.exists_isRun_not_tendsto_hausdorffDist`). The breadth-first list
  splits every box of a generation, so all boxes shrink, and the cut-off test removes those whose
  lower bound stays above the minimum. Moore, Kearfott and Cloud state after Algorithm 11.1 that
  the remaining boxes contain all feasible global minimizers; the convergence in the Hausdorff
  distance is proved here from first principles. Test 2 of Algorithm 11.1 defines the upper bound
  `UF*` from enclosures of point values `F (m (X))`, while the algorithm updates it with the upper
  endpoint of the enclosure on a box `X₁` whose center is feasible; both are upper bounds of the
  minimum, and `ConvexAnalysis.BranchAndBound.cutoffUpper` allows any upper bounds `u q` of the
  feasible nodes, here the upper endpoints. The update box by box is covered by
  `ConvexAnalysis.BranchAndBound.IsCutoffList`.
* Rates. The rate and the iteration bound are those of
  `ConvexAnalysis.BranchAndBound.IsRun.sub_bound_le_rpow` and
  `ConvexAnalysis.BranchAndBound.IsRun.exists_lt_incumbent_sub_bound_le_rpow`. The convergence
  speed of the Moore–Skelboe algorithm is treated by Ratschek and Rokne
  ([Ratschek–Rokne][RatschekRokne1988]); no copy was available, so the statements here are proved
  from first principles and cite the book for the topic only, without theorem numbers. The same
  holds for the algorithm of Ichida and Fujii, whose selection details are not formalized. The
  rate `ConvexAnalysis.BranchAndBound.sub_inclusionBound_le` for the endpoint form needs
  `D = Icc a b`, since the point that the endpoint form provides need not be feasible; no
  iteration bound is claimed for the endpoint form (in particular none of order `2` for the mean
  value form), since the stopping test uses the values at the evaluated points, which the
  endpoint form does not control.
* Instances. `ConvexAnalysis.BranchAndBound.inclusionBound` of the natural extension and of the
  mean value form are `ConvexAnalysis.BranchAndBound.intervalBound` and
  `ConvexAnalysis.BranchAndBound.meanValueBound`
  (`ConvexAnalysis.BranchAndBound.inclusionBound_naturalInclusion`,
  `ConvexAnalysis.BranchAndBound.inclusionBound_meanValueInclusion`), so the convergence theorems
  there (`ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_interval`,
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_meanValue`) and here are about the same
  method.
* Left out: the deletion of boxes that contain no global minimizer (monotonicity test, interval
  Newton test on interior boxes), which needs a run whose deletion rule is not that of
  `ConvexAnalysis.BranchAndBound.IsRun` (for breadth-first lists,
  `ConvexAnalysis.BranchAndBound.IsCutoffList` admits it), and constrained problems beyond a
  closed feasible subset of the box.
* Searches on 2026-12-16: Mathlib has `Metric.infDist`, `Metric.hausdorffDist`,
  `NonemptyInterval` and the `inclusion` tactic (interval arithmetic for numerical goals), and
  nothing on inclusion functions as objects, their order, or interval branch and bound. No pull
  request (any state) matches "inclusion function", "interval branch and bound", "Moore Skelboe",
  "branch and bound" or "global optimization"; those for "Hausdorff distance" are general metric
  lemmas. optlib has no interval methods, and a text search of the version branches of ReasBook
  (2026-12-26) found none.

## References

* [R. E. Moore, R. B. Kearfott, M. J. Cloud, *Introduction to Interval
  Analysis*][MooreKearfottCloud2009], SIAM, 2009, Definitions 5.3, 5.4, 6.1, 6.4, Theorem 5.1,
  (6.3), Section 6.4 (Algorithm 6.1) and Section 11.2.1 (Algorithm 11.1).
* [S. Skelboe, *Computation of rational interval functions*][Skelboe1974], BIT 14 (1974), 87–95.
* [K. Ichida, Y. Fujii, *An interval arithmetic method for global optimization*][IchidaFujii1979],
  Computing 23 (1979), 85–97.
* [H. Ratschek, J. Rokne, *Computer Methods for the Range of Functions*][RatschekRokne1984], Ellis
  Horwood, 1984.
* [H. Ratschek, J. Rokne, *New Computer Methods for Global Optimization*][RatschekRokne1988], Ellis
  Horwood, 1988.

## Tags

interval arithmetic, inclusion function, order of an inclusion function, interval branch and
bound, Moore–Skelboe algorithm, cut-off test, global optimization, Hausdorff distance, rate of
convergence, mean value form
-/

@[expose] public section

open Set Function Filter Topology Metric

namespace ConvexAnalysis

namespace BranchAndBound

open IntervalArith Box

section Inclusion

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {a b : ι → ℝ}
  {F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ} {C α : ℝ} {ω : ℝ → ℝ}

/-- `F` is an **inclusion function** of `f` on the box `Icc a b`: for every subbox `Icc B.1 B.2`
of `Icc a b` (with `B.1 ≤ B.2`), the interval `F B` contains the values of `f` on it. This is the
conclusion of the fundamental theorem of interval analysis
([Moore–Kearfott–Cloud, Theorem 5.1][MooreKearfottCloud2009]) for inclusion isotone interval
extensions; the term is that of Ratschek and Rokne ([Ratschek–Rokne][RatschekRokne1984]). -/
structure IsInclusionFunction (f : (ι → ℝ) → ℝ) (a b : ι → ℝ)
    (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ) : Prop where
  /-- The values of `f` on a box lie in its interval. -/
  mem : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
    ∀ y ∈ Icc B.1 B.2, f y ∈ F B

/-- The inclusion function `F` is **inclusion isotone** on `Icc a b`
([Moore–Kearfott–Cloud, Definition 5.4][MooreKearfottCloud2009]): a subbox `B'` of a subbox `B` of
`Icc a b` has `F B' ≤ F B` in the order of `NonemptyInterval ℝ`, i.e. `F B' ⊆ F B`. -/
structure IsInclusionIsotone (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ) (a b : ι → ℝ) :
    Prop where
  /-- The interval of a subbox lies in that of the box. -/
  le : ∀ B B' : (ι → ℝ) × (ι → ℝ), B'.1 ≤ B'.2 → Icc B'.1 B'.2 ⊆ Icc B.1 B.2 →
    Icc B.1 B.2 ⊆ Icc a b → F B' ≤ F B

/-- The inclusion function `F` of `f` has the **modulus `ω`** on `Icc a b`, in the endpoint form:
on every subbox `B` of width `w = ‖B.2 - B.1‖`, some value of `f` is at most `(F B).fst + ω w`,
and some value is at least `(F B).snd - ω w`. If `f` attains its extrema on the box, this says
that the distance `max (|min f - (F B).fst|, |max f - (F B).snd|)` of the range of `f` from `F B`,
the distance (6.3) of [Moore–Kearfott–Cloud, Section 6.1][MooreKearfottCloud2009], is at most
`ω w`. The convergence theorems need only `ω t → 0`; the rates take
`ConvexAnalysis.BranchAndBound.HasInclusionOrder`. -/
structure HasInclusionModulus (f : (ι → ℝ) → ℝ) (a b : ι → ℝ)
    (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ) (ω : ℝ → ℝ) : Prop where
  /-- The lower endpoint is within `ω w` of a value of `f`. -/
  exists_le_fst : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
    ∃ y ∈ Icc B.1 B.2, f y ≤ (F B).fst + ω ‖B.2 - B.1‖
  /-- The upper endpoint is within `ω w` of a value of `f`. -/
  exists_snd_le : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
    ∃ y ∈ Icc B.1 B.2, (F B).snd - ω ‖B.2 - B.1‖ ≤ f y

/-- The inclusion function `F` of `f` has **order `α` with constant `C`** on `Icc a b`, in the
endpoint form: the modulus `C t ^ α`. The excess width `w (F B) - w (f (B))` of
[Moore–Kearfott–Cloud, Definition 6.4][MooreKearfottCloud2009] and the distance (6.3) agree up to
a factor `2`: for an inclusion function of a function that attains its extrema on the box, this
order implies excess width at most `2 C w ^ α` and follows from excess width at most `C w ^ α`.
Ratschek and Rokne measure the order of inclusion functions in these terms
([Ratschek–Rokne][RatschekRokne1984]). For `α > 0` the modulus tends to `0`:
`(tendsto_id.rpow_const_nhds_zero hα).const_mul C`, after `mul_zero`. -/
abbrev HasInclusionOrder (f : (ι → ℝ) → ℝ) (a b : ι → ℝ)
    (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ) (C α : ℝ) : Prop :=
  HasInclusionModulus f a b F fun t ↦ C * t ^ α

/-- The inclusion function `F` has the **modulus `ω` in the width form** on `Icc a b`:
`(F B).length ≤ ω w` on every subbox of width `w = ‖B.2 - B.1‖`. -/
structure HasWidthModulus (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ) (a b : ι → ℝ)
    (ω : ℝ → ℝ) : Prop where
  /-- The width of the interval is at most `ω` of the width of the box. -/
  length_le : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
    (F B).length ≤ ω ‖B.2 - B.1‖

/-- The inclusion function `F` has **order `α` with constant `C` in the width form** on `Icc a b`:
`(F B).length ≤ C w ^ α`. For `α = 1` this is the Lipschitz interval extension of
[Moore–Kearfott–Cloud, Definition 6.1][MooreKearfottCloud2009]. For an inclusion function of a
function that is not constant on the box it needs `α ≤ 1`. -/
abbrev HasWidthOrder (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ) (a b : ι → ℝ) (C α : ℝ) :
    Prop :=
  HasWidthModulus F a b fun t ↦ C * t ^ α

/-- The width form of the modulus implies the endpoint form, with the same modulus. -/
theorem HasWidthModulus.hasInclusionModulus (hF : IsInclusionFunction f a b F)
    (hw : HasWidthModulus F a b ω) : HasInclusionModulus f a b F ω where
  exists_le_fst B hB hBab := by
    have h := hF.mem B hB hBab B.1 (left_mem_Icc.2 hB)
    refine ⟨B.1, left_mem_Icc.2 hB, ?_⟩
    have := hw.length_le B hB hBab
    rw [NonemptyInterval.length] at this
    linarith [h.2]
  exists_snd_le B hB hBab := by
    have h := hF.mem B hB hBab B.1 (left_mem_Icc.2 hB)
    refine ⟨B.1, left_mem_Icc.2 hB, ?_⟩
    have := hw.length_le B hB hBab
    rw [NonemptyInterval.length] at this
    linarith [h.1]

omit [Fintype ι] in
/-- **Bridge to interval vectors**: an inclusion function on pairs of corners encloses the values
of `f` on every subbox `X ≤ ofCorners a b` given as an interval vector, through the corners of
`X`. -/
theorem IsInclusionFunction.mem_of_le (hF : IsInclusionFunction f a b F) (hab : a ≤ b)
    {X : ι → NonemptyInterval ℝ} (hX : X ≤ ofCorners a b) {x : ι → ℝ} (hx : x ∈ box X) :
    f x ∈ F (fun i ↦ (X i).fst, fun i ↦ (X i).snd) :=
  hF.mem (fun i ↦ (X i).fst, fun i ↦ (X i).snd) (fun i ↦ (X i).fst_le_snd)
    ((box_mono hX).trans (box_ofCorners hab).subset) x hx

omit [Fintype ι] in
/-- **Bridge from interval vectors**: a function `G` on interval vectors that encloses the values
of `f` on every subbox of `ofCorners a b` gives an inclusion function on pairs of corners. -/
theorem isInclusionFunction_of_box {G : (ι → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    (h : ∀ X ≤ ofCorners a b, ∀ x ∈ box X, f x ∈ G X) :
    IsInclusionFunction f a b fun B ↦ G (ofCorners B.1 B.2) where
  mem _ hB hBab _ hy := h _ (ofCorners_mono hB hBab) _ ((box_ofCorners hB).symm ▸ hy)

omit [Fintype ι] in
/-- **Bridge from interval vectors**: a function `G` on interval vectors that is monotone on the
subboxes of `ofCorners a b` gives an inclusion isotone inclusion function on pairs of corners. -/
theorem isInclusionIsotone_of_box {G : (ι → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    (h : ∀ X Y, X ≤ Y → Y ≤ ofCorners a b → G X ≤ G Y) :
    IsInclusionIsotone (fun B ↦ G (ofCorners B.1 B.2)) a b where
  le B B' hB' hsub hBab := by
    have hB : B.1 ≤ B.2 := ((Icc_subset_Icc_iff hB').1 hsub).1.trans
      (hB'.trans ((Icc_subset_Icc_iff hB').1 hsub).2)
    exact h _ _ (ofCorners_mono hB' hsub) (ofCorners_mono hB hBab)

variable [Nonempty ι] [DecidableEq ι]

/-- The **lower bound of an inclusion function** on the bisection tree: the lower endpoint of
`F` on the box of node `p` of `ConvexAnalysis.Box.bisectionTree a b`. -/
noncomputable def inclusionBound (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ) (a b : ι → ℝ)
    (p : List Bool) : ℝ :=
  (F (bisectionTree a b p)).fst

/-- The **upper bound of an inclusion function** on the bisection tree: the upper endpoint of
`F` on the box of node `p`. -/
noncomputable def inclusionUpperBound (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ)
    (a b : ι → ℝ) (p : List Bool) : ℝ :=
  (F (bisectionTree a b p)).snd

/-- The values of `f` on the box of a node lie between the endpoints of the inclusion
function. -/
theorem mem_Icc_inclusionBound (hF : IsInclusionFunction f a b F) (hab : a ≤ b) (p : List Bool)
    {y : ι → ℝ} (hy : y ∈ bisectionSet a b p) :
    f y ∈ Icc (inclusionBound F a b p) (inclusionUpperBound F a b p) :=
  hF.mem _ (bisectionTree_fst_le_snd hab p) (bisectionSet_subset hab p) y hy

/-- The lower endpoints of an inclusion function are lower bounds on every feasible set. -/
theorem isLowerBound_inclusionBound {D : Set (ι → ℝ)} (hF : IsInclusionFunction f a b F)
    (hab : a ≤ b) : IsLowerBound D f (bisectionSet a b) (inclusionBound F a b) :=
  fun p _ hy ↦ (mem_Icc_inclusionBound hF hab p hy.1).1

/-- The lower endpoints of an isotone inclusion function do not decrease from a node to its
children. -/
theorem inclusionBound_le_cons (hiso : IsInclusionIsotone F a b) (hab : a ≤ b) (p : List Bool)
    (c : Bool) : inclusionBound F a b p ≤ inclusionBound F a b (c :: p) :=
  (hiso.le _ _ (bisectionTree_fst_le_snd hab _)
    ((isSubdivision_bisectionSet hab).subset_parent p c) (bisectionSet_subset hab p)).1

/-- The upper endpoints of an isotone inclusion function do not increase from a node to its
children. -/
theorem inclusionUpperBound_cons_le (hiso : IsInclusionIsotone F a b) (hab : a ≤ b)
    (p : List Bool) (c : Bool) : inclusionUpperBound F a b (c :: p) ≤ inclusionUpperBound F a b p :=
  (hiso.le _ _ (bisectionTree_fst_le_snd hab _)
    ((isSubdivision_bisectionSet hab).subset_parent p c) (bisectionSet_subset hab p)).2

/-- **Consistency of the lower endpoints**: for an inclusion function with a modulus `ω → 0` of a
function continuous on the box, the lower endpoints are consistent lower bounds on every feasible
set `D`. -/
theorem isConsistent_inclusionBound {D : Set (ι → ℝ)} (hF : IsInclusionFunction f a b F)
    (hmod : HasInclusionModulus f a b F ω) (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    IsConsistent D f (bisectionSet a b) (inclusionBound F a b) := by
  refine (isLowerBound_inclusionBound hF hab).isConsistent_of_uniformContinuousOn
    (IsCompact.uniformContinuousOn_of_continuous isCompact_Icc hf)
    (fun p ↦ inter_subset_left.trans (bisectionSet_subset hab p)) hω fun p _ _ c hc ↦ ?_
  obtain ⟨y, hy, hfy⟩ := hmod.exists_le_fst _ (bisectionTree_fst_le_snd hab p)
    (bisectionSet_subset hab p)
  have := hc y ⟨hy, bisectionSet_subset hab p hy⟩
  rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab p)]
  rw [inclusionBound]
  linarith

/-- **Consistency of the upper endpoints**: for an inclusion function with a modulus `ω → 0` of a
function continuous on the box, the upper endpoints tend to the values of `f` from above (the
negated upper endpoints are consistent bounds of `-f`). -/
theorem isConsistent_neg_inclusionUpperBound {D : Set (ι → ℝ)} (hF : IsInclusionFunction f a b F)
    (hmod : HasInclusionModulus f a b F ω) (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    IsConsistent D (fun y ↦ -f y) (bisectionSet a b) fun p ↦ -inclusionUpperBound F a b p := by
  refine IsLowerBound.isConsistent_of_uniformContinuousOn (E := Icc a b)
    (fun p y hy ↦ neg_le_neg (mem_Icc_inclusionBound hF hab p hy.1).2)
    (IsCompact.uniformContinuousOn_of_continuous isCompact_Icc hf.neg)
    (fun p ↦ inter_subset_left.trans (bisectionSet_subset hab p)) hω fun p _ _ c hc ↦ ?_
  obtain ⟨y, hy, hfy⟩ := hmod.exists_snd_le _ (bisectionTree_fst_le_snd hab p)
    (bisectionSet_subset hab p)
  have := hc y ⟨hy, bisectionSet_subset hab p hy⟩
  rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab p)]
  rw [inclusionUpperBound]
  linarith

end Inclusion

section MooreSkelboe

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {a b : ι → ℝ}
  {F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ} {C α : ℝ} {D : Set (ι → ℝ)} {ω : ℝ → ℝ}

/-- **Inclusion functions as box relaxations**: the lower endpoint of an inclusion function with
the modulus `ω'` is a box relaxation (constant on each box) with gap `ω t + ω' t`, if `ω` is a
modulus of continuity of `f` on the box. So the theorems on
`ConvexAnalysis.BranchAndBound.relaxationBoxBound` apply, with
`ConvexAnalysis.BranchAndBound.relaxationBoxBound_const`. -/
theorem IsInclusionFunction.isBoxRelaxation (hF : IsInclusionFunction f a b F) {ω' : ℝ → ℝ}
    (hmod : HasInclusionModulus f a b F ω')
    (hω : ∀ t, ∀ y ∈ Icc a b, ∀ y' ∈ Icc a b, ‖y - y'‖ ≤ t → f y - f y' ≤ ω t) :
    IsBoxRelaxation f a b (fun B _ ↦ (F B).fst) fun t ↦ ω t + ω' t where
  le B hB hBab y hy := (hF.mem B hB hBab y hy).1
  sub_le B hB hBab y hy := by
    obtain ⟨y₀, hy₀, hfy₀⟩ := hmod.exists_le_fst B hB hBab
    have hd : ‖y - y₀‖ ≤ ‖B.2 - B.1‖ := by
      rw [← dist_eq_norm, ← diam_Icc_eq_norm_sub hB]
      exact dist_le_diam_of_mem isCompact_Icc.isBounded hy hy₀
    have := hω _ y (hBab hy) y₀ (hBab hy₀) hd
    linarith

/-- **Inclusion functions in the width form as box relaxations**: the lower endpoint of an
inclusion function with the modulus `ω` in the width form is a box relaxation with gap `ω`; no
modulus of continuity of `f` is needed. -/
theorem HasWidthModulus.isBoxRelaxation (hF : IsInclusionFunction f a b F)
    (hw : HasWidthModulus F a b ω) : IsBoxRelaxation f a b (fun B _ ↦ (F B).fst) ω where
  le B hB hBab y hy := (hF.mem B hB hBab y hy).1
  sub_le B hB hBab y hy := by
    have h1 := (hF.mem B hB hBab y hy).2
    have h2 := hw.length_le B hB hBab
    rw [NonemptyInterval.length] at h2
    show f y - (F B).fst ≤ _
    linarith

omit [Fintype ι] in
/-- The relaxation bound of a relaxation that is constant on each box is that constant, on boxes
with a feasible point. -/
theorem relaxationBoxBound_const (g : (ι → ℝ) × (ι → ℝ) → ℝ) {B : (ι → ℝ) × (ι → ℝ)}
    (hne : (Icc B.1 B.2 ∩ D).Nonempty) : relaxationBoxBound D (fun B _ ↦ g B) B = g B := by
  rw [relaxationBoxBound, hne.image_const, csInf_singleton]

variable [Nonempty ι] [DecidableEq ι] {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool}
  {x : ℕ → ι → ℝ}

/-- **The Moore–Skelboe algorithm with an inclusion function** (best-first, Algorithm 6.1 of
[Moore–Kearfott–Cloud, Section 6.4][MooreKearfottCloud2009]; [Skelboe1974]): for a run on the
bisection tree of `Icc a b` with the lower endpoints of an inclusion function with a modulus
`ω → 0` as bounds, a closed feasible set `D ⊆ Icc a b` and `f` continuous on the box, `f` has a
minimizer `z` on `D`, the lower endpoints of the leading boxes and the least upper endpoint so far
enclose `f z`, and the lower endpoints, the upper endpoints of the leading boxes, the least upper
endpoint and the incumbent values all tend to `f z`. -/
theorem exists_isMinOn_and_tendsto_inclusion
    (h : IsRun D f (bisectionSet a b) (inclusionBound F a b) P sel x)
    (hF : IsInclusionFunction f a b F) (hmod : HasInclusionModulus f a b F ω)
    (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ z ∈ D, IsMinOn f D z ∧
      (∀ k, inclusionBound F a b (sel k) ≤ f z ∧
        f z ≤ bestValue (inclusionUpperBound F a b) sel k) ∧
      Tendsto (fun k ↦ inclusionBound F a b (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (fun k ↦ inclusionUpperBound F a b (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (bestValue (inclusionUpperBound F a b) sel) atTop (𝓝 (f z)) ∧
      Tendsto (bestValue f x) atTop (𝓝 (f z)) := by
  have hS := (isSubdivision_bisectionSet hab).mono hD
  have hex := isExhaustive_bisectionSet hab
  have hβ : IsLowerBound D f (bisectionSet a b) (inclusionBound F a b) :=
    isLowerBound_inclusionBound hF hab
  have hc := isConsistent_inclusionBound (D := D) hF hmod hω hab hf
  obtain ⟨z, hz, hmin, hb, hinc⟩ := h.exists_isMinOn_and_tendsto hS hex hβ hc
    (isCompact_Icc.of_isClosed_subset hDc hD) (hf.mono hD).lowerSemicontinuousOn
  have hfx := h.tendsto_apply_of_isMinOn hS hex hβ hc hz hmin
  have hgap := (isConsistent_neg_inclusionUpperBound (D := D) hF hmod hω hab hf) sel x
    h.point_mem (h.tendsto_ediam hS hex)
  have hup : Tendsto (fun k ↦ inclusionUpperBound F a b (sel k)) atTop (𝓝 (f z)) := by
    have := hfx.add hgap
    simp only [neg_sub_neg, add_zero, add_sub_cancel] at this
    exact this
  have hle : ∀ k, f z ≤ bestValue (inclusionUpperBound F a b) sel k := fun k ↦ by
    obtain ⟨j, -, hj⟩ := exists_le_and_apply_eq_bestValue (inclusionUpperBound F a b) sel k
    rw [← hj]
    exact (hmin (h.point_mem j).2).trans (mem_Icc_inclusionBound hF hab _ (h.point_mem j).1).2
  refine ⟨z, hz, hmin, fun k ↦ ⟨h.bound_le hS hβ k hz, hle k⟩, hb, hup,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hle
      fun k ↦ bestValue_le le_rfl, hinc⟩

/-- **The leading boxes of the Moore–Skelboe algorithm converge to the set of global
minimizers**: under the hypotheses of
`ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_inclusion`, for every `ε > 0`,
eventually every feasible point of the selected box is within `ε` of the set of minimizers. The
other boxes need not converge
(`ConvexAnalysis.BranchAndBound.exists_isRun_not_tendsto_hausdorffDist`). -/
theorem eventually_forall_infDist_lt_inclusion
    (h : IsRun D f (bisectionSet a b) (inclusionBound F a b) P sel x)
    (hF : IsInclusionFunction f a b F) (hmod : HasInclusionModulus f a b F ω)
    (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D)
    (hf : ContinuousOn f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y ∈ bisectionSet a b (sel k) ∩ D,
      infDist y {z | z ∈ D ∧ IsMinOn f D z} < ε :=
  h.eventually_forall_infDist_lt ((isSubdivision_bisectionSet hab).mono hD)
    (isExhaustive_bisectionSet hab) (isLowerBound_inclusionBound hF hab)
    (isConsistent_inclusionBound hF hmod hω hab hf) (isCompact_Icc.of_isClosed_subset hDc hD)
    (hf.mono hD).lowerSemicontinuousOn hε

/-- **Rate of the lower bounds of the Moore–Skelboe algorithm**: for an isotone inclusion
function of order `α` on the box `D = Icc a b` in `n` dimensions and a lower bound `m` of `f`,
`m - β (sel k) ≤ C (‖b - a‖ / 2 ^ ⌊⌊log₂ (k + 1)⌋ / n⌋) ^ α
≤ C (2 ‖b - a‖) ^ α (k + 1) ^ (-α / n)`. The feasible set is the whole box because the endpoint
form of the order provides a point `y` of the box with `f y ≤ β p + C w ^ α`, which need not be
feasible for a smaller `D`; under the width form the rate holds for every
`D ⊆ Icc a b` (`ConvexAnalysis.BranchAndBound.sub_inclusionBound_le_of_hasWidthOrder`). The
convergence speed of the Moore–Skelboe algorithm is treated by Ratschek and Rokne
[RatschekRokne1988]; this form is proved from first principles. No iteration bound is claimed
for the endpoint form: the stopping test compares with the incumbent values at the evaluated
points, which the endpoint form does not control. -/
theorem sub_inclusionBound_le
    (h : IsRun (Icc a b) f (bisectionSet a b) (inclusionBound F a b) P sel x)
    (hiso : IsInclusionIsotone F a b) (hord : HasInclusionOrder f a b F C α) (hC : 0 ≤ C)
    (hα : 0 < α) (hab : a ≤ b) {m : ℝ} (hm : ∀ y ∈ Icc a b, m ≤ f y) (k : ℕ) :
    m - inclusionBound F a b (sel k) ≤
        C * (‖b - a‖ / 2 ^ (Nat.log 2 (k + 1) / Fintype.card ι)) ^ α ∧
      m - inclusionBound F a b (sel k) ≤
        C * (2 * ‖b - a‖) ^ α * ((k : ℝ) + 1) ^ (-(α / Fintype.card ι)) := by
  have hexc : ∀ p, (bisectionSet a b p ∩ Icc a b).Nonempty → ∃ y ∈ bisectionSet a b p ∩ Icc a b,
      f y - inclusionBound F a b p ≤ C * diam (bisectionSet a b p) ^ α := fun p _ ↦ by
    obtain ⟨y, hy, hfy⟩ := hord.exists_le_fst _ (bisectionTree_fst_le_snd hab p)
      (bisectionSet_subset hab p)
    refine ⟨y, ⟨hy, bisectionSet_subset hab p hy⟩, ?_⟩
    rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab p), inclusionBound]
    linarith
  have hmono : ∀ p i, (bisectionSet a b (i :: p) ∩ Icc a b).Nonempty →
      inclusionBound F a b p ≤ inclusionBound F a b (i :: p) :=
    fun p i _ ↦ inclusionBound_le_cons hiso hab p i
  exact ⟨h.sub_bound_le hab hmono (monotoneOn_mul_rpow hC hα.le) hexc hm k,
    h.sub_bound_le_rpow hab hmono hC hα hexc hm k⟩

/-- **Rate of the lower bounds for the width form**, on any feasible set `D ⊆ Icc a b`: for an
isotone inclusion function of order `α` in the width form and a lower bound `m` of `f` on `D`,
`m - β (sel k) ≤ C (‖b - a‖ / 2 ^ ⌊⌊log₂ (k + 1)⌋ / n⌋) ^ α
≤ C (2 ‖b - a‖) ^ α (k + 1) ^ (-α / n)`. -/
theorem sub_inclusionBound_le_of_hasWidthOrder
    (h : IsRun D f (bisectionSet a b) (inclusionBound F a b) P sel x)
    (hF : IsInclusionFunction f a b F) (hiso : IsInclusionIsotone F a b)
    (hw : HasWidthOrder F a b C α) (hC : 0 ≤ C) (hα : 0 < α) (hab : a ≤ b) {m : ℝ}
    (hm : ∀ y ∈ D, m ≤ f y) (k : ℕ) :
    m - inclusionBound F a b (sel k) ≤
        C * (‖b - a‖ / 2 ^ (Nat.log 2 (k + 1) / Fintype.card ι)) ^ α ∧
      m - inclusionBound F a b (sel k) ≤
        C * (2 * ‖b - a‖) ^ α * ((k : ℝ) + 1) ^ (-(α / Fintype.card ι)) := by
  have hexc : ∀ p, (bisectionSet a b p ∩ D).Nonempty → ∃ y ∈ bisectionSet a b p ∩ D,
      f y - inclusionBound F a b p ≤ C * diam (bisectionSet a b p) ^ α := fun p ⟨y, hy⟩ ↦ by
    refine ⟨y, hy, ?_⟩
    have h1 := (mem_Icc_inclusionBound hF hab p hy.1).2
    have h2 := hw.length_le _ (bisectionTree_fst_le_snd hab p) (bisectionSet_subset hab p)
    rw [NonemptyInterval.length] at h2
    rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab p)]
    rw [inclusionUpperBound] at h1
    rw [inclusionBound]
    linarith
  have hmono : ∀ p i, (bisectionSet a b (i :: p) ∩ D).Nonempty →
      inclusionBound F a b p ≤ inclusionBound F a b (i :: p) :=
    fun p i _ ↦ inclusionBound_le_cons hiso hab p i
  exact ⟨h.sub_bound_le hab hmono (monotoneOn_mul_rpow hC hα.le) hexc hm k,
    h.sub_bound_le_rpow hab hmono hC hα hexc hm k⟩

/-- **Iteration bound for interval branch and bound**: for an inclusion function of order `α` in
the width form, the stopping test `incumbent - β (sel k) ≤ ε` holds at some step
`k < max 1 (2 ^ n (C ‖b - a‖ ^ α / ε) ^ (n / α))`, and the incumbent is then `ε`-optimal. -/
theorem exists_lt_incumbent_sub_inclusionBound_le
    (h : IsRun D f (bisectionSet a b) (inclusionBound F a b) P sel x)
    (hF : IsInclusionFunction f a b F) (hw : HasWidthOrder F a b C α) (hC : 0 ≤ C)
    (hα : 0 < α) (hab : a ≤ b) (hD : D ⊆ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (k : ℝ) < max 1 ((2 : ℝ) ^ (Fintype.card ι : ℕ) *
        (C * ‖b - a‖ ^ α / ε) ^ ((Fintype.card ι : ℝ) / α)) ∧
      bestValue f x k - inclusionBound F a b (sel k) ≤ ε ∧
        ∀ y ∈ D, bestValue f x k ≤ f y + ε := by
  refine h.exists_lt_incumbent_sub_bound_le_rpow hab hD (isLowerBound_inclusionBound hF hab) hC hα
    (fun k ↦ ?_) hε
  have h1 := (mem_Icc_inclusionBound hF hab (sel k) (h.point_mem k).1).2
  have h2 := hw.length_le _ (bisectionTree_fst_le_snd hab (sel k))
    (bisectionSet_subset hab (sel k))
  rw [NonemptyInterval.length] at h2
  rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab (sel k))]
  rw [inclusionUpperBound] at h1
  rw [inclusionBound]
  linarith

/-- The upper bounds of the **breadth-first method with the cut-off test for an inclusion
function**: `ConvexAnalysis.BranchAndBound.cutoffUpper` on the bisection tree with the lower
endpoints as bounds and the upper endpoints as values, the least upper endpoint of the boxes with
a feasible point generated so far. -/
noncomputable def inclusionCutoffUpper (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ)
    (D : Set (ι → ℝ)) (a b : ι → ℝ) : ℕ → ℝ :=
  cutoffUpper D (bisectionSet a b) (inclusionBound F a b) (inclusionUpperBound F a b)

/-- The **breadth-first method with the cut-off test for an inclusion function** (Algorithm 11.1
of [Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009], with the upper bound updated
once per generation): the lists `ConvexAnalysis.BranchAndBound.cutoffNodes` on the bisection tree,
with the lower endpoints as bounds and the upper bounds
`ConvexAnalysis.BranchAndBound.inclusionCutoffUpper`. -/
noncomputable def inclusionCutoffList (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ)
    (D : Set (ι → ℝ)) (a b : ι → ℝ) : ℕ → Finset (List Bool) :=
  cutoffNodes D (bisectionSet a b) (inclusionBound F a b) (inclusionUpperBound F a b)

/-- **Convergence of the breadth-first method with the cut-off test** (Algorithm 11.1 of
[Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009]; the cut-off idea is from
[Ichida–Fujii][IchidaFujii1979]): for an inclusion function with a modulus `ω → 0` of `f`
continuous on the box and a closed nonempty feasible set `D ⊆ Icc a b`, `f` has a minimizer `z`
on `D`, the upper bounds decrease, are at least `f z` and tend to it, the feasible parts of the
boxes of every list contain all global minimizers, the boxes of generation `k` have diameter at
most `‖b - a‖ / 2 ^ ⌊k / n⌋`, and the union of the listed boxes (each with a feasible point) tends
to the set of minimizers in the Hausdorff distance. -/
theorem exists_isMinOn_and_tendsto_inclusionCutoffList (hF : IsInclusionFunction f a b F)
    (hmod : HasInclusionModulus f a b F ω) (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hDne : D.Nonempty) (hf : ContinuousOn f (Icc a b)) :
    ∃ z ∈ D, IsMinOn f D z ∧ Antitone (inclusionCutoffUpper F D a b) ∧
      (∀ k, f z ≤ inclusionCutoffUpper F D a b k) ∧
      Tendsto (inclusionCutoffUpper F D a b) atTop (𝓝 (f z)) ∧
      (∀ k, {z | z ∈ D ∧ IsMinOn f D z} ⊆
        ⋃ p ∈ inclusionCutoffList F D a b k, bisectionSet a b p ∩ D) ∧
      (∀ k, ∀ p ∈ inclusionCutoffList F D a b k,
        diam (bisectionSet a b p) ≤ ‖b - a‖ / 2 ^ (k / Fintype.card ι)) ∧
      Tendsto (fun k ↦ hausdorffDist (⋃ p ∈ inclusionCutoffList F D a b k, bisectionSet a b p)
        {z | z ∈ D ∧ IsMinOn f D z}) atTop (𝓝 0) := by
  obtain ⟨z, hz, hmin, hanti, hle, hU, hcov, hH⟩ := exists_isMinOn_and_tendsto_cutoffUpper
    ((isSubdivision_bisectionSet hab).mono hD) (isExhaustive_bisectionSet hab)
    (isLowerBound_inclusionBound hF hab) (isConsistent_inclusionBound hF hmod hω hab hf)
    (isConsistent_neg_inclusionUpperBound hF hmod hω hab hf)
    (isCompact_Icc.of_isClosed_subset hDc hD) hDne (hf.mono hD).lowerSemicontinuousOn
    fun q ⟨y, hy⟩ ↦ ⟨y, hy, (mem_Icc_inclusionBound hF hab q hy.1).2⟩
  exact ⟨z, hz, hmin, hanti, hle, hU, hcov,
    fun k p hp ↦ isCutoffList_cutoffNodes (f := f).diam_le hab hp, hH⟩

end MooreSkelboe

section Instances

variable {ι : Type*} {a b : ι → ℝ} {e : ArithExpr ι} {F₀ : NonemptyInterval ℝ}

/-- The **natural interval extension** of `e : ArithExpr ι` as an inclusion function: the interval
evaluation of `e` on the box with corners `B.1`, `B.2`, and the point interval `0` where it is not
defined. -/
noncomputable def naturalInclusion (e : ArithExpr ι) (B : (ι → ℝ) × (ι → ℝ)) :
    NonemptyInterval ℝ :=
  (e.intervalEval (ofCorners B.1 B.2)).getD (NonemptyInterval.pure 0)

/-- If the interval evaluation of `e` on `Icc a b` is defined, it is defined on every subbox, with
the value `ConvexAnalysis.BranchAndBound.naturalInclusion e B`. -/
theorem intervalEval_eq_naturalInclusion (h₀ : e.intervalEval (ofCorners a b) = some F₀)
    {B : (ι → ℝ) × (ι → ℝ)} (hB : B.1 ≤ B.2) (hBab : Icc B.1 B.2 ⊆ Icc a b) :
    e.intervalEval (ofCorners B.1 B.2) = some (naturalInclusion e B) := by
  obtain ⟨F, hF, -⟩ := ArithExpr.intervalEval_mono (ofCorners_mono hB hBab) h₀
  simp [naturalInclusion, hF]

/-- The natural interval extension is an inclusion function, if it is defined on the box. -/
theorem isInclusionFunction_naturalInclusion (h₀ : e.intervalEval (ofCorners a b) = some F₀) :
    IsInclusionFunction (fun y ↦ e.eval y) a b (naturalInclusion e) where
  mem _ hB hBab _ hy := ArithExpr.eval_mem_of_intervalEval_eq_some
    (intervalEval_eq_naturalInclusion h₀ hB hBab) ((box_ofCorners hB).symm ▸ hy)

/-- The natural interval extension is inclusion isotone, if it is defined on the box. -/
theorem isInclusionIsotone_naturalInclusion (h₀ : e.intervalEval (ofCorners a b) = some F₀) :
    IsInclusionIsotone (naturalInclusion e) a b where
  le B B' hB' hsub hBab := by
    have hB : B.1 ≤ B.2 := (Icc_subset_Icc_iff hB').1 hsub |>.1.trans (hB'.trans
      ((Icc_subset_Icc_iff hB').1 hsub).2)
    have h := intervalEval_eq_naturalInclusion h₀ hB hBab
    exact ArithExpr.le_of_intervalEval_eq_some (ofCorners_mono hB' hsub) h
      (intervalEval_eq_naturalInclusion h₀ hB' (hsub.trans hBab))

variable [Fintype ι]

/-- The natural interval extension has a **modulus `ω → 0` in the width form**, if it is defined
on the box (`ConvexAnalysis.ArithExpr.exists_length_intervalEval_le_modulus`; no condition on
square roots). -/
theorem exists_hasWidthModulus_naturalInclusion (h₀ : e.intervalEval (ofCorners a b) = some F₀) :
    ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧ HasWidthModulus (naturalInclusion e) a b ω := by
  obtain ⟨ω, hω, hlen⟩ := ArithExpr.exists_length_intervalEval_le_modulus h₀
  refine ⟨ω, hω, ⟨fun B hB hBab ↦ ?_⟩⟩
  have := hlen _ (ofCorners_mono hB hBab) _ (intervalEval_eq_naturalInclusion h₀ hB hBab)
  rwa [width_ofCorners, norm_sub_rev] at this

/-- The natural interval extension has **order `1` in the width form**, if it is defined on the
box and the arguments of the square roots stay away from `0`
(`ConvexAnalysis.ArithExpr.exists_length_intervalEval_le`). -/
theorem exists_hasWidthOrder_naturalInclusion (h₀ : e.intervalEval (ofCorners a b) = some F₀)
    (hs : e.SqrtArgPos (ofCorners a b)) :
    ∃ C, 0 ≤ C ∧ HasWidthOrder (naturalInclusion e) a b C 1 := by
  obtain ⟨C, hC, hlen⟩ := ArithExpr.exists_length_intervalEval_le h₀ hs
  refine ⟨C, hC, ⟨fun B hB hBab ↦ ?_⟩⟩
  have := hlen _ (ofCorners_mono hB hBab) _ (intervalEval_eq_naturalInclusion h₀ hB hBab)
  rwa [width_ofCorners, norm_sub_rev, ← Real.rpow_one ‖B.2 - B.1‖] at this

variable [Nonempty ι] [DecidableEq ι]

/-- The endpoints of the natural interval extension on the bisection tree are
`ConvexAnalysis.BranchAndBound.intervalBound` and
`ConvexAnalysis.BranchAndBound.intervalUpperBound` (both are `0` where the evaluation is not
defined). -/
theorem inclusionBound_naturalInclusion (e : ArithExpr ι) (a b : ι → ℝ) :
    inclusionBound (naturalInclusion e) a b = intervalBound e a b ∧
      inclusionUpperBound (naturalInclusion e) a b = intervalUpperBound e a b := by
  constructor <;> funext p <;>
    simp only [inclusionBound, inclusionUpperBound, naturalInclusion, intervalBound,
      intervalUpperBound, intervalBox] <;>
    cases e.intervalEval (ofCorners (bisectionTree a b p).1 (bisectionTree a b p).2) <;> rfl

/-- **Convergence of the breadth-first method with the cut-off test for the natural interval
extension** of `e : ArithExpr ι` on the box `Icc a b`: if the interval evaluation of `e` on
`Icc a b` is defined, `e` has a minimizer `z` on the box, the upper bounds decrease, are at least
`e z` and tend to it, every list contains all global minimizers, the boxes of generation `k` have
diameter at most `‖b - a‖ / 2 ^ ⌊k / n⌋`, and the union of the listed boxes tends to the set of
minimizers in the Hausdorff distance. The bounds are
`ConvexAnalysis.BranchAndBound.intervalBound` and
`ConvexAnalysis.BranchAndBound.intervalUpperBound`
(`ConvexAnalysis.BranchAndBound.inclusionBound_naturalInclusion`). -/
theorem exists_isMinOn_and_tendsto_intervalCutoffList (hab : a ≤ b)
    (h₀ : e.intervalEval (ofCorners a b) = some F₀) :
    ∃ z ∈ Icc a b, IsMinOn (fun x ↦ e.eval x) (Icc a b) z ∧
      Antitone (inclusionCutoffUpper (naturalInclusion e) (Icc a b) a b) ∧
      (∀ k, e.eval z ≤ inclusionCutoffUpper (naturalInclusion e) (Icc a b) a b k) ∧
      Tendsto (inclusionCutoffUpper (naturalInclusion e) (Icc a b) a b) atTop (𝓝 (e.eval z)) ∧
      (∀ k, {z | z ∈ Icc a b ∧ IsMinOn (fun x ↦ e.eval x) (Icc a b) z} ⊆
        ⋃ p ∈ inclusionCutoffList (naturalInclusion e) (Icc a b) a b k, bisectionSet a b p) ∧
      (∀ k, ∀ p ∈ inclusionCutoffList (naturalInclusion e) (Icc a b) a b k,
        diam (bisectionSet a b p) ≤ ‖b - a‖ / 2 ^ (k / Fintype.card ι)) ∧
      Tendsto (fun k ↦ hausdorffDist
        (⋃ p ∈ inclusionCutoffList (naturalInclusion e) (Icc a b) a b k, bisectionSet a b p)
        {z | z ∈ Icc a b ∧ IsMinOn (fun x ↦ e.eval x) (Icc a b) z}) atTop (𝓝 0) := by
  have hc := ArithExpr.continuousOn_eval h₀
  rw [box_ofCorners hab] at hc
  obtain ⟨ω, hω, hw⟩ := exists_hasWidthModulus_naturalInclusion h₀
  have hF := isInclusionFunction_naturalInclusion h₀
  obtain ⟨z, hz, hmin, hanti, hle, hU, hcov, hdiam, hH⟩ :=
    exists_isMinOn_and_tendsto_inclusionCutoffList hF (hw.hasInclusionModulus hF) hω hab
      subset_rfl isClosed_Icc ⟨a, left_mem_Icc.2 hab⟩ hc
  have e1 : ∀ p, bisectionSet a b p ∩ Icc a b = bisectionSet a b p :=
    fun p ↦ inter_eq_left.2 (bisectionSet_subset hab p)
  simp only [e1] at hcov
  exact ⟨z, hz, hmin, hanti, hle, hU, hcov, hdiam, hH⟩

end Instances

section MeanValue

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι → ℝ} {f : (ι → ℝ) → ℝ}
  {f' : (ι → ℝ) → StrongDual ℝ (ι → ℝ)}
  {G : (ι → NonemptyInterval ℝ) → ι → NonemptyInterval ℝ} {L : ℝ}

/-- The **mean value form** as an inclusion function: `ConvexAnalysis.IntervalArith.meanValueForm`
on the box with corners `B.1`, `B.2`, at its center, with the interval gradient `G`. -/
noncomputable def meanValueInclusion (f : (ι → ℝ) → ℝ)
    (G : (ι → NonemptyInterval ℝ) → ι → NonemptyInterval ℝ) (B : (ι → ℝ) × (ι → ℝ)) :
    NonemptyInterval ℝ :=
  meanValueForm (f (midpoint ℝ B.1 B.2)) (G (ofCorners B.1 B.2)) (ofCorners B.1 B.2)
    (midpoint ℝ B.1 B.2)

omit [Fintype ι] [DecidableEq ι] in
private theorem hasFDerivWithinAt_box (hf : ∀ x ∈ Icc a b, HasFDerivWithinAt f (f' x) (Icc a b) x)
    {B : (ι → ℝ) × (ι → ℝ)} (hB : B.1 ≤ B.2) (hBab : Icc B.1 B.2 ⊆ Icc a b) :
    ∀ x ∈ box (ofCorners B.1 B.2),
      HasFDerivWithinAt f (f' x) (box (ofCorners B.1 B.2)) x := by
  rw [box_ofCorners hB]
  exact fun x hx ↦ (hf x (hBab hx)).mono hBab

/-- The mean value form is an inclusion function if `G X` encloses the partial derivatives of `f`
on every subbox `X`. -/
theorem isInclusionFunction_meanValueInclusion
    (hf : ∀ x ∈ Icc a b, HasFDerivWithinAt f (f' x) (Icc a b) x)
    (hG : ∀ X ≤ ofCorners a b, ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G X i) :
    IsInclusionFunction f a b (meanValueInclusion f G) where
  mem _ hB hBab _ hy := mem_meanValueForm (hasFDerivWithinAt_box hf hB hBab)
    (hG _ (ofCorners_mono hB hBab)) ((box_ofCorners hB).symm ▸ Box.midpoint_mem_Icc hB)
    ((box_ofCorners hB).symm ▸ hy)

/-- The mean value form has **order `2`** in the endpoint form, with constant `n L`, if the
widths of the enclosures of the partial derivatives are at most `L` times the width of the box. -/
theorem hasInclusionOrder_meanValueInclusion
    (hf : ∀ x ∈ Icc a b, HasFDerivWithinAt f (f' x) (Icc a b) x)
    (hG : ∀ X ≤ ofCorners a b, ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G X i)
    (hGw : ∀ X ≤ ofCorners a b, ∀ i, (G X i).length ≤ L * width X) :
    HasInclusionOrder f a b (meanValueInclusion f G) (Fintype.card ι * L) 2 where
  exists_le_fst B hB hBab := by
    obtain ⟨y, hy, h⟩ := exists_le_fst_meanValueForm (hasFDerivWithinAt_box hf hB hBab)
      (hG _ (ofCorners_mono hB hBab)) ((box_ofCorners hB).symm ▸ Box.midpoint_mem_Icc hB)
      (hGw _ (ofCorners_mono hB hBab))
    refine ⟨y, (box_ofCorners hB) ▸ hy, ?_⟩
    rw [width_ofCorners, norm_sub_rev] at h
    rw [Real.rpow_two]
    exact h.trans_eq (by rw [meanValueInclusion])
  exists_snd_le B hB hBab := by
    obtain ⟨y, hy, h⟩ := exists_snd_meanValueForm_le (hasFDerivWithinAt_box hf hB hBab)
      (hG _ (ofCorners_mono hB hBab)) ((box_ofCorners hB).symm ▸ Box.midpoint_mem_Icc hB)
      (hGw _ (ofCorners_mono hB hBab))
    refine ⟨y, (box_ofCorners hB) ▸ hy, ?_⟩
    rw [width_ofCorners, norm_sub_rev] at h
    rw [Real.rpow_two]
    exact le_trans (le_of_eq (by rw [meanValueInclusion])) h

omit [Fintype ι] [DecidableEq ι] in
/-- The product of an interval `G` with an interval `Y` symmetric about `0` is symmetric, with
upper endpoint `|G| · Y.snd`. -/
private theorem mul_of_fst_eq_neg {G Y : NonemptyInterval ℝ} (hY : Y.fst = -Y.snd) :
    (mul G Y).fst = -(mag G * Y.snd) ∧ (mul G Y).snd = mag G * Y.snd := by
  have hr : 0 ≤ Y.snd := by linarith [Y.fst_le_snd]
  have hmin : ∀ g : ℝ, min (g * -Y.snd) (g * Y.snd) = -(|g| * Y.snd) := fun g ↦ by
    rcases le_total 0 g with hg | hg
    · rw [abs_of_nonneg hg, min_eq_left (by nlinarith)]; ring
    · rw [abs_of_nonpos hg, min_eq_right (by nlinarith)]; ring
  have hmax : ∀ g : ℝ, max (g * -Y.snd) (g * Y.snd) = |g| * Y.snd := fun g ↦ by
    rcases le_total 0 g with hg | hg
    · rw [abs_of_nonneg hg, max_eq_right (by nlinarith)]
    · rw [abs_of_nonpos hg, max_eq_left (by nlinarith)]; ring
  simp only [mul, hY, hmin, hmax, min_neg_neg, mag, max_mul_of_nonneg _ _ hr]
  exact ⟨trivial, trivial⟩

omit [DecidableEq ι] in
/-- The endpoints of the mean value form on a box: `f (c) ∓ ∑ i, |G i| (B.2 i - c i)`, `c` the
center. -/
private theorem meanValueInclusion_fst_snd {B : (ι → ℝ) × (ι → ℝ)} (hB : B.1 ≤ B.2) :
    (meanValueInclusion f G B).fst = f (midpoint ℝ B.1 B.2) -
        ∑ i, mag (G (ofCorners B.1 B.2) i) * (B.2 i - midpoint ℝ B.1 B.2 i) ∧
      (meanValueInclusion f G B).snd = f (midpoint ℝ B.1 B.2) +
        ∑ i, mag (G (ofCorners B.1 B.2) i) * (B.2 i - midpoint ℝ B.1 B.2 i) := by
  have hY : ∀ i, (ofCorners B.1 B.2 i - NonemptyInterval.pure (midpoint ℝ B.1 B.2 i)).fst =
      -(ofCorners B.1 B.2 i - NonemptyInterval.pure (midpoint ℝ B.1 B.2 i)).snd := fun i ↦ by
    simp only [NonemptyInterval.fst_sub, NonemptyInterval.snd_sub, NonemptyInterval.pure,
      ofCorners, min_eq_left (hB i), max_eq_right (hB i), midpoint_eq_smul_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    norm_num
    ring
  have hsnd : ∀ i, (ofCorners B.1 B.2 i - NonemptyInterval.pure (midpoint ℝ B.1 B.2 i)).snd =
      B.2 i - midpoint ℝ B.1 B.2 i := fun i ↦ by
    simp [ofCorners, max_eq_right (hB i)]
  have hf1 : ∀ i, (mul (G (ofCorners B.1 B.2) i)
      (ofCorners B.1 B.2 i - NonemptyInterval.pure (midpoint ℝ B.1 B.2 i))).fst =
      -(mag (G (ofCorners B.1 B.2) i) * (B.2 i - midpoint ℝ B.1 B.2 i)) := fun i ↦ by
    rw [(mul_of_fst_eq_neg (hY i)).1, hsnd]
  have hf2 : ∀ i, (mul (G (ofCorners B.1 B.2) i)
      (ofCorners B.1 B.2 i - NonemptyInterval.pure (midpoint ℝ B.1 B.2 i))).snd =
      mag (G (ofCorners B.1 B.2) i) * (B.2 i - midpoint ℝ B.1 B.2 i) := fun i ↦ by
    rw [(mul_of_fst_eq_neg (hY i)).2, hsnd]
  rw [meanValueInclusion, meanValueForm, NonemptyInterval.fst_add, NonemptyInterval.snd_add,
    fst_sum, snd_sum, Finset.sum_congr rfl fun i _ ↦ hf1 i, Finset.sum_congr rfl fun i _ ↦ hf2 i,
    Finset.sum_neg_distrib, ← sub_eq_add_neg]
  exact ⟨rfl, rfl⟩

/-- **The mean value form at the center is inclusion isotone** if the enclosures `G` of the
partial derivatives are monotone on the subboxes (proved here from first principles): for a
subbox `B'` of `B` with centers `c'`, `c` and
half-widths `r'`, `r`, `|c' i - c i| + r' i ≤ r i`, and the mean value theorem bounds
`|f c' - f c|` by `∑ i, |G i| |c' i - c i|`. -/
theorem isInclusionIsotone_meanValueInclusion
    (hf : ∀ x ∈ Icc a b, HasFDerivWithinAt f (f' x) (Icc a b) x)
    (hG : ∀ X ≤ ofCorners a b, ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G X i)
    (hGmono : ∀ X Y, X ≤ Y → Y ≤ ofCorners a b → G X ≤ G Y) :
    IsInclusionIsotone (meanValueInclusion f G) a b where
  le B B' hB' hsub hBab := by
    have hB : B.1 ≤ B.2 := ((Icc_subset_Icc_iff hB').1 hsub).1.trans
      (hB'.trans ((Icc_subset_Icc_iff hB').1 hsub).2)
    obtain ⟨h1, h2⟩ := (Icc_subset_Icc_iff hB').1 hsub
    have hX : ofCorners B.1 B.2 ≤ ofCorners a b := ofCorners_mono hB hBab
    have hXX : ofCorners B'.1 B'.2 ≤ ofCorners B.1 B.2 := ofCorners_mono hB' hsub
    set c := midpoint ℝ B.1 B.2
    set c' := midpoint ℝ B'.1 B'.2
    have hmid : ∀ (u v : ι → ℝ) i, midpoint ℝ u v i = (u i + v i) / 2 := fun u v i ↦ by
      simp only [midpoint_eq_smul_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      norm_num
      ring
    have hc : c ∈ box (ofCorners B.1 B.2) := (box_ofCorners hB).symm ▸ Box.midpoint_mem_Icc hB
    have hc' : c' ∈ box (ofCorners B.1 B.2) :=
      box_mono hXX ((box_ofCorners hB').symm ▸ Box.midpoint_mem_Icc hB')
    obtain ⟨z, hz, hdiff⟩ := exists_sub_eq_sum (hasFDerivWithinAt_box hf hB hBab) hc hc'
    have habs : |f c' - f c| ≤ ∑ i, mag (G (ofCorners B.1 B.2) i) * |c' i - c i| := by
      rw [hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le_mag (hG _ hX z hz i)) (abs_nonneg _)
    have hsum : ∑ i, mag (G (ofCorners B'.1 B'.2) i) * (B'.2 i - c' i) +
        ∑ i, mag (G (ofCorners B.1 B.2) i) * |c' i - c i| ≤
        ∑ i, mag (G (ofCorners B.1 B.2) i) * (B.2 i - c i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hm := mag_mono (hGmono _ _ hXX hX i)
      have hm0 := mag_nonneg (G (ofCorners B'.1 B'.2) i)
      have e1 := hmid B'.1 B'.2 i
      have e2 := hmid B.1 B.2 i
      have hr' : 0 ≤ B'.2 i - c' i := by linarith [hB' i]
      have hci : |c' i - c i| + (B'.2 i - c' i) ≤ B.2 i - c i := by
        rcases abs_cases (c' i - c i) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [h1 i, h2 i]
      have := mul_le_mul_of_nonneg_right hm hr'
      have := mul_le_mul_of_nonneg_left hci (mag_nonneg (G (ofCorners B.1 B.2) i))
      linarith
    obtain ⟨e1, e2⟩ := meanValueInclusion_fst_snd (f := f) (G := G) hB
    obtain ⟨e1', e2'⟩ := meanValueInclusion_fst_snd (f := f) (G := G) hB'
    rw [NonemptyInterval.le_def, e1, e2, e1', e2']
    have := abs_le.1 habs
    constructor <;> linarith [this.1, this.2]

/-- The lower endpoints of the mean value form on the bisection tree are
`ConvexAnalysis.BranchAndBound.meanValueBound`. -/
theorem inclusionBound_meanValueInclusion [Nonempty ι] :
    inclusionBound (meanValueInclusion f G) a b = meanValueBound f G a b := rfl

/-- **Rate of the Moore–Skelboe algorithm with the mean value form** (order `2`): on the box
`D = Icc a b` in `n` dimensions, for derivative enclosures `G` that are monotone on the subboxes
and of width at most `L` times the width of the box, and a lower bound `m` of `f`,
`m - β (sel k) ≤ n L (‖b - a‖ / 2 ^ ⌊⌊log₂ (k + 1)⌋ / n⌋) ^ 2
≤ n L (2 ‖b - a‖) ^ 2 (k + 1) ^ (-2 / n)`. -/
theorem sub_meanValueBound_le [Nonempty ι] {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool}
    {x : ℕ → ι → ℝ} (h : IsRun (Icc a b) f (bisectionSet a b) (meanValueBound f G a b) P sel x)
    (hf : ∀ x ∈ Icc a b, HasFDerivWithinAt f (f' x) (Icc a b) x)
    (hG : ∀ X ≤ ofCorners a b, ∀ x ∈ box X, ∀ i, f' x (Pi.single i 1) ∈ G X i)
    (hGmono : ∀ X Y, X ≤ Y → Y ≤ ofCorners a b → G X ≤ G Y)
    (hGw : ∀ X ≤ ofCorners a b, ∀ i, (G X i).length ≤ L * width X) (hL : 0 ≤ L) (hab : a ≤ b)
    {m : ℝ} (hm : ∀ y ∈ Icc a b, m ≤ f y) (k : ℕ) :
    m - meanValueBound f G a b (sel k) ≤
        Fintype.card ι * L * (‖b - a‖ / 2 ^ (Nat.log 2 (k + 1) / Fintype.card ι)) ^ (2 : ℝ) ∧
      m - meanValueBound f G a b (sel k) ≤
        Fintype.card ι * L * (2 * ‖b - a‖) ^ (2 : ℝ) *
          ((k : ℝ) + 1) ^ (-((2 : ℝ) / Fintype.card ι)) :=
  sub_inclusionBound_le (F := meanValueInclusion f G) h
    (isInclusionIsotone_meanValueInclusion hf hG hGmono)
    (hasInclusionOrder_meanValueInclusion hf hG hGw) (by positivity) two_pos hab hm k

end MeanValue

section Counterexample

/-- The sup norm on `Fin 1 → ℝ` is the absolute value of the coordinate. -/
private theorem norm_fin_one (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ ?_) ?_
  · rw [Subsingleton.elim i 0, Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0

/-- The inclusion function `[B.1 0 - w, B.2 0]` (`w` the width of `B`) of `y ↦ y 0` on
`Fin 1 → ℝ`, isotone and of order `1`; its lower endpoint is below the minimum on every box, by
the width of the box. -/
noncomputable def widenedInclusion (B : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : NonemptyInterval ℝ :=
  ⟨(B.1 0 - ‖B.2 - B.1‖, B.2 0), by
    have := norm_le_pi_norm (B.2 - B.1) 0
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith [neg_abs_le (B.2 0 - B.1 0)]⟩

private theorem isInclusionFunction_widenedInclusion :
    IsInclusionFunction (fun y : Fin 1 → ℝ ↦ y 0) 0 1 widenedInclusion where
  mem B _ _ y hy := by
    refine ⟨?_, hy.2 0⟩
    show B.1 0 - ‖B.2 - B.1‖ ≤ y 0
    linarith [hy.1 0, norm_nonneg (B.2 - B.1)]

private theorem isInclusionIsotone_widenedInclusion :
    IsInclusionIsotone widenedInclusion 0 1 where
  le B B' hB' hsub _ := by
    obtain ⟨h1, h2⟩ := (Icc_subset_Icc_iff hB').1 hsub
    have hB : B.1 ≤ B.2 := h1.trans (hB'.trans h2)
    have hw : ‖B'.2 - B'.1‖ ≤ ‖B.2 - B.1‖ := by
      rw [← diam_Icc_eq_norm_sub hB', ← diam_Icc_eq_norm_sub hB]
      exact diam_mono hsub isCompact_Icc.isBounded
    refine ⟨?_, h2 0⟩
    show B.1 0 - ‖B.2 - B.1‖ ≤ B'.1 0 - ‖B'.2 - B'.1‖
    linarith [h1 0]

private theorem hasWidthOrder_widenedInclusion :
    HasWidthOrder widenedInclusion 0 1 2 1 where
  length_le B _ _ := by
    have := norm_le_pi_norm (B.2 - B.1) 0
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    show B.2 0 - (B.1 0 - ‖B.2 - B.1‖) ≤ 2 * ‖B.2 - B.1‖ ^ (1 : ℝ)
    rw [Real.rpow_one]
    linarith [le_abs_self (B.2 0 - B.1 0)]

private theorem hasInclusionOrder_widenedInclusion :
    HasInclusionOrder (fun y : Fin 1 → ℝ ↦ y 0) 0 1 widenedInclusion 1 1 where
  exists_le_fst B hB _ := ⟨B.1, left_mem_Icc.2 hB, by
    show B.1 0 ≤ B.1 0 - ‖B.2 - B.1‖ + 1 * ‖B.2 - B.1‖ ^ (1 : ℝ)
    rw [Real.rpow_one]; linarith⟩
  exists_snd_le B hB _ := ⟨B.2, right_mem_Icc.2 hB, by
    show B.2 0 - 1 * ‖B.2 - B.1‖ ^ (1 : ℝ) ≤ B.2 0
    rw [Real.rpow_one]; linarith [norm_nonneg (B.2 - B.1)]⟩

/-- The bisection tree of `[0, 1]` in `Fin 1 → ℝ`: the halves of a box. -/
private theorem bisectionTree_cons (p : List Bool) (c : Bool) :
    (bisectionTree (0 : Fin 1 → ℝ) 1 (c :: p)).1 0 = (if c then
      ((bisectionTree (0 : Fin 1 → ℝ) 1 p).1 0 + (bisectionTree (0 : Fin 1 → ℝ) 1 p).2 0) / 2
      else (bisectionTree (0 : Fin 1 → ℝ) 1 p).1 0) ∧
    (bisectionTree (0 : Fin 1 → ℝ) 1 (c :: p)).2 0 = (if c then
      (bisectionTree (0 : Fin 1 → ℝ) 1 p).2 0
      else ((bisectionTree (0 : Fin 1 → ℝ) 1 p).1 0 + (bisectionTree (0 : Fin 1 → ℝ) 1 p).2 0) / 2)
    := by
  have hl : ∀ w : Fin 1 → ℝ, longestEdge w = 0 := fun _ ↦ Subsingleton.elim _ _
  cases c <;> simp [bisectionTree, bisect, hl]

private theorem bisectionTree_width (p : List Bool) :
    (bisectionTree (0 : Fin 1 → ℝ) 1 p).2 0 - (bisectionTree (0 : Fin 1 → ℝ) 1 p).1 0 =
      (1 / 2) ^ p.length := by
  induction p with
  | nil => simp [bisectionTree]
  | cons c p ih =>
    obtain ⟨h1, h2⟩ := bisectionTree_cons p c
    rw [h1, h2, List.length_cons, pow_succ]
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

private theorem bisectionTree_fst_eq_zero {p : List Bool} (hp : ∀ c ∈ p, c = false) :
    (bisectionTree (0 : Fin 1 → ℝ) 1 p).1 0 = 0 := by
  induction p with
  | nil => simp [bisectionTree]
  | cons c p ih =>
    rw [(bisectionTree_cons p c).1, hp c List.mem_cons_self]
    exact ih fun c hc ↦ hp c (List.mem_cons_of_mem _ hc)

private theorem bisectionTree_fst_nonneg (p : List Bool) :
    0 ≤ (bisectionTree (0 : Fin 1 → ℝ) 1 p).1 0 :=
  ((bisectionSet_subset zero_le_one p)
    (left_mem_Icc.2 (bisectionTree_fst_le_snd zero_le_one p))).1 0

private theorem le_bisectionTree_fst {p : List Bool} (hp : true ∈ p) :
    (1 / 2) ^ p.length ≤ (bisectionTree (0 : Fin 1 → ℝ) 1 p).1 0 := by
  induction p with
  | nil => simp at hp
  | cons c p ih =>
    have hw := bisectionTree_width p
    rw [(bisectionTree_cons p c).1, List.length_cons, pow_succ]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := ih (by simpa using hp)
      have : (1 / 2 : ℝ) ^ p.length * (1 / 2) ≤ (1 / 2) ^ p.length := by
        have := pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) p.length
        linarith
      linarith
    · simp only [↓reduceIte]
      linarith [bisectionTree_fst_nonneg p]

private theorem inclusionBound_widenedInclusion (p : List Bool) :
    inclusionBound widenedInclusion 0 1 p =
      (bisectionTree (0 : Fin 1 → ℝ) 1 p).1 0 - (1 / 2) ^ p.length := by
  have h := bisectionTree_width p
  have hn : ‖(bisectionTree (0 : Fin 1 → ℝ) 1 p).2 - (bisectionTree (0 : Fin 1 → ℝ) 1 p).1‖ =
      (1 / 2) ^ p.length := by
    rw [norm_fin_one, Pi.sub_apply, h, abs_of_nonneg (by positivity)]
  show _ - _ = _
  rw [hn]

/-- **The boxes of best-first interval branch and bound need not converge to the minimizers**:
the function `f y = y 0` on `[0, 1]` (`Fin 1 → ℝ`), with the inclusion function
`[min_B f - w(B), max_B f]`, which is isotone and of order `1` in the endpoint form and in the
width form (constant `2`); `f` is continuous. In the best-first run with the cut-off rule
(`ConvexAnalysis.BranchAndBound.bestFirstPrunedPartition`: a candidate `q` is kept if its bound is
at most the incumbent value), the boxes `[0, 2⁻ᵏ]` have the negative bounds `-2⁻ᵏ` and are
selected one after another, while the box `[1/2, 1]` has the bound `0`, the minimum itself, and
is never selected nor deleted, since the incumbent values at the centers are positive (a box that
stays has bound equal to the minimum by
`ConvexAnalysis.BranchAndBound.IsRun.bound_eq_of_eventually_mem`). So
the boxes of the partition stay at Hausdorff distance at least `1` from the set `{0}` of
minimizers, although the selected boxes converge to it
(`ConvexAnalysis.BranchAndBound.eventually_forall_infDist_lt_inclusion`). The breadth-first list
with the cut-off test converges
(`ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_inclusionCutoffList`). -/
theorem exists_isRun_not_tendsto_hausdorffDist :
    ∃ (f : (Fin 1 → ℝ) → ℝ) (F : (Fin 1 → ℝ) × (Fin 1 → ℝ) → NonemptyInterval ℝ)
      (P : ℕ → Finset (List Bool)) (sel : ℕ → List Bool) (x : ℕ → Fin 1 → ℝ),
      Continuous f ∧ IsInclusionFunction f 0 1 F ∧ IsInclusionIsotone F 0 1 ∧
      HasInclusionOrder f 0 1 F 1 1 ∧ HasWidthOrder F 0 1 2 1 ∧
      IsRun (Icc 0 1) f (bisectionSet 0 1) (inclusionBound F 0 1) P sel x ∧
      (∀ k q, q ∈ P (k + 1) ↔
        q ∈ candidates (P k) (sel k) ∧ inclusionBound F 0 1 q ≤ bestValue f x k) ∧
      {z | z ∈ Icc 0 1 ∧ IsMinOn f (Icc 0 1) z} = {0} ∧
      (∀ k, [true] ∈ P (k + 1) ∧ sel k ≠ [true]) ∧ inclusionBound F 0 1 [true] = 0 ∧
      (∀ k, 1 ≤ hausdorffDist (⋃ q ∈ P k, bisectionSet 0 1 q ∩ Icc 0 1)
        {z | z ∈ Icc 0 1 ∧ IsMinOn f (Icc 0 1) z}) ∧
      ¬ Tendsto (fun k ↦ hausdorffDist (⋃ q ∈ P k, bisectionSet 0 1 q ∩ Icc 0 1)
        {z | z ∈ Icc 0 1 ∧ IsMinOn f (Icc 0 1) z}) atTop (𝓝 0) := by
  set f : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0
  set β := inclusionBound widenedInclusion 0 1 with hβdef
  set pt : List Bool → Fin 1 → ℝ := bisectionCenter 0 1
  set P := bestFirstPrunedPartition (Icc 0 1) f (bisectionSet 0 1) β pt
  set sel := bestFirstPrunedNode (Icc 0 1) f (bisectionSet 0 1) β pt
  have hab : (0 : Fin 1 → ℝ) ≤ 1 := zero_le_one
  have hβ : IsLowerBound (Icc 0 1) f (bisectionSet 0 1) β :=
    isLowerBound_inclusionBound isInclusionFunction_widenedInclusion hab
  have h : IsRun (Icc 0 1) f (bisectionSet 0 1) β P sel fun k ↦ pt (sel k) :=
    isRun_bestFirstPruned (isSubdivision_bisectionSet hab) hβ ⟨0, left_mem_Icc.2 hab⟩
      fun p _ ↦ bisectionCenter_mem hab p
  have hfeas : ∀ q, (bisectionSet 0 1 q ∩ Icc 0 1).Nonempty := fun q ↦
    ⟨_, left_mem_Icc.2 (bisectionTree_fst_le_snd hab q),
      bisectionSet_subset hab q (left_mem_Icc.2 (bisectionTree_fst_le_snd hab q))⟩
  have hinc : ∀ k, 0 ≤ bestValue f (fun k ↦ pt (sel k)) k :=
    le_bestValue (D := Icc (0 : Fin 1 → ℝ) 1) (m := 0) (fun y hy ↦ by simpa using hy.1 0)
      fun k ↦ (h.point_mem k).2
  have hmem : ∀ k q, q ∈ P (k + 1) ↔
      q ∈ candidates (P k) (sel k) ∧ β q ≤ bestValue f (fun k ↦ pt (sel k)) k := fun k q ↦
    ⟨fun hq ↦ ⟨(mem_bestFirstPrunedPartition_succ.1 hq).1,
      (mem_bestFirstPrunedPartition_succ.1 hq).2.1⟩,
      fun hq ↦ mem_bestFirstPrunedPartition_succ.2 ⟨hq.1, hq.2, hfeas q⟩⟩
  have hrep : ∀ k, β (List.replicate k false) = -(1 / 2) ^ k := fun k ↦ by
    rw [hβdef, inclusionBound_widenedInclusion, bisectionTree_fst_eq_zero fun c hc ↦
      (List.eq_of_mem_replicate hc), List.length_replicate, zero_sub]
  have hnonneg : ∀ q, true ∈ q → 0 ≤ β q := fun q hq ↦ by
    rw [hβdef, inclusionBound_widenedInclusion]
    linarith [le_bisectionTree_fst hq]
  -- the selected boxes are `[0, 2⁻ᵏ]`
  have key : ∀ k, List.replicate k false ∈ P k ∧ sel k = List.replicate k false := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hk : List.replicate k false ∈ P k := by
        cases k with
        | zero => exact Finset.mem_singleton_self _
        | succ k =>
          refine (hmem k _).2 ⟨mem_candidates.2 (Or.inr ⟨false, ?_⟩), ?_⟩
          · rw [(ih k k.lt_succ_self).2]; rfl
          · rw [hrep]
            linarith [hinc k, pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (k + 1)]
      refine ⟨hk, ?_⟩
      have hle := h.le_of_mem k _ hk
      rw [hrep] at hle
      have hneg : β (sel k) < 0 := hle.trans_lt (by simp)
      have hall : ∀ c ∈ sel k, c = false := fun c hc ↦ by
        cases c
        · rfl
        · exact absurd (hnonneg _ hc) (not_le.2 hneg)
      have hsel : sel k = List.replicate (sel k).length false := List.eq_replicate_iff.2 ⟨rfl, hall⟩
      set j := (sel k).length
      rw [hsel, hrep] at hle
      have hjk : j ≤ k := by
        by_contra! hlt
        have : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ j := by linarith
        exact absurd ((pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 this)
          (not_le.2 hlt)
      rcases hjk.lt_or_eq with hlt | heq
      · have := h.injective_sel (hsel.trans (ih j hlt).2.symm)
        omega
      · rw [hsel, heq]
  -- the box `[1/2, 1]` stays
  have hβtrue : β [true] = 0 := by
    rw [hβdef, inclusionBound_widenedInclusion]
    have := (bisectionTree_cons [] true).1
    simp only [↓reduceIte] at this
    rw [this]
    simp [bisectionTree]
  have htrue : ∀ k, 1 ≤ k → [true] ∈ P k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      refine (hmem k _).2 ⟨mem_candidates.2 ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exact Or.inr ⟨true, by rw [(key 0).2]; rfl⟩
        · refine Or.inl ⟨fun he ↦ ?_, ih hpos⟩
          rw [(key k).2] at he
          have : true ∈ List.replicate k false := he ▸ List.mem_singleton_self true
          simp at this
      · rw [hβtrue]
        exact hinc k
  -- the minimizers
  have hM : {z | z ∈ Icc (0 : Fin 1 → ℝ) 1 ∧ IsMinOn f (Icc 0 1) z} = {0} := by
    ext z
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hz, hmin⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have h1 := hmin (left_mem_Icc.2 hab)
      have h2 := hz.1 0
      funext i
      rw [Subsingleton.elim i 0]
      simp only [mem_ofPred_eq, f, Pi.zero_apply] at h1 h2 ⊢
      linarith
    · subst hz
      exact ⟨left_mem_Icc.2 hab, isMinOn_iff.2 fun w hw ↦ by simpa [f] using hw.1 0⟩
  have hone : ∀ k, (1 : Fin 1 → ℝ) ∈ ⋃ q ∈ P k, bisectionSet 0 1 q ∩ Icc 0 1 := by
    intro k
    refine mem_biUnion (x := if k = 0 then [] else [true]) ?_ ⟨?_, right_mem_Icc.2 hab⟩
    · split_ifs with hk
      · subst hk; exact Finset.mem_singleton_self _
      · exact htrue k (Nat.one_le_iff_ne_zero.2 hk)
    · split_ifs with hk
      · exact right_mem_Icc.2 hab
      · have h1 := (bisectionTree_cons [] true).1
        have h2 := (bisectionTree_cons [] true).2
        simp only [↓reduceIte] at h1 h2
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> rw [Subsingleton.elim i 0]
        · rw [h1]; simp [bisectionTree]; norm_num
        · rw [h2]; simp [bisectionTree]
  have hdist : ∀ k, 1 ≤ hausdorffDist (⋃ q ∈ P k, bisectionSet 0 1 q ∩ Icc 0 1)
      {z | z ∈ Icc 0 1 ∧ IsMinOn f (Icc 0 1) z} := by
    intro k
    rw [hM]
    have hb : Bornology.IsBounded (⋃ q ∈ P k, bisectionSet 0 1 q ∩ Icc (0 : Fin 1 → ℝ) 1) :=
      isCompact_Icc.isBounded.subset (iUnion₂_subset fun _ _ ↦ inter_subset_right)
    calc (1 : ℝ) = infDist (1 : Fin 1 → ℝ) {0} := by
          rw [infDist_singleton, dist_eq_norm, sub_zero, norm_fin_one]; simp
      _ ≤ _ := infDist_le_hausdorffDist_of_mem (hone k)
          (hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_, hone k⟩ (singleton_nonempty _) hb
            Bornology.isBounded_singleton)
  have hnsel : ∀ k, sel k ≠ [true] := fun k he ↦ by
    have : true ∈ List.replicate k false := (key k).2 ▸ he ▸ List.mem_singleton_self true
    simp at this
  refine ⟨f, widenedInclusion, P, sel, fun k ↦ pt (sel k), continuous_apply 0,
    isInclusionFunction_widenedInclusion, isInclusionIsotone_widenedInclusion,
    hasInclusionOrder_widenedInclusion, hasWidthOrder_widenedInclusion, h, hmem, hM,
    fun k ↦ ⟨htrue (k + 1) (Nat.succ_pos k), hnsel k⟩, hβtrue, hdist, fun hlim ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  exact (hdist k).not_gt hk

end Counterexample

end BranchAndBound

end ConvexAnalysis
