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
method for an abstract inclusion function of order `α`, the setting of Ratschek and Rokne
([Ratschek–Rokne][RatschekRokne1984], [Ratschek–Rokne][RatschekRokne1988]): the rates in the
order of the inclusion function, the convergence of the boxes to the global minimizers for the
best-first method of Moore and Skelboe and for the breadth-first list with the cut-off test of
Moore, Kearfott and Cloud, and a counterexample that shows why the second is needed. The natural
interval extension of an `ConvexAnalysis.ArithExpr` (order `1`) and the mean value form
(order `2`) are instances.

## Main definitions

* `ConvexAnalysis.BranchAndBound.IsInclusionFunction f a b F`: `F B` contains `f y` for every
  subbox `Icc B.1 B.2 ⊆ Icc a b` and every `y` in it;
  `ConvexAnalysis.BranchAndBound.IsInclusionIsotone F a b`: `F B' ≤ F B` for subboxes
  `B' ⊆ B` (inclusion isotone).
* `ConvexAnalysis.BranchAndBound.HasInclusionOrder f a b F C α`: **order `α`** in the endpoint
  form: on every subbox of width `w` some value of `f` is at most `(F B).fst + C w ^ α` and some
  value is at least `(F B).snd - C w ^ α`;
  `ConvexAnalysis.BranchAndBound.HasWidthOrder F a b C α`: the width form
  `(F B).length ≤ C w ^ α`.
* `ConvexAnalysis.BranchAndBound.inclusionBound F a b`,
  `ConvexAnalysis.BranchAndBound.inclusionUpperBound F a b`: the endpoints of `F` on the boxes of
  the bisection tree `ConvexAnalysis.Box.bisectionSet a b`.
* `ConvexAnalysis.BranchAndBound.inclusionCutoffList F D a b`: the breadth-first list with the
  cut-off test for these bounds, with the upper bounds
  `ConvexAnalysis.BranchAndBound.cutoffUpper` from the upper endpoints;
  `ConvexAnalysis.BranchAndBound.intervalCutoffList e a b` for the natural interval extension of
  `e : ArithExpr ι`.
* `ConvexAnalysis.BranchAndBound.naturalInclusion e`,
  `ConvexAnalysis.BranchAndBound.meanValueInclusion f G`: the natural interval extension and the
  mean value form as inclusion functions.

## Main statements

* `ConvexAnalysis.BranchAndBound.isConsistent_inclusionBound`,
  `ConvexAnalysis.BranchAndBound.IsInclusionFunction.isBoxRelaxation`: the lower endpoints of an
  inclusion function of order `α > 0` of a continuous `f` are consistent lower bounds, and they
  are a box relaxation in the sense of `ConvexAnalysis.BranchAndBound.IsBoxRelaxation`.
* `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_inclusion`: **the Moore–Skelboe
  algorithm with an inclusion function of order `α`** (best-first, Algorithm 6.1 of
  [Moore–Kearfott–Cloud, Section 6.4][MooreKearfottCloud2009]): the lower endpoints of the leading
  boxes, their upper endpoints and the least upper endpoint so far all tend to the minimum, which
  they enclose; `ConvexAnalysis.BranchAndBound.eventually_forall_infDist_lt_inclusion`: **the
  leading boxes converge to the set of global minimizers**.
* `ConvexAnalysis.BranchAndBound.sub_inclusionBound_le`: **rate of the lower bounds** for an
  isotone inclusion function of order `α` on the box: `f* - β (sel k) = O(k ^ (-α / n))`;
  `ConvexAnalysis.BranchAndBound.exists_lt_incumbent_sub_inclusionBound_le`: **iteration bound**
  for the width form.
* `ConvexAnalysis.BranchAndBound.exists_isRun_not_tendsto_hausdorffDist`: **the other boxes of the
  best-first method need not converge**, even with deletion by the cut-off rule: an isotone
  inclusion function of order `1` of `f y = y 0` on `[0, 1]`, for which the box `[1/2, 1]` is never
  selected and never deleted.
* `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_inclusionCutoffList`,
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_intervalCutoffList`: **convergence of
  the breadth-first list with the cut-off test** (Algorithm 11.1 of
  [Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009]; the idea is from
  [Ichida–Fujii][IchidaFujii1979]): no global minimizer is lost, the upper bounds decrease to the
  minimum, the boxes of generation `k` have diameter at most `‖b - a‖ / 2 ^ ⌊k / n⌋`, and the union
  of the listed boxes tends to the set of global minimizers in the Hausdorff distance.
* `ConvexAnalysis.BranchAndBound.isInclusionFunction_naturalInclusion`,
  `ConvexAnalysis.BranchAndBound.isInclusionIsotone_naturalInclusion`,
  `ConvexAnalysis.BranchAndBound.exists_hasWidthOrder_naturalInclusion`: the natural interval
  extension is an isotone inclusion function of order `1` in the width form (square roots of
  arguments away from `0`);
  `ConvexAnalysis.BranchAndBound.isInclusionFunction_meanValueInclusion`,
  `ConvexAnalysis.BranchAndBound.hasInclusionOrder_meanValueInclusion`: the mean value form is an
  inclusion function of order `2` in the endpoint form.

## Implementation notes

* Order. Ratschek and Rokne measure the order by the excess width
  `w (F B) - w (f (B))` ([Ratschek–Rokne][RatschekRokne1984]). The endpoint form
  `ConvexAnalysis.BranchAndBound.HasInclusionOrder` is the form in which the library has the mean
  value form (`ConvexAnalysis.IntervalArith.exists_le_fst_meanValueForm`,
  `ConvexAnalysis.IntervalArith.exists_snd_meanValueForm_le`). For an inclusion function, the
  endpoint form with constant `C` implies excess width at most `2 C w ^ α`, and excess width at
  most `C w ^ α` implies the endpoint form with constant `C` when `f` attains its extrema on the
  box (for example for continuous `f`). The width form implies the endpoint form
  (`ConvexAnalysis.BranchAndBound.HasWidthOrder.hasInclusionOrder`); for an inclusion function
  and `α > 1` it forces `f` to be constant on the box, so it is used with `α ≤ 1`. Only the lower
  endpoint matters for the lower bounds; the upper endpoint gives the upper bounds of the cut-off
  test.
* Boxes. A box is a pair of corners `B : (ι → ℝ) × (ι → ℝ)`, as in
  `ConvexAnalysis.BranchAndBound.IsBoxRelaxation`, with the sup norm, so the width of `B` is
  `‖B.2 - B.1‖ = diam (Icc B.1 B.2)`. The conditions are asked only on subboxes of `Icc a b`, so
  `F` may be anything outside; `ConvexAnalysis.BranchAndBound.naturalInclusion` takes the point
  interval `0` where the evaluation fails.
* Best-first versus breadth-first. In the best-first method only the leading boxes converge to
  the minimizers; a box whose lower bound is below the minimum but above the bounds of the leading
  boxes stays in the list forever
  (`ConvexAnalysis.BranchAndBound.exists_isRun_not_tendsto_hausdorffDist`). The breadth-first list
  splits every box of a generation, so all boxes shrink, and the cut-off test removes those whose
  lower bound stays above the minimum. Moore, Kearfott and Cloud state after Algorithm 11.1 that
  the remaining boxes contain all feasible global minimizers; the convergence in the Hausdorff
  distance is proved here from first principles. Test 2 of Algorithm 11.1 defines the upper bound
  `UF*` from enclosures of point values `F (m (X))`, while the algorithm updates it with the upper
  endpoint of the enclosure on a box `X₁` whose center is feasible; both are upper bounds of the
  minimum, and `ConvexAnalysis.BranchAndBound.cutoffUpper` allows any upper bounds `u q` of the
  feasible nodes, here the upper endpoints.
* Rates. The rate and the iteration bound are those of
  `ConvexAnalysis.BranchAndBound.IsRun.sub_bound_le_rpow` and
  `ConvexAnalysis.BranchAndBound.IsRun.exists_lt_incumbent_sub_bound_le_rpow`. The convergence
  speed of the Moore–Skelboe algorithm is treated by Ratschek and Rokne
  ([Ratschek–Rokne][RatschekRokne1988]); no copy was available, so the statements here are proved
  from first principles and cite the book for the topic only, without theorem numbers. The same
  holds for the algorithm of Ichida and Fujii, whose selection details are not formalized.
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
  `ConvexAnalysis.BranchAndBound.IsRun`, and constrained problems beyond a closed feasible subset
  of the box.
* Searches on 2026-12-16: Mathlib has `Metric.infDist`, `Metric.hausdorffDist`,
  `NonemptyInterval` and the `inclusion` tactic (interval arithmetic for numerical goals), and
  nothing on inclusion functions as objects, their order, or interval branch and bound. No pull
  request (any state) matches "inclusion function", "interval branch and bound", "Moore Skelboe",
  "branch and bound" or "global optimization"; those for "Hausdorff distance" are general metric
  lemmas. optlib and ReasBook have no interval methods.

## References

* [R. E. Moore, R. B. Kearfott, M. J. Cloud, *Introduction to Interval
  Analysis*][MooreKearfottCloud2009], SIAM, 2009, Section 6.4 (Algorithm 6.1) and Section 11.2.1
  (Algorithm 11.1).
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
  {F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ} {C α : ℝ}

/-- `F` is an **inclusion function** of `f` on the box `Icc a b`: for every subbox `Icc B.1 B.2`
of `Icc a b` (with `B.1 ≤ B.2`), the interval `F B` contains the values of `f` on it
([Moore–Kearfott–Cloud, Section 6.4][MooreKearfottCloud2009]; Ratschek and Rokne
[RatschekRokne1984] use the same notion). -/
structure IsInclusionFunction (f : (ι → ℝ) → ℝ) (a b : ι → ℝ)
    (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ) : Prop where
  /-- The values of `f` on a box lie in its interval. -/
  mem : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
    ∀ y ∈ Icc B.1 B.2, f y ∈ F B

/-- The inclusion function `F` is **inclusion isotone** on `Icc a b`: a subbox `B'` of a subbox
`B` of `Icc a b` has `F B' ≤ F B` in the order of `NonemptyInterval ℝ`, i.e. `F B' ⊆ F B`. -/
def IsInclusionIsotone (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ) (a b : ι → ℝ) : Prop :=
  ∀ B B' : (ι → ℝ) × (ι → ℝ), B'.1 ≤ B'.2 → Icc B'.1 B'.2 ⊆ Icc B.1 B.2 →
    Icc B.1 B.2 ⊆ Icc a b → F B' ≤ F B

/-- The inclusion function `F` of `f` has **order `α` with constant `C`** on `Icc a b`, in the
endpoint form: on every subbox `B` of width `w = ‖B.2 - B.1‖`, some value of `f` is at most
`(F B).fst + C w ^ α`, and some value is at least `(F B).snd - C w ^ α`. For an inclusion function,
this implies Ratschek and Rokne's excess width `≤ 2 C w ^ α` ([Ratschek–Rokne][RatschekRokne1984]),
and it follows from excess width `≤ C w ^ α` when `f` attains its extrema on the box. -/
structure HasInclusionOrder (f : (ι → ℝ) → ℝ) (a b : ι → ℝ)
    (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ) (C α : ℝ) : Prop where
  /-- The lower endpoint is within `C w ^ α` of a value of `f`. -/
  exists_le_fst : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
    ∃ y ∈ Icc B.1 B.2, f y ≤ (F B).fst + C * ‖B.2 - B.1‖ ^ α
  /-- The upper endpoint is within `C w ^ α` of a value of `f`. -/
  exists_snd_le : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
    ∃ y ∈ Icc B.1 B.2, (F B).snd - C * ‖B.2 - B.1‖ ^ α ≤ f y

/-- The inclusion function `F` has **order `α` with constant `C` in the width form** on
`Icc a b`: `(F B).length ≤ C w ^ α` on every subbox of width `w = ‖B.2 - B.1‖`. For an inclusion
function of a function that is not constant on the box this needs `α ≤ 1`. -/
def HasWidthOrder (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ) (a b : ι → ℝ) (C α : ℝ) :
    Prop :=
  ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
    (F B).length ≤ C * ‖B.2 - B.1‖ ^ α

/-- The width form of the order implies the endpoint form, with the same constant. -/
theorem HasWidthOrder.hasInclusionOrder (hF : IsInclusionFunction f a b F)
    (hw : HasWidthOrder F a b C α) : HasInclusionOrder f a b F C α where
  exists_le_fst B hB hBab := by
    have h := hF.mem B hB hBab B.1 (left_mem_Icc.2 hB)
    refine ⟨B.1, left_mem_Icc.2 hB, ?_⟩
    have := hw B hB hBab
    rw [NonemptyInterval.length] at this
    linarith [h.2]
  exists_snd_le B hB hBab := by
    have h := hF.mem B hB hBab B.1 (left_mem_Icc.2 hB)
    refine ⟨B.1, left_mem_Icc.2 hB, ?_⟩
    have := hw B hB hBab
    rw [NonemptyInterval.length] at this
    linarith [h.1]

/-- `C t ^ α → 0` as `t → 0`, for `α > 0`. -/
theorem tendsto_mul_rpow_nhds_zero (C : ℝ) (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ C * t ^ α) (𝓝 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto
  rw [Real.zero_rpow hα.ne'] at h
  simpa using h.const_mul C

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
  (hiso _ _ (bisectionTree_fst_le_snd hab _)
    ((isSubdivision_bisectionSet hab).subset_parent p c) (bisectionSet_subset hab p)).1

/-- The upper endpoints of an isotone inclusion function do not increase from a node to its
children. -/
theorem inclusionUpperBound_cons_le (hiso : IsInclusionIsotone F a b) (hab : a ≤ b)
    (p : List Bool) (c : Bool) : inclusionUpperBound F a b (c :: p) ≤ inclusionUpperBound F a b p :=
  (hiso _ _ (bisectionTree_fst_le_snd hab _)
    ((isSubdivision_bisectionSet hab).subset_parent p c) (bisectionSet_subset hab p)).2

/-- **Consistency of the lower endpoints**: for an inclusion function of order `α > 0` of a
function continuous on the box, the lower endpoints are consistent lower bounds on every feasible
set `D`. -/
theorem isConsistent_inclusionBound {D : Set (ι → ℝ)} (hF : IsInclusionFunction f a b F)
    (hord : HasInclusionOrder f a b F C α) (hα : 0 < α) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    IsConsistent D f (bisectionSet a b) (inclusionBound F a b) := by
  refine (isLowerBound_inclusionBound hF hab).isConsistent_of_uniformContinuousOn
    (IsCompact.uniformContinuousOn_of_continuous isCompact_Icc hf)
    (fun p ↦ inter_subset_left.trans (bisectionSet_subset hab p))
    (tendsto_mul_rpow_nhds_zero C hα) fun p _ _ c hc ↦ ?_
  obtain ⟨y, hy, hfy⟩ := hord.exists_le_fst _ (bisectionTree_fst_le_snd hab p)
    (bisectionSet_subset hab p)
  have := hc y ⟨hy, bisectionSet_subset hab p hy⟩
  rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab p)]
  rw [inclusionBound]
  linarith

/-- **Consistency of the upper endpoints**: for an inclusion function of order `α > 0` of a
function continuous on the box, the upper endpoints tend to the values of `f` from above (the
negated upper endpoints are consistent bounds of `-f`). -/
theorem isConsistent_neg_inclusionUpperBound {D : Set (ι → ℝ)} (hF : IsInclusionFunction f a b F)
    (hord : HasInclusionOrder f a b F C α) (hα : 0 < α) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    IsConsistent D (fun y ↦ -f y) (bisectionSet a b) fun p ↦ -inclusionUpperBound F a b p := by
  refine IsLowerBound.isConsistent_of_uniformContinuousOn (E := Icc a b)
    (fun p y hy ↦ neg_le_neg (mem_Icc_inclusionBound hF hab p hy.1).2)
    (IsCompact.uniformContinuousOn_of_continuous isCompact_Icc hf.neg)
    (fun p ↦ inter_subset_left.trans (bisectionSet_subset hab p))
    (tendsto_mul_rpow_nhds_zero C hα) fun p _ _ c hc ↦ ?_
  obtain ⟨y, hy, hfy⟩ := hord.exists_snd_le _ (bisectionTree_fst_le_snd hab p)
    (bisectionSet_subset hab p)
  have := hc y ⟨hy, bisectionSet_subset hab p hy⟩
  rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab p)]
  rw [inclusionUpperBound]
  linarith

end Inclusion

section MooreSkelboe

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {a b : ι → ℝ}
  {F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ} {C α : ℝ} {D : Set (ι → ℝ)}

/-- **Inclusion functions as box relaxations**: the lower endpoint of an inclusion function of
order `α` is a box relaxation (constant on each box) with gap `ω t + C t ^ α`, if `ω` is a modulus
of continuity of `f` on the box. So the theorems on
`ConvexAnalysis.BranchAndBound.relaxationBoxBound` apply, with
`ConvexAnalysis.BranchAndBound.relaxationBoxBound_const`. -/
theorem IsInclusionFunction.isBoxRelaxation (hF : IsInclusionFunction f a b F)
    (hord : HasInclusionOrder f a b F C α) {ω : ℝ → ℝ}
    (hω : ∀ t, ∀ y ∈ Icc a b, ∀ y' ∈ Icc a b, ‖y - y'‖ ≤ t → f y - f y' ≤ ω t) :
    IsBoxRelaxation f a b (fun B _ ↦ (F B).fst) fun t ↦ ω t + C * t ^ α where
  le B hB hBab y hy := (hF.mem B hB hBab y hy).1
  sub_le B hB hBab y hy := by
    obtain ⟨y₀, hy₀, hfy₀⟩ := hord.exists_le_fst B hB hBab
    have hd : ‖y - y₀‖ ≤ ‖B.2 - B.1‖ := by
      rw [← dist_eq_norm, ← diam_Icc_eq_norm_sub hB]
      exact dist_le_diam_of_mem isCompact_Icc.isBounded hy hy₀
    have := hω _ y (hBab hy) y₀ (hBab hy₀) hd
    linarith

omit [Fintype ι] in
/-- The relaxation bound of a relaxation that is constant on each box is that constant, on boxes
with a feasible point. -/
theorem relaxationBoxBound_const (g : (ι → ℝ) × (ι → ℝ) → ℝ) {B : (ι → ℝ) × (ι → ℝ)}
    (hne : (Icc B.1 B.2 ∩ D).Nonempty) : relaxationBoxBound D (fun B _ ↦ g B) B = g B := by
  rw [relaxationBoxBound, hne.image_const, csInf_singleton]

variable [Nonempty ι] [DecidableEq ι] {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool}
  {x : ℕ → ι → ℝ}

/-- **The Moore–Skelboe algorithm with an inclusion function of order `α`** (best-first,
Algorithm 6.1 of [Moore–Kearfott–Cloud, Section 6.4][MooreKearfottCloud2009]; [Skelboe1974]): for
a run on the bisection tree of `Icc a b` with the lower endpoints as bounds, a closed feasible set
`D ⊆ Icc a b` and `f` continuous on the box, `f` has a minimizer `z` on `D`, the lower endpoints
of the leading boxes and the least upper endpoint so far enclose `f z`, and the lower endpoints,
the upper endpoints of the leading boxes, the least upper endpoint and the incumbent values all
tend to `f z`. -/
theorem exists_isMinOn_and_tendsto_inclusion
    (h : IsRun D f (bisectionSet a b) (inclusionBound F a b) P sel x)
    (hF : IsInclusionFunction f a b F) (hord : HasInclusionOrder f a b F C α) (hα : 0 < α)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hf : ContinuousOn f (Icc a b)) :
    ∃ z ∈ D, IsMinOn f D z ∧
      (∀ k, inclusionBound F a b (sel k) ≤ f z ∧
        f z ≤ incumbent (inclusionUpperBound F a b) sel k) ∧
      Tendsto (fun k ↦ inclusionBound F a b (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (fun k ↦ inclusionUpperBound F a b (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent (inclusionUpperBound F a b) sel) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f x) atTop (𝓝 (f z)) := by
  have hS := (isSubdivision_bisectionSet hab).mono hD
  have hex := isExhaustive_bisectionSet hab
  have hβ : IsLowerBound D f (bisectionSet a b) (inclusionBound F a b) :=
    isLowerBound_inclusionBound hF hab
  obtain ⟨z, hz, hmin, hb, hinc⟩ := h.exists_isMinOn_and_tendsto hS hex hβ
    (isConsistent_inclusionBound hF hord hα hab hf) (isCompact_Icc.of_isClosed_subset hDc hD)
    (hf.mono hD).lowerSemicontinuousOn
  have hfx := h.tendsto_apply_of_isMinOn hS hex hβ
    (isConsistent_inclusionBound hF hord hα hab hf) hz hmin
  have hgap := (isConsistent_neg_inclusionUpperBound (D := D) hF hord hα hab hf) sel x
    h.point_mem (h.tendsto_ediam hS hex)
  have hup : Tendsto (fun k ↦ inclusionUpperBound F a b (sel k)) atTop (𝓝 (f z)) := by
    have := hfx.add hgap
    simp only [neg_sub_neg, add_zero, add_sub_cancel] at this
    exact this
  have hle : ∀ k, f z ≤ incumbent (inclusionUpperBound F a b) sel k := fun k ↦ by
    obtain ⟨j, -, hj⟩ := exists_le_and_apply_eq_incumbent (inclusionUpperBound F a b) sel k
    rw [← hj]
    exact (hmin (h.point_mem j).2).trans (mem_Icc_inclusionBound hF hab _ (h.point_mem j).1).2
  refine ⟨z, hz, hmin, fun k ↦ ⟨h.bound_le hS hβ k hz, hle k⟩, hb, hup,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hle
      fun k ↦ incumbent_le le_rfl, hinc⟩

/-- **The leading boxes of the Moore–Skelboe algorithm converge to the set of global
minimizers**: under the hypotheses of
`ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_inclusion`, for every `ε > 0`, eventually
every feasible point of the selected box is within `ε` of the set of minimizers. The other boxes
need not converge (`ConvexAnalysis.BranchAndBound.exists_isRun_not_tendsto_hausdorffDist`). -/
theorem eventually_forall_infDist_lt_inclusion
    (h : IsRun D f (bisectionSet a b) (inclusionBound F a b) P sel x)
    (hF : IsInclusionFunction f a b F) (hord : HasInclusionOrder f a b F C α) (hα : 0 < α)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hf : ContinuousOn f (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y ∈ bisectionSet a b (sel k) ∩ D,
      infDist y {z | z ∈ D ∧ IsMinOn f D z} < ε :=
  h.eventually_forall_infDist_lt ((isSubdivision_bisectionSet hab).mono hD)
    (isExhaustive_bisectionSet hab) (isLowerBound_inclusionBound hF hab)
    (isConsistent_inclusionBound hF hord hα hab hf) (isCompact_Icc.of_isClosed_subset hDc hD)
    (hf.mono hD).lowerSemicontinuousOn hε

/-- **Rate of the lower bounds of the Moore–Skelboe algorithm**: for an isotone inclusion
function of order `α` on the box `D = Icc a b` in `n` dimensions and a lower bound `m` of `f`,
`m - β (sel k) ≤ C (‖b - a‖ / 2 ^ ⌊⌊log₂ (k + 1)⌋ / n⌋) ^ α
≤ C (2 ‖b - a‖) ^ α (k + 1) ^ (-α / n)`. The convergence speed of the Moore–Skelboe algorithm is
treated by Ratschek and Rokne [RatschekRokne1988]; this form is proved from first principles. -/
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

/-- **Iteration bound for interval branch and bound**: for an inclusion function of order `α` in
the width form, the stopping test `incumbent - β (sel k) ≤ ε` holds at some step
`k < max 1 (2 ^ n (C ‖b - a‖ ^ α / ε) ^ (n / α))`, and the incumbent is then `ε`-optimal. -/
theorem exists_lt_incumbent_sub_inclusionBound_le
    (h : IsRun D f (bisectionSet a b) (inclusionBound F a b) P sel x)
    (hF : IsInclusionFunction f a b F) (hw : HasWidthOrder F a b C α) (hC : 0 ≤ C)
    (hα : 0 < α) (hab : a ≤ b) (hD : D ⊆ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (k : ℝ) < max 1 ((2 : ℝ) ^ (Fintype.card ι : ℕ) *
        (C * ‖b - a‖ ^ α / ε) ^ ((Fintype.card ι : ℝ) / α)) ∧
      incumbent f x k - inclusionBound F a b (sel k) ≤ ε ∧
        ∀ y ∈ D, incumbent f x k ≤ f y + ε := by
  refine h.exists_lt_incumbent_sub_bound_le_rpow hab hD (isLowerBound_inclusionBound hF hab) hC hα
    (fun k ↦ ?_) hε
  have h1 := (mem_Icc_inclusionBound hF hab (sel k) (h.point_mem k).1).2
  have h2 := hw _ (bisectionTree_fst_le_snd hab (sel k)) (bisectionSet_subset hab (sel k))
  rw [NonemptyInterval.length] at h2
  rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab (sel k))]
  rw [inclusionUpperBound] at h1
  rw [inclusionBound]
  linarith

/-- The **breadth-first list with the cut-off test for an inclusion function** (Algorithm 11.1
of [Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009]): the generations of
`ConvexAnalysis.BranchAndBound.cutoffList` on the bisection tree, with the lower endpoints as
bounds and, as upper bounds, the least upper endpoint of the feasible boxes generated so far. -/
noncomputable def inclusionCutoffList (F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ)
    (D : Set (ι → ℝ)) (a b : ι → ℝ) : ℕ → Finset (List Bool) :=
  cutoffList (inclusionBound F a b)
    (cutoffUpper D (bisectionSet a b) (inclusionBound F a b) (inclusionUpperBound F a b))

/-- **Convergence of the breadth-first list with the cut-off test** (Algorithm 11.1 of
[Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009]; the cut-off idea is from
[Ichida–Fujii][IchidaFujii1979]): for an inclusion function of order `α > 0` of `f` continuous on
the box and a closed nonempty feasible set `D ⊆ Icc a b`, `f` has a minimizer `z` on `D`, the upper
bounds of the cut-off test are at least `f z` and tend to it, every list contains all global
minimizers, the boxes of generation `k` have diameter at most `‖b - a‖ / 2 ^ ⌊k / n⌋`, and the
union of the listed boxes tends to the set of minimizers in the Hausdorff distance. -/
theorem exists_isMinOn_and_tendsto_inclusionCutoffList (hF : IsInclusionFunction f a b F)
    (hord : HasInclusionOrder f a b F C α) (hα : 0 < α) (hab : a ≤ b) (hD : D ⊆ Icc a b)
    (hDc : IsClosed D) (hDne : D.Nonempty) (hf : ContinuousOn f (Icc a b)) :
    ∃ z ∈ D, IsMinOn f D z ∧
      (∀ k, f z ≤ cutoffUpper D (bisectionSet a b) (inclusionBound F a b)
        (inclusionUpperBound F a b) k) ∧
      Tendsto (cutoffUpper D (bisectionSet a b) (inclusionBound F a b)
        (inclusionUpperBound F a b)) atTop (𝓝 (f z)) ∧
      (∀ k, {z | z ∈ D ∧ IsMinOn f D z} ⊆
        ⋃ p ∈ inclusionCutoffList F D a b k, bisectionSet a b p ∩ D) ∧
      (∀ k, ∀ p ∈ inclusionCutoffList F D a b k,
        diam (bisectionSet a b p) ≤ ‖b - a‖ / 2 ^ (k / Fintype.card ι)) ∧
      Tendsto (fun k ↦ hausdorffDist (⋃ p ∈ inclusionCutoffList F D a b k, bisectionSet a b p ∩ D)
        {z | z ∈ D ∧ IsMinOn f D z}) atTop (𝓝 0) := by
  obtain ⟨z, hz, hmin, hle, hU, hcov, hH⟩ := exists_isMinOn_and_tendsto_cutoffUpper
    ((isSubdivision_bisectionSet hab).mono hD) (isExhaustive_bisectionSet hab)
    (isLowerBound_inclusionBound hF hab) (isConsistent_inclusionBound hF hord hα hab hf)
    (isConsistent_neg_inclusionUpperBound hF hord hα hab hf)
    (isCompact_Icc.of_isClosed_subset hDc hD) hDne (hf.mono hD).lowerSemicontinuousOn
    fun q ⟨y, hy⟩ ↦ ⟨y, hy, (mem_Icc_inclusionBound hF hab q hy.1).2⟩
  exact ⟨z, hz, hmin, hle, hU, hcov, fun k p hp ↦ diam_le_of_mem_cutoffList hab hp, hH⟩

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
    IsInclusionIsotone (naturalInclusion e) a b := by
  intro B B' hB' hsub hBab
  have hB : B.1 ≤ B.2 := (Icc_subset_Icc_iff hB').1 hsub |>.1.trans (hB'.trans
    ((Icc_subset_Icc_iff hB').1 hsub).2)
  have h := intervalEval_eq_naturalInclusion h₀ hB hBab
  exact ArithExpr.le_of_intervalEval_eq_some (ofCorners_mono hB' hsub) h
    (intervalEval_eq_naturalInclusion h₀ hB' (hsub.trans hBab))

variable [Fintype ι]

/-- The natural interval extension has **order `1` in the width form**, if it is defined on the
box and the arguments of the square roots stay away from `0`
(`ConvexAnalysis.ArithExpr.exists_length_intervalEval_le`). -/
theorem exists_hasWidthOrder_naturalInclusion (h₀ : e.intervalEval (ofCorners a b) = some F₀)
    (hs : e.SqrtArgPos (ofCorners a b)) :
    ∃ C, 0 ≤ C ∧ HasWidthOrder (naturalInclusion e) a b C 1 := by
  obtain ⟨C, hC, hlen⟩ := ArithExpr.exists_length_intervalEval_le h₀ hs
  refine ⟨C, hC, fun B hB hBab ↦ ?_⟩
  have := hlen _ (ofCorners_mono hB hBab) _ (intervalEval_eq_naturalInclusion h₀ hB hBab)
  rwa [width_ofCorners, norm_sub_rev, ← Real.rpow_one ‖B.2 - B.1‖] at this

variable [Nonempty ι] [DecidableEq ι]

/-- The endpoints of the natural interval extension on the bisection tree are
`ConvexAnalysis.BranchAndBound.intervalBound` and
`ConvexAnalysis.BranchAndBound.intervalUpperBound`. -/
theorem inclusionBound_naturalInclusion (hab : a ≤ b)
    (h₀ : e.intervalEval (ofCorners a b) = some F₀) (p : List Bool) :
    inclusionBound (naturalInclusion e) a b p = intervalBound e a b p ∧
      inclusionUpperBound (naturalInclusion e) a b p = intervalUpperBound e a b p := by
  have h := intervalEval_eq_naturalInclusion h₀ (bisectionTree_fst_le_snd hab p)
    (bisectionSet_subset hab p)
  simp only [inclusionBound, inclusionUpperBound, intervalBound, intervalUpperBound, intervalBox]
  rw [h]
  simp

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

/-- The lower endpoints of the mean value form on the bisection tree are
`ConvexAnalysis.BranchAndBound.meanValueBound`. -/
theorem inclusionBound_meanValueInclusion [Nonempty ι] :
    inclusionBound (meanValueInclusion f G) a b = meanValueBound f G a b := rfl

end MeanValue

section NaturalCutoff

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {a b : ι → ℝ} {e : ArithExpr ι}
  {F₀ : NonemptyInterval ℝ}

/-- The upper endpoints of the natural interval extension tend to the values of `e` from above
(the negated upper endpoints are consistent bounds of `-e`). -/
theorem isConsistent_neg_intervalUpperBound (hab : a ≤ b)
    (h₀ : e.intervalEval (ofCorners a b) = some F₀) :
    IsConsistent (Icc a b) (fun x ↦ -e.eval x) (bisectionSet a b)
      fun p ↦ -intervalUpperBound e a b p := by
  obtain ⟨ω, hω, hbd⟩ := ArithExpr.exists_length_intervalEval_le_modulus h₀
  refine (isLowerBound_and_isConsistent_of_mem_Icc (lo := fun p ↦ -intervalUpperBound e a b p)
    (hi := fun p ↦ -intervalBound e a b p) (fun p y hy ↦ ?_) hω fun p _ ↦ ?_).2
  · have := eval_mem_Icc_intervalBound hab h₀ p hy.1
    exact ⟨neg_le_neg this.2, neg_le_neg this.1⟩
  · obtain ⟨F, hF, -, hlo, hhi⟩ := exists_intervalEval_intervalBox hab h₀ p
    have := hbd _ (intervalBox_le hab p) F hF
    rw [width_intervalBox hab, NonemptyInterval.length] at this
    show -intervalBound e a b p - -intervalUpperBound e a b p ≤ _
    rw [hlo, hhi]
    linarith

/-- The upper bounds of the cut-off test for the natural interval extension: the least upper
endpoint of the boxes generated so far. -/
noncomputable def intervalCutoffUpper (e : ArithExpr ι) (a b : ι → ℝ) : ℕ → ℝ :=
  cutoffUpper (Icc a b) (bisectionSet a b) (intervalBound e a b) (intervalUpperBound e a b)

/-- The **breadth-first list with the cut-off test for the natural interval extension** of
`e : ArithExpr ι` on the box `Icc a b`. -/
noncomputable def intervalCutoffList (e : ArithExpr ι) (a b : ι → ℝ) : ℕ → Finset (List Bool) :=
  cutoffList (intervalBound e a b) (intervalCutoffUpper e a b)

/-- **Convergence of the breadth-first list with the cut-off test for the natural interval
extension**: if the interval evaluation of `e` on `Icc a b` is defined, `e` has a minimizer `z` on
the box, the upper bounds are at least `e z` and tend to it, every list contains all global
minimizers, the boxes of generation `k` have diameter at most `‖b - a‖ / 2 ^ ⌊k / n⌋`, and the
union of the listed boxes tends to the set of minimizers in the Hausdorff distance. -/
theorem exists_isMinOn_and_tendsto_intervalCutoffList (hab : a ≤ b)
    (h₀ : e.intervalEval (ofCorners a b) = some F₀) :
    ∃ z ∈ Icc a b, IsMinOn (fun x ↦ e.eval x) (Icc a b) z ∧
      (∀ k, e.eval z ≤ intervalCutoffUpper e a b k) ∧
      Tendsto (intervalCutoffUpper e a b) atTop (𝓝 (e.eval z)) ∧
      (∀ k, {z | z ∈ Icc a b ∧ IsMinOn (fun x ↦ e.eval x) (Icc a b) z} ⊆
        ⋃ p ∈ intervalCutoffList e a b k, bisectionSet a b p) ∧
      (∀ k, ∀ p ∈ intervalCutoffList e a b k,
        diam (bisectionSet a b p) ≤ ‖b - a‖ / 2 ^ (k / Fintype.card ι)) ∧
      Tendsto (fun k ↦ hausdorffDist (⋃ p ∈ intervalCutoffList e a b k, bisectionSet a b p)
        {z | z ∈ Icc a b ∧ IsMinOn (fun x ↦ e.eval x) (Icc a b) z}) atTop (𝓝 0) := by
  have hc := ArithExpr.continuousOn_eval h₀
  rw [box_ofCorners hab] at hc
  obtain ⟨z, hz, hmin, hle, hU, hcov, hH⟩ := exists_isMinOn_and_tendsto_cutoffUpper
    (isSubdivision_bisectionSet hab) (isExhaustive_bisectionSet hab)
    (isLowerBound_intervalBound hab h₀) (isConsistent_intervalBound hab h₀)
    (isConsistent_neg_intervalUpperBound hab h₀) isCompact_Icc ⟨a, left_mem_Icc.2 hab⟩
    hc.lowerSemicontinuousOn
    fun q ⟨y, hy⟩ ↦ ⟨y, hy, (eval_mem_Icc_intervalBound hab h₀ q hy.1).2⟩
  have e1 : ∀ p, bisectionSet a b p ∩ Icc a b = bisectionSet a b p :=
    fun p ↦ inter_eq_left.2 (bisectionSet_subset hab p)
  simp only [e1] at hcov hH
  exact ⟨z, hz, hmin, hle, hU, hcov, fun k p hp ↦ diam_le_of_mem_cutoffList hab hp, hH⟩

end NaturalCutoff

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
    IsInclusionIsotone widenedInclusion 0 1 := by
  intro B B' hB' hsub _
  obtain ⟨h1, h2⟩ := (Icc_subset_Icc_iff hB').1 hsub
  have hB : B.1 ≤ B.2 := h1.trans (hB'.trans h2)
  have hw : ‖B'.2 - B'.1‖ ≤ ‖B.2 - B.1‖ := by
    rw [← diam_Icc_eq_norm_sub hB', ← diam_Icc_eq_norm_sub hB]
    exact diam_mono hsub isCompact_Icc.isBounded
  refine ⟨?_, h2 0⟩
  show B.1 0 - ‖B.2 - B.1‖ ≤ B'.1 0 - ‖B'.2 - B'.1‖
  linarith [h1 0]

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
`[min_B f - w(B), max_B f]`, which is isotone and of order `1` in the endpoint form. In the
best-first run with the cut-off rule (`ConvexAnalysis.BranchAndBound.bestFirstPrunedPartition`: a
candidate `q` is kept if its bound is at most the incumbent value), the boxes `[0, 2⁻ᵏ]` have the
negative bounds `-2⁻ᵏ` and are selected one after another, while the box `[1/2, 1]` has the bound
`0` and is never selected nor deleted, since the incumbent values at the centers are positive. So
the boxes of the partition stay at Hausdorff distance at least `1` from the set `{0}` of
minimizers, although the selected boxes converge to it
(`ConvexAnalysis.BranchAndBound.eventually_forall_infDist_lt_inclusion`). The breadth-first list
with the cut-off test converges
(`ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_inclusionCutoffList`). -/
theorem exists_isRun_not_tendsto_hausdorffDist :
    ∃ (f : (Fin 1 → ℝ) → ℝ) (F : (Fin 1 → ℝ) × (Fin 1 → ℝ) → NonemptyInterval ℝ)
      (P : ℕ → Finset (List Bool)) (sel : ℕ → List Bool) (x : ℕ → Fin 1 → ℝ),
      IsInclusionFunction f 0 1 F ∧ IsInclusionIsotone F 0 1 ∧ HasInclusionOrder f 0 1 F 1 1 ∧
      IsRun (Icc 0 1) f (bisectionSet 0 1) (inclusionBound F 0 1) P sel x ∧
      (∀ k q, q ∈ P (k + 1) ↔
        q ∈ candidates (P k) (sel k) ∧ inclusionBound F 0 1 q ≤ incumbent f x k) ∧
      {z | z ∈ Icc 0 1 ∧ IsMinOn f (Icc 0 1) z} = {0} ∧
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
  have hinc : ∀ k, 0 ≤ incumbent f (fun k ↦ pt (sel k)) k :=
    le_incumbent (D := Icc (0 : Fin 1 → ℝ) 1) (m := 0) (fun y hy ↦ by simpa using hy.1 0)
      fun k ↦ (h.point_mem k).2
  have hmem : ∀ k q, q ∈ P (k + 1) ↔
      q ∈ candidates (P k) (sel k) ∧ β q ≤ incumbent f (fun k ↦ pt (sel k)) k := fun k q ↦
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
      · have : β [true] = 0 := by
          rw [hβdef, inclusionBound_widenedInclusion]
          have := (bisectionTree_cons [] true).1
          simp only [↓reduceIte] at this
          rw [this]
          simp [bisectionTree]
        rw [this]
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
  refine ⟨f, widenedInclusion, P, sel, fun k ↦ pt (sel k),
    isInclusionFunction_widenedInclusion, isInclusionIsotone_widenedInclusion,
    hasInclusionOrder_widenedInclusion, h, hmem, hM, hdist, fun hlim ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  exact (hdist k).not_gt hk

end Counterexample

end BranchAndBound

end ConvexAnalysis
