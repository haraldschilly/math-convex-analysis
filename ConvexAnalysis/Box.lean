/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Bornology.Real
public import Mathlib.Topology.Order.Compact

/-!
# Boxes in `ι → ℝ`

A box is a closed interval `Icc a b` in `ι → ℝ` for the coordinatewise order, the product of the
intervals `Icc (a i) (b i)`. With the sup norm of `ι → ℝ`, its diameter is its width `‖b - a‖`,
the largest side length. This file collects the facts about boxes that interval methods
(`ConvexAnalysis.IntervalNewton`) and branch and bound (`ConvexAnalysis.BranchAndBound`) share;
it needs only Mathlib.

## Main statements

* `ConvexAnalysis.interior_Icc_pi`: the interior of a box is the open box.
* `ConvexAnalysis.diam_Icc_eq_norm_sub`: the diameter of `Icc a b` is `‖b - a‖`.
* `ConvexAnalysis.closedBall_eq_Icc_pi`: a closed ball in the sup norm is a box.
* `ConvexAnalysis.Icc_sInf_sSup_subset`: the interval hull `Icc (sInf s) (sSup s)` of a nonempty
  set is the smallest box containing it.
* `ConvexAnalysis.diam_Icc_sInf_sSup`: the interval hull of a bounded set has the diameter of the
  set.

## Implementation notes

Mathlib's `NonemptyInterval` would fix boxes as the only shape of sets; the lemmas here are stated
for `Set.Icc` in the product order of `ι → ℝ`, in which `sInf` and `sSup` are coordinatewise.

## Tags

box, interval vector, interval hull, diameter, sup norm
-/

public section

open Set

namespace ConvexAnalysis

variable {ι : Type*}

/-- The interior of a box `Icc a b` in `ι → ℝ` is the open box: `a i < x i < b i` for all `i`. -/
theorem interior_Icc_pi [Finite ι] (a b : ι → ℝ) :
    interior (Icc a b) = Set.pi univ fun i ↦ Ioo (a i) (b i) := by
  rw [← pi_univ_Icc, interior_pi_set finite_univ]
  simp

/-- The diameter of a box `Icc a b` in `ι → ℝ` (with the sup norm) is its width `‖b - a‖`, the
largest side length. -/
theorem diam_Icc_eq_norm_sub [Fintype ι] {a b : ι → ℝ} (hab : a ≤ b) :
    Metric.diam (Icc a b) = ‖b - a‖ := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (norm_nonneg _) fun x hx y hy ↦ ?_) ?_
  · rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    refine le_trans ?_ (norm_le_pi_norm (b - a) i)
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (hab i)), abs_sub_le_iff]
    constructor <;> linarith [hx.1 i, hx.2 i, hy.1 i, hy.2 i]
  · rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem isCompact_Icc.isBounded ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩

/-- A closed ball of `ι → ℝ` with the sup norm is the box `Icc (x₀ - r) (x₀ + r)`. -/
theorem closedBall_eq_Icc_pi [Fintype ι] (x₀ : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall x₀ r = Icc (x₀ - fun _ ↦ r) (x₀ + fun _ ↦ r) := by
  rw [closedBall_pi _ hr, ← pi_univ_Icc]
  simp [Real.closedBall_eq_Icc]

/-- The **interval hull** `Icc (sInf s) (sSup s)` of a nonempty set `s` in `ι → ℝ` is the
smallest box containing `s`; `sInf` and `sSup` in `ι → ℝ` are taken coordinatewise, so the sides
of the hull are the ranges of the coordinates on `s`. A bounded set lies in its hull by Mathlib's
`Bornology.IsBounded.subset_Icc_sInf_sSup`. -/
theorem Icc_sInf_sSup_subset {s : Set (ι → ℝ)} (hne : s.Nonempty) {a b : ι → ℝ}
    (h : s ⊆ Icc a b) : Icc (sInf s) (sSup s) ⊆ Icc a b :=
  Icc_subset_Icc (le_csInf hne fun _ hx ↦ (h hx).1) (csSup_le hne fun _ hx ↦ (h hx).2)

/-- The **interval hull of a bounded set has the same diameter** as the set, for the sup norm of
`ι → ℝ`: each side `sSup s i - sInf s i` is the supremum of `x i - y i ≤ ‖x - y‖` over
`x, y ∈ s`. -/
theorem diam_Icc_sInf_sSup [Fintype ι] {s : Set (ι → ℝ)} (hs : Bornology.IsBounded s) :
    Metric.diam (Icc (sInf s) (sSup s)) = Metric.diam s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have : sInf (∅ : Set (ι → ℝ)) = sSup ∅ := funext fun i ↦ by simp [sInf_apply, sSup_apply]
    simp [this]
  refine le_antisymm ?_ (Metric.diam_mono hs.subset_Icc_sInf_sSup isCompact_Icc.isBounded)
  have hab : sInf s ≤ sSup s := csInf_le_csSup hne hs.bddBelow hs.bddAbove
  rw [diam_Icc_eq_norm_sub hab]
  refine (pi_norm_le_iff_of_nonneg Metric.diam_nonneg).2 fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hab i))]
  have : Nonempty s := hne.to_subtype
  rw [sSup_apply, sInf_apply, sub_le_iff_le_add]
  refine ciSup_le fun x ↦ ?_
  rw [← sub_le_iff_le_add']
  refine le_ciInf fun y ↦ ?_
  rw [sub_le_comm]
  calc x.1 i - y.1 i ≤ ‖(x.1 - y.1) i‖ := by
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact le_abs_self _
    _ ≤ ‖x.1 - y.1‖ := norm_le_pi_norm _ i
    _ ≤ Metric.diam s := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hs x.2 y.2

end ConvexAnalysis
