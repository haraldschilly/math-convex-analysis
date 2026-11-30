/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Schauder
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import Mathlib.Analysis.Convex.Gauge

/-!
# Tychonoff's fixed point theorem

Tychonoff's fixed point theorem: a continuous self-map of a nonempty compact convex set in a
Hausdorff locally convex real topological vector space has a fixed point. The proof follows
Schauder's, with the gauge of a convex neighbourhood of `0` in place of the norm.

## Main statements

* `ConvexAnalysis.exists_mem_convexHull_biUnion_sub_mem`: approximate fixed points in a locally
  convex space. If `g` maps a nonempty convex set `C` continuously into a compact set `L` and the
  correspondence `Φ` has nonempty values in `C` on `L`, then for every neighbourhood `V` of `0`
  some `x ∈ C` is a convex combination of values `Φ a` at points `a ∈ L` with `a - g x ∈ V`.
  Tychonoff's theorem takes `Φ a = {a}`, the Kakutani–Fan–Glicksberg theorem
  (`ConvexAnalysis.KakutaniFanGlicksberg`) takes `g = id`.
* `ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex_of_locallyConvexSpace`: **Tychonoff's
  fixed point theorem** [Tychonoff][Tychonoff1935],
  [Granas–Dugundji, Theorem (7.1.10)][GranasDugundji2003]. A continuous self-map of a nonempty
  compact convex set in a Hausdorff locally convex real topological vector space has a fixed
  point. Schauder's theorem
  (`ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex`) is the case of a normed space.
* `ConvexAnalysis.exists_isFixedPt_of_convex_of_mapsTo_isCompact_of_locallyConvexSpace`: the
  **Schauder–Tychonoff theorem** [Granas–Dugundji, Theorem (7.1.13)][GranasDugundji2003]. A
  continuous map `f` of a nonempty convex set `C` into a compact set `L ⊆ C` has a fixed point;
  `C` need not be closed nor the space complete.

## Implementation notes

The proof follows Schauder's (`ConvexAnalysis.Schauder`), with the gauge of a convex open
neighbourhood `W` of `0` in place of the norm. Cover the compact set `L` by finitely many sets
`{y | a i - y ∈ W}` with `a i ∈ L`; the weights `max 0 (1 - gauge W (a i - y))` are continuous
(`continuous_gauge`) and positive exactly when `a i - y ∈ W`. A fixed point of the Schauder
projection with these weights (`ConvexAnalysis.exists_isFixedPt_centerMass`, from Brouwer's theorem
on the probability simplex) is an approximate fixed point. Instead of sequences, the limit is taken
along an ultrafilter finer than the filter of approximate fixed points
`comap (fun x ↦ x - f x) (𝓝 0) ⊓ 𝓟 C`.

Mathlib has no Tychonoff fixed point theorem and no open pull request for it (searched on
2026-11-30).

## References

* [A. Tychonoff, *Ein Fixpunktsatz*][Tychonoff1935], Math. Ann. 111 (1935), 767–776.
* [A. Granas, J. Dugundji, *Fixed Point Theory*][GranasDugundji2003], Springer, 2003, Theorems
  (7.1.10) and (7.1.13).

## Tags

Tychonoff fixed point theorem, locally convex space, gauge, compact convex set, approximate fixed
point
-/

public section

open Set Function Filter Topology

namespace ConvexAnalysis

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Approximate fixed points** in a locally convex space. Let `C` be a nonempty convex set, `g`
a continuous map of `C` into a compact set `L`, and `Φ` a correspondence with nonempty values in
`C` on `L`. For every neighbourhood `V` of `0`, some `x ∈ C` is a convex combination of values
`Φ a` at points `a ∈ L` with `a - g x ∈ V`. -/
theorem exists_mem_convexHull_biUnion_sub_mem {C L : Set E} (hC : Convex ℝ C) (hne : C.Nonempty)
    {g : E → E} (hg : ContinuousOn g C) (hL : IsCompact L) (hgL : MapsTo g C L)
    {Φ : E → Set E} (hΦC : ∀ a ∈ L, Φ a ⊆ C) (hΦne : ∀ a ∈ L, (Φ a).Nonempty) {V : Set E}
    (hV : V ∈ 𝓝 0) : ∃ x ∈ C, x ∈ convexHull ℝ (⋃ a ∈ {a ∈ L | a - g x ∈ V}, Φ a) := by
  -- a convex open neighbourhood `W ⊆ V` of `0` and finitely many points `a ∈ L`
  obtain ⟨W, ⟨hW0, hWo, hWc⟩, hWV⟩ := (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.1 hV
  obtain ⟨t, htL, hLt⟩ := hL.elim_nhds_subcover (fun a ↦ {y | a - y ∈ W}) fun a _ ↦
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using hWo.mem_nhds hW0)
  choose! y hy using hΦne
  -- the weights of the Schauder projection
  set w : t → E → ℝ := fun a x ↦ max 0 (1 - gauge W (a.1 - g x))
  have hwV : ∀ a x, 0 < w a x → a.1 - g x ∈ W := fun a x h ↦
    setOfPred_gauge_lt_one_subset_self hWc hW0 (absorbent_nhds_zero (hWo.mem_nhds hW0))
      (sub_pos.1 (lt_max_iff.1 h |>.resolve_left (lt_irrefl 0)))
  have hpos : ∀ x ∈ C, 0 < ∑ a, w a x := fun x hx ↦ by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hLt (hgL hx))
    exact Finset.sum_pos' (fun _ _ ↦ le_max_left _ _) ⟨⟨a, ha⟩, Finset.mem_univ _,
      lt_max_of_lt_right (sub_pos.2 (gauge_lt_one_of_mem_of_isOpen hWo hxa))⟩
  obtain ⟨x, hxC, hx⟩ := exists_isFixedPt_centerMass hC hne (w := w)
    (fun a ↦ continuous_const.max (continuous_const.sub (continuous_gauge hWc
      (hWo.mem_nhds hW0))) |>.comp_continuousOn (continuousOn_const.sub hg))
    (fun a x _ ↦ le_max_left _ _) hpos (y := fun a ↦ y a.1) fun a ↦ hΦC _ (htL _ a.2)
      (hy _ (htL _ a.2))
  have h := centerMass_mem_convexHull_image (fun a ↦ le_max_left _ _) (hpos x hxC)
    fun a : t ↦ y a.1
  rw [show Finset.univ.centerMass (fun a ↦ w a x) (fun a : t ↦ y a.1) = x from hx.eq] at h
  refine ⟨x, hxC, convexHull_mono ?_ h⟩
  rintro _ ⟨a, ha, rfl⟩
  exact mem_biUnion ⟨htL _ a.2, hWV (hwV a x ha)⟩ (hy _ (htL _ a.2))

/-- The **Schauder–Tychonoff theorem** [Granas–Dugundji, Theorem (7.1.13)][GranasDugundji2003]: a
continuous map `f` of a nonempty convex set `C` in a Hausdorff locally convex real topological
vector space into a compact set `L ⊆ C` (a compact map in the sense of
[Granas–Dugundji, Definition (6.1.1) (i)][GranasDugundji2003]) has a fixed point. Neither closedness
of `C` nor completeness is needed.

The Hausdorff property is needed: for `ℝ` with the indiscrete topology, a locally convex space in
which every set is compact, `x ↦ x + 1` is a continuous self-map without fixed points. -/
theorem exists_isFixedPt_of_convex_of_mapsTo_isCompact_of_locallyConvexSpace [T2Space E]
    {C L : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) {f : E → E} (hf : ContinuousOn f C)
    (hL : IsCompact L) (hLC : L ⊆ C) (hfL : MapsTo f C L) : ∃ x ∈ C, IsFixedPt f x := by
  -- approximate fixed points
  have happrox : ∀ V ∈ 𝓝 (0 : E), ∃ x ∈ C, x - f x ∈ V := fun V hV ↦ by
    obtain ⟨W, ⟨hW0, hWo, hWc⟩, hWV⟩ :=
      (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.1 hV
    obtain ⟨x, hxC, hx⟩ := exists_mem_convexHull_biUnion_sub_mem hC hne hf hL hfL
      (Φ := fun a ↦ {a}) (fun a ha ↦ singleton_subset_iff.2 (hLC ha))
      (fun a _ ↦ singleton_nonempty a) (hWo.mem_nhds hW0)
    refine ⟨x, hxC, hWV ?_⟩
    have hsub : convexHull ℝ (⋃ a ∈ {a ∈ L | a - f x ∈ W}, {a}) ⊆ (· + -f x) ⁻¹' W :=
      convexHull_min (iUnion₂_subset fun a ha ↦ singleton_subset_iff.2 ?_)
        (hWc.translate_preimage_left _)
    · simpa [← sub_eq_add_neg] using hsub hx
    · simpa [← sub_eq_add_neg] using ha.2
  -- an ultrafilter of approximate fixed points; `f` and the identity converge to the same limit
  set 𝓖 := comap (fun x ↦ x - f x) (𝓝 0) ⊓ 𝓟 C
  have : 𝓖.NeBot := inf_principal_neBot_iff.2 fun U hU ↦ by
    obtain ⟨V, hV, hVU⟩ := mem_comap.1 hU
    obtain ⟨x, hxC, hx⟩ := happrox V hV
    exact ⟨x, hVU hx, hxC⟩
  set 𝓤 := Ultrafilter.of 𝓖
  have h𝓤 : (𝓤 : Filter E) ≤ 𝓖 := Ultrafilter.of_le 𝓖
  have hC𝓤 : C ∈ 𝓤 := h𝓤 (mem_inf_of_right (mem_principal_self C))
  obtain ⟨y, hyL, hy⟩ := hL.ultrafilter_le_nhds (𝓤.map f) (by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact mem_map.2 (mem_of_superset hC𝓤 hfL))
  have h1 : Tendsto f 𝓤 (𝓝 y) := by rwa [Ultrafilter.coe_map] at hy
  have h0 : Tendsto (fun x ↦ x - f x) 𝓤 (𝓝 0) := tendsto_comap.mono_left (h𝓤.trans inf_le_left)
  have hx : Tendsto (fun x ↦ x) 𝓤 (𝓝 y) := by simpa using h1.add h0
  have h2 : Tendsto f 𝓤 (𝓝 (f y)) :=
    (hf y (hLC hyL)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, hC𝓤⟩)
  exact ⟨y, hLC hyL, tendsto_nhds_unique h2 h1⟩

/-- **Tychonoff's fixed point theorem** [Tychonoff][Tychonoff1935],
[Granas–Dugundji, Theorem (7.1.10)][GranasDugundji2003]: a continuous self-map of a nonempty
compact convex set in a Hausdorff locally convex real topological vector space has a fixed
point. Schauder's theorem (`ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex`) is the case
of a normed space. -/
theorem exists_isFixedPt_of_isCompact_of_convex_of_locallyConvexSpace [T2Space E] {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty) {f : E → E} (hf : ContinuousOn f K)
    (hfK : MapsTo f K K) : ∃ x ∈ K, IsFixedPt f x :=
  exists_isFixedPt_of_convex_of_mapsTo_isCompact_of_locallyConvexSpace hKc hne hf hK subset_rfl
    hfK

end ConvexAnalysis
