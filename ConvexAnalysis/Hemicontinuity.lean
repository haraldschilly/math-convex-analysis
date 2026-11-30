/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Closed graphs and upper hemicontinuity of correspondences

The hypotheses of Kakutani's fixed point theorem come in two forms: a closed graph, or upper
hemicontinuity with closed values. This file relates them.

## Main statements

* `ConvexAnalysis.upperHemicontinuousWithinAt_of_isClosed_graph`: a correspondence with closed
  graph and values in a compact set is upper hemicontinuous; `ConvexAnalysis.isClosed_graph_iff`:
  for values in a compact subset of a regular space, a closed graph is the same as upper
  hemicontinuity with closed values.

Kakutani's fixed point theorem itself (`ConvexAnalysis.exists_mem_self_of_isClosed_graph` and its
variants) is in `ConvexAnalysis.KakutaniFanGlicksberg`, as the case of a normed space of the
Kakutani–Fan–Glicksberg theorem.

Mathlib has upper hemicontinuity of correspondences (`UpperHemicontinuousWithinAt`) and the
sequential closed-graph criterion at a point (`UpperHemicontinuousAt.of_sequences`), but no
topological closed-graph criterion within a set and no Kakutani theorem.

## Tags

correspondence, set-valued map, upper hemicontinuity, closed graph, compact range
-/

public section

open Set Filter Topology

namespace ConvexAnalysis

section Hemicontinuity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A correspondence with closed graph `{(x, y) | y ∈ Φ x}` in `X × Y` and values in a compact set
is upper hemicontinuous within any `s`, at every point. -/
theorem upperHemicontinuousWithinAt_of_isClosed_graph' {s : Set X} {K : Set Y}
    (hK : IsCompact K) {Φ : X → Set Y} (hΦK : ∀ x ∈ s, Φ x ⊆ K)
    (hΦg : IsClosed {p : X × Y | p.2 ∈ Φ p.1}) (x : X) :
    UpperHemicontinuousWithinAt Φ s x := by
  refine .of_forall_isOpen fun U hU hxU ↦ ?_
  obtain ⟨V, W, hV, -, hxV, hW, hVW⟩ := generalized_tube_lemma isCompact_singleton
    (hK.diff hU) hΦg.isOpen_compl (by
      rintro ⟨z, y⟩ ⟨rfl, -, hyU⟩ hy
      exact hyU (hxU hy))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (hxV rfl)), self_mem_nhdsWithin]
    with z hzV hzs y hy
  by_contra hyU
  exact hVW (mk_mem_prod hzV (hW ⟨hΦK z hzs hy, hyU⟩)) hy

/-- A correspondence `Φ` on `s` with closed graph `{(x, y) | x ∈ s, y ∈ Φ x}` and values in a
compact set is upper hemicontinuous within `s`, at every point. The graph over `s` is closed only
if `s` is (when the values are nonempty); the primed form works for any `s`. -/
theorem upperHemicontinuousWithinAt_of_isClosed_graph {s : Set X} {K : Set Y}
    (hK : IsCompact K) {Φ : X → Set Y} (hΦK : ∀ x ∈ s, Φ x ⊆ K)
    (hΦg : IsClosed {p : X × Y | p.1 ∈ s ∧ p.2 ∈ Φ p.1}) (x : X) :
    UpperHemicontinuousWithinAt Φ s x := by
  have h := upperHemicontinuousWithinAt_of_isClosed_graph' (Φ := fun z ↦ {y | z ∈ s ∧ y ∈ Φ z})
    hK (fun z hz _ hy ↦ hΦK z hz hy.2) hΦg x
  rw [upperHemicontinuousWithinAt_iff_forall_isOpen] at h ⊢
  intro U hU hxU
  filter_upwards [h U hU fun y hy ↦ hxU hy.2, self_mem_nhdsWithin] with z hz hzs y hy
  exact hz ⟨hzs, hy⟩

/-- A correspondence on `s` with closed graph and values in a compact set is upper
hemicontinuous on `s`. -/
theorem upperHemicontinuousOn_of_isClosed_graph {s : Set X} {K : Set Y}
    (hK : IsCompact K) {Φ : X → Set Y} (hΦK : ∀ x ∈ s, Φ x ⊆ K)
    (hΦg : IsClosed {p : X × Y | p.1 ∈ s ∧ p.2 ∈ Φ p.1}) : UpperHemicontinuousOn Φ s :=
  fun x _ ↦ upperHemicontinuousWithinAt_of_isClosed_graph hK hΦK hΦg x

/-- A closed graph over `s` gives closed values at the points of `s`. -/
theorem isClosed_of_isClosed_graph {s : Set X} {Φ : X → Set Y}
    (hΦg : IsClosed {p : X × Y | p.1 ∈ s ∧ p.2 ∈ Φ p.1}) {x : X} (hx : x ∈ s) :
    IsClosed (Φ x) := by
  have : Φ x = (fun y ↦ (x, y)) ⁻¹' {p : X × Y | p.1 ∈ s ∧ p.2 ∈ Φ p.1} := by
    ext y
    simp [hx]
  rw [this]
  exact hΦg.preimage (by fun_prop)

/-- Conversely, an upper hemicontinuous correspondence on a closed set with closed values in a
regular space has a closed graph. -/
theorem isClosed_graph_of_upperHemicontinuousOn [RegularSpace Y] {s : Set X} (hs : IsClosed s)
    {Φ : X → Set Y} (hΦ : UpperHemicontinuousOn Φ s) (hcl : ∀ x ∈ s, IsClosed (Φ x)) :
    IsClosed {p : X × Y | p.1 ∈ s ∧ p.2 ∈ Φ p.1} := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  have hp1 : p.1 ∈ s := hs.closure_subset (map_mem_closure continuous_fst hp fun q hq ↦ hq.1)
  refine ⟨hp1, by_contra fun hy ↦ ?_⟩
  obtain ⟨t, ht, u, hu, htu⟩ := Filter.disjoint_iff.1 (RegularSpace.regular (hcl _ hp1) hy)
  obtain ⟨W, hW, hxW, hWs⟩ := mem_nhdsWithin.1 (hΦ p.1 hp1 t ht)
  obtain ⟨q, ⟨hqW, hqu⟩, hqs, hqΦ⟩ :=
    mem_closure_iff_nhds.1 hp (W ×ˢ u) (prod_mem_nhds (hW.mem_nhds hxW) hu)
  exact Set.disjoint_left.1 htu (subset_of_mem_nhdsSet (hWs ⟨hqW, hqs⟩) hqΦ) hqu

/-- For a correspondence on a closed set with values in a compact subset of a regular space: the
graph is closed iff the correspondence is upper hemicontinuous with closed values. -/
theorem isClosed_graph_iff [RegularSpace Y] {s : Set X} (hs : IsClosed s) {K : Set Y}
    (hK : IsCompact K) {Φ : X → Set Y} (hΦK : ∀ x ∈ s, Φ x ⊆ K) :
    IsClosed {p : X × Y | p.1 ∈ s ∧ p.2 ∈ Φ p.1} ↔
      UpperHemicontinuousOn Φ s ∧ ∀ x ∈ s, IsClosed (Φ x) :=
  ⟨fun h ↦ ⟨upperHemicontinuousOn_of_isClosed_graph hK hΦK h,
    fun _ hx ↦ isClosed_of_isClosed_graph h hx⟩,
    fun h ↦ isClosed_graph_of_upperHemicontinuousOn hs h.1 h.2⟩

end Hemicontinuity

end ConvexAnalysis
