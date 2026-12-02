/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Closed graphs and upper hemicontinuity of correspondences

The hypotheses of Kakutani's fixed point theorem come in two forms: a closed graph, or upper
hemicontinuity with closed values. This file relates them.

## Main definitions

* `ConvexAnalysis.IsLocallyBoundedClosedGraph Φ`: a correspondence into a pseudo-metric space
  with nonempty values, closed graph and locally bounded, the standing hypotheses on
  conservative fields (`ConservativeField.lean`) and a property of Clarke's generalized gradient
  of a locally Lipschitz function.

## Main statements

* `ConvexAnalysis.upperHemicontinuousWithinAt_of_isClosed_graph`: a correspondence with closed
  graph and values in a compact set is upper hemicontinuous; `ConvexAnalysis.isClosed_graph_iff`:
  for values in a compact subset of a regular space, a closed graph is the same as upper
  hemicontinuity with closed values.
* `ConvexAnalysis.isClosed_image_fst_of_isCompact`,
  `ConvexAnalysis.isClosed_image_fst_of_isBounded`:
  the projection of a closed set with locally bounded fibres is closed.
* `ConvexAnalysis.IsLocallyBoundedClosedGraph.image2`,
  `ConvexAnalysis.IsLocallyBoundedClosedGraph.image`,
  `ConvexAnalysis.IsLocallyBoundedClosedGraph.pi`,
  `ConvexAnalysis.IsLocallyBoundedClosedGraph.comp_continuous`: continuous images, products and
  compositions of locally bounded correspondences with closed graphs in proper spaces have closed
  graphs and are locally bounded.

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

/-! ### Closed projections and locally bounded correspondences -/

section Projection

/-- The projection of a closed set `S ⊆ X × Y` to `X` is closed if near every point of `X` the
fibres of `S` lie in a common compact set. -/
theorem isClosed_image_fst_of_isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set (X × Y)} (hS : IsClosed S)
    (hb : ∀ x, ∃ U ∈ 𝓝 x, ∃ K, IsCompact K ∧ ∀ p ∈ S, p.1 ∈ U → p.2 ∈ K) :
    IsClosed (Prod.fst '' S) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  obtain ⟨U, hU, K, hK, hSK⟩ := hb x
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let T : Set (X × K) := {p | (p.1, (p.2 : Y)) ∈ S}
  have hT : IsClosed T :=
    hS.preimage (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hTc : IsClosed (Prod.fst '' T) := isClosedMap_fst_of_compactSpace _ hT
  have hx' : x ∈ closure (Prod.fst '' T) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro t ht
    obtain ⟨_, ⟨hzt, hzU⟩, p, hp, rfl⟩ := hx (t ∩ U) (inter_mem ht hU)
    exact ⟨p.1, hzt, (p.1, ⟨p.2, hSK p hp hzU⟩), hp, rfl⟩
  obtain ⟨p, hp, rfl⟩ := hTc.closure_subset hx'
  exact ⟨(p.1, p.2), hp, rfl⟩

/-- The projection of a closed set `S ⊆ X × Y` to `X`, for `Y` a proper metric space, is closed if
near every point of `X` the fibres of `S` are uniformly bounded. -/
theorem isClosed_image_fst_of_isBounded {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    [ProperSpace Y] {S : Set (X × Y)} (hS : IsClosed S)
    (hb : ∀ x, ∃ U ∈ 𝓝 x, Bornology.IsBounded {y | ∃ x' ∈ U, (x', y) ∈ S}) :
    IsClosed (Prod.fst '' S) :=
  isClosed_image_fst_of_isCompact hS fun x ↦ by
    obtain ⟨U, hU, hB⟩ := hb x
    exact ⟨U, hU, _, hB.isCompact_closure, fun p hp hpU ↦ subset_closure ⟨p.1, hpU, hp⟩⟩

end Projection

section LocallyBounded

variable {X : Type*} [TopologicalSpace X]

/-- A correspondence `Φ : X → Set Y` into a pseudo-metric space with **nonempty values, a closed
graph, and locally bounded**: every point has a neighbourhood on which the values lie in a
bounded set. These are the hypotheses on conservative fields
[BoltePauwels2021, Lemma 2][BoltePauwels2021], and Clarke's generalized gradient of a locally
Lipschitz function has them. In a proper space the values are compact
(`ConvexAnalysis.IsLocallyBoundedClosedGraph.isCompact`). -/
structure IsLocallyBoundedClosedGraph {Y : Type*} [PseudoMetricSpace Y] (Φ : X → Set Y) :
    Prop where
  /-- The values are nonempty. -/
  nonempty : ∀ x, (Φ x).Nonempty
  /-- The graph is closed. -/
  isClosed_graph : IsClosed {p : X × Y | p.2 ∈ Φ p.1}
  /-- `Φ` is locally bounded. -/
  locallyBounded : ∀ x, ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ y ∈ U, Φ y)

namespace IsLocallyBoundedClosedGraph

variable {Y Y₁ Y₂ Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂]
  [MetricSpace Z] {Φ Φ' : X → Set Y} {Φ₁ : X → Set Y₁} {Φ₂ : X → Set Y₂}

/-- In a proper space the values are compact. -/
theorem isCompact [ProperSpace Y] (h : IsLocallyBoundedClosedGraph Φ) (x : X) :
    IsCompact (Φ x) := by
  obtain ⟨U, hU, hB⟩ := h.locallyBounded x
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (hB.subset (subset_biUnion_of_mem (u := Φ) (mem_of_mem_nhds hU)))
  exact h.isClosed_graph.preimage (Continuous.prodMk_right x)

/-- A smaller correspondence with nonempty values and a closed graph. -/
theorem mono (h : IsLocallyBoundedClosedGraph Φ) (hne : ∀ x, (Φ' x).Nonempty)
    (hcl : IsClosed {p : X × Y | p.2 ∈ Φ' p.1}) (hsub : ∀ x, Φ' x ⊆ Φ x) :
    IsLocallyBoundedClosedGraph Φ' where
  nonempty := hne
  isClosed_graph := hcl
  locallyBounded x := by
    obtain ⟨U, hU, hB⟩ := h.locallyBounded x
    exact ⟨U, hU, hB.subset (iUnion₂_mono fun y _ ↦ hsub y)⟩

/-- Composition with a continuous map. -/
theorem comp_continuous {W : Type*} [TopologicalSpace W] (h : IsLocallyBoundedClosedGraph Φ)
    {g : W → X} (hg : Continuous g) : IsLocallyBoundedClosedGraph fun w ↦ Φ (g w) where
  nonempty w := h.nonempty (g w)
  isClosed_graph := h.isClosed_graph.preimage (f := fun p : W × Y ↦ (g p.1, p.2)) (by fun_prop)
  locallyBounded w := by
    obtain ⟨U, hU, hB⟩ := h.locallyBounded (g w)
    exact ⟨g ⁻¹' U, hg.continuousAt.preimage_mem_nhds hU,
      hB.subset (iUnion₂_subset fun v hv ↦ subset_biUnion_of_mem (u := Φ) hv)⟩

/-- **Continuous images of pairs**: if `Φ₁` and `Φ₂` have nonempty values, closed graphs and are
locally bounded in proper spaces, so is `x ↦ φ '' (Φ₁ x ×ˢ Φ₂ x)` for continuous `φ`. -/
theorem image2 [ProperSpace Y₁] [ProperSpace Y₂] (h₁ : IsLocallyBoundedClosedGraph Φ₁)
    (h₂ : IsLocallyBoundedClosedGraph Φ₂) (φ : Y₁ → Y₂ → Z) (hφ : Continuous (Function.uncurry φ)) :
    IsLocallyBoundedClosedGraph fun x ↦ Set.image2 φ (Φ₁ x) (Φ₂ x) where
  nonempty x := (h₁.nonempty x).image2 (h₂.nonempty x)
  isClosed_graph := by
    let S : Set ((X × Z) × (Y₁ × Y₂)) :=
      {q | q.2.1 ∈ Φ₁ q.1.1 ∧ q.2.2 ∈ Φ₂ q.1.1 ∧ q.1.2 = φ q.2.1 q.2.2}
    have hS : IsClosed S :=
      (h₁.isClosed_graph.preimage (f := fun q : (X × Z) × (Y₁ × Y₂) ↦ (q.1.1, q.2.1))
        (by fun_prop)).inter ((h₂.isClosed_graph.preimage
        (f := fun q : (X × Z) × (Y₁ × Y₂) ↦ (q.1.1, q.2.2)) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (hφ.comp continuous_snd)))
    have he : Prod.fst '' S = {p : X × Z | p.2 ∈ Set.image2 φ (Φ₁ p.1) (Φ₂ p.1)} := by
      ext ⟨x, z⟩
      constructor
      · rintro ⟨⟨⟨x', z'⟩, y₁, y₂⟩, ⟨h1, h2, hz⟩, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨y₁, h1, y₂, h2, hz.symm⟩
      · rintro ⟨y₁, h1, y₂, h2, rfl⟩
        exact ⟨((x, φ y₁ y₂), y₁, y₂), ⟨h1, h2, rfl⟩, rfl⟩
    rw [← he]
    refine isClosed_image_fst_of_isBounded hS fun p ↦ ?_
    obtain ⟨U₁, hU₁, hB₁⟩ := h₁.locallyBounded p.1
    obtain ⟨U₂, hU₂, hB₂⟩ := h₂.locallyBounded p.1
    refine ⟨Prod.fst ⁻¹' (U₁ ∩ U₂), continuous_fst.continuousAt.preimage_mem_nhds
      (inter_mem hU₁ hU₂), (hB₁.prod hB₂).subset ?_⟩
    rintro ⟨y₁, y₂⟩ ⟨q, ⟨hq1, hq2⟩, h1, h2, -⟩
    exact ⟨mem_iUnion₂.2 ⟨_, hq1, h1⟩, mem_iUnion₂.2 ⟨_, hq2, h2⟩⟩
  locallyBounded x := by
    obtain ⟨U₁, hU₁, hB₁⟩ := h₁.locallyBounded x
    obtain ⟨U₂, hU₂, hB₂⟩ := h₂.locallyBounded x
    refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, ((hB₁.isCompact_closure.prod
      hB₂.isCompact_closure).image hφ).isBounded.subset ?_⟩
    intro z hz
    obtain ⟨y, ⟨hy1, hy2⟩, y₁, h1, y₂, h2, rfl⟩ := mem_iUnion₂.1 hz
    exact ⟨(y₁, y₂), ⟨subset_closure (mem_iUnion₂.2 ⟨y, hy1, h1⟩),
      subset_closure (mem_iUnion₂.2 ⟨y, hy2, h2⟩)⟩, rfl⟩

/-- A constant correspondence with a nonempty closed bounded value. -/
theorem const {K : Set Y} (hne : K.Nonempty) (hcl : IsClosed K) (hb : Bornology.IsBounded K) :
    IsLocallyBoundedClosedGraph fun _ : X ↦ K where
  nonempty _ := hne
  isClosed_graph := hcl.preimage continuous_snd
  locallyBounded _ := ⟨univ, univ_mem, hb.subset (iUnion₂_subset fun _ _ ↦ Subset.rfl)⟩

/-- **Continuous images**: `x ↦ φ '' Φ x` for continuous `φ`, in a proper space. -/
theorem image [ProperSpace Y] (h : IsLocallyBoundedClosedGraph Φ) (φ : Y → Z)
    (hφ : Continuous φ) : IsLocallyBoundedClosedGraph fun x ↦ φ '' Φ x := by
  have h2 := h.image2 (const (X := X) (singleton_nonempty (0 : ℝ)) isClosed_singleton
    Bornology.isBounded_singleton) (fun y _ ↦ φ y) (hφ.comp continuous_fst)
  simpa only [image2_singleton_right] using h2

/-- **Finite products**: `x ↦ ∏ i, Φ i x`. -/
theorem pi {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, PseudoMetricSpace (Y i)]
    {Φ : ∀ i, X → Set (Y i)} (h : ∀ i, IsLocallyBoundedClosedGraph (Φ i)) :
    IsLocallyBoundedClosedGraph fun x ↦ univ.pi fun i ↦ Φ i x where
  nonempty x := univ_pi_nonempty_iff.2 fun i ↦ (h i).nonempty x
  isClosed_graph := by
    have e : {p : X × (∀ i, Y i) | p.2 ∈ univ.pi fun i ↦ Φ i p.1} =
        ⋂ i, (fun p : X × (∀ i, Y i) ↦ (p.1, p.2 i)) ⁻¹' {q | q.2 ∈ Φ i q.1} := by
      ext p
      simp
    rw [e]
    exact isClosed_iInter fun i ↦ (h i).isClosed_graph.preimage (by fun_prop)
  locallyBounded x := by
    choose U hU hB using fun i ↦ (h i).locallyBounded x
    refine ⟨⋂ i, U i, iInter_mem.2 hU,
      (Bornology.isBounded_pi.2 (Or.inr hB)).subset fun y hy ↦ ?_⟩
    obtain ⟨z, hz, hy⟩ := mem_iUnion₂.1 hy
    exact fun i _ ↦ mem_iUnion₂.2 ⟨z, mem_iInter.1 hz i, hy i (mem_univ i)⟩

end IsLocallyBoundedClosedGraph

end LocallyBounded

end ConvexAnalysis
