/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Cluster points of sequences

The set `ω = {z | MapClusterPt z atTop x}` of cluster points of a bounded sequence `x` in a proper
metric space is nonempty and compact, the sequence approaches it, `dist (x k, ω) → 0`, and it is
connected if the steps `dist (x (k + 1), x k)` tend to `0`. These are the generic parts of the
properties of the limit set of descent methods [BST, Lemma 3.5 (ii), (iii) and
Remark 3.3][BolteSabachTeboulle2014], used for PALM and the proximal gradient method in
`PALM.lean`.

## Main statements

* `ConvexAnalysis.nonempty_setOf_mapClusterPt`, `ConvexAnalysis.isCompact_setOf_mapClusterPt`:
  the cluster points of a bounded sequence form a nonempty compact set.
* `ConvexAnalysis.tendsto_infDist_setOf_mapClusterPt`: `dist (x k, ω) → 0`.
* `ConvexAnalysis.isConnected_setOf_mapClusterPt`: **the cluster points of a bounded sequence with
  vanishing steps form a connected set**.
* `ConvexAnalysis.exists_seq_tendsto_iff_mapClusterPt`,
  `ConvexAnalysis.mapClusterPt_nhdsWithin_iff_forall_exists`: the limits of `D (xs k)` along
  sequences `xs k → x` in a set are the cluster points of `D` at `x` within this set, and a
  criterion with `ε`; for the limits of gradients and of derivatives behind Clarke's generalized
  gradient and Jacobian.

## Implementation notes

The cluster points are Mathlib's `MapClusterPt z atTop x`. Mathlib's `omegaLimit` (of a flow) has
no connectedness result, and no open Mathlib pull request proposes one (searched for "cluster
points connected" and "omega limit connected"). The proof of connectedness follows
[BST, Lemma 3.5 (iii)][BolteSabachTeboulle2014], with disjoint thickenings of the two parts of a
separation in place of the function `dist (z, A) / (dist (z, A) + dist (z, B))`.

## References

* [J. Bolte, S. Sabach, M. Teboulle, *Proximal alternating linearized minimization for nonconvex
  and nonsmooth problems*][BolteSabachTeboulle2014], Math. Program. 146 (2014), 459–494; results
  are cited with the numbers of the authors' public version (Lemma 3.5, Remark 3.3).

## Tags

cluster point, limit set, omega limit, connected, proper metric space, bounded sequence
-/

@[expose] public section

open Set Filter Topology Metric

namespace ConvexAnalysis

section NhdsWithin

variable {X Y : Type*} {D : X → Y} {s : Set X} {x : X} {y : Y}

/-- Limits of `D (xs k)` along sequences `xs k → x` in `s` are the cluster points of `D` at `x`
within `s`. -/
theorem exists_seq_tendsto_iff_mapClusterPt [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y] :
    (∃ xs : ℕ → X, Tendsto xs atTop (𝓝 x) ∧ (∀ k, xs k ∈ s) ∧
      Tendsto (fun k ↦ D (xs k)) atTop (𝓝 y)) ↔ MapClusterPt y (𝓝[s] x) D := by
  refine ⟨fun ⟨xs, hx, hs, hD⟩ ↦ hD.mapClusterPt.of_comp
    (tendsto_nhdsWithin_iff.2 ⟨hx, .of_forall hs⟩), fun h ↦ ?_⟩
  obtain ⟨xs, hD, hx⟩ := h.exists_seq_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_nhdsWithin_iff.1 hx).2
  exact ⟨fun k ↦ xs (k + N), (tendsto_add_atTop_iff_nat N).2 (tendsto_nhdsWithin_iff.1 hx).1,
    fun k ↦ hN _ (Nat.le_add_left N k), (tendsto_add_atTop_iff_nat N).2 hD⟩

/-- Cluster points of `D` at `x` within `s` with `ε`. -/
theorem mapClusterPt_nhdsWithin_iff_forall_exists [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    MapClusterPt y (𝓝[s] x) D ↔ ∀ ε > 0, ∃ z ∈ s, dist z x < ε ∧ dist (D z) y < ε := by
  refine mapClusterPt_iff_frequently.trans ⟨fun h ε hε ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨z, h1, h2, h3⟩ := ((h _ (ball_mem_nhds y hε)).and_eventually
      (inter_mem_nhdsWithin s (ball_mem_nhds x hε))).exists
    exact ⟨z, h2, h3, h1⟩
  · obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    refine nhdsWithin_basis_ball.frequently_iff.2 fun {δ} hδ ↦ ?_
    obtain ⟨z, hz, h1, h2⟩ := h (min ε δ) (lt_min hε hδ)
    exact ⟨z, ⟨h1.trans_le (min_le_right _ _), hz⟩, hεt (h2.trans_le (min_le_left _ _))⟩

end NhdsWithin

variable {X : Type*} [MetricSpace X] {x : ℕ → X}

/-- A bounded sequence in a proper metric space has a cluster point. -/
theorem nonempty_setOf_mapClusterPt [ProperSpace X] (hx : Bornology.IsBounded (range x)) :
    {z | MapClusterPt z atTop x}.Nonempty := by
  obtain ⟨z, -, ψ, hψ, hxψ⟩ := tendsto_subseq_of_bounded hx fun n ↦ mem_range_self n
  exact ⟨z, MapClusterPt.of_comp hψ.tendsto_atTop hxψ.mapClusterPt⟩

/-- The set of cluster points of a bounded sequence in a proper metric space is compact. -/
theorem isCompact_setOf_mapClusterPt [ProperSpace X] (hx : Bornology.IsBounded (range x)) :
    IsCompact {z | MapClusterPt z atTop x} := by
  refine hx.isCompact_closure.of_isClosed_subset isClosed_setOfPred_clusterPt fun z hz ↦ ?_
  exact closure_mono (image_subset_range _ _) (mapClusterPt_atTop_iff_forall_mem_closure.1 hz 0)

/-- A bounded sequence in a proper metric space approaches the set of its cluster points:
`dist (x k, ω) → 0`. -/
theorem tendsto_infDist_setOf_mapClusterPt [ProperSpace X] (hx : Bornology.IsBounded (range x)) :
    Tendsto (fun k ↦ infDist (x k) {z | MapClusterPt z atTop x}) atTop (𝓝 0) := by
  set ω := {z | MapClusterPt z atTop x}
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le infDist_nonneg,
    fun ε hε ↦ ?_⟩
  by_contra h
  obtain ⟨φ, hφ, hφε⟩ := extraction_of_frequently_atTop (not_eventually.1 h)
  obtain ⟨z, -, ψ, hψ, hxψ⟩ := tendsto_subseq_of_bounded (x := x ∘ φ)
    (hx.subset (range_comp_subset_range φ x)) fun n ↦ mem_range_self n
  have hz : z ∈ ω := MapClusterPt.of_comp (hφ.comp hψ).tendsto_atTop hxψ.mapClusterPt
  have hd : Tendsto (fun j ↦ dist (x (φ (ψ j))) z) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hxψ
  obtain ⟨j, hj⟩ := ((tendsto_order.1 hd).2 ε hε).exists
  exact hφε (ψ j) ((infDist_le_dist_of_mem hz).trans_lt hj)

/-- **The cluster points of a sequence with vanishing steps form a connected set**: if `x` is
bounded in a proper metric space and `dist (x (k + 1)) (x k) → 0`, the set of cluster points is
connected ([BST, Lemma 3.5 (iii)][BolteSabachTeboulle2014], where it is proved for PALM, and
[BST, Remark 3.3][BolteSabachTeboulle2014]). -/
theorem isConnected_setOf_mapClusterPt [ProperSpace X] (hx : Bornology.IsBounded (range x))
    (hd : Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0)) :
    IsConnected {z | MapClusterPt z atTop x} := by
  set ω := {z | MapClusterPt z atTop x}
  have hω : IsCompact ω := isCompact_setOf_mapClusterPt hx
  refine ⟨nonempty_setOf_mapClusterPt hx,
    (isPreconnected_iff_subset_of_fully_disjoint_closed hω.isClosed).2 fun u v hu hv huv hdisj ↦ ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨a, haω, hau⟩ := not_subset.1 hne.1
  obtain ⟨b, hbω, hbv⟩ := not_subset.1 hne.2
  have hav : a ∈ v := (huv haω).resolve_left hau
  have hbu : b ∈ u := (huv hbω).resolve_right hbv
  -- the parts of `ω` in `u` and in `v` have disjoint thickenings
  obtain ⟨δ, hδ, hδdisj⟩ := Disjoint.exists_thickenings
    (hdisj.mono inter_subset_right inter_subset_right) (hω.inter_right hu) (hω.isClosed.inter hv)
  set U := thickening (δ / 2) (ω ∩ u)
  set V := thickening (δ / 2) (ω ∩ v)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  -- eventually the sequence lies in `U ∪ V` and its steps are shorter than `δ / 2`
  have hUV : ∀ᶠ k in atTop, x k ∈ U ∪ V := by
    filter_upwards [(tendsto_order.1 (tendsto_infDist_setOf_mapClusterPt hx)).2 _ hδ2] with k hk
    obtain ⟨w, hwω, hw⟩ := (infDist_lt_iff (nonempty_setOf_mapClusterPt hx)).1 hk
    rcases huv hwω with hwu | hwv
    · exact Or.inl (mem_thickening_iff.2 ⟨w, ⟨hwω, hwu⟩, hw⟩)
    · exact Or.inr (mem_thickening_iff.2 ⟨w, ⟨hwω, hwv⟩, hw⟩)
  have hstep : ∀ᶠ k in atTop, dist (x (k + 1)) (x k) < δ / 2 := (tendsto_order.1 hd).2 _ hδ2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hUV.and (hstep.and ((tendsto_add_atTop_nat 1).eventually
    hUV)))
  -- from `U` the sequence cannot jump to `V`
  have hstay : ∀ k ≥ N, x k ∈ U → x (k + 1) ∈ U := by
    intro k hk hkU
    obtain ⟨-, hks, hk1⟩ := hN k hk
    obtain ⟨w, hw, hdw⟩ := mem_thickening_iff.1 hkU
    have hδw : x (k + 1) ∈ thickening δ (ω ∩ u) :=
      mem_thickening_iff.2 ⟨w, hw, by linarith [dist_triangle (x (k + 1)) (x k) w]⟩
    refine hk1.resolve_right fun hV ↦ ?_
    exact hδdisj.le_bot ⟨hδw, thickening_mono (by linarith) _ hV⟩
  -- `b ∈ u` is a cluster point, so the sequence enters `U` after `N`
  obtain ⟨k₀, hk₀N, hk₀U⟩ := ((mapClusterPt_iff_frequently.1 hbω) U
    (isOpen_thickening.mem_nhds (self_subset_thickening hδ2 _ ⟨hbω, hbu⟩))).forall_exists_of_atTop N
  have hall : ∀ n, x (k₀ + n) ∈ U := by
    intro n
    induction n with
    | zero => exact hk₀U
    | succ n ih => exact hstay (k₀ + n) (by omega) ih
  -- and `a ∈ v` is a cluster point, so it enters `V` after `k₀`
  obtain ⟨k₁, hk₁, hk₁V⟩ := ((mapClusterPt_iff_frequently.1 haω) V
    (isOpen_thickening.mem_nhds (self_subset_thickening hδ2 _ ⟨haω, hav⟩))).forall_exists_of_atTop
    k₀
  have hk₁U := hall (k₁ - k₀)
  rw [Nat.add_sub_cancel' hk₁] at hk₁U
  exact hδdisj.le_bot ⟨thickening_mono (by linarith) _ hk₁U, thickening_mono (by linarith) _ hk₁V⟩

end ConvexAnalysis
