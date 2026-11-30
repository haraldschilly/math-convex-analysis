/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Brouwer
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Kakutani's fixed point theorem

## Main results

* `ConvexAnalysis.upperHemicontinuousWithinAt_of_isClosed_graph`: a correspondence with closed
  graph and values in a compact set is upper hemicontinuous.
* `ConvexAnalysis.exists_mem_convexHull_biUnion_ball`: approximate fixed points, from Brouwer's
  theorem.
* `ConvexAnalysis.exists_mem_self_of_isClosed_graph`: **Kakutani's fixed point theorem**. A
  correspondence `Φ` on a nonempty compact convex set `K` of a finite-dimensional real normed
  space, with nonempty convex values in `K` and closed graph, has a fixed point `x ∈ Φ x`. The
  variant `exists_mem_self_of_isClosed_graph'` asks for a closed graph in `E × E`.

## Implementation notes

Kakutani's theorem is derived from Brouwer's (`ConvexAnalysis.Brouwer`): for `ε > 0`, a partition
of unity subordinate to a finite cover of `K` by `ε`-balls and a selection `y i ∈ Φ (x i)` give a
continuous self-map of `K` whose fixed points `z` are convex combinations of values `Φ x` at points
`x` with `dist x z < ε` (`exists_mem_convexHull_biUnion_ball`). Upper hemicontinuity and convexity
of the values give `x ∈ cthickening δ (Φ x)` for every `δ > 0` at a limit point `x` of these `z` as
`ε → 0`, and the values are closed. No Carathéodory argument is needed.

Mathlib has upper hemicontinuity of correspondences (`UpperHemicontinuousWithinAt`) but no
Kakutani theorem, and no lemma from a closed graph to upper hemicontinuity.

## References

* S. Kakutani, *A generalization of Brouwer's fixed point theorem*, Duke Math. J. 8 (1941),
  457–459.
-/

public section

open Set Filter Metric Topology Function

namespace ConvexAnalysis

/-! ### Closed graph and upper hemicontinuity -/

section Hemicontinuity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A correspondence `Φ` on `s` with closed graph `{(x, y) | x ∈ s, y ∈ Φ x}` and values in a
compact set is upper hemicontinuous within `s`, at every point. -/
theorem upperHemicontinuousWithinAt_of_isClosed_graph {s : Set X} {K : Set Y}
    (hK : IsCompact K) {Φ : X → Set Y} (hΦK : ∀ x ∈ s, Φ x ⊆ K)
    (hΦg : IsClosed {p : X × Y | p.1 ∈ s ∧ p.2 ∈ Φ p.1}) (x : X) :
    UpperHemicontinuousWithinAt Φ s x := by
  refine .of_forall_isOpen fun U hU hxU ↦ ?_
  obtain ⟨V, W, hV, -, hxV, hW, hVW⟩ := generalized_tube_lemma isCompact_singleton
    (hK.diff hU) hΦg.isOpen_compl (by
      rintro ⟨z, y⟩ ⟨rfl, -, hyU⟩ ⟨-, hy⟩
      exact hyU (hxU hy))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (hxV rfl)), self_mem_nhdsWithin]
    with z hzV hzs y hy
  by_contra hyU
  exact hVW (mk_mem_prod hzV (hW ⟨hΦK z hzs hy, hyU⟩)) ⟨hzs, hy⟩

/-- A correspondence on `s` with closed graph and values in a compact set is upper
hemicontinuous on `s`. -/
theorem upperHemicontinuousOn_of_isClosed_graph {s : Set X} {K : Set Y}
    (hK : IsCompact K) {Φ : X → Set Y} (hΦK : ∀ x ∈ s, Φ x ⊆ K)
    (hΦg : IsClosed {p : X × Y | p.1 ∈ s ∧ p.2 ∈ Φ p.1}) : UpperHemicontinuousOn Φ s :=
  fun x _ ↦ upperHemicontinuousWithinAt_of_isClosed_graph hK hΦK hΦg x

end Hemicontinuity

/-! ### Kakutani's fixed point theorem -/

section Kakutani

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Approximate fixed points** of a correspondence: if `Φ` has nonempty values in a nonempty
compact convex set `K`, then for every `ε > 0` some `z ∈ K` is a convex combination of values
`Φ x` at points `x ∈ K` with `dist x z < ε`. -/
theorem exists_mem_convexHull_biUnion_ball {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {Φ : E → Set E} (hΦK : ∀ x ∈ K, Φ x ⊆ K)
    (hΦne : ∀ x ∈ K, (Φ x).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ K, z ∈ convexHull ℝ (⋃ x ∈ K ∩ ball z ε, Φ x) := by
  obtain ⟨t, htK, htf, hKt⟩ := finite_cover_balls_of_compact hK hε
  lift t to Finset E using htf
  choose! y hy using hΦne
  have hw0 : ∀ z x : E, 0 ≤ max 0 (ε - dist z x) := fun _ _ ↦ le_max_left _ _
  have hwpos : ∀ z ∈ K, 0 < ∑ x ∈ t, max 0 (ε - dist z x) := by
    intro z hz
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (hKt hz)
    exact Finset.sum_pos' (fun x _ ↦ hw0 z x)
      ⟨x, hxt, lt_max_of_lt_right (sub_pos.2 (mem_ball.1 hzx))⟩
  have hc : ∀ x : E, Continuous fun z ↦ max 0 (ε - dist z x) := fun x ↦ by fun_prop
  obtain ⟨z, hzK, hz⟩ := exists_isFixedPt_of_isCompact_of_convex
    (f := fun z ↦ t.centerMass (fun x ↦ max 0 (ε - dist z x)) y) hK hKc hne
    (((continuous_finsetSum _ fun x _ ↦ hc x).continuousOn.inv₀
      fun z hz ↦ (hwpos z hz).ne').smul
      (continuous_finsetSum _ fun x _ ↦ (hc x).smul continuous_const).continuousOn)
    (fun z hz ↦ hKc.centerMass_mem (fun x _ ↦ hw0 z x) (hwpos z hz)
      fun x hx ↦ hΦK x (htK hx) (hy x (htK hx)))
  refine ⟨z, hzK, ?_⟩
  have := (t.filter fun x ↦ max 0 (ε - dist z x) ≠ 0).centerMass_mem_convexHull
    (s := ⋃ x ∈ K ∩ ball z ε, Φ x) (fun x _ ↦ hw0 z x)
    (by rw [Finset.sum_filter_ne_zero]; exact hwpos z hzK) (z := y) fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      have hxz : dist z x < ε := by
        by_contra! h
        exact hx.2 (max_eq_left (sub_nonpos.2 h))
      exact mem_biUnion ⟨htK hx.1, mem_ball_comm.1 hxz⟩ (hy x (htK hx.1))
  rwa [Finset.centerMass_filter_ne_zero, hz.eq] at this

/-- **Kakutani's fixed point theorem**. Let `K` be a nonempty compact convex set in a
finite-dimensional real normed space, and `Φ` a correspondence on `K` with nonempty convex
values in `K` whose graph `{(x, y) | x ∈ K, y ∈ Φ x}` is closed. Then `Φ` has a fixed point:
`x ∈ Φ x` for some `x ∈ K`. -/
theorem exists_mem_self_of_isClosed_graph {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {Φ : E → Set E} (hΦK : ∀ x ∈ K, Φ x ⊆ K)
    (hΦne : ∀ x ∈ K, (Φ x).Nonempty) (hΦc : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦg : IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ Φ p.1}) :
    ∃ x ∈ K, x ∈ Φ x := by
  choose z hzK hz using fun n : ℕ ↦
    exists_mem_convexHull_biUnion_ball hK hKc hne hΦK hΦne (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨x, hxK, φ, hφ, hlim⟩ := hK.tendsto_subseq hzK
  refine ⟨x, hxK, ?_⟩
  have hclosed : IsClosed (Φ x) := by
    have : Φ x = (fun y ↦ (x, y)) ⁻¹' {p : E × E | p.1 ∈ K ∧ p.2 ∈ Φ p.1} := by
      ext y
      simp [hxK]
    rw [this]
    exact hΦg.preimage (by fun_prop)
  rw [← hclosed.closure_eq, closure_eq_iInter_cthickening]
  refine mem_iInter₂.2 fun δ hδ ↦ closure_thickening_subset_cthickening δ _ ?_
  obtain ⟨η, hη, hηΦ⟩ := Metric.mem_nhdsWithin_iff.1
    ((upperHemicontinuousWithinAt_of_isClosed_graph hK hΦK hΦg x).forall_isOpen _
      isOpen_thickening (self_subset_thickening hδ _))
  refine mem_closure_of_tendsto hlim ?_
  have h1 := Metric.tendsto_nhds.1 hlim (η / 2) (half_pos hη)
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
    (gt_mem_nhds (half_pos hη))
  filter_upwards [h1, h2] with n hn1 hn2
  refine convexHull_min ?_ ((hΦc x hxK).thickening δ) (hz (φ n))
  refine iUnion₂_subset fun w ⟨hwK, hw⟩ ↦ hηΦ ⟨mem_ball.2 ?_, hwK⟩
  calc dist w x ≤ dist w (z (φ n)) + dist (z (φ n)) x := dist_triangle _ _ _
    _ < η / 2 + η / 2 := add_lt_add ((mem_ball.1 hw).trans hn2) hn1
    _ = η := add_halves η

/-- **Kakutani's fixed point theorem**, for a correspondence `Φ` with closed graph
`{(x, y) | y ∈ Φ x}` in `E × E` and nonempty convex values in `K` on `K`. -/
theorem exists_mem_self_of_isClosed_graph' {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {Φ : E → Set E} (hΦK : ∀ x ∈ K, Φ x ⊆ K)
    (hΦne : ∀ x ∈ K, (Φ x).Nonempty) (hΦc : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦg : IsClosed {p : E × E | p.2 ∈ Φ p.1}) :
    ∃ x ∈ K, x ∈ Φ x :=
  exists_mem_self_of_isClosed_graph hK hKc hne hΦK hΦne hΦc
    ((hK.isClosed.preimage continuous_fst).inter hΦg)

end Kakutani

end ConvexAnalysis
