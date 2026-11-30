/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Schauder
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Kakutani's fixed point theorem

## Main results

* `ConvexAnalysis.upperHemicontinuousWithinAt_of_isClosed_graph`: a correspondence with closed
  graph and values in a compact set is upper hemicontinuous; `ConvexAnalysis.isClosed_graph_iff`:
  for values in a compact subset of a regular space, a closed graph is the same as upper
  hemicontinuity with closed values.
* `ConvexAnalysis.exists_mem_convexHull_biUnion_ball`: approximate fixed points, from Schauder's
  theorem.
* `ConvexAnalysis.exists_mem_self_of_isClosed_graph`: **Kakutani's fixed point theorem** in real
  normed spaces. A correspondence `Φ` on a nonempty compact convex set `K` of a real normed
  space, with nonempty convex values in `K` and closed graph, has a fixed point `x ∈ Φ x`. The
  variant `exists_mem_self_of_isClosed_graph'` asks for a closed graph in `E × E`, and
  `exists_mem_self_of_upperHemicontinuousOn` is the textbook form with an upper hemicontinuous
  correspondence with closed values. Kakutani proved the theorem in finite dimension,
  Bohnenblust and Karlin in Banach spaces; the Kakutani–Fan–Glicksberg theorem
  (`ConvexAnalysis.KakutaniFanGlicksberg`) extends it to locally convex spaces.

## Implementation notes

Kakutani's theorem is derived from Schauder's (`ConvexAnalysis.Schauder`), which replaces
Brouwer's theorem in Kakutani's proof: for `ε > 0`, the Schauder projection
(`ConvexAnalysis.continuousOn_centerMass_max_sub_dist`) for a finite cover of `K` by `ε`-balls,
with a selection `y i ∈ Φ (x i)` at the centres as values, is a continuous self-map of `K` whose
fixed points `z` are convex combinations of values `Φ x` at points `x` with `dist x z < ε`
(`exists_mem_convexHull_biUnion_ball`). Upper hemicontinuity and convexity of the values give
`x ∈ cthickening δ (Φ x)` for every `δ > 0` at a limit point `x` of these `z` as `ε → 0`, and the
values are closed. No Carathéodory argument is needed, and no finite dimension.

Mathlib has upper hemicontinuity of correspondences (`UpperHemicontinuousWithinAt`) and the
sequential closed-graph criterion at a point (`UpperHemicontinuousAt.of_sequences`), but no
topological closed-graph criterion within a set and no Kakutani theorem.

## References

* H. F. Bohnenblust, S. Karlin, *On a theorem of Ville*, in: Contributions to the Theory of
  Games I, Ann. of Math. Stud. 24, Princeton University Press, 1950, 155–160.
* S. Kakutani, *A generalization of Brouwer's fixed point theorem*, Duke Math. J. 8 (1941),
  457–459.
-/

public section

open Set Filter Metric Topology Function

namespace ConvexAnalysis

/-! ### Closed graph and upper hemicontinuity -/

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

/-! ### Kakutani's fixed point theorem -/

section Kakutani

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Approximate fixed points** of a correspondence: if `Φ` has nonempty values in a nonempty
compact convex set `K`, then for every `ε > 0` some `z ∈ K` is a convex combination of values
`Φ x` at points `x ∈ K` with `dist x z < ε`. -/
theorem exists_mem_convexHull_biUnion_ball {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {Φ : E → Set E} (hΦK : ∀ x ∈ K, Φ x ⊆ K)
    (hΦne : ∀ x ∈ K, (Φ x).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ K, z ∈ convexHull ℝ (⋃ x ∈ K ∩ ball z ε, Φ x) := by
  obtain ⟨t, htK, htf, hKt⟩ := finite_cover_balls_of_compact hK hε
  have : Fintype t := htf.fintype
  set a : t → E := Subtype.val
  have hKt' : K ⊆ ⋃ i, ball (a i) ε := fun z hz ↦ by
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hKt hz)
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hzx⟩
  choose! y hy using hΦne
  -- the Schauder projection with the values `y (a i) ∈ Φ (a i)`
  have hmem : ∀ z ∈ K, Finset.univ.centerMass (fun i ↦ max 0 (ε - dist z (a i))) (y ∘ a) ∈
      convexHull ℝ (⋃ x ∈ K ∩ ball z ε, Φ x) := fun z hz ↦ by
    refine convexHull_mono ?_ (centerMass_max_sub_dist_mem_convexHull a (y ∘ a) (hKt' hz))
    rintro _ ⟨i, hi, rfl⟩
    exact mem_biUnion ⟨htK i.2, mem_ball'.2 hi⟩ (hy _ (htK i.2))
  obtain ⟨z, hzK, hz⟩ := exists_isFixedPt_of_isCompact_of_convex hK hKc hne
    ((continuousOn_centerMass_max_sub_dist a (y ∘ a)).mono hKt') fun z hz ↦
      convexHull_min (iUnion₂_subset fun x hx ↦ hΦK x hx.1) hKc (hmem z hz)
  have h := hmem z hzK
  rw [show Finset.univ.centerMass (fun i ↦ max 0 (ε - dist z (a i))) (y ∘ a) = z from hz.eq] at h
  exact ⟨z, hzK, h⟩

/-- **Kakutani's fixed point theorem**. Let `K` be a nonempty compact convex set in a real
normed space, and `Φ` a correspondence on `K` with nonempty convex values in `K` whose graph
`{(x, y) | x ∈ K, y ∈ Φ x}` is closed. Then `Φ` has a fixed point: `x ∈ Φ x` for some `x ∈ K`.
Kakutani proved it in finite dimension. -/
theorem exists_mem_self_of_isClosed_graph {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {Φ : E → Set E} (hΦK : ∀ x ∈ K, Φ x ⊆ K)
    (hΦne : ∀ x ∈ K, (Φ x).Nonempty) (hΦc : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦg : IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ Φ p.1}) :
    ∃ x ∈ K, x ∈ Φ x := by
  choose z hzK hz using fun n : ℕ ↦
    exists_mem_convexHull_biUnion_ball hK hKc hne hΦK hΦne (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨x, hxK, φ, hφ, hlim⟩ := hK.tendsto_subseq hzK
  refine ⟨x, hxK, ?_⟩
  have hclosed : IsClosed (Φ x) := isClosed_of_isClosed_graph hΦg hxK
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

/-- **Kakutani's fixed point theorem**, textbook form: an upper hemicontinuous correspondence on a
nonempty compact convex set `K` with nonempty closed convex values in `K` has a fixed point. -/
theorem exists_mem_self_of_upperHemicontinuousOn {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hne : K.Nonempty) {Φ : E → Set E} (hΦK : ∀ x ∈ K, Φ x ⊆ K)
    (hΦne : ∀ x ∈ K, (Φ x).Nonempty) (hΦc : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦcl : ∀ x ∈ K, IsClosed (Φ x)) (hΦ : UpperHemicontinuousOn Φ K) :
    ∃ x ∈ K, x ∈ Φ x :=
  exists_mem_self_of_isClosed_graph hK hKc hne hΦK hΦne hΦc
    (isClosed_graph_of_upperHemicontinuousOn hK.isClosed hΦ hΦcl)

end Kakutani

end ConvexAnalysis
