/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Hemicontinuity
public import ConvexAnalysis.Tychonoff

import Mathlib.Analysis.Convex.TotallyBounded

/-!
# The Kakutani–Fan–Glicksberg fixed point theorem

## Main results

* `ConvexAnalysis.exists_mem_self_of_upperHemicontinuousOn_of_locallyConvexSpace`: the
  **Kakutani–Fan–Glicksberg fixed point theorem**. An upper hemicontinuous correspondence `Φ` on a
  nonempty compact convex set `K` of a locally convex real topological vector space, with
  nonempty closed convex values in `K`, has a fixed point `x ∈ Φ x`.
* `ConvexAnalysis.exists_mem_self_of_isClosed_graph_of_locallyConvexSpace`: the same for a
  correspondence with closed graph `{(x, y) | x ∈ K, y ∈ Φ x}`, and
  `exists_mem_self_of_isClosed_graph_of_locallyConvexSpace'` with a closed graph in `E × E`.
* `ConvexAnalysis.exists_mem_self_of_isClosed_graph_of_isCompact_of_completeSpace`: in a complete
  locally convex space, the domain may be a closed convex set `C` if the values lie in a compact
  set. In Banach spaces this is the theorem of Bohnenblust and Karlin.
* `ConvexAnalysis.exists_mem_self_of_isClosed_graph`: **Kakutani's fixed point theorem**, the case
  of a real normed space. A correspondence `Φ` on a nonempty compact convex set `K`, with nonempty
  convex values in `K` and closed graph, has a fixed point `x ∈ Φ x`. The variant
  `exists_mem_self_of_isClosed_graph'` asks for a closed graph in `E × E`, and
  `exists_mem_self_of_upperHemicontinuousOn` is the textbook form with an upper hemicontinuous
  correspondence with closed values. Kakutani proved the theorem in finite dimension.

Tychonoff's theorem (`ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex_of_locallyConvexSpace`)
is the case `Φ x = {f x}` of a single-valued correspondence, but only in a Hausdorff (or just T1)
space, where the values `{f x}` are closed; without this, Tychonoff's theorem fails (see
`ConvexAnalysis.Tychonoff`). Fan and Glicksberg assume a Hausdorff space; the proof below does not
need it.

## Implementation notes

The proof is Kakutani's, with neighbourhoods of `0` in place of balls and an ultrafilter in place
of a convergent sequence. For every neighbourhood `V` of `0`, some `z ∈ K` is a convex combination
of values `Φ a` at points `a ∈ K` with `a - z ∈ V`
(`ConvexAnalysis.exists_mem_convexHull_biUnion_sub_mem`). These sets of approximate fixed points
generate a filter; let `x ∈ K` be the limit of an ultrafilter finer than it. If `x ∉ Φ x`, there
is a convex open neighbourhood `U` of `0` with `x + U` and `Φ x + U` disjoint. By upper
hemicontinuity, `Φ a ⊆ Φ x + U` for `a ∈ K` near `x`; since `Φ x + U` is convex, approximate fixed
points `z` close to `x` lie in `Φ x + U` and in `x + U`, a contradiction. For a closed convex
domain `C` and values in a compact set `L`, the closed convex hull of `L ∩ C` is compact in a
complete space (`TotallyBounded.convexHull`), and the compact case applies to it.

The relation between closed graphs and upper hemicontinuity is in `ConvexAnalysis.Kakutani`.
Mathlib has no Kakutani or Fan–Glicksberg theorem and no open pull request for them (searched on
2026-11-30).

## References

* H. F. Bohnenblust, S. Karlin, *On a theorem of Ville*, in: Contributions to the Theory of
  Games I, Ann. of Math. Stud. 24, Princeton University Press, 1950, 155–160.
* K. Fan, *Fixed-point and minimax theorems in locally convex topological linear spaces*,
  Proc. Natl. Acad. Sci. USA 38 (1952), 121–126.
* I. L. Glicksberg, *A further generalization of the Kakutani fixed point theorem, with
  application to Nash equilibrium points*, Proc. Amer. Math. Soc. 3 (1952), 170–174.
* S. Kakutani, *A generalization of Brouwer's fixed point theorem*, Duke Math. J. 8 (1941),
  457–459.
-/

public section

open Set Function Filter Topology Pointwise

namespace ConvexAnalysis

section CompactDomain

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- The **Kakutani–Fan–Glicksberg fixed point theorem**. Let `K` be a nonempty compact convex set
in a locally convex real topological vector space, and `Φ` an upper hemicontinuous
correspondence on `K` with nonempty closed convex values in `K`. Then `Φ` has a fixed point:
`x ∈ Φ x` for some `x ∈ K`. The space need not be Hausdorff. -/
theorem exists_mem_self_of_upperHemicontinuousOn_of_locallyConvexSpace {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty) {Φ : E → Set E}
    (hΦK : ∀ x ∈ K, Φ x ⊆ K) (hΦne : ∀ x ∈ K, (Φ x).Nonempty) (hΦc : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦcl : ∀ x ∈ K, IsClosed (Φ x)) (hΦ : UpperHemicontinuousOn Φ K) :
    ∃ x ∈ K, x ∈ Φ x := by
  -- the approximate fixed points for the neighbourhood `V` of `0`
  set A : Set E → Set E := fun V ↦
    {z ∈ K | z ∈ convexHull ℝ (⋃ a ∈ {a ∈ K | a - z ∈ V}, Φ a)}
  have hAm : Monotone A := fun V V' hVV' z hz ↦
    ⟨hz.1, convexHull_mono (biUnion_subset_biUnion_left
      (show {a ∈ K | a - z ∈ V} ⊆ {a ∈ K | a - z ∈ V'} from fun _ ha ↦ ⟨ha.1, hVV' ha.2⟩)) hz.2⟩
  have : ((𝓝 (0 : E)).lift' A).NeBot := (lift'_neBot_iff hAm).2 fun V hV ↦
    exists_mem_convexHull_biUnion_sub_mem hKc hne continuousOn_id hK (mapsTo_id K) hΦK hΦne hV
  set 𝓤 := Ultrafilter.of ((𝓝 (0 : E)).lift' A)
  have hA : ∀ V ∈ 𝓝 (0 : E), A V ∈ 𝓤 := fun V hV ↦ Ultrafilter.of_le _ (mem_lift' hV)
  obtain ⟨x, hxK, hx⟩ := hK.ultrafilter_le_nhds 𝓤
    (le_principal_iff.2 (mem_of_superset (hA univ univ_mem) fun z hz ↦ hz.1))
  refine ⟨x, hxK, by_contra fun hxΦ ↦ ?_⟩
  -- a convex open neighbourhood `U` of `0` with `x + (u - u') ∉ Φ x` for `u, u' ∈ U`
  have hU₀ : (fun p : E × E ↦ x + (p.1 - p.2)) ⁻¹' (Φ x)ᶜ ∈ 𝓝 (0, 0) :=
    ((hΦcl x hxK).isOpen_compl.preimage (by fun_prop)).mem_nhds (by simpa using hxΦ)
  rw [nhds_prod_eq] at hU₀
  obtain ⟨W, hW, hWW⟩ := mem_prod_self_iff.1 hU₀
  obtain ⟨U, ⟨hU0, hUo, hUc⟩, hUW⟩ := (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.1 hW
  -- by upper hemicontinuity, `Φ a ⊆ Φ x + U` for `a ∈ K ∩ M`
  obtain ⟨M, hM, hMΦ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hΦ.forall_isOpen x hxK _ hUo.add_left (subset_add_left _ hU0))
  have hadd : (fun p : E × E ↦ p.1 + p.2) ⁻¹' M ∈ 𝓝 x ×ˢ 𝓝 0 := by
    rw [← nhds_prod_eq]
    exact (continuous_add.tendsto' (x, 0) x (add_zero x)) hM
  obtain ⟨M', hM', V, hV, hMV⟩ := mem_prod_iff.1 hadd
  -- an approximate fixed point `z ∈ A V` with `z ∈ M'` and `z - x ∈ U`
  have hxU : {z | z - x ∈ U} ∈ 𝓝 x :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hUo.mem_nhds hU0)
  obtain ⟨z, ⟨hzM', hzU⟩, hzK, hz⟩ :=
    Filter.nonempty_of_mem (inter_mem (hx (inter_mem hM' hxU)) (hA V hV))
  -- `z ∈ Φ x + U`, a contradiction
  have hzΦ : z ∈ Φ x + U := by
    refine convexHull_min (iUnion₂_subset fun a ha ↦ hMΦ ⟨?_, ha.1⟩)
      ((hΦc x hxK).add hUc) hz
    simpa using hMV (mk_mem_prod hzM' ha.2)
  obtain ⟨φ, hφ, u, hu, rfl⟩ := hzΦ
  refine hWW (mk_mem_prod (hUW hzU) (hUW hu)) ?_
  simpa [add_sub_assoc] using hφ

/-- The **Kakutani–Fan–Glicksberg fixed point theorem** for a correspondence `Φ` on a nonempty
compact convex set `K` of a locally convex real topological vector space, with nonempty convex
values in `K` and closed graph `{(x, y) | x ∈ K, y ∈ Φ x}`. -/
theorem exists_mem_self_of_isClosed_graph_of_locallyConvexSpace {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hne : K.Nonempty) {Φ : E → Set E} (hΦK : ∀ x ∈ K, Φ x ⊆ K)
    (hΦne : ∀ x ∈ K, (Φ x).Nonempty) (hΦc : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦg : IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ Φ p.1}) :
    ∃ x ∈ K, x ∈ Φ x :=
  exists_mem_self_of_upperHemicontinuousOn_of_locallyConvexSpace hK hKc hne hΦK hΦne hΦc
    (fun _ hx ↦ isClosed_of_isClosed_graph hΦg hx)
    (upperHemicontinuousOn_of_isClosed_graph hK hΦK hΦg)

/-- The **Kakutani–Fan–Glicksberg fixed point theorem** for a correspondence `Φ` with closed graph
`{(x, y) | y ∈ Φ x}` in `E × E` and nonempty convex values in `K` on `K`. -/
theorem exists_mem_self_of_isClosed_graph_of_locallyConvexSpace' {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hne : K.Nonempty) {Φ : E → Set E} (hΦK : ∀ x ∈ K, Φ x ⊆ K)
    (hΦne : ∀ x ∈ K, (Φ x).Nonempty) (hΦc : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦg : IsClosed {p : E × E | p.2 ∈ Φ p.1}) :
    ∃ x ∈ K, x ∈ Φ x :=
  exists_mem_self_of_upperHemicontinuousOn_of_locallyConvexSpace hK hKc hne hΦK hΦne hΦc
    (fun x _ ↦ hΦg.preimage (Continuous.prodMk_right x))
    fun x _ ↦ upperHemicontinuousWithinAt_of_isClosed_graph' hK hΦK hΦg x

end CompactDomain

/-! ### Compact correspondences on closed convex sets -/

section Complete

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E]

/-- The **Kakutani–Fan–Glicksberg fixed point theorem** for a compact correspondence: in a complete
locally convex real topological vector space, a correspondence `Φ` on a nonempty closed convex set
`C` with nonempty convex values in `C`, all contained in a compact set `L`, and with closed graph
`{(x, y) | x ∈ C, y ∈ Φ x}`, has a fixed point. In Banach spaces this is the theorem of
Bohnenblust and Karlin. The proof applies the compact case to the closed convex hull of `L ∩ C`,
which is compact because the space is complete. -/
theorem exists_mem_self_of_isClosed_graph_of_isCompact_of_completeSpace {C L : Set E}
    (hC : IsClosed C) (hCc : Convex ℝ C) (hne : C.Nonempty) (hL : IsCompact L) {Φ : E → Set E}
    (hΦC : ∀ x ∈ C, Φ x ⊆ C) (hΦL : ∀ x ∈ C, Φ x ⊆ L) (hΦne : ∀ x ∈ C, (Φ x).Nonempty)
    (hΦc : ∀ x ∈ C, Convex ℝ (Φ x)) (hΦg : IsClosed {p : E × E | p.1 ∈ C ∧ p.2 ∈ Φ p.1}) :
    ∃ x ∈ C, x ∈ Φ x := by
  set K := closure (convexHull ℝ (L ∩ C))
  have hKC : K ⊆ C := closure_minimal (convexHull_min inter_subset_right hCc) hC
  have hΦK : ∀ x ∈ C, Φ x ⊆ K := fun x hx y hy ↦
    subset_closure (subset_convexHull ℝ _ ⟨hΦL x hx hy, hΦC x hx hy⟩)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x, hxK, hx⟩ := exists_mem_self_of_isClosed_graph_of_locallyConvexSpace (K := K)
    ((TotallyBounded.convexHull (hL.inter_right hC).totallyBounded).closure.isCompact_of_isClosed
      isClosed_closure)
    (convex_convexHull ℝ _).closure ⟨_, hΦK x₀ hx₀ (hΦne x₀ hx₀).some_mem⟩
    (fun x hx ↦ hΦK x (hKC hx)) (fun x hx ↦ hΦne x (hKC hx)) (fun x hx ↦ hΦc x (hKC hx))
    (by
      convert hΦg.inter (isClosed_closure.preimage continuous_fst) using 1
      ext p
      exact ⟨fun h ↦ ⟨⟨hKC h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩)
  exact ⟨x, hKC hxK, hx⟩

end Complete

/-! ### Kakutani's fixed point theorem in normed spaces -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Kakutani's fixed point theorem**. Let `K` be a nonempty compact convex set in a real
normed space, and `Φ` a correspondence on `K` with nonempty convex values in `K` whose graph
`{(x, y) | x ∈ K, y ∈ Φ x}` is closed. Then `Φ` has a fixed point: `x ∈ Φ x` for some `x ∈ K`.
Kakutani proved it in finite dimension; here it is the case of a normed space of the
Kakutani–Fan–Glicksberg theorem `exists_mem_self_of_isClosed_graph_of_locallyConvexSpace`. -/
theorem exists_mem_self_of_isClosed_graph {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {Φ : E → Set E} (hΦK : ∀ x ∈ K, Φ x ⊆ K)
    (hΦne : ∀ x ∈ K, (Φ x).Nonempty) (hΦc : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦg : IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ Φ p.1}) :
    ∃ x ∈ K, x ∈ Φ x :=
  exists_mem_self_of_isClosed_graph_of_locallyConvexSpace hK hKc hne hΦK hΦne hΦc hΦg

/-- **Kakutani's fixed point theorem**, for a correspondence `Φ` with closed graph
`{(x, y) | y ∈ Φ x}` in `E × E` and nonempty convex values in `K` on `K`. -/
theorem exists_mem_self_of_isClosed_graph' {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {Φ : E → Set E} (hΦK : ∀ x ∈ K, Φ x ⊆ K)
    (hΦne : ∀ x ∈ K, (Φ x).Nonempty) (hΦc : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦg : IsClosed {p : E × E | p.2 ∈ Φ p.1}) :
    ∃ x ∈ K, x ∈ Φ x :=
  exists_mem_self_of_isClosed_graph_of_locallyConvexSpace' hK hKc hne hΦK hΦne hΦc hΦg

/-- **Kakutani's fixed point theorem**, textbook form: an upper hemicontinuous correspondence on a
nonempty compact convex set `K` with nonempty closed convex values in `K` has a fixed point. -/
theorem exists_mem_self_of_upperHemicontinuousOn {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hne : K.Nonempty) {Φ : E → Set E} (hΦK : ∀ x ∈ K, Φ x ⊆ K)
    (hΦne : ∀ x ∈ K, (Φ x).Nonempty) (hΦc : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦcl : ∀ x ∈ K, IsClosed (Φ x)) (hΦ : UpperHemicontinuousOn Φ K) :
    ∃ x ∈ K, x ∈ Φ x :=
  exists_mem_self_of_upperHemicontinuousOn_of_locallyConvexSpace hK hKc hne hΦK hΦne hΦc hΦcl hΦ

end Normed

end ConvexAnalysis
