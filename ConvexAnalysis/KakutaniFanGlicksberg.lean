/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Hemicontinuity
public import ConvexAnalysis.Tychonoff

/-!
# The fixed point theorems of Kakutani, Fan–Glicksberg and Himmelberg

Fixed point theorems for correspondences (set-valued maps) with nonempty convex values in locally
convex spaces: Himmelberg's theorem, the Kakutani–Fan–Glicksberg theorem and Kakutani's theorem,
with the form of Bohnenblust and Karlin for closed convex domains and compact range.

## Main statements

* `ConvexAnalysis.exists_mem_self_of_upperHemicontinuousOn_of_isCompact_of_locallyConvexSpace`:
  **Himmelberg's fixed point theorem** [Himmelberg, Theorem 2][Himmelberg1972]. An upper
  hemicontinuous correspondence `Φ` on a nonempty convex set `C` of a locally convex real
  topological vector space, with nonempty convex values in a compact set `L ⊆ C` that are closed
  relative to `C`, has a fixed point `x ∈ Φ x`. As in Himmelberg's theorem, neither closedness of
  `C` nor completeness of the space is needed; unlike it, the space need not be Hausdorff.
  `ConvexAnalysis.exists_mem_self_of_isClosed_graph_of_isCompact_of_locallyConvexSpace` is the
  same for a correspondence whose graph `{(x, y) | y ∈ Φ x}` is closed in `C × C`.
* `ConvexAnalysis.exists_mem_sub_mem_of_upperHemicontinuousOn`: approximate fixed points. Under
  the hypotheses of Himmelberg's theorem, with values that need not be closed, every
  neighbourhood `V` of `0` contains `x - y` for some `x ∈ C` and `y ∈ Φ x` (compare the proof of
  [Himmelberg, Theorem 1][Himmelberg1972]).
* `ConvexAnalysis.exists_mem_self_of_upperHemicontinuousOn_of_locallyConvexSpace`: the
  **Kakutani–Fan–Glicksberg fixed point theorem**, the case `C = L = K` of Himmelberg's theorem
  ([Granas–Dugundji, Theorem (7.8.6)][GranasDugundji2003]). An upper hemicontinuous
  correspondence `Φ` on a nonempty compact convex set `K` of a locally convex real topological
  vector space, with nonempty closed convex values in `K`, has a fixed point `x ∈ Φ x`.
* `ConvexAnalysis.exists_mem_self_of_isClosed_graph_of_locallyConvexSpace`: the same for a
  correspondence with closed graph `{(x, y) | x ∈ K, y ∈ Φ x}`, and
  `ConvexAnalysis.exists_mem_self_of_isClosed_graph_of_locallyConvexSpace'` with a closed graph in
  `E × E`.
* `ConvexAnalysis.exists_mem_self_of_isClosed_graph_of_isClosed_of_isCompact_of_locallyConvexSpace`:
  the domain may be a closed convex set `C` if the values lie in a compact set. In Banach spaces
  this is the theorem of Bohnenblust and Karlin. It is a case of Himmelberg's theorem; completeness
  is not needed. The variant for an upper hemicontinuous correspondence with closed values is
  `ConvexAnalysis.exists_mem_self_of_upperHemicontinuousOn_of_isClosed_of_isCompact_of_locallyConvexSpace`
  (a name longer than a line).
* `ConvexAnalysis.exists_mem_self_of_isClosed_graph`: **Kakutani's fixed point theorem**, the case
  of a real normed space (compare [Granas–Dugundji, Theorem (7.8.4)][GranasDugundji2003]). A
  correspondence `Φ` on a nonempty compact convex set `K`, with nonempty convex values in `K` and
  closed graph, has a fixed point `x ∈ Φ x`. The variant
  `ConvexAnalysis.exists_mem_self_of_isClosed_graph'` asks for a closed graph in `E × E`, and
  `ConvexAnalysis.exists_mem_self_of_upperHemicontinuousOn` is the textbook form with an upper
  hemicontinuous correspondence with closed values. Kakutani proved the theorem in finite dimension.

Tychonoff's theorem (`ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex_of_locallyConvexSpace`)
is the case `Φ x = {f x}` of Himmelberg's theorem for a single-valued correspondence on `K` when
the values `{f x}` are closed relative to `K`, for instance when the points of `K` are closed in
`K`, as they are when `E` is Hausdorff; without such a condition, Tychonoff's theorem fails (see
`ConvexAnalysis.Tychonoff`). Fan, Glicksberg and Himmelberg assume a Hausdorff space, and so do
Granas and Dugundji throughout; the proofs below do not need it.

In a space that is not Hausdorff, closedness in `E` is stronger than closedness relative to `C`:
in `E = ℝ × ℝ`, with the indiscrete topology on the second factor, `C = L = Icc 0 1 ×ˢ {0}` is
compact and convex, and `Φ x = {x}` has values closed relative to `C` and graph closed in `C × C`,
but no value is closed in `E` and the graph is not closed in `C × E`. So Himmelberg's theorem asks
only for values closed relative to `C`, or a graph closed in `C × C`. In a Hausdorff space the
compact set `L` is closed, and for values in `L` the relative and the absolute hypotheses agree.
The other theorems are stated with the usual hypotheses and follow from Himmelberg's.

## Implementation notes

Himmelberg proves his Theorem 2 by passing to the completion of the space and applying his
Theorem 1 to the closed convex hull of the compact set. In the proof of Theorem 1, Kakutani's
finite-dimensional theorem is applied to `x ↦ (Φ x + V) ∩ K` on the convex hull of a finite set
`x₁, …, xₘ` with `K ⊆ ⋃ i, (xᵢ + V)`, for small closed convex neighbourhoods `V` of `0`
[Himmelberg, Theorem 1][Himmelberg1972]. We follow this idea, without the completion, on the
convex hulls of finite sets `t ⊆ L` with `L ⊆ t - W`, for small convex neighbourhoods `W` of `0`,
and with approximate instead of exact fixed points. Then neither the convex hulls nor the values
have to be closed (in a space that is not Hausdorff, they need not be), and the
Kakutani–Fan–Glicksberg theorem is the case `C = L = K` instead of an ingredient.

Let `W` be a convex open neighbourhood of `0` and `t ⊆ L` finite with `L ⊆ t - W`. On the compact
convex set `K = convexHull t ⊆ C`, the correspondence `Ψ a = (Φ a + W) ∩ t` has nonempty values,
so for every neighbourhood `V` of `0` some `z ∈ K` is a convex combination of values `Ψ a` at
points `a ∈ K` with `a - z ∈ V` (`ConvexAnalysis.exists_mem_convexHull_biUnion_sub_mem`). Let
`x ∈ K` be a cluster point of these approximate fixed points. By upper hemicontinuity,
`Φ a ⊆ Φ x + W` for `a ∈ C` near `x`, so the approximate fixed points `z` near `x` lie in the
convex set `Φ x + W + W`, and `x - y ∈ W + W - W` for some `y ∈ Φ x`. Next, let `y ∈ L` be a
cluster point of the values `y' ∈ Φ x` with `x - y'` in smaller and smaller neighbourhoods of `0`.
If `y ∉ Φ y`, there is an open neighbourhood `U` of `0` with `y + (U - U)` disjoint from the
closed set `Φ y`. By upper hemicontinuity, `Φ x ⊆ Φ y + U` for `x ∈ C` near `y`; a value
`y' ∈ Φ x` with `y' - y ∈ U` and `x` near `y'` gives a point of `Φ y` in `y + (U - U)`, a
contradiction. Only closedness of `Φ y` relative to `C` is used: `Φ y = F ∩ C` with `F` closed
and `y ∉ F`. A graph closed in `C × C` with values in the compact set `L` makes `Φ` upper
hemicontinuous with values closed relative to `C`
(`ConvexAnalysis.upperHemicontinuousWithinAt_of_isClosed_graph'` for `z ↦ Φ z ∩ C` on the subtype
`C`).

The relation between closed graphs and upper hemicontinuity is in `ConvexAnalysis.Hemicontinuity`.
Mathlib has no Kakutani, Fan–Glicksberg or Himmelberg theorem and no open pull request for them
(searched on 2026-11-30).

## References

* [H. F. Bohnenblust, S. Karlin, *On a theorem of Ville*][BohnenblustKarlin1950], in: Contributions
  to the Theory of Games I, Ann. of Math. Stud. 24, Princeton University Press, 1950, 155–160.
* [K. Fan, *Fixed-point and minimax theorems in locally convex topological linear spaces*][Fan1952],
  Proc. Natl. Acad. Sci. USA 38 (1952), 121–126.
* [I. L. Glicksberg, *A further generalization of the Kakutani fixed point theorem, with application
  to Nash equilibrium points*][Glicksberg1952], Proc. Amer. Math. Soc. 3 (1952), 170–174.
* [C. J. Himmelberg, *Fixed points of compact multifunctions*][Himmelberg1972], J. Math. Anal. Appl.
  38 (1972), 205–207, Theorems 1 and 2.
* [A. Granas, J. Dugundji, *Fixed Point Theory*][GranasDugundji2003], Springer, 2003, Theorems
  (7.8.4) and (7.8.6), and Section 7.10, (I.7) (Himmelberg's theorem as an exercise).
* [S. Kakutani, *A generalization of Brouwer's fixed point theorem*][Kakutani1941], Duke Math. J. 8
  (1941), 457–459.

## Tags

Kakutani fixed point theorem, Fan–Glicksberg theorem, Himmelberg fixed point theorem,
Bohnenblust–Karlin theorem, correspondence, set-valued map, upper hemicontinuity, closed graph,
locally convex space
-/

public section

open Set Function Filter Topology Pointwise

namespace ConvexAnalysis

section LocallyConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Approximate fixed points** of a compact correspondence. Let `Φ` be an upper hemicontinuous
correspondence on a convex set `C` in a locally convex real topological vector space, with
nonempty convex values in a compact set `L ⊆ C`. For every neighbourhood `V` of `0`, some `x ∈ C`
has a value `y ∈ Φ x` with `x - y ∈ V`. The values need not be closed. Compare the sets `F_V` in
the proof of [Himmelberg, Theorem 1][Himmelberg1972]. -/
theorem exists_mem_sub_mem_of_upperHemicontinuousOn {C L : Set E} (hC : Convex ℝ C)
    (hne : C.Nonempty) (hL : IsCompact L) (hLC : L ⊆ C) {Φ : E → Set E}
    (hΦL : ∀ x ∈ C, Φ x ⊆ L) (hΦne : ∀ x ∈ C, (Φ x).Nonempty) (hΦc : ∀ x ∈ C, Convex ℝ (Φ x))
    (hΦ : UpperHemicontinuousOn Φ C) {V : Set E} (hV : V ∈ 𝓝 0) :
    ∃ x ∈ C, ∃ y ∈ Φ x, x - y ∈ V := by
  -- a convex open neighbourhood `W` of `0` with `u + (v - w) ∈ V` for `u, v, w ∈ W`
  obtain ⟨V₁, hV₁, hV₁V⟩ := exists_nhds_zero_half hV
  obtain ⟨V₂, hV₂, hV₂V₁⟩ := exists_nhds_half_neg hV₁
  obtain ⟨W, ⟨hW0, hWo, hWc⟩, hWV⟩ :=
    (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.1 (inter_mem hV₁ hV₂)
  -- finitely many points `b ∈ t` of `L` with `L ⊆ ⋃ b ∈ t, {y | b - y ∈ W}`
  obtain ⟨t, htL, hLt⟩ := hL.elim_nhds_subcover (fun b ↦ {y | b - y ∈ W}) fun b _ ↦
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using hWo.mem_nhds hW0)
  -- the correspondence `Ψ a = (Φ a + W) ∩ t` on the compact convex set `K = convexHull t ⊆ C`
  set K := convexHull ℝ (t : Set E)
  have hK : IsCompact K := t.finite_toSet.isCompact_convexHull ℝ
  have hKC : K ⊆ C := convexHull_min (fun b hb ↦ hLC (htL b hb)) hC
  set Ψ : E → Set E := fun a ↦ (Φ a + W) ∩ t
  have hΨne : ∀ a ∈ C, (Ψ a).Nonempty := fun a ha ↦ by
    obtain ⟨y, hy⟩ := hΦne a ha
    obtain ⟨b, hb, hby⟩ := mem_iUnion₂.1 (hLt (hΦL a ha hy))
    exact ⟨b, ⟨y, hy, b - y, hby, add_sub_cancel y b⟩, hb⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hKne : K.Nonempty := ⟨_, subset_convexHull ℝ _ (hΨne x₀ hx₀).some_mem.2⟩
  -- a cluster point `x ∈ K` of the approximate fixed points of `Ψ`
  set A : Set E → Set E := fun V ↦
    {z ∈ K | z ∈ convexHull ℝ (⋃ a ∈ {a ∈ K | a - z ∈ V}, Ψ a)}
  have hAm : Monotone A := fun V V' hVV' z hz ↦
    ⟨hz.1, convexHull_mono (biUnion_subset_biUnion_left
      (show {a ∈ K | a - z ∈ V} ⊆ {a ∈ K | a - z ∈ V'} from fun _ ha ↦ ⟨ha.1, hVV' ha.2⟩)) hz.2⟩
  have : ((𝓝 (0 : E)).lift' A).NeBot := (lift'_neBot_iff hAm).2 fun V hV ↦
    exists_mem_convexHull_biUnion_sub_mem (convex_convexHull ℝ _) hKne continuousOn_id hK
      (mapsTo_id K) (fun _ _ ↦ inter_subset_right.trans (subset_convexHull ℝ _))
      (fun a ha ↦ hΨne a (hKC ha)) hV
  obtain ⟨x, hxK, hx⟩ := hK (show (𝓝 (0 : E)).lift' A ≤ 𝓟 K from
    le_principal_iff.2 (mem_of_superset (mem_lift' univ_mem) fun z hz ↦ hz.1))
  -- by upper hemicontinuity, `Φ a ⊆ Φ x + W` for `a ∈ M ∩ C`
  obtain ⟨M, hM, hMΦ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hΦ.forall_isOpen x (hKC hxK) _ hWo.add_left (subset_add_left _ hW0))
  have hadd : (fun p : E × E ↦ p.1 + p.2) ⁻¹' M ∈ 𝓝 x ×ˢ 𝓝 0 := by
    rw [← nhds_prod_eq]
    exact (continuous_add.tendsto' (x, 0) x (add_zero x)) hM
  obtain ⟨M', hM', V', hV', hMV⟩ := mem_prod_iff.1 hadd
  -- an approximate fixed point `z ∈ A V'` with `z ∈ M'` and `z - x ∈ W` lies in `Φ x + W + W`
  have hxW : {z | z - x ∈ W} ∈ 𝓝 x :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hWo.mem_nhds hW0)
  obtain ⟨z, ⟨hzM', hzW⟩, -, hz⟩ :=
    clusterPt_iff_nonempty.1 hx (inter_mem hM' hxW) (mem_lift' hV')
  have hzΦ : z ∈ Φ x + W + W := by
    refine convexHull_min (iUnion₂_subset fun a ha ↦ ?_)
      (((hΦc x (hKC hxK)).add hWc).add hWc) hz
    have haM : a ∈ M := by simpa using hMV (mk_mem_prod hzM' ha.2)
    exact inter_subset_left.trans (add_subset_add_right (hMΦ ⟨haM, hKC ha.1⟩))
  -- so `x - y = u + (v - (z - x))` with `y ∈ Φ x` and `u, v, z - x ∈ W`
  obtain ⟨_, ⟨y, hy, u, hu, rfl⟩, v, hv, rfl⟩ := hzΦ
  refine ⟨x, hKC hxK, y, hy, ?_⟩
  convert hV₁V u (hWV hu).1 _ (hV₂V₁ v (hWV hv).2 _ (hWV hzW).2) using 1
  dsimp only
  abel

/-- **Himmelberg's fixed point theorem** [Himmelberg, Theorem 2][Himmelberg1972],
[Granas–Dugundji, Section 7.10, (I.7)][GranasDugundji2003]. Let `C` be a nonempty convex set in a
locally convex real topological vector space, and `Φ` an upper hemicontinuous correspondence on
`C` with nonempty convex values in a compact set `L ⊆ C` that are closed relative to `C`. Then
`Φ` has a fixed point: `x ∈ Φ x` for some `x ∈ C`. As in Himmelberg's theorem, neither
closedness of `C` nor completeness of the space is needed; Himmelberg assumes a separated
(Hausdorff) space, which is not needed here. In a space that is not Hausdorff, values closed in
`E` are a stronger hypothesis (see the module docstring).

The hypothesis `L ⊆ C` is needed: on `C = Ioc 0 1` in `ℝ`, `Φ x = {x / 2}` has values in `C`
and in the compact set `Icc 0 1`, but no fixed point. -/
theorem exists_mem_self_of_upperHemicontinuousOn_of_isCompact_of_locallyConvexSpace
    {C L : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) (hL : IsCompact L) (hLC : L ⊆ C)
    {Φ : E → Set E} (hΦL : ∀ x ∈ C, Φ x ⊆ L) (hΦne : ∀ x ∈ C, (Φ x).Nonempty)
    (hΦc : ∀ x ∈ C, Convex ℝ (Φ x)) (hΦcl : ∀ x ∈ C, IsClosed (((↑) : C → E) ⁻¹' Φ x))
    (hΦ : UpperHemicontinuousOn Φ C) : ∃ x ∈ C, x ∈ Φ x := by
  -- a cluster point `y ∈ L` of values `y' ∈ Φ x` with `x - y'` close to `0`
  set B : Set E → Set E := fun V ↦ {y | ∃ x ∈ C, y ∈ Φ x ∧ x - y ∈ V}
  have hBm : Monotone B := fun V V' hVV' _ ⟨x, hx, hy, hxy⟩ ↦ ⟨x, hx, hy, hVV' hxy⟩
  have : ((𝓝 (0 : E)).lift' B).NeBot := (lift'_neBot_iff hBm).2 fun V hV ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      exists_mem_sub_mem_of_upperHemicontinuousOn hC hne hL hLC hΦL hΦne hΦc hΦ hV
    exact ⟨y, x, hx, hy, hxy⟩
  obtain ⟨y, hyL, hy⟩ := hL (show (𝓝 (0 : E)).lift' B ≤ 𝓟 L from
    le_principal_iff.2 (mem_of_superset (mem_lift' univ_mem) fun _ ⟨x, hx, hy, _⟩ ↦ hΦL x hx hy))
  have hyC := hLC hyL
  refine ⟨y, hyC, by_contra fun hyΦ ↦ ?_⟩
  -- `Φ y = F ∩ C` with `F` closed and `y ∉ F`
  obtain ⟨F, hF, hFΦ⟩ := isClosed_induced_iff.1 (hΦcl y hyC)
  have hyF : y ∉ F := fun h ↦ hyΦ (show (⟨y, hyC⟩ : C) ∈ (↑) ⁻¹' Φ y from hFΦ ▸ h)
  have hΦF : Φ y ⊆ F := fun z hz ↦
    show (⟨z, hLC (hΦL y hyC hz)⟩ : C) ∈ (↑) ⁻¹' F from hFΦ ▸ hz
  -- an open neighbourhood `U` of `0` with `y + (u - u') ∉ F` for `u, u' ∈ U`
  have hU₀ : (fun p : E × E ↦ y + (p.1 - p.2)) ⁻¹' Fᶜ ∈ 𝓝 (0, 0) :=
    (hF.isOpen_compl.preimage (by fun_prop)).mem_nhds (by simpa using hyF)
  rw [nhds_prod_eq] at hU₀
  obtain ⟨W, hW, hWW⟩ := mem_prod_self_iff.1 hU₀
  obtain ⟨U, hUW, hUo, hU0⟩ := mem_nhds_iff.1 hW
  -- by upper hemicontinuity, `Φ x ⊆ Φ y + U` for `x ∈ M ∩ C`
  obtain ⟨M, hM, hMΦ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hΦ.forall_isOpen y hyC _ hUo.add_left (subset_add_left _ hU0))
  have hadd : (fun p : E × E ↦ p.1 + p.2) ⁻¹' M ∈ 𝓝 y ×ˢ 𝓝 0 := by
    rw [← nhds_prod_eq]
    exact (continuous_add.tendsto' (y, 0) y (add_zero y)) hM
  obtain ⟨M', hM', V, hV, hMV⟩ := mem_prod_iff.1 hadd
  -- `y' ∈ Φ x` with `y' ∈ M'`, `y' - y ∈ U` and `x - y' ∈ V`; then `y' ∈ Φ y + U`
  have hyU : {z | z - y ∈ U} ∈ 𝓝 y :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hUo.mem_nhds hU0)
  obtain ⟨y', ⟨hy'M', hy'U⟩, x, hx, hy'Φ, hxy'⟩ :=
    clusterPt_iff_nonempty.1 hy (inter_mem hM' hyU) (mem_lift' hV)
  obtain ⟨φ, hφ, u, hu, rfl⟩ := hMΦ ⟨by simpa using hMV (mk_mem_prod hy'M' hxy'), hx⟩ hy'Φ
  refine hWW (mk_mem_prod (hUW hy'U) (hUW hu)) ?_
  convert hΦF hφ using 1
  dsimp only
  abel

/-- **Himmelberg's fixed point theorem** for a correspondence `Φ` on a nonempty convex set `C`
of a locally convex real topological vector space, with nonempty convex values in a compact set
`L ⊆ C` and graph `{(x, y) | y ∈ Φ x}` closed in `C × C`. Neither closedness of `C` nor
completeness of the space is needed, and the space need not be Hausdorff. A graph closed in
`C × E` or in `E × E` is closed in `C × C`; in a space that is not Hausdorff, it is a stronger
hypothesis (see the module docstring). -/
theorem exists_mem_self_of_isClosed_graph_of_isCompact_of_locallyConvexSpace {C L : Set E}
    (hC : Convex ℝ C) (hne : C.Nonempty) (hL : IsCompact L) (hLC : L ⊆ C) {Φ : E → Set E}
    (hΦL : ∀ x ∈ C, Φ x ⊆ L) (hΦne : ∀ x ∈ C, (Φ x).Nonempty) (hΦc : ∀ x ∈ C, Convex ℝ (Φ x))
    (hΦg : IsClosed {p : C × C | (p.2 : E) ∈ Φ p.1}) : ∃ x ∈ C, x ∈ Φ x := by
  -- the correspondence `z ↦ Φ z ∩ C` on the subtype `C`, with values in the compact set `L`
  have hL' : IsCompact (((↑) : C → E) ⁻¹' L) := by
    rwa [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hLC]
  refine exists_mem_self_of_upperHemicontinuousOn_of_isCompact_of_locallyConvexSpace hC hne hL
    hLC hΦL hΦne hΦc (fun x hx ↦ hΦg.preimage (Continuous.prodMk_right (⟨x, hx⟩ : C)))
    fun x hx ↦ UpperHemicontinuousWithinAt.of_forall_isOpen fun u hu hxu ↦ ?_
  have h := upperHemicontinuousWithinAt_of_isClosed_graph' (s := univ)
    (Φ := fun z : C ↦ ((↑) : C → E) ⁻¹' Φ z) hL' (fun z _ _ hy ↦ hΦL z z.2 hy) hΦg ⟨x, hx⟩
  have h' := (eventually_nhds_subtype_iff C ⟨x, hx⟩
    (fun z ↦ ((↑) : C → E) ⁻¹' Φ z ⊆ (↑) ⁻¹' u)).1 (by
      simpa using h.forall_isOpen _ (hu.preimage continuous_subtypeVal) (preimage_mono hxu))
  filter_upwards [h', self_mem_nhdsWithin] with z hz hzC y hy
  exact hz (show (⟨y, hLC (hΦL z hzC hy)⟩ : C) ∈ (↑) ⁻¹' Φ z from hy)

/-- The **Kakutani–Fan–Glicksberg fixed point theorem** ([Fan][Fan1952],
[Glicksberg][Glicksberg1952], [Granas–Dugundji, Theorem (7.8.6)][GranasDugundji2003], there in a
Hausdorff space). Let `K` be a nonempty compact convex set
in a locally convex real topological vector space, and `Φ` an upper hemicontinuous
correspondence on `K` with nonempty closed convex values in `K`. Then `Φ` has a fixed point:
`x ∈ Φ x` for some `x ∈ K`. The space need not be Hausdorff. This is the case `C = L = K` of
Himmelberg's theorem
(`exists_mem_self_of_upperHemicontinuousOn_of_isCompact_of_locallyConvexSpace`), which needs the
values closed only relative to `K`, and a graph closed only in `K × K` in its closed-graph form. -/
theorem exists_mem_self_of_upperHemicontinuousOn_of_locallyConvexSpace {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty) {Φ : E → Set E}
    (hΦK : ∀ x ∈ K, Φ x ⊆ K) (hΦne : ∀ x ∈ K, (Φ x).Nonempty) (hΦc : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦcl : ∀ x ∈ K, IsClosed (Φ x)) (hΦ : UpperHemicontinuousOn Φ K) :
    ∃ x ∈ K, x ∈ Φ x :=
  exists_mem_self_of_upperHemicontinuousOn_of_isCompact_of_locallyConvexSpace hKc hne hK
    subset_rfl hΦK hΦne hΦc (fun x hx ↦ (hΦcl x hx).preimage continuous_subtypeVal) hΦ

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

end LocallyConvex

/-! ### Compact correspondences on closed convex sets -/

section ClosedDomain

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- The **Kakutani–Fan–Glicksberg fixed point theorem** for a compact correspondence: in a locally
convex real topological vector space, a correspondence `Φ` on a nonempty closed convex set `C` with
nonempty convex values in `C`, all contained in a compact set `L`, and with closed graph
`{(x, y) | x ∈ C, y ∈ Φ x}`, has a fixed point. In Banach spaces this is the theorem of
[Bohnenblust and Karlin][BohnenblustKarlin1950]; in normed spaces
[Granas–Dugundji, Theorem (7.8.4)][GranasDugundji2003] needs no closedness of `C`. It is the case
of the compact set `L ∩ C` of Himmelberg's theorem
(`exists_mem_self_of_isClosed_graph_of_isCompact_of_locallyConvexSpace`), which needs neither a
closed `C` nor a complete space.
`exists_mem_self_of_upperHemicontinuousOn_of_isClosed_of_isCompact_of_locallyConvexSpace` is the
same for an upper hemicontinuous correspondence with closed values. -/
theorem exists_mem_self_of_isClosed_graph_of_isClosed_of_isCompact_of_locallyConvexSpace
    {C L : Set E} (hC : IsClosed C) (hCc : Convex ℝ C) (hne : C.Nonempty) (hL : IsCompact L)
    {Φ : E → Set E} (hΦC : ∀ x ∈ C, Φ x ⊆ C) (hΦL : ∀ x ∈ C, Φ x ⊆ L)
    (hΦne : ∀ x ∈ C, (Φ x).Nonempty) (hΦc : ∀ x ∈ C, Convex ℝ (Φ x))
    (hΦg : IsClosed {p : E × E | p.1 ∈ C ∧ p.2 ∈ Φ p.1}) : ∃ x ∈ C, x ∈ Φ x :=
  exists_mem_self_of_isClosed_graph_of_isCompact_of_locallyConvexSpace hCc hne
    (hL.inter_right hC) inter_subset_right (fun x hx _ hy ↦ ⟨hΦL x hx hy, hΦC x hx hy⟩) hΦne hΦc
    (by
      convert hΦg.preimage (continuous_subtypeVal.prodMap continuous_subtypeVal) using 1
      ext p
      exact ⟨fun h ↦ ⟨p.1.2, h⟩, fun h ↦ h.2⟩)

/-- The **Kakutani–Fan–Glicksberg fixed point theorem** for a compact upper hemicontinuous
correspondence: in a locally convex real topological vector space, an upper hemicontinuous
correspondence `Φ` on a nonempty closed convex set `C` with nonempty closed convex values in `C`,
all contained in a compact set `L`, has a fixed point. It is the case of the compact set `L ∩ C`
of Himmelberg's theorem
(`exists_mem_self_of_upperHemicontinuousOn_of_isCompact_of_locallyConvexSpace`). -/
theorem exists_mem_self_of_upperHemicontinuousOn_of_isClosed_of_isCompact_of_locallyConvexSpace
    {C L : Set E} (hC : IsClosed C) (hCc : Convex ℝ C) (hne : C.Nonempty) (hL : IsCompact L)
    {Φ : E → Set E} (hΦC : ∀ x ∈ C, Φ x ⊆ C) (hΦL : ∀ x ∈ C, Φ x ⊆ L)
    (hΦne : ∀ x ∈ C, (Φ x).Nonempty) (hΦc : ∀ x ∈ C, Convex ℝ (Φ x))
    (hΦcl : ∀ x ∈ C, IsClosed (Φ x)) (hΦ : UpperHemicontinuousOn Φ C) : ∃ x ∈ C, x ∈ Φ x :=
  exists_mem_self_of_upperHemicontinuousOn_of_isCompact_of_locallyConvexSpace hCc hne
    (hL.inter_right hC) inter_subset_right (fun x hx _ hy ↦ ⟨hΦL x hx hy, hΦC x hx hy⟩) hΦne hΦc
    (fun x hx ↦ (hΦcl x hx).preimage continuous_subtypeVal) hΦ

end ClosedDomain

/-! ### Kakutani's fixed point theorem in normed spaces -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Kakutani's fixed point theorem** [Kakutani][Kakutani1941]. Let `K` be a nonempty compact
convex set in a real normed space, and `Φ` a correspondence on `K` with nonempty convex values in
`K` whose graph `{(x, y) | x ∈ K, y ∈ Φ x}` is closed. Then `Φ` has a fixed point: `x ∈ Φ x` for
some `x ∈ K`. Kakutani proved it in finite dimension; here it is the case of a normed space of the
Kakutani–Fan–Glicksberg theorem `exists_mem_self_of_isClosed_graph_of_locallyConvexSpace`, and a
case of [Granas–Dugundji, Theorem (7.8.4)][GranasDugundji2003]. -/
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
