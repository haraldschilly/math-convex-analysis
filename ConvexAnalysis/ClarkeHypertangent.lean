/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ClarkeLevelSet
public import Mathlib.Topology.Instances.Irrational

/-!
# Hypertangents and intersections

A vector `v` is hypertangent to `C` at `x` if `y + t w ∈ C` for all `y ∈ C` near `x`, all `w` near
`v` and all small `t > 0`. If hypertangents exist, they are the interior vectors of Clarke's tangent
cone, and the normal cone has a closed graph at `x`. They are also what makes the tangent and normal
cones of an intersection computable.

## Main definitions

* `ConvexAnalysis.hypertangentCone C x`: the set of hypertangents, in topological vector spaces.

## Main statements

*Hypertangents.*
* `ConvexAnalysis.isOpen_hypertangentCone`, `ConvexAnalysis.convex_hypertangentCone`,
  `ConvexAnalysis.add_mem_hypertangentCone`: an open convex cone that absorbs tangent vectors.
* `ConvexAnalysis.hypertangentCone_eq_interior`, `ConvexAnalysis.closure_hypertangentCone`: **if
  there is a hypertangent, the hypertangents are the interior of the tangent cone**, and their
  closure is the tangent cone.
* `ConvexAnalysis.Convex.hypertangentCone_eq_interior`: convex sets with interior points.
* `ConvexAnalysis.mem_clarkeNormalConeDual_of_tendsto`,
  `ConvexAnalysis.mem_clarkeNormalCone_of_tendsto`: **the normal cone is closed at `x`**.
* `ConvexAnalysis.mem_hypertangentCone_iff_forall_norm`: the form with one `ε`, in normed spaces.
* `ConvexAnalysis.mem_hypertangentCone_of_clarkeDeriv_neg`,
  `ConvexAnalysis.hypertangentCone_epigraph`: sublevel sets and epigraphs of Lipschitz functions.

*Intersections*, if some tangent vector of `C₁` is hypertangent to `C₂`.
* `ConvexAnalysis.inter_clarkeTangentCone_subset`: **`T C₁ ∩ T C₂ ⊆ T (C₁ ∩ C₂)`**.
* `ConvexAnalysis.clarkeNormalConeDual_inter_subset`,
  `ConvexAnalysis.clarkeNormalCone_inter_subset`: **`N (C₁ ∩ C₂) ⊆ N C₁ + N C₂`**.
* `ConvexAnalysis.ClarkeRegularSetAt.inter`,
  `ConvexAnalysis.ClarkeRegularSetAt.clarkeNormalConeDual_inter`,
  `ConvexAnalysis.ClarkeRegularSetAt.clarkeNormalCone_inter`: equality and regularity for regular
  sets.
* `ConvexAnalysis.clarkeTangentCone_inter_interior_nonempty_iff`: the qualification in terms of
  normal vectors.

*Preimages* `h ⁻¹' D` under a strictly differentiable `h`, if some `h' u` is hypertangent to `D`.
* `ConvexAnalysis.preimage_clarkeTangentCone_subset`,
  `ConvexAnalysis.clarkeNormalConeDual_preimage_subset`: the tangent cone contains
  `h' ⁻¹' T D`, and the normal vectors are functionals `η ∘ h'` with `η` normal to `D`.

*Examples.*
* `ConvexAnalysis.hypertangentCone_range_ratCast`: the rational numbers have the tangent cone `ℝ`
  and no hypertangents.
* `ConvexAnalysis.not_inter_clarkeTangentCone_subset`: interior tangent vectors are not enough for
  the intersection of two sets that are not closed.
* `ConvexAnalysis.not_clarkeNormalCone_inter_subset_of_tangent_balls`: two balls that touch, where
  the qualification and both inclusions fail.

## Implementation notes

*Definition.* As for `ConvexAnalysis.clarkeTangentCone`, `x ∈ closure C` is a part of the
definition; otherwise every vector would be a hypertangent at a point away from `C`. Clarke takes
`x ∈ C`.

*Closed graph.* The normals `ξs i` need to converge only pointwise, along any filter and without a
bound on their norms: a hypertangent at `x` is one at all points of `C` near `x`, so it is enough to
test the limit on hypertangents, and these are dense in the tangent cone.

*Normal vectors of intersections.* A functional that is nonpositive on `K₁ ∩ K₂` for convex cones
with a point of `K₁` in the interior of `K₂` is a sum of functionals nonpositive on `K₁` and `K₂`
(`ConvexAnalysis.exists_add_eq_of_forall_inter_nonpos` in `Polar.lean`, by separation in the
product). In particular
the sum of the normal cones is the polar of `T C₁ ∩ T C₂` and so weak-* closed, as Clarke states. He
derives the rule from a sum rule for extended-valued functions ([Clarke, Theorem 2.9.8][Clarke]),
which is not formalized.

*Left out.* The rest of [Clarke, Section 2.9][Clarke] on extended-valued and directionally Lipschitz
functions: the chain rule [Clarke, Theorem 2.9.9][Clarke] itself, of whose first corollary only the
two inclusions are here and not the equality for regular `D`, its second corollary, and
[Clarke, Theorem 2.9.10][Clarke] on sublevel sets of directionally Lipschitz functions;
intersections of more than two sets; [RW, Theorem 6.42][RW], where the qualification is on limiting
normals (it is weaker, and needs their calculus). The finite-dimensional forms, in which a locally
closed set replaces the hypertangent, are in `ClarkeConeGeometry.lean`.

*Other libraries* (statements read, nothing adapted; searched on 2026-12-28). Mathlib has nothing on
hypertangents and no open pull request.
* PaperLib (`google-deepmind/formal-papers`, commit a83cc06),
  `PaperLib/Optimization/VariationalAnalysis`: `DirectionalLipschitz.lean` has hypertangents
  (`IsClarkeHypertangentAt`, with `x ∈ C`), that they are tangent, and a criterion for convex sets;
  `ClarkeNormalCalculus.lean` the inclusion for the normal cone of an intersection of closed sets in
  finite dimension (`clarkeNormalCone_inter_subset`), under the condition that no nonzero normal of
  `C₂` is the negative of one of `C₁`. This is weaker than the qualification here if the tangent
  cone of `C₂` has empty interior. The cone in `InteriorDisplacementCone.lean` has a fixed base
  point.
* formal-papers-2025 (commit 2b76ada, arXiv 2504.02986, `Optimality.lean`): hypertangents in `ℝⁿ`,
  open, convex, with the sum with tangent vectors, the closure and the interior.
* In ReasBook and optlib a text search for "hypertangent" found nothing (branches and commits in
  `ClarkeConeGeometry.lean`).

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Sections 2.4 and 2.9.
* [R. T. Rockafellar, R. J.-B. Wets, *Variational Analysis*][RW], Springer, 1998, Chapter 6.

## Tags

hypertangent, tangent cone, normal cone, intersection, constraint qualification, Clarke
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Pointwise NNReal InnerProductSpace

namespace ConvexAnalysis

section TopologicalVectorSpace

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {C D : Set E} {x v w : E}

/-! ### Hypertangent vectors -/

/-- **The cone of hypertangents** of `C` at `x`, in the sense of [Clarke, Section 2.4][Clarke]: the
vectors `v` such that `y + t w ∈ C` for all `y ∈ C` near `x`, all `w` near `v` and all small
`t > 0`. In contrast to `clarkeTangentCone` this is asked of every `w` near `v`. As there,
`x ∈ closure C` is a part of the definition. -/
def hypertangentCone (C : Set E) (x : E) : Set E :=
  {v | x ∈ closure C ∧
    ∀ᶠ q : (E × ℝ) × E in (𝓝[C] x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v, q.1.1 + q.1.2 • q.2 ∈ C}

/-- Membership in the cone of hypertangents, by definition. -/
theorem mem_hypertangentCone :
    v ∈ hypertangentCone C x ↔ x ∈ closure C ∧
      ∀ᶠ q : (E × ℝ) × E in (𝓝[C] x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v, q.1.1 + q.1.2 • q.2 ∈ C :=
  Iff.rfl

/-- A set has hypertangents only at points of its closure. -/
theorem mem_closure_of_mem_hypertangentCone (hv : v ∈ hypertangentCone C x) : x ∈ closure C :=
  hv.1

/-- A hypertangent `v` has a neighborhood all of whose vectors lead from points of `C` near `x`
into `C`. -/
theorem exists_mem_nhds_of_mem_hypertangentCone (hv : v ∈ hypertangentCone C x) :
    ∃ V ∈ 𝓝 v, ∀ᶠ p : E × ℝ in 𝓝[C] x ×ˢ 𝓝[>] 0, ∀ w ∈ V, p.1 + p.2 • w ∈ C := by
  obtain ⟨P, hP, V, hV, hPV⟩ := mem_prod_iff.1 hv.2
  exact ⟨V, hV, mem_of_superset hP fun p hp w hw ↦ hPV (mk_mem_prod hp hw)⟩

/-- There are no hypertangents at points outside the closure. -/
theorem hypertangentCone_of_notMem_closure (hx : x ∉ closure C) : hypertangentCone C x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ hx hv.1

/-- The empty set has no hypertangents. -/
@[simp]
theorem hypertangentCone_empty (x : E) : hypertangentCone (∅ : Set E) x = ∅ :=
  hypertangentCone_of_notMem_closure (by simp)

/-- Every vector is a hypertangent of the whole space. -/
@[simp]
theorem hypertangentCone_univ (x : E) : hypertangentCone (univ : Set E) x = univ :=
  eq_univ_of_forall fun _ ↦ ⟨by simp, .of_forall fun _ ↦ mem_univ _⟩

/-- **The hypertangents form an open set.** -/
theorem isOpen_hypertangentCone (C : Set E) (x : E) : IsOpen (hypertangentCone C x) := by
  refine isOpen_iff_mem_nhds.2 fun v hv ↦ ?_
  obtain ⟨V, hV, h⟩ := exists_mem_nhds_of_mem_hypertangentCone hv
  filter_upwards [eventually_mem_nhds_iff.2 hV] with w hw
  exact ⟨hv.1, mem_of_superset (prod_mem_prod h hw) fun q hq ↦ hq.1 q.2 hq.2⟩

/-- Hypertangents are tangent vectors. -/
theorem hypertangentCone_subset_clarkeTangentCone (C : Set E) (x : E) :
    hypertangentCone C x ⊆ clarkeTangentCone C x := fun v hv ↦ by
  obtain ⟨V, hV, h⟩ := exists_mem_nhds_of_mem_hypertangentCone hv
  exact ⟨hv.1, fun W hW ↦ h.mono fun p hp ↦ ⟨v, mem_of_mem_nhds hW, hp v (mem_of_mem_nhds hV)⟩⟩

/-- Hypertangents are interior points of the tangent cone. -/
theorem hypertangentCone_subset_interior (C : Set E) (x : E) :
    hypertangentCone C x ⊆ interior (clarkeTangentCone C x) :=
  interior_maximal (hypertangentCone_subset_clarkeTangentCone C x) (isOpen_hypertangentCone C x)

/-- A hypertangent of `C` at `x` is a hypertangent at all points of `C` near `x`. -/
theorem eventually_mem_hypertangentCone (hv : v ∈ hypertangentCone C x) :
    ∀ᶠ y in 𝓝[C] x, v ∈ hypertangentCone C y := by
  obtain ⟨P, hP, V, hV, hPV⟩ := mem_prod_iff.1 hv.2
  obtain ⟨A, hA, T, hT, hAT⟩ := mem_prod_iff.1 hP
  filter_upwards [eventually_mem_nhdsWithin, eventually_eventually_nhdsWithin.2 hA] with y hy hAy
  exact ⟨subset_closure hy, mem_of_superset (prod_mem_prod (prod_mem_prod hAy hT) hV)
    fun q hq ↦ hPV ⟨hAT hq.1, hq.2⟩⟩

section ContinuousSMul

variable [ContinuousSMul ℝ E]

/-- Positive multiples of hypertangents are hypertangents. -/
theorem smul_mem_hypertangentCone (hv : v ∈ hypertangentCone C x) {c : ℝ} (hc : 0 < c) :
    c • v ∈ hypertangentCone C x := by
  refine ⟨hv.1, ?_⟩
  have h1 : Tendsto (fun q : (E × ℝ) × E ↦ ((q.1.1, c * q.1.2), c⁻¹ • q.2))
      ((𝓝[C] x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (c • v)) ((𝓝[C] x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v) := by
    have h : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) := fun _ hs ↦
      eventually_nhdsGT_zero_mul_left hc hs
    refine ((tendsto_fst.comp tendsto_fst).prodMk (h.comp (tendsto_snd.comp tendsto_fst))).prodMk
      (Tendsto.comp ?_ tendsto_snd)
    exact (continuous_const_smul c⁻¹).tendsto' _ _ (by rw [inv_smul_smul₀ hc.ne'])
  filter_upwards [h1.eventually hv.2] with q hq
  have e : (c * q.1.2) • c⁻¹ • q.2 = q.1.2 • q.2 := by
    rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hc.ne', one_mul]
  exact e ▸ hq

/-- A positive multiple of `v` is a hypertangent if and only if `v` is. -/
theorem smul_mem_hypertangentCone_iff {c : ℝ} (hc : 0 < c) :
    c • v ∈ hypertangentCone C x ↔ v ∈ hypertangentCone C x :=
  ⟨fun h ↦ by simpa [smul_smul, hc.ne'] using smul_mem_hypertangentCone h (inv_pos.2 hc),
    fun h ↦ smul_mem_hypertangentCone h hc⟩

end ContinuousSMul

variable [ContinuousSMul ℝ E] [IsTopologicalAddGroup E]

/-- The points `y + t • w` with `y ∈ C` near `x` stay in a given neighborhood of `x`. -/
private theorem eventually_add_smul_mem {N : Set E} (hN : N ∈ 𝓝 x) (C : Set E) (v : E) :
    ∀ᶠ q : (E × ℝ) × E in (𝓝[C] x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v, q.1.1 + q.1.2 • q.2 ∈ N :=
  (tendsto_add_smul_prod x v).mono_left
    (prod_mono (prod_mono nhdsWithin_le_nhds le_rfl) le_rfl) hN

/-- **The sum of a hypertangent and a tangent vector is a hypertangent,** the key step in the proof
of [Clarke, Theorem 2.4.8][Clarke]. -/
theorem add_mem_hypertangentCone (hv : v ∈ hypertangentCone C x) (hw : w ∈ clarkeTangentCone C x) :
    v + w ∈ hypertangentCone C x := by
  refine ⟨hv.1, ?_⟩
  obtain ⟨V, hV, h⟩ := exists_mem_nhds_of_mem_hypertangentCone hv
  obtain ⟨A, hA, T, hT, hAT⟩ := mem_prod_iff.1 h
  obtain ⟨O, hO, hOA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hA
  -- `u - w'` is near `v` for `u` near `v + w` and `w'` near `w`
  have hc : Continuous fun q : E × E ↦ q.1 - q.2 := by fun_prop
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_prod_iff.1 (nhds_prod_eq (x := v + w) (y := w) ▸
    hc.continuousAt.preimage_mem_nhds (by simpa using hV))
  obtain ⟨P, hP, W', hW', hPW'⟩ := mem_prod_iff.1 (eventually_add_smul_mem hO C w)
  have h1 : ∀ᶠ p : E × ℝ in 𝓝[C] x ×ˢ 𝓝[>] 0, ∀ u ∈ U, p.1 + p.2 • u ∈ C := by
    filter_upwards [hw.2 _ (inter_mem hW hW'), hP, tendsto_snd.eventually hT]
      with p ⟨w', hw', hpC⟩ hpP hpT u hu
    -- first go to `y' = y + t w' ∈ C`, then on in the direction `u - w'`
    have h2 := hAT (mk_mem_prod (hOA ⟨hPW' (mk_mem_prod hpP hw'.2), hpC⟩) hpT) (u - w')
      (hUW (mk_mem_prod hu hw'.1))
    have e : p.1 + p.2 • w' + p.2 • (u - w') = p.1 + p.2 • u := by
      rw [smul_sub]
      abel
    exact e ▸ h2
  exact mem_of_superset (prod_mem_prod h1 hU) fun q hq ↦ hq.1 q.2 hq.2

/-- **The hypertangents form a convex cone.** -/
theorem convex_hypertangentCone (C : Set E) (x : E) : Convex ℝ (hypertangentCone C x) := by
  refine convex_iff_forall_pos.2 fun v hv w hw a b ha hb _ ↦ ?_
  exact add_mem_hypertangentCone (smul_mem_hypertangentCone hv ha)
    (hypertangentCone_subset_clarkeTangentCone C x (smul_mem_hypertangentCone hw hb))

/-- **If there is a hypertangent, the hypertangents are the interior points of the tangent cone**
[Clarke, Theorem 2.4.8][Clarke]. -/
theorem hypertangentCone_eq_interior (h : (hypertangentCone C x).Nonempty) :
    hypertangentCone C x = interior (clarkeTangentCone C x) := by
  refine (hypertangentCone_subset_interior C x).antisymm fun v hv ↦ ?_
  obtain ⟨u, hu⟩ := h
  have hc : Continuous fun ε : ℝ ↦ v - ε • u := by fun_prop
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, v - ε • u ∈ clarkeTangentCone C x :=
    ((hc.tendsto' 0 v (by simp)).mono_left nhdsWithin_le_nhds)
      (mem_interior_iff_mem_nhds.1 hv)
  obtain ⟨ε, hε, hε0 : 0 < ε⟩ := (h1.and self_mem_nhdsWithin).exists
  simpa using add_mem_hypertangentCone (smul_mem_hypertangentCone hu hε0) hε

/-- If there is a hypertangent, every tangent vector is a limit of hypertangents. -/
theorem closure_hypertangentCone (h : (hypertangentCone C x).Nonempty) :
    closure (hypertangentCone C x) = clarkeTangentCone C x := by
  refine (closure_minimal (hypertangentCone_subset_clarkeTangentCone C x)
    (isClosed_clarkeTangentCone C x)).antisymm fun v hv ↦ ?_
  obtain ⟨u, hu⟩ := h
  have hc : Continuous fun ε : ℝ ↦ ε • u + v := by fun_prop
  refine mem_closure_of_tendsto ((hc.tendsto' 0 v (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact add_mem_hypertangentCone (smul_mem_hypertangentCone hu hε) hv

/-- One inclusion of the locality of the cone of hypertangents. -/
private theorem hypertangentCone_subset_of_nhdsWithin_eq (h : 𝓝[C] x = 𝓝[D] x) :
    hypertangentCone C x ⊆ hypertangentCone D x := by
  refine fun v hv ↦ ⟨mem_closure_iff_nhdsWithin_neBot.2
    (h ▸ mem_closure_iff_nhdsWithin_neBot.1 hv.1), ?_⟩
  obtain ⟨N, hN, hND⟩ : ∃ N ∈ 𝓝 x, N ∩ C ⊆ D :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h ▸ self_mem_nhdsWithin : D ∈ 𝓝[C] x)
  rw [← h]
  filter_upwards [hv.2, eventually_add_smul_mem hN C v] with q hq hqN
  exact hND ⟨hqN, hq⟩

/-- Hypertangents are local: sets that agree near `x` have the same ones. -/
theorem hypertangentCone_congr (h : 𝓝[C] x = 𝓝[D] x) :
    hypertangentCone C x = hypertangentCone D x :=
  (hypertangentCone_subset_of_nhdsWithin_eq h).antisymm
    (hypertangentCone_subset_of_nhdsWithin_eq h.symm)

/-- The hypertangents at `x` depend only on the part of `C` in a neighborhood of `x`. -/
theorem hypertangentCone_inter_nhds {U : Set E} (hU : U ∈ 𝓝 x) :
    hypertangentCone (C ∩ U) x = hypertangentCone C x :=
  hypertangentCone_congr (nhdsWithin_restrict' _ hU).symm

/-- Every vector is a hypertangent at an interior point. -/
theorem hypertangentCone_of_mem_nhds (hC : C ∈ 𝓝 x) : hypertangentCone C x = univ := by
  rw [← univ_inter C, hypertangentCone_inter_nhds hC, hypertangentCone_univ]

/-- The vector `0` is a hypertangent only at interior points. -/
theorem zero_mem_hypertangentCone_iff : 0 ∈ hypertangentCone C x ↔ C ∈ 𝓝 x := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [hypertangentCone_of_mem_nhds h]; trivial⟩
  obtain ⟨V, hV, hP⟩ := exists_mem_nhds_of_mem_hypertangentCone h
  have := mem_closure_iff_nhdsWithin_neBot.1 h.1
  obtain ⟨t, ht, ht0 : 0 < t⟩ := (hP.curry.frequently.exists.elim fun _ _ ↦
    ((eventually_swap_iff.1 hP).curry.and self_mem_nhdsWithin).exists)
  -- for fixed `t`, a point `y ∈ C` close to `x` reaches a neighborhood of `x`
  have hc : Continuous fun q : E × E ↦ t⁻¹ • (q.2 - q.1) := by fun_prop
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (nhds_prod_eq (x := x) (y := x) ▸
    hc.continuousAt.preimage_mem_nhds (by simpa using hV))
  obtain ⟨y, hy, hyA⟩ := (ht.and (mem_nhdsWithin_of_mem_nhds hA)).exists
  refine mem_of_superset hB fun z hz ↦ ?_
  simpa [ht0.ne'] using hy _ (hAB (mk_mem_prod hyA hz))

omit [ContinuousSMul ℝ E] in
/-- The hypertangents of `C` are hypertangents of its closure. The converse is false, see
`hypertangentCone_range_ratCast`. -/
theorem hypertangentCone_subset_closure (C : Set E) (x : E) :
    hypertangentCone C x ⊆ hypertangentCone (closure C) x := by
  intro v hv
  refine ⟨subset_closure hv.1, ?_⟩
  obtain ⟨P, hP, V, hV, hPV⟩ := mem_prod_iff.1 hv.2
  obtain ⟨A, hA, T, hT, hAT⟩ := mem_prod_iff.1 hP
  obtain ⟨O, hO, hOA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hA
  have h1 : interior O ∩ closure C ∈ 𝓝[closure C] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hO)) self_mem_nhdsWithin
  refine mem_of_superset (prod_mem_prod (prod_mem_prod h1 hT) hV) ?_
  rintro ⟨⟨y, t⟩, w⟩ ⟨⟨⟨hyO, hyC⟩, ht⟩, hw⟩
  have hc : Continuous fun z : E ↦ z + t • w := by fun_prop
  have hy : y ∈ closure (interior O ∩ C) := isOpen_interior.inter_closure ⟨hyO, hyC⟩
  change y + t • w ∈ closure C
  refine map_mem_closure (f := fun z ↦ z + t • w) hc hy fun z hz ↦ ?_
  exact hPV (mk_mem_prod (hAT (mk_mem_prod (hOA ⟨interior_subset hz.1, hz.2⟩) ht)) hw)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- **Products:** a pair of vectors is a hypertangent of `C ×ˢ D` if and only if its components are
hypertangents of `C` and `D`. -/
theorem hypertangentCone_prod (C : Set E) (D : Set F) (x : E) (y : F) :
    hypertangentCone (C ×ˢ D) (x, y) = hypertangentCone C x ×ˢ hypertangentCone D y := by
  ext ⟨v, w⟩
  simp only [mem_hypertangentCone, closure_prod_eq, mem_prod, nhdsWithin_prod_eq]
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    have hx' := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hy' := mem_closure_iff_nhdsWithin_neBot.1 hy
    obtain ⟨P, hP, V, hV, hPV⟩ := mem_prod_iff.1 h
    obtain ⟨V₁, hV₁, V₂, hV₂, hVV⟩ := mem_nhds_prod_iff.1 hV
    obtain ⟨Q, hQ, T, hT, hQT⟩ := mem_prod_iff.1 hP
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hQ
    obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hA
    obtain ⟨b, hb⟩ := Filter.nonempty_of_mem hB
    refine ⟨⟨hx, mem_of_superset (prod_mem_prod (prod_mem_prod hA hT) hV₁) ?_⟩, hy,
      mem_of_superset (prod_mem_prod (prod_mem_prod hB hT) hV₂) ?_⟩
    · rintro ⟨⟨a', t⟩, u⟩ ⟨⟨ha', ht⟩, hu⟩
      exact (hPV (mk_mem_prod (hQT (mk_mem_prod (hAB (mk_mem_prod ha' hb)) ht))
        (hVV (mk_mem_prod hu (mem_of_mem_nhds hV₂))))).1
    · rintro ⟨⟨b', t⟩, u⟩ ⟨⟨hb', ht⟩, hu⟩
      exact (hPV (mk_mem_prod (hQT (mk_mem_prod (hAB (mk_mem_prod ha hb')) ht))
        (hVV (mk_mem_prod (mem_of_mem_nhds hV₁) hu)))).2
  · rintro ⟨⟨hx, hv⟩, hy, hw⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    rw [nhds_prod_eq]
    have t1 : Tendsto (fun q : ((E × F) × ℝ) × (E × F) ↦ ((q.1.1.1, q.1.2), q.2.1))
        (((𝓝[C] x ×ˢ 𝓝[D] y) ×ˢ 𝓝[>] 0) ×ˢ (𝓝 v ×ˢ 𝓝 w)) ((𝓝[C] x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v) :=
      (((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd).comp tendsto_fst).prodMk
        (tendsto_fst.comp tendsto_snd)
    have t2 : Tendsto (fun q : ((E × F) × ℝ) × (E × F) ↦ ((q.1.1.2, q.1.2), q.2.2))
        (((𝓝[C] x ×ˢ 𝓝[D] y) ×ˢ 𝓝[>] 0) ×ˢ (𝓝 v ×ˢ 𝓝 w)) ((𝓝[D] y ×ˢ 𝓝[>] 0) ×ˢ 𝓝 w) :=
      (((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd).comp tendsto_fst).prodMk
        (tendsto_snd.comp tendsto_snd)
    filter_upwards [t1.eventually hv, t2.eventually hw] with q h1 h2 using ⟨h1, h2⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- Hypertangents are carried over by continuous linear isomorphisms. -/
theorem hypertangentCone_preimage_continuousLinearEquiv (e : E ≃L[ℝ] F) (D : Set F) (x : E) :
    hypertangentCone (e ⁻¹' D) x = e ⁻¹' hypertangentCone D (e x) := by
  have hcl : x ∈ closure (e ⁻¹' D) ↔ e x ∈ closure D := by
    exact Set.ext_iff.1 (e.toHomeomorph.preimage_closure D).symm x
  have h1 : Tendsto e (𝓝[e ⁻¹' D] x) (𝓝[D] (e x)) :=
    e.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage e D)
  have h2 : Tendsto e.symm (𝓝[D] (e x)) (𝓝[e ⁻¹' D] x) := by
    have := e.symm.continuous.continuousWithinAt (s := D) (x := e x)
      |>.tendsto_nhdsWithin (t := e ⁻¹' D) fun y hy ↦ by simpa using hy
    simpa using this
  ext v
  refine and_congr hcl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h3 := ((h2.prodMap tendsto_id).prodMap
      (e.symm.continuous.tendsto' (e v) v (by simp))).eventually h
    filter_upwards [h3] with q hq using by simpa using hq
  · have h3 := ((h1.prodMap tendsto_id).prodMap (e.continuous.tendsto v)).eventually h
    filter_upwards [h3] with q hq using by simpa using hq

omit [ContinuousSMul ℝ E] in
/-- Hypertangents are invariant under **translations**. -/
theorem hypertangentCone_preimage_add_right (C : Set E) (a x : E) :
    hypertangentCone ((· + a) ⁻¹' C) x = hypertangentCone C (x + a) := by
  have h (C : Set E) (a x : E) :
      hypertangentCone ((· + a) ⁻¹' C) x ⊆ hypertangentCone C (x + a) := by
    intro v hv
    have hc (b : E) : Continuous fun y : E ↦ y + b := by fun_prop
    refine ⟨map_mem_closure (f := (· + a)) (hc a) hv.1 fun y hy ↦ hy, ?_⟩
    have h1 : Tendsto (· + -a) (𝓝[C] (x + a)) (𝓝[(· + a) ⁻¹' C] x) := by
      simpa using (hc (-a)).continuousWithinAt (s := C) (x := x + a)
        |>.tendsto_nhdsWithin (t := (· + a) ⁻¹' C) fun y hy ↦ by simpa using hy
    filter_upwards [((h1.prodMap tendsto_id).prodMap tendsto_id).eventually hv.2] with q hq
    have e : q.1.1 + -a + q.1.2 • q.2 + a = q.1.1 + q.1.2 • q.2 := by abel
    exact e ▸ hq
  refine (h C a x).antisymm ?_
  simpa [preimage_preimage] using h ((· + a) ⁻¹' C) (-a) (x + a)

omit [ContinuousSMul ℝ E] in
/-- **Convex sets with interior points have hypertangents:** for a convex set `C`, the vectors
`y - x` with `y` in the interior of `C` are hypertangents at `x ∈ closure C`. -/
theorem Convex.sub_mem_hypertangentCone (hC : Convex ℝ C) (hx : x ∈ closure C) {y : E}
    (hy : y ∈ interior C) : y - x ∈ hypertangentCone C x := by
  refine ⟨hx, ?_⟩
  have hc : Continuous fun q : E × E ↦ q.1 + q.2 := by fun_prop
  have h1 : Tendsto (fun q : (E × ℝ) × E ↦ q.1.1 + q.2) ((𝓝[C] x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (y - x))
      (𝓝 y) := by
    have h2 : Tendsto (fun q : (E × ℝ) × E ↦ (q.1.1, q.2)) ((𝓝[C] x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (y - x))
        (𝓝 (x, y - x)) := by
      rw [nhds_prod_eq]
      exact ((tendsto_fst.mono_right nhdsWithin_le_nhds).comp tendsto_fst).prodMk tendsto_snd
    exact (hc.tendsto' (x, y - x) y (by simp)).comp h2
  filter_upwards [h1.eventually (mem_interior_iff_mem_nhds.1 hy),
    (tendsto_fst.comp tendsto_fst).eventually self_mem_nhdsWithin,
    (tendsto_snd.comp tendsto_fst).eventually (Ioo_mem_nhdsGT one_pos)] with q h2 h3 h4
  have h5 := hC.add_smul_sub_mem h3 h2 ⟨h4.1.le, h4.2.le⟩
  simpa using h5

/-- For a convex set with interior points, the hypertangents at a point of the closure are the
interior points of the tangent cone. -/
theorem Convex.hypertangentCone_eq_interior (hC : Convex ℝ C) (hi : (interior C).Nonempty)
    (hx : x ∈ closure C) : hypertangentCone C x = interior (clarkeTangentCone C x) :=
  ConvexAnalysis.hypertangentCone_eq_interior
    (hi.elim fun _ hy ↦ ⟨_, Convex.sub_mem_hypertangentCone hC hx hy⟩)

/-- **Closedness of the normal cone** at a point `x ∈ C` with a hypertangent, the corollary to
[Clarke, Theorem 2.4.8][Clarke]: if `xs i → x`, the `ξs i` are normal to `C` at `xs i`, and
`ξs i v → ξ v` for every `v`, then `ξ` is normal to `C` at `x`. -/
theorem mem_clarkeNormalConeDual_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {xs : ι → E}
    {ξs : ι → StrongDual ℝ E} {ξ : StrongDual ℝ E} (hx : x ∈ C)
    (h : (hypertangentCone C x).Nonempty) (hxs : Tendsto xs l (𝓝 x))
    (hξ : ∀ v, Tendsto (fun i ↦ ξs i v) l (𝓝 (ξ v)))
    (hmem : ∀ᶠ i in l, ξs i ∈ clarkeNormalConeDual C (xs i)) : ξ ∈ clarkeNormalConeDual C x := by
  refine ⟨hx, fun v hv ↦ ?_⟩
  rw [← closure_hypertangentCone h] at hv
  refine closure_minimal (fun w hw ↦ ?_) (isClosed_le ξ.continuous continuous_const) hv
  have h1 : Tendsto xs l (𝓝[C] x) := tendsto_nhdsWithin_iff.2 ⟨hxs, hmem.mono fun i hi ↦ hi.1⟩
  refine le_of_tendsto (hξ w) ?_
  filter_upwards [hmem, h1.eventually (eventually_mem_hypertangentCone hw)] with i hi hwi
  exact hi.2 w (hypertangentCone_subset_clarkeTangentCone C _ hwi)

/-! ### Intersections -/

section Inter

variable {C₁ C₂ : Set E} {ξ : StrongDual ℝ E}

/-- If some tangent vector of `C₁` at `x` is a hypertangent of `C₂`, then `x` lies in the closure of
`C₁ ∩ C₂`, not only in both closures. -/
theorem mem_closure_inter_of_nonempty
    (hq : (clarkeTangentCone C₁ x ∩ hypertangentCone C₂ x).Nonempty) : x ∈ closure (C₁ ∩ C₂) := by
  obtain ⟨u, hu₁, hu₂⟩ := hq
  refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
  obtain ⟨V, hV, h⟩ := exists_mem_nhds_of_mem_hypertangentCone hu₂
  obtain ⟨A, hA, T, hT, hAT⟩ := mem_prod_iff.1 h
  have hc : Continuous fun q : E × E ↦ q.1 + q.2 := by fun_prop
  obtain ⟨W, hW, Z, hZ, hWZ⟩ := mem_prod_iff.1 (nhds_prod_eq (x := u) (y := (0 : E)) ▸
    hc.continuousAt.preimage_mem_nhds (by simpa using hV))
  obtain ⟨P, hP, W', hW', hPW'⟩ := mem_prod_iff.1 (eventually_add_smul_mem hN C₁ u)
  obtain ⟨B, hB, T', hT', hBT⟩ := mem_prod_iff.1 (inter_mem (hu₁.2 _ (inter_mem hW hW')) hP)
  obtain ⟨t, ⟨ht, ht'⟩, ht0 : 0 < t⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ T ∩ T' from inter_mem hT hT').and self_mem_nhdsWithin).exists
  -- for this `t`, take points `y ∈ C₁` and `y' ∈ C₂` near `x` with `(y - y') / t` small
  have := mem_closure_iff_nhdsWithin_neBot.1 hu₁.1
  have := mem_closure_iff_nhdsWithin_neBot.1 hu₂.1
  have hc' : Continuous fun q : E × E ↦ t⁻¹ • (q.1 - q.2) := by fun_prop
  have hlim : Tendsto (fun q : E × E ↦ t⁻¹ • (q.1 - q.2)) (𝓝[C₁] x ×ˢ 𝓝[C₂] x) (𝓝 0) :=
    (hc'.tendsto' (x, x) 0 (by simp)).mono_left (nhds_prod_eq (x := x) (y := x) ▸
      prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
  obtain ⟨⟨y, y'⟩, hq, hy, hy'⟩ := ((hlim.eventually hZ).and (prod_mem_prod hB hA)).exists
  obtain ⟨⟨w, hw, hyC⟩, hpP⟩ := hBT (mk_mem_prod hy ht')
  have h1 := hAT (mk_mem_prod hy' ht) (w + t⁻¹ • (y - y')) (hWZ (mk_mem_prod hw.1 hq))
  have e : y' + t • (w + t⁻¹ • (y - y')) = y + t • w := by
    rw [smul_add, smul_inv_smul₀ ht0.ne']
    abel
  exact ⟨y + t • w, hPW' (mk_mem_prod hpP hw.2), hyC, e ▸ h1⟩

omit [ContinuousSMul ℝ E] [IsTopologicalAddGroup E] in
/-- A tangent vector of `C₁` that is a hypertangent of `C₂` is a tangent vector of `C₁ ∩ C₂`. -/
theorem mem_clarkeTangentCone_inter (hx : x ∈ closure (C₁ ∩ C₂)) (h₁ : v ∈ clarkeTangentCone C₁ x)
    (h₂ : v ∈ hypertangentCone C₂ x) : v ∈ clarkeTangentCone (C₁ ∩ C₂) x := by
  obtain ⟨W, hW, h⟩ := exists_mem_nhds_of_mem_hypertangentCone h₂
  refine ⟨hx, fun V hV ↦ ?_⟩
  have hle₁ : 𝓝[C₁ ∩ C₂] x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝[C₁] x ×ˢ 𝓝[>] 0 :=
    prod_mono (nhdsWithin_mono x inter_subset_left) le_rfl
  have hle₂ : 𝓝[C₁ ∩ C₂] x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝[C₂] x ×ˢ 𝓝[>] 0 :=
    prod_mono (nhdsWithin_mono x inter_subset_right) le_rfl
  filter_upwards [hle₁ (h₁.2 _ (inter_mem hV hW)), hle₂ h] with p ⟨w, hw, hp⟩ hp₂
  exact ⟨w, hw.1, hp, hp₂ w hw.2⟩

omit [ContinuousSMul ℝ E] [IsTopologicalAddGroup E] in
/-- A common hypertangent of `C₁` and `C₂` is a hypertangent of `C₁ ∩ C₂`. -/
theorem inter_hypertangentCone_subset (hx : x ∈ closure (C₁ ∩ C₂)) :
    hypertangentCone C₁ x ∩ hypertangentCone C₂ x ⊆ hypertangentCone (C₁ ∩ C₂) x := by
  refine fun v hv ↦ ⟨hx, ?_⟩
  filter_upwards [prod_mono (prod_mono (nhdsWithin_mono x inter_subset_left) le_rfl) le_rfl hv.1.2,
    prod_mono (prod_mono (nhdsWithin_mono x inter_subset_right) le_rfl) le_rfl hv.2.2] with q h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **The tangent cone of an intersection**, part of Corollary 2 to
[Clarke, Theorem 2.9.8][Clarke]: if some tangent vector of `C₁` is a hypertangent of `C₂`, then the
common tangent vectors of `C₁` and `C₂` are tangent to `C₁ ∩ C₂`. Clarke asks for `x ∈ C₁ ∩ C₂`, for
a hypertangent of `C₂` and for a tangent vector of `C₁` in the interior of the tangent cone of `C₂`;
by `hypertangentCone_eq_interior` this is the same qualification. -/
theorem inter_clarkeTangentCone_subset
    (hq : (clarkeTangentCone C₁ x ∩ hypertangentCone C₂ x).Nonempty) :
    clarkeTangentCone C₁ x ∩ clarkeTangentCone C₂ x ⊆ clarkeTangentCone (C₁ ∩ C₂) x := by
  rintro v ⟨h₁, h₂⟩
  have hx := mem_closure_inter_of_nonempty hq
  obtain ⟨u, hu₁, hu₂⟩ := hq
  have hc : Continuous fun ε : ℝ ↦ ε • u + v := by fun_prop
  refine (isClosed_clarkeTangentCone _ x).mem_of_tendsto ((hc.tendsto' 0 v (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact mem_clarkeTangentCone_inter hx
    (add_mem_clarkeTangentCone (smul_mem_clarkeTangentCone hu₁ hε.le) h₁)
    (add_mem_hypertangentCone (smul_mem_hypertangentCone hu₂ hε) h₂)

/-- The polar of the intersection of the tangent cones is the sum of the normal cones, if a tangent
vector of `C₁` is an interior point of the tangent cone of `C₂`. In particular the sum is weak-*
closed, as Corollary 2 to [Clarke, Theorem 2.9.8][Clarke] says. -/
theorem setOf_forall_inter_clarkeTangentCone_nonpos_eq_add (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂)
    (hq : (clarkeTangentCone C₁ x ∩ interior (clarkeTangentCone C₂ x)).Nonempty) :
    {ξ : StrongDual ℝ E | ∀ v ∈ clarkeTangentCone C₁ x ∩ clarkeTangentCone C₂ x, ξ v ≤ 0} =
      clarkeNormalConeDual C₁ x + clarkeNormalConeDual C₂ x := by
  ext ξ
  constructor
  · intro hξ
    obtain ⟨ξ₁, ξ₂, h₁, h₂, rfl⟩ := exists_add_eq_of_forall_inter_nonpos
      (convex_clarkeTangentCone C₁ x) (fun v hv c hc ↦ smul_mem_clarkeTangentCone hv hc)
      (convex_clarkeTangentCone C₂ x) (fun v hv c hc ↦ smul_mem_clarkeTangentCone hv hc) hq hξ
    exact add_mem_add ⟨hx₁, h₁⟩ ⟨hx₂, h₂⟩
  · rintro ⟨ξ₁, h₁, ξ₂, h₂, rfl⟩ v hv
    exact add_nonpos (h₁.2 v hv.1) (h₂.2 v hv.2)

/-- **Normal vectors of an intersection**, part of Corollary 2 to
[Clarke, Theorem 2.9.8][Clarke]: if some tangent vector of `C₁` is a hypertangent of `C₂`, then
every normal vector of `C₁ ∩ C₂` is the sum of a normal vector of `C₁` and one of `C₂`. -/
theorem clarkeNormalConeDual_inter_subset
    (hq : (clarkeTangentCone C₁ x ∩ hypertangentCone C₂ x).Nonempty) :
    clarkeNormalConeDual (C₁ ∩ C₂) x ⊆ clarkeNormalConeDual C₁ x + clarkeNormalConeDual C₂ x := by
  intro ξ hξ
  rw [← setOf_forall_inter_clarkeTangentCone_nonpos_eq_add hξ.1.1 hξ.1.2
    (hq.mono (inter_subset_inter_right _ (hypertangentCone_subset_interior C₂ x)))]
  exact fun v hv ↦ hξ.2 v (inter_clarkeTangentCone_subset hq hv)

/-- **The intersection of two regular sets is regular,** if some tangent vector of one is a
hypertangent of the other, and its tangent cone is the intersection of the tangent cones; part of
Corollary 2 to [Clarke, Theorem 2.9.8][Clarke]. -/
theorem ClarkeRegularSetAt.inter (h₁ : ClarkeRegularSetAt C₁ x) (h₂ : ClarkeRegularSetAt C₂ x)
    (hq : (clarkeTangentCone C₁ x ∩ hypertangentCone C₂ x).Nonempty) :
    ClarkeRegularSetAt (C₁ ∩ C₂) x ∧
      clarkeTangentCone (C₁ ∩ C₂) x = clarkeTangentCone C₁ x ∩ clarkeTangentCone C₂ x := by
  have h3 : posTangentConeAt (C₁ ∩ C₂) x ⊆ clarkeTangentCone C₁ x ∩ clarkeTangentCone C₂ x := by
    rw [h₁.eq, h₂.eq]
    exact subset_inter (tangentConeAt_mono (inter_subset_left (s := C₁) (t := C₂)))
      (tangentConeAt_mono (inter_subset_right (s := C₁) (t := C₂)))
  have h4 := inter_clarkeTangentCone_subset hq
  exact ⟨clarkeRegularSetAt_iff_subset.2 (h3.trans h4),
    ((clarkeTangentCone_subset_posTangentConeAt _ x).trans h3).antisymm h4⟩

/-- **The normal cone of the intersection of two regular sets** is the sum of the normal cones, if
some tangent vector of one is a hypertangent of the other; part of
Corollary 2 to [Clarke, Theorem 2.9.8][Clarke]. -/
theorem ClarkeRegularSetAt.clarkeNormalConeDual_inter (h₁ : ClarkeRegularSetAt C₁ x)
    (h₂ : ClarkeRegularSetAt C₂ x) (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂)
    (hq : (clarkeTangentCone C₁ x ∩ hypertangentCone C₂ x).Nonempty) :
    clarkeNormalConeDual (C₁ ∩ C₂) x = clarkeNormalConeDual C₁ x + clarkeNormalConeDual C₂ x := by
  refine (clarkeNormalConeDual_inter_subset hq).antisymm ?_
  rintro _ ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩
  refine ⟨⟨hx₁, hx₂⟩, fun v hv ↦ ?_⟩
  rw [(h₁.inter h₂ hq).2] at hv
  exact add_nonpos (hξ₁.2 v hv.1) (hξ₂.2 v hv.2)

/-- **The qualification in terms of normal vectors:** if the tangent cone of `C₂` has interior
points, then it has one that is tangent to `C₁` if and only if `ξ = 0` is the only normal vector of
`C₂` for which `-ξ` is normal to `C₁`. -/
theorem clarkeTangentCone_inter_interior_nonempty_iff (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂)
    (hi : (interior (clarkeTangentCone C₂ x)).Nonempty) :
    (clarkeTangentCone C₁ x ∩ interior (clarkeTangentCone C₂ x)).Nonempty ↔
      ∀ ξ ∈ clarkeNormalConeDual C₂ x, -ξ ∈ clarkeNormalConeDual C₁ x → ξ = 0 := by
  constructor
  · rintro ⟨u, hu₁, hu₂⟩ ξ h₂ h₁
    have h3 : 0 ≤ ξ u := by simpa using h₁.2 u hu₁
    refine ContinuousLinearMap.ext fun v ↦ ?_
    -- `ξ` has a maximum at the interior point `u`
    have h4 : ∀ v, ξ v ≤ 0 := fun v ↦ by
      have hc : Continuous fun s : ℝ ↦ u + s • v := by fun_prop
      have h5 : ∀ᶠ s : ℝ in 𝓝[>] 0, u + s • v ∈ clarkeTangentCone C₂ x :=
        ((hc.tendsto' 0 u (by simp)).mono_left nhdsWithin_le_nhds)
          (mem_interior_iff_mem_nhds.1 hu₂)
      obtain ⟨s, hs, hs0 : 0 < s⟩ := (h5.and self_mem_nhdsWithin).exists
      have h6 := h₂.2 _ hs
      rw [map_add, map_smul, smul_eq_mul] at h6
      by_contra! h7
      nlinarith [mul_pos hs0 h7]
    have h5 := h4 (-v)
    rw [map_neg] at h5
    exact le_antisymm (h4 v) (by simpa using h5)
  · intro h
    by_contra hne
    have hd : Disjoint (interior (clarkeTangentCone C₂ x)) (clarkeTangentCone C₁ x) := by
      rwa [disjoint_iff_inter_eq_empty, inter_comm, ← not_nonempty_iff_eq_empty]
    obtain ⟨φ, a, hφ₂, hφ₁⟩ := geometric_hahn_banach_open
      (convex_clarkeTangentCone C₂ x).interior isOpen_interior (convex_clarkeTangentCone C₁ x) hd
    have h0 : (0 : E) ∈ clarkeTangentCone C₁ x :=
      zero_mem_clarkeTangentCone_iff.2 (subset_closure hx₁)
    have ha : a ≤ 0 := by simpa using hφ₁ 0 h0
    obtain ⟨u, hu⟩ := hi
    have hu0 : φ u < 0 := (hφ₂ u hu).trans_le ha
    have hN₁ : -φ ∈ clarkeNormalConeDual C₁ x := by
      refine ⟨hx₁, fun v hv ↦ ?_⟩
      by_contra! h3
      have h3' : φ v < 0 := by simpa using h3
      have h4 := hφ₁ _ (smul_mem_clarkeTangentCone hv
        (div_nonneg_of_nonpos (by linarith : a - 1 ≤ 0) h3'.le))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h3'.ne] at h4
      linarith
    have hN₂ : φ ∈ clarkeNormalConeDual C₂ x := by
      refine ⟨hx₂, fun v hv ↦ ?_⟩
      have h4 : clarkeTangentCone C₂ x ⊆ closure (interior (clarkeTangentCone C₂ x)) := by
        rw [(convex_clarkeTangentCone C₂ x).closure_interior_eq_closure_of_nonempty_interior
          ⟨u, hu⟩]
        exact subset_closure
      exact closure_minimal (fun w hw ↦ ((hφ₂ w hw).trans_le ha).le)
        (isClosed_le φ.continuous continuous_const) (h4 hv)
    rw [h φ hN₂ hN₁] at hu0
    simp at hu0

end Inter

end TopologicalVectorSpace

/-! ### Normed spaces: sublevel sets and epigraphs -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {C U : Set E} {x v : E}
  {K : ℝ≥0}

/-- Hypertangents in terms of the norm, the definition in [Clarke, Section 2.4][Clarke]. -/
theorem mem_hypertangentCone_iff_forall_norm (hx : x ∈ closure C) :
    v ∈ hypertangentCone C x ↔ ∃ ε > 0, ∀ y ∈ C, ‖y - x‖ < ε → ∀ w, ‖w - v‖ < ε →
      ∀ t ∈ Ioo 0 ε, y + t • w ∈ C := by
  constructor
  · intro hv
    obtain ⟨P, hP, V, hV, hPV⟩ := mem_prod_iff.1 hv.2
    obtain ⟨A, hA, T, hT, hAT⟩ := mem_prod_iff.1 hP
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.mem_nhdsWithin_iff.1 hA
    obtain ⟨ε₂, hε₂, h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hT
    obtain ⟨ε₃, hε₃, h₃⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun y hy hyx w hw t ht ↦ ?_⟩
    exact hPV (mk_mem_prod (hAT (mk_mem_prod
      (h₁ ⟨mem_ball_iff_norm.2 (hyx.trans_le (min_le_left _ _)), hy⟩)
      (h₂ ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)))
      (h₃ (mem_ball_iff_norm.2 (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))))))
  · rintro ⟨ε, hε, h⟩
    refine ⟨hx, mem_of_superset (prod_mem_prod (prod_mem_prod
      (inter_mem_nhdsWithin C (ball_mem_nhds x hε)) (Ioo_mem_nhdsGT hε)) (ball_mem_nhds v hε)) ?_⟩
    rintro ⟨⟨y, t⟩, w⟩ ⟨⟨⟨hy, hyx⟩, ht⟩, hw⟩
    exact h y hy (mem_ball_iff_norm.1 hyx) w (mem_ball_iff_norm.1 hw) t ht

/-- **Hypertangents of a system of inequalities:** a hypertangent `v` of `C` with
`g i °(x; v) < 0` for all active `i` is a hypertangent of `{y ∈ C | ∀ i, g i y ≤ 0}`. -/
theorem mem_hypertangentCone_of_forall_clarkeDeriv_neg {ι : Type*} [Finite ι] {g : ι → E → ℝ}
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hv : v ∈ hypertangentCone C x) (hgv : ∀ i, g i x = 0 → clarkeDeriv (g i) x v < 0) :
    v ∈ hypertangentCone {y ∈ C | ∀ i, g i y ≤ 0} x := by
  refine ⟨subset_closure ⟨hx, hgx⟩, ?_⟩
  have hle : (𝓝[{y ∈ C | ∀ i, g i y ≤ 0}] x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v ≤
      (𝓝 x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v := prod_mono (prod_mono nhdsWithin_le_nhds le_rfl) le_rfl
  have hle' : (𝓝[{y ∈ C | ∀ i, g i y ≤ 0}] x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v ≤
      (𝓝[C] x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v :=
    prod_mono (prod_mono (nhdsWithin_mono x fun _ h ↦ h.1) le_rfl) le_rfl
  filter_upwards [hle' hv.2, hle (eventually_all.2 fun i ↦
      eventually_apply_add_smul_le (hgx i) (hg i) (hgv i)),
    (tendsto_fst.comp tendsto_fst).eventually self_mem_nhdsWithin] with q h1 h2 h3
  exact ⟨h1, fun i ↦ h2 i (h3.2 i)⟩

section Preimage

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F} {h' : E →L[ℝ] F}
  {D : Set F}

/-- **Hypertangents of a preimage:** if `h` is strictly differentiable at `x` and `h' v` is a
hypertangent of `D` at `h x`, then `v` is a hypertangent of `h ⁻¹' D` at `x`. The derivative need
not be surjective. -/
theorem mem_hypertangentCone_preimage (hh : HasStrictFDerivAt h h' x)
    (hx : x ∈ closure (h ⁻¹' D)) (hv : h' v ∈ hypertangentCone D (h x)) :
    v ∈ hypertangentCone (h ⁻¹' D) x := by
  refine ⟨hx, ?_⟩
  have hle : (𝓝[h ⁻¹' D] x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v ≤ (𝓝 x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v :=
    prod_mono (prod_mono nhdsWithin_le_nhds le_rfl) le_rfl
  have h1 : Tendsto (fun q : (E × ℝ) × E ↦ h q.1.1) ((𝓝[h ⁻¹' D] x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v)
      (𝓝[D] (h x)) :=
    (hh.continuousAt.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage h D)).comp
      (tendsto_fst.comp tendsto_fst)
  filter_upwards [((h1.prodMk (tendsto_snd.comp tendsto_fst)).prodMk
    ((HasStrictFDerivAt.tendsto_inv_smul_sub hh v).mono_left hle)).eventually hv.2,
    (tendsto_snd.comp tendsto_fst).eventually self_mem_nhdsWithin] with q hq (ht : 0 < q.1.2)
  simpa [ht.ne'] using hq

/-- **Tangent vectors of a preimage under a hypertangent condition,** part of Corollary 1 to
[Clarke, Theorem 2.9.9][Clarke]: let `h` be strictly differentiable at `x`, and let `h' u` be a
hypertangent of `D` at `h x` for some `u`. Then every `v` with `h' v` tangent to `D` at `h x` is
tangent to `h ⁻¹' D` at `x`. -/
theorem preimage_clarkeTangentCone_subset (hh : HasStrictFDerivAt h h' x)
    (hx : x ∈ closure (h ⁻¹' D)) (hu : ∃ u, h' u ∈ hypertangentCone D (h x)) :
    h' ⁻¹' clarkeTangentCone D (h x) ⊆ clarkeTangentCone (h ⁻¹' D) x := by
  intro v hv
  obtain ⟨u, hu⟩ := hu
  have hc : Continuous fun ε : ℝ ↦ ε • u + v := by fun_prop
  refine (isClosed_clarkeTangentCone _ x).mem_of_tendsto ((hc.tendsto' 0 v (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine hypertangentCone_subset_clarkeTangentCone _ x (mem_hypertangentCone_preimage hh hx ?_)
  rw [map_add, map_smul]
  exact add_mem_hypertangentCone (smul_mem_hypertangentCone hu hε) hv

/-- **Normal vectors of a preimage under a hypertangent condition,** part of Corollary 1 to
[Clarke, Theorem 2.9.9][Clarke]: under the hypotheses of `preimage_clarkeTangentCone_subset`, every
normal vector of `h ⁻¹' D` at `x` is the composition of a normal vector of `D` at `h x` with the
derivative of `h`. -/
theorem clarkeNormalConeDual_preimage_subset (hh : HasStrictFDerivAt h h' x)
    (hu : ∃ u, h' u ∈ hypertangentCone D (h x)) :
    clarkeNormalConeDual (h ⁻¹' D) x ⊆
      (fun η : StrongDual ℝ F ↦ η.comp h') '' clarkeNormalConeDual D (h x) := by
  intro ξ hξ
  have hT := preimage_clarkeTangentCone_subset hh (subset_closure hξ.1) hu
  obtain ⟨u, hu⟩ := hu
  -- split `(v, w) ↦ ξ v` on the graph of `h'` and the cone `univ ×ˢ T`
  obtain ⟨ξ₁, ξ₂, h₁, h₂, h₃⟩ := exists_add_eq_of_forall_inter_nonpos
    (ξ := ξ.comp (.fst ℝ E F)) (K₁ := (h' : E →ₗ[ℝ] F).graph)
    (K₂ := univ ×ˢ clarkeTangentCone D (h x)) (Submodule.convex _)
    (fun v hv c _ ↦ Submodule.smul_mem _ c hv) (convex_univ.prod (convex_clarkeTangentCone D _))
    (fun v hv c hc ↦ ⟨mem_univ _, smul_mem_clarkeTangentCone hv.2 hc⟩)
    ⟨(u, h' u), by simp [LinearMap.mem_graph_iff], by
      rw [interior_prod_eq, interior_univ]
      exact ⟨mem_univ _, hypertangentCone_subset_interior _ _ hu⟩⟩
    fun p ⟨hp, hp'⟩ ↦ hξ.2 p.1 (hT (by
      have h4 : p.2 = h' p.1 := by simpa [LinearMap.mem_graph_iff] using hp
      rw [mem_preimage, ← h4]
      exact hp'.2))
  have h0 : (0 : F) ∈ clarkeTangentCone D (h x) :=
    zero_mem_clarkeTangentCone_iff.2 (subset_closure hξ.1)
  have h5 : ∀ v, ξ₁ (v, h' v) = 0 := fun v ↦ by
    have h6 := h₁ (v, h' v) (by simp [LinearMap.mem_graph_iff])
    have h7 := h₁ (-(v, h' v)) (by simp [LinearMap.mem_graph_iff])
    rw [map_neg] at h7
    linarith
  have h8 : ∀ v, ξ₂ (v, 0) = 0 := fun v ↦ by
    have h6 := h₂ (v, 0) ⟨mem_univ _, h0⟩
    have h7 := h₂ (-(v, 0)) ⟨mem_univ _, by simpa using h0⟩
    rw [map_neg] at h7
    linarith
  refine ⟨ξ₂.comp (.inr ℝ E F), ⟨hξ.1, fun w hw ↦ h₂ (0, w) ⟨mem_univ _, hw⟩⟩,
    ContinuousLinearMap.ext fun v ↦ ?_⟩
  have h9 := congr_arg (fun η : StrongDual ℝ (E × F) ↦ η (v, h' v)) h₃
  have h10 : ξ₂ (v, h' v) = ξ₂ (v, 0) + ξ₂ (0, h' v) := by rw [← map_add]; simp
  simp only [add_apply, h5, h10, h8, zero_add] at h9
  exact h9

end Preimage

/-- **Hypertangents of sublevel sets:** for `f` Lipschitz near `x`, the directions `v` with
`f°(x; v) < 0` are hypertangents of `{y | f y ≤ f x}` at `x`. -/
theorem mem_hypertangentCone_of_clarkeDeriv_neg (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (h : clarkeDeriv f x v < 0) : v ∈ hypertangentCone {y | f y ≤ f x} x := by
  refine ⟨subset_closure (le_refl (f x)), ?_⟩
  have hle : (𝓝[{y | f y ≤ f x}] x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v ≤ (𝓝 x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v :=
    prod_mono (prod_mono nhdsWithin_le_nhds le_rfl) le_rfl
  filter_upwards [hle (eventually_div_lt_of_clarkeDeriv_lt hU hf (c := 0) (by simpa using h)),
    (tendsto_fst.comp tendsto_fst).eventually self_mem_nhdsWithin,
    (tendsto_snd.comp tendsto_fst).eventually self_mem_nhdsWithin] with q h1 (h2 : f q.1.1 ≤ f x)
    (ht : 0 < q.1.2)
  rw [div_lt_iff₀ ht, zero_mul] at h1
  linarith

/-- **Hypertangents of epigraphs:** for `f` Lipschitz near `x`, the hypertangents of the epigraph of
`f` at `(x, f x)` are the interior points of its tangent cone, the pairs `(v, s)` with
`f°(x; v) < s`. In particular there are hypertangents. -/
theorem hypertangentCone_epigraph (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    hypertangentCone (epigraph fun y ↦ (f y : EReal)) (x, f x) =
      {p | clarkeDeriv f x p.1 < p.2} := by
  ext ⟨v, s⟩
  constructor
  · intro hv
    -- `(v, s - ε)` is still tangent for a small `ε > 0`
    have h1 := hypertangentCone_subset_interior _ _ hv
    rw [clarkeTangentCone_epigraph hU hf, mem_interior_iff_mem_nhds] at h1
    have hc : Continuous fun ε : ℝ ↦ (v, s - ε) := by fun_prop
    obtain ⟨ε, hε, hε0 : 0 < ε⟩ := ((((hc.tendsto' 0 (v, s) (by simp)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).eventually h1).and self_mem_nhdsWithin).exists
    exact lt_of_le_of_lt hε (EReal.coe_lt_coe_iff.2 (by linarith))
  · intro (hv : clarkeDeriv f x v < s)
    refine ⟨subset_closure (le_refl (f x : EReal)), ?_⟩
    obtain ⟨b, hb, hbs⟩ := EReal.lt_iff_exists_real_btwn.1 hv
    have hbs' : b < s := EReal.coe_lt_coe_iff.1 hbs
    have t1 : Tendsto (fun q : ((E × ℝ) × ℝ) × (E × ℝ) ↦ ((q.1.1.1, q.1.2), q.2.1))
        ((𝓝[epigraph fun y ↦ (f y : EReal)] (x, f x) ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (v, s))
        ((𝓝 x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v) :=
      ((((continuous_fst.tendsto (x, f x)).mono_left nhdsWithin_le_nhds).comp
        (tendsto_fst.comp tendsto_fst)).prodMk (tendsto_snd.comp tendsto_fst)).prodMk
        ((continuous_fst.tendsto (v, s)).comp tendsto_snd)
    have t2 : ∀ᶠ q : ((E × ℝ) × ℝ) × (E × ℝ) in
        (𝓝[epigraph fun y ↦ (f y : EReal)] (x, f x) ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (v, s), b < q.2.2 :=
      ((continuous_snd.tendsto (v, s)).comp tendsto_snd).eventually_const_lt hbs'
    filter_upwards [t1.eventually (eventually_div_lt_of_clarkeDeriv_lt hU hf hb), t2,
      (tendsto_fst.comp tendsto_fst).eventually self_mem_nhdsWithin,
      (tendsto_snd.comp tendsto_fst).eventually self_mem_nhdsWithin] with q h1 h2 h3
      (ht : 0 < q.1.2)
    have h3' : f q.1.1.1 ≤ q.1.1.2 := EReal.coe_le_coe_iff.1 h3
    rw [div_lt_iff₀ ht] at h1
    simp only [mem_epigraph, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff]
    nlinarith [mul_lt_mul_of_pos_left h2 ht]

end Normed

/-! ### Hilbert spaces -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {C C₁ C₂ : Set H} {x : H}

omit [CompleteSpace H] in
/-- **Closedness of the normal cone in an inner product space** at a point `x ∈ C` with a
hypertangent, the corollary to [Clarke, Theorem 2.4.8][Clarke]: weak limits of normal vectors `us i`
of `C` at points `xs i → x` are normal to `C` at `x`. -/
theorem mem_clarkeNormalCone_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {xs us : ι → H}
    {u : H} (hx : x ∈ C) (h : (hypertangentCone C x).Nonempty) (hxs : Tendsto xs l (𝓝 x))
    (hus : ∀ v, Tendsto (fun i ↦ ⟪us i, v⟫_ℝ) l (𝓝 ⟪u, v⟫_ℝ))
    (hmem : ∀ᶠ i in l, us i ∈ clarkeNormalCone C (xs i)) : u ∈ clarkeNormalCone C x :=
  toDualMap_mem_clarkeNormalConeDual_iff.1 (mem_clarkeNormalConeDual_of_tendsto hx h hxs
    (ξs := fun i ↦ InnerProductSpace.toDualMap ℝ H (us i)) hus
    (hmem.mono fun _ hi ↦ toDualMap_mem_clarkeNormalConeDual_iff.2 hi))

private theorem toDual_mem_add_iff {u : H} :
    InnerProductSpace.toDual ℝ H u ∈ clarkeNormalConeDual C₁ x + clarkeNormalConeDual C₂ x ↔
      u ∈ clarkeNormalCone C₁ x + clarkeNormalCone C₂ x := by
  rw [← image_toDual_clarkeNormalCone, ← image_toDual_clarkeNormalCone,
    ← image_add (InnerProductSpace.toDual ℝ H),
    (InnerProductSpace.toDual ℝ H).injective.mem_set_image]

/-- **Normal vectors of an intersection in a Hilbert space**, part of Corollary 2 to
[Clarke, Theorem 2.9.8][Clarke]: if some tangent vector of `C₁` is a hypertangent of
`C₂`, then `N_{C₁ ∩ C₂} x ⊆ N_{C₁} x + N_{C₂} x`. -/
theorem clarkeNormalCone_inter_subset
    (hq : (clarkeTangentCone C₁ x ∩ hypertangentCone C₂ x).Nonempty) :
    clarkeNormalCone (C₁ ∩ C₂) x ⊆ clarkeNormalCone C₁ x + clarkeNormalCone C₂ x := fun _ hu ↦
  toDual_mem_add_iff.1 (clarkeNormalConeDual_inter_subset hq
    (toDualMap_mem_clarkeNormalConeDual_iff.2 hu))

/-- **The normal cone of the intersection of two regular sets in a Hilbert space** is the sum of the
normal cones, if some tangent vector of one is a hypertangent of the other; part of
Corollary 2 to [Clarke, Theorem 2.9.8][Clarke]. -/
theorem ClarkeRegularSetAt.clarkeNormalCone_inter (h₁ : ClarkeRegularSetAt C₁ x)
    (h₂ : ClarkeRegularSetAt C₂ x) (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂)
    (hq : (clarkeTangentCone C₁ x ∩ hypertangentCone C₂ x).Nonempty) :
    clarkeNormalCone (C₁ ∩ C₂) x = clarkeNormalCone C₁ x + clarkeNormalCone C₂ x := by
  refine (clarkeNormalCone_inter_subset hq).antisymm fun u hu ↦
    toDualMap_mem_clarkeNormalConeDual_iff.1 ?_
  rw [h₁.clarkeNormalConeDual_inter h₂ hx₁ hx₂ hq]
  exact toDual_mem_add_iff.2 hu

end Hilbert

/-! ### Counterexamples -/

/-- **The tangent cone can have interior points without a hypertangent.** The rational numbers are
dense, so every number is tangent at `0`, but there is no hypertangent. So
`hypertangentCone_eq_interior` needs its hypothesis. -/
theorem hypertangentCone_range_ratCast :
    clarkeTangentCone (range ((↑) : ℚ → ℝ)) 0 = univ ∧
      hypertangentCone (range ((↑) : ℚ → ℝ)) 0 = ∅ := by
  constructor
  · rw [← clarkeTangentCone_closure, Rat.denseRange_cast.closure_range, clarkeTangentCone_univ]
  · refine eq_empty_of_forall_notMem fun v hv ↦ ?_
    obtain ⟨ε, hε, h⟩ := (mem_hypertangentCone_iff_forall_norm hv.1).1 hv
    -- a rational step in an irrational direction
    obtain ⟨w, hw, hw1, hw2⟩ := exists_irrational_btwn (show v < v + ε by linarith)
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hε
    obtain ⟨q, hq⟩ := h 0 ⟨0, by simp⟩ (by simpa using hε) w
      (by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith) t ⟨ht1, ht2⟩
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht1
    exact (hw.ratCast_mul ht0) ⟨q, by simpa using hq⟩

/-- **An interior point of the tangent cone does not replace the hypertangent** in
`inter_clarkeTangentCone_subset`: the rational numbers and the set of `0` and all irrational numbers
have the whole line as tangent cone at `0`, but their intersection is `{0}`. -/
theorem not_inter_clarkeTangentCone_subset {C₁ C₂ : Set ℝ} (h₁ : C₁ = range ((↑) : ℚ → ℝ))
    (h₂ : C₂ = insert 0 {y | Irrational y}) :
    clarkeTangentCone C₁ 0 = univ ∧ clarkeTangentCone C₂ 0 = univ ∧
      clarkeTangentCone (C₁ ∩ C₂) 0 = {0} := by
  refine ⟨h₁ ▸ hypertangentCone_range_ratCast.1, ?_, ?_⟩
  · have hd : Dense C₂ := dense_irrational.mono (h₂ ▸ subset_insert _ _)
    rw [← clarkeTangentCone_closure, hd.closure_eq, clarkeTangentCone_univ]
  · have h3 : C₁ ∩ C₂ = {0} := by
      ext y
      rw [h₁, h₂]
      constructor
      · rintro ⟨⟨q, rfl⟩, h | h⟩
        · exact h
        · exact (q.not_irrational h).elim
      · rintro rfl
        exact ⟨⟨0, by simp⟩, mem_insert_self _ _⟩
    rw [h3, clarkeTangentCone_singleton]

section Balls

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e v : H}

/-- A vector orthogonal to `e` is tangent at `0` to the ball around `e` through `0`. -/
private theorem mem_clarkeTangentCone_closedBall (he : e ≠ 0) (hv : ⟪e, v⟫_ℝ = 0) :
    v ∈ clarkeTangentCone (closedBall e ‖e‖) 0 := by
  have hd : HasStrictFDerivAt (fun y : H ↦ ‖y - e‖ ^ 2) (2 • innerSL ℝ (0 - e)) 0 := by
    simpa using (hasStrictFDerivAt_norm_sq (0 - e)).comp (0 : H)
      ((hasStrictFDerivAt_id (0 : H)).sub_const e)
  obtain ⟨K, U, hU, hK⟩ := hd.exists_lipschitzOnWith
  have hset : closedBall e ‖e‖ = {y | ‖y - e‖ ^ 2 ≤ ‖0 - e‖ ^ 2} := by
    ext y
    rw [mem_closedBall_iff_norm, mem_ofPred_eq, zero_sub, norm_neg,
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [hset]
  refine setOf_clarkeDeriv_le_subset_clarkeTangentCone (f := fun y : H ↦ ‖y - e‖ ^ 2) hU hK ?_ ?_
  · rw [clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt hd, mem_singleton_iff]
    intro h0
    have h1 := congr_arg (fun η : StrongDual ℝ H ↦ η e) h0
    simp [he] at h1
  · change clarkeDeriv (fun y : H ↦ ‖y - e‖ ^ 2) 0 v ≤ 0
    rw [clarkeDeriv_eq_of_hasStrictFDerivAt hd]
    simp [hv]

/-- **The qualification cannot be dropped** in `inter_clarkeTangentCone_subset` and
`clarkeNormalCone_inter_subset`, also for closed convex sets with interior points. The balls around
`e` and `-e` that touch at `0` meet only there. A vector `v ≠ 0` orthogonal to `e`, which exists in
every space of dimension at least two, is tangent to both, but not to the intersection; it is normal
to the intersection, but no sum of a normal vector of each ball. -/
theorem not_clarkeNormalCone_inter_subset_of_tangent_balls (he : e ≠ 0) (hv : v ≠ 0)
    (hev : ⟪e, v⟫_ℝ = 0) :
    v ∈ clarkeTangentCone (closedBall e ‖e‖) 0 ∩ clarkeTangentCone (closedBall (-e) ‖e‖) 0 ∧
      v ∉ clarkeTangentCone (closedBall e ‖e‖ ∩ closedBall (-e) ‖e‖) 0 ∧
      v ∈ clarkeNormalCone (closedBall e ‖e‖ ∩ closedBall (-e) ‖e‖) 0 ∧
      v ∉ clarkeNormalCone (closedBall e ‖e‖) 0 + clarkeNormalCone (closedBall (-e) ‖e‖) 0 := by
  have h1 : ∀ w : H, ⟪e, w⟫_ℝ = 0 → w ∈ clarkeTangentCone (closedBall e ‖e‖) 0 ∧
      w ∈ clarkeTangentCone (closedBall (-e) ‖e‖) 0 := fun w hw ↦
    ⟨mem_clarkeTangentCone_closedBall he hw, by
      simpa using mem_clarkeTangentCone_closedBall (neg_ne_zero.2 he) (v := w) (by simpa using hw)⟩
  have hset : closedBall e ‖e‖ ∩ closedBall (-e) ‖e‖ = {0} := by
    ext y
    constructor
    · rintro ⟨h2, h3⟩
      rw [mem_closedBall_iff_norm] at h2 h3
      rw [sub_neg_eq_add] at h3
      have h4 := parallelogram_law_with_norm ℝ y e
      have h5 : ‖y‖ * ‖y‖ ≤ 0 := by nlinarith [norm_nonneg (y - e), norm_nonneg (y + e)]
      exact norm_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm h5 (mul_self_nonneg _)))
    · rintro rfl
      simp
  refine ⟨h1 v hev, ?_, ?_, ?_⟩
  · rw [hset, clarkeTangentCone_singleton]
    exact hv
  · rw [hset, clarkeNormalCone_singleton]
    trivial
  · rintro ⟨n₁, hn₁, n₂, hn₂, hn⟩
    have hneg : ⟪e, -v⟫_ℝ = 0 := by rw [inner_neg_right, hev, neg_zero]
    have h2 := hn₁.2 v (h1 v hev).1
    have h3 := hn₁.2 (-v) (h1 (-v) hneg).1
    have h4 := hn₂.2 v (h1 v hev).2
    have h5 := hn₂.2 (-v) (h1 (-v) hneg).2
    rw [inner_neg_left] at h3 h5
    have h6 : ⟪v, v⟫_ℝ = ⟪v, n₁⟫_ℝ + ⟪v, n₂⟫_ℝ := by
      rw [← inner_add_right]
      exact congr_arg _ hn.symm
    exact hv (inner_self_eq_zero.1 (by linarith : ⟪v, v⟫_ℝ = 0))

end Balls

end ConvexAnalysis
