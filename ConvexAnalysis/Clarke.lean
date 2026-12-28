/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ClarkeBanach
public import ConvexAnalysis.Conjugate
public import ConvexAnalysis.Hemicontinuity
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Clarke's generalized gradient in real inner product spaces

In a real inner product space `H`, Clarke's generalized gradient `∂_C f x` of `f : H → ℝ` is the
set of vectors `u` with `⟪v, u⟫ ≤ f°(x; v)` for every direction `v`: the subdifferential at `0`
of the convex function `f°(x; ·)`. It is the preimage of the dual-space version
`clarkeSubdifferentialDual f x` under the Riesz map, and in a complete space its image under the
inverse Riesz map. Most results of this file are derived from their dual-space versions in
`ClarkeBanach.lean` through this bridge; the chain rules use that the Riesz map turns composition
with `G'` into the adjoint `G'†`. Results specific to inner product spaces are the link with the
subdifferential of convex analysis, gradients and the support function.

## Main definitions

* `ConvexAnalysis.clarkeSubdifferential f x`: Clarke's generalized gradient `∂_C f x`, a set of
  vectors.

## Main statements

* `ConvexAnalysis.clarkeSubdifferential_eq_preimage_toDualMap`,
  `ConvexAnalysis.clarkeSubdifferential_eq_image_toDual_symm`: the bridge to
  `clarkeSubdifferentialDual` through the Riesz map;
  `ConvexAnalysis.toDual_symm_comp`: `(η ∘ A)^♯ = A† η^♯`, so that the dual chain rules give the
  Hilbert-space ones.
* `ConvexAnalysis.hasSubgradientAt_clarkeDeriv_iff`: `u ∈ ∂_C f x` iff `u` is a subgradient of
  `f°(x; ·)` at `0`.
* `ConvexAnalysis.norm_le_of_mem_clarkeSubdifferential`,
  `ConvexAnalysis.nonempty_clarkeSubdifferential`, `ConvexAnalysis.convex_clarkeSubdifferential`,
  `ConvexAnalysis.isClosed_clarkeSubdifferential`: basic properties of `∂_C f x`.
* `ConvexAnalysis.exists_mem_clarkeSubdifferential_inner_eq`,
  `ConvexAnalysis.clarkeDeriv_eq_supportFunction`: the max formula; `f°(x; ·)` is the support
  function of `∂_C f x`.
* `ConvexAnalysis.zero_mem_clarkeSubdifferential_of_isLocalMin`,
  `ConvexAnalysis.zero_mem_clarkeSubdifferential_of_isLocalMax`: Fermat's rule.
* `ConvexAnalysis.clarkeSubdifferential_neg`,
  `ConvexAnalysis.clarkeSubdifferential_const_smul_of_pos`,
  `ConvexAnalysis.clarkeSubdifferential_const_smul`: `∂_C (-f) x = -∂_C f x` and
  `∂_C (c f) x = c ∂_C f x`.
* `ConvexAnalysis.clarkeSubdifferential_eq_singleton_of_hasStrictFDerivAt`,
  `ConvexAnalysis.clarkeSubdifferential_eq_singleton_of_contDiffAt`: `∂_C f x = {∇f x}` for
  strictly differentiable `f`; `ConvexAnalysis.gradient_mem_clarkeSubdifferential`.
* `ConvexAnalysis.hasStrictFDerivAt_of_clarkeSubdifferential_subset_singleton`: the converse in
  finite dimension.
* `ConvexAnalysis.clarkeSubdifferential_add_subset`,
  `ConvexAnalysis.clarkeSubdifferential_sum_subset`: the sum rule
  `∂_C (f + g) x ⊆ ∂_C f x + ∂_C g x`;
  `ConvexAnalysis.clarkeSubdifferential_add_eq_of_hasStrictFDerivAt`: equality if `g` is strictly
  differentiable;
  `ConvexAnalysis.clarkeSubdifferential_add_eq_of_clarkeRegularAt`,
  `ConvexAnalysis.clarkeSubdifferential_sum_eq_of_clarkeRegularAt`: equality for regular functions.
* `ConvexAnalysis.clarkeSubdifferential_eq_subdifferential_coe`: for a convex `f` continuous at
  `x`, Clarke's generalized gradient is the subdifferential of convex analysis.
* `ConvexAnalysis.exists_mem_clarkeSubdifferential_sub_eq_inner`: Lebourg's mean value theorem.
* `ConvexAnalysis.mem_clarkeSubdifferential_of_tendsto`,
  `ConvexAnalysis.isClosed_graph_clarkeSubdifferential`: `∂_C f` has a closed graph, for every
  `f`; `ConvexAnalysis.isLocallyBoundedClosedGraph_clarkeSubdifferential`: for locally Lipschitz
  `f` it also has nonempty values and is locally bounded.
* `ConvexAnalysis.clarkeSubdifferential_iSup_subset`, `ConvexAnalysis.clarkeSubdifferential_iSup`:
  the **max rule** `∂_C (⨆ i, F i) x ⊆ convexHull (⋃ active i, ∂_C (F i) x)` for `F i` Lipschitz
  near `x` (complete `H`), with equality if the active `F i` are regular.
* `ConvexAnalysis.clarkeSubdifferential_comp_subset_of_hasStrictFDerivAt`: the **chain rule**
  `∂_C (f ∘ G) x ⊆ G'† (∂_C f (G x))` for a strictly differentiable `G`, and the linear case
  `ConvexAnalysis.clarkeSubdifferential_comp_continuousLinearMap_subset`; equality for a regular
  `f` (`ConvexAnalysis.clarkeSubdifferential_comp_eq_of_clarkeRegularAt`), a regular `-f`
  (`ConvexAnalysis.clarkeSubdifferential_comp_eq_of_clarkeRegularAt_neg`), a convex `f`
  (`ConvexAnalysis.clarkeSubdifferential_comp_eq_of_convexOn`) and a surjective `G'`
  (`ConvexAnalysis.clarkeSubdifferential_comp_eq_of_surjective`).

## Implementation notes

The generalized directional derivative `f°` and regularity are in `ClarkeDeriv.lean` and
`ClarkeRegular.lean`, for normed spaces. The calculus of the generalized gradient is proved once, in
the dual space (`ClarkeBanach.lean`), and transported here: membership through
`ConvexAnalysis.clarkeSubdifferential_eq_preimage_toDualMap`, which needs no completeness, and
images of sets through `ConvexAnalysis.clarkeSubdifferential_eq_image_toDual_symm`, which needs the
Riesz representation theorem and hence a complete space.

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Chapter 2.
* [F. H. Clarke, *Nonsmooth analysis and optimization*][Clarke1980], Proceedings of the
  International Congress of Mathematicians (Helsinki, 1978), Acad. Sci. Fennica, 1980, 847–853,
  Section 2 (the definitions of `f°(x; v)` and `∂_C f x`).
* [G. Lebourg, *Valeur moyenne pour gradient généralisé*][Lebourg1975], C. R. Acad. Sci. Paris Sér.
  A 281 (1975), 795–797.
* [R. T. Rockafellar, R. J.-B. Wets, *Variational Analysis*][RW], Springer, 1998, Chapters 7 and 10
  (subdifferential regularity and calculus rules, in `ℝⁿ`).

## Tags

Clarke generalized gradient, locally Lipschitz function, nonsmooth analysis, Lebourg's mean value
theorem, sum rule, max rule, chain rule, Riesz representation
-/

@[expose] public section

open Set Filter Topology Function InnerProductSpace
open scoped InnerProductSpace Pointwise NNReal Gradient

namespace ConvexAnalysis

section Subdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → ℝ} {x u : H} {K L : ℝ≥0} {U V : Set H}

/-- **Clarke's generalized gradient** `∂_C f x`: the vectors `u` with `⟪v, u⟫ ≤ f°(x; v)` for
every direction `v` [Clarke, Chapter 2][Clarke], [Clarke1980, Section 2][Clarke1980] (there as a
subset of the dual space, here through the Riesz map; see `ConvexAnalysis.clarkeSubdifferentialDual`
for the dual form). It is the subdifferential at `0` of `f°(x; ·)`
(`clarkeSubdifferential_eq_subdifferential`), a convex function when `f` is Lipschitz near `x`.
The set is Clarke's generalized gradient only for `f` Lipschitz near `x`; for other `f`, Clarke's
general definition through the normal cone to the epigraph gives a set contained in this one. -/
def clarkeSubdifferential (f : H → ℝ) (x : H) : Set H :=
  {u | ∀ v, (⟪v, u⟫_ℝ : EReal) ≤ clarkeDeriv f x v}

/-- Membership in `∂_C f x`, unfolded. -/
@[simp]
theorem mem_clarkeSubdifferential :
    u ∈ clarkeSubdifferential f x ↔ ∀ v, (⟪v, u⟫_ℝ : EReal) ≤ clarkeDeriv f x v :=
  Iff.rfl

/-- `∂_C f x` depends only on the values of `f` near `x`. -/
theorem clarkeSubdifferential_congr (h : f =ᶠ[𝓝 x] g) :
    clarkeSubdifferential f x = clarkeSubdifferential g x := by
  ext u
  simp only [mem_clarkeSubdifferential, clarkeDeriv_congr h]

/-! ### The bridge to the dual space -/

/-- The Riesz map in the form used here: `toDualMap u v = ⟪v, u⟫`. -/
private theorem toDualMap_apply_eq (u v : H) : toDualMap ℝ H u v = ⟪v, u⟫_ℝ := by
  rw [toDualMap_apply_apply, real_inner_comm]

/-- In a real inner product space, `u ∈ clarkeSubdifferential f x` iff the functional
`⟪u, ·⟫` lies in `clarkeSubdifferentialDual f x`. -/
theorem clarkeSubdifferential_eq_preimage_toDualMap (f : H → ℝ) (x : H) :
    clarkeSubdifferential f x = toDualMap ℝ H ⁻¹' clarkeSubdifferentialDual f x := by
  ext u
  rw [mem_preimage, mem_clarkeSubdifferential, mem_clarkeSubdifferentialDual]
  simp only [toDualMap_apply_eq]

/-- Clarke's generalized gradient of a constant function is `{0}`. -/
@[simp]
theorem clarkeSubdifferential_const (c : ℝ) (x : H) :
    clarkeSubdifferential (fun _ ↦ c) x = {0} := by
  ext u
  rw [clarkeSubdifferential_eq_preimage_toDualMap, mem_preimage, clarkeSubdifferentialDual_const,
    mem_singleton_iff, mem_singleton_iff, map_eq_zero_iff _ (toDualMap ℝ H).injective]

/-- `u ∈ ∂_C f x` iff `u` is a subgradient of the convex function `f°(x; ·)` at `0`. -/
theorem hasSubgradientAt_clarkeDeriv_iff :
    HasSubgradientAt (clarkeDeriv f x) u 0 ↔ u ∈ clarkeSubdifferential f x := by
  rw [hasSubgradientAt_iff_of_eq_coe (r := 0) (by simp)]
  simp

/-- Clarke's generalized gradient is the subdifferential of `f°(x; ·)` at `0`. -/
theorem clarkeSubdifferential_eq_subdifferential (f : H → ℝ) (x : H) :
    clarkeSubdifferential f x = subdifferential (clarkeDeriv f x) 0 := by
  ext u
  exact hasSubgradientAt_clarkeDeriv_iff.symm

/-- `∂_C f x` is convex, for every `f`. -/
theorem convex_clarkeSubdifferential (f : H → ℝ) (x : H) :
    Convex ℝ (clarkeSubdifferential f x) := by
  rw [clarkeSubdifferential_eq_subdifferential]
  exact convex_subdifferential _ _

/-- `∂_C f x` is closed, for every `f`. -/
theorem isClosed_clarkeSubdifferential (f : H → ℝ) (x : H) :
    IsClosed (clarkeSubdifferential f x) := by
  rw [clarkeSubdifferential_eq_subdifferential]
  exact isClosed_subdifferential _ _

/-- The elements of `∂_C f x` have norm at most the Lipschitz constant of `f` near `x`. -/
theorem norm_le_of_mem_clarkeSubdifferential (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (hu : u ∈ clarkeSubdifferential f x) : ‖u‖ ≤ K := by
  rw [clarkeSubdifferential_eq_preimage_toDualMap] at hu
  simpa using norm_le_of_mem_clarkeSubdifferentialDual hU hf hu

/-- For `f` Lipschitz near `x`, `∂_C f x` is bounded. -/
theorem isBounded_clarkeSubdifferential (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    Bornology.IsBounded (clarkeSubdifferential f x) :=
  isBounded_iff_forall_norm_le.2 ⟨K, fun _ hu ↦ norm_le_of_mem_clarkeSubdifferential hU hf hu⟩

/-- **Fermat's rule** for Clarke's generalized gradient: `0 ∈ ∂_C f x` at a local minimum. -/
theorem zero_mem_clarkeSubdifferential_of_isLocalMin (h : IsLocalMin f x) :
    (0 : H) ∈ clarkeSubdifferential f x := by
  rw [clarkeSubdifferential_eq_preimage_toDualMap, mem_preimage, map_zero]
  exact zero_mem_clarkeSubdifferentialDual_of_isLocalMin h

/-- **Fermat's rule** for Clarke's generalized gradient: `0 ∈ ∂_C f x` at a local maximum. -/
theorem zero_mem_clarkeSubdifferential_of_isLocalMax (h : IsLocalMax f x) :
    (0 : H) ∈ clarkeSubdifferential f x := by
  rw [clarkeSubdifferential_eq_preimage_toDualMap, mem_preimage, map_zero]
  exact zero_mem_clarkeSubdifferentialDual_of_isLocalMax h

/-- `∂_C (-f) x = -∂_C f x`. No hypothesis on `f` is needed. -/
theorem clarkeSubdifferential_neg (f : H → ℝ) (x : H) :
    clarkeSubdifferential (-f) x = -clarkeSubdifferential f x := by
  ext u
  simp only [clarkeSubdifferential_eq_preimage_toDualMap, mem_preimage, Set.mem_neg,
    clarkeSubdifferentialDual_neg, map_neg]

/-- `∂_C (c f) x = c ∂_C f x` for `c > 0`. No hypothesis on `f` is needed. -/
theorem clarkeSubdifferential_const_smul_of_pos (f : H → ℝ) (x : H) {c : ℝ} (hc : 0 < c) :
    clarkeSubdifferential (c • f) x = c • clarkeSubdifferential f x := by
  ext u
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', clarkeSubdifferential_eq_preimage_toDualMap,
    clarkeSubdifferential_eq_preimage_toDualMap, mem_preimage, mem_preimage,
    clarkeSubdifferentialDual_const_smul_of_pos f x hc, mem_smul_set_iff_inv_smul_mem₀ hc.ne',
    map_smulₛₗ, RCLike.conj_to_real]

/-- Every subgradient of convex analysis is in Clarke's generalized gradient; no convexity is
needed. -/
theorem subdifferential_coe_subset_clarkeSubdifferential (f : H → ℝ) (x : H) :
    subdifferential (fun y ↦ (f y : EReal)) x ⊆ clarkeSubdifferential f x := by
  intro u hu
  rw [mem_subdifferential, hasSubgradientAt_coe_iff] at hu
  rw [clarkeSubdifferential_eq_preimage_toDualMap]
  exact setOf_forall_add_le_subset_clarkeSubdifferentialDual f x fun y ↦ by
    rw [toDualMap_apply_eq]
    exact hu y

/-- For a convex `f : H → ℝ` continuous at `x`, Clarke's generalized gradient is the
subdifferential of convex analysis [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferential_eq_subdifferential_coe (hf : ConvexOn ℝ univ f)
    (hfc : ContinuousAt f x) :
    clarkeSubdifferential f x = subdifferential (fun y ↦ (f y : EReal)) x := by
  ext u
  rw [clarkeSubdifferential_eq_preimage_toDualMap, mem_preimage,
    clarkeSubdifferentialDual_eq_of_convexOn hf hfc, mem_ofPred_eq, mem_subdifferential,
    hasSubgradientAt_coe_iff]
  simp only [toDualMap_apply_eq]

/-- In finite dimension, Clarke's generalized gradient of a convex `f : H → ℝ` is its
subdifferential of convex analysis. -/
theorem clarkeSubdifferential_eq_subdifferential_coe_of_finiteDimensional [FiniteDimensional ℝ H]
    (hf : ConvexOn ℝ univ f) (x : H) :
    clarkeSubdifferential f x = subdifferential (fun y ↦ (f y : EReal)) x :=
  clarkeSubdifferential_eq_subdifferential_coe hf
    ((hf.continuousOn isOpen_univ).continuousAt univ_mem)

/-- For regular `f` and `g` Lipschitz near `x`, `∂_C f x + ∂_C g x ⊆ ∂_C (f + g) x`. -/
theorem add_subset_clarkeSubdifferential_add_of_clarkeRegularAt (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hV : V ∈ 𝓝 x) (hg : LipschitzOnWith L g V)
    (hfr : ClarkeRegularAt f x) (hgr : ClarkeRegularAt g x) :
    clarkeSubdifferential f x + clarkeSubdifferential g x ⊆ clarkeSubdifferential (f + g) x := by
  rintro _ ⟨u, hu, w, hw, rfl⟩
  rw [clarkeSubdifferential_eq_preimage_toDualMap] at hu hw ⊢
  rw [mem_preimage, map_add]
  exact add_subset_clarkeSubdifferentialDual_add_of_clarkeRegularAt hU hf hV hg hfr hgr
    ⟨_, hu, _, hw, rfl⟩

/-- For a regular `f` Lipschitz near `x`, `u ∈ ∂_C f x` iff `⟪v, u⟫ ≤ f'(x; v)` for every `v`,
where `f'(x; v)` is the right derivative of `t ↦ f (x + t • v)` at `0`
[Clarke, Chapter 2][Clarke]. -/
theorem ClarkeRegularAt.mem_clarkeSubdifferential_iff (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hr : ClarkeRegularAt f x) :
    u ∈ clarkeSubdifferential f x ↔
      ∀ v, ⟪v, u⟫_ℝ ≤ derivWithin (fun t : ℝ ↦ f (x + t • v)) (Ici 0) 0 := by
  rw [clarkeSubdifferential_eq_preimage_toDualMap, mem_preimage,
    hr.mem_clarkeSubdifferentialDual_iff hU hf]
  simp only [toDualMap_apply_eq]

section Complete

variable [CompleteSpace H]

/-- In a real Hilbert space, Clarke's generalized gradient `clarkeSubdifferential f x` is the
image of `clarkeSubdifferentialDual f x` under the inverse of the Riesz map. -/
theorem clarkeSubdifferential_eq_image_toDual_symm (f : H → ℝ) (x : H) :
    clarkeSubdifferential f x = (toDual ℝ H).symm '' clarkeSubdifferentialDual f x := by
  rw [LinearIsometryEquiv.image_eq_preimage_symm, LinearIsometryEquiv.symm_symm,
    clarkeSubdifferential_eq_preimage_toDualMap]
  rfl

/-- In a real Hilbert space, the Riesz map sends `clarkeSubdifferential f x` onto
`clarkeSubdifferentialDual f x`. -/
theorem image_toDual_clarkeSubdifferential (f : H → ℝ) (x : H) :
    toDual ℝ H '' clarkeSubdifferential f x = clarkeSubdifferentialDual f x := by
  rw [clarkeSubdifferential_eq_image_toDual_symm, ← image_comp]
  simp

/-- The vector that represents a functional `ξ` lies in `∂_C f x` iff `ξ` lies in the dual-space
generalized gradient. -/
theorem toDual_symm_mem_clarkeSubdifferential_iff {ξ : StrongDual ℝ H} :
    (toDual ℝ H).symm ξ ∈ clarkeSubdifferential f x ↔ ξ ∈ clarkeSubdifferentialDual f x := by
  rw [clarkeSubdifferential_eq_image_toDual_symm,
    (toDual ℝ H).symm.injective.mem_set_image]

/-- **Max formula** for Clarke's generalized gradient: for `f` Lipschitz near `x`, some
`u ∈ ∂_C f x` has `⟪v, u⟫ = f°(x; v)`; so `f°(x; v)` is the largest value of `⟪v, ·⟫` on
`∂_C f x` [Clarke, Chapter 2][Clarke]. -/
theorem exists_mem_clarkeSubdifferential_inner_eq (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (v : H) : ∃ u ∈ clarkeSubdifferential f x, (⟪v, u⟫_ℝ : EReal) = clarkeDeriv f x v := by
  obtain ⟨ξ, hξ, he⟩ := exists_mem_clarkeSubdifferentialDual_eq hU hf v
  refine ⟨(toDual ℝ H).symm ξ, toDual_symm_mem_clarkeSubdifferential_iff.2 hξ, ?_⟩
  rw [← he, real_inner_comm, toDual_symm_apply]

/-- For `f` Lipschitz near `x`, Clarke's generalized gradient is nonempty. -/
theorem nonempty_clarkeSubdifferential (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    (clarkeSubdifferential f x).Nonempty := by
  rw [clarkeSubdifferential_eq_image_toDual_symm]
  exact (nonempty_clarkeSubdifferentialDual hU hf).image _

/-- `f°(x; ·)` is the support function of `∂_C f x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeDeriv_eq_supportFunction (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    clarkeDeriv f x = supportFunction (clarkeSubdifferential f x) := by
  funext v
  refine le_antisymm ?_ (iSup₂_le fun u hu ↦ ?_)
  · obtain ⟨u, hu, he⟩ := exists_mem_clarkeSubdifferential_inner_eq hU hf v
    rw [← he, real_inner_comm]
    exact inner_le_supportFunction hu v
  · rw [real_inner_comm]
    exact hu v

/-- `∂_C (c f) x = c ∂_C f x` for every real `c`, for `f` Lipschitz near `x`. For `c = 0` this
uses that `∂_C f x` is nonempty. -/
theorem clarkeSubdifferential_const_smul (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (c : ℝ) :
    clarkeSubdifferential (c • f) x = c • clarkeSubdifferential f x := by
  rw [clarkeSubdifferential_eq_image_toDual_symm, clarkeSubdifferential_eq_image_toDual_symm,
    clarkeSubdifferentialDual_const_smul hU hf c, image_smul_setₛₗ, RCLike.conj_to_real]

/-- **Sum rule** for Clarke's generalized gradient: `∂_C (f + g) x ⊆ ∂_C f x + ∂_C g x` for `f`
and `g` Lipschitz near `x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferential_add_subset (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (hV : V ∈ 𝓝 x) (hg : LipschitzOnWith L g V) :
    clarkeSubdifferential (f + g) x ⊆ clarkeSubdifferential f x + clarkeSubdifferential g x := by
  simp only [clarkeSubdifferential_eq_image_toDual_symm, ← image_add]
  exact image_mono (clarkeSubdifferentialDual_add_subset hU hf hV hg)

/-- **Sum rule with equality** for regular functions [Clarke, Chapter 2][Clarke]:
`∂_C (f + g) x = ∂_C f x + ∂_C g x` for `f` and `g` regular and Lipschitz near `x`; `f + g` is
regular as well (`ClarkeRegularAt.add`). -/
theorem clarkeSubdifferential_add_eq_of_clarkeRegularAt (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hV : V ∈ 𝓝 x) (hg : LipschitzOnWith L g V)
    (hfr : ClarkeRegularAt f x) (hgr : ClarkeRegularAt g x) :
    clarkeSubdifferential (f + g) x = clarkeSubdifferential f x + clarkeSubdifferential g x :=
  Subset.antisymm (clarkeSubdifferential_add_subset hU hf hV hg)
    (add_subset_clarkeSubdifferential_add_of_clarkeRegularAt hU hf hV hg hfr hgr)

/-- `∂_C (f + g) x = ∂_C f x + {∇g x}` for `g` strictly differentiable at `x`; nothing is
assumed on `f`. -/
theorem clarkeSubdifferential_add_eq_of_hasStrictFDerivAt {g' : H →L[ℝ] ℝ}
    (hg : HasStrictFDerivAt g g' x) :
    clarkeSubdifferential (f + g) x = clarkeSubdifferential f x + {(toDual ℝ H).symm g'} := by
  simp only [clarkeSubdifferential_eq_image_toDual_symm]
  rw [clarkeSubdifferentialDual_add_eq_of_hasStrictFDerivAt hg, image_add, image_singleton]

/-- For a strictly differentiable `f`, Clarke's generalized gradient is the gradient:
`∂_C f x = {∇f x}` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferential_eq_singleton_of_hasStrictFDerivAt {f' : H →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt f f' x) :
    clarkeSubdifferential f x = {(toDual ℝ H).symm f'} := by
  rw [clarkeSubdifferential_eq_image_toDual_symm,
    clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt hf, image_singleton]

/-- For `f` continuously differentiable near `x`, Clarke's generalized gradient is
`{∇f x}`. -/
theorem clarkeSubdifferential_eq_singleton_of_contDiffAt (hf : ContDiffAt ℝ 1 f x) :
    clarkeSubdifferential f x = {∇ f x} := by
  rw [clarkeSubdifferential_eq_image_toDual_symm,
    clarkeSubdifferentialDual_eq_singleton_of_contDiffAt hf, image_singleton]
  rfl

/-- The Fréchet derivative, as a vector, lies in `∂_C f x` [Clarke, Chapter 2][Clarke]; no Lipschitz
hypothesis is needed. -/
theorem toDual_symm_mem_clarkeSubdifferential_of_hasFDerivAt {f' : H →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' x) : (toDual ℝ H).symm f' ∈ clarkeSubdifferential f x :=
  toDual_symm_mem_clarkeSubdifferential_iff.2 (mem_clarkeSubdifferentialDual_of_hasFDerivAt hf)

/-- The gradient of a function differentiable at `x` lies in `∂_C f x`; no Lipschitz hypothesis
is needed. -/
theorem gradient_mem_clarkeSubdifferential (hf : DifferentiableAt ℝ f x) :
    ∇ f x ∈ clarkeSubdifferential f x :=
  toDual_symm_mem_clarkeSubdifferential_of_hasFDerivAt hf.hasFDerivAt

/-- **Lebourg's mean value theorem** ([Lebourg][Lebourg1975]; [Clarke, Chapter 2][Clarke]): if `f`
is Lipschitz near every point of the segment `[x, y]`, then `f y - f x = ⟪y - x, u⟫` for some
`u ∈ ∂_C f z` at a point `z` of the open segment. -/
theorem exists_mem_clarkeSubdifferential_sub_eq_inner {x y : H}
    (hf : ∀ z ∈ segment ℝ x y, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K f U) :
    ∃ z ∈ openSegment ℝ x y, ∃ u ∈ clarkeSubdifferential f z, f y - f x = ⟪y - x, u⟫_ℝ := by
  obtain ⟨z, hz, ξ, hξ, he⟩ := exists_mem_clarkeSubdifferentialDual_sub_eq hf
  refine ⟨z, hz, (toDual ℝ H).symm ξ, toDual_symm_mem_clarkeSubdifferential_iff.2 hξ, ?_⟩
  rw [he, real_inner_comm, toDual_symm_apply]

section Sum

variable {ι : Type*} {s : Finset ι} {F : ι → H → ℝ}

/-- **Sum rule** for finitely many functions Lipschitz near `x`:
`∂_C (∑ i, F i) x ⊆ ∑ i, ∂_C (F i) x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferential_sum_subset
    (hF : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U) :
    clarkeSubdifferential (∑ i ∈ s, F i) x ⊆ ∑ i ∈ s, clarkeSubdifferential (F i) x := by
  simp only [clarkeSubdifferential_eq_image_toDual_symm, ← image_finsetSum]
  exact image_mono (clarkeSubdifferentialDual_sum_subset hF)

/-- **Sum rule with equality** for finitely many regular functions Lipschitz near `x`:
`∂_C (∑ i, F i) x = ∑ i, ∂_C (F i) x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferential_sum_eq_of_clarkeRegularAt
    (hF : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U)
    (hr : ∀ i ∈ s, ClarkeRegularAt (F i) x) :
    clarkeSubdifferential (∑ i ∈ s, F i) x = ∑ i ∈ s, clarkeSubdifferential (F i) x := by
  simp only [clarkeSubdifferential_eq_image_toDual_symm, ← image_finsetSum]
  rw [clarkeSubdifferentialDual_sum_eq_of_clarkeRegularAt hF hr]

end Sum

end Complete

/-! ### Closed graph -/

/-- **Closed graph** of `∂_C f`, for every `f`, even along weakly convergent `uᵢ`
[Clarke, Chapter 2][Clarke]. -/
theorem mem_clarkeSubdifferential_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {xs us : ι → H} (hx : Tendsto xs l (𝓝 x))
    (hu : ∀ v, Tendsto (fun i ↦ ⟪v, us i⟫_ℝ) l (𝓝 ⟪v, u⟫_ℝ))
    (hmem : ∀ᶠ i in l, us i ∈ clarkeSubdifferential f (xs i)) :
    u ∈ clarkeSubdifferential f x := by
  simp only [clarkeSubdifferential_eq_preimage_toDualMap, mem_preimage] at hmem ⊢
  exact mem_clarkeSubdifferentialDual_of_tendsto hx (by simpa only [toDualMap_apply_eq] using hu)
    hmem

/-- The graph of `∂_C f` is closed, for every `f` [Clarke, Chapter 2][Clarke]. -/
theorem isClosed_graph_clarkeSubdifferential (f : H → ℝ) :
    IsClosed {p : H × H | p.2 ∈ clarkeSubdifferential f p.1} := by
  have hc : Continuous fun p : H × H ↦ (p.1, StrongDual.toWeakDual (toDualMap ℝ H p.2)) :=
    continuous_fst.prodMk (NormedSpace.Dual.toWeakDual_continuous.comp
      ((toDualMap ℝ H).continuous.comp continuous_snd))
  convert (isClosed_graph_clarkeSubdifferentialDual f).preimage hc using 1
  ext p
  simp [clarkeSubdifferential_eq_preimage_toDualMap]

/-- Finite dimension: `∂_C f x` is compact. -/
theorem isCompact_clarkeSubdifferential [FiniteDimensional ℝ H] (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) : IsCompact (clarkeSubdifferential f x) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_clarkeSubdifferential f x)
    (isBounded_clarkeSubdifferential hU hf)

/-- **A single generalized gradient is a strict derivative**, the converse of the statement that
`∂_C f x` is a singleton for strictly differentiable `f`, part of [Clarke, Proposition
2.2.4][Clarke]: in finite dimension, if `f` is Lipschitz near `x` and `∂_C f x` contains at most
`u`, then `f` is strictly differentiable at `x` with gradient `u`. Clarke's version for Banach
spaces has a weaker notion of strict derivative, uniform only for directions in compact sets. -/
theorem hasStrictFDerivAt_of_clarkeSubdifferential_subset_singleton [ProperSpace H] (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (h : clarkeSubdifferential f x ⊆ {u}) :
    HasStrictFDerivAt f (innerSL ℝ u) x := by
  -- near `x` all generalized gradients are close to `u`
  have key : ∀ ε > 0, ∀ᶠ z in 𝓝 x, ∀ w ∈ clarkeSubdifferential f z, ‖w - u‖ ≤ ε := by
    intro ε hε
    by_contra hne
    simp only [not_eventually, not_forall, not_le] at hne
    obtain ⟨xs, hxs, hw⟩ := frequently_iff_seq_forall.1 hne
    choose w hw hwε using hw
    have hb : ∀ᶠ n in atTop, w n ∈ Metric.closedBall (0 : H) K := by
      filter_upwards [hxs.eventually (eventually_mem_nhds_iff.2 hU)] with n hn
      exact mem_closedBall_zero_iff.2 (norm_le_of_mem_clarkeSubdifferential hn hf (hw n))
    obtain ⟨b, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : H) K).tendsto_subseq' hb.frequently
    have hbu : b = u := h (mem_clarkeSubdifferential_of_tendsto (hxs.comp hφ.tendsto_atTop)
      (fun v ↦ ((continuous_const.inner continuous_id).tendsto b).comp hlim)
      (Eventually.of_forall fun n ↦ hw (φ n)))
    have h1 : Tendsto (fun n ↦ ‖w (φ n) - u‖) atTop (𝓝 ‖b - u‖) := (hlim.sub_const u).norm
    have h2 := ge_of_tendsto' h1 fun n ↦ (hwε (φ n)).le
    rw [hbu, sub_self, norm_zero] at h2
    exact hε.not_ge h2
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (key ε hε))
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds x hδ) (Metric.ball_mem_nhds x hδ)]
    with p hp
  have hseg := (convex_ball x δ).segment_subset hp.2 hp.1
  obtain ⟨z, hz, w, hw, he⟩ := exists_mem_clarkeSubdifferential_sub_eq_inner (f := f)
    fun z hz ↦ ⟨K, Metric.ball x δ, Metric.isOpen_ball.mem_nhds (hseg hz),
      hf.mono fun y hy ↦ (hb hy).1⟩
  have h1 := (hb (hseg (openSegment_subset_segment ℝ _ _ hz))).2 w hw
  rw [he, innerSL_apply_apply, real_inner_comm, ← inner_sub_left, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by gcongr)

/-- **Clarke's generalized gradient of a locally Lipschitz function** has nonempty values, a
closed graph and is locally bounded (by the local Lipschitz constants) [Clarke, Chapter 2][Clarke].
-/
theorem isLocallyBoundedClosedGraph_clarkeSubdifferential [CompleteSpace H]
    (hf : LocallyLipschitz f) : IsLocallyBoundedClosedGraph (clarkeSubdifferential f) where
  nonempty x := by
    obtain ⟨K, U, hU, hK⟩ := hf x
    exact nonempty_clarkeSubdifferential hU hK
  isClosed_graph := isClosed_graph_clarkeSubdifferential f
  locallyBounded x := by
    obtain ⟨K, U, hU, hK⟩ := hf x
    refine ⟨interior U, interior_mem_nhds.2 hU, isBounded_iff_forall_norm_le.2 ⟨K, ?_⟩⟩
    intro u hu
    obtain ⟨y, hy, hu⟩ := mem_iUnion₂.1 hu
    exact norm_le_of_mem_clarkeSubdifferential (mem_interior_iff_mem_nhds.1 hy) hK hu

/-! ### The max rule -/

section Max

variable {ι : Type*} [Finite ι] [Nonempty ι] {F : ι → H → ℝ}

/-- **Max rule** for Clarke's generalized gradient, part of [Clarke, Proposition 2.3.12][Clarke]:
for finitely many `F i : H → ℝ` Lipschitz near `x`, `∂_C (⨆ i, F i) x` lies in the convex hull of
the `∂_C (F i) x` over the active indices, those with `F i x = ⨆ j, F j x` (complete `H`). -/
theorem clarkeSubdifferential_iSup_subset [CompleteSpace H]
    (hF : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U) :
    clarkeSubdifferential (fun y ↦ ⨆ i, F i y) x ⊆
      convexHull ℝ (⋃ (i) (_ : F i x = ⨆ j, F j x), clarkeSubdifferential (F i) x) := by
  simp only [clarkeSubdifferential_eq_image_toDual_symm, ← image_iUnion₂]
  exact (image_mono (clarkeSubdifferentialDual_iSup_subset hF)).trans_eq
    ((toDual ℝ H).symm.toLinearEquiv.toLinearMap.restrictScalars ℝ |>.image_convexHull _)

/-- **Max rule with equality** for regular functions in Hilbert spaces, special case of [Clarke,
Proposition 2.3.12][Clarke]: for finitely many `F i : H → ℝ` Lipschitz near `x` whose active members
are regular at `x`, `∂_C (⨆ i, F i) x` is the convex hull of the `∂_C (F i) x` over the active
indices, and `⨆ i, F i` is regular at `x` (`clarkeRegularAt_iSup`). -/
theorem clarkeSubdifferential_iSup [CompleteSpace H]
    (hF : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U)
    (hr : ∀ i, F i x = ⨆ j, F j x → ClarkeRegularAt (F i) x) :
    clarkeSubdifferential (fun y ↦ ⨆ i, F i y) x =
      convexHull ℝ (⋃ (i) (_ : F i x = ⨆ j, F j x), clarkeSubdifferential (F i) x) := by
  have hc : ∀ i, ContinuousAt (F i) x := fun i ↦
    let ⟨_, _, hU, hK⟩ := hF i
    hK.continuousOn.continuousAt hU
  refine Subset.antisymm (clarkeSubdifferential_iSup_subset hF)
    (convexHull_min (iUnion₂_subset fun i hi u hu ↦ ?_) (convex_clarkeSubdifferential _ x))
  rw [clarkeSubdifferential_eq_preimage_toDualMap] at hu ⊢
  exact clarkeSubdifferentialDual_subset_clarkeSubdifferentialDual_iSup hc hr hi hu

end Max

end Subdifferential

/-! ### Chain rules -/

section ChainRule

variable {H K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [CompleteSpace K'] {f : K' → ℝ} {G : H → K'}
  {G' : H →L[ℝ] K'} {x : H} {U : Set K'} {L : ℝ≥0}

/-- The Riesz map turns composition with a bounded linear map `A` into its adjoint: the vector
that represents `η ∘ A` is `A†` applied to the vector that represents `η`. -/
theorem toDual_symm_comp (A : H →L[ℝ] K') (η : StrongDual ℝ K') :
    (toDual ℝ H).symm (η.comp A) = ContinuousLinearMap.adjoint A ((toDual ℝ K').symm η) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [toDual_symm_apply, ContinuousLinearMap.adjoint_inner_left, toDual_symm_apply,
    ContinuousLinearMap.comp_apply]

/-- The images of a set of functionals under composition with `A` and the Riesz map are the
images of the representing vectors under the adjoint `A†`. -/
theorem image_toDual_symm_image_comp (A : H →L[ℝ] K') (S : Set (StrongDual ℝ K')) :
    (toDual ℝ H).symm '' ((fun η : StrongDual ℝ K' ↦ η.comp A) '' S) =
      ContinuousLinearMap.adjoint A '' ((toDual ℝ K').symm '' S) := by
  simp only [image_image, toDual_symm_comp]

/-- **Chain rule** [Clarke, Chapter 2][Clarke]: `∂_C (f ∘ G) x ⊆ G'† (∂_C f (G x))` for `G` strictly
differentiable at `x` and `f` Lipschitz near `G x`. -/
theorem clarkeSubdifferential_comp_subset_of_hasStrictFDerivAt (hG : HasStrictFDerivAt G G' x)
    (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith L f U) :
    clarkeSubdifferential (f ∘ G) x ⊆
      (ContinuousLinearMap.adjoint G') '' clarkeSubdifferential f (G x) := by
  simp only [clarkeSubdifferential_eq_image_toDual_symm, ← image_toDual_symm_image_comp]
  exact image_mono (clarkeSubdifferentialDual_comp_subset_of_hasStrictFDerivAt hG hU hf)

/-- **Chain rule** with a bounded linear inner map:
`∂_C (f ∘ A) x ⊆ A† (∂_C f (A x))` for `f` Lipschitz near `A x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferential_comp_continuousLinearMap_subset (A : H →L[ℝ] K')
    (hU : U ∈ 𝓝 (A x)) (hf : LipschitzOnWith L f U) :
    clarkeSubdifferential (f ∘ A) x ⊆
      (ContinuousLinearMap.adjoint A) '' clarkeSubdifferential f (A x) :=
  clarkeSubdifferential_comp_subset_of_hasStrictFDerivAt A.hasStrictFDerivAt hU hf

/-- If `f°(G x; G' v) ≤ (f ∘ G)°(x; v)` in every direction `v`, then
`G'† (∂_C f (G x)) ⊆ ∂_C (f ∘ G) x`; with the chain rule this gives equality. -/
theorem image_adjoint_subset_clarkeSubdifferential_comp
    (h : ∀ v, clarkeDeriv f (G x) (G' v) ≤ clarkeDeriv (f ∘ G) x v) :
    (ContinuousLinearMap.adjoint G') '' clarkeSubdifferential f (G x) ⊆
      clarkeSubdifferential (f ∘ G) x := by
  simp only [clarkeSubdifferential_eq_image_toDual_symm, ← image_toDual_symm_image_comp]
  exact image_mono (image_comp_subset_clarkeSubdifferentialDual_comp h)

/-- **Chain rule with equality** for a strictly differentiable `G` with surjective derivative
[Clarke, Chapter 2][Clarke]: `∂_C (f ∘ G) x = G'† (∂_C f (G x))` for `f` Lipschitz near `G x`; no
regularity is needed. -/
theorem clarkeSubdifferential_comp_eq_of_surjective (hG : HasStrictFDerivAt G G' x)
    (hG' : Surjective G') (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith L f U) :
    clarkeSubdifferential (f ∘ G) x =
      (ContinuousLinearMap.adjoint G') '' clarkeSubdifferential f (G x) := by
  simp only [clarkeSubdifferential_eq_image_toDual_symm, ← image_toDual_symm_image_comp]
  rw [clarkeSubdifferentialDual_comp_eq_of_surjective hG hG' hU hf]

/-- **Chain rule with equality under regularity** [Clarke, Chapter 2][Clarke]:
`∂_C (f ∘ G) x = G'† (∂_C f (G x))` for `G` strictly differentiable at `x` and `f` Lipschitz near
`G x` and regular at `G x`; `f ∘ G` is regular at `x` as well (`ClarkeRegularAt.comp`). -/
theorem clarkeSubdifferential_comp_eq_of_clarkeRegularAt (hG : HasStrictFDerivAt G G' x)
    (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith L f U) (hr : ClarkeRegularAt f (G x)) :
    clarkeSubdifferential (f ∘ G) x =
      (ContinuousLinearMap.adjoint G') '' clarkeSubdifferential f (G x) := by
  simp only [clarkeSubdifferential_eq_image_toDual_symm, ← image_toDual_symm_image_comp]
  rw [clarkeSubdifferentialDual_comp_eq_of_clarkeRegularAt hG hU hf hr]

/-- **Chain rule with equality** if `-f` is regular at `G x` [Clarke, Chapter 2][Clarke]:
`∂_C (f ∘ G) x = G'† (∂_C f (G x))` for `G` strictly differentiable at `x` and `f` Lipschitz near
`G x`. -/
theorem clarkeSubdifferential_comp_eq_of_clarkeRegularAt_neg (hG : HasStrictFDerivAt G G' x)
    (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith L f U) (hr : ClarkeRegularAt (-f) (G x)) :
    clarkeSubdifferential (f ∘ G) x =
      (ContinuousLinearMap.adjoint G') '' clarkeSubdifferential f (G x) := by
  simp only [clarkeSubdifferential_eq_image_toDual_symm, ← image_toDual_symm_image_comp]
  rw [clarkeSubdifferentialDual_comp_eq_of_clarkeRegularAt_neg hG hU hf hr]

/-- **Chain rule for a convex outer function** [Clarke, Chapter 2][Clarke]: for `G` strictly
differentiable at `x` and `f` convex and continuous at `G x`,
`∂_C (f ∘ G) x = G'† (∂ f (G x))`, with the subdifferential of convex analysis on the right. -/
theorem clarkeSubdifferential_comp_eq_of_convexOn (hG : HasStrictFDerivAt G G' x)
    (hf : ConvexOn ℝ univ f) (hfc : ContinuousAt f (G x)) :
    clarkeSubdifferential (f ∘ G) x =
      (ContinuousLinearMap.adjoint G') '' subdifferential (fun y ↦ (f y : EReal)) (G x) := by
  obtain ⟨K, U, hU, hK⟩ := ConvexOn.exists_lipschitzOnWith hf univ_mem hfc
  rw [clarkeSubdifferential_comp_eq_of_clarkeRegularAt hG hU hK
    (clarkeRegularAt_of_convexOn hf hfc), clarkeSubdifferential_eq_subdifferential_coe hf hfc]

end ChainRule

end ConvexAnalysis
