/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.NonsmoothBackprop
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Conservative fields

Conservative fields [BoltePauwels2021][BoltePauwels2021] are set-valued generalized gradients
defined by the chain rule along absolutely continuous curves: `D` is conservative for `f` if
`(f ∘ γ)'(t) = ⟪v, γ'(t)⟫` for almost every `t` and every `v ∈ D (γ t)`. They have a calculus
with exact chain and sum rules (unlike Clarke's generalized gradient, where these are only
inclusions), they are the gradient almost everywhere, and their convex hulls contain Clarke's
generalized gradient. This is the setting in which automatic differentiation with arbitrary
choices at the kinks of the activations (`relu' 0 = s`) is a generalized derivative: this file
proves that backpropagation through a layered network, in the input or in a parameter, returns an
element of a conservative Jacobian of the network, for every choice in conservative fields of the
activations, and that it therefore is the derivative almost everywhere.

## Main definitions

* `ConvexAnalysis.IsConservativeMap F J`: `J : E → Set (E →L[ℝ] G)` is a conservative mapping
  (conservative Jacobian) for `F : E → G` [BoltePauwels2021, Definition 4][BoltePauwels2021]:
  `F` is locally Lipschitz, `J` has nonempty values, a closed graph, is locally bounded, and
  along every absolutely continuous `γ : [0, 1] → E`, for almost every `t`,
  `(F ∘ γ)'(t) = A γ'(t)` for every `A ∈ J (γ t)`.
* `ConvexAnalysis.IsConservativeField f D`: the same for `f : E → ℝ` and `D : E → Set E` on an
  inner product space, with `⟪v, γ'(t)⟫` [BoltePauwels2021, Definitions 1, 2, Lemma 2]
  [BoltePauwels2021]; `ConvexAnalysis.isConservativeField_iff_isConservativeMap` relates the two
  through the Riesz map.
* `ConvexAnalysis.PathDifferentiable f`: `f` has a conservative field
  [BoltePauwels2021, Definition 3][BoltePauwels2021].
* `ConvexAnalysis.reluField s`: the conservative field of ReLU with `[min s 0, max s 1]` at `0`.
* `ConvexAnalysis.backpropJacobians W b σ D n x`,
  `ConvexAnalysis.paramBackpropJacobians x A σ D n p`: the Jacobian products that
  backpropagation can return when the derivatives of the activations are chosen in sets `D k i`,
  in the input and in a parameter.

## Main statements

* `ConvexAnalysis.IsConservativeMap.ae_hasFDerivAt`,
  `ConvexAnalysis.IsConservativeField.ae_hasGradientAt`: **conservative fields are gradients
  almost everywhere** [BoltePauwels2021, Theorem 1][BoltePauwels2021], for maps as well;
  `ConvexAnalysis.IsConservativeField.ae_eq_singleton_gradient`: `D = {∇f}` almost everywhere.
* `ConvexAnalysis.IsConservativeField.clarkeSubdifferential_subset_convexHull`:
  **`∂_C f x ⊆ conv (D x)`** and
  `ConvexAnalysis.IsConservativeField.isConservativeField_clarkeSubdifferential`: `∂_C f` is then
  conservative [BoltePauwels2021, Corollary 1][BoltePauwels2021]; Fermat's rule `0 ∈ conv (D x)`
  [Proposition 1];
  `ConvexAnalysis.pathDifferentiable_iff_isConservativeField_clarkeSubdifferential` and
  `ConvexAnalysis.IsConservativeField.of_clarkeSubdifferential` [Corollary 2];
  `ConvexAnalysis.PathDifferentiable.sub_eq_sub_of_subset` [Corollary 3].
* Examples: `ConvexAnalysis.isConservativeMap_fderiv` and
  `ConvexAnalysis.isConservativeField_gradient` (`C¹`),
  `ConvexAnalysis.isConservativeField_clarkeSubdifferential_of_clarkeRegularAt` (Clarke regular
  functions) and `ConvexAnalysis.isConservativeField_subdifferential_of_convexOn` (convex
  functions) [Proposition 2 (i), (ii)], `ConvexAnalysis.isConservativeField_of_countable` (fields
  that are gradients outside a countable set, with any values there),
  `ConvexAnalysis.isConservativeField_relu`.
* Calculus: `ConvexAnalysis.IsConservativeMap.comp` (**the chain rule**, [Lemma 5]),
  `ConvexAnalysis.IsConservativeMap.isConservativeField_comp` (the outer chain rule `A† g`,
  [Lemma 6]), `ConvexAnalysis.IsConservativeMap.add`, `ConvexAnalysis.IsConservativeField.add`,
  `ConvexAnalysis.IsConservativeField.sum` ([Corollary 4]),
  `ConvexAnalysis.IsConservativeMap.prodMk`, `ConvexAnalysis.IsConservativeField.neg`,
  `ConvexAnalysis.IsConservativeField.isConservativeField_convexHull` and
  `ConvexAnalysis.IsConservativeField.mono` ([Remark 3 (e)]); the integral formula
  `ConvexAnalysis.IsConservativeField.sub_eq_integral` for every selection [Definition 2] and the
  uniqueness of the potential up to a constant `ConvexAnalysis.IsConservativeField.sub_eq_sub`.
* `ConvexAnalysis.isConservativeMap_separableActivation`: the diagonal maps with entries in
  conservative fields of the scalar activations are a conservative Jacobian of a separable
  activation (a case of [Lemma 3]).
* `ConvexAnalysis.isConservativeMap_backpropJacobians`,
  `ConvexAnalysis.backprop_mem_backpropJacobians`: **backpropagation returns an element of a
  conservative Jacobian of the network** [BoltePauwels2021, Theorem 8, Corollary 6]
  [BoltePauwels2021], for every choice
  `σ' k i t ∈ D k i t` in conservative fields `D k i`;
  `ConvexAnalysis.isConservativeMap_paramBackpropJacobians` in a parameter (weights and biases);
  `ConvexAnalysis.ae_hasFDerivAt_backprop_of_isConservativeField` and
  `ConvexAnalysis.ae_hasFDerivAt_paramBackprop_of_isConservativeField`: hence backpropagation is
  the derivative almost everywhere [Corollaries 5, 6], without definability;
  `ConvexAnalysis.isConservativeMap_backpropJacobians_relu` for ReLU and every `relu' 0 = s`.
* `ConvexAnalysis.ReluSubReluNeg.backprop_mem_backpropJacobians`,
  `ConvexAnalysis.ReluSubReluNeg.adjoint_backprop_mem_conservativeField`: for the network
  `x ↦ relu x - relu (-x) = x`, the output `2 s` of backpropagation lies in a conservative
  Jacobian of the identity for every `s`, and for the loss `v ↦ v 0` the output `2 s e₀` lies in a
  conservative field of the loss but in Clarke's generalized gradient `{e₀}` only for `s = 1 / 2`.

## Implementation notes

The definitions follow the chain-rule characterization [BoltePauwels2021, Lemma 2] and the
definition of conservative mappings [BoltePauwels2021, Definition 4]; the chain-rule form is also
the one recalled in [BoltePauwels2020, Definition 7][BoltePauwels2020]. Closed graph, nonempty
values and local boundedness are required of conservative mappings as of conservative fields
(Definition 4 does not repeat these standing assumptions of Section 2); Theorem 1 for mappings
uses them. The
original definition of a conservative field through vanishing circulations
`∫₀¹ max_{v ∈ D (γ t)} ⟪γ' t, v⟫ dt = 0` along loops, with a potential defined by integration
[BoltePauwels2021, Definitions 1, 2], is equivalent by [BoltePauwels2021, Lemma 2] (for locally
bounded `D`, and potentials of conservative fields are locally Lipschitz [Remark 3 (d)]); the
direction from the chain rule to the integral formula is
`ConvexAnalysis.IsConservativeField.sub_eq_integral`, the converse (which needs measurable
selections) is not formalized. Compactness of the values follows from the closed graph and local
boundedness in finite dimension (`ConvexAnalysis.IsConservativeField.isCompact`). Curves are
functions `γ : ℝ → E` absolutely continuous on `[0, 1]` in the sense of Mathlib's
`AbsolutelyContinuousOnInterval`; the chain rule is stated with `deriv γ t`, which is the
derivative of `γ` at almost every `t`
(`ConvexAnalysis.AbsolutelyContinuousOnInterval.ae_hasDerivAt`).

Theorem 1 is proved as by Bolte and Pauwels, along lines: on every line in a direction `v`,
the chain rule along the segments gives the derivative `A v` of `F` at almost every point for
every `A ∈ J`; the set of points where this holds or `F` is not differentiable is measurable (the
closed graph and local boundedness make `{(x, w) | ∃ A ∈ J x, ε ≤ ‖A v - w‖}` closed,
`ConvexAnalysis.isClosed_setOf_exists_le_norm_sub`), so Mathlib's disintegration of Haar measure
along lines (`MeasureTheory.ae_mem_of_ae_add_linearMap_mem`) and Rademacher's theorem finish the
proof over a basis. No measurable selection theorem is needed. Closed graphs of sums, products
and convex hulls are closed projections of closed sets with locally bounded fibres
(`ConvexAnalysis.isClosed_image_fst_of_isBounded`).

Corollary 2, (ii) ⇒ (i): Bolte and Pauwels prove it with a chain rule from the literature on
"fonctions saines"; here it follows from Theorem 1 and Rademacher's theorem, which give
`∇g = ∇f` almost everywhere for a potential `g` of `∂_C f`, and from
`ConvexAnalysis.eq_of_ae_hasFDerivAt_zero`.

For networks the scalar activations `σ k i` have conservative fields `D k i` on `ℝ`; for ReLU
this is `ConvexAnalysis.reluField s`, which must contain `0` and `1` at the kink (closed graph)
and may contain any further values. The conservative Jacobian of the network is
`ConvexAnalysis.backpropJacobians`, the set of `ConvexAnalysis.jacobianProduct W d n` over the
admissible diagonal values; it is built by the chain rule and need not be convex (Remark 10 of
Bolte and Pauwels). The almost-everywhere statements complement those of
`NonsmoothBackprop.lean`: there the activations have countably many kinks and the choices are the
derivative off the kinks; here the activations are path differentiable and the choices lie in
conservative fields. Taking `D k i = ∂_C (σ k i)` is allowed exactly for path differentiable
activations (Corollary 2), for example convex or Clarke regular ones.

Mathlib has absolutely continuous functions on intervals with the fundamental theorem of calculus
and composition with Lipschitz maps, Rademacher's theorem and the disintegration of Haar measure
along lines, but no conservative fields, path differentiability, or chain rule along absolutely
continuous curves; no open pull request covers them (searched on 2026-12-02 for "conservative
field", "path differentiable", "absolutely continuous curve", "chain rule absolutely continuous",
"AbsolutelyContinuousOnInterval"; the open PR #44098 adds a translation lemma for absolute
continuity on intervals). Not formalized: the equivalence with the circulation definition (see
above), the general componentwise aggregation [Lemma 3] and its converse [Lemma 4] for arbitrary
rows, Proposition 2 (iii), (iv) (prox-regular and definable functions), Section 4 (variational
stratification, the nonsmooth Morse–Sard theorem and the Kurdyka–Łojasiewicz inequality for
conservative fields), the description of the exceptional set as a finite union of manifolds
[Corollaries 5, 6], general programs with arbitrary computational graphs [Theorem 8], and
stochastic gradient methods [Section 6].

## References

The numbers of results of [BoltePauwels2021] are those of the journal version.

* [J. Bolte, E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic
  gradient methods and deep learning*][BoltePauwels2021], Math. Program. 188 (2021),
  Definitions 1–4, Lemmas 2, 3, 5, 6, Theorems 1, 8, Corollaries 1–6, Propositions 1, 2,
  Remark 3.
* [J. Bolte, E. Pauwels, *A mathematical model for automatic differentiation in machine
  learning*][BoltePauwels2020], NeurIPS 2020, Definition 7; arXiv:2006.02080.
* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Theorem 2.5.1.

## Tags

conservative field, conservative Jacobian, path differentiable, Clarke generalized gradient,
absolutely continuous curve, chain rule, automatic differentiation, backpropagation, ReLU
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric InnerProductSpace Asymptotics
open scoped InnerProductSpace NNReal Gradient Pointwise

namespace ConvexAnalysis

/-! ### Closed projections -/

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
    [ProperSpace Y] {S : Set (X × Y)}
    (hS : IsClosed S) (hb : ∀ x, ∃ U ∈ 𝓝 x, Bornology.IsBounded {y | ∃ x' ∈ U, (x', y) ∈ S}) :
    IsClosed (Prod.fst '' S) :=
  isClosed_image_fst_of_isCompact hS fun x ↦ by
    obtain ⟨U, hU, hB⟩ := hb x
    exact ⟨U, hU, _, hB.isCompact_closure, fun p hp hpU ↦ subset_closure ⟨p.1, hpU, hp⟩⟩

end Projection

/-! ### Absolutely continuous curves -/

section Curves

variable {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G] {a b : ℝ}

/-- A locally Lipschitz map after an absolutely continuous curve is absolutely continuous. -/
theorem _root_.LocallyLipschitz.comp_absolutelyContinuousOnInterval {F : E → G}
    (hF : LocallyLipschitz F) {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (F ∘ γ) a b := by
  have hc : IsCompact (γ '' uIcc a b) := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  obtain ⟨K, hK⟩ := (hF.locallyLipschitzOn (s := γ '' uIcc a b)).exists_lipschitzOnWith_of_compact
    hc
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hγ

/-- An absolutely continuous curve in a finite-dimensional space is differentiable almost
everywhere on its interval. -/
theorem AbsolutelyContinuousOnInterval.ae_hasDerivAt [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∀ᵐ t, t ∈ uIcc a b → HasDerivAt γ (deriv γ t) t := by
  filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
  exact (ht hmem).hasDerivAt

end Curves

/-! ### Definitions -/

section Definitions

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A **conservative mapping** (conservative Jacobian) `J` for `F : E → G`
[BoltePauwels2021, Definition 4][BoltePauwels2021]: `F` is locally Lipschitz, `J` has nonempty
values, a closed graph and is locally bounded, and along every absolutely continuous curve
`γ : [0, 1] → E`, for almost every `t`, `(F ∘ γ)'(t) = A γ'(t)` for every `A ∈ J (γ t)`. -/
structure IsConservativeMap (F : E → G) (J : E → Set (E →L[ℝ] G)) : Prop where
  /-- `F` is locally Lipschitz. -/
  locallyLipschitz : LocallyLipschitz F
  /-- The values are nonempty. -/
  nonempty : ∀ x, (J x).Nonempty
  /-- The graph is closed. -/
  isClosed_graph : IsClosed {p : E × (E →L[ℝ] G) | p.2 ∈ J p.1}
  /-- `J` is locally bounded. -/
  locallyBounded : ∀ x, ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ y ∈ U, J y)
  /-- The chain rule along absolutely continuous curves. -/
  hasDerivAt_comp : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 →
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → ∀ A ∈ J (γ t), HasDerivAt (F ∘ γ) (A (deriv γ t)) t

variable {F : E → G} {J J' : E → Set (E →L[ℝ] G)}

/-- A smaller closed-graph map with nonempty values is conservative as well. -/
theorem IsConservativeMap.mono (h : IsConservativeMap F J) (hne : ∀ x, (J' x).Nonempty)
    (hcl : IsClosed {p : E × (E →L[ℝ] G) | p.2 ∈ J' p.1}) (hsub : ∀ x, J' x ⊆ J x) :
    IsConservativeMap F J' where
  locallyLipschitz := h.locallyLipschitz
  nonempty := hne
  isClosed_graph := hcl
  locallyBounded x := by
    obtain ⟨U, hU, hB⟩ := h.locallyBounded x
    exact ⟨U, hU, hB.subset (iUnion₂_mono fun y _ ↦ hsub y)⟩
  hasDerivAt_comp γ hγ := by
    filter_upwards [h.hasDerivAt_comp γ hγ] with t ht hmem A hA
    exact ht hmem A (hsub _ hA)

/-- Conservativity only depends on the values. -/
theorem IsConservativeMap.congr (h : IsConservativeMap F J) (hJ : ∀ x, J x = J' x) :
    IsConservativeMap F J' :=
  funext hJ ▸ h

/-- The values of a conservative mapping are compact. -/
theorem IsConservativeMap.isCompact [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (h : IsConservativeMap F J) (x : E) : IsCompact (J x) := by
  obtain ⟨U, hU, hB⟩ := h.locallyBounded x
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (hB.subset (subset_biUnion_of_mem (u := J) (mem_of_mem_nhds hU)))
  exact h.isClosed_graph.preimage (Continuous.prodMk_right x)

end Definitions

section FieldDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A **conservative field** `D` for `f : E → ℝ` [BoltePauwels2021, Definitions 1, 2, Lemma 2]
[BoltePauwels2021]: `f` is locally Lipschitz, `D` has nonempty values, a closed graph and is locally
bounded, and along every absolutely continuous curve `γ : [0, 1] → E`, for almost every `t`,
`(f ∘ γ)'(t) = ⟪v, γ'(t)⟫` for every `v ∈ D (γ t)`. -/
structure IsConservativeField (f : E → ℝ) (D : E → Set E) : Prop where
  /-- `f` is locally Lipschitz. -/
  locallyLipschitz : LocallyLipschitz f
  /-- The values are nonempty. -/
  nonempty : ∀ x, (D x).Nonempty
  /-- The graph is closed. -/
  isClosed_graph : IsClosed {p : E × E | p.2 ∈ D p.1}
  /-- `D` is locally bounded. -/
  locallyBounded : ∀ x, ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ y ∈ U, D y)
  /-- The chain rule along absolutely continuous curves. -/
  hasDerivAt_comp : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 →
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → ∀ v ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪v, deriv γ t⟫_ℝ t

/-- `f : E → ℝ` is **path differentiable** if it has a conservative field
[BoltePauwels2021, Definition 3][BoltePauwels2021]. -/
def PathDifferentiable (f : E → ℝ) : Prop :=
  ∃ D, IsConservativeField f D

end FieldDefinitions

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {D : E → Set E}

/-- A conservative field is a conservative mapping through the Riesz map, and conversely. -/
theorem isConservativeField_iff_isConservativeMap :
    IsConservativeField f D ↔ IsConservativeMap f (fun x ↦ toDual ℝ E '' D x) := by
  let h : E × E ≃ₜ E × StrongDual ℝ E :=
    (Homeomorph.refl E).prodCongr (toDual ℝ E).toHomeomorph
  have hg : {p : E × StrongDual ℝ E | p.2 ∈ toDual ℝ E '' D p.1} =
      h.symm ⁻¹' {p : E × E | p.2 ∈ D p.1} := by
    ext p
    change p.2 ∈ toDual ℝ E '' D p.1 ↔ (toDual ℝ E).symm p.2 ∈ D p.1
    constructor
    · rintro ⟨v, hv, he⟩
      rwa [← he, LinearIsometryEquiv.symm_apply_apply]
    · exact fun hp ↦ ⟨_, hp, LinearIsometryEquiv.apply_symm_apply _ _⟩
  have hb : ∀ U : Set E, Bornology.IsBounded (⋃ y ∈ U, toDual ℝ E '' D y) ↔
      Bornology.IsBounded (⋃ y ∈ U, D y) := by
    intro U
    simp only [isBounded_iff_forall_norm_le, mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨C, hC⟩
      exact ⟨C, fun v ⟨y, hy, hv⟩ ↦ by
        simpa using hC (toDual ℝ E v) ⟨y, hy, v, hv, rfl⟩⟩
    · rintro ⟨C, hC⟩
      exact ⟨C, fun _ ⟨y, hy, v, hv, he⟩ ↦ by
        rw [← he, LinearIsometryEquiv.norm_map]
        exact hC v ⟨y, hy, hv⟩⟩
  constructor
  · intro hD
    refine ⟨hD.locallyLipschitz, fun x ↦ (hD.nonempty x).image _, ?_, fun x ↦ ?_, fun γ hγ ↦ ?_⟩
    · rw [hg]
      exact hD.isClosed_graph.preimage h.symm.continuous
    · obtain ⟨U, hU, hB⟩ := hD.locallyBounded x
      exact ⟨U, hU, (hb U).2 hB⟩
    · filter_upwards [hD.hasDerivAt_comp γ hγ] with t ht hmem
      rintro _ ⟨v, hv, rfl⟩
      exact ht hmem v hv
  · intro hJ
    refine ⟨hJ.locallyLipschitz, fun x ↦ (hJ.nonempty x).of_image, ?_, fun x ↦ ?_, fun γ hγ ↦ ?_⟩
    · have hc := hJ.isClosed_graph.preimage h.continuous
      rw [hg] at hc
      simpa only [← preimage_comp, Homeomorph.symm_comp_self, preimage_id] using hc
    · obtain ⟨U, hU, hB⟩ := hJ.locallyBounded x
      exact ⟨U, hU, (hb U).1 hB⟩
    · filter_upwards [hJ.hasDerivAt_comp γ hγ] with t ht hmem v hv
      exact ht hmem _ ⟨v, hv, rfl⟩

end Bridge

/-! ### Conservative mappings are derivatives almost everywhere -/

section AeDerivative

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : E → G} {J : E → Set (E →L[ℝ] G)}

/-- **Rademacher's theorem** for locally Lipschitz maps between finite-dimensional spaces. -/
theorem ae_differentiableAt_of_locallyLipschitz (hF : LocallyLipschitz F) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ F x := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x _ ↦ ?_
  obtain ⟨K, t, ht, hK⟩ := hF x
  refine ⟨{y | ¬DifferentiableAt ℝ F y} ∩ interior t,
    inter_mem_nhdsWithin _ (interior_mem_nhds.2 ht), ?_⟩
  have h := hK.ae_differentiableWithinAt_of_mem (μ := μ)
  rw [ae_iff] at h
  refine measure_mono_null (fun y hy ↦ ?_) h
  obtain ⟨hy1, hy2⟩ := hy
  simp only [mem_ofPred_eq] at hy1 ⊢
  exact fun h' ↦ hy1 ((h' (interior_subset hy2)).differentiableAt
    (mem_interior_iff_mem_nhds.1 hy2))

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a map with closed graph and locally bounded values, the pairs `(x, w)` with
`ε ≤ ‖A v - w‖` for some `A ∈ J x` form a closed set. -/
theorem isClosed_setOf_exists_le_norm_sub
    (hcl : IsClosed {p : E × (E →L[ℝ] G) | p.2 ∈ J p.1})
    (hlb : ∀ x, ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ y ∈ U, J y)) (v : E) (ε : ℝ) :
    IsClosed {p : E × G | ∃ A ∈ J p.1, ε ≤ ‖A v - p.2‖} := by
  let S : Set ((E × G) × (E →L[ℝ] G)) := {q | q.2 ∈ J q.1.1 ∧ ε ≤ ‖q.2 v - q.1.2‖}
  have hS : IsClosed S := by
    have h1 : Continuous fun q : (E × G) × (E →L[ℝ] G) ↦ ‖q.2 v - q.1.2‖ := by fun_prop
    exact (hcl.preimage (f := fun q : (E × G) × (E →L[ℝ] G) ↦ (q.1.1, q.2))
      (by fun_prop)).inter (isClosed_le continuous_const h1)
  have he : Prod.fst '' S = {p : E × G | ∃ A ∈ J p.1, ε ≤ ‖A v - p.2‖} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, hq⟩
    · rintro ⟨A, hA⟩
      exact ⟨(p, A), hA, rfl⟩
  rw [← he]
  refine isClosed_image_fst_of_isBounded hS fun p ↦ ?_
  obtain ⟨U, hU, hB⟩ := hlb p.1
  refine ⟨Prod.fst ⁻¹' U, continuous_fst.continuousAt.preimage_mem_nhds hU, hB.subset ?_⟩
  rintro A ⟨p', hp', hA, -⟩
  exact mem_iUnion₂.2 ⟨p'.1, hp', hA⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [MeasurableSpace E] [BorelSpace E] in
/-- Along every line, a conservative mapping gives the derivative: for every `p` and almost every
`t`, `s ↦ F (p + s • v)` has the derivative `A v` at `t` for every `A ∈ J (p + t • v)`. -/
theorem IsConservativeMap.ae_hasDerivAt_line [FiniteDimensional ℝ E]
    (h : IsConservativeMap F J) (p v : E) :
    ∀ᵐ t : ℝ, ∀ A ∈ J (p + t • v), HasDerivAt (fun s ↦ F (p + s • v)) (A v) t := by
  have hline : ∀ q : E, ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      ∀ A ∈ J (q + s • v), HasDerivAt (fun s ↦ F (q + s • v)) (A v) s := by
    intro q
    have hγ : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ q + s • v) 0 1 :=
      ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
    filter_upwards [h.hasDerivAt_comp _ hγ] with s hs hmem A hA
    have hd : deriv (fun s : ℝ ↦ q + s • v) s = v := by
      simpa using (((hasDerivAt_id s).smul_const v).const_add q).deriv
    have h' := hs hmem A hA
    rw [hd] at h'
    exact h'
  have hk : ∀ k : ℤ, ∀ᵐ t : ℝ, t - k ∈ Icc (0 : ℝ) 1 →
      ∀ A ∈ J (p + t • v), HasDerivAt (fun s ↦ F (p + s • v)) (A v) t := by
    intro k
    have h1 := (measurePreserving_sub_right volume (k : ℝ)).quasiMeasurePreserving.ae
      (hline (p + (k : ℝ) • v))
    filter_upwards [h1] with t ht hmem A hA
    have e : ∀ s : ℝ, p + (k : ℝ) • v + (s - k) • v = p + s • v := fun s ↦ by
      rw [sub_smul]; abel
    have h2 := (ht hmem A (by rwa [e])).comp_sub_const t k
    simpa only [e] using h2
  filter_upwards [ae_all_iff.2 hk] with t ht
  refine ht ⌊t⌋ ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩

/-- **Conservative mappings are derivatives almost everywhere**
[BoltePauwels2021, Theorem 1][BoltePauwels2021]: for almost every `x`, every `A ∈ J x` is the
Fréchet derivative of `F` at `x`. -/
theorem IsConservativeMap.ae_hasFDerivAt (h : IsConservativeMap F J) :
    ∀ᵐ x ∂μ, ∀ A ∈ J x, HasFDerivAt F A x := by
  borelize G
  have hv : ∀ v, ∀ᵐ x ∂μ, DifferentiableAt ℝ F x → ∀ A ∈ J x, A v = fderiv ℝ F x v := by
    intro v
    set M := {x | DifferentiableAt ℝ F x → ∀ A ∈ J x, A v = fderiv ℝ F x v}
    have hM : M = {x | DifferentiableAt ℝ F x}ᶜ ∪ ⋂ n : ℕ,
        (fun x ↦ (x, fderiv ℝ F x v)) ⁻¹'
          {p : E × G | ∃ A ∈ J p.1, 1 / ((n : ℝ) + 1) ≤ ‖A v - p.2‖}ᶜ := by
      ext x
      simp only [M, mem_ofPred_eq, mem_union, mem_compl_iff, mem_iInter, mem_preimage,
        not_exists, not_and, not_le]
      by_cases hx : DifferentiableAt ℝ F x
      · simp only [hx, not_true_eq_false, true_implies, false_or]
        refine ⟨fun H n A hA ↦ ?_, fun H A hA ↦ ?_⟩
        · rw [H A hA, sub_self, norm_zero]
          exact Nat.one_div_pos_of_nat
        · by_contra hne
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 hne))
          exact absurd (H n A hA) (not_lt.2 hn.le)
      · simp [hx]
    have hMm : MeasurableSet M := by
      rw [hM]
      refine (measurableSet_of_differentiableAt ℝ F).compl.union (MeasurableSet.iInter fun n ↦ ?_)
      exact ((isClosed_setOf_exists_le_norm_sub h.isClosed_graph h.locallyBounded v _).measurableSet
        |>.preimage (measurable_id.prodMk (measurable_fderiv_apply_const ℝ F v))).compl
    have hl : ∀ p : E, ∀ᵐ t : ℝ, p + (LinearMap.toSpanSingleton ℝ E v) t ∈ M := by
      intro p
      filter_upwards [h.ae_hasDerivAt_line p v] with t ht hd A hA
      have h1 : HasDerivAt (fun s : ℝ ↦ F (p + s • v)) (fderiv ℝ F (p + t • v) v) t := by
        have hl : HasDerivAt (fun s : ℝ ↦ p + s • v) v t := by
          simpa using ((hasDerivAt_id t).smul_const v).const_add p
        exact hd.hasFDerivAt.comp_hasDerivAt t hl
      exact (ht A hA).unique h1
    exact ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ E v) volume μ hMm hl
  let b := Module.finBasis ℝ E
  have hb := ae_all_iff.2 fun i ↦ hv (b i)
  filter_upwards [hb, ae_differentiableAt_of_locallyLipschitz μ h.locallyLipschitz]
    with x hx hd A hA
  have e : A = fderiv ℝ F x :=
    ContinuousLinearMap.coe_injective (b.ext fun i ↦ hx i hd A hA)
  rw [e]
  exact hd.hasFDerivAt

/-- **A conservative mapping is `{F'}` almost everywhere** [BoltePauwels2021, Theorem 1]
[BoltePauwels2021]. -/
theorem IsConservativeMap.ae_eq_singleton_fderiv (h : IsConservativeMap F J) :
    ∀ᵐ x ∂μ, J x = {fderiv ℝ F x} := by
  filter_upwards [h.ae_hasFDerivAt μ] with x hx
  obtain ⟨A, hA⟩ := h.nonempty x
  refine eq_singleton_iff_unique_mem.2 ⟨(hx A hA).fderiv ▸ hA, fun B hB ↦ (hx B hB).fderiv.symm⟩

end AeDerivative

/-! ### Conservative fields: basic properties and Theorem 1 -/

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}
  {D D' : E → Set E}

/-- A smaller closed-graph field with nonempty values is conservative as well
[BoltePauwels2021, Remark 3 (e)][BoltePauwels2021]. -/
theorem IsConservativeField.mono (h : IsConservativeField f D) (hne : ∀ x, (D' x).Nonempty)
    (hcl : IsClosed {p : E × E | p.2 ∈ D' p.1}) (hsub : ∀ x, D' x ⊆ D x) :
    IsConservativeField f D' where
  locallyLipschitz := h.locallyLipschitz
  nonempty := hne
  isClosed_graph := hcl
  locallyBounded x := by
    obtain ⟨U, hU, hB⟩ := h.locallyBounded x
    exact ⟨U, hU, hB.subset (iUnion₂_mono fun y _ ↦ hsub y)⟩
  hasDerivAt_comp γ hγ := by
    filter_upwards [h.hasDerivAt_comp γ hγ] with t ht hmem v hv
    exact ht hmem v (hsub _ hv)

/-- Conservativity only depends on the values. -/
theorem IsConservativeField.congr (h : IsConservativeField f D) (hD : ∀ x, D x = D' x) :
    IsConservativeField f D' :=
  funext hD ▸ h

/-- The values of a conservative field are compact. -/
theorem IsConservativeField.isCompact [FiniteDimensional ℝ E] (h : IsConservativeField f D)
    (x : E) : IsCompact (D x) := by
  obtain ⟨U, hU, hB⟩ := h.locallyBounded x
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (hB.subset (subset_biUnion_of_mem (u := D) (mem_of_mem_nhds hU)))
  exact h.isClosed_graph.preimage (Continuous.prodMk_right x)

/-- **The integral formula** [BoltePauwels2021, Definition 2, (4)][BoltePauwels2021]: along an
absolutely continuous curve `γ`, `f (γ 1) - f (γ 0) = ∫₀¹ ⟪v t, γ' t⟫ dt` for every selection
`v t ∈ D (γ t)`; no measurability of `v` is needed, since the integrand is the derivative of
`f ∘ γ` almost everywhere. -/
theorem IsConservativeField.sub_eq_integral (h : IsConservativeField f D) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) {v : ℝ → E} (hv : ∀ t, v t ∈ D (γ t)) :
    f (γ 1) - f (γ 0) = ∫ t in (0 : ℝ)..1, ⟪v t, deriv γ t⟫_ℝ := by
  have hfγ := h.locallyLipschitz.comp_absolutelyContinuousOnInterval hγ
  rw [show f (γ 1) - f (γ 0) = (f ∘ γ) 1 - (f ∘ γ) 0 from rfl, ← hfγ.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h.hasDerivAt_comp γ hγ] with t ht hmem
  rw [uIoc_of_le zero_le_one] at hmem
  exact (ht ⟨hmem.1.le, hmem.2⟩ (v t) (hv t)).deriv

/-- **The potential of a conservative field is unique up to a constant**
[BoltePauwels2021, Definition 2][BoltePauwels2021]: if `D` is conservative for `f` and for `g`,
then `f - g` is constant. -/
theorem IsConservativeField.sub_eq_sub {g : E → ℝ} (hf : IsConservativeField f D)
    (hg : IsConservativeField g D) (x y : E) : f y - g y = f x - g x := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ : AbsolutelyContinuousOnInterval γ 0 1 :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hh := (hf.locallyLipschitz.comp_absolutelyContinuousOnInterval hγ).sub
    (hg.locallyLipschitz.comp_absolutelyContinuousOnInterval hγ)
  obtain ⟨C, hC⟩ := hh.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hf.hasDerivAt_comp γ hγ, hg.hasDerivAt_comp γ hγ] with t h1 h2 hmem
    rw [uIcc_of_le zero_le_one] at hmem
    obtain ⟨v, hv⟩ := hf.nonempty (γ t)
    simpa using (h1 hmem v hv).sub (h2 hmem v hv))
  have h0 := hC 0 (by simp)
  have h1 := hC 1 (by simp)
  simp only [Pi.sub_apply, Function.comp_apply, γ, zero_smul, add_zero, one_smul,
    add_sub_cancel] at h0 h1
  rw [h0, h1]

/-- The chain rule of a conservative field holds for the points of the convex hulls of its
values [BoltePauwels2021, Remark 3 (e)][BoltePauwels2021]. -/
theorem IsConservativeField.ae_hasDerivAt_comp_convexHull (h : IsConservativeField f D)
    {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → ∀ v ∈ convexHull ℝ (D (γ t)),
      HasDerivAt (f ∘ γ) ⟪v, deriv γ t⟫_ℝ t := by
  filter_upwards [h.hasDerivAt_comp γ hγ] with t ht hmem v hv
  obtain ⟨w, hw⟩ := h.nonempty (γ t)
  have hc : Convex ℝ {u : E | ⟪u, deriv γ t⟫_ℝ = ⟪w, deriv γ t⟫_ℝ} := by
    have : {u : E | ⟪u, deriv γ t⟫_ℝ = ⟪w, deriv γ t⟫_ℝ} =
        (innerSL ℝ (deriv γ t)) ⁻¹' {⟪w, deriv γ t⟫_ℝ} := by
      ext u
      simp [real_inner_comm]
    rw [this]
    exact (convex_singleton _).linear_preimage (innerSL ℝ (deriv γ t)).toLinearMap
  have hsub : D (γ t) ⊆ {u : E | ⟪u, deriv γ t⟫_ℝ = ⟪w, deriv γ t⟫_ℝ} := fun u hu ↦
    ((ht hmem u hu).unique (ht hmem w hw))
  have hv' : ⟪v, deriv γ t⟫_ℝ = ⟪w, deriv γ t⟫_ℝ := convexHull_min hsub hc hv
  rw [hv']
  exact ht hmem w hw

/-- The negative of a conservative field is conservative for `-f`. -/
theorem IsConservativeField.neg (h : IsConservativeField f D) :
    IsConservativeField (-f) (fun x ↦ -D x) where
  locallyLipschitz := by
    have := (LipschitzWith.id.neg (α := ℝ)).locallyLipschitz.comp h.locallyLipschitz
    exact this
  nonempty x := (h.nonempty x).neg
  isClosed_graph := h.isClosed_graph.preimage (f := fun p : E × E ↦ (p.1, -p.2)) (by fun_prop)
  locallyBounded x := by
    obtain ⟨U, hU, hB⟩ := h.locallyBounded x
    refine ⟨U, hU, hB.neg.subset fun v hv ↦ ?_⟩
    obtain ⟨y, hy, hv⟩ := mem_iUnion₂.1 hv
    exact mem_neg.2 (mem_iUnion₂.2 ⟨y, hy, hv⟩)
  hasDerivAt_comp γ hγ := by
    filter_upwards [h.hasDerivAt_comp γ hγ] with t ht hmem v hv
    have := (ht hmem (-v) hv).neg
    rw [inner_neg_left, neg_neg] at this
    exact this

section AeGradient

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- **Conservative fields are gradients almost everywhere**
[BoltePauwels2021, Theorem 1][BoltePauwels2021]: for almost every `x`, every `v ∈ D x` is the
gradient of `f` at `x`. -/
theorem IsConservativeField.ae_hasGradientAt (h : IsConservativeField f D) :
    ∀ᵐ x ∂μ, ∀ v ∈ D x, HasGradientAt f v x := by
  filter_upwards [(isConservativeField_iff_isConservativeMap.1 h).ae_hasFDerivAt μ] with x hx v hv
  exact hasGradientAt_iff_hasFDerivAt.2 (hx _ ⟨v, hv, rfl⟩)

/-- **A conservative field is `{∇f}` almost everywhere** [BoltePauwels2021, Theorem 1]
[BoltePauwels2021]. -/
theorem IsConservativeField.ae_eq_singleton_gradient (h : IsConservativeField f D) :
    ∀ᵐ x ∂μ, D x = {∇ f x} := by
  filter_upwards [h.ae_hasGradientAt μ] with x hx
  obtain ⟨v, hv⟩ := h.nonempty x
  exact eq_singleton_iff_unique_mem.2 ⟨(hx v hv).gradient ▸ hv,
    fun w hw ↦ (hx w hw).gradient.symm⟩

end AeGradient

end Field

/-! ### Examples -/

section ExamplesMap

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G}

/-- **The derivative of a `C¹` map is a conservative mapping**
[BoltePauwels2021, Remark 3 (b)][BoltePauwels2021]. -/
theorem isConservativeMap_fderiv (hF : ContDiff ℝ 1 F) :
    IsConservativeMap F (fun x ↦ {fderiv ℝ F x}) where
  locallyLipschitz := hF.locallyLipschitz
  nonempty _ := singleton_nonempty _
  isClosed_graph := by
    simp only [mem_singleton_iff]
    exact isClosed_eq continuous_snd ((hF.continuous_fderiv one_ne_zero).comp continuous_fst)
  locallyBounded x := by
    refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩
    rw [← image_eq_iUnion]
    exact ((isCompact_closedBall x 1).image (hF.continuous_fderiv one_ne_zero)).isBounded
  hasDerivAt_comp γ hγ := by
    filter_upwards [AbsolutelyContinuousOnInterval.ae_hasDerivAt hγ] with t ht hmem A hA
    rw [mem_singleton_iff] at hA
    subst hA
    exact ((hF.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t
      (ht (by rwa [uIcc_of_le zero_le_one]))

/-- A continuous linear map is its own conservative mapping. -/
theorem isConservativeMap_continuousLinearMap (L : E →L[ℝ] G) :
    IsConservativeMap L (fun _ ↦ {L}) :=
  (isConservativeMap_fderiv L.contDiff).congr fun x ↦ by rw [L.fderiv]

end ExamplesMap

section ExamplesField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {D : E → Set E}

/-- Along a curve `c` through `x` with velocity `w`, the derivative of `f ∘ c` at `0` is Clarke's
directional derivative `f°(x; w)` if `f` is regular at `x` and Lipschitz near `x`. -/
theorem ClarkeRegularAt.eq_toReal_clarkeDeriv_of_hasDerivAt {x : E} {U : Set E} {K : ℝ≥0}
    (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (hr : ClarkeRegularAt f x) {c : ℝ → E} {w : E}
    {φ' : ℝ} (hc0 : c 0 = x) (hc : HasDerivAt c w 0) (hφ : HasDerivAt (f ∘ c) φ' 0) :
    φ' = (clarkeDeriv f x w).toReal := by
  have hreg := (clarkeRegularAt_iff_hasDerivWithinAt hU hf).1 hr w
  have hd : HasDerivAt (fun s : ℝ ↦ f (x + s • w) - f (c s)) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    have ho := hasDerivAt_iff_isLittleO.1 hc
    have hev : ∀ᶠ s : ℝ in 𝓝 0, x + s • w ∈ U ∧ c s ∈ U := by
      refine Eventually.and ?_ ?_
      · exact ((by fun_prop : Continuous fun s : ℝ ↦ x + s • w).tendsto' 0 x (by simp)) hU
      · exact (hc0 ▸ hc.continuousAt.tendsto) hU
    refine IsBigO.trans_isLittleO (IsBigO.of_bound K (hev.mono fun s hs ↦ ?_)) ho
    simp only [hc0, zero_smul, add_zero, sub_self, smul_zero, sub_zero]
    calc dist (f (x + s • w)) (f (c s)) ≤ K * dist (x + s • w) (c s) :=
          hf.dist_le_mul _ hs.1 _ hs.2
      _ = K * ‖c s - x - s • w‖ := by
          rw [dist_eq_norm, ← norm_neg]
          congr 2
          abel
  have h2 : HasDerivAt (fun s : ℝ ↦ f (x + s • w)) φ' 0 := by
    have := hd.add hφ
    simp only [zero_add] at this
    convert this using 1
    funext s
    simp
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h2.hasDerivWithinAt hreg

/-- Clarke's generalized gradient of a locally Lipschitz function is locally bounded. -/
theorem locallyBounded_clarkeSubdifferential (hf : LocallyLipschitz f) (x : E) :
    ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ y ∈ U, clarkeSubdifferential f y) := by
  obtain ⟨K, U, hU, hK⟩ := hf x
  refine ⟨interior U, interior_mem_nhds.2 hU, isBounded_iff_forall_norm_le.2 ⟨K, ?_⟩⟩
  intro u hu
  obtain ⟨y, hy, hu⟩ := mem_iUnion₂.1 hu
  exact norm_le_of_mem_clarkeSubdifferential (mem_interior_iff_mem_nhds.1 hy) hK hu

variable [FiniteDimensional ℝ E]

/-- **Clarke's generalized gradient of a regular function is a conservative field**
[BoltePauwels2021, Proposition 2 (ii)][BoltePauwels2021]: for `f` locally Lipschitz and Clarke
regular at every point, `∂_C f` is conservative for `f`. -/
theorem isConservativeField_clarkeSubdifferential_of_clarkeRegularAt (hf : LocallyLipschitz f)
    (hr : ∀ x, ClarkeRegularAt f x) : IsConservativeField f (clarkeSubdifferential f) where
  locallyLipschitz := hf
  nonempty x := by
    obtain ⟨K, U, hU, hK⟩ := hf x
    exact nonempty_clarkeSubdifferential hU hK
  isClosed_graph := isClosed_graph_clarkeSubdifferential f
  locallyBounded := locallyBounded_clarkeSubdifferential hf
  hasDerivAt_comp γ hγ := by
    filter_upwards [AbsolutelyContinuousOnInterval.ae_hasDerivAt hγ,
      (hf.comp_absolutelyContinuousOnInterval hγ).ae_differentiableAt] with t h1 h2 hmem u hu
    rw [← uIcc_of_le zero_le_one] at hmem
    set x := γ t
    set w := deriv γ t
    set φ' := deriv (f ∘ γ) t
    have hφ : HasDerivAt (f ∘ γ) φ' t := (h2 hmem).hasDerivAt
    obtain ⟨K, U, hU, hK⟩ := hf x
    have hp : φ' = (clarkeDeriv f x w).toReal := by
      refine (hr x).eq_toReal_clarkeDeriv_of_hasDerivAt hU hK (c := fun s ↦ γ (t + s))
        (by simp [x]) ?_ ?_
      · exact HasDerivAt.comp_const_add t 0 (by simpa using h1 hmem)
      · exact HasDerivAt.comp_const_add t 0 (f := f ∘ γ) (by simpa using hφ)
    have hn : -φ' = (clarkeDeriv f x (-w)).toReal := by
      have hneg : HasDerivAt (fun s : ℝ ↦ t - s) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub t
      refine (hr x).eq_toReal_clarkeDeriv_of_hasDerivAt hU hK (c := fun s ↦ γ (t - s))
        (by simp [x]) ?_ ?_
      · have h1' : HasDerivAt γ w ((fun s : ℝ ↦ t - s) 0) := by simpa using h1 hmem
        simpa [Function.comp_def] using h1'.scomp (0 : ℝ) hneg
      · have hφ' : HasDerivAt (f ∘ γ) φ' ((fun s : ℝ ↦ t - s) 0) := by simpa using hφ
        simpa [Function.comp_def] using hφ'.comp (0 : ℝ) hneg
    have hle : ∀ v, ⟪v, u⟫_ℝ ≤ (clarkeDeriv f x v).toReal := fun v ↦ by
      have := hu v
      rwa [← coe_toReal_clarkeDeriv hU hK v, EReal.coe_le_coe_iff] at this
    have e : φ' = ⟪u, w⟫_ℝ := by
      have h3 := hle w
      have h4 := hle (-w)
      rw [inner_neg_left, ← hn] at h4
      rw [← hp] at h3
      rw [real_inner_comm]
      linarith
    rw [← e]
    exact hφ

/-- **The subdifferential of a convex function is a conservative field**
[BoltePauwels2021, Proposition 2 (i)][BoltePauwels2021]. -/
theorem isConservativeField_subdifferential_of_convexOn (hf : ConvexOn ℝ univ f) :
    IsConservativeField f (fun x ↦ subdifferential (fun y ↦ (f y : EReal)) x) :=
  (isConservativeField_clarkeSubdifferential_of_clarkeRegularAt
    (locallyLipschitzOn_univ.1 (hf.locallyLipschitzOn isOpen_univ))
    (clarkeRegularAt_of_convexOn_of_finiteDimensional hf)).congr
    (clarkeSubdifferential_eq_subdifferential_coe_of_finiteDimensional hf)

/-- **The gradient of a `C¹` function is a conservative field**
[BoltePauwels2021, Remark 3 (b)][BoltePauwels2021]. -/
theorem isConservativeField_gradient (hf : ContDiff ℝ 1 f) :
    IsConservativeField f (fun x ↦ {∇ f x}) :=
  (isConservativeField_clarkeSubdifferential_of_clarkeRegularAt hf.locallyLipschitz
    fun _ ↦ clarkeRegularAt_of_contDiffAt hf.contDiffAt).congr
    fun _ ↦ clarkeSubdifferential_eq_singleton_of_contDiffAt hf.contDiffAt

/-- **Fields that are gradients outside a countable set**: if `f` is locally Lipschitz, `D` has
nonempty values, a closed graph and is locally bounded, and every `v ∈ D x` is the gradient of `f`
at `x` outside a countable set `K`, then `D` is conservative for `f`, whatever its values on `K`.
Along a curve, almost every time at which the curve sits at a point of `K` has velocity `0`
(`ConvexAnalysis.ae_eq_zero_of_hasFDerivAt_of_mem`). -/
theorem isConservativeField_of_countable (hf : LocallyLipschitz f) {K : Set E} (hK : K.Countable)
    (hne : ∀ x, (D x).Nonempty) (hcl : IsClosed {p : E × E | p.2 ∈ D p.1})
    (hlb : ∀ x, ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ y ∈ U, D y))
    (hD : ∀ x ∉ K, ∀ v ∈ D x, HasGradientAt f v x) : IsConservativeField f D where
  locallyLipschitz := hf
  nonempty := hne
  isClosed_graph := hcl
  locallyBounded := hlb
  hasDerivAt_comp γ hγ := by
    filter_upwards [AbsolutelyContinuousOnInterval.ae_hasDerivAt hγ,
      (hf.comp_absolutelyContinuousOnInterval hγ).ae_differentiableAt,
      ae_eq_zero_of_hasFDerivAt_of_mem volume (g := γ) hK,
      ae_eq_zero_of_hasFDerivAt_of_mem volume (g := f ∘ γ) (hK.image f)]
      with t h1 h2 h3 h4 hmem v hv
    rw [← uIcc_of_le zero_le_one] at hmem
    by_cases hx : γ t ∈ K
    · have hw : deriv γ t = 0 := by
        have := congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) (h3 hx _ (h1 hmem).hasFDerivAt)
        simpa using this
      have hφ : deriv (f ∘ γ) t = 0 := by
        have := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
          (h4 (mem_image_of_mem f hx) _ (h2 hmem).hasDerivAt.hasFDerivAt)
        simpa using this
      rw [hw, inner_zero_right, ← hφ]
      exact (h2 hmem).hasDerivAt
    · exact (hasGradientAt_iff_hasFDerivAt.1 (hD _ hx v hv)).comp_hasDerivAt t (h1 hmem)

end ExamplesField

/-! ### ReLU -/

section Relu

/-- **A conservative field of ReLU** `t ↦ max t 0` with a value `s` at the kink: `{0}` for `t < 0`,
`{1}` for `t > 0`, and at `0` the interval `[min s 0, max s 1]`, the convex hull of `0`, `1` and
`s`. A closed graph forces `0` and `1` into the value at the kink; the field is conservative for
every `s` (`ConvexAnalysis.isConservativeField_relu`), and contains the choice `reluDeriv s` of
backpropagation (`ConvexAnalysis.reluDeriv_mem_reluField`). -/
noncomputable def reluField (s t : ℝ) : Set ℝ :=
  if t < 0 then {0} else if 0 < t then {1} else Icc (min s 0) (max s 1)

/-- The value of the ReLU field at the kink. -/
theorem reluField_zero (s : ℝ) : reluField s 0 = Icc (min s 0) (max s 1) := by
  simp [reluField]

/-- All values of the ReLU field lie in `[min s 0, max s 1]`. -/
theorem reluField_subset_Icc (s t : ℝ) : reluField s t ⊆ Icc (min s 0) (max s 1) := by
  unfold reluField
  split_ifs
  · exact singleton_subset_iff.2 ⟨min_le_right _ _, (zero_le_one.trans (le_max_right _ _))⟩
  · exact singleton_subset_iff.2 ⟨(min_le_right _ _).trans zero_le_one, le_max_right _ _⟩
  · exact Subset.rfl

/-- Backpropagation's choice `reluDeriv s` lies in the ReLU field. -/
theorem reluDeriv_mem_reluField (s t : ℝ) : reluDeriv s t ∈ reluField s t := by
  unfold reluField reluDeriv
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht, ht.ne, ht.not_gt]
  · simp
  · simp [ht, ht.ne', ht.not_gt]

/-- **The ReLU field is conservative** for ReLU, for every value `s` at the kink. -/
theorem isConservativeField_relu (s : ℝ) :
    IsConservativeField (fun t : ℝ ↦ max t 0) (reluField s) := by
  refine isConservativeField_of_countable lipschitzWith_relu.locallyLipschitz
    (countable_singleton (0 : ℝ)) (fun t ↦ ⟨_, reluDeriv_mem_reluField s t⟩) ?_ ?_ ?_
  · have e : {p : ℝ × ℝ | p.2 ∈ reluField s p.1} =
        ({p | p.1 ≤ 0 ∧ p.2 = 0} ∪ {p | 0 ≤ p.1 ∧ p.2 = 1}) ∪
          {p | p.1 = 0 ∧ p.2 ∈ Icc (min s 0) (max s 1)} := by
      ext ⟨t, v⟩
      simp only [mem_ofPred_eq, mem_union, reluField]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · simp [ht, ht.le, ht.ne, not_le.2 ht]
      · simp only [lt_irrefl, ite_false, le_refl, true_and]
        constructor
        · exact fun h ↦ Or.inr h
        · rintro ((rfl | rfl) | h)
          · exact ⟨min_le_right _ _, zero_le_one.trans (le_max_right _ _)⟩
          · exact ⟨(min_le_right _ _).trans zero_le_one, le_max_right _ _⟩
          · exact h
      · simp [ht, ht.le, ht.ne', not_le.2 ht, ht.not_gt]
    rw [e]
    refine ((((isClosed_le continuous_fst continuous_const).inter
      (isClosed_eq continuous_snd continuous_const))).union
      ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq continuous_snd continuous_const))).union
      ((isClosed_eq continuous_fst continuous_const).inter (isClosed_Icc.preimage continuous_snd))
  · exact fun _ ↦ ⟨univ, univ_mem, isBounded_Icc (min s 0) (max s 1) |>.subset
      (iUnion₂_subset fun t _ ↦ reluField_subset_Icc s t)⟩
  · intro t ht v hv
    have ht' : t ≠ 0 := ht
    have hv' : v = reluDeriv s t := by
      unfold reluField at hv
      unfold reluDeriv
      rcases ht'.lt_or_gt with h | h
      · simpa [h, ht', h.not_gt] using hv
      · simpa [h, ht', h.not_gt] using hv
    rw [hv']
    exact (hasDerivAt_relu ht').hasGradientAt'

end Relu

/-! ### Calculus: sums and the chain rule -/

section Calculus

variable {E G G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']

/-- **The product of conservative mappings is conservative** (the chain rule)
[BoltePauwels2021, Lemma 5][BoltePauwels2021]: if `J₁` is conservative for `F₁` and `J₂` for
`F₂`, then the products `B ∘ A`, `A ∈ J₁ x`, `B ∈ J₂ (F₁ x)`, form a conservative mapping for
`F₂ ∘ F₁`. -/
theorem IsConservativeMap.comp {F₁ : E → G} {F₂ : G → G'} {J₁ : E → Set (E →L[ℝ] G)}
    {J₂ : G → Set (G →L[ℝ] G')} (h₂ : IsConservativeMap F₂ J₂) (h₁ : IsConservativeMap F₁ J₁) :
    IsConservativeMap (F₂ ∘ F₁) (fun x ↦ image2 (fun B A ↦ B.comp A) (J₂ (F₁ x)) (J₁ x)) where
  locallyLipschitz := h₂.locallyLipschitz.comp h₁.locallyLipschitz
  nonempty x := (h₂.nonempty _).image2 (h₁.nonempty x)
  isClosed_graph := by
    have hc := h₁.locallyLipschitz.continuous
    let S : Set ((E × (E →L[ℝ] G')) × ((G →L[ℝ] G') × (E →L[ℝ] G))) :=
      {q | q.2.2 ∈ J₁ q.1.1 ∧ q.2.1 ∈ J₂ (F₁ q.1.1) ∧ q.1.2 = q.2.1.comp q.2.2}
    have hS : IsClosed S := by
      refine (h₁.isClosed_graph.preimage (f := fun q : (E × (E →L[ℝ] G')) ×
        ((G →L[ℝ] G') × (E →L[ℝ] G)) ↦ (q.1.1, q.2.2)) (by fun_prop)).inter
        ((h₂.isClosed_graph.preimage (f := fun q : (E × (E →L[ℝ] G')) ×
        ((G →L[ℝ] G') × (E →L[ℝ] G)) ↦ (F₁ q.1.1, q.2.1)) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) ?_))
      exact (continuous_snd.fst).clm_comp (continuous_snd.snd)
    have he : Prod.fst '' S =
        {p : E × (E →L[ℝ] G') | p.2 ∈ image2 (fun B A ↦ B.comp A) (J₂ (F₁ p.1)) (J₁ p.1)} := by
      ext ⟨x, C⟩
      constructor
      · rintro ⟨⟨⟨x', C'⟩, B, A⟩, ⟨hA, hB, hC⟩, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨B, hB, A, hA, hC.symm⟩
      · rintro ⟨B, hB, A, hA, rfl⟩
        exact ⟨((x, B.comp A), B, A), ⟨hA, hB, rfl⟩, rfl⟩
    rw [← he]
    refine isClosed_image_fst_of_isBounded hS fun p ↦ ?_
    obtain ⟨U₁, hU₁, hB₁⟩ := h₁.locallyBounded p.1
    obtain ⟨U₂, hU₂, hB₂⟩ := h₂.locallyBounded (F₁ p.1)
    refine ⟨Prod.fst ⁻¹' (U₁ ∩ F₁ ⁻¹' U₂), continuous_fst.continuousAt.preimage_mem_nhds
      (inter_mem hU₁ (hc.continuousAt.preimage_mem_nhds hU₂)), (hB₂.prod hB₁).subset ?_⟩
    rintro ⟨B, A⟩ ⟨q, ⟨hq1, hq2⟩, hA, hB, -⟩
    exact ⟨mem_iUnion₂.2 ⟨_, hq2, hB⟩, mem_iUnion₂.2 ⟨_, hq1, hA⟩⟩
  locallyBounded x := by
    obtain ⟨U₁, hU₁, hB₁⟩ := h₁.locallyBounded x
    obtain ⟨U₂, hU₂, hB₂⟩ := h₂.locallyBounded (F₁ x)
    obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.1 hB₁
    obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.1 hB₂
    refine ⟨U₁ ∩ F₁ ⁻¹' U₂, inter_mem hU₁
      (h₁.locallyLipschitz.continuous.continuousAt.preimage_mem_nhds hU₂),
      isBounded_iff_forall_norm_le.2 ⟨C₂ * C₁, ?_⟩⟩
    intro C hC
    obtain ⟨y, ⟨hy1, hy2⟩, B, hB, A, hA, rfl⟩ := mem_iUnion₂.1 hC
    have hA' := hC₁ A (mem_iUnion₂.2 ⟨y, hy1, hA⟩)
    have hB' := hC₂ B (mem_iUnion₂.2 ⟨_, hy2, hB⟩)
    calc ‖B.comp A‖ ≤ ‖B‖ * ‖A‖ := B.opNorm_comp_le A
      _ ≤ C₂ * C₁ := mul_le_mul hB' hA' (norm_nonneg _) ((norm_nonneg _).trans hB')
  hasDerivAt_comp γ hγ := by
    have hγ₁ := h₁.locallyLipschitz.comp_absolutelyContinuousOnInterval hγ
    filter_upwards [h₁.hasDerivAt_comp γ hγ, h₂.hasDerivAt_comp _ hγ₁] with t ht₁ ht₂ hmem C hC
    obtain ⟨B, hB, A, hA, rfl⟩ := hC
    have e := (ht₁ hmem A hA).deriv
    have h := ht₂ hmem B hB
    rw [e] at h
    exact h

/-- **The sum of conservative mappings is conservative** [BoltePauwels2021, Corollary 4]
[BoltePauwels2021]. -/
theorem IsConservativeMap.add {F₁ F₂ : E → G} {J₁ J₂ : E → Set (E →L[ℝ] G)}
    (h₁ : IsConservativeMap F₁ J₁) (h₂ : IsConservativeMap F₂ J₂) :
    IsConservativeMap (F₁ + F₂) (fun x ↦ J₁ x + J₂ x) where
  locallyLipschitz := h₁.locallyLipschitz.add h₂.locallyLipschitz
  nonempty x := (h₁.nonempty x).add (h₂.nonempty x)
  isClosed_graph := by
    let S : Set ((E × (E →L[ℝ] G)) × ((E →L[ℝ] G) × (E →L[ℝ] G))) :=
      {q | q.2.1 ∈ J₁ q.1.1 ∧ q.2.2 ∈ J₂ q.1.1 ∧ q.1.2 = q.2.1 + q.2.2}
    have hS : IsClosed S :=
      (h₁.isClosed_graph.preimage (f := fun q : (E × (E →L[ℝ] G)) ×
        ((E →L[ℝ] G) × (E →L[ℝ] G)) ↦ (q.1.1, q.2.1)) (by fun_prop)).inter
        ((h₂.isClosed_graph.preimage (f := fun q : (E × (E →L[ℝ] G)) ×
        ((E →L[ℝ] G) × (E →L[ℝ] G)) ↦ (q.1.1, q.2.2)) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop)))
    have he : Prod.fst '' S = {p : E × (E →L[ℝ] G) | p.2 ∈ J₁ p.1 + J₂ p.1} := by
      ext ⟨x, C⟩
      constructor
      · rintro ⟨⟨⟨x', C'⟩, A, B⟩, ⟨hA, hB, hC⟩, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨A, hA, B, hB, hC.symm⟩
      · rintro ⟨A, hA, B, hB, rfl⟩
        exact ⟨((x, A + B), A, B), ⟨hA, hB, rfl⟩, rfl⟩
    rw [← he]
    refine isClosed_image_fst_of_isBounded hS fun p ↦ ?_
    obtain ⟨U₁, hU₁, hB₁⟩ := h₁.locallyBounded p.1
    obtain ⟨U₂, hU₂, hB₂⟩ := h₂.locallyBounded p.1
    refine ⟨Prod.fst ⁻¹' (U₁ ∩ U₂), continuous_fst.continuousAt.preimage_mem_nhds
      (inter_mem hU₁ hU₂), (hB₁.prod hB₂).subset ?_⟩
    rintro ⟨A, B⟩ ⟨q, ⟨hq1, hq2⟩, hA, hB, -⟩
    exact ⟨mem_iUnion₂.2 ⟨_, hq1, hA⟩, mem_iUnion₂.2 ⟨_, hq2, hB⟩⟩
  locallyBounded x := by
    obtain ⟨U₁, hU₁, hB₁⟩ := h₁.locallyBounded x
    obtain ⟨U₂, hU₂, hB₂⟩ := h₂.locallyBounded x
    refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, (hB₁.add hB₂).subset ?_⟩
    intro C hC
    obtain ⟨y, ⟨hy1, hy2⟩, A, hA, B, hB, rfl⟩ := mem_iUnion₂.1 hC
    exact ⟨A, mem_iUnion₂.2 ⟨y, hy1, hA⟩, B, mem_iUnion₂.2 ⟨y, hy2, hB⟩, rfl⟩
  hasDerivAt_comp γ hγ := by
    filter_upwards [h₁.hasDerivAt_comp γ hγ, h₂.hasDerivAt_comp γ hγ] with t ht₁ ht₂ hmem C hC
    obtain ⟨A, hA, B, hB, rfl⟩ := hC
    exact (ht₁ hmem A hA).add (ht₂ hmem B hB)

/-- **Conservative mappings of pairs**: if `J₁` is conservative for `F₁` and `J₂` for `F₂`, then
the maps `A.prod B`, `A ∈ J₁ x`, `B ∈ J₂ x`, form a conservative mapping for
`x ↦ (F₁ x, F₂ x)`. -/
theorem IsConservativeMap.prodMk {F₁ : E → G} {F₂ : E → G'} {J₁ : E → Set (E →L[ℝ] G)}
    {J₂ : E → Set (E →L[ℝ] G')} (h₁ : IsConservativeMap F₁ J₁) (h₂ : IsConservativeMap F₂ J₂) :
    IsConservativeMap (fun x ↦ (F₁ x, F₂ x))
      (fun x ↦ image2 ContinuousLinearMap.prod (J₁ x) (J₂ x)) where
  locallyLipschitz := h₁.locallyLipschitz.prodMk h₂.locallyLipschitz
  nonempty x := (h₁.nonempty x).image2 (h₂.nonempty x)
  isClosed_graph := by
    have hc : Continuous fun q : (E →L[ℝ] G) × (E →L[ℝ] G') ↦ q.1.prod q.2 :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous
    let S : Set ((E × (E →L[ℝ] G × G')) × ((E →L[ℝ] G) × (E →L[ℝ] G'))) :=
      {q | q.2.1 ∈ J₁ q.1.1 ∧ q.2.2 ∈ J₂ q.1.1 ∧ q.1.2 = q.2.1.prod q.2.2}
    have hS : IsClosed S :=
      (h₁.isClosed_graph.preimage (f := fun q : (E × (E →L[ℝ] G × G')) ×
        ((E →L[ℝ] G) × (E →L[ℝ] G')) ↦ (q.1.1, q.2.1)) (by fun_prop)).inter
        ((h₂.isClosed_graph.preimage (f := fun q : (E × (E →L[ℝ] G × G')) ×
        ((E →L[ℝ] G) × (E →L[ℝ] G')) ↦ (q.1.1, q.2.2)) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (hc.comp continuous_snd)))
    have he : Prod.fst '' S =
        {p : E × (E →L[ℝ] G × G') | p.2 ∈ image2 ContinuousLinearMap.prod (J₁ p.1) (J₂ p.1)} := by
      ext ⟨x, C⟩
      constructor
      · rintro ⟨⟨⟨x', C'⟩, A, B⟩, ⟨hA, hB, hC⟩, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨A, hA, B, hB, hC.symm⟩
      · rintro ⟨A, hA, B, hB, rfl⟩
        exact ⟨((x, A.prod B), A, B), ⟨hA, hB, rfl⟩, rfl⟩
    rw [← he]
    refine isClosed_image_fst_of_isBounded hS fun p ↦ ?_
    obtain ⟨U₁, hU₁, hB₁⟩ := h₁.locallyBounded p.1
    obtain ⟨U₂, hU₂, hB₂⟩ := h₂.locallyBounded p.1
    refine ⟨Prod.fst ⁻¹' (U₁ ∩ U₂), continuous_fst.continuousAt.preimage_mem_nhds
      (inter_mem hU₁ hU₂), (hB₁.prod hB₂).subset ?_⟩
    rintro ⟨A, B⟩ ⟨q, ⟨hq1, hq2⟩, hA, hB, -⟩
    exact ⟨mem_iUnion₂.2 ⟨_, hq1, hA⟩, mem_iUnion₂.2 ⟨_, hq2, hB⟩⟩
  locallyBounded x := by
    obtain ⟨U₁, hU₁, hB₁⟩ := h₁.locallyBounded x
    obtain ⟨U₂, hU₂, hB₂⟩ := h₂.locallyBounded x
    obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.1 hB₁
    obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.1 hB₂
    refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, isBounded_iff_forall_norm_le.2 ⟨max C₁ C₂, ?_⟩⟩
    intro C hC
    obtain ⟨y, ⟨hy1, hy2⟩, A, hA, B, hB, rfl⟩ := mem_iUnion₂.1 hC
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le_max (hC₁ A (mem_iUnion₂.2 ⟨y, hy1, hA⟩)) (hC₂ B (mem_iUnion₂.2 ⟨y, hy2, hB⟩))
  hasDerivAt_comp γ hγ := by
    filter_upwards [h₁.hasDerivAt_comp γ hγ, h₂.hasDerivAt_comp γ hγ] with t ht₁ ht₂ hmem C hC
    obtain ⟨A, hA, B, hB, rfl⟩ := hC
    exact (ht₁ hmem A hA).prodMk (ht₂ hmem B hB)

end Calculus

/-! ### The convex hull of a conservative field -/

section ConvexHull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {D : E → Set E}

/-- **Carathéodory's theorem with a fixed number of points**: a point of the convex hull of a
nonempty set `s` in a space of dimension `n` is a convex combination of `n + 1` points of `s`. -/
theorem mem_convexHull_iff_exists_fin {s : Set E} (hs : s.Nonempty) {u : E} :
    u ∈ convexHull ℝ s ↔ ∃ c : Fin (Module.finrank ℝ E + 1) → ℝ, (∀ i, 0 ≤ c i) ∧
      ∑ i, c i = 1 ∧ ∃ w : Fin (Module.finrank ℝ E + 1) → E, (∀ i, w i ∈ s) ∧
        ∑ i, c i • w i = u := by
  classical
  constructor
  · intro hu
    obtain ⟨ι, _, z, wt, hz, hai, hpos, hsum, hu'⟩ := eq_pos_convex_span_of_mem_convexHull hu
    obtain ⟨e⟩ : Nonempty (ι ↪ Fin (Module.finrank ℝ E + 1)) :=
      Function.Embedding.nonempty_of_card_le (by
        have h1 := hai.card_le_finrank_succ
        have h2 := Submodule.finrank_le (vectorSpan ℝ (range z))
        simp only [Fintype.card_fin]
        omega)
    obtain ⟨s₀, hs₀⟩ := hs
    refine ⟨Function.extend e wt 0, fun j ↦ ?_, ?_, Function.extend e z fun _ ↦ s₀,
      fun j ↦ ?_, ?_⟩
    · by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [e.injective.extend_apply]
        exact (hpos i).le
      · rw [Function.extend_apply' _ _ _ hj]
        exact le_rfl
    · rw [← hsum]
      refine (Fintype.sum_of_injective e e.injective wt _ (fun j hj ↦ ?_) fun i ↦ ?_).symm
      · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
        rfl
      · rw [e.injective.extend_apply]
    · by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [e.injective.extend_apply]
        exact hz ⟨i, rfl⟩
      · rw [Function.extend_apply' _ _ _ hj]
        exact hs₀
    · rw [← hu']
      refine (Fintype.sum_of_injective e e.injective (fun i ↦ wt i • z i) _ (fun j hj ↦ ?_)
        fun i ↦ ?_).symm
      · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
        simp
      · simp only [e.injective.extend_apply]
  · rintro ⟨c, hc0, hc1, w, hw, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ ↦ hc0 i) hc1
      fun i _ ↦ subset_convexHull ℝ s (hw i)

/-- **The convex hull of a conservative field is conservative**
[BoltePauwels2021, Remark 3 (e)][BoltePauwels2021]. -/
theorem IsConservativeField.isConservativeField_convexHull (h : IsConservativeField f D) :
    IsConservativeField f (fun x ↦ _root_.convexHull ℝ (D x)) where
  locallyLipschitz := h.locallyLipschitz
  nonempty x := (h.nonempty x).convexHull
  isClosed_graph := by
    set N := Module.finrank ℝ E + 1
    let S : Set ((E × E) × ((Fin N → ℝ) × (Fin N → E))) :=
      {q | (∀ i, 0 ≤ q.2.1 i) ∧ ∑ i, q.2.1 i = 1 ∧ (∀ i, q.2.2 i ∈ D q.1.1) ∧
        q.1.2 = ∑ i, q.2.1 i • q.2.2 i}
    have hS : IsClosed S := by
      simp only [S, ofPred_and, ofPred_forall]
      refine (isClosed_iInter fun i ↦ isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_iInter fun i ↦ h.isClosed_graph.preimage (f := fun q : (E × E) ×
          ((Fin N → ℝ) × (Fin N → E)) ↦ (q.1.1, q.2.2 i)) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))))
    have he : Prod.fst '' S = {p : E × E | p.2 ∈ _root_.convexHull ℝ (D p.1)} := by
      ext ⟨x, u⟩
      show (x, u) ∈ Prod.fst '' S ↔ u ∈ _root_.convexHull ℝ (D x)
      rw [mem_convexHull_iff_exists_fin (h.nonempty x)]
      constructor
      · rintro ⟨⟨⟨x', u'⟩, c, w⟩, ⟨hc0, hc1, hw, hu⟩, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨c, hc0, hc1, w, hw, hu.symm⟩
      · rintro ⟨c, hc0, hc1, w, hw, rfl⟩
        exact ⟨((x, _), c, w), ⟨hc0, hc1, hw, rfl⟩, rfl⟩
    rw [← he]
    refine isClosed_image_fst_of_isBounded hS fun p ↦ ?_
    obtain ⟨U, hU, hB⟩ := h.locallyBounded p.1
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hB
    refine ⟨Prod.fst ⁻¹' U, continuous_fst.continuousAt.preimage_mem_nhds hU,
      ((isBounded_closedBall (x := (0 : Fin N → ℝ)) (r := 1)).prod
        (isBounded_closedBall (x := (0 : Fin N → E)) (r := |C|))).subset ?_⟩
    rintro ⟨c, w⟩ ⟨q, hq, hc0, hc1, hw, -⟩
    refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_),
      mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i ↦ ?_)⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (hc0 i), ← hc1]
      exact Finset.single_le_sum (fun j _ ↦ hc0 j) (Finset.mem_univ i)
    · exact (hC (w i) (mem_iUnion₂.2 ⟨_, hq, hw i⟩)).trans (le_abs_self C)
  locallyBounded x := by
    obtain ⟨U, hU, hB⟩ := h.locallyBounded x
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hB
    refine ⟨U, hU, isBounded_iff_forall_norm_le.2 ⟨C, fun v hv ↦ ?_⟩⟩
    obtain ⟨y, hy, hv⟩ := mem_iUnion₂.1 hv
    have hsub : D y ⊆ closedBall 0 C := fun w hw ↦
      mem_closedBall_zero_iff.2 (hC w (mem_iUnion₂.2 ⟨y, hy, hw⟩))
    exact mem_closedBall_zero_iff.1 ((convexHull_min hsub (convex_closedBall 0 C)) hv)
  hasDerivAt_comp γ hγ := h.ae_hasDerivAt_comp_convexHull hγ

end ConvexHull

/-! ### Calculus of conservative fields -/

section FieldCalculus

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- **The sum of conservative fields is conservative** for the sum
[BoltePauwels2021, Corollary 4][BoltePauwels2021]. -/
theorem IsConservativeField.add {f g : E → ℝ} {D₁ D₂ : E → Set E}
    (hf : IsConservativeField f D₁) (hg : IsConservativeField g D₂) :
    IsConservativeField (f + g) (fun x ↦ D₁ x + D₂ x) := by
  rw [isConservativeField_iff_isConservativeMap] at hf hg ⊢
  exact (hf.add hg).congr fun x ↦ (image_add (toDual ℝ E)).symm

/-- **The outer sum rule** [BoltePauwels2021, Corollary 4][BoltePauwels2021]: the sum of
conservative fields of finitely many functions is a conservative field of their sum. -/
theorem IsConservativeField.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {D : ι → E → Set E}
    (h : ∀ i ∈ s, IsConservativeField (f i) (D i)) :
    IsConservativeField (fun x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑ i ∈ s, D i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := isConservativeField_gradient (f := fun _ : E ↦ (0 : ℝ)) contDiff_const
    refine h0.congr fun x ↦ ?_
    simp only [Finset.sum_empty]
    rw [show (fun _ : E ↦ (0 : ℝ)) = Function.const E 0 from rfl, gradient_const]
    rfl
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    have e : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      funext x
      simp [Finset.sum_insert ha]
    rw [e]
    exact h1.congr fun x ↦ by simp [Finset.sum_insert ha]

/-- **The outer chain rule** [BoltePauwels2021, Lemma 6][BoltePauwels2021]: if `J` is a
conservative mapping for `N : E → G` and `Dℓ` a conservative field for `ℓ : G → ℝ`, then the
vectors `A† g`, `A ∈ J x`, `g ∈ Dℓ (N x)`, form a conservative field for `ℓ ∘ N`. Reverse mode
automatic differentiation computes such vector–Jacobian products. -/
theorem IsConservativeMap.isConservativeField_comp {N : E → G} {J : E → Set (E →L[ℝ] G)}
    (hN : IsConservativeMap N J) {ℓ : G → ℝ} {Dℓ : G → Set G} (hℓ : IsConservativeField ℓ Dℓ) :
    IsConservativeField (ℓ ∘ N)
      (fun x ↦ image2 (fun g A ↦ ContinuousLinearMap.adjoint A g) (Dℓ (N x)) (J x)) := by
  rw [isConservativeField_iff_isConservativeMap] at hℓ ⊢
  refine (hℓ.comp hN).congr fun x ↦ ?_
  rw [image_image2, image2_image_left]
  congr 1
  funext g A
  have e : ContinuousLinearMap.adjoint A g = (toDual ℝ E).symm ((toDual ℝ G g).comp A) := by
    rw [toDual_symm_comp, LinearIsometryEquiv.symm_apply_apply]
  rw [e, LinearIsometryEquiv.apply_symm_apply]

end FieldCalculus

/-! ### Clarke's generalized gradient and path differentiability -/

section ClarkeField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {D : E → Set E}

/-- **Clarke's generalized gradient lies in the convex hull of every conservative field**
[BoltePauwels2021, Corollary 1][BoltePauwels2021]: `∂_C f x ⊆ conv (D x)`. The proof combines
`ConvexAnalysis.IsConservativeField.ae_hasGradientAt` with Clarke's gradient formula
[Clarke, Theorem 2.5.1][Clarke] and the closed graph of `D`. -/
theorem IsConservativeField.clarkeSubdifferential_subset_convexHull
    (h : IsConservativeField f D) (x : E) :
    clarkeSubdifferential f x ⊆ convexHull ℝ (D x) := by
  borelize E
  obtain ⟨K, U, hU, hK⟩ := h.locallyLipschitz x
  have hae := h.ae_hasGradientAt (Measure.addHaar : Measure E)
  set S := {y | ¬∀ v ∈ D y, HasGradientAt f v y}
  have hS : (Measure.addHaar : Measure E) S = 0 := ae_iff.1 hae
  have hgrad : ∀ y ∉ S, HasGradientAt f (∇ f y) y ∧ ∇ f y ∈ D y := by
    intro y hy
    have hy' : ∀ v ∈ D y, HasGradientAt f v y := not_not.1 hy
    obtain ⟨v, hv⟩ := h.nonempty y
    have e := (hy' v hv).gradient
    rw [e]
    exact ⟨hy' v hv, hv⟩
  rw [clarkeSubdifferential_eq_convexHull_limits_of_hasGradientAt hU hK hS
    fun y hy ↦ (hgrad y hy).1]
  refine convexHull_mono ?_
  rintro u ⟨xs, hxs, hS', hlim⟩
  exact h.isClosed_graph.mem_of_tendsto (hxs.prodMk_nhds hlim)
    (Eventually.of_forall fun k ↦ (hgrad _ (hS' k)).2)

/-- **Clarke's generalized gradient is a conservative field** for every function that has one
[BoltePauwels2021, Corollary 1][BoltePauwels2021]: it is then the smallest convex-valued
conservative field (`ConvexAnalysis.IsConservativeField.clarkeSubdifferential_subset_convexHull`).
-/
theorem IsConservativeField.isConservativeField_clarkeSubdifferential
    (h : IsConservativeField f D) : IsConservativeField f (clarkeSubdifferential f) where
  locallyLipschitz := h.locallyLipschitz
  nonempty x := by
    obtain ⟨K, U, hU, hK⟩ := h.locallyLipschitz x
    exact nonempty_clarkeSubdifferential hU hK
  isClosed_graph := isClosed_graph_clarkeSubdifferential f
  locallyBounded := locallyBounded_clarkeSubdifferential h.locallyLipschitz
  hasDerivAt_comp γ hγ := by
    filter_upwards [h.ae_hasDerivAt_comp_convexHull hγ] with t ht hmem v hv
    exact ht hmem v (h.clarkeSubdifferential_subset_convexHull _ hv)

/-- **Fermat's rule for conservative fields** [BoltePauwels2021, Proposition 1][BoltePauwels2021]:
at a local minimum, `0 ∈ conv (D x)`. -/
theorem IsConservativeField.zero_mem_convexHull_of_isLocalMin (h : IsConservativeField f D)
    {x : E} (hx : IsLocalMin f x) : (0 : E) ∈ convexHull ℝ (D x) :=
  h.clarkeSubdifferential_subset_convexHull x (zero_mem_clarkeSubdifferential_of_isLocalMin hx)

/-- **Fermat's rule for conservative fields** [BoltePauwels2021, Proposition 1][BoltePauwels2021]:
at a local maximum, `0 ∈ conv (D x)`. -/
theorem IsConservativeField.zero_mem_convexHull_of_isLocalMax (h : IsConservativeField f D)
    {x : E} (hx : IsLocalMax f x) : (0 : E) ∈ convexHull ℝ (D x) :=
  h.clarkeSubdifferential_subset_convexHull x (zero_mem_clarkeSubdifferential_of_isLocalMax hx)

/-- A locally Lipschitz function whose derivative vanishes almost everywhere is constant: along
almost every line it is absolutely continuous with derivative `0` almost everywhere
(`ConvexAnalysis.ae_ae_add_smul_notMem`), and it is continuous. -/
theorem eq_of_ae_hasFDerivAt_zero [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {h : E → ℝ} (hh : LocallyLipschitz h)
    (h0 : ∀ᵐ x ∂μ, HasFDerivAt h (0 : E →L[ℝ] ℝ) x) (x y : E) : h x = h y := by
  have key : ∀ v y, h (y + v) = h y := by
    intro v
    have hN : μ {x | ¬HasFDerivAt h (0 : E →L[ℝ] ℝ) x} = 0 := ae_iff.1 h0
    have h1 : ∀ᵐ y ∂μ, h (y + v) = h y := by
      filter_upwards [ae_ae_add_smul_notMem hN v] with y hy
      have hφ : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ h (y + s • v)) 0 1 :=
        hh.comp_absolutelyContinuousOnInterval (γ := fun s : ℝ ↦ y + s • v)
          (ContDiffOn.absolutelyContinuousOnInterval (by fun_prop))
      obtain ⟨C, hC⟩ := hφ.const_of_ae_hasDerivAt_zero (by
        filter_upwards [hy] with s hs _
        have hd : HasFDerivAt h (0 : E →L[ℝ] ℝ) (y + s • v) := not_not.1 hs
        have hl : HasDerivAt (fun s : ℝ ↦ y + s • v) v s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_add y
        simpa [Function.comp_def] using hd.comp_hasDerivAt s hl)
      have e1 := hC 1 (by simp)
      have e0 := hC 0 (by simp)
      simp only [one_smul, zero_smul, add_zero] at e1 e0
      rw [e1, e0]
    exact congrFun (((hh.continuous.comp (continuous_id.add continuous_const)).ae_eq_iff_eq μ
      hh.continuous).1 h1)
  simpa using key (x - y) y

/-- **Clarke's generalized gradient is conservative for `f` if it is conservative at all**
[BoltePauwels2021, Corollary 2, (ii) ⇒ (i)][BoltePauwels2021]: if `∂_C f` is a conservative field
for some `g`, then `f - g` is constant, so `∂_C f` is a conservative field for `f`. Bolte and
Pauwels derive this from Valadier's chain rule for "fonctions saines"; here it follows from
`ConvexAnalysis.IsConservativeField.ae_hasGradientAt` and Rademacher's theorem: `∇g = ∇f` almost
everywhere. -/
theorem IsConservativeField.of_clarkeSubdifferential {g : E → ℝ} (hf : LocallyLipschitz f)
    (hg : IsConservativeField g (clarkeSubdifferential f)) :
    IsConservativeField f (clarkeSubdifferential f) := by
  borelize E
  have h0 : ∀ᵐ x ∂(Measure.addHaar : Measure E), HasFDerivAt (g - f) (0 : E →L[ℝ] ℝ) x := by
    filter_upwards [hg.ae_hasGradientAt Measure.addHaar,
      ae_differentiableAt_of_locallyLipschitz Measure.addHaar hf] with x hx hd
    have h1 := hx _ (gradient_mem_clarkeSubdifferential hd)
    simpa using (hasGradientAt_iff_hasFDerivAt.1 h1).sub hd.hasGradientAt
  have hc := eq_of_ae_hasFDerivAt_zero Measure.addHaar (hg.locallyLipschitz.sub hf) h0
  have e : f = fun x ↦ g x - (g 0 - f 0) := by
    funext x
    have := hc x 0
    change g x - f x = g 0 - f 0 at this
    linarith
  refine ⟨hf, hg.nonempty, hg.isClosed_graph, hg.locallyBounded, fun γ hγ ↦ ?_⟩
  filter_upwards [hg.hasDerivAt_comp γ hγ] with t ht hmem v hv
  have e' : f ∘ γ = fun t ↦ (g ∘ γ) t - (g 0 - f 0) := by
    funext t
    exact congrFun e (γ t)
  rw [e']
  exact (ht hmem v hv).sub_const _

/-- **Characterization of path differentiable functions**
[BoltePauwels2021, Corollary 2][BoltePauwels2021], (i) ⇔ (ii)/(iii): `f` is path differentiable
iff `∂_C f` is a conservative field for `f`, that is, iff the chain rule
`(f ∘ γ)' = ⟪v, γ'⟫` holds for all `v ∈ ∂_C f (γ t)` along absolutely continuous curves. That
`∂_C f` conservative for some other potential suffices is
`ConvexAnalysis.IsConservativeField.of_clarkeSubdifferential`. -/
theorem pathDifferentiable_iff_isConservativeField_clarkeSubdifferential :
    PathDifferentiable f ↔ IsConservativeField f (clarkeSubdifferential f) :=
  ⟨fun ⟨_, h⟩ ↦ h.isConservativeField_clarkeSubdifferential, fun h ↦ ⟨_, h⟩⟩

/-- **Integrability** [BoltePauwels2021, Corollary 3][BoltePauwels2021]: if `f` and `g` are path
differentiable and `∂_C g x ⊆ ∂_C f x` for every `x`, then `f - g` is constant. -/
theorem PathDifferentiable.sub_eq_sub_of_subset {g : E → ℝ} (hf : PathDifferentiable f)
    (hg : PathDifferentiable g) (h : ∀ x, clarkeSubdifferential g x ⊆ clarkeSubdifferential f x)
    (x y : E) : f y - g y = f x - g x := by
  have hf' := pathDifferentiable_iff_isConservativeField_clarkeSubdifferential.1 hf
  have hg' := pathDifferentiable_iff_isConservativeField_clarkeSubdifferential.1 hg
  exact (hf'.mono hg'.nonempty hg'.isClosed_graph h).sub_eq_sub hg' x y

/-- A locally Lipschitz function that is Clarke regular everywhere is path differentiable
[BoltePauwels2021, Proposition 2 (ii)][BoltePauwels2021]. -/
theorem PathDifferentiable.of_clarkeRegularAt (hf : LocallyLipschitz f)
    (hr : ∀ x, ClarkeRegularAt f x) : PathDifferentiable f :=
  ⟨_, isConservativeField_clarkeSubdifferential_of_clarkeRegularAt hf hr⟩

/-- A convex function is path differentiable [BoltePauwels2021, Proposition 2 (i)]
[BoltePauwels2021]. -/
theorem PathDifferentiable.of_convexOn (hf : ConvexOn ℝ univ f) : PathDifferentiable f :=
  ⟨_, isConservativeField_subdifferential_of_convexOn hf⟩

/-- A `C¹` function is path differentiable. -/
theorem PathDifferentiable.of_contDiff (hf : ContDiff ℝ 1 f) : PathDifferentiable f :=
  ⟨_, isConservativeField_gradient hf⟩

omit [FiniteDimensional ℝ E] in
/-- The negative of a path differentiable function is path differentiable; with
`ConvexAnalysis.PathDifferentiable.of_convexOn` and
`ConvexAnalysis.PathDifferentiable.of_clarkeRegularAt` this covers concave functions and
functions whose negative is regular [BoltePauwels2021, Proposition 2 (i), (ii)]
[BoltePauwels2021]. -/
theorem PathDifferentiable.neg (hf : PathDifferentiable f) : PathDifferentiable (-f) :=
  let ⟨_, h⟩ := hf
  ⟨_, h.neg⟩

end ClarkeField

/-! ### Backpropagation returns elements of a conservative Jacobian -/

section Separable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A curve in `EuclideanSpace ℝ ι` has a derivative iff each coordinate has the corresponding
coordinate as its derivative. -/
theorem hasDerivAt_euclideanSpace_iff {φ : ℝ → EuclideanSpace ℝ ι} {φ' : EuclideanSpace ℝ ι}
    {t : ℝ} : HasDerivAt φ φ' t ↔ ∀ i, HasDerivAt (fun s ↦ φ s i) (φ' i) t := by
  simp only [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ]
  rw [hasFDerivWithinAt_piLp]
  refine forall_congr' fun i ↦ ?_
  have e : (PiLp.proj 2 (fun _ : ι ↦ ℝ) i).comp (ContinuousLinearMap.toSpanSingleton ℝ φ') =
      ContinuousLinearMap.toSpanSingleton ℝ (φ' i) := by
    ext
    simp
  rw [e]

/-- The diagonal maps `diag d` depend continuously on `d`. -/
theorem continuous_toEuclideanCLM_diagonal :
    Continuous fun d : ι → ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) := by
  refine continuous_clm_apply.2 fun y ↦ ?_
  have e : (fun d : ι → ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) y) =
      fun d ↦ WithLp.toLp 2 fun i ↦ d i * y i := by
    funext d
    ext i
    simp [Matrix.toEuclideanCLM_diagonal_apply]
  rw [e]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (continuous_apply i).mul
    continuous_const)

/-- **The conservative Jacobian of a separable activation**: if `D i` is a conservative field of
the scalar activation `σ i` for every `i`, then the diagonal maps `diag d` with `d i ∈ D i (x i)`
form a conservative mapping for `x ↦ (σ i (x i))ᵢ` (componentwise aggregation,
[BoltePauwels2021, Lemma 3][BoltePauwels2021]). -/
theorem isConservativeMap_separableActivation {σ : ι → ℝ → ℝ} {D : ι → ℝ → Set ℝ}
    (hD : ∀ i, IsConservativeField (σ i) (D i)) :
    IsConservativeMap (separableActivation σ) (fun x ↦
      (fun d ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) '' univ.pi fun i ↦ D i (x i))
    where
  locallyLipschitz := locallyLipschitz_separableActivation fun i ↦ (hD i).locallyLipschitz
  nonempty x := (univ_pi_nonempty_iff.2 fun i ↦ (hD i).nonempty (x i)).image _
  isClosed_graph := by
    have hcont := continuous_toEuclideanCLM_diagonal (ι := ι)
    let S : Set ((EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) ×
        (ι → ℝ)) :=
      {q | (∀ i, q.2 i ∈ D i (q.1.1 i)) ∧ q.1.2 = Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal q.2)}
    have hS : IsClosed S := by
      simp only [S, ofPred_and, ofPred_forall]
      refine (isClosed_iInter fun i ↦ ?_).inter (isClosed_eq (f := fun q : (EuclideanSpace ℝ ι ×
        (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) × (ι → ℝ) ↦ q.1.2) (by fun_prop)
        (hcont.comp continuous_snd))
      exact (hD i).isClosed_graph.preimage (f := fun q : (EuclideanSpace ℝ ι ×
        (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) × (ι → ℝ) ↦ (q.1.1 i, q.2 i))
        (by fun_prop)
    have he : Prod.fst '' S = {p : EuclideanSpace ℝ ι ×
        (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) | p.2 ∈
          (fun d ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) ''
            univ.pi fun i ↦ D i (p.1 i)} := by
      ext ⟨x, A⟩
      constructor
      · rintro ⟨⟨⟨x', A'⟩, d⟩, ⟨hd, hA⟩, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨d, fun i _ ↦ hd i, hA.symm⟩
      · rintro ⟨d, hd, rfl⟩
        exact ⟨((x, _), d), ⟨fun i ↦ hd i (mem_univ i), rfl⟩, rfl⟩
    rw [← he]
    refine isClosed_image_fst_of_isBounded hS fun p ↦ ?_
    choose U hU hB using fun i ↦ (hD i).locallyBounded (p.1 i)
    choose C hC using fun i ↦ isBounded_iff_forall_norm_le.1 (hB i)
    refine ⟨Prod.fst ⁻¹' ⋂ i, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' U i, ?_,
      (isBounded_closedBall (x := (0 : ι → ℝ)) (r := ∑ i, |C i|)).subset ?_⟩
    · refine continuous_fst.continuousAt.preimage_mem_nhds (iInter_mem.2 fun i ↦ ?_)
      exact (PiLp.continuous_apply 2 _ i).continuousAt.preimage_mem_nhds (hU i)
    · rintro d ⟨q, hq, hd, -⟩
      refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun i _ ↦ abs_nonneg (C i))).2 fun i ↦ ?_)
      have h1 := hC i (d i) (mem_iUnion₂.2 ⟨_, mem_iInter.1 hq i, hd i⟩)
      exact h1.trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i)))
  locallyBounded x := by
    have hcont := continuous_toEuclideanCLM_diagonal (ι := ι)
    choose U hU hB using fun i ↦ (hD i).locallyBounded (x i)
    choose C hC using fun i ↦ isBounded_iff_forall_norm_le.1 (hB i)
    refine ⟨⋂ i, (fun y : EuclideanSpace ℝ ι ↦ y i) ⁻¹' U i, iInter_mem.2 fun i ↦
      (PiLp.continuous_apply 2 _ i).continuousAt.preimage_mem_nhds (hU i),
      ((isCompact_closedBall (0 : ι → ℝ) (∑ i, |C i|)).image hcont).isBounded.subset ?_⟩
    intro A hA
    obtain ⟨y, hy, d, hd, rfl⟩ := mem_iUnion₂.1 hA
    refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg (C i))).2 fun i ↦ ?_))
    have h1 := hC i (d i) (mem_iUnion₂.2 ⟨_, mem_iInter.1 hy i, hd i (mem_univ i)⟩)
    exact h1.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i)))
  hasDerivAt_comp γ hγ := by
    have hγi : ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ γ t i) 0 1 := fun i ↦
      LipschitzWith.comp_absolutelyContinuousOnInterval
        (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).lipschitzWith hγ
    filter_upwards [AbsolutelyContinuousOnInterval.ae_hasDerivAt hγ,
      ae_all_iff.2 fun i ↦ (hD i).hasDerivAt_comp _ (hγi i)] with t h1 h2 hmem A hA
    obtain ⟨d, hd, rfl⟩ := hA
    rw [← uIcc_of_le zero_le_one] at hmem
    have hγ' := hasDerivAt_euclideanSpace_iff.1 (h1 hmem)
    rw [uIcc_of_le zero_le_one] at hmem
    refine hasDerivAt_euclideanSpace_iff.2 fun i ↦ ?_
    have h3 := h2 i hmem (d i) (hd i (mem_univ i))
    rw [(hγ' i).deriv, Real.inner_apply] at h3
    simpa [Matrix.toEuclideanCLM_diagonal_apply, Function.comp_def] using h3

end Separable

section Network

universe u

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {W : ∀ n, EuclideanSpace ℝ (ι n) →L[ℝ] EuclideanSpace ℝ (ι (n + 1))}
  {b : ∀ n, EuclideanSpace ℝ (ι (n + 1))} {σ σ' : ∀ n, ι (n + 1) → ℝ → ℝ}
  {D : ∀ n, ι (n + 1) → ℝ → Set ℝ}

/-- **The backpropagation Jacobians** of the network
`layeredNetwork W b (fun k ↦ separableActivation (σ k)) n` at `x` for sets `D k i t` of
admissible derivatives of the activations: the Jacobian products `jacobianProduct W d n` over all
choices `d k i ∈ D k i (y_k i)` at the pre-activations `y_k` of `x`. Backpropagation with a chosen
derivative `σ' k i t ∈ D k i t` returns one of them
(`ConvexAnalysis.backprop_mem_backpropJacobians`); for conservative fields `D k i` they form a
conservative Jacobian of the network (`ConvexAnalysis.isConservativeMap_backpropJacobians`). -/
noncomputable def backpropJacobians
    (W : ∀ n, EuclideanSpace ℝ (ι n) →L[ℝ] EuclideanSpace ℝ (ι (n + 1)))
    (b : ∀ n, EuclideanSpace ℝ (ι (n + 1))) (σ : ∀ n, ι (n + 1) → ℝ → ℝ)
    (D : ∀ n, ι (n + 1) → ℝ → Set ℝ) (n : ℕ) (x : EuclideanSpace ℝ (ι 0)) :
    Set (EuclideanSpace ℝ (ι 0) →L[ℝ] EuclideanSpace ℝ (ι n)) :=
  (fun d ↦ jacobianProduct W d n) ''
    {d | ∀ k < n, ∀ i, d k i ∈ D k i (preactivation W b σ k x i)}

/-- The Jacobian product only depends on the diagonal values of its first `n` factors. -/
theorem jacobianProduct_congr {d d' : ∀ n, ι (n + 1) → ℝ} {n : ℕ}
    (h : ∀ k < n, d k = d' k) : jacobianProduct W d n = jacobianProduct W d' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (d n))).comp (W n)).comp
        (jacobianProduct W d n) =
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (d' n))).comp (W n)).comp
        (jacobianProduct W d' n)
    rw [h n n.lt_succ_self, ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)]

/-- **Backpropagation returns a backpropagation Jacobian**: with chosen derivatives
`σ' k i t ∈ D k i t`, `backprop W b σ σ' n x` is one of the Jacobian products collected in
`backpropJacobians W b σ D n x`. -/
theorem backprop_mem_backpropJacobians {n : ℕ} (hσ' : ∀ k < n, ∀ i t, σ' k i t ∈ D k i t)
    (x : EuclideanSpace ℝ (ι 0)) : backprop W b σ σ' n x ∈ backpropJacobians W b σ D n x :=
  ⟨_, fun k hk i ↦ hσ' k hk i _, rfl⟩

/-- **Backpropagation computes a conservative Jacobian**
[BoltePauwels2021, Theorem 8, Corollary 6][BoltePauwels2021]: if `D k i` is a conservative field
of the activation `σ k i` for every neuron of the first `n` layers, then the backpropagation
Jacobians form a conservative mapping for the network of `n` layers. No definability is assumed;
the activations need not be differentiable anywhere in particular. -/
theorem isConservativeMap_backpropJacobians {n : ℕ}
    (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i)) :
    IsConservativeMap (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n)
      (backpropJacobians W b σ D n) := by
  induction n with
  | zero =>
    refine (isConservativeMap_continuousLinearMap (ContinuousLinearMap.id ℝ _)).congr
      fun x ↦ ?_
    symm
    refine eq_singleton_iff_unique_mem.2 ⟨⟨fun _ _ ↦ 0, fun k hk ↦ absurd hk (Nat.not_lt_zero k),
      rfl⟩, ?_⟩
    rintro _ ⟨d, -, rfl⟩
    rfl
  | succ n ih =>
    have hn := ih fun k hk ↦ hD k (Nat.lt_succ_of_lt hk)
    have haff : IsConservativeMap (fun v ↦ W n v + b n) (fun _ ↦ {W n}) :=
      (isConservativeMap_fderiv ((W n).contDiff.add contDiff_const)).congr fun v ↦ by
        rw [((W n).hasFDerivAt.add_const (b n)).fderiv]
    have hsep := isConservativeMap_separableActivation (hD n n.lt_succ_self)
    refine (hsep.comp (haff.comp hn)).congr fun x ↦ ?_
    ext C
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, _, ⟨_, hB, A, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at hB
      subst hB
      refine ⟨Function.update d n e, fun k hk i ↦ ?_, ?_⟩
      · rcases (Nat.lt_succ_iff_lt_or_eq.1 hk) with hk | rfl
        · rw [Function.update_of_ne hk.ne]
          exact hd k hk i
        · rw [Function.update_self]
          exact he i (mem_univ i)
      · change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal
            (Function.update d n e n))).comp (W n)).comp
            (jacobianProduct W (Function.update d n e) n) = _
        rw [Function.update_self, jacobianProduct_congr (d' := d) fun k hk ↦
          Function.update_of_ne hk.ne _ _]
        rfl
    · rintro ⟨d, hd, rfl⟩
      refine ⟨_, ⟨d n, fun i _ ↦ hd n n.lt_succ_self i, rfl⟩, _,
        ⟨W n, rfl, _, ⟨d, fun k hk i ↦ hd k (Nat.lt_succ_of_lt hk) i, rfl⟩, rfl⟩, rfl⟩

/-- **Backpropagation returns the derivative almost everywhere, for every conservative choice**
[BoltePauwels2021, Corollaries 5, 6][BoltePauwels2021]: if `D k i` is a conservative field of the
activation `σ k i`, then for almost every input `x` every backpropagation Jacobian at `x` is the
derivative of the network. With `ConvexAnalysis.backprop_mem_backpropJacobians` this covers every
choice `σ' k i t ∈ D k i t`, with one exceptional set for all of them. Bolte and Pauwels obtain
the derivative outside a finite union of manifolds of dimension `< d` for definable activations
and fields; here no definability is assumed and the exceptional set is a null set. -/
theorem ae_forall_hasFDerivAt_backpropJacobians (μ : Measure (EuclideanSpace ℝ (ι 0)))
    [μ.IsAddHaarMeasure] {n : ℕ} (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i)) :
    ∀ᵐ x ∂μ, ∀ A ∈ backpropJacobians W b σ D n x,
      HasFDerivAt (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n) A x :=
  (isConservativeMap_backpropJacobians hD).ae_hasFDerivAt μ

/-- **Backpropagation returns the derivative almost everywhere** for every choice of derivatives
in conservative fields of the activations: if `σ' k i t ∈ D k i t` with `D k i` conservative for
`σ k i`, then `backprop W b σ σ' n x` is the derivative of the network at almost every `x`. This
complements `ConvexAnalysis.ae_hasFDerivAt_layeredNetwork_backprop`, which asks for countably many
kinks and allows any choice that is the derivative off them; here the activations are only
assumed to have conservative fields (to be path differentiable), and the choices lie in them. -/
theorem ae_hasFDerivAt_backprop_of_isConservativeField (μ : Measure (EuclideanSpace ℝ (ι 0)))
    [μ.IsAddHaarMeasure] {n : ℕ} (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i))
    (hσ' : ∀ k < n, ∀ i t, σ' k i t ∈ D k i t) :
    ∀ᵐ x ∂μ, HasFDerivAt (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n)
      (backprop W b σ σ' n x) x := by
  filter_upwards [ae_forall_hasFDerivAt_backpropJacobians μ hD] with x hx
  exact hx _ (backprop_mem_backpropJacobians hσ' x)

/-- **Backpropagation with ReLU computes a conservative Jacobian, for every `relu' 0 = s`**: for a
ReLU network the backpropagation Jacobians with the field `reluField s` of every neuron form a
conservative mapping, and backpropagation with `relu' 0 = s` returns one of them. -/
theorem isConservativeMap_backpropJacobians_relu (s : ℝ) (n : ℕ) :
    IsConservativeMap (layeredNetwork W b (fun _ ↦ separableActivation fun _ t ↦ max t 0) n)
        (backpropJacobians W b (fun _ _ t ↦ max t 0) (fun _ _ ↦ reluField s) n) ∧
      ∀ x, backprop W b (fun _ _ t ↦ max t 0) (fun _ _ ↦ reluDeriv s) n x ∈
        backpropJacobians W b (fun _ _ t ↦ max t 0) (fun _ _ ↦ reluField s) n x :=
  ⟨isConservativeMap_backpropJacobians fun _ _ _ ↦ isConservativeField_relu s,
    backprop_mem_backpropJacobians fun _ _ _ t ↦ reluDeriv_mem_reluField s t⟩

end Network

/-! ### The counterexample `relu x - relu (-x) = x` -/

namespace ReluSubReluNeg

/-- Conservative fields of the activations of the network `x ↦ relu x - relu (-x)`: the ReLU field
`reluField s` in layer `0`, `{1}` for the identity after it. -/
noncomputable def activationField (s : ℝ) : ∀ n, Fin (width (n + 1)) → ℝ → Set ℝ
  | 0 => fun _ ↦ reluField s
  | _ + 1 => fun _ _ ↦ {1}

/-- The fields `activationField s` are conservative for the activations. -/
theorem isConservativeField_activationField (s : ℝ) :
    ∀ n i, IsConservativeField (activation n i) (activationField s n i)
  | 0, _ => isConservativeField_relu s
  | _ + 1, _ => (isConservativeField_gradient (f := fun t : ℝ ↦ t) contDiff_id).congr fun t ↦ by
      rw [gradient_eq_deriv', deriv_id'']
      rfl

/-- The derivatives used by backpropagation lie in the fields `activationField s`. -/
theorem activationDeriv_mem_activationField (s : ℝ) :
    ∀ n i t, activationDeriv s n i t ∈ activationField s n i t
  | 0, _, t => reluDeriv_mem_reluField s t
  | _ + 1, _, _ => rfl

/-- **Backpropagation through `x ↦ relu x - relu (-x)` returns an element of a conservative
Jacobian**: for every `s`, the output `2 s • id` at `0` with `relu' 0 = s` lies in the
backpropagation Jacobians of the conservative fields `activationField s`, a conservative mapping
of the network, although the network is the identity and `2 s • id` is its derivative only for
`s = 1 / 2` (`ConvexAnalysis.ReluSubReluNeg.backprop_eq_fderiv_iff`). -/
theorem backprop_mem_backpropJacobians (s : ℝ) :
    IsConservativeMap
        (layeredNetwork weight (fun _ ↦ 0) (fun k ↦ separableActivation (activation k)) 2)
        (backpropJacobians weight (fun _ ↦ 0) activation (activationField s) 2) ∧
      (2 * s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) ∈
        backpropJacobians weight (fun _ ↦ 0) activation (activationField s) 2 0 := by
  refine ⟨isConservativeMap_backpropJacobians fun k _ i ↦
    isConservativeField_activationField s k i, ?_⟩
  rw [← backprop_eq]
  exact ConvexAnalysis.backprop_mem_backpropJacobians
    (fun k _ i t ↦ activationDeriv_mem_activationField s k i t) 0

/-- **The output of reverse mode lies in a conservative field but not in Clarke's generalized
gradient**: for the loss `ℓ v = v 0` after the network `x ↦ relu x - relu (-x)`, the vectors
`A† e₀` over the backpropagation Jacobians `A` form a conservative field of `ℓ ∘ network`
(the outer chain rule [BoltePauwels2021, Lemma 6][BoltePauwels2021]); at `0` it contains the
output `2 s e₀` of backpropagation with `relu' 0 = s`, for every `s`, while
`∂_C (ℓ ∘ network) 0 = {e₀}` contains it only for `s = 1 / 2`. -/
theorem adjoint_backprop_mem_conservativeField (s : ℝ) :
    IsConservativeField ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘
        layeredNetwork weight (fun _ ↦ 0) (fun k ↦ separableActivation (activation k)) 2)
        (fun x ↦ (fun A ↦ ContinuousLinearMap.adjoint A (EuclideanSpace.single 0 1)) ''
          backpropJacobians weight (fun _ ↦ 0) activation (activationField s) 2 x) ∧
      (2 * s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
        (fun A ↦ ContinuousLinearMap.adjoint A (EuclideanSpace.single 0 1)) ''
          backpropJacobians weight (fun _ ↦ 0) activation (activationField s) 2 0 ∧
      ((2 * s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
        clarkeSubdifferential ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘
          layeredNetwork weight (fun _ ↦ 0) (fun k ↦ separableActivation (activation k)) 2) 0 ↔
        s = 1 / 2) := by
  obtain ⟨hJ, -⟩ := backprop_mem_backpropJacobians s
  have hℓ : IsConservativeField (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (fun _ ↦ {EuclideanSpace.single 0 1}) :=
    (isConservativeField_gradient
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).congr
      fun y ↦ congrArg _ (hasGradientAt_apply_zero y).gradient
  obtain ⟨h1, h2⟩ := adjoint_backprop_mem_clarkeSubdifferential_iff s
  refine ⟨(hJ.isConservativeField_comp hℓ).congr fun x ↦ image2_singleton_left, ?_, ?_⟩
  · rw [← h1]
    exact mem_image_of_mem _ (ConvexAnalysis.backprop_mem_backpropJacobians
      (fun k _ i t ↦ activationDeriv_mem_activationField s k i t) 0)
  · rw [← h1]
    exact h2

end ReluSubReluNeg

/-! ### Backpropagation in a parameter -/

section ParamNetwork

universe u

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P → EuclideanSpace ℝ (ι 0)}
  {A : ∀ k, P → EuclideanSpace ℝ (ι k) → EuclideanSpace ℝ (ι (k + 1))}
  {σ σ' : ∀ k, ι (k + 1) → ℝ → ℝ} {D : ∀ n, ι (n + 1) → ℝ → Set ℝ}

/-- **The backpropagation Jacobians in a parameter** `p` of the network `paramNetwork x A σ`: the
products formed like `paramBackprop x A σ σ' n p`, with the derivatives of the activations chosen
in the sets `D k i` at the pre-activations, `{x' p}` for `n = 0` and
`diag d ∘ A'_n ∘ (id, J)` with `d i ∈ D n i (y_n i)` and `J` a Jacobian of the first `n` layers. -/
noncomputable def paramBackpropJacobians (x : P → EuclideanSpace ℝ (ι 0))
    (A : ∀ k, P → EuclideanSpace ℝ (ι k) → EuclideanSpace ℝ (ι (k + 1)))
    (σ : ∀ k, ι (k + 1) → ℝ → ℝ) (D : ∀ n, ι (n + 1) → ℝ → Set ℝ) :
    ∀ n, P → Set (P →L[ℝ] EuclideanSpace ℝ (ι n))
  | 0 => fun p ↦ {fderiv ℝ x p}
  | n + 1 => fun p ↦ image2 (fun Δ J ↦ Δ.comp
      ((fderiv ℝ (Function.uncurry (A n)) (p, paramNetwork x A σ n p)).comp
        ((ContinuousLinearMap.id ℝ P).prod J)))
      ((fun d ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) ''
        univ.pi fun i ↦ D n i (paramPreactivation x A σ n p i))
      (paramBackpropJacobians x A σ D n p)

/-- **Automatic differentiation in a parameter returns a backpropagation Jacobian**: with chosen
derivatives `σ' k i t ∈ D k i t`, `paramBackprop x A σ σ' n p ∈ paramBackpropJacobians x A σ D n p`.
-/
theorem paramBackprop_mem_paramBackpropJacobians {n : ℕ}
    (hσ' : ∀ k < n, ∀ i t, σ' k i t ∈ D k i t) (p : P) :
    paramBackprop x A σ σ' n p ∈ paramBackpropJacobians x A σ D n p := by
  induction n with
  | zero => exact mem_singleton _
  | succ n ih =>
    exact ⟨_, ⟨_, fun i _ ↦ hσ' n n.lt_succ_self i _, rfl⟩, _,
      ih fun k hk ↦ hσ' k (Nat.lt_succ_of_lt hk), rfl⟩

/-- **Automatic differentiation in a parameter computes a conservative Jacobian**
[BoltePauwels2021, Theorem 8, Corollary 6][BoltePauwels2021]: if `x` and `(p, v) ↦ A k p v` are
`C¹` and `D k i` is a conservative field of `σ k i` for every neuron of the first `n` layers, then
the backpropagation Jacobians in the parameter form a conservative mapping of `p ↦ z n p`. With
`A k p v = W k p v + b k p` and `p` the weights and biases this is the setting of training. -/
theorem isConservativeMap_paramBackpropJacobians [FiniteDimensional ℝ P] {n : ℕ}
    (hx : ContDiff ℝ 1 x) (hA : ∀ k < n, ContDiff ℝ 1 (Function.uncurry (A k)))
    (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i)) :
    IsConservativeMap (paramNetwork x A σ n) (paramBackpropJacobians x A σ D n) := by
  induction n with
  | zero => exact isConservativeMap_fderiv hx
  | succ n ih =>
    have hn := ih (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk)) fun k hk ↦ hD k (Nat.lt_succ_of_lt hk)
    have hpair := (isConservativeMap_continuousLinearMap (ContinuousLinearMap.id ℝ P)).prodMk hn
    have hlayer := (isConservativeMap_fderiv (hA n n.lt_succ_self)).comp hpair
    have hsep := isConservativeMap_separableActivation (hD n n.lt_succ_self)
    refine (hsep.comp hlayer).congr fun p ↦ ?_
    ext C
    constructor
    · rintro ⟨Δ, hΔ, _, ⟨_, rfl, _, ⟨_, rfl, J, hJ, rfl⟩, rfl⟩, rfl⟩
      exact ⟨Δ, hΔ, J, hJ, rfl⟩
    · rintro ⟨Δ, hΔ, J, hJ, rfl⟩
      exact ⟨Δ, hΔ, _, ⟨_, rfl, _, ⟨_, rfl, J, hJ, rfl⟩, rfl⟩, rfl⟩

/-- **Automatic differentiation in a parameter returns the derivative almost everywhere** for every
choice of derivatives in conservative fields of the activations (Theorem 1 applied to
`ConvexAnalysis.isConservativeMap_paramBackpropJacobians`); one exceptional set serves all
choices `σ' k i t ∈ D k i t`. -/
theorem ae_hasFDerivAt_paramBackprop_of_isConservativeField [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure] {n : ℕ}
    (hx : ContDiff ℝ 1 x) (hA : ∀ k < n, ContDiff ℝ 1 (Function.uncurry (A k)))
    (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i)) :
    ∀ᵐ p ∂μ, ∀ σ' : ∀ k, ι (k + 1) → ℝ → ℝ, (∀ k < n, ∀ i t, σ' k i t ∈ D k i t) →
      HasFDerivAt (paramNetwork x A σ n) (paramBackprop x A σ σ' n p) p := by
  filter_upwards [(isConservativeMap_paramBackpropJacobians hx hA hD).ae_hasFDerivAt μ]
    with p hp σ' hσ'
  exact hp _ (paramBackprop_mem_paramBackpropJacobians hσ' p)

end ParamNetwork

end ConvexAnalysis
