/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.NonsmoothBackprop
public import ConvexAnalysis.AbsoluteContinuity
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
  `F` is locally Lipschitz, `J` has nonempty values, a closed graph and is locally bounded
  (`ConvexAnalysis.IsLocallyBoundedClosedGraph`), and along every absolutely continuous
  `γ : [0, 1] → E`, for almost every `t`, `(F ∘ γ)'(t) = A γ'(t)` for every `A ∈ J (γ t)`.
* `ConvexAnalysis.IsConservativeField f D`: the same for `f : E → ℝ` and `D : E → Set E` on an
  inner product space, with `⟪v, γ'(t)⟫`, the characterization
  [BoltePauwels2021, Lemma 2][BoltePauwels2021];
  `ConvexAnalysis.isConservativeField_iff_isConservativeMap` relates the two through the Riesz
  map [BoltePauwels2021, Remark 7][BoltePauwels2021].
* `ConvexAnalysis.PathDifferentiable f`: `f` has a conservative field
  [BoltePauwels2021, Definition 3][BoltePauwels2021].
* `ConvexAnalysis.reluField s`: the conservative field of ReLU with `[min s 0, max s 1]` at `0`;
  `ConvexAnalysis.spikeField`: a closed-graph field of `0` on `ℝ` that satisfies the chain rule
  but is not locally bounded.
* `ConvexAnalysis.backpropJacobians W b σ D n x`,
  `ConvexAnalysis.paramJacobians x A σ Jx JA D n p`,
  `ConvexAnalysis.paramBackpropJacobians x A σ D n p`: the Jacobian products that
  backpropagation can return when the derivatives of the activations are chosen in sets `D k i`,
  in the input and in a parameter.

## Main statements

* `ConvexAnalysis.IsConservativeMap.ae_hasFDerivAt`,
  `ConvexAnalysis.IsConservativeField.ae_hasGradientAt`: **conservative fields are gradients
  almost everywhere** [BoltePauwels2021, Theorem 1][BoltePauwels2021], also for mappings;
  `ConvexAnalysis.IsConservativeField.ae_eq_singleton_gradient`: `D = {∇f}` almost everywhere.
* `ConvexAnalysis.IsConservativeField.clarkeSubdifferential_subset_convexHull`:
  **`∂_C f x ⊆ conv (D x)`**, and
  `ConvexAnalysis.IsConservativeField.isConservativeField_clarkeSubdifferential`: `∂_C f` is
  then conservative [BoltePauwels2021, Corollary 1][BoltePauwels2021]; Fermat's rule
  `0 ∈ conv (D x)` [BoltePauwels2021, Proposition 1][BoltePauwels2021];
  `ConvexAnalysis.pathDifferentiable_iff_exists_isConservativeField_clarkeSubdifferential` and
  `ConvexAnalysis.pathDifferentiable_iff_isConservativeField_clarkeSubdifferential`
  [BoltePauwels2021, Corollary 2][BoltePauwels2021];
  `ConvexAnalysis.PathDifferentiable.sub_eq_sub_of_subset`
  [BoltePauwels2021, Corollary 3][BoltePauwels2021].
* Examples: `ConvexAnalysis.isConservativeMap_fderiv` and
  `ConvexAnalysis.isConservativeField_gradient` (`C¹`),
  `ConvexAnalysis.isConservativeField_clarkeSubdifferential_of_clarkeRegularAt` (Clarke regular
  functions) and `ConvexAnalysis.isConservativeField_subdifferential_of_convexOn` (convex
  functions) [BoltePauwels2021, Proposition 2 (i), (ii)][BoltePauwels2021],
  `ConvexAnalysis.isConservativeField_of_countable` (fields that are gradients outside a countable
  set, with any values there), `ConvexAnalysis.isConservativeField_relu`;
  `ConvexAnalysis.not_locallyBounded_spikeField`.
* Calculus: `ConvexAnalysis.IsConservativeMap.comp` (**the chain rule**,
  [BoltePauwels2021, Lemma 5][BoltePauwels2021]),
  `ConvexAnalysis.IsConservativeMap.isConservativeField_comp` (the outer chain rule `A† g`, more
  general than [BoltePauwels2021, Lemma 6][BoltePauwels2021]),
  `ConvexAnalysis.IsConservativeMap.add`, `ConvexAnalysis.IsConservativeField.add`,
  `ConvexAnalysis.IsConservativeField.sum` ([BoltePauwels2021, Corollary 4][BoltePauwels2021]),
  `ConvexAnalysis.IsConservativeMap.prodMk`, `ConvexAnalysis.IsConservativeField.neg`,
  `ConvexAnalysis.IsConservativeField.isConservativeField_convexHull` and
  `ConvexAnalysis.IsConservativeField.mono`
  ([BoltePauwels2021, Remark 3 (e)][BoltePauwels2021]); the chain rule on any interval
  `ConvexAnalysis.IsConservativeMap.ae_hasDerivAt_comp_uIcc`; the integral formula
  `ConvexAnalysis.IsConservativeField.sub_eq_integral` for every selection
  [BoltePauwels2021, Definition 2][BoltePauwels2021] and its coordinatewise form for mappings
  `ConvexAnalysis.IsConservativeMap.sub_eq_integral`; the mean value inequality
  `ConvexAnalysis.IsConservativeMap.norm_sub_le`; the uniqueness of the potential up to a
  constant `ConvexAnalysis.IsConservativeField.sub_eq_sub`.
* `ConvexAnalysis.isConservativeMap_separableActivation`: the diagonal maps with entries in
  conservative fields of the scalar activations are a conservative Jacobian of a separable
  activation (a case of [BoltePauwels2021, Lemma 3][BoltePauwels2021]).
* `ConvexAnalysis.isConservativeMap_backpropJacobians`,
  `ConvexAnalysis.backprop_mem_backpropJacobians`: **backpropagation returns an element of a
  conservative Jacobian of the network**, for every choice `σ' k i t ∈ D k i t` in conservative
  fields `D k i` (the special case of [BoltePauwels2021, Theorem 8][BoltePauwels2021] for layered
  networks, vector-valued); `ConvexAnalysis.isConservativeMap_paramJacobians` and
  `ConvexAnalysis.isConservativeMap_paramBackpropJacobians` in a parameter, and
  `ConvexAnalysis.isConservativeMap_layeredNetwork_param` for weights and biases;
  `ConvexAnalysis.ae_hasFDerivAt_backprop_of_isConservativeField` and
  `ConvexAnalysis.ae_hasFDerivAt_paramBackprop_of_isConservativeField`: hence backpropagation is
  the derivative almost everywhere (Theorem 1 with Theorem 8, which needs no definability;
  definability gives the manifold description of
  [BoltePauwels2021, Corollaries 5, 6][BoltePauwels2021]);
  `ConvexAnalysis.isConservativeField_comp_layeredNetwork`,
  `ConvexAnalysis.ae_hasGradientAt_comp_layeredNetwork_of_isConservativeField` and
  `ConvexAnalysis.comp_layeredNetwork_sub_eq_integral` for a loss (Corollary 6);
  `ConvexAnalysis.isConservativeMap_backpropJacobians_relu` for ReLU and every `relu' 0 = s`.
* `ConvexAnalysis.ReluSubReluNeg.two_mul_smul_id_mem_backpropJacobians`,
  `ConvexAnalysis.ReluSubReluNeg.two_mul_smul_single_mem_lossField`: for the network
  `x ↦ relu x - relu (-x) = x`, the output `2 s` of backpropagation lies in a conservative
  Jacobian of the identity for every `s`, and for the loss `v ↦ v 0` the output `2 s e₀` lies in a
  conservative field of the loss, but in Clarke's generalized gradient `{e₀}` only for
  `s = 1 / 2`.

## Implementation notes

The definitions are the chain-rule characterization [BoltePauwels2021, Lemma 2][BoltePauwels2021]
and [BoltePauwels2021, Definition 4][BoltePauwels2021]; the chain-rule form is also the one
recalled in [BoltePauwels2020, Definition 7][BoltePauwels2020]. Nonempty values, a closed graph
and local boundedness (`ConvexAnalysis.IsLocallyBoundedClosedGraph`) are added hypotheses: they
are those of Lemma 2, Theorem 1 uses them, and without them `J ≡ ∅` would be conservative.
Definition 4 asks only for the chain rule and a locally Lipschitz `F`.
[BoltePauwels2021, Definition 1][BoltePauwels2021] (vanishing circulations
`∫₀¹ max_{v ∈ D (γ t)} ⟪γ' t, v⟫ dt = 0` along loops, closed graph, nonempty compact values) does
not imply local boundedness: `ConvexAnalysis.spikeField` (`{0, n + 1}` at `1 / (n + 1)`, `{0}`
elsewhere) has a closed graph and compact values and satisfies the chain rule for the zero
function, hence has vanishing circulations, but is not locally bounded at `0`
(`ConvexAnalysis.not_locallyBounded_spikeField`).
[BoltePauwels2021, Remark 3 (d)][BoltePauwels2021] states that conservative fields are locally
bounded, citing another paper. So `IsConservativeField` is in
general strictly stronger than Definitions 1 and 2. Definitions 1 and 2 themselves are
`ConvexAnalysis.IsCirculationConservative` and `ConvexAnalysis.IsCirculationPotential` in
`CirculationField.lean`, which proves that they are the chain rule for a locally Lipschitz `f`
without local boundedness, and that `IsConservativeField` is Definitions 1 and 2 plus local
boundedness (`ConvexAnalysis.isConservativeField_iff_isCirculationConservative`); the
counterexamples are in `ConservativeFieldCounterexamples.lean`. On paper the class of potentials
is the same, since path differentiability is characterized by the chain rule for `∂_C f`, which
is locally bounded
(`ConvexAnalysis.pathDifferentiable_iff_exists_isConservativeField_clarkeSubdifferential`). One
direction is `ConvexAnalysis.isConservativeField_iff_isCirculationConservative`; the other, that
every potential of a field satisfying Definitions 1 and 2 is path differentiable in this sense,
needs Theorem 1 for fields that are not locally bounded and is not formalized. The integral
formula along curves follows from the chain rule
(`ConvexAnalysis.IsConservativeField.sub_eq_integral`).

The definitions are meant for finite dimension: curves are functions `γ : ℝ → E` absolutely
continuous on `[0, 1]` in the sense of Mathlib's `AbsolutelyContinuousOnInterval`, and the chain
rule is stated with `deriv γ t`, which in finite dimension is the derivative of `γ` at almost
every `t` (`ConvexAnalysis.AbsolutelyContinuousOnInterval.ae_hasDerivAt`); in infinite dimension
the junk value `0` of `deriv` would make the chain rule unreasonably strong. Curves on any
interval reduce to `[0, 1]` by an increasing affine reparametrization
(`ConvexAnalysis.IsConservativeMap.ae_hasDerivAt_comp_uIcc`).

Theorem 1 is proved as by Bolte and Pauwels, along lines: on every line in a direction `v`,
the chain rule along segments gives the derivative `A v` of `F` at almost every point for every
`A ∈ J`; the set of points where this holds or `F` is not differentiable is measurable (the
closed graph and local boundedness make `{(x, w) | ∃ A ∈ J x, ε ≤ ‖A v - w‖}` closed,
`ConvexAnalysis.isClosed_setOf_exists_le_norm_sub`), so Mathlib's disintegration of Haar measure
along lines (`MeasureTheory.ae_mem_of_ae_add_linearMap_mem`) and Rademacher's theorem finish the
proof over a basis. No measurable selection theorem is needed. Closed graphs and local
boundedness of sums, products, compositions and convex hulls follow from
`ConvexAnalysis.IsLocallyBoundedClosedGraph.image2` (in `Hemicontinuity.lean`).

Corollary 2, (ii) ⇒ (i): Bolte and Pauwels prove it with a chain rule from the literature on
"fonctions saines"; here it follows from Theorem 1 and Rademacher's theorem, which give
`∇g = ∇f` almost everywhere for a potential `g` of `∂_C f`, and from
`ConvexAnalysis.eq_of_ae_hasFDerivAt_zero`.

For networks the scalar activations `σ k i` have conservative fields `D k i` on `ℝ`; for ReLU
this is `ConvexAnalysis.reluField s`, which must contain `0` and `1` at the kink (closed graph)
and may contain any further values. The conservative Jacobian of the network is
`ConvexAnalysis.backpropJacobians`, the set of `ConvexAnalysis.jacobianProduct W d n` over the
admissible diagonal values; it is built by the chain rule and need not be convex
([BoltePauwels2021, Remark 10][BoltePauwels2021]). The almost-everywhere statements complement
those of `NonsmoothBackprop.lean`: there the activations have countably many kinks and the
choices are the derivative off the kinks; here the activations are path differentiable and the
choices lie in conservative fields. Taking `D k i = ∂_C (σ k i)` is allowed exactly for path
differentiable activations (Corollary 2), for example convex or Clarke regular ones.

Mathlib has absolutely continuous functions on intervals with the fundamental theorem of calculus
and composition with Lipschitz maps, Rademacher's theorem and the disintegration of Haar measure
along lines, but no conservative fields, path differentiability, or chain rule along absolutely
continuous curves; no open pull request covers them (searched on 2026-12-02 for "conservative
field", "path differentiable", "absolutely continuous curve", "chain rule absolutely continuous",
"AbsolutelyContinuousOnInterval"; the open PR #44098 adds a translation lemma for absolute
continuity on intervals). Not formalized: the general componentwise aggregation
[BoltePauwels2021, Lemma 3][BoltePauwels2021] and its converse
[BoltePauwels2021, Lemma 4][BoltePauwels2021] for arbitrary rows,
[BoltePauwels2021, Proposition 2 (iii), (iv)][BoltePauwels2021] (prox-regular and definable
functions), Section 4 of [BoltePauwels2021] (variational stratification, the nonsmooth
Morse–Sard theorem and the Kurdyka–Łojasiewicz inequality for conservative fields), the
description of the exceptional set as a finite union of manifolds
[BoltePauwels2021, Corollaries 5, 6][BoltePauwels2021], general programs with arbitrary
computational graphs [BoltePauwels2021, Theorem 8][BoltePauwels2021], and the convergence of
stochastic gradient methods (Section 6 of [BoltePauwels2021]), of which
`ConservativeFieldCounterexamples.lean` shows that Theorem 9 fails as stated, for a field that is
not locally bounded (`ConvexAnalysis.not_theorem9`, `ConvexAnalysis.not_locallyBounded_sgdField`).

## References

The numbers of results of [BoltePauwels2021] are those of the journal version.

* [J. Bolte, E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic
  gradient methods and deep learning*][BoltePauwels2021], Math. Program. 188 (2021),
  Definitions 1–4, Lemmas 2–6, Theorems 1, 8, Corollaries 1–6, Propositions 1, 2,
  Remarks 3, 7, 10, Section 5.2, (20).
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

/-! ### Definitions -/

section Definitions

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A **conservative mapping** (conservative Jacobian) `J` for `F : E → G`
[BoltePauwels2021, Definition 4][BoltePauwels2021]: `F` is locally Lipschitz and along every
absolutely continuous curve `γ : [0, 1] → E`, for almost every `t`, `(F ∘ γ)'(t) = A γ'(t)` for
every `A ∈ J (γ t)`. In addition `J` has nonempty values, a closed graph and is locally bounded
(`ConvexAnalysis.IsLocallyBoundedClosedGraph`): Definition 4 does not ask for this, and without
it `J ≡ ∅` would be conservative for every locally Lipschitz `F`; these are the hypotheses of
[BoltePauwels2021, Lemma 2][BoltePauwels2021], and Theorem 1
(`ConvexAnalysis.IsConservativeMap.ae_hasFDerivAt`) uses them. The definition is meant for finite
dimension, where `deriv γ t` is the derivative of `γ` at almost every `t`. -/
structure IsConservativeMap (F : E → G) (J : E → Set (E →L[ℝ] G)) : Prop
    extends IsLocallyBoundedClosedGraph J where
  /-- `F` is locally Lipschitz. -/
  locallyLipschitz : LocallyLipschitz F
  /-- The chain rule along absolutely continuous curves. -/
  hasDerivAt_comp : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 →
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → ∀ A ∈ J (γ t), HasDerivAt (F ∘ γ) (A (deriv γ t)) t

variable {F : E → G} {J J' : E → Set (E →L[ℝ] G)}

/-- A smaller closed-graph map with nonempty values is conservative as well
[BoltePauwels2021, Remark 3 (e)][BoltePauwels2021] (there for fields). -/
theorem IsConservativeMap.mono (h : IsConservativeMap F J) (hne : ∀ x, (J' x).Nonempty)
    (hcl : IsClosed {p : E × (E →L[ℝ] G) | p.2 ∈ J' p.1}) (hsub : ∀ x, J' x ⊆ J x) :
    IsConservativeMap F J' where
  toIsLocallyBoundedClosedGraph := h.toIsLocallyBoundedClosedGraph.mono hne hcl hsub
  locallyLipschitz := h.locallyLipschitz
  hasDerivAt_comp γ hγ := by
    filter_upwards [h.hasDerivAt_comp γ hγ] with t ht hmem A hA
    exact ht hmem A (hsub _ hA)

/-- Conservativity only depends on the values. -/
theorem IsConservativeMap.congr (h : IsConservativeMap F J) (hJ : ∀ x, J x = J' x) :
    IsConservativeMap F J' :=
  funext hJ ▸ h

/-- The values of a conservative mapping are compact. -/
theorem IsConservativeMap.isCompact [ProperSpace (E →L[ℝ] G)] (h : IsConservativeMap F J)
    (x : E) : IsCompact (J x) :=
  h.toIsLocallyBoundedClosedGraph.isCompact x

end Definitions

section FieldDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A **conservative field** `D` for `f : E → ℝ`: `f` is locally Lipschitz and along every
absolutely continuous curve `γ : [0, 1] → E`, for almost every `t`, `(f ∘ γ)'(t) = ⟪v, γ'(t)⟫`
for every `v ∈ D (γ t)`, and `D` has nonempty values, a closed graph and is locally bounded. This
is the chain-rule characterization [BoltePauwels2021, Lemma 2][BoltePauwels2021], whose
hypotheses include local boundedness. It is strictly stronger than
[BoltePauwels2021, Definitions 1, 2][BoltePauwels2021] (vanishing circulations, closed graph,
nonempty compact values), which do not imply local boundedness: the field
`ConvexAnalysis.spikeField` of the zero function satisfies the chain rule but is not locally
bounded (`ConvexAnalysis.not_locallyBounded_spikeField`); with local boundedness added they are
equivalent (`ConvexAnalysis.isConservativeField_iff_isCirculationConservative`). On paper the
class of potentials is the same: `ConvexAnalysis.PathDifferentiable` agrees with path
differentiability of Bolte and Pauwels, as both are characterized by the chain rule for `∂_C f`
(`ConvexAnalysis.pathDifferentiable_iff_exists_isConservativeField_clarkeSubdifferential`); the
direction from Definitions 1 and 2 needs Theorem 1 for fields that are not locally bounded and
is not formalized. -/
structure IsConservativeField (f : E → ℝ) (D : E → Set E) : Prop
    extends IsLocallyBoundedClosedGraph D where
  /-- `f` is locally Lipschitz. -/
  locallyLipschitz : LocallyLipschitz f
  /-- The chain rule along absolutely continuous curves. -/
  hasDerivAt_comp : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 →
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → ∀ v ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪v, deriv γ t⟫_ℝ t

/-- `f : E → ℝ` is **path differentiable** if it has a conservative field
[BoltePauwels2021, Definition 3][BoltePauwels2021]. -/
def PathDifferentiable (f : E → ℝ) : Prop :=
  ∃ D, IsConservativeField f D

variable {f : E → ℝ} {D D' : E → Set E}

/-- A smaller closed-graph field with nonempty values is conservative as well
[BoltePauwels2021, Remark 3 (e)][BoltePauwels2021]. -/
theorem IsConservativeField.mono (h : IsConservativeField f D) (hne : ∀ x, (D' x).Nonempty)
    (hcl : IsClosed {p : E × E | p.2 ∈ D' p.1}) (hsub : ∀ x, D' x ⊆ D x) :
    IsConservativeField f D' where
  toIsLocallyBoundedClosedGraph := h.toIsLocallyBoundedClosedGraph.mono hne hcl hsub
  locallyLipschitz := h.locallyLipschitz
  hasDerivAt_comp γ hγ := by
    filter_upwards [h.hasDerivAt_comp γ hγ] with t ht hmem v hv
    exact ht hmem v (hsub _ hv)

/-- Conservativity only depends on the values. -/
theorem IsConservativeField.congr (h : IsConservativeField f D) (hD : ∀ x, D x = D' x) :
    IsConservativeField f D' :=
  funext hD ▸ h

/-- The values of a conservative field are compact. -/
theorem IsConservativeField.isCompact [ProperSpace E] (h : IsConservativeField f D) (x : E) :
    IsCompact (D x) :=
  h.toIsLocallyBoundedClosedGraph.isCompact x

/-- The negative of a conservative field is conservative for `-f`. -/
theorem IsConservativeField.neg [ProperSpace E] (h : IsConservativeField f D) :
    IsConservativeField (-f) (fun x ↦ -D x) where
  toIsLocallyBoundedClosedGraph := by
    have h' := h.toIsLocallyBoundedClosedGraph.image (fun v ↦ -v) continuous_neg
    simpa only [image_neg_eq_neg] using h'
  locallyLipschitz := (LipschitzWith.id (X := ℝ)).neg.locallyLipschitz.comp h.locallyLipschitz
  hasDerivAt_comp γ hγ := by
    filter_upwards [h.hasDerivAt_comp γ hγ] with t ht hmem v hv
    have := (ht hmem (-v) hv).neg
    rw [inner_neg_left, neg_neg] at this
    exact this

end FieldDefinitions

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {D : E → Set E}

/-- A conservative field is a conservative mapping through the Riesz map, and conversely
[BoltePauwels2021, Remark 7][BoltePauwels2021]. -/
theorem isConservativeField_iff_isConservativeMap :
    IsConservativeField f D ↔ IsConservativeMap f (fun x ↦ toDual ℝ E '' D x) := by
  constructor
  · intro hD
    refine ⟨hD.toIsLocallyBoundedClosedGraph.image _ (toDual ℝ E).continuous,
      hD.locallyLipschitz, fun γ hγ ↦ ?_⟩
    filter_upwards [hD.hasDerivAt_comp γ hγ] with t ht hmem
    rintro _ ⟨v, hv, rfl⟩
    exact ht hmem v hv
  · intro hJ
    have hD : ∀ x, D x = (toDual ℝ E).symm '' (toDual ℝ E '' D x) := fun x ↦ by
      rw [image_image]
      simp
    refine ⟨?_, hJ.locallyLipschitz, fun γ hγ ↦ ?_⟩
    · have h' := hJ.toIsLocallyBoundedClosedGraph.image _ (toDual ℝ E).symm.continuous
      exact (funext hD).symm ▸ h'
    · filter_upwards [hJ.hasDerivAt_comp γ hγ] with t ht hmem v hv
      exact ht hmem _ ⟨v, hv, rfl⟩

end Bridge

/-! ### Curves on any interval -/

section Interval

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {J : E → Set (E →L[ℝ] G)}

/-- **The chain rule along curves on any interval**: if `J` is conservative for `F` and `γ` is
absolutely continuous on `uIcc a b`, then for almost every `t ∈ uIcc a b`,
`(F ∘ γ)'(t) = A γ'(t)` for every `A ∈ J (γ t)`. By an affine reparametrization
(`ConvexAnalysis.AbsolutelyContinuousOnInterval.comp_mul_add`). -/
theorem IsConservativeMap.ae_hasDerivAt_comp_uIcc (h : IsConservativeMap F J) {γ : ℝ → E}
    {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∀ᵐ t, t ∈ uIcc a b → ∀ A ∈ J (γ t), HasDerivAt (F ∘ γ) (A (deriv γ t)) t := by
  wlog hab : a ≤ b generalizing a b
  · simpa [uIcc_comm] using this hγ.symm (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hab
  · have h₀ : ∀ᵐ t ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [h₀] with t ht hmem
    simp [ht] at hmem
  set c := b - a with hc
  have hc0 : 0 < c := sub_pos.2 hab
  have hγ' : AbsolutelyContinuousOnInterval (fun s ↦ γ (c * s + a)) 0 1 :=
    AbsolutelyContinuousOnInterval.comp_mul_add hc0.ne' (by simpa [hc] using hγ)
  have h1 := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc0.ne')).ae
    (h.hasDerivAt_comp _ hγ')
  have h2 := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae h1
  filter_upwards [h2, AbsolutelyContinuousOnInterval.ae_hasDerivAt hγ] with t ht hd hmem A hA
  have hmem' : t ∈ Icc a b := by rwa [uIcc_of_le hab.le] at hmem
  have hs : c * (c⁻¹ • (t - a)) + a = t := by
    rw [smul_eq_mul]
    field_simp
    ring
  have hs' : c⁻¹ • (t - a) ∈ Icc (0 : ℝ) 1 := by
    rw [smul_eq_mul]
    refine ⟨by have := hmem'.1; positivity, ?_⟩
    rw [inv_mul_le_one₀ hc0]
    linarith [hmem'.2]
  have hdγ := hd hmem
  have hγs : HasDerivAt (fun s ↦ γ (c * s + a)) (c • deriv γ t) (c⁻¹ • (t - a)) := by
    have hl : HasDerivAt (fun s : ℝ ↦ c * s + a) c (c⁻¹ • (t - a)) := by
      simpa using ((hasDerivAt_id _).const_mul c).add_const a
    have hdγ' : HasDerivAt γ (deriv γ t) ((fun s : ℝ ↦ c * s + a) (c⁻¹ • (t - a))) := by
      show HasDerivAt γ (deriv γ t) (c * (c⁻¹ • (t - a)) + a)
      rw [hs]
      exact hdγ
    exact hdγ'.scomp (c⁻¹ • (t - a)) hl
  have hA' : A ∈ J ((fun s ↦ γ (c * s + a)) (c⁻¹ • (t - a))) := by
    simpa only [hs] using hA
  have h3 := ht hs' A hA'
  rw [hγs.deriv, map_smul] at h3
  have hl : HasDerivAt (fun t : ℝ ↦ c⁻¹ • (t - a)) c⁻¹ t := by
    simpa [smul_eq_mul] using ((hasDerivAt_id t).sub_const a).const_mul c⁻¹
  have h4 := h3.scomp t hl
  rw [smul_smul, inv_mul_cancel₀ hc0.ne', one_smul] at h4
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  simp only [Function.comp_apply, smul_eq_mul]
  congr 2
  field_simp
  ring

end Interval

/-! ### Conservative mappings are derivatives almost everywhere -/

section AeDerivative

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : E → G} {J : E → Set (E →L[ℝ] G)}

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a map with closed graph and locally bounded values, the pairs `(x, w)` with
`ε ≤ ‖A v - w‖` for some `A ∈ J x` form a closed set. -/
theorem isClosed_setOf_exists_le_norm_sub (h : IsLocallyBoundedClosedGraph J) (v : E) (ε : ℝ) :
    IsClosed {p : E × G | ∃ A ∈ J p.1, ε ≤ ‖A v - p.2‖} := by
  let S : Set ((E × G) × (E →L[ℝ] G)) := {q | q.2 ∈ J q.1.1 ∧ ε ≤ ‖q.2 v - q.1.2‖}
  have hS : IsClosed S := by
    have h1 : Continuous fun q : (E × G) × (E →L[ℝ] G) ↦ ‖q.2 v - q.1.2‖ := by fun_prop
    exact (h.isClosed_graph.preimage (f := fun q : (E × G) × (E →L[ℝ] G) ↦ (q.1.1, q.2))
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
  obtain ⟨U, hU, hB⟩ := h.locallyBounded p.1
  refine ⟨Prod.fst ⁻¹' U, continuous_fst.continuousAt.preimage_mem_nhds hU, hB.subset ?_⟩
  rintro A ⟨p', hp', hA, -⟩
  exact mem_iUnion₂.2 ⟨p'.1, hp', hA⟩

omit [FiniteDimensional ℝ G] [MeasurableSpace E] [BorelSpace E] in
/-- Along every line, a conservative mapping gives the derivative: for every `p` and almost every
`t`, `s ↦ F (p + s • v)` has the derivative `A v` at `t` for every `A ∈ J (p + t • v)`. -/
theorem IsConservativeMap.ae_hasDerivAt_line (h : IsConservativeMap F J) (p v : E) :
    ∀ᵐ t : ℝ, ∀ A ∈ J (p + t • v), HasDerivAt (fun s ↦ F (p + s • v)) (A v) t := by
  have hn : ∀ n : ℕ, ∀ᵐ t : ℝ, t ∈ uIcc (-(n : ℝ)) n →
      ∀ A ∈ J (p + t • v), HasDerivAt (fun s ↦ F (p + s • v)) (A v) t := by
    intro n
    filter_upwards [h.ae_hasDerivAt_comp_uIcc (absolutelyContinuousOnInterval_add_smul p v
      (-(n : ℝ)) n)] with t ht hmem A hA
    have hd : deriv (fun s : ℝ ↦ p + s • v) t = v := (hasDerivAt_add_smul p v t).deriv
    have h' := ht hmem A hA
    rw [hd] at h'
    exact h'
  filter_upwards [ae_all_iff.2 hn] with t ht
  refine ht ⌈|t|⌉₊ (mem_uIcc.2 (Or.inl (abs_le.1 (Nat.le_ceil |t|))))

/-- **Conservative mappings are derivatives almost everywhere**: for almost every `x`, every
`A ∈ J x` is the Fréchet derivative of `F` at `x`. [BoltePauwels2021, Theorem 1][BoltePauwels2021]
states this for conservative fields; the proof along lines works for mappings. -/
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
      exact ((isClosed_setOf_exists_le_norm_sub h.toIsLocallyBoundedClosedGraph v
        _).measurableSet.preimage
        (measurable_id.prodMk (measurable_fderiv_apply_const ℝ F v))).compl
    have hl : ∀ p : E, ∀ᵐ t : ℝ, p + (LinearMap.toSpanSingleton ℝ E v) t ∈ M := by
      intro p
      filter_upwards [h.ae_hasDerivAt_line p v] with t ht hd A hA
      have h1 : HasDerivAt (fun s : ℝ ↦ F (p + s • v)) (fderiv ℝ F (p + t • v) v) t := by
        exact hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_add_smul p v t)
      exact (ht A hA).unique h1
    exact ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ E v) volume μ hMm hl
  let b := Module.finBasis ℝ E
  have hb := ae_all_iff.2 fun i ↦ hv (b i)
  filter_upwards [hb, LocallyLipschitz.ae_differentiableAt μ h.locallyLipschitz]
    with x hx hd A hA
  have e : A = fderiv ℝ F x :=
    ContinuousLinearMap.coe_injective (b.ext fun i ↦ hx i hd A hA)
  rw [e]
  exact hd.hasFDerivAt

/-- **A conservative mapping is `{F'}` almost everywhere** (for fields
[BoltePauwels2021, Theorem 1][BoltePauwels2021]). -/
theorem IsConservativeMap.ae_eq_singleton_fderiv (h : IsConservativeMap F J) :
    ∀ᵐ x ∂μ, J x = {fderiv ℝ F x} := by
  filter_upwards [h.ae_hasFDerivAt μ] with x hx
  obtain ⟨A, hA⟩ := h.nonempty x
  refine eq_singleton_iff_unique_mem.2 ⟨(hx A hA).fderiv ▸ hA, fun B hB ↦ (hx B hB).fderiv.symm⟩

end AeDerivative

/-! ### The integral formula and the mean value inequality -/

section Integral

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {J : E → Set (E →L[ℝ] G)}

omit [FiniteDimensional ℝ E] in
/-- **The integral formula for conservative mappings**, coordinatewise: along an absolutely
continuous curve `γ` and for every continuous linear functional `φ` on `G`,
`φ (F (γ 1) - F (γ 0)) = ∫₀¹ φ (A t (γ' t)) dt` for every selection `A t ∈ J (γ t)`, measurable or
not. -/
theorem IsConservativeMap.sub_eq_integral (h : IsConservativeMap F J) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) {A : ℝ → E →L[ℝ] G} (hA : ∀ t, A t ∈ J (γ t))
    (φ : StrongDual ℝ G) :
    φ (F (γ 1) - F (γ 0)) = ∫ t in (0 : ℝ)..1, φ (A t (deriv γ t)) := by
  have hφγ := LocallyLipschitz.comp_absolutelyContinuousOnInterval
    (φ.lipschitzWith.locallyLipschitz.comp h.locallyLipschitz) hγ
  rw [map_sub, show φ (F (γ 1)) - φ (F (γ 0)) = ((φ ∘ F) ∘ γ) 1 - ((φ ∘ F) ∘ γ) 0 from rfl,
    ← hφγ.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h.hasDerivAt_comp γ hγ] with t ht hmem
  rw [uIoc_of_le zero_le_one] at hmem
  exact (φ.hasFDerivAt.comp_hasDerivAt t (ht ⟨hmem.1.le, hmem.2⟩ (A t) (hA t))).deriv

omit [FiniteDimensional ℝ E] in
/-- **The mean value inequality for conservative mappings**: if every `A ∈ J z` has norm at most
`C` at the points `z` of the segment `[x, y]`, then `‖F y - F x‖ ≤ C ‖y - x‖`. This bounds a
network by its backpropagation Jacobians, including the values chosen at kinks. -/
theorem IsConservativeMap.norm_sub_le (h : IsConservativeMap F J) {x y : E} {C : ℝ}
    (hC : ∀ z ∈ segment ℝ x y, ∀ A ∈ J z, ‖A‖ ≤ C) : ‖F y - F x‖ ≤ C * ‖y - x‖ := by
  by_cases hxy : F y - F x = 0
  · rw [hxy, norm_zero]
    obtain ⟨A, hA⟩ := h.nonempty x
    exact mul_nonneg ((norm_nonneg A).trans (hC x (left_mem_segment ℝ x y) A hA))
      (norm_nonneg _)
  obtain ⟨φ, hφ1, hφ⟩ := exists_dual_vector ℝ (F y - F x) (norm_ne_zero_iff.2 hxy)
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ : AbsolutelyContinuousOnInterval γ 0 1 := absolutelyContinuousOnInterval_add_smul _ _ 0 1
  have hφγ := LocallyLipschitz.comp_absolutelyContinuousOnInterval
    (φ.lipschitzWith.locallyLipschitz.comp h.locallyLipschitz) hγ
  have e : ‖F y - F x‖ = ((φ ∘ F) ∘ γ) 1 - ((φ ∘ F) ∘ γ) 0 := by
    simp only [Function.comp_apply, γ, one_smul, zero_smul, add_zero, add_sub_cancel, ← map_sub,
      hφ, RCLike.ofReal_real_eq_id, id]
  rw [e, ← hφγ.integral_deriv_eq_sub]
  have hb : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → ‖deriv ((φ ∘ F) ∘ γ) t‖ ≤ C * ‖y - x‖ := by
    filter_upwards [h.hasDerivAt_comp γ hγ] with t ht hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have hmem' : t ∈ Icc (0 : ℝ) 1 := ⟨hmem.1.le, hmem.2⟩
    have hz : γ t ∈ segment ℝ x y := by
      rw [segment_eq_image']
      exact ⟨t, hmem', rfl⟩
    obtain ⟨A, hA⟩ := h.nonempty (γ t)
    have hd : deriv γ t = y - x := (hasDerivAt_add_smul x (y - x) t).deriv
    have hd2 : HasDerivAt ((φ ∘ F) ∘ γ) (φ (A (y - x))) t := by
      have := φ.hasFDerivAt.comp_hasDerivAt t (ht hmem' A hA)
      rw [hd] at this
      exact this
    rw [hd2.deriv]
    calc ‖φ (A (y - x))‖ ≤ ‖φ‖ * ‖A (y - x)‖ := φ.le_opNorm _
      _ ≤ 1 * (‖A‖ * ‖y - x‖) := by rw [hφ1]; gcongr; exact A.le_opNorm _
      _ ≤ C * ‖y - x‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (hC _ hz A hA) (norm_nonneg _)
  have := intervalIntegral.norm_integral_le_of_norm_le_const_ae hb
  simp only [sub_zero, abs_one, mul_one] at this
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans this)

end Integral

/-! ### Conservative fields: integral formula, uniqueness of the potential, Theorem 1 -/

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}
  {D : E → Set E}

/-- **The integral formula** [BoltePauwels2021, Definition 2, (4)][BoltePauwels2021]: along an
absolutely continuous curve `γ`, `f (γ 1) - f (γ 0) = ∫₀¹ ⟪v t, γ' t⟫ dt` for every selection
`v t ∈ D (γ t)`; no measurability of `v` is needed, since the integrand is the derivative of
`f ∘ γ` almost everywhere. -/
theorem IsConservativeField.sub_eq_integral (h : IsConservativeField f D) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) {v : ℝ → E} (hv : ∀ t, v t ∈ D (γ t)) :
    f (γ 1) - f (γ 0) = ∫ t in (0 : ℝ)..1, ⟪v t, deriv γ t⟫_ℝ := by
  have hfγ := LocallyLipschitz.comp_absolutelyContinuousOnInterval h.locallyLipschitz hγ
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
  have hγ : AbsolutelyContinuousOnInterval γ 0 1 := absolutelyContinuousOnInterval_add_smul _ _ 0 1
  have hh := (LocallyLipschitz.comp_absolutelyContinuousOnInterval hf.locallyLipschitz hγ).sub
    (LocallyLipschitz.comp_absolutelyContinuousOnInterval hg.locallyLipschitz hγ)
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

section AeGradient

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The chain rule of a conservative field along curves on any interval.** -/
theorem IsConservativeField.ae_hasDerivAt_comp_uIcc (h : IsConservativeField f D) {γ : ℝ → E}
    {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∀ᵐ t, t ∈ uIcc a b → ∀ v ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪v, deriv γ t⟫_ℝ t := by
  filter_upwards [(isConservativeField_iff_isConservativeMap.1 h).ae_hasDerivAt_comp_uIcc hγ]
    with t ht hmem v hv
  exact ht hmem _ ⟨v, hv, rfl⟩

/-- **Conservative fields are gradients almost everywhere**
[BoltePauwels2021, Theorem 1][BoltePauwels2021]: for almost every `x`, every `v ∈ D x` is the
gradient of `f` at `x`. -/
theorem IsConservativeField.ae_hasGradientAt (h : IsConservativeField f D) :
    ∀ᵐ x ∂μ, ∀ v ∈ D x, HasGradientAt f v x := by
  filter_upwards [(isConservativeField_iff_isConservativeMap.1 h).ae_hasFDerivAt μ] with x hx v hv
  exact hasGradientAt_iff_hasFDerivAt.2 (hx _ ⟨v, hv, rfl⟩)

/-- **A conservative field is `{∇f}` almost everywhere** [BoltePauwels2021, Theorem
1][BoltePauwels2021]. -/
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

/-- **The derivative of a `C¹` map is a conservative mapping**. [BoltePauwels2021, Remark 3
(b)][BoltePauwels2021] says this for differentiable functions; continuity of the derivative is
needed here for the closed graph. -/
theorem isConservativeMap_fderiv (hF : ContDiff ℝ 1 F) :
    IsConservativeMap F (fun x ↦ {fderiv ℝ F x}) where
  nonempty _ := singleton_nonempty _
  isClosed_graph := by
    simp only [mem_singleton_iff]
    exact isClosed_eq continuous_snd ((hF.continuous_fderiv one_ne_zero).comp continuous_fst)
  locallyBounded x := by
    refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩
    rw [← image_eq_iUnion]
    exact ((isCompact_closedBall x 1).image (hF.continuous_fderiv one_ne_zero)).isBounded
  locallyLipschitz := hF.locallyLipschitz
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {D : E → Set E}

/-- **Clarke's generalized gradient of a regular function is a conservative field**
[BoltePauwels2021, Proposition 2 (ii)][BoltePauwels2021]: for `f` locally Lipschitz and Clarke
regular at every point, `∂_C f` is conservative for `f`. -/
theorem isConservativeField_clarkeSubdifferential_of_clarkeRegularAt (hf : LocallyLipschitz f)
    (hr : ∀ x, ClarkeRegularAt f x) : IsConservativeField f (clarkeSubdifferential f) where
  toIsLocallyBoundedClosedGraph := isLocallyBoundedClosedGraph_clarkeSubdifferential hf
  locallyLipschitz := hf
  hasDerivAt_comp γ hγ := by
    filter_upwards [AbsolutelyContinuousOnInterval.ae_hasDerivAt hγ,
      (LocallyLipschitz.comp_absolutelyContinuousOnInterval hf hγ).ae_differentiableAt]
      with t h1 h2 hmem u hu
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

/-- **The gradient of a `C¹` function is a conservative field**. [BoltePauwels2021, Remark 3
(b)][BoltePauwels2021] says this for differentiable functions; continuity of the gradient is needed
here for the closed graph. -/
theorem isConservativeField_gradient (hf : ContDiff ℝ 1 f) :
    IsConservativeField f (fun x ↦ {∇ f x}) :=
  (isConservativeField_clarkeSubdifferential_of_clarkeRegularAt hf.locallyLipschitz
    fun _ ↦ clarkeRegularAt_of_contDiffAt hf.contDiffAt).congr
    fun _ ↦ clarkeSubdifferential_eq_singleton_of_contDiffAt hf.contDiffAt

/-- The chain rule for a set-valued map that is the gradient outside a countable set `K`, whatever
its values on `K`: along a curve, almost every time at which the curve sits at a point of `K` has
velocity `0` (`ConvexAnalysis.ae_eq_zero_of_hasFDerivAt_of_mem`). -/
theorem ae_hasDerivAt_comp_of_countable (hf : LocallyLipschitz f) {K : Set E} (hK : K.Countable)
    (hD : ∀ x ∉ K, ∀ v ∈ D x, HasGradientAt f v x) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → ∀ v ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪v, deriv γ t⟫_ℝ t := by
  filter_upwards [AbsolutelyContinuousOnInterval.ae_hasDerivAt hγ,
    (LocallyLipschitz.comp_absolutelyContinuousOnInterval hf hγ).ae_differentiableAt,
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

/-- **Fields that are gradients outside a countable set**: if `f` is locally Lipschitz, `D` has
nonempty values, a closed graph and is locally bounded, and every `v ∈ D x` is the gradient of `f`
at `x` outside a countable set `K`, then `D` is conservative for `f`, whatever its values on
`K`. -/
theorem isConservativeField_of_countable (hf : LocallyLipschitz f) {K : Set E} (hK : K.Countable)
    (hD : IsLocallyBoundedClosedGraph D) (hgrad : ∀ x ∉ K, ∀ v ∈ D x, HasGradientAt f v x) :
    IsConservativeField f D :=
  ⟨hD, hf, fun _ hγ ↦ ae_hasDerivAt_comp_of_countable hf hK hgrad hγ⟩

end ExamplesField

/-! ### ReLU, and a field that is not locally bounded -/

section Relu

/-- **A conservative field of ReLU** `t ↦ max t 0` with a value `s` at the kink: `{0}` for `t < 0`,
`{1}` for `t > 0`, and at `0` the interval `[min s 0, max s 1]`, the convex hull of `0`, `1` and
`s`. A closed graph forces `0` and `1` into the value at the kink (so the choices `D(0) = {0}`
and `D(0) = [0, 1]` that [BoltePauwels2021, Section 5.2][BoltePauwels2021] mentions for `|·|`
have no closed graph); the field is conservative for every `s`
(`ConvexAnalysis.isConservativeField_relu`), and contains the choice `reluDeriv s` of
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
    (countable_singleton (0 : ℝ)) ⟨fun t ↦ ⟨_, reluDeriv_mem_reluField s t⟩, ?_, ?_⟩ ?_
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
    exact ((((isClosed_le continuous_fst continuous_const).inter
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

/-- A field of the zero function on `ℝ` that satisfies the chain rule but is not locally bounded:
`{0, n + 1}` at `1 / (n + 1)` and `{0}` elsewhere. -/
def spikeField (x : ℝ) : Set ℝ :=
  insert 0 {y | ∃ n : ℕ, x = 1 / ((n : ℝ) + 1) ∧ y = (n : ℝ) + 1}

/-- The values of the spike field are nonempty and finite, hence compact. -/
theorem isCompact_spikeField (x : ℝ) : IsCompact (spikeField x) := by
  refine ((Set.toFinite ({0, 1 / x} : Set ℝ)).subset ?_).isCompact
  rintro y (rfl | ⟨n, rfl, rfl⟩)
  · exact mem_insert_self _ _
  · refine mem_insert_of_mem _ (mem_singleton_iff.2 ?_)
    field_simp

/-- The spike field has a closed graph. -/
theorem isClosed_graph_spikeField : IsClosed {p : ℝ × ℝ | p.2 ∈ spikeField p.1} := by
  have hR : IsClosed (range fun n : ℕ ↦ (n : ℝ) + 1) := by
    have e : (range fun n : ℕ ↦ (n : ℝ) + 1) = (fun x ↦ x + 1) '' range ((↑) : ℕ → ℝ) := by
      rw [← range_comp]
      rfl
    rw [e]
    exact (Homeomorph.addRight (1 : ℝ)).isClosedMap _ Nat.isClosedEmbedding_coe_real.isClosed_range
  have e : {p : ℝ × ℝ | p.2 ∈ spikeField p.1} =
      {p | p.2 = 0} ∪ ({p | p.1 * p.2 = 1} ∩ Prod.snd ⁻¹' range fun n : ℕ ↦ (n : ℝ) + 1) := by
    ext ⟨x, y⟩
    simp only [spikeField, mem_ofPred_eq, mem_insert_iff, mem_union, mem_inter_iff, mem_preimage,
      mem_range]
    constructor
    · rintro (rfl | ⟨n, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨by field_simp, n, rfl⟩
    · rintro (h | ⟨hxy, n, rfl⟩)
      · exact Or.inl h
      · refine Or.inr ⟨n, ?_, rfl⟩
        field_simp
        linarith
  rw [e]
  exact (isClosed_eq continuous_snd continuous_const).union
    ((isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
      (hR.preimage continuous_snd))

/-- The spike field is `{0}` at `0`. -/
theorem spikeField_zero : spikeField 0 = {0} := by
  ext y
  simp only [spikeField, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun h ↦ h.elim id fun ⟨n, hn, _⟩ ↦ ?_, Or.inl⟩
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact absurd hn this.ne

/-- The spike field satisfies the chain rule of a conservative field for the zero function: the
curve can sit at the points `1 / (n + 1)` only with velocity `0` almost everywhere. -/
theorem ae_hasDerivAt_comp_spikeField {γ : ℝ → ℝ} (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → ∀ v ∈ spikeField (γ t),
      HasDerivAt ((fun _ ↦ (0 : ℝ)) ∘ γ) ⟪v, deriv γ t⟫_ℝ t := by
  refine ae_hasDerivAt_comp_of_countable (LipschitzWith.const (0 : ℝ)).locallyLipschitz
    (countable_range fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun x hx v hv ↦ ?_) hγ
  rcases hv with rfl | ⟨n, rfl, rfl⟩
  · exact (hasDerivAt_const x (0 : ℝ)).hasGradientAt'
  · exact absurd ⟨n, rfl⟩ hx

/-- **The spike field is not locally bounded** at `0`; so it is not a conservative field in the
sense of `ConvexAnalysis.IsConservativeField`, although it has a closed graph, nonempty compact
values and satisfies the chain rule (and so has vanishing circulations,
[BoltePauwels2021, Definition 1][BoltePauwels2021]:
`ConvexAnalysis.isCirculationConservative_spikeField`). -/
theorem not_locallyBounded_spikeField :
    ¬∃ U ∈ 𝓝 (0 : ℝ), Bornology.IsBounded (⋃ y ∈ U, spikeField y) := by
  rintro ⟨U, hU, hB⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hB
  have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ∈ U :=
    tendsto_one_div_add_atTop_nhds_zero_nat hU
  have h2 : ∀ᶠ n : ℕ in atTop, C < (n : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_gt_atTop C
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have := hC ((n : ℝ) + 1) (mem_iUnion₂.2 ⟨_, hn1, mem_insert_of_mem _ ⟨n, rfl, rfl⟩⟩)
  rw [Real.norm_of_nonneg (by positivity)] at this
  linarith

/-- The spike field is not a conservative field of the zero function. -/
theorem not_isConservativeField_spikeField :
    ¬IsConservativeField (fun _ : ℝ ↦ (0 : ℝ)) spikeField :=
  fun h ↦ not_locallyBounded_spikeField (h.locallyBounded 0)

end Relu

/-! ### Calculus: sums, pairs and the chain rule -/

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
  toIsLocallyBoundedClosedGraph :=
    (h₂.toIsLocallyBoundedClosedGraph.comp_continuous h₁.locallyLipschitz.continuous).image2
      h₁.toIsLocallyBoundedClosedGraph _ (continuous_fst.clm_comp continuous_snd)
  locallyLipschitz := h₂.locallyLipschitz.comp h₁.locallyLipschitz
  hasDerivAt_comp γ hγ := by
    have hγ₁ := LocallyLipschitz.comp_absolutelyContinuousOnInterval h₁.locallyLipschitz hγ
    filter_upwards [h₁.hasDerivAt_comp γ hγ, h₂.hasDerivAt_comp _ hγ₁] with t ht₁ ht₂ hmem C hC
    obtain ⟨B, hB, A, hA, rfl⟩ := hC
    have e := (ht₁ hmem A hA).deriv
    have h := ht₂ hmem B hB
    rw [e] at h
    exact h

/-- **The sum of conservative mappings is conservative** for the sum; [BoltePauwels2021,
Corollary 4][BoltePauwels2021] states this for fields. -/
theorem IsConservativeMap.add {F₁ F₂ : E → G} {J₁ J₂ : E → Set (E →L[ℝ] G)}
    (h₁ : IsConservativeMap F₁ J₁) (h₂ : IsConservativeMap F₂ J₂) :
    IsConservativeMap (F₁ + F₂) (fun x ↦ J₁ x + J₂ x) where
  toIsLocallyBoundedClosedGraph := by
    have h := h₁.toIsLocallyBoundedClosedGraph.image2 h₂.toIsLocallyBoundedClosedGraph (· + ·)
      continuous_add
    simpa only [image2_add] using h
  locallyLipschitz := h₁.locallyLipschitz.add h₂.locallyLipschitz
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
  toIsLocallyBoundedClosedGraph :=
    h₁.toIsLocallyBoundedClosedGraph.image2 h₂.toIsLocallyBoundedClosedGraph _
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous
  locallyLipschitz := h₁.locallyLipschitz.prodMk h₂.locallyLipschitz
  hasDerivAt_comp γ hγ := by
    filter_upwards [h₁.hasDerivAt_comp γ hγ, h₂.hasDerivAt_comp γ hγ] with t ht₁ ht₂ hmem C hC
    obtain ⟨A, hA, B, hB, rfl⟩ := hC
    exact (ht₁ hmem A hA).prodMk (ht₂ hmem B hB)

end Calculus

/-! ### Calculus of conservative fields -/

section FieldCalculus

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] {f : E → ℝ}
  {D : E → Set E}

/-- **The convex hull of a conservative field is conservative**
[BoltePauwels2021, Remark 3 (e)][BoltePauwels2021]. By Carathéodory's theorem
(`ConvexAnalysis.convexHull_eq_image_fin`) the convex hull is a continuous image of a product of
the values with a simplex. -/
theorem IsConservativeField.isConservativeField_convexHull (h : IsConservativeField f D) :
    IsConservativeField f (fun x ↦ _root_.convexHull ℝ (D x)) where
  toIsLocallyBoundedClosedGraph := by
    set N := Module.finrank ℝ E + 1
    set Δ : Set (Fin N → ℝ) := univ.pi (fun _ ↦ Icc 0 1) ∩ {w | ∑ j, w j = 1}
    have hΔ : IsCompact Δ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const)
    have hΔne : Δ.Nonempty := ⟨fun j ↦ if j = 0 then 1 else 0, fun j _ ↦ by
      by_cases hj : j = 0 <;> simp [hj], by simp⟩
    have h1 := (IsLocallyBoundedClosedGraph.const (X := E) hΔne hΔ.isClosed hΔ.isBounded).image2
      (IsLocallyBoundedClosedGraph.pi fun _ : Fin N ↦ h.toIsLocallyBoundedClosedGraph)
      (fun w z ↦ ∑ j, w j • z j) (continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp continuous_fst).smul ((continuous_apply j).comp continuous_snd))
    have e : (fun x ↦ _root_.convexHull ℝ (D x)) = fun x ↦
        image2 (fun w z ↦ ∑ j, w j • z j) Δ (univ.pi fun _ : Fin N ↦ D x) := by
      funext x
      rw [convexHull_eq_image_fin (h.nonempty x), ← image_uncurry_prod]
      rfl
    rw [e]
    exact h1
  locallyLipschitz := h.locallyLipschitz
  hasDerivAt_comp γ hγ := h.ae_hasDerivAt_comp_convexHull hγ

/-- **The sum of conservative fields is conservative** for the sum
[BoltePauwels2021, Corollary 4][BoltePauwels2021]. -/
theorem IsConservativeField.add {g : E → ℝ} {D₁ D₂ : E → Set E}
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

/-- **The outer chain rule**: if `J` is a conservative mapping for `N : E → G` and `Dℓ` a
conservative field for `ℓ : G → ℝ`, then the vectors `A† g`, `A ∈ J x`, `g ∈ Dℓ (N x)`, form a
conservative field for `ℓ ∘ N`. [BoltePauwels2021, Lemma 6][BoltePauwels2021] states this for
`J` built row by row from conservative fields of the coordinates of `N`; here `J` is any
conservative mapping (Lemma 5 with Remark 7). Reverse mode automatic differentiation computes
such vector–Jacobian products. -/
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
  toIsLocallyBoundedClosedGraph := isLocallyBoundedClosedGraph_clarkeSubdifferential
    h.locallyLipschitz
  locallyLipschitz := h.locallyLipschitz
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

/-- **Clarke's generalized gradient is conservative for `f` if it is conservative at all**
[BoltePauwels2021, Corollary 2, (ii) ⇒ (i)][BoltePauwels2021]: if `∂_C f` is a conservative field
for some `g`, then `f - g` is constant, so `∂_C f` is a conservative field for `f`. Bolte and
Pauwels prove this with a chain rule from the literature on "fonctions saines"; here it follows
from `ConvexAnalysis.IsConservativeField.ae_hasGradientAt` and Rademacher's theorem: `∇g = ∇f`
almost everywhere. -/
theorem IsConservativeField.of_clarkeSubdifferential {g : E → ℝ} (hf : LocallyLipschitz f)
    (hg : IsConservativeField g (clarkeSubdifferential f)) :
    IsConservativeField f (clarkeSubdifferential f) := by
  borelize E
  have h0 : ∀ᵐ x ∂(Measure.addHaar : Measure E), HasFDerivAt (g - f) (0 : E →L[ℝ] ℝ) x := by
    filter_upwards [hg.ae_hasGradientAt Measure.addHaar,
      LocallyLipschitz.ae_differentiableAt Measure.addHaar hf] with x hx hd
    have h1 := hx _ (gradient_mem_clarkeSubdifferential hd)
    simpa using (hasGradientAt_iff_hasFDerivAt.1 h1).sub hd.hasGradientAt
  have hc := eq_of_ae_hasFDerivAt_zero Measure.addHaar (hg.locallyLipschitz.sub hf) h0
  have e : f = fun x ↦ g x - (g 0 - f 0) := by
    funext x
    have := hc x 0
    change g x - f x = g 0 - f 0 at this
    linarith
  refine ⟨hg.toIsLocallyBoundedClosedGraph, hf, fun γ hγ ↦ ?_⟩
  filter_upwards [hg.hasDerivAt_comp γ hγ] with t ht hmem v hv
  have e' : f ∘ γ = fun t ↦ (g ∘ γ) t - (g 0 - f 0) := by
    funext t
    exact congrFun e (γ t)
  rw [e']
  exact (ht hmem v hv).sub_const _

/-- **Characterization of path differentiable functions**
[BoltePauwels2021, Corollary 2][BoltePauwels2021], (i) ⇔ (iii): `f` is path differentiable
iff `∂_C f` is a conservative field for `f`, that is, iff the chain rule
`(f ∘ γ)' = ⟪v, γ'⟫` holds for all `v ∈ ∂_C f (γ t)` along absolutely continuous curves. -/
theorem pathDifferentiable_iff_isConservativeField_clarkeSubdifferential :
    PathDifferentiable f ↔ IsConservativeField f (clarkeSubdifferential f) :=
  ⟨fun ⟨_, h⟩ ↦ h.isConservativeField_clarkeSubdifferential, fun h ↦ ⟨_, h⟩⟩

/-- **Characterization of path differentiable functions**
[BoltePauwels2021, Corollary 2][BoltePauwels2021], (i) ⇔ (ii): a locally Lipschitz `f` is path
differentiable iff `∂_C f` is a conservative field (for some potential). -/
theorem pathDifferentiable_iff_exists_isConservativeField_clarkeSubdifferential
    (hf : LocallyLipschitz f) :
    PathDifferentiable f ↔ ∃ g, IsConservativeField g (clarkeSubdifferential f) :=
  ⟨fun h ↦ ⟨f, pathDifferentiable_iff_isConservativeField_clarkeSubdifferential.1 h⟩,
    fun ⟨_, hg⟩ ↦ ⟨_, hg.of_clarkeSubdifferential hf⟩⟩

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

/-- A convex function is path differentiable [BoltePauwels2021, Proposition 2
(i)][BoltePauwels2021]. -/
theorem PathDifferentiable.of_convexOn (hf : ConvexOn ℝ univ f) : PathDifferentiable f :=
  ⟨_, isConservativeField_subdifferential_of_convexOn hf⟩

/-- A `C¹` function is path differentiable. -/
theorem PathDifferentiable.of_contDiff (hf : ContDiff ℝ 1 f) : PathDifferentiable f :=
  ⟨_, isConservativeField_gradient hf⟩

/-- The negative of a path differentiable function is path differentiable; with
`ConvexAnalysis.PathDifferentiable.of_convexOn` and
`ConvexAnalysis.PathDifferentiable.of_clarkeRegularAt` this covers concave functions and
functions whose negative is regular [BoltePauwels2021, Proposition 2 (i),
(ii)][BoltePauwels2021]. -/
theorem PathDifferentiable.neg (hf : PathDifferentiable f) : PathDifferentiable (-f) :=
  let ⟨_, h⟩ := hf
  ⟨_, h.neg⟩

end ClarkeField

/-! ### Backpropagation returns elements of a conservative Jacobian -/

section Separable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The conservative Jacobian of a separable activation**: if `D i` is a conservative field of
the scalar activation `σ i` for every `i`, then the diagonal maps `diag d` with `d i ∈ D i (x i)`
form a conservative mapping for `x ↦ (σ i (x i))ᵢ` (a case of componentwise aggregation,
[BoltePauwels2021, Lemma 3][BoltePauwels2021]). -/
theorem isConservativeMap_separableActivation {σ : ι → ℝ → ℝ} {D : ι → ℝ → Set ℝ}
    (hD : ∀ i, IsConservativeField (σ i) (D i)) :
    IsConservativeMap (separableActivation σ) (fun x ↦
      (fun d ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) '' univ.pi fun i ↦ D i (x i))
    where
  toIsLocallyBoundedClosedGraph :=
    (IsLocallyBoundedClosedGraph.pi fun i ↦ (hD i).toIsLocallyBoundedClosedGraph.comp_continuous
      (PiLp.continuous_apply 2 _ i)).image _ continuous_toEuclideanCLM_diagonal
  locallyLipschitz := locallyLipschitz_separableActivation fun i ↦ (hD i).locallyLipschitz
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

/-- **Backpropagation computes a conservative Jacobian**: if `D k i` is a conservative field of
the activation `σ k i` for every neuron of the first `n` layers, then the backpropagation
Jacobians form a conservative mapping for the network of `n` layers. This is the special case of
[BoltePauwels2021, Theorem 8][BoltePauwels2021] for layered networks, vector-valued, and the
conservativity part of [BoltePauwels2021, Corollary 6][BoltePauwels2021], which needs no
definability. -/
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

/-- **Backpropagation Jacobians are the derivative almost everywhere**: if `D k i` is a
conservative field of the activation `σ k i`, then for almost every input `x` every
backpropagation Jacobian at `x` is the derivative of the network, with one exceptional set for
all choices. This is [BoltePauwels2021, Theorem 1][BoltePauwels2021] applied to [BoltePauwels2021,
Theorem 8][BoltePauwels2021] (`ConvexAnalysis.isConservativeMap_backpropJacobians`), which needs no
definability; under definability [BoltePauwels2021, Corollaries 5, 6][BoltePauwels2021] describe the
exceptional set as a finite union of manifolds of dimension `< d`. -/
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

/-- **Backpropagation of a loss returns an element of a conservative field**: for a loss `ℓ` with
a conservative field `Dℓ` and conservative fields `D k i` of the activations, the vectors `A† g`,
`A` a backpropagation Jacobian at `x` and `g ∈ Dℓ (N x)`, form a conservative field of
`ℓ ∘ N` for the network `N` (the loss form of [BoltePauwels2021, Corollary 6][BoltePauwels2021]),
and reverse mode with a chosen `σ' k i t ∈ D k i t` returns one of them
(`ConvexAnalysis.adjoint_backprop_mem_lossField`). -/
theorem isConservativeField_comp_layeredNetwork {n : ℕ}
    (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i)) {ℓ : EuclideanSpace ℝ (ι n) → ℝ}
    {Dℓ : EuclideanSpace ℝ (ι n) → Set (EuclideanSpace ℝ (ι n))} (hℓ : IsConservativeField ℓ Dℓ) :
    IsConservativeField (ℓ ∘ layeredNetwork W b (fun k ↦ separableActivation (σ k)) n)
      (fun x ↦ image2 (fun g A ↦ ContinuousLinearMap.adjoint A g)
        (Dℓ (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n x))
        (backpropJacobians W b σ D n x)) :=
  (isConservativeMap_backpropJacobians hD).isConservativeField_comp hℓ

/-- Reverse mode returns an element of the conservative field of the loss: with
`σ' k i t ∈ D k i t` and `g ∈ Dℓ (N x)` (for example `g = ∇ℓ (N x)` for a `C¹` loss),
`(backprop W b σ σ' n x)† g` lies in the field of
`ConvexAnalysis.isConservativeField_comp_layeredNetwork`. -/
theorem adjoint_backprop_mem_lossField {n : ℕ} (hσ' : ∀ k < n, ∀ i t, σ' k i t ∈ D k i t)
    {Dℓ : EuclideanSpace ℝ (ι n) → Set (EuclideanSpace ℝ (ι n))} (x : EuclideanSpace ℝ (ι 0))
    {g : EuclideanSpace ℝ (ι n)}
    (hg : g ∈ Dℓ (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n x)) :
    ContinuousLinearMap.adjoint (backprop W b σ σ' n x) g ∈
      image2 (fun g A ↦ ContinuousLinearMap.adjoint A g)
        (Dℓ (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n x))
        (backpropJacobians W b σ D n x) :=
  mem_image2_of_mem hg (backprop_mem_backpropJacobians hσ' x)

/-- **Reverse mode returns the gradient of the loss almost everywhere**, for every choice in
conservative fields: `(backprop W b σ σ' n x)† g` is the gradient of `ℓ ∘ N` at almost every
`x`, for every selection `g x ∈ Dℓ (N x)`. -/
theorem ae_hasGradientAt_comp_layeredNetwork_of_isConservativeField
    (μ : Measure (EuclideanSpace ℝ (ι 0))) [μ.IsAddHaarMeasure] {n : ℕ}
    (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i))
    (hσ' : ∀ k < n, ∀ i t, σ' k i t ∈ D k i t) {ℓ : EuclideanSpace ℝ (ι n) → ℝ}
    {Dℓ : EuclideanSpace ℝ (ι n) → Set (EuclideanSpace ℝ (ι n))} (hℓ : IsConservativeField ℓ Dℓ)
    {g : EuclideanSpace ℝ (ι 0) → EuclideanSpace ℝ (ι n)}
    (hg : ∀ x, g x ∈ Dℓ (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n x)) :
    ∀ᵐ x ∂μ, HasGradientAt (ℓ ∘ layeredNetwork W b (fun k ↦ separableActivation (σ k)) n)
      (ContinuousLinearMap.adjoint (backprop W b σ σ' n x) (g x)) x := by
  filter_upwards [(isConservativeField_comp_layeredNetwork hD hℓ).ae_hasGradientAt μ] with x hx
  exact hx _ (adjoint_backprop_mem_lossField hσ' x (hg x))

/-- **The integral formula for a network loss**: along an absolutely continuous curve `γ` of
inputs, the change of the loss is the integral of the reverse-mode outputs,
`ℓ (N (γ 1)) - ℓ (N (γ 0)) = ∫₀¹ ⟪(backprop W b σ σ' n (γ t))† (g t), γ' t⟫ dt`, for every choice
in conservative fields, with `g t ∈ Dℓ (N (γ t))` [BoltePauwels2021, (20)][BoltePauwels2021]. -/
theorem comp_layeredNetwork_sub_eq_integral {n : ℕ}
    (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i))
    (hσ' : ∀ k < n, ∀ i t, σ' k i t ∈ D k i t) {ℓ : EuclideanSpace ℝ (ι n) → ℝ}
    {Dℓ : EuclideanSpace ℝ (ι n) → Set (EuclideanSpace ℝ (ι n))} (hℓ : IsConservativeField ℓ Dℓ)
    {γ : ℝ → EuclideanSpace ℝ (ι 0)} (hγ : AbsolutelyContinuousOnInterval γ 0 1)
    {g : ℝ → EuclideanSpace ℝ (ι n)}
    (hg : ∀ t, g t ∈ Dℓ (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n (γ t))) :
    ℓ (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n (γ 1)) -
        ℓ (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n (γ 0)) =
      ∫ t in (0 : ℝ)..1,
        ⟪ContinuousLinearMap.adjoint (backprop W b σ σ' n (γ t)) (g t), deriv γ t⟫_ℝ :=
  (isConservativeField_comp_layeredNetwork hD hℓ).sub_eq_integral hγ fun t ↦
    adjoint_backprop_mem_lossField hσ' (γ t) (hg t)

/-- **Backpropagation with ReLU computes a conservative Jacobian**: for a ReLU network the
backpropagation Jacobians with the field `reluField s` of every neuron form a conservative
mapping, for every value `s` at the kink. -/
theorem isConservativeMap_backpropJacobians_relu (s : ℝ) (n : ℕ) :
    IsConservativeMap (layeredNetwork W b (fun _ ↦ separableActivation fun _ t ↦ max t 0) n)
      (backpropJacobians W b (fun _ _ t ↦ max t 0) (fun _ _ ↦ reluField s) n) :=
  isConservativeMap_backpropJacobians fun _ _ _ ↦ isConservativeField_relu s

/-- Backpropagation through a ReLU network with `relu' 0 = s` returns a backpropagation Jacobian
of the ReLU field `reluField s`. -/
theorem backprop_relu_mem_backpropJacobians (s : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (ι 0)) :
    backprop W b (fun _ _ t ↦ max t 0) (fun _ _ ↦ reluDeriv s) n x ∈
      backpropJacobians W b (fun _ _ t ↦ max t 0) (fun _ _ ↦ reluField s) n x :=
  backprop_mem_backpropJacobians (fun _ _ _ t ↦ reluDeriv_mem_reluField s t) x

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

/-- The backpropagation Jacobians of `x ↦ relu x - relu (-x)` with the fields `activationField s`
form a conservative mapping of the network (which is the identity). -/
theorem isConservativeMap_backpropJacobians (s : ℝ) :
    IsConservativeMap
      (layeredNetwork weight (fun _ ↦ 0) (fun k ↦ separableActivation (activation k)) 2)
      (backpropJacobians weight (fun _ ↦ 0) activation (activationField s) 2) :=
  ConvexAnalysis.isConservativeMap_backpropJacobians fun k _ i ↦
    isConservativeField_activationField s k i

/-- **Backpropagation through `x ↦ relu x - relu (-x)` returns an element of a conservative
Jacobian**: for every `s`, the output `2 s • id` at `0` with `relu' 0 = s` is a backpropagation
Jacobian of the fields `activationField s`, although the network is the identity and `2 s • id`
is its derivative only for `s = 1 / 2` (`ConvexAnalysis.ReluSubReluNeg.backprop_eq_fderiv_iff`).
-/
theorem two_mul_smul_id_mem_backpropJacobians (s : ℝ) :
    (2 * s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) ∈
      backpropJacobians weight (fun _ ↦ 0) activation (activationField s) 2 0 := by
  rw [← backprop_eq]
  exact ConvexAnalysis.backprop_mem_backpropJacobians
    (fun k _ i t ↦ activationDeriv_mem_activationField s k i t) 0

/-- The loss field of `v ↦ v 0` after `x ↦ relu x - relu (-x)`: the vectors `A† e₀` over the
backpropagation Jacobians `A`. -/
noncomputable def lossField (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Set (EuclideanSpace ℝ (Fin 1)) :=
  (fun A ↦ ContinuousLinearMap.adjoint A (EuclideanSpace.single 0 1)) ''
    backpropJacobians weight (fun _ ↦ 0) activation (activationField s) 2 x

/-- The loss field is a conservative field of `ℓ ∘ network` for `ℓ v = v 0` (the outer chain rule,
`ConvexAnalysis.IsConservativeMap.isConservativeField_comp`). -/
theorem isConservativeField_lossField (s : ℝ) :
    IsConservativeField ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘
      layeredNetwork weight (fun _ ↦ 0) (fun k ↦ separableActivation (activation k)) 2)
      (lossField s) := by
  have hℓ : IsConservativeField (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (fun _ ↦ {EuclideanSpace.single 0 1}) :=
    (isConservativeField_gradient
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).congr
      fun y ↦ congrArg _ (hasGradientAt_apply_zero y).gradient
  exact ((isConservativeMap_backpropJacobians s).isConservativeField_comp hℓ).congr
    fun x ↦ image2_singleton_left

/-- **The output of reverse mode lies in a conservative field but not in Clarke's generalized
gradient**: for the loss `ℓ v = v 0` after `x ↦ relu x - relu (-x)`, the output `2 s e₀` of
backpropagation with `relu' 0 = s` lies in the conservative field `lossField s` at `0` for every
`s`, while `∂_C (ℓ ∘ network) 0 = {e₀}` contains it only for `s = 1 / 2`
(`ConvexAnalysis.ReluSubReluNeg.adjoint_backprop_mem_clarkeSubdifferential_iff`). -/
theorem two_mul_smul_single_mem_lossField (s : ℝ) :
    (2 * s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ lossField s 0 := by
  rw [← (adjoint_backprop_mem_clarkeSubdifferential_iff s).1]
  exact mem_image_of_mem _ (ConvexAnalysis.backprop_mem_backpropJacobians
    (fun k _ i t ↦ activationDeriv_mem_activationField s k i t) 0)

end ReluSubReluNeg

/-! ### Backpropagation in a parameter -/

section ParamNetwork

universe u

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P → EuclideanSpace ℝ (ι 0)}
  {A : ∀ k, P → EuclideanSpace ℝ (ι k) → EuclideanSpace ℝ (ι (k + 1))}
  {σ σ' : ∀ k, ι (k + 1) → ℝ → ℝ} {D : ∀ n, ι (n + 1) → ℝ → Set ℝ}

/-- **The chain-rule Jacobians in a parameter** `p` of the network `paramNetwork x A σ`, for sets
`Jx p` of Jacobians of the input `x`, `JA k q` of the pre-activation maps `(p, v) ↦ A k p v` and
`D k i t` of derivatives of the activations: `Jx p` for `n = 0`, and
`diag d ∘ B ∘ (id, J)` with `d i ∈ D n i (y_n i)`, `B ∈ JA n (p, z n p)` and `J` a Jacobian of
the first `n` layers. -/
noncomputable def paramJacobians (x : P → EuclideanSpace ℝ (ι 0))
    (A : ∀ k, P → EuclideanSpace ℝ (ι k) → EuclideanSpace ℝ (ι (k + 1)))
    (σ : ∀ k, ι (k + 1) → ℝ → ℝ) (Jx : P → Set (P →L[ℝ] EuclideanSpace ℝ (ι 0)))
    (JA : ∀ k, P × EuclideanSpace ℝ (ι k) → Set (P × EuclideanSpace ℝ (ι k) →L[ℝ]
      EuclideanSpace ℝ (ι (k + 1))))
    (D : ∀ n, ι (n + 1) → ℝ → Set ℝ) : ∀ n, P → Set (P →L[ℝ] EuclideanSpace ℝ (ι n))
  | 0 => Jx
  | n + 1 => fun p ↦ image2 (fun Δ C ↦ Δ.comp C)
      ((fun d ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) ''
        univ.pi fun i ↦ D n i (paramPreactivation x A σ n p i))
      (image2 (fun B J ↦ B.comp ((ContinuousLinearMap.id ℝ P).prod J))
        (JA n (p, paramNetwork x A σ n p)) (paramJacobians x A σ Jx JA D n p))

/-- **The backpropagation Jacobians in a parameter**: `ConvexAnalysis.paramJacobians` with the
derivatives of the smooth parts, `Jx p = {x' p}` and `JA k q = {(uncurry (A k))' q}`. -/
noncomputable def paramBackpropJacobians (x : P → EuclideanSpace ℝ (ι 0))
    (A : ∀ k, P → EuclideanSpace ℝ (ι k) → EuclideanSpace ℝ (ι (k + 1)))
    (σ : ∀ k, ι (k + 1) → ℝ → ℝ) (D : ∀ n, ι (n + 1) → ℝ → Set ℝ) :
    ∀ n, P → Set (P →L[ℝ] EuclideanSpace ℝ (ι n)) :=
  paramJacobians x A σ (fun p ↦ {fderiv ℝ x p})
    (fun k q ↦ {fderiv ℝ (Function.uncurry (A k)) q}) D

/-- **Automatic differentiation in a parameter returns a backpropagation Jacobian**: with chosen
derivatives `σ' k i t ∈ D k i t`, `paramBackprop x A σ σ' n p ∈ paramBackpropJacobians x A σ D n p`.
-/
theorem paramBackprop_mem_paramBackpropJacobians {n : ℕ}
    (hσ' : ∀ k < n, ∀ i t, σ' k i t ∈ D k i t) (p : P) :
    paramBackprop x A σ σ' n p ∈ paramBackpropJacobians x A σ D n p := by
  induction n with
  | zero => exact mem_singleton_self _
  | succ n ih =>
    exact ⟨_, ⟨_, fun i _ ↦ hσ' n n.lt_succ_self i _, rfl⟩, _,
      ⟨_, rfl, _, ih fun k hk ↦ hσ' k (Nat.lt_succ_of_lt hk), rfl⟩, rfl⟩

/-- **The chain rule in a parameter**: if `Jx` is a conservative Jacobian of the input `x`, each
`JA k` one of `(p, v) ↦ A k p v`, and `D k i` a conservative field of `σ k i` for every neuron of
the first `n` layers, then `paramJacobians x A σ Jx JA D n` is a conservative Jacobian of
`p ↦ z n p`. This is the special case of [BoltePauwels2021, Theorem 8][BoltePauwels2021] for
layered networks in a parameter. -/
theorem isConservativeMap_paramJacobians [FiniteDimensional ℝ P] {n : ℕ}
    {Jx : P → Set (P →L[ℝ] EuclideanSpace ℝ (ι 0))}
    {JA : ∀ k, P × EuclideanSpace ℝ (ι k) → Set (P × EuclideanSpace ℝ (ι k) →L[ℝ]
      EuclideanSpace ℝ (ι (k + 1)))}
    (hx : IsConservativeMap x Jx) (hA : ∀ k < n, IsConservativeMap (Function.uncurry (A k)) (JA k))
    (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i)) :
    IsConservativeMap (paramNetwork x A σ n) (paramJacobians x A σ Jx JA D n) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have hn := ih (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk)) fun k hk ↦ hD k (Nat.lt_succ_of_lt hk)
    have hpair := (isConservativeMap_continuousLinearMap (ContinuousLinearMap.id ℝ P)).prodMk hn
    have hlayer := (hA n n.lt_succ_self).comp hpair
    have hsep := isConservativeMap_separableActivation (hD n n.lt_succ_self)
    refine (hsep.comp hlayer).congr fun p ↦ ?_
    ext C
    constructor
    · rintro ⟨Δ, hΔ, _, ⟨B, hB, _, ⟨_, rfl, J, hJ, rfl⟩, rfl⟩, rfl⟩
      exact ⟨Δ, hΔ, _, ⟨B, hB, J, hJ, rfl⟩, rfl⟩
    · rintro ⟨Δ, hΔ, _, ⟨B, hB, J, hJ, rfl⟩, rfl⟩
      exact ⟨Δ, hΔ, _, ⟨B, hB, _, ⟨_, rfl, J, hJ, rfl⟩, rfl⟩, rfl⟩

/-- **Automatic differentiation in a parameter computes a conservative Jacobian**: for `C¹` input
`x` and pre-activation maps `(p, v) ↦ A k p v`, the backpropagation Jacobians in the parameter
form a conservative mapping of `p ↦ z n p`, and they contain `paramBackprop x A σ σ' n p`
(`ConvexAnalysis.paramBackprop_mem_paramBackpropJacobians`). -/
theorem isConservativeMap_paramBackpropJacobians [FiniteDimensional ℝ P] {n : ℕ}
    (hx : ContDiff ℝ 1 x) (hA : ∀ k < n, ContDiff ℝ 1 (Function.uncurry (A k)))
    (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i)) :
    IsConservativeMap (paramNetwork x A σ n) (paramBackpropJacobians x A σ D n) :=
  isConservativeMap_paramJacobians (isConservativeMap_fderiv hx)
    (fun k hk ↦ isConservativeMap_fderiv (hA k hk)) hD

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

/-- **Training: backpropagation in the weights and biases computes a conservative Jacobian and
the derivative almost everywhere**: for weights `W k p`, biases `b k p` and input `x p` that are
`C¹` in a parameter `p` (for example linear, `p` the vector of all weights and biases), the
backpropagation Jacobians in `p` form a conservative mapping of
`p ↦ layeredNetwork (W · p) (b · p) σ n (x p)`, and for every choice `σ' k i t ∈ D k i t` in
conservative fields, `paramBackprop` is its derivative at almost every `p`. The analogue of
`ConvexAnalysis.ae_forall_hasFDerivAt_layeredNetwork_param`, with conservative fields in place of
countably many kinks. -/
theorem isConservativeMap_layeredNetwork_param [FiniteDimensional ℝ P] [MeasurableSpace P]
    [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure] {n : ℕ}
    {W : ∀ k, P → EuclideanSpace ℝ (ι k) →L[ℝ] EuclideanSpace ℝ (ι (k + 1))}
    {b : ∀ k, P → EuclideanSpace ℝ (ι (k + 1))}
    (hW : ∀ k < n, ContDiff ℝ 1 (W k)) (hb : ∀ k < n, ContDiff ℝ 1 (b k))
    (hx : ContDiff ℝ 1 x) (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i)) :
    IsConservativeMap (fun p ↦ layeredNetwork (fun k ↦ W k p) (fun k ↦ b k p)
        (fun k ↦ separableActivation (σ k)) n (x p))
        (paramBackpropJacobians x (fun k p v ↦ W k p v + b k p) σ D n) ∧
      ∀ᵐ p ∂μ, ∀ σ' : ∀ k, ι (k + 1) → ℝ → ℝ, (∀ k < n, ∀ i t, σ' k i t ∈ D k i t) →
        HasFDerivAt (fun p ↦ layeredNetwork (fun k ↦ W k p) (fun k ↦ b k p)
          (fun k ↦ separableActivation (σ k)) n (x p))
          (paramBackprop x (fun k p v ↦ W k p v + b k p) σ σ' n p) p := by
  have hA : ∀ k < n, ContDiff ℝ 1 (Function.uncurry fun p v ↦ W k p v + b k p) := fun k hk ↦
    (((hW k hk).comp contDiff_fst).clm_apply contDiff_snd).add ((hb k hk).comp contDiff_fst)
  have e : (fun p ↦ layeredNetwork (fun k ↦ W k p) (fun k ↦ b k p)
      (fun k ↦ separableActivation (σ k)) n (x p)) =
      paramNetwork x (fun k p v ↦ W k p v + b k p) σ n :=
    funext fun p ↦ (paramNetwork_affine W b x n p).symm
  rw [e]
  exact ⟨isConservativeMap_paramBackpropJacobians hx hA hD,
    ae_hasFDerivAt_paramBackprop_of_isConservativeField μ hx hA hD⟩

end ParamNetwork

end ConvexAnalysis
