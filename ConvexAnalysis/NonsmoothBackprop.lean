/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ClarkeGradientLimits
public import ConvexAnalysis.EquilibriumNetwork
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Backpropagation at kinks

Automatic differentiation (backpropagation) differentiates a network layer by layer with the chain
rule. Activations such as ReLU `t ↦ max t 0` are not differentiable at their kinks, and the
software uses a chosen value there (`relu' 0 = 0` in PyTorch and TensorFlow). This file models
backpropagation with such a choice for layered networks with separable scalar activations on
Euclidean spaces, and proves:

* it computes the derivative wherever the network is smooth along the forward pass (the chain
  rule);
* it can be wrong at a kink, for every choice but one: for `x ↦ relu x - relu (-x) = x` it returns
  `2 s` at `0` when `relu' 0 = s`, and Clarke's sum rule gives only an inclusion there
  [BoltePauwels2020, Section 1.1][BoltePauwels2020];
* it computes the derivative at almost every input, for every choice at the kinks, when the
  activations are locally Lipschitz and differentiable outside a countable set
  ([BoltePauwels2021, Corollaries 5 and 6][BoltePauwels2021],
  [BertoinBolteGerchinovitzPauwels2021, Theorem 1][BertoinBolteGerchinovitzPauwels2021],
  [LeeYuRivalYang2020, Corollary 13][LeeYuRivalYang2020] in other settings, see below);
* Clarke's generalized gradient of a network loss is the convex hull of limits of
  backpropagation outputs [Clarke, Theorem 2.5.1][Clarke].

The key lemma is of independent interest: for every function `g` on a finite-dimensional space,
at almost every point of a level set at which `g` is differentiable, its derivative is `0`.

## Main definitions

* `ConvexAnalysis.separableActivation φ`: the map `x ↦ (φ i (x i))ᵢ` on `EuclideanSpace ℝ ι`.
* `ConvexAnalysis.preactivation W b σ n x`: the pre-activation `W n x_n + b n` of layer `n` of the
  network `layeredNetwork W b (fun k ↦ separableActivation (σ k))` on the spaces
  `EuclideanSpace ℝ (ι n)`.
* `ConvexAnalysis.backprop W b σ σ' n x`: backpropagation with the chosen derivatives `σ' k i` of
  the activations, the product `diag (σ' (n-1) (y_{n-1})) W (n-1) ⋯ diag (σ' 0 (y_0)) W 0` at
  the pre-activations `y_k`.
* `ConvexAnalysis.reluDeriv s`: the derivative of ReLU with the value `s` at `0`.

## Main statements

* `ConvexAnalysis.ae_eq_zero_of_hasFDerivAt_of_eq`: **the derivative vanishes almost everywhere on
  a level set**, for every `g : E → F` with `E` finite-dimensional, no regularity assumed;
  `ConvexAnalysis.ae_eq_zero_of_hasFDerivAt_of_mem` for the preimage of a countable set. It
  follows from `ConvexAnalysis.ae_uniqueDiffWithinAt`: at almost every point of any set `s` (a
  Lebesgue density point), the tangent cone of `s` is the whole space
  (`ConvexAnalysis.tangentConeAt_eq_univ_of_tendsto_measure_inter_div`).
* `ConvexAnalysis.hasFDerivAt_layeredNetwork_backprop`: backpropagation is the Fréchet derivative
  where every activation is differentiable at its pre-activation.
* `ConvexAnalysis.ae_hasFDerivAt_layeredNetwork_backprop`: **backpropagation returns the
  derivative almost everywhere**, for locally Lipschitz activations differentiable outside a
  countable set and any choice of derivative at the kinks;
  `ConvexAnalysis.ae_hasFDerivAt_layeredNetwork_relu` for ReLU with any values `relu' 0`;
  `ConvexAnalysis.ae_backprop_eq`: two choices agree almost everywhere;
  `ConvexAnalysis.ae_hasGradientAt_comp_layeredNetwork`: the vector–Jacobian product
  `J† ∇ℓ` is the gradient of a loss `ℓ ∘ network` almost everywhere. The induction step is
  `ConvexAnalysis.ae_hasFDerivAt_separableActivation_comp`, for any map with a derivative almost
  everywhere followed by a separable activation.
* `ConvexAnalysis.backprop_reluSubReluNeg_eq_fderiv_iff`: **the counterexample**, backpropagation
  through `x ↦ relu x - relu (-x)` with `relu' 0 = s` is the derivative at `0` iff `s = 1 / 2`;
  `ConvexAnalysis.clarkeSubdifferential_relu_sub_relu_neg_ssubset`: Clarke's sum rule
  [Clarke, Proposition 2.3.3][Clarke] gives `{1} ⊂ [0, 1] + [0, 1] = [0, 2]` there;
  `ConvexAnalysis.two_mul_mem_clarkeSubdifferential_relu_sub_relu_neg_iff`: the output `2 s` lies
  in `∂_C f 0 = {1}` only for `s = 1 / 2`, and in the sum `[0, 2]` iff `s ∈ [0, 1]`
  (`ConvexAnalysis.two_mul_mem_clarkeSubdifferential_relu_add_neg_relu_neg_iff`).
* `ConvexAnalysis.clarkeSubdifferential_eq_convexHull_limits_of_hasGradientAt`: Clarke's gradient
  formula for any oracle that is the gradient outside a null set;
  `ConvexAnalysis.exists_clarkeSubdifferential_comp_layeredNetwork_eq_convexHull`: `∂_C` of a
  network loss is the convex hull of limits of backpropagation outputs.

## Implementation notes

The spaces are `EuclideanSpace ℝ (ι n)` for a family of finite types `ι : ℕ → Type u`, so that
the network is `ConvexAnalysis.layeredNetwork` of `LipschitzCertificate.lean` with the activation
operators `separableActivation (σ k)`; each neuron `i` of layer `k` has its own activation
`σ k i : ℝ → ℝ` and its own chosen derivative `σ' k i : ℝ → ℝ`. The chosen derivative is a
function on `ℝ`, not a value at the kink: the only hypothesis is that `σ' k i t` is the derivative
of `σ k i` at every `t` where that exists. Mathlib's `deriv (σ k i)` is one such choice (for ReLU
it is `reluDeriv 0`, the choice of PyTorch).

`backprop W b σ σ' n x : EuclideanSpace ℝ (ι 0) →L[ℝ] EuclideanSpace ℝ (ι n)` is the Jacobian
that automatic differentiation computes, defined by the forward recursion
`J_{k+1} = diag (σ' k (y_k)) ∘ W k ∘ J_k` with the diagonal maps
`Matrix.toEuclideanCLM (Matrix.diagonal d)` of `EquilibriumNetwork.lean`. Forward and reverse mode
multiply the same factors in different orders; reverse mode computes the vector–Jacobian product
`J_n† v` from the last layer down (`ConvexAnalysis.adjoint_backprop_succ`). A single continuous
linear map, rather than a list of factors, is what the next steps use: a conservative field is a
set of such maps for each `x`, and `backprop` with `σ' k i t` ranging over `∂_C (σ k i) t` gives
its elements; a bound on the backward pass by interval arithmetic bounds the entries of the same
product, factor by factor.

The almost-everywhere theorem is proved by induction over the layers, through the chain rule at
kinks `ConvexAnalysis.hasFDerivAt_separableActivation_comp`: a coordinate `G · i` either avoids
the kinks of `σ i` at `x` (classical chain rule) or sits at a kink `c`, and then `x` lies in the
level set `{G · i = c}`. At almost every such `x` the derivative of `G · i` is `0` (Lebesgue's
density theorem, `Besicovitch.ae_tendsto_measure_inter_div`, gives unique derivatives within the
level set), and `σ i ∘ G · i` has derivative `0` as `σ i` is Lipschitz near `c`
(`ConvexAnalysis.HasFDerivAt.comp_of_eq_zero`); the chosen value `σ' i c` multiplies a zero row.
Countably many kinks keep the union of the exceptional sets null; Rademacher's theorem is not
needed.

Relation to the literature. [BoltePauwels2021, Corollary 6][BoltePauwels2021] proves that
backpropagation equals the gradient outside a finite union of manifolds of dimension at most
`d - 1`, for activations, losses and chosen derivatives definable in an o-minimal structure, via
conservative fields and Whitney stratifications; [BoltePauwels2021, Remark 11][BoltePauwels2021]
explains why the naive argument fails (the image of one layer may lie in the kinks of the next)
and leaves open whether definability is needed in general. The theorem here needs no
definability, only local Lipschitz continuity and countably many kinks of the scalar activations,
with any values at the kinks (as
[BertoinBolteGerchinovitzPauwels2021, Theorem 1][BertoinBolteGerchinovitzPauwels2021] notes for
ReLU); it is restricted to layered networks with separable activations, it is stated
for the derivative in the input (training differentiates in the weights, where the layers are
bilinear; the induction step `ConvexAnalysis.ae_hasFDerivAt_separableActivation_comp` applies
there as well, but this is not formalized), and it gives a null set rather than a finite union of
manifolds. [LeeYuRivalYang2020, Theorem 12, Corollary 13][LeeYuRivalYang2020] prove that
automatic differentiation computes an "intensional derivative", equal to the derivative almost
everywhere, for programs built from piecewise analytic primitives with branching; their
[Proposition 3][LeeYuRivalYang2020] shows that a chain rule with arbitrary values at
non-differentiable points can fail on a set of positive measure for continuous functions that are
differentiable almost everywhere (a Cantor function), which is why the activations here are
assumed locally Lipschitz with countably many kinks. Their activations need analytic pieces;
those here need not.

Mathlib has the density theorem and tangent cones, but not the level-set lemma, unique
differentiability at density points, ReLU, or automatic differentiation; no open pull request
covers them (searched on 2026-12-02 for "relu", "level set fderiv", "density point", "automatic
differentiation", "backpropagation", "tangentConeAt density", "uniqueDiffWithinAt ae").

Not formalized: conservative fields and their chain rule along absolutely continuous curves
(the next item of the roadmap), the derivative in the weights, and the finite union of manifolds
of [BoltePauwels2021].

## References

* [J. Bolte, E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic
  gradient methods and deep learning*][BoltePauwels2021], Math. Program. 188 (2021),
  Corollaries 5 and 6, Remark 11.
* [J. Bolte, E. Pauwels, *A mathematical model for automatic differentiation in machine
  learning*][BoltePauwels2020], NeurIPS 2020, Section 1.1; arXiv:2006.02080.
* [W. Lee, H. Yu, X. Rival, H. Yang, *On correctness of automatic differentiation for
  non-differentiable functions*][LeeYuRivalYang2020], NeurIPS 2020, Proposition 3, Theorem 12,
  Corollary 13; arXiv:2006.06903.
* [D. Bertoin, J. Bolte, S. Gerchinovitz, E. Pauwels, *Numerical influence of ReLU'(0) on
  backpropagation*][BertoinBolteGerchinovitzPauwels2021], NeurIPS 2021, Theorem 1;
  arXiv:2106.12915.
* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Proposition 2.3.3,
  Theorem 2.5.1.

## Tags

backpropagation, automatic differentiation, ReLU, nonsmooth chain rule, Clarke generalized
gradient, Lebesgue density, neural network
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped InnerProductSpace NNReal Gradient Pointwise

namespace ConvexAnalysis

section LevelSet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a Lebesgue density point `x` of a set `s`, the tangent cone of `s` at `x` is the whole
space. -/
theorem tangentConeAt_eq_univ_of_tendsto_measure_inter_div {s : Set E} {x : E}
    (hx : Tendsto (fun r ↦ μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)) :
    tangentConeAt ℝ s x = univ := by
  refine eq_univ_of_forall fun v ↦ ?_
  have key : ∀ n : ℕ, ∃ r : ℝ, ∃ a : E, 0 < r ∧ r < 1 / ((n : ℝ) + 1) ∧
      dist a v ≤ 1 / ((n : ℝ) + 1) ∧ x + r • a ∈ s := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have h1 := Measure.eventually_nonempty_inter_smul_of_density_one μ s x hx
      (closedBall v (1 / ((n : ℝ) + 1))) measurableSet_closedBall
      (measure_closedBall_pos μ v hε).ne'
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (1 / ((n : ℝ) + 1)) := Ioo_mem_nhdsGT hε
    obtain ⟨r, ⟨y, hys, hy⟩, hr⟩ := (h1.and h2).exists
    simp only [singleton_add, image_add_left, mem_preimage, mem_smul_set] at hy
    obtain ⟨a, ha, hay⟩ := hy
    refine ⟨r, a, hr.1, hr.2, mem_closedBall.1 ha, ?_⟩
    rwa [hay, add_neg_cancel_left]
  choose r a hr0 hr1 ha hs using key
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hr0 n).le) (fun n ↦ (hr1 n).le) hlim
  have ha' : Tendsto a atTop (𝓝 v) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) ha hlim)
  refine mem_tangentConeAt_of_seq atTop (fun n ↦ (r n)⁻¹) (fun n ↦ r n • a n) ?_
    (Eventually.of_forall hs) ?_
  · simpa using hr.smul ha'
  · refine ha'.congr fun n ↦ ?_
    rw [smul_smul, inv_mul_cancel₀ (hr0 n).ne', one_smul]

/-- **Almost every point of a set is a point of unique differentiability**: for every set `s`
(not necessarily measurable) and almost every `x ∈ s`, the tangent cone of `s` at `x` is the
whole space. -/
theorem ae_restrict_tangentConeAt_eq_univ (s : Set E) :
    ∀ᵐ x ∂μ.restrict s, tangentConeAt ℝ s x = univ :=
  (Besicovitch.ae_tendsto_measure_inter_div μ s).mono fun _ hx ↦
    tangentConeAt_eq_univ_of_tendsto_measure_inter_div μ hx

/-- For every set `s` and almost every `x ∈ s`, derivatives within `s` at `x` are unique. -/
theorem ae_uniqueDiffWithinAt (s : Set E) : ∀ᵐ x ∂μ, x ∈ s → UniqueDiffWithinAt ℝ s x := by
  have h := ae_restrict_tangentConeAt_eq_univ μ s
  rw [ae_iff] at h ⊢
  refine measure_mono_null (fun x hx ↦ ?_)
    (nonpos_iff_eq_zero.1 ((Measure.le_restrict_apply s _).trans h.le))
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  refine ⟨fun he ↦ hx.2 ⟨?_, subset_closure hx.1⟩, hx.1⟩
  rw [he, Submodule.span_univ, Submodule.top_coe]
  exact dense_univ

/-- **The derivative vanishes almost everywhere on a level set**: for every `g : E → F` and
`c : F`, at almost every point `x` of the level set `g ⁻¹' {c}` at which `g` is differentiable,
its derivative is `0`. No regularity of `g` is assumed. -/
theorem ae_eq_zero_of_hasFDerivAt_of_eq (g : E → F) (c : F) :
    ∀ᵐ x ∂μ, g x = c → ∀ g' : E →L[ℝ] F, HasFDerivAt g g' x → g' = 0 := by
  filter_upwards [ae_uniqueDiffWithinAt μ (g ⁻¹' {c})] with x hx hgx g' hg
  have hc : HasFDerivWithinAt g (0 : E →L[ℝ] F) (g ⁻¹' {c}) x :=
    (hasFDerivWithinAt_const c x _).congr (fun y hy ↦ hy) hgx
  exact (hx hgx).eq hg.hasFDerivWithinAt hc

/-- The derivative vanishes almost everywhere on the preimage of a countable set: for every
`g : E → F` and countable `K ⊆ F`, at almost every `x` with `g x ∈ K` at which `g` is
differentiable, its derivative is `0`. -/
theorem ae_eq_zero_of_hasFDerivAt_of_mem {g : E → F} {K : Set F} (hK : K.Countable) :
    ∀ᵐ x ∂μ, g x ∈ K → ∀ g' : E →L[ℝ] F, HasFDerivAt g g' x → g' = 0 := by
  have := hK.to_subtype
  have h := (ae_all_iff (ι := K)).2 fun c ↦ ae_eq_zero_of_hasFDerivAt_of_eq μ g c
  filter_upwards [h] with x hx hgx
  exact hx ⟨g x, hgx⟩ rfl

end LevelSet

section Composition

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If `g` has derivative `0` at `x` and `φ` is Lipschitz near `g x`, then `φ ∘ g` has derivative
`0` at `x`; `φ` need not be differentiable at `g x`. -/
theorem HasFDerivAt.comp_of_eq_zero {g : E → F} {φ : F → G} {x : E} {K : ℝ≥0} {U : Set F}
    (hg : HasFDerivAt g (0 : E →L[ℝ] F) x) (hU : U ∈ 𝓝 (g x)) (hφ : LipschitzOnWith K φ U) :
    HasFDerivAt (φ ∘ g) (0 : E →L[ℝ] G) x := by
  have hev : ∀ᶠ y in 𝓝 x, g y ∈ U := hg.continuousAt.preimage_mem_nhds hU
  have hO : (fun y ↦ φ (g y) - φ (g x)) =O[𝓝 x] fun y ↦ g y - g x := by
    refine Asymptotics.IsBigO.of_bound K (hev.mono fun y hy ↦ ?_)
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hφ.dist_le_mul _ hy _ (mem_of_mem_nhds hU)
  have ho := hg.isLittleO
  simp only [zero_apply, sub_zero] at ho
  refine HasFDerivAt.of_isLittleO ?_
  simpa only [Function.comp_apply, zero_apply, sub_zero] using
    hO.trans_isLittleO ho

end Composition

section Separable

variable {ι : Type*}

/-- The **separable activation** `x ↦ (φ i (x i))ᵢ` on `EuclideanSpace ℝ ι`: the scalar
activation function `φ i` acts on the coordinate `i`. -/
def separableActivation (φ : ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ φ i (x i)

/-- The coordinates of a separable activation. -/
@[simp]
theorem separableActivation_apply (φ : ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    separableActivation φ x i = φ i (x i) :=
  rfl

/-- The diagonal map `v ↦ (d i * v i)ᵢ`, applied. -/
@[simp]
theorem toEuclideanCLM_diagonal_apply [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (v : EuclideanSpace ℝ ι) (i : ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) v i = d i * v i := by
  simp [Matrix.mulVec_diagonal]

variable [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The chain rule through a separable activation at kinks**: let `G` have the derivative `G'`
at `x`. If for every coordinate `i` either `φ i` has the derivative `d i` at `G x i`, or `φ i` is
Lipschitz near `G x i` and the coordinate `G · i` has derivative `0` at `x`, then
`y ↦ (φ i (G y i))ᵢ` has the derivative `diag d ∘ G'` at `x`. In the second case `d i` is
arbitrary: it multiplies a zero row. -/
theorem hasFDerivAt_separableActivation_comp {G : E → EuclideanSpace ℝ ι}
    {G' : E →L[ℝ] EuclideanSpace ℝ ι} {x : E} {φ : ι → ℝ → ℝ} {d : ι → ℝ}
    (hG : HasFDerivAt G G' x)
    (hφ : ∀ i, HasDerivAt (φ i) (d i) (G x i) ∨
      ((∃ K : ℝ≥0, ∃ U ∈ 𝓝 (G x i), LipschitzOnWith K (φ i) U) ∧
        (PiLp.proj 2 (fun _ ↦ ℝ) i).comp G' = 0)) :
    HasFDerivAt (fun y ↦ separableActivation φ (G y))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)).comp G') x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp] at hG ⊢
  intro i
  have hGi := hasFDerivWithinAt_univ.1 (hG i)
  rw [hasFDerivWithinAt_univ]
  have e : (PiLp.proj 2 (fun _ ↦ ℝ) i).comp
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)).comp G') =
      d i • (PiLp.proj 2 (fun _ ↦ ℝ) i).comp G' := by
    ext v
    simp
  rw [e]
  rcases hφ i with h | ⟨⟨K, U, hU, hL⟩, h0⟩
  · exact h.comp_hasFDerivAt x hGi
  · rw [h0, smul_zero]
    rw [h0] at hGi
    exact HasFDerivAt.comp_of_eq_zero hGi hU hL

end Separable

section AeSeparable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- **The chain rule through a separable activation holds almost everywhere, for every choice of
derivative at the kinks.** Let `G` have the derivative `G' x` at almost every `x`, and let each
`φ i` be locally Lipschitz and differentiable outside a countable set, with `φ' i t` its derivative
wherever it exists and arbitrary elsewhere. Then at almost every `x`, `y ↦ (φ i (G y i))ᵢ` has the
derivative `diag (φ' i (G x i)) ∘ G' x`. At the points where `G x i` is a kink of `φ i`, the
coordinate `G · i` has derivative `0` (`ConvexAnalysis.ae_eq_zero_of_hasFDerivAt_of_mem`), so the
value `φ' i (G x i)` does not matter. -/
theorem ae_hasFDerivAt_separableActivation_comp {G : E → EuclideanSpace ℝ ι}
    {G' : E → E →L[ℝ] EuclideanSpace ℝ ι} {φ φ' : ι → ℝ → ℝ}
    (hG : ∀ᵐ x ∂μ, HasFDerivAt G (G' x) x) (hφ : ∀ i, LocallyLipschitz (φ i))
    (hK : ∀ i, {t | ¬DifferentiableAt ℝ (φ i) t}.Countable)
    (hφ' : ∀ i t, DifferentiableAt ℝ (φ i) t → HasDerivAt (φ i) (φ' i t) t) :
    ∀ᵐ x ∂μ, HasFDerivAt (fun y ↦ separableActivation φ (G y))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ φ' i (G x i))).comp (G' x)) x := by
  have h0 : ∀ᵐ x ∂μ, ∀ i, G x i ∈ {t | ¬DifferentiableAt ℝ (φ i) t} →
      ∀ g' : E →L[ℝ] ℝ, HasFDerivAt (fun y ↦ G y i) g' x → g' = 0 :=
    ae_all_iff.2 fun i ↦ ae_eq_zero_of_hasFDerivAt_of_mem μ (g := fun y ↦ G y i) (hK i)
  filter_upwards [hG, h0] with x hx h0x
  refine hasFDerivAt_separableActivation_comp hx fun i ↦ ?_
  by_cases hd : DifferentiableAt ℝ (φ i) (G x i)
  · exact Or.inl (hφ' i _ hd)
  · obtain ⟨K, U, hU, hL⟩ := hφ i (G x i)
    refine Or.inr ⟨⟨K, U, hU, hL⟩, h0x i hd _ ?_⟩
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp] at hx
    exact hasFDerivWithinAt_univ.1 (hx i)

end AeSeparable

section Adjoint

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Reverse mode for a scalar loss**: if `N` has the derivative `J` at `x` and `ℓ` has the
gradient `g` at `N x`, then `ℓ ∘ N` has the gradient `J† g` at `x`. -/
theorem hasGradientAt_comp_of_hasFDerivAt {N : E → F} {J : E →L[ℝ] F} {ℓ : F → ℝ} {g : F}
    {x : E} (hN : HasFDerivAt N J x) (hℓ : HasGradientAt ℓ g (N x)) :
    HasGradientAt (ℓ ∘ N) (ContinuousLinearMap.adjoint J g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasGradientAt_iff_hasFDerivAt.1 hℓ).comp x hN using 1
  ext h
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]

end Adjoint

section Network

universe u

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {W : ∀ n, EuclideanSpace ℝ (ι n) →L[ℝ] EuclideanSpace ℝ (ι (n + 1))}
  {b : ∀ n, EuclideanSpace ℝ (ι (n + 1))} {σ σ' σ'' : ∀ n, ι (n + 1) → ℝ → ℝ}

/-- The **pre-activation** `W n x_n + b n` of layer `n` of the network with separable activations
`σ k`, where `x_n` is the output of the first `n` layers. -/
noncomputable def preactivation (W : ∀ n, EuclideanSpace ℝ (ι n) →L[ℝ] EuclideanSpace ℝ (ι (n + 1)))
    (b : ∀ n, EuclideanSpace ℝ (ι (n + 1))) (σ : ∀ n, ι (n + 1) → ℝ → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (ι 0)) : EuclideanSpace ℝ (ι (n + 1)) :=
  W n (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n x) + b n

/-- **Backpropagation with a chosen derivative at kinks**: the product
`diag (σ' (n-1) (y_{n-1})) W (n-1) ⋯ diag (σ' 0 (y_0)) W 0` of the weights and the diagonal
matrices of the chosen derivatives `σ' k i` at the pre-activations `y_k = preactivation W b σ k x`.
This is the Jacobian that automatic differentiation computes for the network
`layeredNetwork W b (fun k ↦ separableActivation (σ k)) n` when it uses `σ' k i` as the derivative
of `σ k i`; reverse mode applies its adjoint to a cotangent vector
(`ConvexAnalysis.adjoint_backprop_succ`). -/
noncomputable def backprop (W : ∀ n, EuclideanSpace ℝ (ι n) →L[ℝ] EuclideanSpace ℝ (ι (n + 1)))
    (b : ∀ n, EuclideanSpace ℝ (ι (n + 1))) (σ σ' : ∀ n, ι (n + 1) → ℝ → ℝ) :
    ∀ n, EuclideanSpace ℝ (ι 0) → EuclideanSpace ℝ (ι 0) →L[ℝ] EuclideanSpace ℝ (ι n)
  | 0, _ => ContinuousLinearMap.id ℝ _
  | n + 1, x =>
    (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun i ↦ σ' n i (preactivation W b σ n x i))).comp
        ((W n).comp (backprop W b σ σ' n x))

/-- Backpropagation through no layers is the identity. -/
@[simp]
theorem backprop_zero (x : EuclideanSpace ℝ (ι 0)) :
    backprop W b σ σ' 0 x = ContinuousLinearMap.id ℝ _ :=
  rfl

/-- Backpropagation through one more layer. -/
theorem backprop_succ (n : ℕ) (x : EuclideanSpace ℝ (ι 0)) :
    backprop W b σ σ' (n + 1) x =
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun i ↦ σ' n i (preactivation W b σ n x i))).comp
        ((W n).comp (backprop W b σ σ' n x)) :=
  rfl

omit [∀ n, DecidableEq (ι n)] in
/-- The output of layer `n` is the separable activation of its pre-activation. -/
theorem layeredNetwork_succ_eq_separableActivation (n : ℕ) (x : EuclideanSpace ℝ (ι 0)) :
    layeredNetwork W b (fun k ↦ separableActivation (σ k)) (n + 1) x =
      separableActivation (σ n) (preactivation W b σ n x) :=
  rfl

omit [∀ n, DecidableEq (ι n)] in
/-- The pre-activation of layer `n` has the derivative `W n ∘ J` where the first `n` layers have
the derivative `J`. -/
theorem hasFDerivAt_preactivation {n : ℕ} {x : EuclideanSpace ℝ (ι 0)}
    {J : EuclideanSpace ℝ (ι 0) →L[ℝ] EuclideanSpace ℝ (ι n)}
    (h : HasFDerivAt (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n) J x) :
    HasFDerivAt (preactivation W b σ n) ((W n).comp J) x :=
  ((W n).hasFDerivAt.comp x h).add_const (b n)

/-- **Backpropagation is correct where the network is smooth** (the chain rule): if every scalar
activation `σ k i`, `k < n`, has the derivative `σ' k i` at the pre-activation of the network at
`x`, then `backprop W b σ σ' n x` is the Fréchet derivative of the network of `n` layers at `x`. -/
theorem hasFDerivAt_layeredNetwork_backprop {n : ℕ} {x : EuclideanSpace ℝ (ι 0)}
    (hσ : ∀ k < n, ∀ i, HasDerivAt (σ k i) (σ' k i (preactivation W b σ k x i))
      (preactivation W b σ k x i)) :
    HasFDerivAt (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n)
      (backprop W b σ σ' n x) x := by
  induction n with
  | zero => exact hasFDerivAt_id x
  | succ n ih =>
    have h := hasFDerivAt_preactivation (ih fun k hk ↦ hσ k (Nat.lt_succ_of_lt hk))
    exact hasFDerivAt_separableActivation_comp h fun i ↦ Or.inl (hσ n n.lt_succ_self i)

/-- **Backpropagation is correct where the network is smooth**, for a selection `σ'` of the
derivatives: if `σ' k i t` is the derivative of `σ k i` at every `t` where it exists, and no
pre-activation at `x` hits a point where its activation is not differentiable, then
`backprop W b σ σ' n x` is the Fréchet derivative of the network at `x`. -/
theorem hasFDerivAt_layeredNetwork_backprop_of_differentiableAt {n : ℕ}
    {x : EuclideanSpace ℝ (ι 0)}
    (hσ' : ∀ k < n, ∀ i t, DifferentiableAt ℝ (σ k i) t → HasDerivAt (σ k i) (σ' k i t) t)
    (hd : ∀ k < n, ∀ i, DifferentiableAt ℝ (σ k i) (preactivation W b σ k x i)) :
    HasFDerivAt (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n)
      (backprop W b σ σ' n x) x :=
  hasFDerivAt_layeredNetwork_backprop fun k hk i ↦ hσ' k hk i _ (hd k hk i)

/-- **Backpropagation returns the derivative almost everywhere, for every choice of derivative
at the kinks.** Let the scalar activations `σ k i` of the first `n` layers be locally Lipschitz
and differentiable outside a countable set, and let `σ' k i t` be the derivative of `σ k i` at
every `t` where it exists, with arbitrary values at the other points. Then for almost every input
`x` (for any Haar measure, e.g. Lebesgue measure), `backprop W b σ σ' n x` is the Fréchet
derivative of the network at `x`.

This covers ReLU with any value of `relu' 0` (`ConvexAnalysis.ae_hasFDerivAt_layeredNetwork_relu`),
and also activations with infinitely many kinks. The proof is an induction over the layers: at
almost every `x` where a pre-activation coordinate sits at a kink, the derivative of that
coordinate vanishes (`ConvexAnalysis.ae_eq_zero_of_hasFDerivAt_of_mem`), so the chosen value is
multiplied by a zero row (`ConvexAnalysis.ae_hasFDerivAt_separableActivation_comp`). -/
theorem ae_hasFDerivAt_layeredNetwork_backprop (μ : Measure (EuclideanSpace ℝ (ι 0)))
    [μ.IsAddHaarMeasure] {n : ℕ} (hσ : ∀ k < n, ∀ i, LocallyLipschitz (σ k i))
    (hK : ∀ k < n, ∀ i, {t | ¬DifferentiableAt ℝ (σ k i) t}.Countable)
    (hσ' : ∀ k < n, ∀ i t, DifferentiableAt ℝ (σ k i) t → HasDerivAt (σ k i) (σ' k i t) t) :
    ∀ᵐ x ∂μ, HasFDerivAt (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n)
      (backprop W b σ σ' n x) x := by
  induction n with
  | zero => exact Eventually.of_forall fun x ↦ hasFDerivAt_id x
  | succ n ih =>
    have h := ih (fun k hk ↦ hσ k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hK k (Nat.lt_succ_of_lt hk))
      fun k hk ↦ hσ' k (Nat.lt_succ_of_lt hk)
    exact ae_hasFDerivAt_separableActivation_comp μ (G := preactivation W b σ n)
      (h.mono fun x hx ↦ hasFDerivAt_preactivation hx) (hσ n n.lt_succ_self) (hK n n.lt_succ_self)
      (hσ' n n.lt_succ_self)

/-- **The choice of derivative at the kinks does not matter almost everywhere**: two selections
`σ'` and `σ''` of the derivatives of locally Lipschitz activations with countably many kinks give
the same backpropagation output at almost every input. -/
theorem ae_backprop_eq (μ : Measure (EuclideanSpace ℝ (ι 0))) [μ.IsAddHaarMeasure] {n : ℕ}
    (hσ : ∀ k < n, ∀ i, LocallyLipschitz (σ k i))
    (hK : ∀ k < n, ∀ i, {t | ¬DifferentiableAt ℝ (σ k i) t}.Countable)
    (hσ' : ∀ k < n, ∀ i t, DifferentiableAt ℝ (σ k i) t → HasDerivAt (σ k i) (σ' k i t) t)
    (hσ'' : ∀ k < n, ∀ i t, DifferentiableAt ℝ (σ k i) t → HasDerivAt (σ k i) (σ'' k i t) t) :
    ∀ᵐ x ∂μ, backprop W b σ σ' n x = backprop W b σ σ'' n x := by
  filter_upwards [ae_hasFDerivAt_layeredNetwork_backprop μ hσ hK hσ',
    ae_hasFDerivAt_layeredNetwork_backprop μ hσ hK hσ''] with x h₁ h₂
  exact h₁.unique h₂

/-- **Reverse mode**: the adjoint of `backprop` (the vector–Jacobian product) is computed from the
last layer down, `J_{n+1}† = J_n† ∘ W n† ∘ diag (σ' n (y_n))`; the diagonal factor is
self-adjoint. -/
theorem adjoint_backprop_succ (n : ℕ) (x : EuclideanSpace ℝ (ι 0)) :
    ContinuousLinearMap.adjoint (backprop W b σ σ' (n + 1) x) =
      (ContinuousLinearMap.adjoint (backprop W b σ σ' n x)).comp
        ((ContinuousLinearMap.adjoint (W n)).comp
          (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (Matrix.diagonal fun i ↦ σ' n i (preactivation W b σ n x i)))) := by
  have hD : ∀ d : ι (n + 1) → ℝ, ContinuousLinearMap.adjoint
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) := fun d ↦ by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, star_trivial]
  rw [backprop_succ, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hD,
    ContinuousLinearMap.comp_assoc]

/-- **Backpropagation computes the gradient of a loss almost everywhere**: for a differentiable
loss `ℓ` on the output space and activations as in
`ConvexAnalysis.ae_hasFDerivAt_layeredNetwork_backprop`, at almost every input `x` the gradient
of `ℓ ∘ network` is the vector–Jacobian product `J† ∇ℓ (network x)` with
`J = backprop W b σ σ' n x`. -/
theorem ae_hasGradientAt_comp_layeredNetwork (μ : Measure (EuclideanSpace ℝ (ι 0)))
    [μ.IsAddHaarMeasure] {n : ℕ} (hσ : ∀ k < n, ∀ i, LocallyLipschitz (σ k i))
    (hK : ∀ k < n, ∀ i, {t | ¬DifferentiableAt ℝ (σ k i) t}.Countable)
    (hσ' : ∀ k < n, ∀ i t, DifferentiableAt ℝ (σ k i) t → HasDerivAt (σ k i) (σ' k i t) t)
    {ℓ : EuclideanSpace ℝ (ι n) → ℝ} (hℓ : Differentiable ℝ ℓ) :
    ∀ᵐ x ∂μ, HasGradientAt (ℓ ∘ layeredNetwork W b (fun k ↦ separableActivation (σ k)) n)
      (ContinuousLinearMap.adjoint (backprop W b σ σ' n x)
        (∇ ℓ (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n x))) x := by
  filter_upwards [ae_hasFDerivAt_layeredNetwork_backprop μ hσ hK hσ'] with x hx
  exact hasGradientAt_comp_of_hasFDerivAt hx (hℓ _).hasGradientAt

end Network

/-! ### ReLU -/

section Relu

/-- A **derivative of ReLU** `t ↦ max t 0` with the value `s` at the kink `0`: `1` for `t > 0`,
`0` for `t < 0`. PyTorch and TensorFlow use `s = 0`, which is also Mathlib's
`deriv (fun t ↦ max t 0) 0`; every `s ∈ [0, 1]` is a subgradient. -/
noncomputable def reluDeriv (s t : ℝ) : ℝ :=
  if t = 0 then s else if 0 < t then 1 else 0

/-- ReLU is `1`-Lipschitz. -/
theorem lipschitzWith_relu : LipschitzWith 1 fun t : ℝ ↦ max t 0 :=
  LipschitzWith.id.max_const 0

/-- ReLU is differentiable exactly away from `0`. -/
theorem differentiableAt_relu_iff {t : ℝ} :
    DifferentiableAt ℝ (fun t : ℝ ↦ max t 0) t ↔ t ≠ 0 := by
  constructor
  · rintro h rfl
    have e : (abs : ℝ → ℝ) = fun t ↦ 2 * max t 0 - t := by
      funext t
      rcases le_total t 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h]; ring
      · rw [abs_of_nonneg h, max_eq_left h]; ring
    exact not_differentiableAt_abs_zero (e ▸ (h.const_mul 2).sub differentiableAt_id)
  · intro ht
    rcases ht.lt_or_gt with ht | ht
    · exact ((differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        ((gt_mem_nhds ht).mono fun y hy ↦ max_eq_right hy.le))
    · exact (differentiableAt_id.congr_of_eventuallyEq
        ((lt_mem_nhds ht).mono fun y hy ↦ max_eq_left hy.le))

/-- `reluDeriv s` is the derivative of ReLU at every `t ≠ 0`. -/
theorem hasDerivAt_relu {s t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ max t 0) (reluDeriv s t) t := by
  rcases ht.lt_or_gt with ht' | ht'
  · have e : reluDeriv s t = 0 := by simp [reluDeriv, ht, ht'.not_gt]
    rw [e]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds ht').mono fun y hy ↦ max_eq_right hy.le)
  · have e : reluDeriv s t = 1 := by simp [reluDeriv, ht, ht']
    rw [e]
    exact (hasDerivAt_id t).congr_of_eventuallyEq
      ((lt_mem_nhds ht').mono fun y hy ↦ max_eq_left hy.le)

/-- `reluDeriv s` is the derivative of ReLU wherever it exists, for every `s`. -/
theorem hasDerivAt_relu_of_differentiableAt (s : ℝ) {t : ℝ}
    (h : DifferentiableAt ℝ (fun t : ℝ ↦ max t 0) t) :
    HasDerivAt (fun t : ℝ ↦ max t 0) (reluDeriv s t) t :=
  hasDerivAt_relu (differentiableAt_relu_iff.1 h)

/-- Mathlib's `deriv` of ReLU is `reluDeriv 0`, the choice `relu' 0 = 0` of PyTorch and
TensorFlow. -/
theorem deriv_relu : deriv (fun t : ℝ ↦ max t 0) = reluDeriv 0 := by
  funext t
  by_cases ht : t = 0
  · rw [deriv_zero_of_not_differentiableAt (by rw [differentiableAt_relu_iff]; exact not_not.2 ht)]
    simp [reluDeriv, ht]
  · exact (hasDerivAt_relu ht).deriv

/-- ReLU is not differentiable only at `0`. -/
theorem setOf_not_differentiableAt_relu :
    {t : ℝ | ¬DifferentiableAt ℝ (fun t : ℝ ↦ max t 0) t} = {0} := by
  ext t
  simp [differentiableAt_relu_iff]

universe u

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {W : ∀ n, EuclideanSpace ℝ (ι n) →L[ℝ] EuclideanSpace ℝ (ι (n + 1))}
  {b : ∀ n, EuclideanSpace ℝ (ι (n + 1))}

/-- **Backpropagation through a ReLU network returns the derivative almost everywhere, for every
choice of `relu' 0`**, even a different value `s k i` for each neuron, and even outside the
subgradient interval `[0, 1]`. This is the analogue in the input variable of
[BertoinBolteGerchinovitzPauwels2021, Theorem 1][BertoinBolteGerchinovitzPauwels2021], which is
stated for the derivative in the weights and for definable networks. -/
theorem ae_hasFDerivAt_layeredNetwork_relu (μ : Measure (EuclideanSpace ℝ (ι 0)))
    [μ.IsAddHaarMeasure] (s : ∀ n, ι (n + 1) → ℝ) (n : ℕ) :
    ∀ᵐ x ∂μ, HasFDerivAt
      (layeredNetwork W b (fun _ ↦ separableActivation fun _ t ↦ max t 0) n)
      (backprop W b (fun _ _ t ↦ max t 0) (fun k i ↦ reluDeriv (s k i)) n x) x :=
  ae_hasFDerivAt_layeredNetwork_backprop μ
    (fun _ _ _ ↦ lipschitzWith_relu.locallyLipschitz)
    (fun _ _ _ ↦ by rw [setOf_not_differentiableAt_relu]; exact countable_singleton 0)
    fun _ _ _ _ h ↦ hasDerivAt_relu_of_differentiableAt _ h

end Relu

/-! ### The counterexample `relu x - relu (-x) = x` -/

section Counterexample

/-- Clarke's generalized gradient of ReLU at the kink is `[0, 1]`. -/
theorem clarkeSubdifferential_relu_zero :
    clarkeSubdifferential (fun t : ℝ ↦ max t 0) 0 = Icc 0 1 := by
  have hc : ConvexOn ℝ univ fun t : ℝ ↦ max t 0 :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  rw [clarkeSubdifferential_eq_subdifferential_coe_of_finiteDimensional hc 0]
  ext u
  simp only [mem_subdifferential, hasSubgradientAt_coe_iff, Real.inner_apply, sub_zero,
    max_self, zero_add, mem_Icc]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ y ↦ ?_⟩
  · have := h (-1)
    rw [max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)] at this
    linarith
  · have := h 1
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at this
    linarith
  · rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy]
      nlinarith
    · rw [max_eq_left hy]
      nlinarith

/-- Clarke's generalized gradient of `x ↦ -relu (-x)` at `0` is `[0, 1]`. -/
theorem clarkeSubdifferential_neg_relu_neg_zero :
    clarkeSubdifferential (fun t : ℝ ↦ -max (-t) 0) 0 = Icc 0 1 := by
  have h : clarkeSubdifferential (fun t : ℝ ↦ max (-t) 0) 0 = Icc (-1) 0 := by
    have hc : ConvexOn ℝ univ fun t : ℝ ↦ max (-t) 0 :=
      (concaveOn_id convex_univ).neg.sup (convexOn_const 0 convex_univ)
    rw [clarkeSubdifferential_eq_subdifferential_coe_of_finiteDimensional hc 0]
    ext u
    simp only [mem_subdifferential, hasSubgradientAt_coe_iff, Real.inner_apply, sub_zero,
      neg_zero, max_self, zero_add, mem_Icc]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ y ↦ ?_⟩
    · have := h (-1)
      rw [neg_neg, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at this
      linarith
    · have := h 1
      rw [max_eq_right (by norm_num : -(1 : ℝ) ≤ 0)] at this
      linarith
    · rcases le_total y 0 with hy | hy
      · rw [max_eq_left (neg_nonneg.2 hy)]
        nlinarith
      · rw [max_eq_right (neg_nonpos.2 hy)]
        nlinarith
  have e : (fun t : ℝ ↦ -max (-t) 0) = -fun t : ℝ ↦ max (-t) 0 := rfl
  rw [e, clarkeSubdifferential_neg, h, neg_Icc, neg_zero, neg_neg]

/-- **The Clarke generalized gradient of `relu x - relu (-x) = x`** at `0` is `{1}`. -/
theorem clarkeSubdifferential_relu_sub_relu_neg :
    clarkeSubdifferential (fun t : ℝ ↦ max t 0 - max (-t) 0) 0 = {1} := by
  have e : (fun t : ℝ ↦ max t 0 - max (-t) 0) = fun t ↦ t := by
    funext t
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
      ring
  rw [e, clarkeSubdifferential_eq_subdifferential_coe_of_finiteDimensional
    (f := fun t : ℝ ↦ t) (convexOn_id convex_univ)]
  ext u
  rw [mem_subdifferential, hasSubgradientAt_coe_iff (f := fun t : ℝ ↦ t)]
  simp only [Real.inner_apply, sub_zero, zero_add, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h y ↦ by rw [h, mul_one]⟩
  have h1 := h 1
  have h2 := h (-1)
  linarith

/-- The sum of the Clarke generalized gradients of `relu` and of `x ↦ -relu (-x)` at `0` is
`[0, 2]`. -/
theorem clarkeSubdifferential_relu_add_neg_relu_neg :
    clarkeSubdifferential (fun t : ℝ ↦ max t 0) 0 +
      clarkeSubdifferential (fun t : ℝ ↦ -max (-t) 0) 0 = Icc 0 2 := by
  rw [clarkeSubdifferential_relu_zero, clarkeSubdifferential_neg_relu_neg_zero]
  refine Subset.antisymm ?_ fun u hu ↦ ?_
  · rintro _ ⟨a, ⟨ha0, ha1⟩, c, ⟨hc0, hc1⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · exact ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, u / 2,
      ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ring⟩

/-- **Clarke's sum rule is only an inclusion** [Clarke, Proposition 2.3.3][Clarke]: for
`f x = relu x - relu (-x) = x`, `∂_C f 0 = {1}` is a proper subset of
`∂_C relu 0 + ∂_C (-relu ∘ neg) 0 = [0, 2]`. -/
theorem clarkeSubdifferential_relu_sub_relu_neg_ssubset :
    clarkeSubdifferential (fun t : ℝ ↦ max t 0 - max (-t) 0) 0 ⊂
      clarkeSubdifferential (fun t : ℝ ↦ max t 0) 0 +
        clarkeSubdifferential (fun t : ℝ ↦ -max (-t) 0) 0 := by
  rw [clarkeSubdifferential_relu_sub_relu_neg, clarkeSubdifferential_relu_add_neg_relu_neg]
  refine ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 ⟨zero_le_one, one_le_two⟩, fun h ↦ ?_⟩
  have : (0 : ℝ) ∈ ({1} : Set ℝ) := h ▸ ⟨le_rfl, zero_le_two⟩
  exact zero_ne_one this

/-- **The output `2 s` of backpropagation for `relu x - relu (-x)` at `0`**, with `relu' 0 = s`,
lies in Clarke's generalized gradient `{1}` only for `s = 1 / 2`
(`ConvexAnalysis.backprop_reluSubReluNeg` computes the output). -/
theorem two_mul_mem_clarkeSubdifferential_relu_sub_relu_neg_iff {s : ℝ} :
    2 * s ∈ clarkeSubdifferential (fun t : ℝ ↦ max t 0 - max (-t) 0) 0 ↔ s = 1 / 2 := by
  rw [clarkeSubdifferential_relu_sub_relu_neg, mem_singleton_iff]
  constructor <;> intro h <;> linarith

/-- The output `2 s` of backpropagation for `relu x - relu (-x)` at `0` lies in the set
`∂_C relu 0 + ∂_C (-relu ∘ neg) 0` given by Clarke's sum rule iff `s ∈ [0, 1]`. -/
theorem two_mul_mem_clarkeSubdifferential_relu_add_neg_relu_neg_iff {s : ℝ} :
    2 * s ∈ clarkeSubdifferential (fun t : ℝ ↦ max t 0) 0 +
      clarkeSubdifferential (fun t : ℝ ↦ -max (-t) 0) 0 ↔ s ∈ Icc 0 1 := by
  rw [clarkeSubdifferential_relu_add_neg_relu_neg]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- The widths `1, 2, 1, 1, …` of the network `x ↦ relu x - relu (-x)`. -/
abbrev reluSubReluNegWidth : ℕ → ℕ
  | 1 => 2
  | _ => 1

/-- The weights of the network `x ↦ relu x - relu (-x)`: `x ↦ (x, -x)`, then `(a, c) ↦ a - c`. -/
noncomputable def reluSubReluNegWeight : ∀ n,
    EuclideanSpace ℝ (Fin (reluSubReluNegWidth n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (reluSubReluNegWidth (n + 1)))
  | 0 => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin !![(1 : ℝ); -1])
  | 1 => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin !![(1 : ℝ), -1])
  | _ + 2 => 0

/-- The activations of the network `x ↦ relu x - relu (-x)`: ReLU in layer `0`, the identity
after it. -/
noncomputable def reluSubReluNegActivation :
    ∀ n, Fin (reluSubReluNegWidth (n + 1)) → ℝ → ℝ
  | 0 => fun _ t ↦ max t 0
  | _ + 1 => fun _ t ↦ t

/-- The derivatives used by backpropagation for `x ↦ relu x - relu (-x)`: `reluDeriv s` in
layer `0`, `1` after it. -/
noncomputable def reluSubReluNegDeriv (s : ℝ) : ∀ n, Fin (reluSubReluNegWidth (n + 1)) → ℝ → ℝ
  | 0 => fun _ ↦ reluDeriv s
  | _ + 1 => fun _ _ ↦ 1

/-- The network of two layers `x ↦ relu x - relu (-x)` is the identity. -/
theorem layeredNetwork_reluSubReluNeg (x : EuclideanSpace ℝ (Fin 1)) :
    layeredNetwork reluSubReluNegWeight (fun _ ↦ 0)
      (fun k ↦ separableActivation (reluSubReluNegActivation k)) 2 x = x := by
  have e : layeredNetwork reluSubReluNegWeight (fun _ ↦ 0)
      (fun k ↦ separableActivation (reluSubReluNegActivation k)) 2 x =
      separableActivation (reluSubReluNegActivation 1) (reluSubReluNegWeight 1
        (separableActivation (reluSubReluNegActivation 0) (reluSubReluNegWeight 0 x + 0)) + 0) :=
    rfl
  rw [e]
  ext i
  fin_cases i
  simp [reluSubReluNegWeight, reluSubReluNegActivation, Matrix.mulVec, dotProduct]
  change ∑ j : Fin 2, ![(1 : ℝ), -1] j *
    max (∑ k : Fin 1, Matrix.vecCons (1 : ℝ) (fun _ ↦ -1) j * x k) 0 = x 0
  simp only [Fin.sum_univ_two, Fin.sum_univ_one]
  simp
  rcases le_total (x 0) 0 with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)]

/-- **Backpropagation through `x ↦ relu x - relu (-x)` with `relu' 0 = s`** returns `2 s` at
`0`: the chain rule applied to the two kinks gives `s · 1 - s · (-1)`. -/
theorem backprop_reluSubReluNeg (s : ℝ) :
    backprop reluSubReluNegWeight (fun _ ↦ 0) reluSubReluNegActivation
      (reluSubReluNegDeriv s) 2 0 = (2 * s) • ContinuousLinearMap.id ℝ _ := by
  ext1 v
  ext i
  fin_cases i
  simp [backprop_succ, preactivation, reluSubReluNegWeight, reluSubReluNegDeriv, Matrix.mulVec,
    dotProduct, reluDeriv]
  change ∑ j : Fin 2, _ = _
  simp only [Fin.sum_univ_two]
  change _ * (s * ∑ k : Fin 1, _) + _ * (s * ∑ k : Fin 1, _) = _
  simp
  ring

/-- **Backpropagation is wrong at a kink for every `relu' 0 ≠ 1 / 2`** (the example of
[BoltePauwels2020, Section 1.1][BoltePauwels2020], where `s = 0` gives the derivative `0` of the
identity): the network `x ↦ relu x - relu (-x)` is the identity, but backpropagation with
`relu' 0 = s` returns `2 s` at `0`. -/
theorem backprop_reluSubReluNeg_eq_fderiv_iff (s : ℝ) :
    backprop reluSubReluNegWeight (fun _ ↦ 0) reluSubReluNegActivation (reluSubReluNegDeriv s) 2 0 =
      fderiv ℝ (layeredNetwork reluSubReluNegWeight (fun _ ↦ 0)
        (fun k ↦ separableActivation (reluSubReluNegActivation k)) 2) 0 ↔ s = 1 / 2 := by
  have e : layeredNetwork reluSubReluNegWeight (fun _ ↦ 0)
      (fun k ↦ separableActivation (reluSubReluNegActivation k)) 2 = id :=
    funext layeredNetwork_reluSubReluNeg
  rw [e, fderiv_id, backprop_reluSubReluNeg]
  constructor
  · intro h
    have h1 : ((2 * s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
        (EuclideanSpace.single 0 1) 0 =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 1) 0 :=
      congrArg (fun A ↦ A (EuclideanSpace.single 0 1) 0) h
    simp at h1
    linarith
  · intro h
    rw [h]
    norm_num

end Counterexample

/-! ### Clarke's generalized gradient through backpropagation -/

section ClarkeLimits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsAddHaarMeasure] {f : H → ℝ}
  {D : H → H} {x : H} {K : ℝ≥0} {U S : Set H}

/-- **Clarke's gradient formula for an oracle that is the gradient almost everywhere**
[Clarke, Theorem 2.5.1][Clarke]: if `f` is Lipschitz near `x` and `D y` is the gradient of `f` at
every `y` outside a null set `S`, then `∂_C f x` is the convex hull of the limits of `D (x k)`
along sequences `x k → x` outside `S`. Applied to backpropagation
(`ConvexAnalysis.exists_clarkeSubdifferential_comp_layeredNetwork_eq_convexHull`), the values of
`D` at single points are not elements of `∂_C f`, but their limits from almost everywhere are. -/
theorem clarkeSubdifferential_eq_convexHull_limits_of_hasGradientAt (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hS : μ S = 0) (hD : ∀ y ∉ S, HasGradientAt f (D y) y) :
    clarkeSubdifferential f x = convexHull ℝ {u | ∃ xs : ℕ → H, Tendsto xs atTop (𝓝 x) ∧
      (∀ k, xs k ∉ S) ∧ Tendsto (fun k ↦ D (xs k)) atTop (𝓝 u)} := by
  rw [clarkeSubdifferential_eq_convexHull_gradientLimits hU hf hS]
  congr 1
  ext u
  rw [mem_gradientLimits]
  refine exists_congr fun xs ↦ and_congr Iff.rfl ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k ↦ (h1 k).1, ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun k ↦ ⟨h1 k, (hD _ (h1 k)).differentiableAt⟩, ?_⟩⟩
  · exact h2.congr fun k ↦ (hD _ (h1 k).1).gradient
  · exact h2.congr fun k ↦ (hD _ (h1 k)).gradient.symm

end ClarkeLimits

section NetworkClarke

universe u

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {W : ∀ n, EuclideanSpace ℝ (ι n) →L[ℝ] EuclideanSpace ℝ (ι (n + 1))}
  {b : ∀ n, EuclideanSpace ℝ (ι (n + 1))} {σ σ' : ∀ n, ι (n + 1) → ℝ → ℝ}

/-- **Clarke's generalized gradient of a network loss from backpropagation**: under the
hypotheses of `ConvexAnalysis.ae_hasGradientAt_comp_layeredNetwork`, there is a null set `S` such
that at every `x` near which `ℓ ∘ network` is Lipschitz, `∂_C (ℓ ∘ network) x` is the convex hull
of the limits of the backpropagation outputs `J† ∇ℓ` at points `x k → x` outside `S`. The output
at `x` itself need not lie in `∂_C (ℓ ∘ network) x`
(`ConvexAnalysis.two_mul_mem_clarkeSubdifferential_relu_sub_relu_neg_iff`). -/
theorem exists_clarkeSubdifferential_comp_layeredNetwork_eq_convexHull
    (μ : Measure (EuclideanSpace ℝ (ι 0))) [μ.IsAddHaarMeasure] {n : ℕ}
    (hσ : ∀ k < n, ∀ i, LocallyLipschitz (σ k i))
    (hK : ∀ k < n, ∀ i, {t | ¬DifferentiableAt ℝ (σ k i) t}.Countable)
    (hσ' : ∀ k < n, ∀ i t, DifferentiableAt ℝ (σ k i) t → HasDerivAt (σ k i) (σ' k i t) t)
    {ℓ : EuclideanSpace ℝ (ι n) → ℝ} (hℓ : Differentiable ℝ ℓ) :
    ∃ S, μ S = 0 ∧ ∀ x, ∀ U ∈ 𝓝 x, ∀ K : ℝ≥0,
      LipschitzOnWith K (ℓ ∘ layeredNetwork W b (fun k ↦ separableActivation (σ k)) n) U →
      clarkeSubdifferential (ℓ ∘ layeredNetwork W b (fun k ↦ separableActivation (σ k)) n) x =
        convexHull ℝ {u | ∃ xs : ℕ → EuclideanSpace ℝ (ι 0), Tendsto xs atTop (𝓝 x) ∧
          (∀ k, xs k ∉ S) ∧ Tendsto (fun k ↦ ContinuousLinearMap.adjoint
            (backprop W b σ σ' n (xs k))
              (∇ ℓ (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n (xs k))))
            atTop (𝓝 u)} := by
  have h := ae_hasGradientAt_comp_layeredNetwork (W := W) (b := b) μ hσ hK hσ' hℓ
  refine ⟨_, ae_iff.1 h, fun x U hU K hf ↦
    clarkeSubdifferential_eq_convexHull_limits_of_hasGradientAt hU hf (ae_iff.1 h) fun y hy ↦
      not_not.1 hy⟩

end NetworkClarke

end ConvexAnalysis
