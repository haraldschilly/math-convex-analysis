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
automatic differentiation with such a choice for layered networks with separable scalar
activations on Euclidean spaces, and proves:

* it computes the derivative wherever the network is smooth along the forward pass (the chain
  rule);
* it can be wrong at a kink, for every choice but one: for `x ↦ relu x - relu (-x) = x` it returns
  `2 s` at `0` when `relu' 0 = s` (a variant of the example of
  [BoltePauwels2020, Section 1.1][BoltePauwels2020]), and Clarke's sum rule
  [Clarke, Proposition 2.3.3][Clarke] gives only an inclusion there;
* it computes the derivative at almost every point, for every choice at the kinks at once, when
  the activations are Lipschitz near their kinks and have countably many of them. For the
  derivative in the input this is
  [BernerElbrachterGrohsJentzen2019, Theorem III.1, Section IV][BernerElbrachterGrohsJentzen2019];
  here it is also proved in any parameter (weights, biases, input);
* Clarke's generalized gradient of a network loss is the convex hull of limits of
  backpropagation outputs [Clarke, Theorem 2.5.1][Clarke].

The level-set lemma behind the almost-everywhere statement is a classical fact (for Lipschitz
functions [EvansGariepy2015, Theorem 3.3 (i)][EvansGariepy2015], as cited by
[BernerElbrachterGrohsJentzen2019]); it is
stated here for every function `g` on a finite-dimensional space, without regularity: at almost
every point of a level set at which `g` is differentiable, its derivative is `0`. Mathlib does not
have it.

## Main definitions

* `ConvexAnalysis.preactivation W b σ n x`: the pre-activation `W n x_n + b n` of layer `n` of the
  network `layeredNetwork W b (fun k ↦ separableActivation (σ k))` on the spaces
  `EuclideanSpace ℝ (ι n)` (`ConvexAnalysis.separableActivation` is in `ProxActivation.lean`).
* `ConvexAnalysis.jacobianProduct W d n`: the product `diag (d (n-1)) W (n-1) ⋯ diag (d 0) W 0`
  for given diagonal values `d k i`, a `ConvexAnalysis.linearNetwork`.
* `ConvexAnalysis.matrixWeight A`: the weights `x ↦ A k x` of matrices `A k`.
* `ConvexAnalysis.backprop W b σ σ' n x`: backpropagation with the chosen derivatives `σ' k i` of
  the activations, the Jacobian product with `d k i = σ' k i (y_k i)` at the pre-activations `y_k`.
* `ConvexAnalysis.paramNetwork x A σ n`, `ConvexAnalysis.paramBackprop x A σ σ' n`: a network
  whose pre-activations `A k p (z k p)` depend on a parameter `p` (the input, the weights and
  biases, or both), and automatic differentiation in `p` with the chosen derivatives.
* `ConvexAnalysis.reluDeriv s`: the derivative of ReLU with the value `s` at `0`.

## Main statements

* `ConvexAnalysis.ae_eq_zero_of_hasFDerivAt_of_eq`: **the derivative vanishes almost everywhere on
  a level set**, for every `g : E → F` with `E` finite-dimensional, no regularity assumed;
  `ConvexAnalysis.ae_eq_zero_of_hasFDerivAt_of_mem` for the preimage of a countable set. It
  follows from `ConvexAnalysis.ae_uniqueDiffWithinAt`: at almost every point of any set `s` (a
  Lebesgue density point), the tangent cone of `s` is the whole space
  (`ConvexAnalysis.tangentConeAt_eq_univ_of_tendsto_measure_inter_div`).
* `ConvexAnalysis.ae_forall_hasFDerivAt_separableActivation_comp`: the chain rule through a
  separable activation holds almost everywhere, uniformly in the choice at the kinks.
* `ConvexAnalysis.hasFDerivAt_layeredNetwork_backprop`: backpropagation is the Fréchet derivative
  where every activation is differentiable at its pre-activation.
* `ConvexAnalysis.ae_hasFDerivAt_layeredNetwork_backprop`: **backpropagation returns the
  derivative almost everywhere** [BernerElbrachterGrohsJentzen2019, Theorem III.1, Section IV]
  [BernerElbrachterGrohsJentzen2019], for locally Lipschitz activations differentiable outside a
  countable set and any choice of derivative at the kinks;
  `ConvexAnalysis.ae_forall_hasFDerivAt_layeredNetwork`: with an exceptional set independent of
  the choice, for activations Lipschitz near the points of countable sets `K k i` and choices that
  are the derivative off `K k i`; `ConvexAnalysis.ae_forall_hasFDerivAt_layeredNetwork_relu` for
  ReLU with all values `relu' 0` at once; `ConvexAnalysis.ae_hasFDerivAt_layeredNetwork_deriv` for
  Mathlib's `deriv`; `ConvexAnalysis.ae_backprop_eq`: all choices agree almost everywhere;
  `ConvexAnalysis.ae_hasGradientAt_comp_layeredNetwork`: the vector–Jacobian product `J† ∇ℓ` is
  the gradient of a loss `ℓ ∘ network` almost everywhere.
* `ConvexAnalysis.ae_forall_hasFDerivAt_paramNetwork`,
  `ConvexAnalysis.ae_forall_hasFDerivAt_layeredNetwork_param`: **the same in a parameter**, for
  weights `W k p`, biases `b k p` and input `x p` that depend differentiably on `p` in a
  finite-dimensional space; for ReLU and `p` the weights and biases this is the setting of
  [BertoinBolteGerchinovitzPauwels2021, Theorem 1][BertoinBolteGerchinovitzPauwels2021].
* `ConvexAnalysis.ReluSubReluNeg.backprop_eq_fderiv_iff`: **the counterexample**, backpropagation
  through `x ↦ relu x - relu (-x)` with `relu' 0 = s` is the derivative at `0` iff `s = 1 / 2`;
  `ConvexAnalysis.ReluSubReluNeg.adjoint_backprop_mem_clarkeSubdifferential_iff`: for the loss
  `v ↦ v 0`, the output `2 s e₀` lies in `∂_C (ℓ ∘ network) 0 = {e₀}` iff `s = 1 / 2`;
  `ConvexAnalysis.clarkeSubdifferential_relu_sub_relu_neg_ssubset`: Clarke's sum rule gives
  `{1} ⊂ [0, 1] + [0, 1] = [0, 2]` on `ℝ`;
  `ConvexAnalysis.two_mul_mem_clarkeSubdifferential_relu_sub_relu_neg_iff` and
  `ConvexAnalysis.two_mul_mem_clarkeSubdifferential_relu_add_neg_relu_neg_iff`: `2 s` lies in
  `{1}` iff `s = 1 / 2`, and in `[0, 2]` iff `s ∈ [0, 1]`.
* `ConvexAnalysis.clarkeSubdifferential_eq_convexHull_limits_of_hasGradientAt`: Clarke's gradient
  formula for any oracle that is the gradient outside a null set;
  `ConvexAnalysis.exists_clarkeSubdifferential_comp_layeredNetwork_eq_convexHull`: `∂_C` of a
  network loss is the convex hull of limits of backpropagation outputs.
* `ConvexAnalysis.locallyLipschitz_layeredNetwork`, `ConvexAnalysis.norm_jacobianProduct_le`.

## Implementation notes

The spaces are `EuclideanSpace ℝ (ι n)` for a family of finite types `ι : ℕ → Type u`, so that
the network is `ConvexAnalysis.layeredNetwork` of `LipschitzCertificate.lean` with the activation
operators `separableActivation (σ k)`; each neuron `i` of layer `k` has its own activation
`σ k i : ℝ → ℝ` and its own chosen derivative `σ' k i : ℝ → ℝ`. The chosen derivative is a
function on `ℝ`, not a value at the kink: it must be the derivative outside a countable set `K k i`
near whose points `σ k i` is Lipschitz, and is arbitrary on `K k i`. Mathlib's `deriv (σ k i)` is
one such choice (for ReLU it is `reluDeriv 0`, the choice of PyTorch).

`backprop W b σ σ' n x : EuclideanSpace ℝ (ι 0) →L[ℝ] EuclideanSpace ℝ (ι n)` is the Jacobian
that automatic differentiation computes: `jacobianProduct W d n`, the linear network of the factors
`diag (d k) ∘ W k` with the diagonal maps `Matrix.toEuclideanCLM (Matrix.diagonal d)` of
`EquilibriumNetwork.lean`, at `d k i = σ' k i (y_k i)`. Forward and reverse mode multiply the same
factors in different orders; reverse mode computes the vector–Jacobian product `J_n† v` from the
last layer down (`ConvexAnalysis.adjoint_backprop_succ`). Separating the product from the forward
pass serves the next steps: a conservative Jacobian collects `jacobianProduct W d n` over sets of
values `d k i` (`ConvexAnalysis.backpropJacobians` in `ConservativeField.lean`), and a bound on
the backward pass by interval arithmetic bounds the same product factor by factor. Taking
`d k i ∈ ∂_C (σ k i) (y_k i)` gives a conservative field only for activations that are path
differentiable [BoltePauwels2021, Corollary 2, Proposition 2]
[BoltePauwels2021] (for example convex, Clarke regular or definable ones); for a general Lipschitz
activation, such as a Volterra-type function, it need not.

The almost-everywhere theorems are proved once, for a parameter `p` in a finite-dimensional space
(`ConvexAnalysis.ae_forall_hasFDerivAt_paramNetwork`); the derivative in the input is the case
`p = x` (`ConvexAnalysis.paramBackprop_eq_backprop`). The proof is an induction over the layers,
through the chain rule at kinks `ConvexAnalysis.hasFDerivAt_separableActivation_comp`: a
coordinate `G · i` of the pre-activation either avoids `K i` at `p` (classical chain rule) or
sits at a point `c ∈ K i`, and then `p` lies in the level set `{G · i = c}`. At almost every such
`p` the derivative of `G · i` is `0` (Lebesgue's density theorem,
`Besicovitch.ae_tendsto_measure_inter_div`, gives unique derivatives within the level set), and
`σ i ∘ G · i` has derivative `0` as `σ i` is Lipschitz near `c`
(`ConvexAnalysis.HasFDerivAt.comp_of_eq_zero`); the chosen value `σ' i c` multiplies a zero row.
The exceptional sets depend on the forward pass only, so one null set serves all choices `σ'`.
Rademacher's theorem is not needed.

Countability of the kinks is a restriction of this proof, not of the mathematics: for locally
Lipschitz activations the derivative of `G · i` vanishes almost everywhere on the preimage of any
null set (by the coarea formula, or the chain rule of Ambrosio and Dal Maso), which would give
the theorem for arbitrary locally Lipschitz activations. That is not formalized.

Relation to the literature. [BernerElbrachterGrohsJentzen2019, Theorem III.1]
[BernerElbrachterGrohsJentzen2019] proves the almost-everywhere statement for ReLU networks in the
input, for any value of `relu' 0`, by the same induction over the layers with the level-set
lemma; their Section IV extends it to locally Lipschitz activations with countably many points of
non-differentiability. This file formalizes that result and adds a separate activation and an
arbitrary choice for each neuron, an exceptional set independent of the choice, the derivative in
any parameter, and the level-set lemma for an arbitrary `g`.
[BoltePauwels2021, Corollaries 5 and 6][BoltePauwels2021] prove that automatic differentiation
equals the gradient outside a finite union of manifolds of dimension at most `d - 1`, for
programs whose primitives and chosen derivatives are definable in an o-minimal structure, via
conservative fields and Whitney stratifications;
[BoltePauwels2021, Remark 11][BoltePauwels2021] concerns general compositions, and for layered
networks with separable activations the almost-everywhere statement was proved without
definability by [BernerElbrachterGrohsJentzen2019].
[LeeYuRivalYang2020, Theorem 12, Corollary 13][LeeYuRivalYang2020] prove that automatic
differentiation computes an "intensional derivative", equal to the derivative almost everywhere,
for programs built from piecewise analytic primitives with branching; Corollary 13 covers ReLU
with any value of `relu' 0`. The results here need neither definability [BoltePauwels2021] nor
piecewise analyticity [LeeYuRivalYang2020]; in turn, the primitives of [LeeYuRivalYang2020] need
not be Lipschitz, and both cover general programs and all variables. Their
[Proposition 3][LeeYuRivalYang2020] shows that a chain rule with arbitrary values at
non-differentiable points can fail on a set of positive measure for continuous functions that are
differentiable almost everywhere (a Cantor function, which is not Lipschitz), which is why the
activations here are assumed Lipschitz near their kinks.

Mathlib has the density theorem and tangent cones, but not the level-set lemma, unique
differentiability at density points, ReLU, or automatic differentiation; no open pull request
covers them (searched on 2026-12-02 for "relu", "level set fderiv", "density point", "automatic
differentiation", "backpropagation", "tangentConeAt density", "uniqueDiffWithinAt ae").

Conservative fields and their chain rule along absolutely continuous curves are in
`ConservativeField.lean`; the matrix form of the Jacobian product for weights
`ConvexAnalysis.matrixWeight A` is `ConvexAnalysis.jacobianProduct_matrixWeight` in
`NetworkVerification.lean`. Not formalized: arbitrary locally Lipschitz activations (see above)
and the finite union of manifolds of [BoltePauwels2021].

## References

The numbers of results of [BoltePauwels2021] are those of the journal version.

* [J. Berner, D. Elbrächter, P. Grohs, A. Jentzen, *Towards a regularity theory for ReLU networks
  – chain rule and global error estimates*][BernerElbrachterGrohsJentzen2019], SampTA 2019,
  Theorem III.1, Section IV; arXiv:1905.04992.
* [J. Bolte, E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic
  gradient methods and deep learning*][BoltePauwels2021], Math. Program. 188 (2021),
  Corollaries 2, 5 and 6, Proposition 2, Remark 11.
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
* [L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*][EvansGariepy2015],
  revised edition, CRC Press, 2015, Theorem 3.3 (i) (as cited by
  [BernerElbrachterGrohsJentzen2019]).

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

/-- **The tangent cone is the whole space at almost every point of a set**: for every set `s`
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

section AeSeparable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- **The chain rule through a separable activation holds almost everywhere, uniformly in the
choice of derivative at the kinks.** Let each `φ i` be Lipschitz near every point of a countable
set `K i`. At almost every `x` the following holds for every `G'` and every `φ'`: if `G` has the
derivative `G'` at `x` and `φ' i t` is the derivative of `φ i` at every `t ∉ K i`, then
`y ↦ (φ i (G y i))ᵢ` has the derivative `diag (φ' i (G x i)) ∘ G'` at `x`. The exceptional set
depends only on `G`, `φ` and `K`. Where `G x i ∈ K i`, the coordinate `G · i` has derivative `0`
at almost every such `x` (`ConvexAnalysis.ae_eq_zero_of_hasFDerivAt_of_mem`), so the value
`φ' i (G x i)` does not matter. -/
theorem ae_forall_hasFDerivAt_separableActivation_comp (G : E → EuclideanSpace ℝ ι)
    {φ : ι → ℝ → ℝ} {K : ι → Set ℝ} (hK : ∀ i, (K i).Countable)
    (hL : ∀ i, ∀ t ∈ K i, ∃ L : ℝ≥0, ∃ U ∈ 𝓝 t, LipschitzOnWith L (φ i) U) :
    ∀ᵐ x ∂μ, ∀ (G' : E →L[ℝ] EuclideanSpace ℝ ι) (φ' : ι → ℝ → ℝ), HasFDerivAt G G' x →
      (∀ i, ∀ t ∉ K i, HasDerivAt (φ i) (φ' i t) t) →
      HasFDerivAt (fun y ↦ separableActivation φ (G y))
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ φ' i (G x i))).comp G') x := by
  have h0 : ∀ᵐ x ∂μ, ∀ i, G x i ∈ K i →
      ∀ g' : E →L[ℝ] ℝ, HasFDerivAt (fun y ↦ G y i) g' x → g' = 0 :=
    ae_all_iff.2 fun i ↦ ae_eq_zero_of_hasFDerivAt_of_mem μ (g := fun y ↦ G y i) (hK i)
  filter_upwards [h0] with x h0x G' φ' hG hφ'
  refine hasFDerivAt_separableActivation_comp hG fun i ↦ ?_
  by_cases hk : G x i ∈ K i
  · obtain ⟨L, U, hU, hLU⟩ := hL i _ hk
    refine Or.inr ⟨⟨L, U, hU, hLU⟩, h0x i hk _ ?_⟩
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp] at hG
    exact hasFDerivWithinAt_univ.1 (hG i)
  · exact Or.inl (hφ' i _ hk)

end AeSeparable

section LocallyLipschitz

variable {ι : Type*} [Fintype ι]

/-- A separable activation of locally Lipschitz functions is locally Lipschitz. -/
theorem locallyLipschitz_separableActivation {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, LocallyLipschitz (φ i)) : LocallyLipschitz (separableActivation φ) := by
  have hF : LocallyLipschitz fun (v : ι → ℝ) i ↦ φ i (v i) := by
    intro v
    choose K U hU hL using fun i ↦ hφ i (v i)
    refine ⟨∑ i, K i, Set.pi univ U, set_pi_mem_nhds finite_univ fun i _ ↦ hU i, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' ↦ ?_
    refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
    calc dist (φ i (w i)) (φ i (w' i)) ≤ K i * dist (w i) (w' i) :=
          (hL i).dist_le_mul _ (hw i trivial) _ (hw' i trivial)
      _ ≤ (∑ j, K j : ℝ≥0) * dist w w' := by
          gcongr
          · exact Finset.single_le_sum (fun j _ ↦ bot_le) (Finset.mem_univ i)
          · exact dist_le_pi_dist w w' i
  have e : separableActivation φ =
      WithLp.toLp 2 ∘ (fun (v : ι → ℝ) i ↦ φ i (v i)) ∘ WithLp.ofLp := rfl
  rw [e]
  exact (PiLp.lipschitzWith_toLp 2 fun _ : ι ↦ ℝ).locallyLipschitz.comp
    (hF.comp (PiLp.lipschitzWith_ofLp 2 fun _ : ι ↦ ℝ).locallyLipschitz)

end LocallyLipschitz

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

/-! ### Networks with a parameter -/

section Parameter

universe u

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P → EuclideanSpace ℝ (ι 0)}
  {A : ∀ k, P → EuclideanSpace ℝ (ι k) → EuclideanSpace ℝ (ι (k + 1))}
  {σ : ∀ k, ι (k + 1) → ℝ → ℝ}

/-- The **forward pass of a network with a parameter** `p ∈ P`: `z 0 p = x p` and
`z (k + 1) p = (σ k i (A k p (z k p) i))ᵢ`. With `A k p v = W k p v + b k p` this is the
layered network with weights and biases depending on `p`
(`ConvexAnalysis.paramNetwork_affine`); the parameter can be the input, the weights and biases, or
all of them. -/
def paramNetwork (x : P → EuclideanSpace ℝ (ι 0))
    (A : ∀ k, P → EuclideanSpace ℝ (ι k) → EuclideanSpace ℝ (ι (k + 1)))
    (σ : ∀ k, ι (k + 1) → ℝ → ℝ) : ∀ n, P → EuclideanSpace ℝ (ι n)
  | 0 => x
  | n + 1 => fun p ↦ separableActivation (σ n) (A n p (paramNetwork x A σ n p))

/-- The pre-activation `A n p (z n p)` of layer `n` of a network with a parameter. -/
def paramPreactivation (x : P → EuclideanSpace ℝ (ι 0))
    (A : ∀ k, P → EuclideanSpace ℝ (ι k) → EuclideanSpace ℝ (ι (k + 1)))
    (σ : ∀ k, ι (k + 1) → ℝ → ℝ) (n : ℕ) (p : P) : EuclideanSpace ℝ (ι (n + 1)) :=
  A n p (paramNetwork x A σ n p)

/-- **Automatic differentiation in the parameter with chosen derivatives at kinks**:
`J 0 p = x' p` and `J (k + 1) p = diag (σ' k (y_k)) ∘ A'_k ∘ (id, J k p)`, where `y_k` is the
pre-activation and `A'_k` the derivative of `(p, v) ↦ A k p v` at `(p, z k p)`. The smooth parts
are differentiated exactly (`fderiv`); only the scalar activations use the chosen derivatives
`σ' k i`. -/
noncomputable def paramBackprop (x : P → EuclideanSpace ℝ (ι 0))
    (A : ∀ k, P → EuclideanSpace ℝ (ι k) → EuclideanSpace ℝ (ι (k + 1)))
    (σ σ' : ∀ k, ι (k + 1) → ℝ → ℝ) : ∀ n, P → P →L[ℝ] EuclideanSpace ℝ (ι n)
  | 0 => fderiv ℝ x
  | n + 1 => fun p ↦
    (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun i ↦ σ' n i (paramPreactivation x A σ n p i))).comp
      ((fderiv ℝ (Function.uncurry (A n)) (p, paramNetwork x A σ n p)).comp
        ((ContinuousLinearMap.id ℝ P).prod (paramBackprop x A σ σ' n p)))

omit [∀ n, DecidableEq (ι n)] in
/-- The pre-activation of layer `n` has the derivative `A'_n ∘ (id, J)` where the first `n` layers
have the derivative `J`. -/
theorem hasFDerivAt_paramPreactivation {n : ℕ} {p : P}
    {J : P →L[ℝ] EuclideanSpace ℝ (ι n)} (h : HasFDerivAt (paramNetwork x A σ n) J p)
    (hA : DifferentiableAt ℝ (Function.uncurry (A n)) (p, paramNetwork x A σ n p)) :
    HasFDerivAt (paramPreactivation x A σ n)
      ((fderiv ℝ (Function.uncurry (A n)) (p, paramNetwork x A σ n p)).comp
        ((ContinuousLinearMap.id ℝ P).prod J)) p := by
  have h2 := hA.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk h)
  exact h2

/-- **The layerwise induction**: if `x` and the maps `A k` are differentiable and every layer
`k < n` satisfies the chain rule through its activation at `p` with the chosen derivatives `σ' k`,
then `paramBackprop x A σ σ' n p` is the derivative of the network at `p`. -/
theorem hasFDerivAt_paramNetwork {σ' : ∀ k, ι (k + 1) → ℝ → ℝ} {n : ℕ} {p : P}
    (hx : DifferentiableAt ℝ x p)
    (hA : ∀ k < n, DifferentiableAt ℝ (Function.uncurry (A k)) (p, paramNetwork x A σ k p))
    (hstep : ∀ k < n, ∀ G' : P →L[ℝ] EuclideanSpace ℝ (ι (k + 1)),
      HasFDerivAt (paramPreactivation x A σ k) G' p →
      HasFDerivAt (fun q ↦ separableActivation (σ k) (paramPreactivation x A σ k q))
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.diagonal fun i ↦ σ' k i (paramPreactivation x A σ k p i))).comp G') p) :
    HasFDerivAt (paramNetwork x A σ n) (paramBackprop x A σ σ' n p) p := by
  induction n with
  | zero => exact hx.hasFDerivAt
  | succ n ih =>
    exact hstep n n.lt_succ_self _ (hasFDerivAt_paramPreactivation
      (ih (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk)) fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
      (hA n n.lt_succ_self))

/-- **Automatic differentiation in a parameter returns the derivative almost everywhere,
uniformly in the choice at the kinks.** Let `x` and `(p, v) ↦ A k p v` be differentiable and let
each activation `σ k i` be Lipschitz near every point of a countable set `K k i`. Then for almost
every `p` (for any Haar measure on the finite-dimensional `P`), for every `σ'` that is the
derivative of `σ k i` outside `K k i`, `paramBackprop x A σ σ' n p` is the derivative of the
network at `p`. The exceptional set does not depend on `σ'`. This covers the derivative in the
input, in the weights and biases, or in both (`ConvexAnalysis.ae_forall_hasFDerivAt_layeredNetwork`,
`ConvexAnalysis.ae_forall_hasFDerivAt_layeredNetwork_param`). -/
theorem ae_forall_hasFDerivAt_paramNetwork [FiniteDimensional ℝ P] [MeasurableSpace P]
    [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure] {n : ℕ}
    {K : ∀ k, ι (k + 1) → Set ℝ} (hx : Differentiable ℝ x)
    (hA : ∀ k < n, Differentiable ℝ (Function.uncurry (A k)))
    (hK : ∀ k < n, ∀ i, (K k i).Countable)
    (hL : ∀ k < n, ∀ i, ∀ t ∈ K k i, ∃ L : ℝ≥0, ∃ U ∈ 𝓝 t, LipschitzOnWith L (σ k i) U) :
    ∀ᵐ p ∂μ, ∀ σ' : ∀ k, ι (k + 1) → ℝ → ℝ,
      (∀ k < n, ∀ i, ∀ t ∉ K k i, HasDerivAt (σ k i) (σ' k i t) t) →
      HasFDerivAt (paramNetwork x A σ n) (paramBackprop x A σ σ' n p) p := by
  have h0 := ae_all_iff.2 fun k : Fin n ↦ ae_forall_hasFDerivAt_separableActivation_comp μ
    (paramPreactivation x A σ k) (hK k k.2) (hL k k.2)
  filter_upwards [h0] with p hp σ' hσ'
  exact hasFDerivAt_paramNetwork (hx p) (fun k hk ↦ hA k hk _)
    fun k hk G' hG ↦ hp ⟨k, hk⟩ G' (σ' k) hG (hσ' k hk)

omit [∀ n, DecidableEq (ι n)] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A network with an affine parameterization `A k p v = W k p v + b k p` is the layered network
with the weights `W k p` and biases `b k p`, applied to `x p`. -/
theorem paramNetwork_affine (W : ∀ k, P → EuclideanSpace ℝ (ι k) →L[ℝ] EuclideanSpace ℝ (ι (k + 1)))
    (b : ∀ k, P → EuclideanSpace ℝ (ι (k + 1))) (x : P → EuclideanSpace ℝ (ι 0)) (n : ℕ)
    (p : P) :
    paramNetwork x (fun k p v ↦ W k p v + b k p) σ n p =
      layeredNetwork (fun k ↦ W k p) (fun k ↦ b k p) (fun k ↦ separableActivation (σ k)) n
        (x p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change separableActivation (σ n) (W n p (paramNetwork x _ σ n p) + b n p) = _
    rw [ih]
    rfl

omit [∀ n, DecidableEq (ι n)] in
/-- The map `(p, v) ↦ W p v + b p` is differentiable for differentiable `W` and `b`. -/
theorem differentiable_uncurry_affine {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {W : P → F →L[ℝ] G} {b : P → G}
    (hW : Differentiable ℝ W) (hb : Differentiable ℝ b) :
    Differentiable ℝ (Function.uncurry fun p v ↦ W p v + b p) :=
  ((hW.comp differentiable_fst).clm_apply differentiable_snd).add (hb.comp differentiable_fst)

/-- **Backpropagation in the weights, biases and input returns the derivative almost
everywhere**, uniformly in the choice at the kinks: for weights `W k p`, biases `b k p` and input
`x p` that depend differentiably on a parameter `p` in a finite-dimensional space (for example
`p` the vector of all weights and biases, or of the input), and activations as in
`ConvexAnalysis.ae_forall_hasFDerivAt_paramNetwork`. For ReLU and the parameter the weights and
biases, this is the analogue for layered networks without a loss of
[BertoinBolteGerchinovitzPauwels2021, Theorem 1][BertoinBolteGerchinovitzPauwels2021], which is
stated for ReLU training problems with elementary log-exp losses, uniformly in `relu' 0 = s` for
`s ∈ [-T, T]`, attributed to [BoltePauwels2021], and gives a finite union of manifolds rather
than a null set. -/
theorem ae_forall_hasFDerivAt_layeredNetwork_param [FiniteDimensional ℝ P] [MeasurableSpace P]
    [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure] {n : ℕ}
    {W : ∀ k, P → EuclideanSpace ℝ (ι k) →L[ℝ] EuclideanSpace ℝ (ι (k + 1))}
    {b : ∀ k, P → EuclideanSpace ℝ (ι (k + 1))} {K : ∀ k, ι (k + 1) → Set ℝ}
    (hW : ∀ k < n, Differentiable ℝ (W k)) (hb : ∀ k < n, Differentiable ℝ (b k))
    (hx : Differentiable ℝ x) (hK : ∀ k < n, ∀ i, (K k i).Countable)
    (hL : ∀ k < n, ∀ i, ∀ t ∈ K k i, ∃ L : ℝ≥0, ∃ U ∈ 𝓝 t, LipschitzOnWith L (σ k i) U) :
    ∀ᵐ p ∂μ, ∀ σ' : ∀ k, ι (k + 1) → ℝ → ℝ,
      (∀ k < n, ∀ i, ∀ t ∉ K k i, HasDerivAt (σ k i) (σ' k i t) t) →
      HasFDerivAt (fun p ↦ layeredNetwork (fun k ↦ W k p) (fun k ↦ b k p)
          (fun k ↦ separableActivation (σ k)) n (x p))
        (paramBackprop x (fun k p v ↦ W k p v + b k p) σ σ' n p) p := by
  filter_upwards [ae_forall_hasFDerivAt_paramNetwork μ (A := fun k p v ↦ W k p v + b k p) hx
    (fun k hk ↦ differentiable_uncurry_affine (hW k hk) (hb k hk)) hK hL] with p hp σ' hσ'
  have e : (fun p ↦ layeredNetwork (fun k ↦ W k p) (fun k ↦ b k p)
      (fun k ↦ separableActivation (σ k)) n (x p)) =
      paramNetwork x (fun k p v ↦ W k p v + b k p) σ n :=
    funext fun p ↦ (paramNetwork_affine W b x n p).symm
  rw [e]
  exact hp σ' hσ'

end Parameter

/-! ### Layered networks: the derivative in the input -/

section Network

universe u

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {W : ∀ n, EuclideanSpace ℝ (ι n) →L[ℝ] EuclideanSpace ℝ (ι (n + 1))}
  {b : ∀ n, EuclideanSpace ℝ (ι (n + 1))} {σ σ' : ∀ n, ι (n + 1) → ℝ → ℝ}

/-- The weight `x ↦ A k x` on `EuclideanSpace ℝ (ι k)` of a matrix `A k`. The matrix form of
`ConvexAnalysis.jacobianProduct` and `ConvexAnalysis.backprop` for these weights is
`ConvexAnalysis.jacobianProduct_matrixWeight` in `NetworkVerification.lean`. -/
noncomputable def matrixWeight (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ) (k : ℕ) :
    EuclideanSpace ℝ (ι k) →L[ℝ] EuclideanSpace ℝ (ι (k + 1)) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A k))

/-- The coordinates of `ConvexAnalysis.matrixWeight`. -/
theorem ofLp_matrixWeight_apply (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (ι k)) :
    WithLp.ofLp (matrixWeight A k x) = (A k).mulVec (WithLp.ofLp x) :=
  rfl

/-- The **pre-activation** `W n x_n + b n` of layer `n` of the network with separable activations
`σ k`, where `x_n` is the output of the first `n` layers. -/
noncomputable def preactivation (W : ∀ n, EuclideanSpace ℝ (ι n) →L[ℝ] EuclideanSpace ℝ (ι (n + 1)))
    (b : ∀ n, EuclideanSpace ℝ (ι (n + 1))) (σ : ∀ n, ι (n + 1) → ℝ → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (ι 0)) : EuclideanSpace ℝ (ι (n + 1)) :=
  W n (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n x) + b n

/-- The **Jacobian product** `diag (d (n-1)) ∘ W (n-1) ∘ ⋯ ∘ diag (d 0) ∘ W 0` for given diagonal
values `d k i`: the linear network (`ConvexAnalysis.linearNetwork`) of the factors
`diag (d k) ∘ W k`. It does not depend on a forward pass; backpropagation is the case
`d k i = σ' k i (y_k i)`, and a conservative field collects it over sets of values `d k i`. -/
noncomputable def jacobianProduct
    (W : ∀ n, EuclideanSpace ℝ (ι n) →L[ℝ] EuclideanSpace ℝ (ι (n + 1)))
    (d : ∀ n, ι (n + 1) → ℝ) (n : ℕ) : EuclideanSpace ℝ (ι 0) →L[ℝ] EuclideanSpace ℝ (ι n) :=
  linearNetwork (fun k ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (d k))).comp (W k)) n

/-- **Backpropagation with a chosen derivative at kinks**: the Jacobian product
`diag (σ' (n-1) (y_{n-1})) W (n-1) ⋯ diag (σ' 0 (y_0)) W 0` with the chosen derivatives `σ' k i` at
the pre-activations `y_k = preactivation W b σ k x`. This is the Jacobian that automatic
differentiation computes for the network `layeredNetwork W b (fun k ↦ separableActivation (σ k)) n`
when it uses `σ' k i` as the derivative of `σ k i`; reverse mode applies its adjoint to a
cotangent vector (`ConvexAnalysis.adjoint_backprop_succ`). -/
noncomputable def backprop (W : ∀ n, EuclideanSpace ℝ (ι n) →L[ℝ] EuclideanSpace ℝ (ι (n + 1)))
    (b : ∀ n, EuclideanSpace ℝ (ι (n + 1))) (σ σ' : ∀ n, ι (n + 1) → ℝ → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (ι 0)) : EuclideanSpace ℝ (ι 0) →L[ℝ] EuclideanSpace ℝ (ι n) :=
  jacobianProduct W (fun k i ↦ σ' k i (preactivation W b σ k x i)) n

/-- Backpropagation through no layers is the identity. -/
@[simp]
theorem backprop_zero (x : EuclideanSpace ℝ (ι 0)) :
    backprop W b σ σ' 0 x = ContinuousLinearMap.id ℝ _ :=
  rfl

/-- Backpropagation through one more layer. -/
theorem backprop_succ (n : ℕ) (x : EuclideanSpace ℝ (ι 0)) :
    backprop W b σ σ' (n + 1) x =
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun i ↦ σ' n i (preactivation W b σ n x i))).comp (W n)).comp
        (backprop W b σ σ' n x) :=
  rfl

/-- The Jacobian product is bounded by the product of the norms of its factors. -/
theorem norm_jacobianProduct_le (d : ∀ n, ι (n + 1) → ℝ) (n : ℕ) :
    ‖jacobianProduct W d n‖ ≤ ∏ k ∈ Finset.range n,
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (d k))).comp (W k)‖ := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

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

omit [∀ n, DecidableEq (ι n)] in
/-- A layered network with locally Lipschitz scalar activations is locally Lipschitz. -/
theorem locallyLipschitz_layeredNetwork {n : ℕ} (hσ : ∀ k < n, ∀ i, LocallyLipschitz (σ k i)) :
    LocallyLipschitz (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n) := by
  induction n with
  | zero => exact LipschitzWith.id.locallyLipschitz
  | succ n ih =>
    have h := (locallyLipschitz_separableActivation (hσ n n.lt_succ_self)).comp
      ((((W n).contDiff.add contDiff_const).locallyLipschitz (f := fun v ↦ W n v + b n)).comp
        (ih fun k hk ↦ hσ k (Nat.lt_succ_of_lt hk)))
    exact h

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
    rw [backprop_succ, ContinuousLinearMap.comp_assoc]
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

/-- Backpropagation in the input is automatic differentiation in the parameter `p = x` of the
network with `A k p v = W k v + b k`. -/
theorem paramBackprop_eq_backprop (n : ℕ) (p : EuclideanSpace ℝ (ι 0)) :
    paramBackprop id (fun k _ v ↦ W k v + b k) σ σ' n p = backprop W b σ σ' n p := by
  induction n with
  | zero => exact fderiv_id
  | succ n ih =>
    have hA : HasFDerivAt (Function.uncurry fun (_ : EuclideanSpace ℝ (ι 0)) v ↦ W n v + b n)
        ((W n).comp (ContinuousLinearMap.snd ℝ _ _))
        (p, paramNetwork id (fun k _ v ↦ W k v + b k) σ n p) := by
      have h2 := ((W n).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (ι 0))
        (EuclideanSpace ℝ (ι n)))).hasFDerivAt.add_const (b n)
        (x := (p, paramNetwork id (fun k _ v ↦ W k v + b k) σ n p))
      exact h2
    have hy : paramPreactivation id (fun k _ v ↦ W k v + b k) σ n p = preactivation W b σ n p := by
      change W n (paramNetwork id _ σ n p) + b n = _
      rw [paramNetwork_affine (fun k _ ↦ W k) (fun k _ ↦ b k) id n p]
      rfl
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦
      σ' n i (paramPreactivation id (fun k _ v ↦ W k v + b k) σ n p i))).comp
      ((fderiv ℝ (Function.uncurry fun (_ : EuclideanSpace ℝ (ι 0)) v ↦ W n v + b n)
        (p, paramNetwork id (fun k _ v ↦ W k v + b k) σ n p)).comp
        ((ContinuousLinearMap.id ℝ _).prod
          (paramBackprop id (fun k _ v ↦ W k v + b k) σ σ' n p))) = _
    rw [hA.fderiv, ih, hy, backprop_succ, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.snd_comp_prod]

/-- **Backpropagation returns the derivative almost everywhere, uniformly in the choice at the
kinks**: let each activation `σ k i` be Lipschitz near every point of a countable set `K k i`.
Then for almost every input `x`, for every `σ'` that is the derivative of `σ k i` outside
`K k i`, `backprop W b σ σ' n x` is the derivative of the network at `x`; the exceptional set does
not depend on `σ'`. [BernerElbrachterGrohsJentzen2019, Theorem III.1, Section IV]
[BernerElbrachterGrohsJentzen2019] for one choice of `σ'`. -/
theorem ae_forall_hasFDerivAt_layeredNetwork (μ : Measure (EuclideanSpace ℝ (ι 0)))
    [μ.IsAddHaarMeasure] {n : ℕ} {K : ∀ k, ι (k + 1) → Set ℝ}
    (hK : ∀ k < n, ∀ i, (K k i).Countable)
    (hL : ∀ k < n, ∀ i, ∀ t ∈ K k i, ∃ L : ℝ≥0, ∃ U ∈ 𝓝 t, LipschitzOnWith L (σ k i) U) :
    ∀ᵐ x ∂μ, ∀ σ' : ∀ k, ι (k + 1) → ℝ → ℝ,
      (∀ k < n, ∀ i, ∀ t ∉ K k i, HasDerivAt (σ k i) (σ' k i t) t) →
      HasFDerivAt (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n)
        (backprop W b σ σ' n x) x := by
  filter_upwards [ae_forall_hasFDerivAt_layeredNetwork_param μ (W := fun k _ ↦ W k)
    (b := fun k _ ↦ b k) (x := id) (fun _ _ ↦ differentiable_const _)
    (fun _ _ ↦ differentiable_const _) differentiable_id hK hL] with x hx σ' hσ'
  have h := hx σ' hσ'
  rw [paramBackprop_eq_backprop] at h
  exact h

/-- **Backpropagation returns the derivative almost everywhere, for every choice of derivative
at the kinks** [BernerElbrachterGrohsJentzen2019, Theorem III.1, Section IV]
[BernerElbrachterGrohsJentzen2019]. Let the scalar activations `σ k i` of the first `n` layers be
locally Lipschitz and differentiable outside a countable set, and let `σ' k i t` be the derivative
of `σ k i` at every `t` where it exists, with arbitrary values at the other points. Then for almost
every input `x` (for any Haar measure, e.g. Lebesgue measure), `backprop W b σ σ' n x` is the
Fréchet derivative of the network at `x`. [BernerElbrachterGrohsJentzen2019] proves this for ReLU
and sketches it for these activations with `σ' = 0` at the kinks; here each neuron has its own
activation and its own choice. The proof is an induction over the layers: at almost every `x`
where a pre-activation coordinate sits at a kink, the derivative of that coordinate vanishes
(`ConvexAnalysis.ae_eq_zero_of_hasFDerivAt_of_mem`), so the chosen value is multiplied by a zero
row (`ConvexAnalysis.ae_forall_hasFDerivAt_separableActivation_comp`). -/
theorem ae_hasFDerivAt_layeredNetwork_backprop (μ : Measure (EuclideanSpace ℝ (ι 0)))
    [μ.IsAddHaarMeasure] {n : ℕ} (hσ : ∀ k < n, ∀ i, LocallyLipschitz (σ k i))
    (hK : ∀ k < n, ∀ i, {t | ¬DifferentiableAt ℝ (σ k i) t}.Countable)
    (hσ' : ∀ k < n, ∀ i t, DifferentiableAt ℝ (σ k i) t → HasDerivAt (σ k i) (σ' k i t) t) :
    ∀ᵐ x ∂μ, HasFDerivAt (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n)
      (backprop W b σ σ' n x) x := by
  filter_upwards [ae_forall_hasFDerivAt_layeredNetwork μ (W := W) (b := b)
    (K := fun k i ↦ {t | ¬DifferentiableAt ℝ (σ k i) t}) hK fun k hk i t _ ↦ hσ k hk i t]
    with x hx
  exact hx σ' fun k hk i t ht ↦ hσ' k hk i t (not_not.1 ht)

/-- Backpropagation with Mathlib's `deriv` as the choice at the kinks (for ReLU, `relu' 0 = 0`,
`ConvexAnalysis.deriv_relu`) returns the derivative almost everywhere. -/
theorem ae_hasFDerivAt_layeredNetwork_deriv (μ : Measure (EuclideanSpace ℝ (ι 0)))
    [μ.IsAddHaarMeasure] {n : ℕ} (hσ : ∀ k < n, ∀ i, LocallyLipschitz (σ k i))
    (hK : ∀ k < n, ∀ i, {t | ¬DifferentiableAt ℝ (σ k i) t}.Countable) :
    ∀ᵐ x ∂μ, HasFDerivAt (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n)
      (backprop W b σ (fun k i ↦ deriv (σ k i)) n x) x :=
  ae_hasFDerivAt_layeredNetwork_backprop μ hσ hK fun _ _ _ _ h ↦ h.hasDerivAt

/-- **The choice of derivative at the kinks does not matter almost everywhere**: for activations
Lipschitz near the points of countable sets `K k i`, at almost every input all choices `σ'` that
are the derivative outside `K k i` give the same backpropagation output. -/
theorem ae_backprop_eq (μ : Measure (EuclideanSpace ℝ (ι 0))) [μ.IsAddHaarMeasure] {n : ℕ}
    {K : ∀ k, ι (k + 1) → Set ℝ} (hK : ∀ k < n, ∀ i, (K k i).Countable)
    (hL : ∀ k < n, ∀ i, ∀ t ∈ K k i, ∃ L : ℝ≥0, ∃ U ∈ 𝓝 t, LipschitzOnWith L (σ k i) U) :
    ∀ᵐ x ∂μ, ∀ σ' σ'' : ∀ k, ι (k + 1) → ℝ → ℝ,
      (∀ k < n, ∀ i, ∀ t ∉ K k i, HasDerivAt (σ k i) (σ' k i t) t) →
      (∀ k < n, ∀ i, ∀ t ∉ K k i, HasDerivAt (σ k i) (σ'' k i t) t) →
      backprop W b σ σ' n x = backprop W b σ σ'' n x := by
  filter_upwards [ae_forall_hasFDerivAt_layeredNetwork μ (W := W) (b := b) hK hL]
    with x hx σ' σ'' h' h''
  exact (hx σ' h').unique (hx σ'' h'')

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
  rw [backprop_succ, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hD]

/-- **Backpropagation computes the gradient of a loss almost everywhere**: for a loss `ℓ` on the
output space, differentiable at the outputs of the network, and activations as in
`ConvexAnalysis.ae_hasFDerivAt_layeredNetwork_backprop`, at almost every input `x` the gradient
of `ℓ ∘ network` is the vector–Jacobian product `J† ∇ℓ (network x)` with
`J = backprop W b σ σ' n x`. -/
theorem ae_hasGradientAt_comp_layeredNetwork (μ : Measure (EuclideanSpace ℝ (ι 0)))
    [μ.IsAddHaarMeasure] {n : ℕ} (hσ : ∀ k < n, ∀ i, LocallyLipschitz (σ k i))
    (hK : ∀ k < n, ∀ i, {t | ¬DifferentiableAt ℝ (σ k i) t}.Countable)
    (hσ' : ∀ k < n, ∀ i t, DifferentiableAt ℝ (σ k i) t → HasDerivAt (σ k i) (σ' k i t) t)
    {ℓ : EuclideanSpace ℝ (ι n) → ℝ}
    (hℓ : ∀ x, DifferentiableAt ℝ ℓ (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n x)) :
    ∀ᵐ x ∂μ, HasGradientAt (ℓ ∘ layeredNetwork W b (fun k ↦ separableActivation (σ k)) n)
      (ContinuousLinearMap.adjoint (backprop W b σ σ' n x)
        (∇ ℓ (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n x))) x := by
  filter_upwards [ae_hasFDerivAt_layeredNetwork_backprop μ hσ hK hσ'] with x hx
  exact hasGradientAt_comp_of_hasFDerivAt hx (hℓ x).hasGradientAt

end Network

/-! ### ReLU -/

section Relu

/-- A **derivative of ReLU** `t ↦ max t 0` with the value `s` at the kink `0`: `1` for `t > 0`,
`0` for `t < 0`. PyTorch and TensorFlow use `s = 0`, which is also Mathlib's
`deriv (fun t ↦ max t 0) 0` (`ConvexAnalysis.deriv_relu`); every `s ∈ [0, 1]` is a subgradient. -/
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
choice of `relu' 0`** [BernerElbrachterGrohsJentzen2019, Theorem III.1]
[BernerElbrachterGrohsJentzen2019]: at almost every input, for all values `s k i` of `relu' 0`
(one for each neuron, also outside the subgradient interval `[0, 1]`) at once. -/
theorem ae_forall_hasFDerivAt_layeredNetwork_relu (μ : Measure (EuclideanSpace ℝ (ι 0)))
    [μ.IsAddHaarMeasure] (n : ℕ) :
    ∀ᵐ x ∂μ, ∀ s : ∀ k, ι (k + 1) → ℝ, HasFDerivAt
      (layeredNetwork W b (fun _ ↦ separableActivation fun _ t ↦ max t 0) n)
      (backprop W b (fun _ _ t ↦ max t 0) (fun k i ↦ reluDeriv (s k i)) n x) x := by
  filter_upwards [ae_forall_hasFDerivAt_layeredNetwork μ (W := W) (b := b) (n := n)
    (σ := fun _ _ t ↦ max t 0) (K := fun _ _ ↦ {0}) (fun _ _ _ ↦ countable_singleton 0)
    fun _ _ _ _ _ ↦ ⟨1, univ, univ_mem, lipschitzWith_relu.lipschitzOnWith⟩] with x hx s
  exact hx _ fun _ _ _ _ ht ↦ hasDerivAt_relu ht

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

/-- Clarke's generalized gradient of `x ↦ -relu (-x)` at `0` is `[0, 1]`, from the case of ReLU
by the chain rule with the surjective `-id` and `∂_C (-f) = -∂_C f`. -/
theorem clarkeSubdifferential_neg_relu_neg_zero :
    clarkeSubdifferential (fun t : ℝ ↦ -max (-t) 0) 0 = Icc 0 1 := by
  have e : (fun t : ℝ ↦ -max (-t) 0) =
      -((fun t : ℝ ↦ max t 0) ∘ (-ContinuousLinearMap.id ℝ ℝ)) := by
    funext t
    simp
  have h := clarkeSubdifferential_comp_eq_of_surjective (x := (0 : ℝ))
    (-ContinuousLinearMap.id ℝ ℝ).hasStrictFDerivAt
    (fun y ↦ ⟨-y, by simp⟩) univ_mem (lipschitzWith_relu.lipschitzOnWith (s := univ))
  rw [map_zero, clarkeSubdifferential_relu_zero, map_neg, ContinuousLinearMap.adjoint_id] at h
  have himg : ⇑(-ContinuousLinearMap.id ℝ ℝ) = fun t ↦ -t := by
    funext t
    simp
  rw [e, clarkeSubdifferential_neg, h, himg]
  ext u
  simp

/-- **The Clarke generalized gradient of `relu x - relu (-x) = x`** at `0` is `{1}`. -/
theorem clarkeSubdifferential_relu_sub_relu_neg :
    clarkeSubdifferential (fun t : ℝ ↦ max t 0 - max (-t) 0) 0 = {1} := by
  have e : (fun t : ℝ ↦ max t 0 - max (-t) 0) = id := by
    funext t
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), id]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), id]
      ring
  rw [e, clarkeSubdifferential_eq_singleton_of_hasStrictFDerivAt (hasStrictFDerivAt_id 0)]
  congr 1
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext
  simp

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
(`ConvexAnalysis.ReluSubReluNeg.backprop_eq` computes the output). -/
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

/-- The gradient of the coordinate `v ↦ v 0` on `EuclideanSpace ℝ (Fin 1)` is the unit vector. -/
theorem hasGradientAt_apply_zero (y : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (EuclideanSpace.single 0 1) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have e : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 1) =
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    ext v
    simp [EuclideanSpace.inner_single_left]
  rw [e]
  exact (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt

namespace ReluSubReluNeg

/-- The widths `1, 2, 1, 1, …` of the network `x ↦ relu x - relu (-x)`. -/
abbrev width : ℕ → ℕ
  | 1 => 2
  | _ => 1

/-- The weight matrices of the network `x ↦ relu x - relu (-x)`: `(1, -1)ᵀ`, then `(1, -1)`. -/
def weightMatrix : ∀ n, Matrix (Fin (width (n + 1))) (Fin (width n)) ℝ
  | 0 => !![1; -1]
  | 1 => !![1, -1]
  | _ + 2 => 0

/-- The weights of the network `x ↦ relu x - relu (-x)`: `x ↦ (x, -x)`, then `(a, c) ↦ a - c`. -/
noncomputable def weight : ∀ n,
    EuclideanSpace ℝ (Fin (width n)) →L[ℝ] EuclideanSpace ℝ (Fin (width (n + 1))) :=
  matrixWeight (ι := fun n ↦ Fin (width n)) weightMatrix

/-- The activations of the network `x ↦ relu x - relu (-x)`: ReLU in layer `0`, the identity
after it. -/
noncomputable def activation : ∀ n, Fin (width (n + 1)) → ℝ → ℝ
  | 0 => fun _ t ↦ max t 0
  | _ + 1 => fun _ t ↦ t

/-- The derivatives used by backpropagation for `x ↦ relu x - relu (-x)`: `reluDeriv s` in
layer `0`, `1` after it. -/
noncomputable def activationDeriv (s : ℝ) : ∀ n, Fin (width (n + 1)) → ℝ → ℝ
  | 0 => fun _ ↦ reluDeriv s
  | _ + 1 => fun _ _ ↦ 1

/-- The network of two layers `x ↦ relu x - relu (-x)` is the identity. -/
theorem network_apply (x : EuclideanSpace ℝ (Fin 1)) :
    layeredNetwork weight (fun _ ↦ 0) (fun k ↦ separableActivation (activation k)) 2 x = x := by
  have e : layeredNetwork weight (fun _ ↦ 0) (fun k ↦ separableActivation (activation k)) 2 x =
      separableActivation (activation 1)
        (weight 1 (separableActivation (activation 0) (weight 0 x + 0)) + 0) :=
    rfl
  rw [e]
  ext i
  fin_cases i
  simp [weight, matrixWeight, weightMatrix, activation, Matrix.mulVec, dotProduct]
  change ∑ j : Fin 2, ![(1 : ℝ), -1] j *
    max (∑ k : Fin 1, Matrix.vecCons (1 : ℝ) (fun _ ↦ -1) j * x k) 0 = x 0
  simp only [Fin.sum_univ_two, Fin.sum_univ_one]
  simp
  rcases le_total (x 0) 0 with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)]

/-- **Backpropagation through `x ↦ relu x - relu (-x)` with `relu' 0 = s`** returns `2 s` at
`0`: the chain rule applied to the two kinks gives `s · 1 - s · (-1)`. -/
theorem backprop_eq_apply (s : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    backprop weight (fun _ ↦ 0) activation (activationDeriv s) 2 0 v = (2 * s) • v := by
  ext i
  fin_cases i
  simp [backprop, jacobianProduct, preactivation, weight, matrixWeight, weightMatrix,
    activationDeriv, Matrix.mulVec, dotProduct, reluDeriv]
  change ∑ j : Fin 2, _ = _
  simp only [Fin.sum_univ_two]
  change _ * (s * ∑ k : Fin 1, _) + _ * (s * ∑ k : Fin 1, _) = _
  simp
  ring

/-- **Backpropagation through `x ↦ relu x - relu (-x)` with `relu' 0 = s`** is `2 s` times the
identity at `0`. -/
theorem backprop_eq (s : ℝ) :
    backprop weight (fun _ ↦ 0) activation (activationDeriv s) 2 0 =
      (2 * s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  ext1 v
  exact backprop_eq_apply s v

/-- **Backpropagation is wrong at a kink for every `relu' 0 ≠ 1 / 2`**: the network
`x ↦ relu x - relu (-x)` is the identity, but backpropagation with `relu' 0 = s` returns `2 s`
at `0`. This is a variant of the example of [BoltePauwels2020, Section 1.1][BoltePauwels2020]
(there `x - zero x` with `zero = relu₂ - relu`, `relu₂ x = relu (-x) + x`), where `s = 0` gives
the derivative `0` of the identity. -/
theorem backprop_eq_fderiv_iff (s : ℝ) :
    backprop weight (fun _ ↦ 0) activation (activationDeriv s) 2 0 =
      fderiv ℝ (layeredNetwork weight (fun _ ↦ 0)
        (fun k ↦ separableActivation (activation k)) 2) 0 ↔ s = 1 / 2 := by
  have e : layeredNetwork weight (fun _ ↦ 0)
      (fun k ↦ separableActivation (activation k)) 2 = id :=
    funext network_apply
  rw [e, fderiv_id, backprop_eq]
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
    rfl

/-- Clarke's generalized gradient of the loss `ℓ v = v 0` after the network
`x ↦ relu x - relu (-x)` at `0` is the unit vector: the composition is the coordinate `x ↦ x 0`. -/
theorem clarkeSubdifferential_comp_network :
    clarkeSubdifferential ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘
      layeredNetwork weight (fun _ ↦ 0) (fun k ↦ separableActivation (activation k)) 2) 0 =
      {EuclideanSpace.single 0 1} := by
  have e : (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘
      layeredNetwork weight (fun _ ↦ 0) (fun k ↦ separableActivation (activation k)) 2 =
      ⇑(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    funext x
    simp only [Function.comp_apply, network_apply]
    rfl
  rw [e, clarkeSubdifferential_eq_singleton_of_contDiffAt
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contDiffAt]
  exact congrArg _ (hasGradientAt_apply_zero 0).gradient

/-- **The backpropagation output of the loss `ℓ v = v 0` after `x ↦ relu x - relu (-x)`** at `0`,
the vector–Jacobian product `J† ∇ℓ`, is `2 s` times the unit vector, and it lies in Clarke's
generalized gradient of the loss iff `s = 1 / 2`. -/
theorem adjoint_backprop_mem_clarkeSubdifferential_iff (s : ℝ) :
    ContinuousLinearMap.adjoint (backprop weight (fun _ ↦ 0) activation (activationDeriv s) 2 0)
        (EuclideanSpace.single 0 1) = (2 * s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∧
      (ContinuousLinearMap.adjoint
          (backprop weight (fun _ ↦ 0) activation (activationDeriv s) 2 0)
          (EuclideanSpace.single 0 1) ∈
        clarkeSubdifferential ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘
          layeredNetwork weight (fun _ ↦ 0) (fun k ↦ separableActivation (activation k)) 2) 0 ↔
        s = 1 / 2) := by
  have h : ContinuousLinearMap.adjoint
      (backprop weight (fun _ ↦ 0) activation (activationDeriv s) 2 0)
      (EuclideanSpace.single 0 1) = (2 * s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    rw [backprop_eq]
    simp only [map_smulₛₗ, smul_apply, RCLike.conj_to_real]
    erw [ContinuousLinearMap.adjoint_id]
    rfl
  refine ⟨h, ?_⟩
  rw [h, clarkeSubdifferential_comp_network, mem_singleton_iff]
  constructor
  · intro h1
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h1
    simp at h2
    linarith
  · intro h1
    rw [h1]
    norm_num

end ReluSubReluNeg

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
(`ConvexAnalysis.ReluSubReluNeg.adjoint_backprop_mem_clarkeSubdifferential_iff`). The network is
locally Lipschitz (`ConvexAnalysis.locallyLipschitz_layeredNetwork`), so a locally Lipschitz `ℓ`
gives the Lipschitz hypothesis. -/
theorem exists_clarkeSubdifferential_comp_layeredNetwork_eq_convexHull
    (μ : Measure (EuclideanSpace ℝ (ι 0))) [μ.IsAddHaarMeasure] {n : ℕ}
    (hσ : ∀ k < n, ∀ i, LocallyLipschitz (σ k i))
    (hK : ∀ k < n, ∀ i, {t | ¬DifferentiableAt ℝ (σ k i) t}.Countable)
    (hσ' : ∀ k < n, ∀ i t, DifferentiableAt ℝ (σ k i) t → HasDerivAt (σ k i) (σ' k i t) t)
    {ℓ : EuclideanSpace ℝ (ι n) → ℝ}
    (hℓ : ∀ x, DifferentiableAt ℝ ℓ (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n x)) :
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
