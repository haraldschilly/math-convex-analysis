/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ConservativeField
public import ConvexAnalysis.EquilibriumNetwork
public import ConvexAnalysis.LipschitzInverse

/-!
# Generalized Jacobians, conservative Jacobians and networks

Clarke's generalized Jacobian `clarkeJacobian F x` (`ClarkeJacobian.lean`) lies in the convex hull
of the values of every conservative Jacobian of `F` (`ConservativeField.lean`). For a layered
network this relates it to the output of backpropagation. For an equilibrium network
`z = R (W z + c)` the estimate for the generalized Jacobian of an implicit function
(`ConvexAnalysis.clarkeJacobian_subset_convexHull_implicit`) gives the generalized Jacobian of the
equilibrium also where the activation `R` has kinks.

## Main statements

* `ConvexAnalysis.IsConservativeMap.clarkeJacobian_subset_convexHull`: **the generalized Jacobian
  lies in the convex hull of every conservative Jacobian**;
  `ConvexAnalysis.IsConservativeMap.isConservativeMap_clarkeJacobian`: it is itself conservative, if
  `F` has a conservative Jacobian.
* `ConvexAnalysis.clarkeJacobian_layeredNetwork_subset_convexHull`: for a network whose activations
  have conservative fields, it lies in the convex hull of the backpropagation Jacobians;
  `ConvexAnalysis.clarkeJacobian_layeredNetwork_param_subset_convexHull`: the same for training, in
  the weights and biases.
* `ConvexAnalysis.clarkeJacobian_separableActivation`: the Jacobian of a separable activation is the
  set of diagonal maps with generalized derivatives as entries.
* `ConvexAnalysis.exists_lipschitzOnWith_of_eventually_isFixedPt_layer`: the equilibrium depends on
  the parameters in a Lipschitz way.
* `ConvexAnalysis.clarkeJacobian_subset_convexHull_of_eventually_isFixedPt_layer`: **the generalized
  Jacobian of the equilibrium** lies in the convex hull of `(I - D W)⁻¹ D (W' (·) z + c')`, where
  `D` runs through the generalized Jacobian of `R`;
  `ConvexAnalysis.clarkeJacobian_subset_convexHull_of_eventually_isFixedPt_layer_separable`: for
  separable `R`, with diagonal `D` and entries in `[0, 1]`.
* `ConvexAnalysis.isFixedPt_layer_relu_and_not_differentiableAt`: the equilibrium need not be
  differentiable; `ConvexAnalysis.EquilibriumKink.clarkeJacobian_equilibrium_ssubset`: the inclusion
  for its generalized Jacobian can be strict.

## Implementation notes

*What this says about automatic differentiation.* The inclusions go one way. Every element of
the generalized Jacobian of a network is a convex combination of backpropagation Jacobians, but an
output of backpropagation need not lie in the generalized Jacobian: for `x ↦ relu x - relu (-x)`,
which is the identity, it is `2 s • id` with `s` the value chosen for `relu' 0`
(`ConvexAnalysis.ReluSubReluNeg.two_mul_smul_id_mem_backpropJacobians`). In the same way
`(I - D W)⁻¹ D (W' (·) z + c')` for one `D` in the Jacobian of `R` need not lie in the generalized
Jacobian of the equilibrium: in `ConvexAnalysis.EquilibriumKink.clarkeJacobian_equilibrium_ssubset`
two coordinates with independent choices of `relu' 0` are subtracted.

*Proofs.* The first inclusion takes for the null set in
`ConvexAnalysis.clarkeJacobian_eq_convexHull_jacobianLimits` the points at which the conservative
Jacobian is not `{F'}`. The equilibrium is an implicit function of `z - R (W θ z + c θ)`; that it is
Lipschitz follows from the strong monotonicity of `I - W θ` and not from the inverse function
theorem.

*The source.* [WinstonKolter2020, Theorem 2][WinstonKolter2020] writes the derivative of the
equilibrium with a generalized Jacobian of the activation and adds that this derivative always
exists; the proof shows that `I - D W` is invertible. Where `R` is differentiable at the point, the
formula is the derivative (`ConvexAnalysis.hasFDerivAt_of_eventually_isFixedPt_layer`). At a kink it
holds as the inclusion proved here; the examples show that the derivative may fail to exist and that
a single `D` may give a map outside the generalized Jacobian. That the source uses the generalized
Jacobian there formally as a derivative was noted by Bolte, Le, Pauwels and Silveti-Falls
[BolteLePauwelsSilvetiFalls2021][BolteLePauwelsSilvetiFalls2021], who justify the formula with
conservative Jacobians (Proposition 3 there): for a path differentiable `R` the maps
`(I - D W)⁻¹ D (W' (·) z + c')`, with `D` in a convex-valued conservative Jacobian of `R`, form a
conservative Jacobian of the equilibrium. Here `R` need not be path differentiable, and the
statement is about the generalized Jacobian.

*Left out.* Conditions for equality in the last inclusion; the backward pass for a chosen `D` at a
kink as a conservative field of the loss.

## References

* [J. Bolte, E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic
  gradient methods and deep learning*][BoltePauwels2021], Math. Program., 2021.
* [J. Bolte, T. Le, E. Pauwels, T. Silveti-Falls, *Nonsmooth implicit differentiation for
  machine-learning and optimization*][BolteLePauwelsSilvetiFalls2021], NeurIPS 2021.
* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Section 2.6.
* [E. Winston, J. Z. Kolter, *Monotone operator equilibrium networks*][WinstonKolter2020], 2020.

## Tags

generalized Jacobian, conservative field, backpropagation, automatic differentiation, equilibrium
network, implicit differentiation, nonsmooth analysis
-/

@[expose] public section

open Set Filter Topology MeasureTheory Function
open scoped NNReal InnerProductSpace

namespace ConvexAnalysis

/-! ### Conservative Jacobians -/

section Conservative

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {F : E → G}
  {J : E → Set (E →L[ℝ] G)}

/-- **The generalized Jacobian lies in the convex hull of every conservative Jacobian**, a variant
of [BolteLePauwelsSilvetiFalls2021, Theorem 1][BolteLePauwelsSilvetiFalls2021], which is stated for
convex-valued conservative Jacobians; for real-valued functions it is
[BoltePauwels2021, Corollary 1][BoltePauwels2021]. -/
theorem IsConservativeMap.clarkeJacobian_subset_convexHull (h : IsConservativeMap F J) (x : E) :
    clarkeJacobian F x ⊆ convexHull ℝ (J x) := by
  borelize E
  obtain ⟨K, U, hU, hK⟩ := h.locallyLipschitz x
  have hS : (Measure.addHaar : Measure E) {y | ¬J y = {fderiv ℝ F y}} = 0 :=
    ae_iff.1 (h.ae_eq_singleton_fderiv Measure.addHaar)
  rw [clarkeJacobian_eq_convexHull_jacobianLimits hU hK hS]
  refine convexHull_mono ?_
  rintro A ⟨xs, hx, hd, hA⟩
  refine h.isClosed_graph.mem_of_tendsto (hx.prodMk_nhds hA) (Eventually.of_forall fun k ↦ ?_)
  have hk : J (xs k) = {fderiv ℝ F (xs k)} := not_not.1 (hd k).1
  change fderiv ℝ F (xs k) ∈ J (xs k)
  rw [hk]
  exact rfl

/-- **The generalized Jacobian is conservative** for every map that has a conservative Jacobian, a
variant of [BoltePauwels2021, Corollary 1][BoltePauwels2021] for maps. -/
theorem IsConservativeMap.isConservativeMap_clarkeJacobian (h : IsConservativeMap F J) :
    IsConservativeMap F (clarkeJacobian F) where
  toIsLocallyBoundedClosedGraph := isLocallyBoundedClosedGraph_clarkeJacobian h.locallyLipschitz
  locallyLipschitz := h.locallyLipschitz
  hasDerivAt_comp γ hγ := by
    filter_upwards [h.hasDerivAt_comp γ hγ] with t ht hmem A hA
    obtain ⟨A₀, hA₀⟩ := h.nonempty (γ t)
    have hsub : J (γ t) ⊆ {A | A (deriv γ t) = A₀ (deriv γ t)} := fun B hB ↦
      (ht hmem B hB).unique (ht hmem A₀ hA₀)
    have hconv : Convex ℝ {A : E →L[ℝ] G | A (deriv γ t) = A₀ (deriv γ t)} :=
      (convex_singleton (A₀ (deriv γ t))).linear_preimage
        (ContinuousLinearMap.apply ℝ G (deriv γ t)).toLinearMap
    have h1 : A (deriv γ t) = A₀ (deriv γ t) :=
      convexHull_min hsub hconv (h.clarkeJacobian_subset_convexHull _ hA)
    rw [h1]
    exact ht hmem A₀ hA₀

end Conservative

/-! ### Layered networks -/

section Network

universe u

variable {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {W : ∀ n, EuclideanSpace ℝ (ι n) →L[ℝ] EuclideanSpace ℝ (ι (n + 1))}
  {b : ∀ n, EuclideanSpace ℝ (ι (n + 1))} {σ : ∀ n, ι (n + 1) → ℝ → ℝ}
  {D : ∀ n, ι (n + 1) → ℝ → Set ℝ}

/-- **The generalized Jacobian of a network lies in the convex hull of the backpropagation
Jacobians**, if the activations have conservative fields. The converse fails, already for the
identity (`ConvexAnalysis.ReluSubReluNeg.two_mul_smul_id_mem_backpropJacobians`). -/
theorem clarkeJacobian_layeredNetwork_subset_convexHull {n : ℕ}
    (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i)) (x : EuclideanSpace ℝ (ι 0)) :
    clarkeJacobian (layeredNetwork W b (fun k ↦ separableActivation (σ k)) n) x ⊆
      convexHull ℝ (backpropJacobians W b σ D n x) :=
  (isConservativeMap_backpropJacobians hD).clarkeJacobian_subset_convexHull x

/-- **The generalized Jacobian of a network in a parameter** `p`, for `C¹` input and pre-activation
maps, lies in the convex hull of the backpropagation Jacobians in `p`. -/
theorem clarkeJacobian_paramNetwork_subset_convexHull {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {x : P → EuclideanSpace ℝ (ι 0)}
    {A : ∀ k, P → EuclideanSpace ℝ (ι k) → EuclideanSpace ℝ (ι (k + 1))} {n : ℕ}
    (hx : ContDiff ℝ 1 x) (hA : ∀ k < n, ContDiff ℝ 1 (Function.uncurry (A k)))
    (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i)) (p : P) :
    clarkeJacobian (paramNetwork x A σ n) p ⊆ convexHull ℝ (paramBackpropJacobians x A σ D n p) :=
  (isConservativeMap_paramBackpropJacobians hx hA hD).clarkeJacobian_subset_convexHull p

/-- **Training**: `ConvexAnalysis.clarkeJacobian_paramNetwork_subset_convexHull` for weights
`W k p`, biases `b k p` and inputs `x p` that are `C¹` in a parameter `p`, for example the vector of
all weights and biases. -/
theorem clarkeJacobian_layeredNetwork_param_subset_convexHull {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {x : P → EuclideanSpace ℝ (ι 0)} {n : ℕ}
    {W : ∀ k, P → EuclideanSpace ℝ (ι k) →L[ℝ] EuclideanSpace ℝ (ι (k + 1))}
    {b : ∀ k, P → EuclideanSpace ℝ (ι (k + 1))}
    (hW : ∀ k < n, ContDiff ℝ 1 (W k)) (hb : ∀ k < n, ContDiff ℝ 1 (b k))
    (hx : ContDiff ℝ 1 x) (hD : ∀ k < n, ∀ i, IsConservativeField (σ k i) (D k i)) (p : P) :
    clarkeJacobian (fun p ↦ layeredNetwork (fun k ↦ W k p) (fun k ↦ b k p)
        (fun k ↦ separableActivation (σ k)) n (x p)) p ⊆
      convexHull ℝ (paramBackpropJacobians x (fun k p v ↦ W k p v + b k p) σ D n p) := by
  borelize P
  exact (isConservativeMap_layeredNetwork_param Measure.addHaar hW hb hx
    hD).1.clarkeJacobian_subset_convexHull p

/-- **The generalized Jacobian of a separable activation** at `y` consists of the diagonal maps
whose `i`-th entry is a generalized derivative of `φ i` at `y i`. All combinations of entries occur,
since the coordinates can be approached independently. -/
theorem clarkeJacobian_separableActivation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → ℝ → ℝ} {y : EuclideanSpace ℝ ι}
    (hφ : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (y i), LipschitzOnWith K (φ i) U) :
    clarkeJacobian (separableActivation φ) y =
      (fun d : ι → ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) ''
        {d | ∀ i, d i • ContinuousLinearMap.id ℝ ℝ ∈ clarkeJacobian (φ i) (y i)} := by
  have hsmul : ∀ B : ℝ →L[ℝ] ℝ, B 1 • ContinuousLinearMap.id ℝ ℝ = B := fun B ↦ by
    ext
    simp
  refine Subset.antisymm (fun A hA ↦ ?_) ?_
  · obtain ⟨K, U, hU, hK⟩ := exists_lipschitzOnWith_separableActivation hφ
    have hrow : ∀ i, ∃ B ∈ clarkeJacobian (φ i) (y i),
        B.comp (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ ι)) =
          (EuclideanSpace.proj i).comp A := fun i ↦ by
      obtain ⟨L, V, hV, hL⟩ := hφ i
      let P : StrongDual ℝ (EuclideanSpace ℝ ι) := EuclideanSpace.proj i
      have h : (EuclideanSpace.proj i).comp A ∈ clarkeJacobian (φ i ∘ P) y :=
        (clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer hU hK P.hasStrictFDerivAt).superset
          ⟨A, hA, rfl⟩
      exact clarkeJacobian_comp_subset_of_hasStrictFDerivAt_inner P.hasStrictFDerivAt hV hL h
    choose B hB hBA using hrow
    refine ⟨fun i ↦ B i 1, fun i ↦ by rw [hsmul]; exact hB i, ?_⟩
    ext v i
    rw [Matrix.toEuclideanCLM_diagonal_apply]
    refine Eq.trans ?_ (congrArg (fun T : StrongDual ℝ (EuclideanSpace ℝ ι) ↦ T v) (hBA i))
    exact congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T (v i)) (hsmul (B i))
  · let ev : (ℝ →L[ℝ] ℝ) →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).toLinearMap
    let T : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      { toFun d := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)
        map_add' d e := by ext v i; simp [add_mul]
        map_smul' c d := by ext v i; simp }
    have hset : {d : ι → ℝ | ∀ i, d i • ContinuousLinearMap.id ℝ ℝ ∈ clarkeJacobian (φ i) (y i)} ⊆
        convexHull ℝ (univ.pi fun i ↦ ev '' jacobianLimits (φ i) (y i) ∅) := by
      intro d hd
      rw [convexHull_pi]
      intro i _
      change d i ∈ convexHull ℝ (ev '' _)
      rw [← LinearMap.image_convexHull]
      exact ⟨_, hd i, by simp [ev]⟩
    refine (image_mono hset).trans ((T.image_convexHull _).subset.trans
      (convexHull_min ?_ (convex_clarkeJacobian _ _)))
    rintro _ ⟨d, hd, rfl⟩
    choose B hB hBd using fun i ↦ hd i trivial
    choose xs hx hxd hxB using hB
    refine jacobianLimits_subset_clarkeJacobian _ _ ∅
      ⟨fun k ↦ WithLp.toLp 2 fun i ↦ xs i k, ?_, fun k ↦ ⟨notMem_empty _, ?_⟩, ?_⟩
    · exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 hx)
    · exact (hasFDerivAt_euclideanSpace_apply fun i ↦
        (hxd i k).2.hasDerivAt).differentiableAt
    · have hlim : Tendsto (fun k i ↦ deriv (φ i) (xs i k)) atTop (𝓝 d) :=
        tendsto_pi_nhds.2 fun i ↦ by
          rw [← hBd i]
          exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto (B i)).comp (hxB i)
      refine ((continuous_toEuclideanCLM_diagonal.tendsto d).comp hlim).congr fun k ↦ ?_
      exact (hasFDerivAt_euclideanSpace_apply fun i ↦ (hxd i k).2.hasDerivAt).fderiv.symm

end Network

/-! ### Equilibrium networks -/

section Equilibrium

variable {H Θ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup Θ]
  {R : H → H} {m : ℝ} {z : Θ → H} {θ₀ : Θ} {W : Θ → H →L[ℝ] H} {c : Θ → H}

/-- **The equilibrium is Lipschitz in the parameters**: let `R` be firmly nonexpansive, `I - W θ₀`
strongly monotone and `z θ = R (W θ z θ + c θ)` for `θ` near `θ₀`. If `W` and `c` are Lipschitz near
`θ₀`, then so is `z`. -/
theorem exists_lipschitzOnWith_of_eventually_isFixedPt_layer (hR : IsFirmlyNonexpansive R)
    (hm : 0 < m) (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W θ₀ v, v⟫_ℝ)
    (hz : ∀ᶠ θ in 𝓝 θ₀, IsFixedPt (layer (W θ) (c θ) R) (z θ))
    {K L : ℝ≥0} {U V : Set Θ} (hU : U ∈ 𝓝 θ₀) (hWL : LipschitzOnWith K W U) (hV : V ∈ 𝓝 θ₀)
    (hcL : LipschitzOnWith L c V) : ∃ M : ℝ≥0, ∃ U' ∈ 𝓝 θ₀, LipschitzOnWith M z U' := by
  obtain ⟨m, hm, hW⟩ : ∃ m' > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ v, m' * ‖v‖ ^ 2 ≤ ⟪v - W θ v, v⟫_ℝ :=
    ⟨m / 2, half_pos hm, eventually_forall_mul_norm_sq_le_inner_sub hW
      (hWL.continuousOn.continuousAt hU) (half_lt_self hm)⟩
  let S := {θ | (∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W θ v, v⟫_ℝ) ∧ IsFixedPt (layer (W θ) (c θ) R) (z θ)} ∩
    (U ∩ V) ∩ Metric.ball θ₀ 1
  have hS : S ∈ 𝓝 θ₀ :=
    inter_mem (inter_mem (hW.and hz) (inter_mem hU hV)) (Metric.ball_mem_nhds _ one_pos)
  have key : ∀ θ ∈ S, ∀ η ∈ S, m * ‖z θ - z η‖ ≤ (L + K * ‖z η‖) * ‖θ - η‖ := by
    rintro θ ⟨⟨hθ, hθU, hθV⟩, -⟩ η ⟨⟨hη, hηU, hηV⟩, -⟩
    have h' : IsFixedPt (layer (W θ) (c η + (W η - W θ) (z η)) R) (z η) := by
      change R (W θ (z η) + (c η + (W η - W θ) (z η))) = z η
      rw [show W θ (z η) + (c η + (W η - W θ) (z η)) = W η (z η) + c η by
        rw [sub_apply]; abel]
      exact hη.2
    refine (mul_norm_sub_le_of_isFixedPt_layer hR hθ.1 hθ.2 h').trans ?_
    rw [show c θ - (c η + (W η - W θ) (z η)) = c θ - c η + (W θ - W η) (z η) by
      rw [sub_apply, sub_apply]; abel]
    calc ‖c θ - c η + (W θ - W η) (z η)‖ ≤ L * ‖θ - η‖ + K * ‖θ - η‖ * ‖z η‖ :=
          (norm_add_le _ _).trans (add_le_add (hcL.norm_sub_le hθV hηV)
            ((W θ - W η).le_of_opNorm_le (hWL.norm_sub_le hθU hηU) _))
      _ = (L + K * ‖z η‖) * ‖θ - η‖ := by ring
  have h0 := mem_of_mem_nhds hS
  let B : ℝ := ‖z θ₀‖ + (L + K * ‖z θ₀‖) / m
  have hB : ∀ η ∈ S, ‖z η‖ ≤ B := fun η hη ↦ by
    have h1 := key η hη θ₀ h0
    have h2 : ‖η - θ₀‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 hη.2).le
    have h3 : ‖z η - z θ₀‖ ≤ (L + K * ‖z θ₀‖) / m := by
      rw [le_div_iff₀ hm, mul_comm]
      exact h1.trans (mul_le_of_le_one_right (by positivity) h2)
    have h4 := norm_sub_norm_le (z η) (z θ₀)
    simp only [B]
    linarith
  have hB0 : 0 ≤ B := by positivity
  refine ⟨⟨(L + K * B) / m, by positivity⟩, S, hS, LipschitzOnWith.of_dist_le_mul
    fun θ hθ η hη ↦ ?_⟩
  change dist (z θ) (z η) ≤ (L + K * B) / m * dist θ η
  rw [dist_eq_norm, dist_eq_norm, div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm]
  refine (key θ hθ η hη).trans ?_
  gcongr
  exact hB η hη

/-- The elements of the generalized Jacobian of a firmly nonexpansive map are firmly
nonexpansive. -/
theorem isFirmlyNonexpansive_of_mem_clarkeJacobian (hR : IsFirmlyNonexpansive R) {y : H}
    {D : H →L[ℝ] H} (hD : D ∈ clarkeJacobian R y) : IsFirmlyNonexpansive D := by
  refine convexHull_min (t := {D : H →L[ℝ] H | IsFirmlyNonexpansive D}) ?_
    convex_setOf_isFirmlyNonexpansive hD
  rintro A ⟨xs, -, hd, hA⟩
  exact isClosed_setOf_isFirmlyNonexpansive.mem_of_tendsto hA (Eventually.of_forall fun k ↦
    HasFDerivAt.isFirmlyNonexpansive (hd k).2.hasFDerivAt hR)

/-- **The generalized Jacobian of the equilibrium**, a variant of
[WinstonKolter2020, Theorem 2][WinstonKolter2020]: let `R` be firmly nonexpansive, `I - W θ₀`
strongly monotone and `z θ = R (W θ z θ + c θ)` for `θ` near `θ₀`, and let `W` and `c` be strictly
differentiable at `θ₀`. Then the generalized Jacobian of `z` at `θ₀` lies in
the convex hull of the maps `(I - D W θ₀)⁻¹ D (W' (·) z θ₀ + c')` with `D` in the generalized
Jacobian of `R` at `W θ₀ z θ₀ + c θ₀`. The inverses exist
(`ConvexAnalysis.IsFirmlyNonexpansive.isUnit_id_sub_comp`). -/
theorem clarkeJacobian_subset_convexHull_of_eventually_isFixedPt_layer
    [FiniteDimensional ℝ H] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] {W' : Θ →L[ℝ] H →L[ℝ] H}
    {c' : Θ →L[ℝ] H} (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W θ₀ v, v⟫_ℝ)
    (hz : ∀ᶠ θ in 𝓝 θ₀, IsFixedPt (layer (W θ) (c θ) R) (z θ)) (hWd : HasStrictFDerivAt W W' θ₀)
    (hcd : HasStrictFDerivAt c c' θ₀) :
    clarkeJacobian z θ₀ ⊆ convexHull ℝ
      ((fun D ↦ Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W θ₀) ∘L D ∘L
        ((ContinuousLinearMap.apply ℝ H (z θ₀)).comp W' + c')) ''
        clarkeJacobian R (W θ₀ (z θ₀) + c θ₀)) := by
  obtain ⟨K₁, U₁, hU₁, hK₁⟩ := hWd.exists_lipschitzOnWith
  obtain ⟨K₂, U₂, hU₂, hK₂⟩ := hcd.exists_lipschitzOnWith
  obtain ⟨M, U, hU, hM⟩ :=
    exists_lipschitzOnWith_of_eventually_isFixedPt_layer hR hm hW hz hU₁ hK₁ hU₂ hK₂
  have hRL : LipschitzWith 1 R := hR.lipschitzWith
  let p₀ : Θ × H := (θ₀, z θ₀)
  let Q : Θ × H → H := fun p ↦ W p.1 p.2 + c p.1
  let Q' : Θ × H →L[ℝ] H := ((W θ₀).comp (ContinuousLinearMap.snd ℝ Θ H) +
    (W'.comp (ContinuousLinearMap.fst ℝ Θ H)).flip (z θ₀)) + c'.comp (ContinuousLinearMap.fst ℝ Θ H)
  have hQ : HasStrictFDerivAt Q Q' p₀ :=
    ((hWd.comp p₀ hasStrictFDerivAt_fst).clm_apply hasStrictFDerivAt_snd).add
      (hcd.comp p₀ hasStrictFDerivAt_fst)
  obtain ⟨K₃, V, hV, hK₃⟩ := hQ.exists_lipschitzOnWith
  let Ψ : Θ × H → H := (-1 : ℝ) • (R ∘ Q) + Prod.snd
  have hRQ : LipschitzOnWith (1 * K₃) (R ∘ Q) V := hRL.comp_lipschitzOnWith hK₃
  have hnRQ : LipschitzOnWith (‖(-1 : ℝ)‖₊ * (1 * K₃)) ((-1 : ℝ) • (R ∘ Q)) V :=
    (lipschitzWith_smul (-1 : ℝ)).comp_lipschitzOnWith hRQ
  have hΨ : LipschitzOnWith (‖(-1 : ℝ)‖₊ * (1 * K₃) + 1) Ψ V :=
    hnRQ.add LipschitzWith.prod_snd.lipschitzOnWith
  have h := clarkeJacobian_subset_convexHull_implicit (H := Ψ) (c := 0) hU hM (V := V) hV hΨ
    (hz.mono fun θ hθ ↦ by
      have hθ' : R (W θ (z θ) + c θ) = z θ := hθ
      change (-1 : ℝ) • R (W θ (z θ) + c θ) + z θ = 0
      rw [hθ', neg_one_smul, neg_add_cancel])
  refine h.trans (convexHull_mono ?_)
  rintro B ⟨A, hA, hAB⟩
  have hA' := (clarkeJacobian_add_eq_of_hasStrictFDerivAt hV hnRQ
    (ψ := (Prod.snd : Θ × H → H)) hasStrictFDerivAt_snd).subset hA
  rw [clarkeJacobian_const_smul hV hRQ] at hA'
  obtain ⟨_, ⟨C, hC, rfl⟩, rfl⟩ := hA'
  obtain ⟨D, hD, rfl⟩ := clarkeJacobian_comp_subset_of_hasStrictFDerivAt_inner (g := R) hQ
    univ_mem hRL.lipschitzOnWith hC
  have hE := (isFirmlyNonexpansive_of_mem_clarkeJacobian hR hD).isUnit_id_sub_comp hm hW
  refine ⟨D, hD, ?_⟩
  ext v
  have hv : (-1 : ℝ) • D (W θ₀ (B v) + W' v (z θ₀) + c' v) + B v = 0 :=
    congrArg (fun T : Θ →L[ℝ] H ↦ T v) hAB
  have hv' : (ContinuousLinearMap.id ℝ H - D ∘L W θ₀) (B v) = D (W' v (z θ₀) + c' v) := by
    change B v - D (W θ₀ (B v)) = _
    rw [neg_one_smul, add_assoc, map_add, neg_add_eq_zero] at hv
    exact sub_eq_of_eq_add' hv.symm
  have hinv := congrArg (fun T : H →L[ℝ] H ↦ T (B v)) (Ring.inverse_mul_cancel _ hE)
  change Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W θ₀) (D (W' v (z θ₀) + c' v)) = B v
  rw [← hv']
  exact hinv

/-- A generalized derivative of a monotone nonexpansive function lies in `[0, 1]`. -/
theorem mem_Icc_of_smul_id_mem_clarkeJacobian {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hφL : LipschitzWith 1 φ) {t d : ℝ}
    (hd : d • ContinuousLinearMap.id ℝ ℝ ∈ clarkeJacobian φ t) : d ∈ Icc 0 1 := by
  have h := isFirmlyNonexpansive_coe_iff.1 (isFirmlyNonexpansive_of_mem_clarkeJacobian
    (isProx_iff_real.2 ⟨hφ, hφL⟩).isFirmlyNonexpansive hd) 1
  have h' : d ^ 2 ≤ d := by simpa using h
  constructor <;> nlinarith

/-- **The generalized Jacobian of the equilibrium for a separable activation**, the case of
[WinstonKolter2020, Theorem 2][WinstonKolter2020]: for monotone nonexpansive functions `φ i`, for
example ReLU, the maps `D` in
`ConvexAnalysis.clarkeJacobian_subset_convexHull_of_eventually_isFixedPt_layer` are diagonal, with
entries `d i ∈ [0, 1]` that are generalized derivatives of `φ i` at the `i`-th coordinate of
`W θ₀ z θ₀ + c θ₀`. -/
theorem clarkeJacobian_subset_convexHull_of_eventually_isFixedPt_layer_separable
    [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → ℝ → ℝ} {z : Θ → EuclideanSpace ℝ ι}
    {W : Θ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {c : Θ → EuclideanSpace ℝ ι}
    {W' : Θ →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {c' : Θ →L[ℝ] EuclideanSpace ℝ ι}
    (hφ : ∀ i, Monotone (φ i)) (hφL : ∀ i, LipschitzWith 1 (φ i)) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W θ₀ v, v⟫_ℝ)
    (hz : ∀ᶠ θ in 𝓝 θ₀, IsFixedPt (layer (W θ) (c θ) (separableActivation φ)) (z θ))
    (hWd : HasStrictFDerivAt W W' θ₀) (hcd : HasStrictFDerivAt c c' θ₀) :
    clarkeJacobian z θ₀ ⊆ convexHull ℝ
      ((fun d : ι → ℝ ↦ Ring.inverse (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) ∘L W θ₀) ∘L
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) ∘L
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (z θ₀)).comp W' + c')) ''
        {d | ∀ i, d i ∈ Icc 0 1 ∧ d i • ContinuousLinearMap.id ℝ ℝ ∈
          clarkeJacobian (φ i) ((W θ₀ (z θ₀) + c θ₀) i)}) := by
  have hR : IsFirmlyNonexpansive (separableActivation φ) :=
    (IsProx.euclideanSpace fun i ↦ isProx_iff_real.2 ⟨hφ i, hφL i⟩).isFirmlyNonexpansive
  refine (clarkeJacobian_subset_convexHull_of_eventually_isFixedPt_layer hR hm hW hz hWd
    hcd).trans (convexHull_mono ?_)
  rw [clarkeJacobian_separableActivation fun i ↦ ⟨1, univ, univ_mem, (hφL i).lipschitzOnWith⟩,
    image_image]
  exact image_mono fun d hd i ↦ ⟨mem_Icc_of_smul_id_mem_clarkeJacobian (hφ i) (hφL i) (hd i), hd i⟩

end Equilibrium

/-! ### Two equilibria at a kink -/

/-- **The equilibrium need not be differentiable at a kink of the activation**, compare
[WinstonKolter2020, Theorem 2][WinstonKolter2020]: for `H = ℝ`, `W = 0`, the bias `θ` and ReLU the
equilibrium is `max θ 0`. Here `I - W = I` is strongly monotone and `I - D W = I` is invertible for
every `D`, but there is no derivative at `θ = 0`. -/
theorem isFixedPt_layer_relu_and_not_differentiableAt :
    (∀ v : ℝ, 1 * ‖v‖ ^ 2 ≤ ⟪v - (0 : ℝ →L[ℝ] ℝ) v, v⟫_ℝ) ∧
      (∀ θ : ℝ, IsFixedPt (layer (0 : ℝ →L[ℝ] ℝ) θ fun t ↦ max t 0) (max θ 0)) ∧
      ¬DifferentiableAt ℝ (fun θ : ℝ ↦ max θ 0) 0 := by
  refine ⟨fun v ↦ ?_, fun θ ↦ ?_, fun h ↦ ?_⟩
  · rw [zero_apply, sub_zero, real_inner_self_eq_norm_sq, one_mul]
  · change max ((0 : ℝ →L[ℝ] ℝ) (max θ 0) + θ) 0 = max θ 0
    rw [zero_apply, zero_add]
  · refine not_differentiableAt_abs_zero (((h.const_mul 2).sub
      differentiableAt_id).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_))
    change |t| = 2 * max t 0 - t
    rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht, max_eq_right ht]
      ring
    · rw [abs_of_nonneg ht, max_eq_left ht]
      ring

namespace EquilibriumKink

/-! An equilibrium network on `ℝ³` with ReLU for which the inclusion of
`ConvexAnalysis.clarkeJacobian_subset_convexHull_of_eventually_isFixedPt_layer` is strict. The first
two coordinates are `max θ 0` and `max (-θ) 0`, the third subtracts them. The kinks cancel in the
difference `max θ 0 - max (-θ) 0 = θ`, but the choices of `relu' 0` in the two coordinates are
independent. The same difference is used for layered networks in
`ConvexAnalysis.ReluSubReluNeg.two_mul_smul_id_mem_backpropJacobians`. -/

/-- The weight `v ↦ (0, 0, v₀ - v₁)`. -/
noncomputable def weight : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj 0 - EuclideanSpace.proj 1)
    (EuclideanSpace.single 2 1)

/-- The derivative `θ ↦ (θ, -θ, 0)` of the bias. -/
noncomputable def biasDeriv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.toSpanSingleton ℝ !₂[1, -1, 0]

/-- The bias `θ ↦ (θ, -θ, 1)`. -/
noncomputable def bias (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := biasDeriv θ + EuclideanSpace.single 2 1

/-- The activation, ReLU in each coordinate. -/
noncomputable def activation : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  separableActivation fun _ t ↦ max t 0

/-- The equilibrium `(max θ 0, max (-θ) 0, max (1 + θ) 0)`. -/
noncomputable def equilibrium (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[max θ 0, max (-θ) 0, max (1 + θ) 0]

/-- The activation is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_activation : IsFirmlyNonexpansive activation :=
  (IsProx.euclideanSpace fun _ ↦ isProxActivation_relu.isProx).isFirmlyNonexpansive

/-- The coordinates of `weight v`. -/
theorem weight_apply (v : EuclideanSpace ℝ (Fin 3)) : weight v = !₂[0, 0, v 0 - v 1] := by
  ext i
  fin_cases i <;> simp [weight]

/-- `I - weight` is strongly monotone, with the constant `1 / 4`. -/
theorem mul_norm_sq_le_inner_sub_weight (v : EuclideanSpace ℝ (Fin 3)) :
    1 / 4 * ‖v‖ ^ 2 ≤ ⟪v - weight v, v⟫_ℝ := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq, weight_apply, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [sq_nonneg (3 * v 2 - 2 * (v 0 - v 1)), sq_nonneg (v 0 + v 1)]

/-- `equilibrium θ` is the equilibrium for the bias `bias θ`, for every `θ`. -/
theorem isFixedPt_layer_equilibrium (θ : ℝ) :
    IsFixedPt (layer weight (bias θ) activation) (equilibrium θ) := by
  change activation (weight (equilibrium θ) + bias θ) = equilibrium θ
  rw [weight_apply]
  ext i
  fin_cases i
  · simp [activation, equilibrium, bias, biasDeriv]
  · simp [activation, equilibrium, bias, biasDeriv]
  · have h : max θ 0 - max (-θ) 0 = θ := max_zero_sub_max_neg_zero_eq_self θ
    simp [activation, equilibrium, bias, biasDeriv, h, add_comm]

/-- The third coordinate of every generalized derivative of the equilibrium at `0` is `1`. -/
theorem apply_two_of_mem_clarkeJacobian {A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : A ∈ clarkeJacobian equilibrium 0) : A 1 2 = 1 := by
  obtain ⟨K, U, hU, hK⟩ := exists_lipschitzOnWith_of_eventually_isFixedPt_layer
    (W := fun _ : ℝ ↦ weight) (c := bias) (θ₀ := (0 : ℝ)) isFirmlyNonexpansive_activation
    (by norm_num : (0 : ℝ) < 1 / 4)
    mul_norm_sq_le_inner_sub_weight (Eventually.of_forall isFixedPt_layer_equilibrium) univ_mem
    (LipschitzWith.const weight).lipschitzOnWith univ_mem
    (biasDeriv.lipschitzWith.add (LipschitzWith.const _)).lipschitzOnWith
  let P : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj 2
  have h : P.comp A ∈ clarkeJacobian (P ∘ equilibrium) 0 :=
    (clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer hU hK P.hasStrictFDerivAt).superset
      ⟨A, hA, rfl⟩
  have he : P ∘ equilibrium =ᶠ[𝓝 0] fun θ ↦ 1 + id θ := by
    filter_upwards [lt_mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0)] with θ hθ
    exact max_eq_left (by change 0 ≤ 1 + θ; linarith)
  rw [clarkeJacobian_congr he, clarkeJacobian_eq_singleton_of_hasStrictFDerivAt
    ((hasStrictFDerivAt_id (0 : ℝ)).const_add 1)] at h
  exact congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) h

/-- The identity lies in the generalized Jacobian of the activation at the equilibrium for
`θ = 0`. -/
theorem id_mem_clarkeJacobian_activation : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) ∈
    clarkeJacobian activation (weight (equilibrium 0) + bias 0) := by
  have hL : LipschitzWith 1 fun t : ℝ ↦ max t 0 :=
    (isProx_iff_real.1 isProxActivation_relu.isProx).2
  have key : ∀ t : ℝ, 0 ≤ t →
      ContinuousLinearMap.id ℝ ℝ ∈ clarkeJacobian (fun t : ℝ ↦ max t 0) t := fun t ht ↦ by
    refine jacobianLimits_subset_clarkeJacobian _ _ ∅
      (mem_jacobianLimits_iff_forall_exists.2 fun ε hε ↦ ⟨t + ε / 2, notMem_empty _, ?_⟩)
    have h : HasFDerivAt (fun t : ℝ ↦ max t 0) (ContinuousLinearMap.id ℝ ℝ) (t + ε / 2) :=
      (hasFDerivAt_id _).congr_of_eventuallyEq ((lt_mem_nhds (by linarith : 0 < t + ε / 2)).mono
        fun s hs ↦ max_eq_left hs.le)
    refine ⟨h.differentiableAt, ?_, by rwa [h.fderiv, dist_self]⟩
    rw [dist_eq_norm, add_sub_cancel_left, Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  rw [activation, clarkeJacobian_separableActivation fun i ↦
    ⟨1, univ, univ_mem, hL.lipschitzOnWith⟩]
  refine ⟨fun _ ↦ 1, fun i ↦ ?_, by ext; simp⟩
  rw [one_smul]
  refine key _ ?_
  rw [weight_apply]
  fin_cases i <;> simp [equilibrium, bias, biasDeriv]

/-- For `D = I` the formula for the derivative of the equilibrium gives a linear map with third
coordinate `2`. -/
theorem inverse_comp_apply_two :
    (Ring.inverse (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
      ContinuousLinearMap.id ℝ _ ∘L weight) ∘L
      ContinuousLinearMap.id ℝ _ ∘L biasDeriv) 1 2 = 2 := by
  have hR : IsFirmlyNonexpansive (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
    isFirmlyNonexpansive_coe_iff.2 fun h ↦ (real_inner_self_eq_norm_sq h).ge
  have hE := hR.isUnit_id_sub_comp (by norm_num : (0 : ℝ) < 1 / 4) mul_norm_sq_le_inner_sub_weight
  have h1 : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
      ContinuousLinearMap.id ℝ _ ∘L weight) !₂[1, -1, 2] = biasDeriv 1 := by
    change !₂[1, -1, 2] - weight !₂[1, -1, 2] = biasDeriv 1
    rw [weight_apply]
    ext i
    fin_cases i
    · simp [biasDeriv]
    · simp [biasDeriv]
    · simp [biasDeriv]
      norm_num
  have h2 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
    T !₂[1, -1, 2]) (Ring.inverse_mul_cancel _ hE)
  change (Ring.inverse (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    ContinuousLinearMap.id ℝ _ ∘L weight)) (biasDeriv 1) 2 = 2
  rw [← h1]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h2

/-- **The inclusion for the equilibrium can be strict**: `D = I` lies in the generalized Jacobian of
ReLU at the equilibrium for `θ = 0`, but `(I - D W)⁻¹ D c' = (1, -1, 2)` is not a generalized
derivative of the equilibrium, whose third coordinate would be `1`. So the formula of
[WinstonKolter2020, Theorem 2][WinstonKolter2020] for one element `D` of the generalized Jacobian
need not give an element of the generalized Jacobian of the equilibrium. -/
theorem clarkeJacobian_equilibrium_ssubset : clarkeJacobian equilibrium 0 ⊂ convexHull ℝ
    ((fun D ↦ Ring.inverse (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) - D ∘L weight) ∘L
      D ∘L biasDeriv) '' clarkeJacobian activation (weight (equilibrium 0) + bias 0)) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have h := clarkeJacobian_subset_convexHull_of_eventually_isFixedPt_layer
      (W := fun _ : ℝ ↦ weight) (c := bias) (θ₀ := (0 : ℝ)) (W' := 0) (c' := biasDeriv)
      isFirmlyNonexpansive_activation (by norm_num : (0 : ℝ) < 1 / 4)
      mul_norm_sq_le_inner_sub_weight
      (Eventually.of_forall isFixedPt_layer_equilibrium) (hasStrictFDerivAt_const _ _)
      (biasDeriv.hasStrictFDerivAt.add_const _)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h
  · have h1 := apply_two_of_mem_clarkeJacobian (h (subset_convexHull ℝ _
      ⟨_, id_mem_clarkeJacobian_activation, rfl⟩))
    rw [inverse_comp_apply_two] at h1
    norm_num at h1

end EquilibriumKink

end ConvexAnalysis
