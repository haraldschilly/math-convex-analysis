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
`z = R (W z + c)` the implicit function theorem for Lipschitz maps gives the generalized Jacobian of
the equilibrium also where the activation `R` has kinks.

## Main statements

* `ConvexAnalysis.IsConservativeMap.clarkeJacobian_subset_convexHull`: **the generalized Jacobian
  lies in the convex hull of every conservative Jacobian**;
  `ConvexAnalysis.IsConservativeMap.isConservativeMap_clarkeJacobian`: it is itself conservative, if
  `F` has a conservative Jacobian.
* `ConvexAnalysis.clarkeJacobian_layeredNetwork_subset_convexHull`: for a network whose activations
  have conservative fields, it lies in the convex hull of the backpropagation Jacobians.
* `ConvexAnalysis.clarkeJacobian_separableActivation_subset`: the elements of the Jacobian of a
  separable activation are diagonal.
* `ConvexAnalysis.exists_lipschitzOnWith_of_eventually_isFixedPt_layer`: the equilibrium depends on
  the parameters in a Lipschitz way.
* `ConvexAnalysis.clarkeJacobian_subset_convexHull_of_eventually_isFixedPt_layer`: **the generalized
  Jacobian of the equilibrium** lies in the convex hull of `(I - D W)⁻¹ D (W' (·) z + c')`, where
  `D` runs through the generalized Jacobian of `R`.

## Implementation notes

*What this says about automatic differentiation.* The inclusions go one way. Every element of
the generalized Jacobian of a network is a convex combination of backpropagation Jacobians, but an
output of backpropagation need not lie in the generalized Jacobian: for `x ↦ relu x - relu (-x)`,
which is the identity, it is `2 s • id` with `s` the value chosen for `relu' 0`
(`ConvexAnalysis.ReluSubReluNeg.two_mul_smul_id_mem_backpropJacobians`). In the same way
`(I - D W)⁻¹ D (W' (·) z + c')` for one `D` in the Jacobian of `R` need not lie in the generalized
Jacobian of the equilibrium.

*Proofs.* The first inclusion takes for the null set in
`ConvexAnalysis.clarkeJacobian_eq_convexHull_jacobianLimits` the points at which the conservative
Jacobian is not `{F'}`. The equilibrium is an implicit function of `z - R (W θ z + c θ)`; that it is
Lipschitz follows from the strong monotonicity of `I - W θ` and not from the inverse function
theorem. [WinstonKolter2020, Theorem 2][WinstonKolter2020] writes the derivative with a generalized
Jacobian of the activation; `ConvexAnalysis.hasFDerivAt_of_eventually_isFixedPt_layer` is the case
in which `R` is differentiable at the point.

*Left out.* Equality or strictness of the last inclusion; the backward pass for a chosen `D` at a
kink as a conservative field of the loss.

## References

* [J. Bolte, E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic
  gradient methods and deep learning*][BoltePauwels2021], Math. Program., 2021.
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
of [BoltePauwels2021, Corollary 1][BoltePauwels2021] for maps instead of real-valued functions. -/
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

/-- The generalized Jacobian of a locally Lipschitz map has nonempty values, a closed graph and is
locally bounded. -/
theorem isLocallyBoundedClosedGraph_clarkeJacobian (hF : LocallyLipschitz F) :
    IsLocallyBoundedClosedGraph (clarkeJacobian F) where
  nonempty x := by
    obtain ⟨K, U, hU, hK⟩ := hF x
    exact nonempty_clarkeJacobian hU hK
  isClosed_graph := by
    refine isClosed_of_closure_subset fun p hp ↦ ?_
    obtain ⟨K, U, hU, hK⟩ := hF p.1
    obtain ⟨q, hq, hqp⟩ := mem_closure_iff_seq_limit.1 hp
    exact mem_clarkeJacobian_of_tendsto hU hK (continuous_fst.continuousAt.tendsto.comp hqp)
      (continuous_snd.continuousAt.tendsto.comp hqp) (Eventually.of_forall hq)
  locallyBounded x := by
    obtain ⟨K, U, hU, hK⟩ := hF x
    refine ⟨interior U, interior_mem_nhds.2 hU, (Metric.isBounded_closedBall (x := 0)
      (r := (K : ℝ))).subset (iUnion₂_subset fun y hy A hA ↦ ?_)⟩
    exact mem_closedBall_zero_iff.2
      (norm_le_of_mem_clarkeJacobian (mem_interior_iff_mem_nhds.1 hy) hK hA)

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

/-- The elements of the generalized Jacobian of a separable activation at `y` are diagonal, and
the `i`-th diagonal entry is a generalized derivative of `φ i` at `y i`. -/
theorem clarkeJacobian_separableActivation_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, LocallyLipschitz (φ i)) (y : EuclideanSpace ℝ ι) :
    clarkeJacobian (separableActivation φ) y ⊆
      (fun d : ι → ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) ''
        {d | ∀ i, d i • ContinuousLinearMap.id ℝ ℝ ∈ clarkeJacobian (φ i) (y i)} := by
  intro A hA
  obtain ⟨K, U, hU, hK⟩ := locallyLipschitz_separableActivation hφ y
  have hrow : ∀ i, ∃ B ∈ clarkeJacobian (φ i) (y i),
      B.comp (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ ι)) =
        (EuclideanSpace.proj i).comp A := fun i ↦ by
    obtain ⟨L, V, hV, hL⟩ := hφ i (y i)
    let P : StrongDual ℝ (EuclideanSpace ℝ ι) := EuclideanSpace.proj i
    have h1 := proj_comp_mem_clarkeSubdifferentialDual hU hK hA i
    have hPc : P ⁻¹' V ∈ 𝓝 y := P.continuous.continuousAt.preimage_mem_nhds hV
    have h2 : LipschitzOnWith (L * ‖P‖₊) (φ i ∘ P) (P ⁻¹' V) :=
      hL.comp P.lipschitzWith.lipschitzOnWith fun _ h ↦ h
    have h3 : (EuclideanSpace.proj i).comp A ∈ clarkeJacobian (φ i ∘ P) y := by
      rw [← clarkeSubdifferentialDual_eq_clarkeJacobian hPc h2]
      exact h1
    exact clarkeJacobian_comp_subset_of_hasStrictFDerivAt_inner P.hasStrictFDerivAt hV hL h3
  choose B hB hBA using hrow
  have hB1 : ∀ i t, B i t = B i 1 * t := fun i t ↦ by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨fun i ↦ B i 1, fun i ↦ ?_, ?_⟩
  · have : B i 1 • ContinuousLinearMap.id ℝ ℝ = B i := by
      ext
      simp
    rw [this]
    exact hB i
  · ext v i
    rw [Matrix.toEuclideanCLM_diagonal_apply]
    exact (hB1 i (v i)).symm.trans
      (congrArg (fun T : StrongDual ℝ (EuclideanSpace ℝ ι) ↦ T v) (hBA i))

end Network

/-! ### Equilibrium networks -/

section Equilibrium

variable {H Θ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup Θ]
  {R : H → H} {m : ℝ} {z : Θ → H} {θ₀ : Θ} {W : Θ → H →L[ℝ] H} {c : Θ → H}

/-- **The equilibrium is Lipschitz in the parameters**: let `R` be firmly nonexpansive, `I - W θ`
`m`-strongly monotone with `m > 0` and `z θ = R (W θ z θ + c θ)` for `θ` near `θ₀`. If `W` and `c`
are Lipschitz near `θ₀`, then so is `z`. -/
theorem exists_lipschitzOnWith_of_eventually_isFixedPt_layer (hR : IsFirmlyNonexpansive R)
    (hm : 0 < m) (hW : ∀ᶠ θ in 𝓝 θ₀, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W θ v, v⟫_ℝ)
    (hz : ∀ᶠ θ in 𝓝 θ₀, IsFixedPt (layer (W θ) (c θ) R) (z θ))
    {K L : ℝ≥0} {U V : Set Θ} (hU : U ∈ 𝓝 θ₀) (hWL : LipschitzOnWith K W U) (hV : V ∈ 𝓝 θ₀)
    (hcL : LipschitzOnWith L c V) : ∃ M : ℝ≥0, ∃ U' ∈ 𝓝 θ₀, LipschitzOnWith M z U' := by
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
[WinstonKolter2020, Theorem 2][WinstonKolter2020]: let `R` be firmly nonexpansive, `I - W θ`
`m`-strongly monotone with `m > 0` and `z θ = R (W θ z θ + c θ)` for `θ` near `θ₀`, and let `W`
and `c` be strictly differentiable at `θ₀`. Then the generalized Jacobian of `z` at `θ₀` lies in
the convex hull of the maps `(I - D W θ₀)⁻¹ D (W' (·) z θ₀ + c')` with `D` in the generalized
Jacobian of `R` at `W θ₀ z θ₀ + c θ₀`. The inverses exist
(`ConvexAnalysis.IsFirmlyNonexpansive.isUnit_id_sub_comp`). -/
theorem clarkeJacobian_subset_convexHull_of_eventually_isFixedPt_layer
    [FiniteDimensional ℝ H] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] {W' : Θ →L[ℝ] H →L[ℝ] H}
    {c' : Θ →L[ℝ] H} (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ᶠ θ in 𝓝 θ₀, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W θ v, v⟫_ℝ)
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
  have hE := (isFirmlyNonexpansive_of_mem_clarkeJacobian hR hD).isUnit_id_sub_comp hm
    hW.self_of_nhds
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

end Equilibrium

end ConvexAnalysis
