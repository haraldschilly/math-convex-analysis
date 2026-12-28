/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ClarkeJacobian
public import ConvexAnalysis.ConstraintRegularity
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Inverse and implicit function theorems for Lipschitz maps

Let `F` be Lipschitz near `x`, between finite-dimensional real normed spaces. If all elements of the
generalized Jacobian `clarkeJacobian F x` (`ClarkeJacobian.lean`) are bijective, `F` has a Lipschitz
inverse near `x` [Clarke, Theorem 7.1.1][Clarke]. The file proves this from two results of
independent use, for injective and for surjective elements, and derives the implicit function
theorem and inclusions for the generalized Jacobians of inverse and implicit functions.

## Main statements

* `ConvexAnalysis.exists_forall_mul_norm_sub_le`: if all elements of `clarkeJacobian F x` are
  injective, then `m ‖y - z‖ ≤ ‖F y - F z‖` for `y` and `z` near `x`, for some `m > 0`.
* `ConvexAnalysis.exists_eq_and_norm_sub_le_of_surjective`: if they are surjective, the equation
  `F z = w` has for all `(y, w)` near `(x, F x)` a solution with `‖z - y‖ ≤ m ‖F y - w‖`;
  `ConvexAnalysis.nhds_eq_map_of_surjective`: then `F` is open at `x`.
* `ConvexAnalysis.exists_openPartialHomeomorph_of_bijective`: **the inverse function theorem**.
* `ConvexAnalysis.exists_implicitFunction_of_bijective`: **the implicit function theorem** for all
  values of `H` near `H p`; `ConvexAnalysis.exists_implicitFunction_eq_of_bijective` for the single
  equation `H (y, ζ y) = H p`, with uniqueness and the generalized Jacobian of `ζ`.
* `ConvexAnalysis.clarkeJacobian_subset_convexHull_of_comp_eventuallyEq`: an inclusion for the
  Jacobian of a Lipschitz solution `g` of `Ψ (g y) = ψ y`;
  `ConvexAnalysis.clarkeJacobian_symm_subset` for the inverse, and
  `ConvexAnalysis.clarkeJacobian_subset_convexHull_implicit` for implicit functions.
* `ConvexAnalysis.forall_mem_jacobianLimits_abs_bijective_and_not_injOn`: for `t ↦ |t|` all limits
  of derivatives at `0` are bijective, but there is no inverse near `0`. So the convex hull in the
  definition of the Jacobian is essential.
* `ConvexAnalysis.exists_openPartialHomeomorph_absMixMap`: the theorem applied to
  `(x, y) ↦ (|x| + y, 2 x + |y|)`, an example of Clarke, whose Jacobian at `0` is computed in
  `ConvexAnalysis.mem_clarkeJacobian_absMixMap_iff`.

## Implementation notes

*Proof.* The lower bound follows from compactness, upper hemicontinuity and the mean value theorem:
the linear maps close to `clarkeJacobian F x` have a common lower bound, they form a convex set, and
`F y - F z = A (y - z)` with `A` in it. Solvability is metric regularity for the constraints
`F z - w = 0` (`ConvexAnalysis.NoAbnormalMultiplierAt.exists_dist_le`, by Ekeland's principle); an
abnormal multiplier would be a functional `w ≠ 0` with `w ∘ A = 0` for some `A` in the Jacobian.
Clarke proves the lower bound with a separating vector and Fubini's theorem, and solves the equation
by minimizing the distance to the value, which uses the lower bound. He gives the way through the
constraints for one direction in the corollary to [Clarke, Theorem 6.6.1][Clarke].

*Form.* The inverse is the inverse of an `OpenPartialHomeomorph` that is `F` as a function, as in
Mathlib's `HasStrictFDerivAt.toOpenPartialHomeomorph`, and has a source inside a given
neighborhood. The two spaces need not be the same; that their dimensions agree follows from the
hypothesis. Mathlib's theorem covers strictly differentiable maps and all complete spaces; for them
the Jacobian is `{F'}`.

*Left out.* The variant that leaves out a null set in the Jacobian needs no separate statement
(`ConvexAnalysis.clarkeJacobian_eq_convexHull_jacobianLimits`). Not done: smoothness of the inverse
for `C^k` maps, which is Mathlib's theorem; criteria by coderivatives (compare
[RW, Chapter 9][RW]); semismooth Newton methods.

*Other libraries* (read on 2026-12-28; nothing is adapted from them).
* PaperLib (`google-deepmind/formal-papers`, commit a83cc06),
  `PaperLib/Optimization/VariationalAnalysis/ClarkeInverse.lean`: the inverse function theorem on
  balls for spaces of equal dimension, through invariance of domain. A text search for "implicit" in
  the files read found no implicit function theorem.
* OptimizationDynamics (`phierhager/OptimizationDynamics`, commit 2cfec3a),
  `OptimizationDynamics/Foundations/Analysis/Calculus/ClarkeInverse.lean`: the inverse function
  theorem for maps of a space into itself; `Nonconvex/BilevelAndImplicitDiff.lean` differentiates
  implicit functions of smooth data.
* Mathlib has the inverse and implicit function theorems for strictly differentiable maps, and no
  open pull request for Lipschitz maps ("Lipschitz inverse function", "implicit function"). For
  optlib and ReasBook see `ClarkeJacobian.lean`.

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Section 7.1.
* [R. T. Rockafellar, R. J.-B. Wets, *Variational Analysis*][RW], Springer, 1998, Chapter 9.

## Tags

inverse function theorem, implicit function theorem, Lipschitz map, generalized Jacobian, metric
regularity, nonsmooth analysis
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal

namespace ConvexAnalysis

/-! ### Injective, surjective and bijective Jacobians -/

section Basic

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {F : E → G} {x : E} {U : Set E} {K : ℝ≥0}

omit [FiniteDimensional ℝ G] in
/-- A compact set `C` of injective linear maps has a common lower bound `m ‖v‖ ≤ ‖A v‖` with
`m > 0`, which also holds for the linear maps at distance at most `m` from `C`. -/
theorem exists_forall_mem_cthickening_mul_norm_le {C : Set (E →L[ℝ] G)} (hC : IsCompact C)
    (hinj : ∀ A ∈ C, Function.Injective A) :
    ∃ m > 0, ∀ A ∈ cthickening m C, ∀ v, m * ‖v‖ ≤ ‖A v‖ := by
  have hP : IsCompact (C ×ˢ sphere (0 : E) 1) := hC.prod (isCompact_sphere 0 1)
  have hcont : Continuous fun p : (E →L[ℝ] G) × E ↦ ‖p.1 p.2‖ := by fun_prop
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ A ∈ C, ∀ v : E, ‖v‖ = 1 → m ≤ ‖A v‖ := by
    rcases (C ×ˢ sphere (0 : E) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun A hA v hv ↦
        absurd (show (A, v) ∈ C ×ˢ sphere (0 : E) 1 from ⟨hA, by simpa using hv⟩)
          (h ▸ notMem_empty _)⟩
    · obtain ⟨⟨A, v⟩, ⟨hA, hv⟩, hmin⟩ := hP.exists_isMinOn h hcont.continuousOn
      have hv' : ‖v‖ = 1 := by simpa using hv
      refine ⟨‖A v‖, norm_pos_iff.2 fun h0 ↦ ?_, fun B hB w hw ↦
        hmin (show (B, w) ∈ C ×ˢ sphere (0 : E) 1 from ⟨hB, by simpa using hw⟩)⟩
      have : v = 0 := hinj A hA (by rw [h0, map_zero])
      simp [this] at hv'
  have hmul : ∀ A ∈ C, ∀ v : E, m * ‖v‖ ≤ ‖A v‖ := by
    intro A hA v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have h := hmle A hA (‖v‖⁻¹ • v) (norm_smul_inv_norm hv)
    rwa [map_smul, norm_smul, norm_inv, norm_norm, le_inv_mul_iff₀ (norm_pos_iff.2 hv),
      mul_comm] at h
  refine ⟨m / 2, half_pos hm, fun A hA v ↦ ?_⟩
  rw [hC.cthickening_eq_biUnion_closedBall (half_pos hm).le] at hA
  obtain ⟨B, hB, hAB⟩ := mem_iUnion₂.1 hA
  have h1 := hmul B hB v
  have h2 : ‖B v - A v‖ ≤ m / 2 * ‖v‖ := (B - A).le_of_opNorm_le (by
    rw [← dist_eq_norm, dist_comm]
    exact hAB) v
  have h3 := norm_sub_norm_le (B v) (A v)
  linarith

/-- The lower bounds for `F` and for its Jacobians on one ball. -/
private theorem exists_ball_mul_norm_le (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    (hinj : ∀ A ∈ clarkeJacobian F x, Function.Injective A) :
    ∃ m > 0, ∃ r > 0, ball x r ⊆ U ∧
      (∀ y ∈ ball x r, ∀ A ∈ clarkeJacobian F y, ∀ v, m * ‖v‖ ≤ ‖A v‖) ∧
      ∀ y ∈ ball x r, ∀ z ∈ ball x r, m * ‖y - z‖ ≤ ‖F y - F z‖ := by
  obtain ⟨m, hm, hle⟩ := exists_forall_mem_cthickening_mul_norm_le
    (isCompact_clarkeJacobian hU hF) hinj
  have h1 := (upperHemicontinuousAt_clarkeJacobian hU hF).forall_isOpen _
    (isOpen_thickening (δ := m)) (self_subset_thickening hm _)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU h1)
  refine ⟨m, hm, r, hr, fun y hy ↦ (hrU hy).1, fun y hy A hA v ↦
    hle A (thickening_subset_cthickening _ _ ((hrU hy).2 hA)) v, fun y hy z hz ↦ ?_⟩
  have hseg : segment ℝ z y ⊆ ball x r := (convex_ball x r).segment_subset hz hy
  obtain ⟨A, hA, h⟩ := exists_mem_convexHull_clarkeJacobian_sub_eq (F := F) (x := z) (y := y)
    fun w hw ↦ ⟨K, ball x r, isOpen_ball.mem_nhds (hseg hw), hF.mono fun y hy ↦ (hrU hy).1⟩
  rw [h]
  refine hle A (convexHull_min ?_ ((convex_clarkeJacobian F x).cthickening m) hA) _
  exact iUnion₂_subset fun w hw B hB ↦
    thickening_subset_cthickening _ _ ((hrU (hseg hw)).2 hB)

/-- **Injective Jacobians give a lower bound**, part of the proof of
[Clarke, Theorem 7.1.1][Clarke]: if all elements of the generalized Jacobian at `x` are injective,
then `m ‖y - z‖ ≤ ‖F y - F z‖` near `x` for some `m > 0`. In particular `F` is injective near `x`.
The dimension of the range may be larger than that of the domain. -/
theorem exists_forall_mul_norm_sub_le (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    (hinj : ∀ A ∈ clarkeJacobian F x, Function.Injective A) :
    ∃ m > 0, ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V, m * ‖y - z‖ ≤ ‖F y - F z‖ := by
  obtain ⟨m, hm, r, hr, -, -, h⟩ := exists_ball_mul_norm_le hU hF hinj
  exact ⟨m, hm, ball x r, ball_mem_nhds x hr, h⟩

/-- **Surjective Jacobians give solvability with a linear estimate**, more general than the
corollary to [Clarke, Theorem 6.6.1][Clarke]: if all elements of the generalized Jacobian at `x`
are surjective, then for all `(y, w)` near `(x, F x)` the equation `F z = w` has a solution `z`
with `‖z - y‖ ≤ m ‖F y - w‖`. Clarke has equal dimensions, nonsingular matrices and `y = x`. -/
theorem exists_eq_and_norm_sub_le_of_surjective (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    (hsurj : ∀ A ∈ clarkeJacobian F x, Function.Surjective A) :
    ∃ m > 0, ∀ᶠ p : E × G in 𝓝 (x, F x), ∃ z, F z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖F p.1 - p.2‖ := by
  let φ : G ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ G)) := toEuclidean
  let P : G →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ G)) := φ
  let g : Empty → E → ℝ := fun i ↦ i.elim
  let h : Fin (Module.finrank ℝ G) → E → ℝ := fun j y ↦ φ (F y) j - φ (F x) j
  have hcm : ∀ y z, ‖constraintMap g h y - constraintMap g h z‖ = ‖φ (F y) - φ (F z)‖ := by
    intro y z
    simp [EuclideanSpace.norm_eq, Fintype.sum_sum_type, h]
  have hL : LipschitzOnWith (‖P‖₊ * K) (constraintMap g h) U := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
    rw [dist_eq_norm, hcm, ← dist_eq_norm]
    exact (P.lipschitzWith.comp_lipschitzOnWith hF).dist_le_mul y hy z hz
  have hcq : NoAbnormalMultiplierAt g h univ (‖P‖₊ * K : ℝ≥0) x := by
    intro r s hrs
    refine ⟨funext fun i ↦ i.elim, ?_⟩
    let w : StrongDual ℝ G := (∑ j, s j • EuclideanSpace.proj j : StrongDual ℝ
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ G)))).comp P
    have hw : ∀ q, w q = ∑ j, s j * φ q j := fun q ↦ by
      simp [w, P]
    have h0 := hrs.zero_mem
    have heq : clarkeLagrangian 0 g h univ (‖P‖₊ * K : ℝ≥0) 0 r s =
        (fun q ↦ w q - w (F x)) ∘ F := by
      ext y
      rw [clarkeLagrangian_apply, infDist_zero_of_mem (mem_univ y)]
      simp [hw, h, mul_sub, Finset.sum_sub_distrib]
    rw [heq, clarkeSubdifferentialDual_comp_eq_image_clarkeJacobian hU hF
      (w.hasStrictFDerivAt.sub_const _)] at h0
    obtain ⟨A, hA, hwA⟩ := h0
    have hw0 : ∀ q, w q = 0 := fun q ↦ by
      obtain ⟨v, rfl⟩ := hsurj A hA q
      exact congrArg (fun B : StrongDual ℝ E ↦ B v) hwA
    funext j
    have h1 := hw0 (φ.symm (EuclideanSpace.single j 1))
    rw [hw] at h1
    simpa [Pi.single_apply] using h1
  obtain ⟨m, hm, hev⟩ := hcq.exists_dist_le (fun i ↦ i.elim) (fun j ↦ sub_self _)
    ⟨closedBall x 1, closedBall_mem_nhds x one_pos, by
      have := FiniteDimensional.proper_real E
      simpa using (isCompact_closedBall x 1).isComplete⟩ hU hL le_rfl
  let q : G → EuclideanSpace ℝ (Empty ⊕ Fin (Module.finrank ℝ G)) := fun w ↦
    WithLp.toLp 2 (Sum.elim (fun i ↦ i.elim) fun j ↦ φ (F x) j - φ w j)
  have hq : Continuous q := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    rcases i with i | j
    · exact i.elim
    · exact continuous_const.sub ((EuclideanSpace.proj j).continuous.comp φ.continuous)
  have hq0 : q (F x) = 0 := by
    ext i
    rcases i with i | j
    · exact i.elim
    · simp [q]
  have hlim : Tendsto (fun p : E × G ↦ (p.1, q p.2)) (𝓝 (x, F x)) (𝓝 (x, 0)) := by
    have := (continuous_fst.prodMk (hq.comp continuous_snd)).tendsto (x, F x)
    simpa [hq0] using this
  refine ⟨m * (‖P‖ + 1), by positivity, (hlim.eventually hev).mono fun p hp ↦ ?_⟩
  obtain ⟨z, ⟨-, -, hz⟩, hzd⟩ := hp (mem_univ _)
  refine ⟨z, φ.injective ?_, ?_⟩
  · ext j
    have := hz j
    simp only [h, q, Sum.elim_inr] at this
    linarith
  · have hres : constraintResidual (constraintMap g h p.1 + q p.2) = ‖φ (F p.1 - p.2)‖ := by
      simp [constraintResidual, EuclideanSpace.norm_eq, h, q]
    rw [hres, dist_eq_norm] at hzd
    refine hzd.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hm.le
    refine (P.le_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- **Surjective Jacobians give openness at `x`**: `F` maps neighborhoods of `x` to neighborhoods
of `F x`. For strictly differentiable maps this is Mathlib's
`HasStrictFDerivAt.map_nhds_eq_of_surj`. -/
theorem nhds_eq_map_of_surjective (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    (hsurj : ∀ A ∈ clarkeJacobian F x, Function.Surjective A) : 𝓝 (F x) = map F (𝓝 x) := by
  refine le_antisymm (fun S hS ↦ ?_) (hF.continuousOn.continuousAt hU)
  obtain ⟨m, hm, h⟩ := exists_eq_and_norm_sub_le_of_surjective hU hF hsurj
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hS)
  have h1 : Tendsto (fun w ↦ (x, w)) (𝓝 (F x)) (𝓝 (x, F x)) := by
    exact tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [h1.eventually h, ball_mem_nhds (F x) (div_pos hε hm)] with w ⟨z, hz, hzd⟩ hw
  rw [← hz]
  refine hεS ?_
  rw [mem_ball, dist_eq_norm]
  refine hzd.trans_lt ?_
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ hm] at hw
  rw [norm_sub_rev, mul_comm]
  exact hw

/-- If all elements of the generalized Jacobian at `x` are bijective, the same holds at the points
near `x`. -/
theorem eventually_forall_bijective (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    (hbij : ∀ A ∈ clarkeJacobian F x, Function.Bijective A) :
    ∀ᶠ y in 𝓝 x, ∀ A ∈ clarkeJacobian F y, Function.Bijective A := by
  obtain ⟨A₀, hA₀⟩ := nonempty_clarkeJacobian hU hF
  have hdim : Module.finrank ℝ E = Module.finrank ℝ G :=
    (LinearEquiv.ofBijective (A₀ : E →ₗ[ℝ] G) (hbij A₀ hA₀)).finrank_eq
  obtain ⟨m, hm, r, hr, -, hA, -⟩ := exists_ball_mul_norm_le hU hF fun A hA ↦ (hbij A hA).1
  filter_upwards [ball_mem_nhds x hr] with y hy A hAy
  have hinj : Function.Injective (A : E →ₗ[ℝ] G) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h := hA y hy A hAy v
    have hv' : A v = 0 := hv
    rw [hv', norm_zero] at h
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h hm)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

/-- **The inverse function theorem for Lipschitz maps** [Clarke, Theorem 7.1.1][Clarke]: if `F` is
Lipschitz near `x` and all elements of the generalized Jacobian at `x` are bijective, then `F`
restricts to a homeomorphism between an open neighborhood of `x` and an open neighborhood of
`F x`, and the inverse is Lipschitz. The generalized Jacobian of the inverse is estimated in
`ConvexAnalysis.clarkeJacobian_symm_subset`. -/
theorem exists_openPartialHomeomorph_of_bijective (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    (hbij : ∀ A ∈ clarkeJacobian F x, Function.Bijective A) :
    ∃ Φ : OpenPartialHomeomorph E G, x ∈ Φ.source ∧ Φ.source ⊆ U ∧ ⇑Φ = F ∧
      ∃ L : ℝ≥0, LipschitzOnWith L Φ.symm Φ.target := by
  obtain ⟨m, hm, r, hr, hrU, -, hle⟩ := exists_ball_mul_norm_le hU hF fun A hA ↦ (hbij A hA).1
  obtain ⟨r', hr', hr'b⟩ := Metric.mem_nhds_iff.1 (eventually_forall_bijective hU hF hbij)
  let V := ball x (min r r')
  have hVr : V ⊆ ball x r := ball_subset_ball (min_le_left _ _)
  have hVb : ∀ y ∈ V, ∀ A ∈ clarkeJacobian F y, Function.Bijective A :=
    fun y hy ↦ hr'b (ball_subset_ball (min_le_right _ _) hy)
  have hinj : InjOn F V := fun y hy z hz hyz ↦ by
    have h := hle y (hVr hy) z (hVr hz)
    rw [hyz, sub_self, norm_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h hm))
  have hFV : LipschitzOnWith K F V := hF.mono (hVr.trans hrU)
  have : Nonempty E := ⟨x⟩
  let e : PartialEquiv E G := hinj.toPartialEquiv F V
  have ho : IsOpenMap (e.source.domRestrict e) := by
    refine isOpenMap_iff_nhds_le.2 fun y ↦ ?_
    have hy : V ∈ 𝓝 (y : E) := isOpen_ball.mem_nhds y.2
    change 𝓝 (F y) ≤ map (F ∘ Subtype.val) (𝓝 y)
    rw [← Filter.map_map, map_nhds_subtypeVal_eq_nhds y.2 hy]
    exact (nhds_eq_map_of_surjective hy hFV fun A hA ↦ (hVb y y.2 A hA).2).le
  refine ⟨.ofContinuousOpenRestrict e hFV.continuousOn ho isOpen_ball,
    mem_ball_self (lt_min hr hr'), hVr.trans hrU, rfl, ⟨m⁻¹, inv_nonneg.2 hm.le⟩, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have ha' : F (e.symm a) = a := e.right_inv ha
  have hb' : F (e.symm b) = b := e.right_inv hb
  have h := hle _ (hVr (e.map_target ha)) _ (hVr (e.map_target hb))
  rw [ha', hb'] at h
  change dist (e.symm a) (e.symm b) ≤ m⁻¹ * dist a b
  rw [dist_eq_norm, dist_eq_norm]
  exact (le_inv_mul_iff₀ hm).2 h

end Basic

/-! ### Jacobians of inverse and implicit functions -/

section Relations

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **The Jacobian of a solution of an equation**: let `g` and `Ψ` be Lipschitz, `Ψ (g y) = ψ y`
near `x` and `ψ` strictly differentiable at `x` with derivative `D`. Then the generalized Jacobian
of `g` at `x` lies in the convex hull of the linear maps `B` with `A ∘ B = D` for some `A` in the
generalized Jacobian of `Ψ` at `g x`. -/
theorem clarkeJacobian_subset_convexHull_of_comp_eventuallyEq {g : X → Y} {Ψ : Y → Z}
    {ψ : X → Z} {D : X →L[ℝ] Z} {x : X} {U : Set X} {V : Set Y} {K L : ℝ≥0} (hU : U ∈ 𝓝 x)
    (hg : LipschitzOnWith K g U) (hV : V ∈ 𝓝 (g x)) (hΨ : LipschitzOnWith L Ψ V)
    (heq : Ψ ∘ g =ᶠ[𝓝 x] ψ) (hψ : HasStrictFDerivAt ψ D x) :
    clarkeJacobian g x ⊆ convexHull ℝ {B | ∃ A ∈ clarkeJacobian Ψ (g x), A.comp B = D} := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hgc : ContinuousAt g x := hg.continuousOn.continuousAt hU
  obtain ⟨M, W, hW, hM⟩ := hψ.exists_lipschitzOnWith
  rw [clarkeJacobian_eq_convexHull_jacobianLimits hU hg
    (measure_interior_inter_setOf_not_differentiableAt (μ := MeasureTheory.Measure.addHaar) hM)]
  refine convexHull_mono ?_
  rintro B ⟨xs, hx, hd, hB⟩
  have hgx : Tendsto (fun k ↦ g (xs k)) atTop (𝓝 (g x)) := hgc.tendsto.comp hx
  have hψd : ∀ᶠ k in atTop, DifferentiableAt ℝ ψ (xs k) := by
    filter_upwards [hx.eventually (interior_mem_nhds.2 hW)] with k hk
    by_contra h
    exact (hd k).1 ⟨hk, h⟩
  have hlim := tendsto_fderiv_of_hasStrictFDerivAt hψ hx hψd
  have hA : ∀ᶠ k in atTop, ∃ A ∈ clarkeJacobian Ψ (g (xs k)),
      fderiv ℝ ψ (xs k) = A.comp (fderiv ℝ g (xs k)) ∧ ‖A‖ ≤ L := by
    filter_upwards [hx.eventually heq.eventually_nhds, hψd,
      hgx.eventually (eventually_mem_nhds_iff.2 hV)] with k hk hkd hkV
    have hk' : Ψ ∘ g =ᶠ[𝓝 (xs k)] ψ := hk
    obtain ⟨A, hA, h⟩ := exists_mem_clarkeJacobian_fderiv_comp_eq hkV hΨ (hd k).2
      (hkd.congr_of_eventuallyEq hk')
    exact ⟨A, hA, hk'.fderiv_eq.symm.trans h, norm_le_of_mem_clarkeJacobian hkV hΨ hA⟩
  obtain ⟨A, hA⟩ := hA.choice
  have : ProperSpace (Y →L[ℝ] Z) := FiniteDimensional.proper_real _
  obtain ⟨A₀, -, φ, hφ, hA₀⟩ := (isCompact_closedBall (0 : Y →L[ℝ] Z) L).isSeqCompact
    |>.subseq_of_frequently_in (hA.mono fun k h ↦ mem_closedBall_zero_iff.2 h.2.2).frequently
  refine ⟨A₀, mem_clarkeJacobian_of_tendsto hV hΨ (hgx.comp hφ.tendsto_atTop) hA₀
    (hφ.tendsto_atTop.eventually (hA.mono fun k h ↦ h.1)), ?_⟩
  refine tendsto_nhds_unique ?_ (hlim.comp hφ.tendsto_atTop)
  refine (((ContinuousLinearMap.compL ℝ X Y Z).isBoundedBilinearMap.continuous.tendsto
    (A₀, B)).comp (hA₀.prodMk_nhds (hB.comp hφ.tendsto_atTop))).congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually hA] with k hk
  exact hk.2.1.symm

/-- The generalized Jacobian of a Lipschitz right inverse `g` of `F` lies in the convex hull of
the right inverses of the elements of the generalized Jacobian of `F`. -/
theorem clarkeJacobian_subset_convexHull_rightInverse {F : Y → Z} {g : Z → Y} {w : Z} {U : Set Z}
    {V : Set Y} {K L : ℝ≥0} (hU : U ∈ 𝓝 w) (hg : LipschitzOnWith K g U) (hV : V ∈ 𝓝 (g w))
    (hF : LipschitzOnWith L F V) (hFg : ∀ᶠ v in 𝓝 w, F (g v) = v) :
    clarkeJacobian g w ⊆ convexHull ℝ
      {B : Z →L[ℝ] Y | ∃ A ∈ clarkeJacobian F (g w), A.comp B = ContinuousLinearMap.id ℝ Z} :=
  clarkeJacobian_subset_convexHull_of_comp_eventuallyEq (ψ := fun v ↦ v) hU hg hV hF hFg
    (hasStrictFDerivAt_id w)

/-- **The generalized Jacobian of the inverse** lies in the convex hull of the inverses of the
elements of the generalized Jacobian, if these are bijective. -/
theorem clarkeJacobian_symm_subset {Φ : OpenPartialHomeomorph Y Z} {y : Y} {K L : ℝ≥0}
    (hy : y ∈ Φ.source) (hK : LipschitzOnWith K Φ Φ.source) (hL : LipschitzOnWith L Φ.symm Φ.target)
    (hbij : ∀ A ∈ clarkeJacobian Φ y, Function.Bijective A) :
    clarkeJacobian Φ.symm (Φ y) ⊆
      convexHull ℝ (ContinuousLinearMap.inverse '' clarkeJacobian Φ y) := by
  have hyt := Φ.open_target.mem_nhds (Φ.map_source hy)
  have h := clarkeJacobian_subset_convexHull_rightInverse (V := Φ.source) hyt hL
    (by rw [Φ.left_inv hy]; exact Φ.open_source.mem_nhds hy) hK
    (by filter_upwards [hyt] with v hv using Φ.right_inv hv)
  rw [Φ.left_inv hy] at h
  refine h.trans (convexHull_mono ?_)
  rintro B ⟨A, hA, hAB⟩
  refine ⟨A, hA, ?_⟩
  let e : Y ≃L[ℝ] Z := (LinearEquiv.ofBijective (A : Y →ₗ[ℝ] Z) (hbij A hA)).toContinuousLinearEquiv
  have he : A = e := rfl
  rw [he, ContinuousLinearMap.inverse_equiv]
  ext z
  refine e.injective ?_
  rw [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
  exact (congrArg (fun C : Z →L[ℝ] Z ↦ C z) hAB).symm

/-- **The generalized Jacobian of an implicit function**: if `ζ` is Lipschitz near `x` and
`H (y, ζ y)` is constant near `x`, then `clarkeJacobian ζ x` lies in the convex hull of the linear
maps `B` with `A (v, B v) = 0` for all `v`, for some `A` in the generalized Jacobian of `H` at
`(x, ζ x)`. -/
theorem clarkeJacobian_subset_convexHull_implicit {H : X × Y → Z} {ζ : X → Y} {x : X} {U : Set X}
    {V : Set (X × Y)} {K L : ℝ≥0} {c : Z} (hU : U ∈ 𝓝 x) (hζ : LipschitzOnWith K ζ U)
    (hV : V ∈ 𝓝 (x, ζ x)) (hH : LipschitzOnWith L H V) (heq : ∀ᶠ y in 𝓝 x, H (y, ζ y) = c) :
    clarkeJacobian ζ x ⊆ convexHull ℝ {B | ∃ A ∈ clarkeJacobian H (x, ζ x),
      A.comp ((ContinuousLinearMap.id ℝ X).prod B) = 0} := by
  let g : X → X × Y := fun y ↦ (y, ζ y)
  have hg : LipschitzOnWith (max 1 K) g U := LipschitzWith.id.lipschitzOnWith.prodMk hζ
  have hΨ : LipschitzOnWith (max 1 L) (fun p : X × Y ↦ (p.1, H p)) V :=
    LipschitzWith.prod_fst.lipschitzOnWith.prodMk hH
  have h := clarkeJacobian_subset_convexHull_of_comp_eventuallyEq (g := g) hU hg hV hΨ
    (ψ := fun y ↦ (y, c)) (heq.mono fun y hy ↦ Prod.ext rfl hy)
    ((hasStrictFDerivAt_id x).prodMk (hasStrictFDerivAt_const c x))
  let S : (X →L[ℝ] X × Y) →L[ℝ] (X →L[ℝ] Y) :=
    ContinuousLinearMap.compL ℝ X (X × Y) Y (ContinuousLinearMap.snd ℝ X Y)
  intro B hB
  have hB' : (ContinuousLinearMap.id ℝ X).prod B ∈ clarkeJacobian g x := by
    have hid : HasStrictFDerivAt (fun y : X ↦ y) (ContinuousLinearMap.id ℝ X) x :=
      hasStrictFDerivAt_id x
    exact (clarkeJacobian_prodMk_eq_of_hasStrictFDerivAt hU hζ hid).superset ⟨B, hB, rfl⟩
  have h2 := (S.toLinearMap.image_convexHull _).subset ⟨_, h hB', rfl⟩
  refine convexHull_mono ?_ h2
  rintro _ ⟨B', ⟨A', hA', hAB⟩, rfl⟩
  rw [clarkeJacobian_prodMk_eq_of_hasStrictFDerivAt hV hH hasStrictFDerivAt_fst] at hA'
  obtain ⟨A, hA, rfl⟩ := hA'
  refine ⟨A, hA, ?_⟩
  have h3 : ∀ v, B' v = (v, S B' v) := fun v ↦ Prod.ext
    (congrArg Prod.fst (congrArg (fun C : X →L[ℝ] X × Z ↦ C v) hAB) : (B' v).1 = v) rfl
  ext v
  change A (v, S B' v) = 0
  rw [← h3]
  exact congrArg Prod.snd (congrArg (fun C : X →L[ℝ] X × Z ↦ C v) hAB)

/-! ### The implicit function theorem -/

/-- **The implicit function theorem for Lipschitz maps**, for all values of `H` near `H p`;
sharper than the corollary to [Clarke, Theorem 7.1.1][Clarke]. If the partial maps `v ↦ A (0, v)`
are bijective for all `A` in the generalized Jacobian of `H` at `p`, there is a function `ζ`,
Lipschitz near `(p.1, H p)`, such that `v = ζ (y, w)` solves `H (y, v) = w` for `(y, w)` near
`(p.1, H p)`, and it is the only solution near `p`. -/
theorem exists_implicitFunction_of_bijective {H : X × Y → Z} {p : X × Y} {U : Set (X × Y)}
    {K : ℝ≥0} (hU : U ∈ 𝓝 p) (hH : LipschitzOnWith K H U)
    (hbij : ∀ A ∈ clarkeJacobian H p,
      Function.Bijective (A.comp (ContinuousLinearMap.inr ℝ X Y))) :
    ∃ ζ : X × Z → Y, (∃ L : ℝ≥0, ∃ W ∈ 𝓝 (p.1, H p), LipschitzOnWith L ζ W) ∧
      (∀ᶠ q in 𝓝 (p.1, H p), H (q.1, ζ q) = q.2) ∧ ∀ᶠ q in 𝓝 p, ζ (q.1, H q) = q.2 := by
  have hF : LipschitzOnWith (max 1 K) (fun q : X × Y ↦ (q.1, H q)) U :=
    LipschitzWith.prod_fst.lipschitzOnWith.prodMk hH
  obtain ⟨Φ, hp, -, hΦ, L, hL⟩ := exists_openPartialHomeomorph_of_bijective hU hF (by
    rw [clarkeJacobian_prodMk_eq_of_hasStrictFDerivAt hU hH hasStrictFDerivAt_fst]
    rintro _ ⟨A, hA, rfl⟩
    have hsplit : ∀ q : X × Y, A q = A (q.1, 0) + A (0, q.2) := fun q ↦ by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
      have h1 : q.1 = 0 := congrArg Prod.fst hq
      have h2 : A q = 0 := congrArg Prod.snd hq
      have h3 : q.2 = 0 := (hbij A hA).1 (by
        change A (0, q.2) = A (0, 0)
        rw [hsplit, h1, ← Prod.zero_eq_mk, map_zero, zero_add] at h2
        rw [h2, ← Prod.zero_eq_mk, map_zero])
      exact Prod.ext h1 h3
    · rintro ⟨y, z⟩
      obtain ⟨v, hv⟩ := (hbij A hA).2 (z - A (y, 0))
      have hv' : A (0, v) = z - A (y, 0) := hv
      refine ⟨(y, v), Prod.ext rfl ?_⟩
      change A (y, v) = z
      rw [hsplit, hv', add_sub_cancel])
  have hpt : (p.1, H p) ∈ Φ.target := by
    have := Φ.map_source hp
    rwa [hΦ] at this
  refine ⟨fun q ↦ (Φ.symm q).2, ⟨L, Φ.target, Φ.open_target.mem_nhds hpt, ?_⟩, ?_, ?_⟩
  · have h := LipschitzWith.prod_snd.comp_lipschitzOnWith hL
    rwa [one_mul] at h
  · filter_upwards [Φ.open_target.mem_nhds hpt] with q hq
    have h : ((Φ.symm q).1, H (Φ.symm q)) = q := by
      have := Φ.right_inv hq
      rwa [hΦ] at this
    have h1 : (Φ.symm q).1 = q.1 := congrArg Prod.fst h
    rw [← h1]
    exact congrArg Prod.snd h
  · filter_upwards [Φ.open_source.mem_nhds hp] with q hq
    have h := Φ.left_inv hq
    rw [hΦ] at h
    exact congrArg Prod.snd h

/-- **The implicit function theorem for one equation**, the corollary to
[Clarke, Theorem 7.1.1][Clarke]: near `p` the solutions of `H q = H p` are the graph of a
Lipschitz function `ζ`. The local uniqueness and the estimate for the generalized Jacobian of `ζ`
are not in the book's statement. -/
theorem exists_implicitFunction_eq_of_bijective {H : X × Y → Z} {p : X × Y} {U : Set (X × Y)}
    {K : ℝ≥0} (hU : U ∈ 𝓝 p) (hH : LipschitzOnWith K H U)
    (hbij : ∀ A ∈ clarkeJacobian H p,
      Function.Bijective (A.comp (ContinuousLinearMap.inr ℝ X Y))) :
    ∃ ζ : X → Y, ζ p.1 = p.2 ∧ (∃ L : ℝ≥0, ∃ W ∈ 𝓝 p.1, LipschitzOnWith L ζ W) ∧
      (∀ᶠ y in 𝓝 p.1, H (y, ζ y) = H p) ∧ (∀ᶠ q in 𝓝 p, H q = H p ↔ q.2 = ζ q.1) ∧
      clarkeJacobian ζ p.1 ⊆ convexHull ℝ {B | ∃ A ∈ clarkeJacobian H p,
        A.comp ((ContinuousLinearMap.id ℝ X).prod B) = 0} := by
  obtain ⟨ζ, ⟨L, W, hW, hL⟩, h1, h2⟩ := exists_implicitFunction_of_bijective hU hH hbij
  have hc : ContinuousAt (fun y : X ↦ (y, H p)) p.1 := by fun_prop
  have hp : ζ (p.1, H p) = p.2 := h2.self_of_nhds
  have hL' : LipschitzOnWith L (fun y ↦ ζ (y, H p)) ((fun y ↦ (y, H p)) ⁻¹' W) := by
    have h := hL.comp (LipschitzWith.prodMk_right (H p)).lipschitzOnWith
      (s := (fun y : X ↦ (y, H p)) ⁻¹' W) fun y hy ↦ hy
    rwa [mul_one] at h
  have hW' := hc.preimage_mem_nhds hW
  have h1' : ∀ᶠ y in 𝓝 p.1, H (y, ζ (y, H p)) = H p := hc.eventually h1
  refine ⟨fun y ↦ ζ (y, H p), hp, ⟨L, _, hW', hL'⟩, h1', ?_, ?_⟩
  · filter_upwards [h2, continuousAt_fst.eventually h1'] with q hq hq1
    refine ⟨fun h ↦ by rw [← h, hq], fun h ↦ ?_⟩
    rw [← hq1, ← h]
  · have hp' : (p.1, ζ (p.1, H p)) = p := Prod.ext rfl hp
    have h := clarkeJacobian_subset_convexHull_implicit (c := H p) hW' hL'
      (V := U) (H := H) (hp'.symm ▸ hU) hH h1'
    rwa [hp'] at h

end Relations

/-! ### Examples -/

/-- **The convex hull in the definition of the Jacobian is essential for the inverse function
theorem**: for `t ↦ |t|` all limits of derivatives at `0`, and all derivatives at other points,
are bijective, but the function is not injective near `0`. The generalized Jacobian contains `0`
(`ConvexAnalysis.clarkeJacobian_abs`). -/
theorem forall_mem_jacobianLimits_abs_bijective_and_not_injOn :
    (∀ A ∈ jacobianLimits (fun t : ℝ ↦ |t|) 0 ∅, Function.Bijective A) ∧
      (∀ t : ℝ, t ≠ 0 → Function.Bijective (fderiv ℝ (fun t : ℝ ↦ |t|) t)) ∧
      ∀ V ∈ 𝓝 (0 : ℝ), ¬InjOn (fun t : ℝ ↦ |t|) V := by
  have h1 : Function.Bijective (ContinuousLinearMap.id ℝ ℝ) := Function.bijective_id
  have h2 : Function.Bijective (-ContinuousLinearMap.id ℝ ℝ) := (Equiv.neg ℝ).bijective
  refine ⟨?_, fun t ht ↦ ?_, fun V hV hinj ↦ ?_⟩
  · rw [jacobianLimits_abs]
    rintro A (rfl | rfl)
    exacts [h1, h2]
  · rcases ht.lt_or_gt with ht | ht
    · have h : HasFDerivAt (fun t : ℝ ↦ |t|) (-ContinuousLinearMap.id ℝ ℝ) t :=
        (hasFDerivAt_id t).neg.congr_of_eventuallyEq
          ((eventually_lt_nhds ht).mono fun s hs ↦ abs_of_neg hs)
      rwa [h.fderiv]
    · have h : HasFDerivAt (fun t : ℝ ↦ |t|) (ContinuousLinearMap.id ℝ ℝ) t :=
        (hasFDerivAt_id t).congr_of_eventuallyEq
          ((eventually_gt_nhds ht).mono fun s hs ↦ abs_of_pos hs)
      rwa [h.fderiv]
  · obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    have hd : ∀ s : ℝ, |s| < r → s ∈ V := fun s hs ↦ hrV (by simpa using hs)
    have h := hinj (hd (r / 2) (by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr))
      (hd (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr))
      (abs_neg _).symm
    linarith

/-- The map `(x, y) ↦ (|x| + y, 2 x + |y|)` of the plane, an example in
[Clarke, Section 7.1][Clarke]. -/
def absMixMap (p : ℝ × ℝ) : ℝ × ℝ := (|p.1| + p.2, 2 * p.1 + |p.2|)

/-- The map `(x, y) ↦ (|x|, |y|)` has the Lipschitz constant `1` for the maximum norm. -/
private theorem lipschitzWith_prodMap_abs :
    LipschitzWith 1 (Prod.map (fun t : ℝ ↦ |t|) (fun t : ℝ ↦ |t|)) := by
  have habs : LipschitzWith 1 fun t : ℝ ↦ |t| := lipschitzWith_one_norm
  have h := (habs.comp LipschitzWith.prod_fst).prodMk (habs.comp LipschitzWith.prod_snd)
  rw [mul_one, max_self] at h
  exact h

/-- The generalized Jacobian of `(x, y) ↦ (|x| + y, 2 x + |y|)` at `0` consists of the matrices
with the rows `(s, 1)` and `(2, t)`, where `|s| ≤ 1` and `|t| ≤ 1`. -/
theorem mem_clarkeJacobian_absMixMap_iff {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} :
    A ∈ clarkeJacobian absMixMap 0 ↔
      ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ ∀ x y, A (x, y) = (s * x + y, 2 * x + t * y) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have habs : LipschitzWith 1 fun t : ℝ ↦ |t| := lipschitzWith_one_norm
  have hF : absMixMap = Prod.map (fun t : ℝ ↦ |t|) (fun t : ℝ ↦ |t|) + ⇑L := by
    ext p
    · rfl
    · exact add_comm _ _
  have h := clarkeJacobian_add_eq_of_hasStrictFDerivAt (x := (0 : ℝ × ℝ)) univ_mem
    lipschitzWith_prodMap_abs.lipschitzOnWith L.hasStrictFDerivAt
  have h2 := clarkeJacobian_prodMap (x := (0 : ℝ)) (y := (0 : ℝ)) univ_mem habs.lipschitzOnWith
    univ_mem habs.lipschitzOnWith
  rw [← hF, Prod.zero_eq_mk, h2, clarkeJacobian_abs] at h
  rw [Prod.zero_eq_mk, h]
  constructor
  · rintro ⟨_, ⟨B, hB, C, hC, rfl⟩, rfl⟩
    refine ⟨B 1, C 1, hB, hC, fun x y ↦ ?_⟩
    have hBx : B x = B 1 * x := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have hCy : C y = C 1 * y := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    change (B x + y, C y + 2 * x) = _
    rw [hBx, hCy, add_comm (C 1 * y)]
  · rintro ⟨s, t, hs, ht, hA⟩
    refine ⟨_, ⟨s • ContinuousLinearMap.id ℝ ℝ, by simpa using hs, t • ContinuousLinearMap.id ℝ ℝ,
      by simpa using ht, rfl⟩, ?_⟩
    refine ContinuousLinearMap.ext fun p ↦ ?_
    obtain ⟨x, y⟩ := p
    rw [hA]
    change (s * x + y, t * y + 2 * x) = _
    rw [add_comm (t * y)]

/-- All matrices in the generalized Jacobian of `(x, y) ↦ (|x| + y, 2 x + |y|)` at `0` are
invertible: their determinants are `s t - 2` with `|s| ≤ 1` and `|t| ≤ 1`. -/
theorem bijective_of_mem_clarkeJacobian_absMixMap {A : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hA : A ∈ clarkeJacobian absMixMap 0) : Function.Bijective A := by
  obtain ⟨s, t, hs, ht, h⟩ := mem_clarkeJacobian_absMixMap_iff.1 hA
  have hinj : Function.Injective (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp ↦ ?_
    obtain ⟨x, y⟩ := p
    have hp' : A (x, y) = 0 := hp
    rw [h] at hp'
    have h1 : s * x + y = 0 := congrArg Prod.fst hp'
    have h2 : 2 * x + t * y = 0 := congrArg Prod.snd hp'
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have hst : t * s ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 ht2) (neg_le_iff_add_nonneg.1 hs1),
        mul_nonneg (neg_le_iff_add_nonneg.1 ht1) (sub_nonneg.2 hs2)]
    have hx : (2 - t * s) * x = 0 := by linear_combination h2 - t * h1
    have hx0 : x = 0 := (mul_eq_zero.1 hx).resolve_left (by linarith)
    rw [hx0, mul_zero, zero_add] at h1
    rw [hx0, h1, Prod.zero_eq_mk]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- The map `(x, y) ↦ (|x| + y, 2 x + |y|)` is Lipschitz. -/
theorem exists_lipschitzWith_absMixMap : ∃ K : ℝ≥0, LipschitzWith K absMixMap := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hF : absMixMap = fun p ↦ Prod.map (fun t : ℝ ↦ |t|) (fun t : ℝ ↦ |t|) p + L p := by
    ext p
    · rfl
    · exact add_comm _ _
  rw [hF]
  exact ⟨_, lipschitzWith_prodMap_abs.add L.lipschitzWith⟩

/-- The map `(x, y) ↦ (|x| + y, 2 x + |y|)` has a Lipschitz inverse near `0`, although it is not
differentiable there: the determinants `s t - 2` of the matrices in its generalized Jacobian do
not vanish. -/
theorem exists_openPartialHomeomorph_absMixMap :
    ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), 0 ∈ Φ.source ∧ ⇑Φ = absMixMap ∧
      ∃ L : ℝ≥0, LipschitzOnWith L Φ.symm Φ.target := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_absMixMap
  obtain ⟨Φ, h0, -, hΦ, hL⟩ := exists_openPartialHomeomorph_of_bijective (x := (0 : ℝ × ℝ))
    univ_mem hK.lipschitzOnWith fun _ hA ↦ bijective_of_mem_clarkeJacobian_absMixMap hA
  exact ⟨Φ, h0, hΦ, hL⟩

end ConvexAnalysis
