/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.PolyhedralDuality
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Seq
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Optimality conditions for smooth nonlinear programs

First- and second-order optimality conditions for the nonlinear program

  minimize `f x` subject to `c i x = 0` for `i ∈ E` and `c i x ≥ 0` for `i ∉ E`,

with finitely many constraints `c : ι → H → ℝ` on a real Hilbert space `H`, following
[NW, Chapter 12][NW]: the tangent cone of the feasible set lies in the linearized cone, and the two
agree under LICQ, under MFCQ and for affine active constraints; at a local minimizer where they
agree the KKT conditions hold (Farkas' lemma), with unique multipliers under LICQ and a bounded set
of multipliers under MFCQ. The second-order necessary conditions hold under LICQ, and the
second-order sufficient conditions give a strict local minimizer with quadratic growth. The
problems need not be convex; `ConvexAnalysis.KKT` and `ConvexAnalysis.PolyhedralDuality` treat the
convex case under Slater's condition.

## Main definitions

* `ConvexAnalysis.feasibleSet E c`: the feasible set `Ω` [NW, (12.2)][NW].
* `ConvexAnalysis.activeSet E c x`: the active set `A(x) = E ∪ {i ∉ E | c i x = 0}`
  [NW, Definition 12.1][NW].
* `ConvexAnalysis.linearizedCone E c x`: the linearized feasible directions `F(x)`
  [NW, Definition 12.3][NW].
* `ConvexAnalysis.LICQAt`, `ConvexAnalysis.MFCQAt`, `ConvexAnalysis.AbadieCQAt`,
  `ConvexAnalysis.LinearCQAt`: the constraint qualifications of LICQ [NW, Definition 12.4][NW],
  Mangasarian–Fromovitz [NW, Definition 12.6][NW], Abadie (`T_Ω(x) = F(x)`) and affine active
  constraints [NW, Lemma 12.7][NW].
* `ConvexAnalysis.nlpLagrangian f c λ`: the Lagrangian `f - ∑ i, λ i c i` [NW, (12.33)][NW].
* `ConvexAnalysis.IsKKTPoint E f c x λ`: the KKT conditions [NW, (12.34)][NW].
* `ConvexAnalysis.criticalCone E c x λ`: the critical cone `C(x, λ)` [NW, (12.53)][NW].

## Main statements

* `ConvexAnalysis.posTangentConeAt_subset_linearizedCone`: **`T_Ω(x) ⊆ F(x)`**
  [NW, Lemma 12.2 (i)][NW].
* `ConvexAnalysis.IsLocalMinOn.inner_gradient_nonneg`: `⟪∇f x, d⟫ ≥ 0` on the tangent cone at a
  local minimizer [NW, Theorem 12.3][NW].
* `ConvexAnalysis.exists_isKKTPoint_of_forall_linearizedCone`: KKT multipliers from Farkas' lemma
  [NW, Lemma 12.4][NW]; `ConvexAnalysis.IsLocalMinOn.exists_isKKTPoint_of_abadieCQAt`: **KKT
  under the Abadie condition**.
* `ConvexAnalysis.exists_hasDerivAt_eq_of_hasStrictFDerivAt`: **Lyusternik's theorem** in the
  form of a curve, from Mathlib's inverse function theorem.
* `ConvexAnalysis.MFCQAt.abadieCQAt`, `ConvexAnalysis.LICQAt.abadieCQAt`
  [NW, Lemma 12.2 (ii)][NW], `ConvexAnalysis.LinearCQAt.abadieCQAt` [NW, Lemma 12.7][NW]:
  **`T_Ω(x) = F(x)`** under MFCQ, LICQ and for affine active constraints;
  `ConvexAnalysis.LICQAt.mfcqAt`: LICQ implies MFCQ.
* `ConvexAnalysis.IsLocalMinOn.existsUnique_isKKTPoint_of_licqAt`: **KKT conditions under LICQ**
  with unique multipliers [NW, Theorem 12.1][NW], [NW, Exercise 12.17][NW];
  `ConvexAnalysis.IsLocalMinOn.exists_isKKTPoint_of_mfcqAt`,
  `ConvexAnalysis.IsLocalMinOn.exists_isKKTPoint_of_linearCQAt`: under MFCQ and for affine active
  constraints; `ConvexAnalysis.MFCQAt.isBounded_setOf_isKKTPoint`: the multipliers are bounded
  under MFCQ [Gauvin1977].
* `ConvexAnalysis.isLittleO_sub_sub_fderiv_fderiv`: Taylor's formula of order two with the
  remainder of Peano, for `φ` differentiable near `x` with `fderiv ℝ φ` differentiable at `x`.
* `ConvexAnalysis.IsLocalMinOn.fderiv_fderiv_nlpLagrangian_nonneg`: **second-order necessary
  conditions** under LICQ [NW, Theorem 12.5][NW].
* `ConvexAnalysis.IsKKTPoint.exists_forall_add_sq_le`, `ConvexAnalysis.IsKKTPoint.eventually_lt`:
  **second-order sufficient conditions**, quadratic growth and a strict local minimizer
  [NW, Theorem 12.6][NW].

## Implementation notes

* Signs follow [NW][NW]: inequality constraints are `c i x ≥ 0` and the Lagrangian is
  `f - ∑ i, λ i c i`, with `λ i ≥ 0` for `i ∉ E`. `ConvexAnalysis.KKT` writes convex constraints
  as `g i ≤ 0` with `f₀ + ∑ i, μ i g i`. The equality indices are a set `E : Set ι`; there is one
  family of constraints, as in [NW][NW].
* The tangent cone `T_Ω(x)` of [NW, Definition 12.2][NW] (limits of `(z k - x) / t k` for feasible
  `z k → x` and `t k ↓ 0`) is Mathlib's `posTangentConeAt Ω x` (limits of `c k • (z k - x)` with
  `c k ≥ 0`) at points `x ∈ Ω`: both contain `0`, and for `d ≠ 0` the scalars `c k` tend to `∞`, so
  `t k = (c k)⁻¹`. First-order necessity on the tangent cone is Mathlib's
  `IsLocalMinOn.hasFDerivWithinAt_nonneg`.
* Smoothness is asked only where it is used. The first-order theorems ask `f` to be
  differentiable at `x`, the active constraints to be strictly differentiable at `x`
  (`HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x`, implied by `C¹` near `x`) and the inactive ones
  to be continuous at `x`; KKT under the Abadie condition needs no differentiability of the
  constraints. The second-order theorems ask `f` and the `c i` to be twice differentiable at `x`:
  differentiable near `x`, with `fderiv` differentiable at `x`; [NW][NW] assume `C²` throughout.
  The Hessian of the Lagrangian is Mathlib's `fderiv ℝ (fderiv ℝ L) x`, so `⟪w, ∇²ₓₓL w⟫` is
  `fderiv ℝ (fderiv ℝ L) x w w`.
* All results hold in any real Hilbert space, except the second-order sufficient conditions, which
  need the compactness of the unit sphere (`ProperSpace H`).
* **LICQ ⇒ `T = F`.** [NW][NW] apply the implicit function theorem to the active constraints with a
  basis of the null space of their Jacobian; optlib's proof of the same lemma takes about 900
  lines. Here Lyusternik's theorem is proved once
  (`ConvexAnalysis.exists_hasDerivAt_eq_of_hasStrictFDerivAt`): for `G` strictly differentiable at
  `x` with a surjective derivative onto a finite-dimensional space, every `d` is the velocity of a
  curve `γ` through `x` with `G (γ t) = G x + t G' d`. It follows from Mathlib's inverse function
  theorem for `y ↦ (G y, P y)`, with `P` a projection onto `ker G'`. Under MFCQ the curve for the
  equality constraints gives every direction of `F(x)` with strict inequalities for the active
  inequality constraints, and the closedness of the tangent cone gives the rest; LICQ implies MFCQ.
  The second-order necessary conditions use the curve for all active constraints, as in
  [NW, Theorem 12.5][NW].
* The second-order sufficient conditions are proved with a cluster point of the directions
  `(y - x) / ‖y - x‖` along the filter of feasible `y` that violate the growth estimate, instead of
  a subsequence.
* optlib's `Optlib/Optimality/Constrained_Problem.lean` (active set, linearized cone, LICQ,
  `T ⊆ F`, `T = F` under LICQ and for linear constraints, KKT under LICQ and for linear
  constraints, on `EuclideanSpace ℝ (Fin n)` with `C¹` data) is covered; no proof was adapted
  from it.
* Mathlib has the Lagrange multiplier rule for equality constraints
  (`IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt`, whose module lists the KKT theorem as a
  TODO), Fermat's rule on the positive tangent cone, the implicit and inverse function theorems, and
  Taylor's formula in dimension one (`taylor_isLittleO`), but no KKT conditions, constraint
  qualifications or second-order conditions for constrained problems. The open Mathlib PR #45891
  proposes `HasDerivWithinAt.mem_posTangentConeAt` for curves that stay in the set for all
  `t > 0`; `ConvexAnalysis.HasDerivWithinAt.mem_posTangentConeAt` is the local form. No open PR
  covers the rest (searched for KKT, Karush, LICQ, Mangasarian, constraint qualification, tangent
  cone, Lagrange multiplier, Lyusternik, critical cone, second order optimality, Taylor second
  order).

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Chapter 12.
* [J. Gauvin, *A necessary and sufficient regularity condition to have bounded multipliers in
  nonconvex programming*][Gauvin1977], Math. Programming 12 (1977), 136–138.

## Tags

nonlinear programming, KKT conditions, Karush–Kuhn–Tucker, constraint qualification, LICQ, MFCQ,
Abadie condition, tangent cone, linearized cone, Lyusternik's theorem, critical cone,
second-order conditions
-/

@[expose] public section

open Set Filter Topology Asymptotics
open scoped InnerProductSpace NNReal

namespace ConvexAnalysis

section Curves

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Lyusternik's theorem**, in the form of a curve: if `G : E → F` is strictly differentiable at
`x` with a surjective derivative `G'` and `F` is finite-dimensional, then every `d : E` is the
velocity at `0` of a curve `γ` through `x` along which `G` is affine, `G (γ t) = G x + t • G' d`
for `t` near `0`. -/
theorem exists_hasDerivAt_eq_of_hasStrictFDerivAt [CompleteSpace E] [FiniteDimensional ℝ F]
    {G : E → F} {G' : E →L[ℝ] F} {x : E} (hG : HasStrictFDerivAt G G' x) (hG' : G'.range = ⊤)
    (d : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ d 0 ∧ ∀ᶠ t in 𝓝 0, G (γ t) = G x + t • G' d := by
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨P, hP⟩ := G'.ker_closedComplemented_of_finiteDimensional_range
  set e := G'.equivProdOfSurjectiveOfIsCompl P hG' (LinearMap.range_eq_of_proj hP)
    (LinearMap.isCompl_of_proj hP)
  set Φ : E → F × G'.ker := fun z ↦ (G z, P z)
  have hΦ : HasStrictFDerivAt Φ (e : E →L[ℝ] F × G'.ker) x := hG.prodMk P.hasStrictFDerivAt
  set ψ := hΦ.localInverse Φ e x
  set ℓ : ℝ → F × G'.ker := fun t ↦ Φ x + t • e d
  have hℓ : HasDerivAt ℓ (e d) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const (e d)).const_add (Φ x) using 1
    · rfl
    · simp
  have hℓ0 : ℓ 0 = Φ x := by simp [ℓ]
  refine ⟨ψ ∘ ℓ, ?_, ?_, ?_⟩
  · simp [hℓ0, ψ]
  · have hψ := hΦ.to_localInverse.hasFDerivAt
    rw [← hℓ0] at hψ
    simpa using hψ.comp_hasDerivAt (0 : ℝ) hℓ
  · have hcont : Tendsto ℓ (𝓝 0) (𝓝 (Φ x)) := by
      rw [← hℓ0]
      exact hℓ.continuousAt.tendsto
    filter_upwards [hcont.eventually hΦ.eventually_right_inverse] with t ht
    have := congrArg Prod.fst ht
    simpa [ℓ, Φ, e] using this

/-- A curve `γ` with `γ 0 = x` that stays in `s` for small `t > 0` has its velocity
`γ' 0 = y` in the positive tangent cone of `s` at `x`. Open Mathlib PR #45891 proposes the case
where `γ` is continuous on `[0, ∞)` and `γ t ∈ s` for all `t > 0`. -/
theorem HasDerivWithinAt.mem_posTangentConeAt {γ : ℝ → E} {x y : E} {s : Set E}
    (hγ : HasDerivWithinAt γ y (Ici 0) 0) (h0 : γ 0 = x) (hs : ∀ᶠ t in 𝓝[>] 0, γ t ∈ s) :
    y ∈ posTangentConeAt s x := by
  have hγ' : HasDerivWithinAt γ y (Ioi 0) 0 := hγ.mono Ioi_subset_Ici_self
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t ↦ t⁻¹.toNNReal) (fun t ↦ γ t - x)
    ?_ ?_ ?_
  · have := hγ'.continuousWithinAt.tendsto
    rw [h0] at this
    simpa using this.sub_const x
  · filter_upwards [hs] with t ht
    simpa using ht
  · rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hγ
    refine hγ.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 ht.le)]
    simp [slope, h0]

/-- The positive tangent cone is closed. -/
theorem isClosed_posTangentConeAt (s : Set E) (x : E) : IsClosed (posTangentConeAt s x) := by
  unfold posTangentConeAt
  rw [tangentConeAt_eq_biInter_closure]
  exact isClosed_biInter fun _ _ ↦ isClosed_closure

/-- A real function with `g 0 = 0` and a positive derivative at `0` is positive for small `t > 0`.
-/
theorem HasDerivAt.eventually_pos {g : ℝ → ℝ} {a : ℝ} (hg : HasDerivAt g a 0) (h0 : g 0 = 0)
    (ha : 0 < a) : ∀ᶠ t in 𝓝[>] 0, 0 < g t := by
  have := (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsGT_le_nhdsNE 0)
  filter_upwards [this.eventually (lt_mem_nhds ha), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field, h0, sub_zero, sub_zero] at ht
  exact (div_pos_iff_of_pos_right ht0).1 ht

end Curves

section Taylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Taylor's formula of order two with the remainder of Peano**: if `φ` is differentiable near
`x` and `fderiv ℝ φ` is differentiable at `x`, then
`φ (x + h) = φ x + φ' x h + φ'' x h h / 2 + o(‖h‖²)`. The second derivative is symmetric by
Mathlib's `second_derivative_symmetric_of_eventually`, and the remainder is bounded by the mean
value theorem. -/
theorem isLittleO_sub_sub_fderiv_fderiv {φ : E → F} {x : E}
    (hφ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y) (hφ' : DifferentiableAt ℝ (fderiv ℝ φ) x) :
    (fun h ↦ φ (x + h) - φ x - fderiv ℝ φ x h - (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ φ) x h h)
      =o[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
  set B := fderiv ℝ (fderiv ℝ φ) x
  have hsymm : ∀ v w, B v w = B w v :=
    second_derivative_symmetric_of_eventually (hφ.mono fun y hy ↦ hy.hasFDerivAt) hφ'.hasFDerivAt
  set g : E → F := fun h ↦ φ (x + h) - φ x - fderiv ℝ φ x h - (2 : ℝ)⁻¹ • B h h
  set g' : E → E →L[ℝ] F := fun h ↦ fderiv ℝ φ (x + h) - fderiv ℝ φ x - B h
  have hg : ∀ h, DifferentiableAt ℝ φ (x + h) → HasFDerivAt g (g' h) h := by
    intro h hh
    have h1 : HasFDerivAt (fun h ↦ φ (x + h)) (fderiv ℝ φ (x + h)) h := by
      have := hh.hasFDerivAt.comp h ((hasFDerivAt_id h).const_add x)
      simpa [Function.comp_def] using this
    have h2 := B.hasFDerivAt_of_bilinear (hasFDerivAt_id h) (hasFDerivAt_id h)
    have := ((h1.sub_const (φ x)).sub (fderiv ℝ φ x).hasFDerivAt).sub (h2.const_smul (2 : ℝ)⁻¹)
    convert this using 1
    · rfl
    ext v
    simp only [g']
    simp [hsymm v h, ← add_smul]
    norm_num
  have ho := hφ'.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at ho
  rw [isLittleO_iff] at ho ⊢
  intro ε hε
  have hev : ∀ᶠ h in 𝓝 (0 : E), DifferentiableAt ℝ φ (x + h) ∧ ‖g' h‖ ≤ ε * ‖h‖ := by
    have : Tendsto (fun h : E ↦ x + h) (𝓝 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0 : E)))
    exact (this.eventually hφ).and (ho hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  have hsub : Metric.closedBall (0 : E) ‖h‖ ⊆ Metric.ball 0 δ :=
    Metric.closedBall_subset_ball (by simpa using hh)
  have hmvt := (convex_closedBall (0 : E) ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := g) (f' := g') (C := ε * ‖h‖)
    (fun k hk ↦ (hg k (hball k (hsub hk)).1).hasFDerivWithinAt)
    (fun k hk ↦ (hball k (hsub hk)).2.trans
      (mul_le_mul_of_nonneg_left (show ‖k‖ ≤ ‖h‖ by simpa using hk) hε.le))
    (x := 0) (y := h) (Metric.mem_closedBall_self (norm_nonneg h)) (by simp)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hmvt
  calc ‖g h‖ ≤ ε * ‖h‖ * ‖h‖ := hmvt
    _ = ε * ‖‖h‖ ^ 2‖ := by rw [norm_pow, norm_norm]; ring

/-- Taylor's formula of order two along a filter: if `h a → 0` and `h a / s a → w` with
`s a ≠ 0`, then `(φ (x + h a) - φ x - φ' x (h a)) / (s a)² → φ'' x w w / 2`. -/
theorem tendsto_div_sq_of_differentiableAt_fderiv {φ : E → ℝ} {x : E}
    (hφ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y) (hφ' : DifferentiableAt ℝ (fderiv ℝ φ) x)
    {α : Type*} {l : Filter α} {h : α → E} {s : α → ℝ} {w : E} (hh : Tendsto h l (𝓝 0))
    (hs : ∀ᶠ a in l, s a ≠ 0) (hw : Tendsto (fun a ↦ (s a)⁻¹ • h a) l (𝓝 w)) :
    Tendsto (fun a ↦ (φ (x + h a) - φ x - fderiv ℝ φ x (h a)) / s a ^ 2) l
      (𝓝 (fderiv ℝ (fderiv ℝ φ) x w w / 2)) := by
  set B := fderiv ℝ (fderiv ℝ φ) x
  have hR := (isLittleO_sub_sub_fderiv_fderiv hφ hφ').comp_tendsto hh
  have hbd : (fun a ↦ ‖h a‖ ^ 2) =O[l] fun a ↦ s a ^ 2 := by
    have hb : ∀ᶠ a in l, ‖(s a)⁻¹ • h a‖ ≤ ‖w‖ + 1 :=
      (hw.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
    refine IsBigO.of_bound ((‖w‖ + 1) ^ 2) ?_
    filter_upwards [hb, hs] with a ha hsa
    have hn : ‖h a‖ = |s a| * ‖(s a)⁻¹ • h a‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul, smul_smul, mul_inv_cancel₀ hsa, one_smul]
    rw [hn]
    simp only [norm_pow, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), mul_comm]
    gcongr
  have hR' := (hR.trans_isBigO hbd).tendsto_div_nhds_zero
  have hBc : Continuous fun v ↦ B v v := B.continuous.clm_apply continuous_id
  have hq := ((hBc.tendsto w).comp hw).div_const 2
  have := hR'.add hq
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [hs] with a hsa
  simp only [Function.comp_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, B]
  field_simp
  ring

end Taylor

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Linearly independent vectors `v k` have prescribed inner products: for every `t` some `y` has
`⟪v k, y⟫ = t k` for all `k`. -/
theorem exists_inner_eq_of_linearIndependent {κ : Type*} [Finite κ] {v : κ → H}
    (hv : LinearIndependent ℝ v) (t : κ → ℝ) : ∃ y, ∀ k, ⟪v k, y⟫_ℝ = t k := by
  classical
  have := Fintype.ofFinite κ
  set L : H →ₗ[ℝ] κ → ℝ := LinearMap.pi fun k ↦ innerₗ H (v k)
  suffices hL : LinearMap.range L = ⊤ by
    obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 hL t
    exact ⟨y, fun k ↦ congrFun hy k⟩
  by_contra hne
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set μ : κ → ℝ := fun k ↦ φ fun j ↦ if k = j then 1 else 0
  have hφμ : ∀ z : κ → ℝ, φ z = ∑ k, μ k * z k := fun z ↦ by
    rw [LinearMap.pi_apply_eq_sum_univ φ z]
    simp [μ, smul_eq_mul, mul_comm]
  have hsum : ∑ k, μ k • v k = 0 := by
    have h0 : ∀ y, ⟪∑ k, μ k • v k, y⟫_ℝ = 0 := fun y ↦ by
      have := hφ (LinearMap.mem_range_self L y)
      rw [LinearMap.mem_ker, hφμ] at this
      simpa [sum_inner, real_inner_smul_left, L] using this
    exact inner_self_eq_zero.1 (h0 _)
  have hμ := Fintype.linearIndependent_iff.1 hv μ hsum
  refine hφ0 (LinearMap.ext fun z ↦ ?_)
  simp [hφμ, hμ]

end Inner

section Definitions

variable {H : Type*} {ι : Type*}

/-- The **feasible set** `Ω = {x | c i x = 0 for i ∈ E, c i x ≥ 0 for i ∉ E}` of the nonlinear
program with equality constraints indexed by `E` and inequality constraints `c i ≥ 0` for the other
indices [NW, (12.2)][NW]. -/
def feasibleSet (E : Set ι) (c : ι → H → ℝ) : Set H :=
  {x | (∀ i ∈ E, c i x = 0) ∧ ∀ i ∉ E, 0 ≤ c i x}

/-- The **active set** `A(x) = E ∪ {i ∉ E | c i x = 0}` [NW, Definition 12.1][NW]. -/
def activeSet (E : Set ι) (c : ι → H → ℝ) (x : H) : Set ι :=
  {i | i ∈ E ∨ c i x = 0}

/-- At a feasible point the active constraints are those with `c i x = 0`. -/
theorem mem_activeSet_iff_of_mem_feasibleSet {E : Set ι} {c : ι → H → ℝ} {x : H}
    (hx : x ∈ feasibleSet E c) {i : ι} : i ∈ activeSet E c x ↔ c i x = 0 :=
  ⟨fun h ↦ h.elim (hx.1 i) id, Or.inr⟩

/-- **Affine active constraints** at `x` (the linear constraint qualification of
[NW, Lemma 12.7][NW]): every active constraint is `c i y = ⟪a, y⟫ + b`. -/
def LinearCQAt [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : Set ι) (c : ι → H → ℝ)
    (x : H) : Prop :=
  ∀ i ∈ activeSet E c x, ∃ (a : H) (b : ℝ), ∀ y, c i y = ⟪a, y⟫_ℝ + b

/-- The **Lagrangian** `L(x, λ) = f x - ∑ i, λ i c i x` of the nonlinear program
[NW, (12.33)][NW]. -/
noncomputable def nlpLagrangian [Fintype ι] (f : H → ℝ) (c : ι → H → ℝ) (lam : ι → ℝ) (x : H) :
    ℝ :=
  f x - ∑ i, lam i * c i x

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The **linearized cone** (the set of linearized feasible directions)
`F(x) = {d | ⟪∇c i x, d⟫ = 0 for i ∈ E, ⟪∇c i x, d⟫ ≥ 0 for active i ∉ E}`
[NW, Definition 12.3][NW]. -/
def linearizedCone (E : Set ι) (c : ι → H → ℝ) (x : H) : Set H :=
  {d | (∀ i ∈ E, ⟪gradient (c i) x, d⟫_ℝ = 0) ∧
    ∀ i ∉ E, c i x = 0 → 0 ≤ ⟪gradient (c i) x, d⟫_ℝ}

/-- The **linear independence constraint qualification** (LICQ): the gradients of the active
constraints are linearly independent [NW, Definition 12.4][NW]. -/
def LICQAt (E : Set ι) (c : ι → H → ℝ) (x : H) : Prop :=
  LinearIndependent ℝ fun i : activeSet E c x ↦ gradient (c i) x

/-- The **Mangasarian–Fromovitz constraint qualification** (MFCQ): the gradients of the equality
constraints are linearly independent, and some `w` has `⟪∇c i x, w⟫ = 0` for `i ∈ E` and
`⟪∇c i x, w⟫ > 0` for the active `i ∉ E` [NW, Definition 12.6][NW]. -/
def MFCQAt (E : Set ι) (c : ι → H → ℝ) (x : H) : Prop :=
  (LinearIndependent ℝ fun i : E ↦ gradient (c i) x) ∧
    ∃ w, (∀ i ∈ E, ⟪gradient (c i) x, w⟫_ℝ = 0) ∧ ∀ i ∉ E, c i x = 0 → 0 < ⟪gradient (c i) x, w⟫_ℝ

/-- The **Abadie constraint qualification**: the tangent cone of the feasible set equals the
linearized cone, `T_Ω(x) = F(x)`. -/
def AbadieCQAt (E : Set ι) (c : ι → H → ℝ) (x : H) : Prop :=
  posTangentConeAt (feasibleSet E c) x = linearizedCone E c x

/-- `(x, λ)` satisfies the **Karush–Kuhn–Tucker conditions** [NW, (12.34)][NW]: `x` is feasible,
`∇f x = ∑ i, λ i ∇c i x` (that is, `∇ₓL(x, λ) = 0`), `λ i ≥ 0` for `i ∉ E`, and
`λ i c i x = 0` for all `i`. -/
structure IsKKTPoint [Fintype ι] (E : Set ι) (f : H → ℝ) (c : ι → H → ℝ) (x : H) (lam : ι → ℝ) :
    Prop where
  /-- `x` is feasible. -/
  mem_feasibleSet : x ∈ feasibleSet E c
  /-- Stationarity of the Lagrangian. -/
  gradient_eq : gradient f x = ∑ i, lam i • gradient (c i) x
  /-- The multipliers of the inequality constraints are nonnegative. -/
  nonneg : ∀ i ∉ E, 0 ≤ lam i
  /-- Complementary slackness. -/
  complementary : ∀ i, lam i * c i x = 0

/-- The **critical cone** `C(x, λ) = {w ∈ F(x) | ⟪∇c i x, w⟫ = 0 for active i ∉ E with λ i > 0}`
[NW, (12.53)][NW]. -/
def criticalCone (E : Set ι) (c : ι → H → ℝ) (x : H) (lam : ι → ℝ) : Set H :=
  {w | w ∈ linearizedCone E c x ∧ ∀ i ∉ E, c i x = 0 → 0 < lam i → ⟪gradient (c i) x, w⟫_ℝ = 0}

end Definitions

section FirstOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  {E : Set ι} {c : ι → H → ℝ} {f : H → ℝ} {x : H}

/-- The linearized cone is closed. -/
theorem isClosed_linearizedCone : IsClosed (linearizedCone E c x) := by
  simp only [linearizedCone, ofPred_and, ofPred_forall]
  exact .inter (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop)
    (by fun_prop)) (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (by fun_prop) (by fun_prop))

/-- The critical cone is closed. -/
theorem isClosed_criticalCone {lam : ι → ℝ} : IsClosed (criticalCone E c x lam) := by
  have : criticalCone E c x lam = linearizedCone E c x ∩
      ⋂ i ∉ E, ⋂ (_ : c i x = 0), ⋂ (_ : 0 < lam i), {w | ⟪gradient (c i) x, w⟫_ℝ = 0} := by
    ext w
    simp [criticalCone]
  rw [this]
  exact isClosed_linearizedCone.inter (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop))

/-- **Tangent cone ⊆ linearized cone** [NW, Lemma 12.2 (i)][NW]: at a feasible point where the
active constraints are differentiable, every tangent direction of the feasible set is a linearized
feasible direction. NW assume continuously differentiable constraints. -/
theorem posTangentConeAt_subset_linearizedCone (hx : x ∈ feasibleSet E c)
    (hc : ∀ i ∈ activeSet E c x, DifferentiableAt ℝ (c i) x) :
    posTangentConeAt (feasibleSet E c) x ⊆ linearizedCone E c x := by
  intro d hd
  refine ⟨fun i hi ↦ ?_, fun i hi hci ↦ ?_⟩
  · have hdiff := (hc i (Or.inl hi)).hasFDerivAt.hasFDerivWithinAt (s := feasibleSet E c)
    have hmin : IsLocalMinOn (c i) (feasibleSet E c) x :=
      (isMinOn_iff.2 fun y hy ↦ by rw [hx.1 i hi, hy.1 i hi]).isLocalMinOn
    have hmax : IsLocalMaxOn (c i) (feasibleSet E c) x :=
      (isMaxOn_iff.2 fun y hy ↦ by rw [hx.1 i hi, hy.1 i hi]).isLocalMaxOn
    rw [inner_gradient_left]
    exact le_antisymm (hmax.hasFDerivWithinAt_nonpos hdiff hd)
      (hmin.hasFDerivWithinAt_nonneg hdiff hd)
  · have hdiff := (hc i (Or.inr hci)).hasFDerivAt.hasFDerivWithinAt (s := feasibleSet E c)
    have hmin : IsLocalMinOn (c i) (feasibleSet E c) x :=
      (isMinOn_iff.2 fun y hy ↦ by rw [hci]; exact hy.2 i hi).isLocalMinOn
    rw [inner_gradient_left]
    exact hmin.hasFDerivWithinAt_nonneg hdiff hd

/-- **First-order necessary condition on the tangent cone** [NW, Theorem 12.3][NW]: at a local
minimizer `x` of `f` on any set `s`, `⟪∇f x, d⟫ ≥ 0` for every tangent direction `d` of `s` at `x`.
This is Mathlib's `IsLocalMinOn.hasFDerivWithinAt_nonneg` with the gradient. -/
theorem IsLocalMinOn.inner_gradient_nonneg {s : Set H} {d : H} (h : IsLocalMinOn f s x)
    (hf : DifferentiableAt ℝ f x) (hd : d ∈ posTangentConeAt s x) : 0 ≤ ⟪gradient f x, d⟫_ℝ := by
  rw [inner_gradient_left]
  exact h.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt hd

variable [Fintype ι]

/-- **KKT multipliers from Farkas' lemma** [NW, Lemma 12.4][NW] and the last step of the proof of
[NW, Theorem 12.1][NW]: if `⟪∇f x, d⟫ ≥ 0` for every `d` in the linearized cone at a feasible `x`,
then `x` is a KKT point. No differentiability is needed. -/
theorem exists_isKKTPoint_of_forall_linearizedCone (hx : x ∈ feasibleSet E c)
    (h : ∀ d ∈ linearizedCone E c x, 0 ≤ ⟪gradient f x, d⟫_ℝ) :
    ∃ lam, IsKKTPoint E f c x lam := by
  classical
  -- the linearized cone as a polyhedral cone `{d | ∀ k, ⟪a k, d⟫ ≤ 0}`
  set a : ι ⊕ ι → H := Sum.elim
    (fun i ↦ if i ∈ E then gradient (c i) x else if c i x = 0 then -gradient (c i) x else 0)
    (fun i ↦ if i ∈ E then -gradient (c i) x else 0)
  have hF : ∀ d, (∀ k, ⟪a k, d⟫_ℝ ≤ (0 : ι ⊕ ι → ℝ) k) → d ∈ linearizedCone E c x := by
    intro d hd
    refine ⟨fun i hi ↦ le_antisymm ?_ ?_, fun i hi hci ↦ ?_⟩
    · simpa [a, hi] using hd (.inl i)
    · simpa [a, hi] using hd (.inr i)
    · simpa [a, hi, hci] using hd (.inl i)
  obtain ⟨lam, hlam, hsum, -⟩ := exists_nonneg_sum_smul_eq_of_forall_inner_le a 0 ⟨0, by simp⟩
    (c := -gradient f x) (δ := 0) fun d hd ↦ by
      rw [inner_neg_left, neg_nonpos]
      exact h d (hF d hd)
  set μ : ι → ℝ := fun i ↦
    if i ∈ E then lam (.inr i) - lam (.inl i) else if c i x = 0 then lam (.inl i) else 0
  refine ⟨μ, hx, ?_, fun i hi ↦ ?_, fun i ↦ ?_⟩
  · rw [← neg_neg (gradient f x), ← hsum, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ E
    · simp only [a, μ, hi, ite_true, Sum.elim_inl, Sum.elim_inr, smul_neg, sub_smul]
      abel
    · by_cases hci : c i x = 0 <;> simp [a, μ, hi, hci]
  · by_cases hci : c i x = 0 <;> simp [μ, hi, hci, hlam]
  · by_cases hi : i ∈ E
    · simp [hx.1 i hi]
    · by_cases hci : c i x = 0 <;> simp [μ, hi, hci]

/-- **KKT conditions under the Abadie constraint qualification**: a local minimizer `x` of `f` on
the feasible set, with `f` differentiable at `x` and `T_Ω(x) = F(x)`, is a KKT point. This is the
argument of [NW, Section 12.4][NW] (Theorem 12.3 and Farkas' lemma). No differentiability of the
constraints is needed. -/
theorem IsLocalMinOn.exists_isKKTPoint_of_abadieCQAt (h : IsLocalMinOn f (feasibleSet E c) x)
    (hx : x ∈ feasibleSet E c) (hf : DifferentiableAt ℝ f x) (hA : AbadieCQAt E c x) :
    ∃ lam, IsKKTPoint E f c x lam :=
  exists_isKKTPoint_of_forall_linearizedCone hx fun _ hd ↦
    IsLocalMinOn.inner_gradient_nonneg h hf (hA.symm ▸ hd)

/-- Under the **Mangasarian–Fromovitz condition** every linearized feasible direction is tangent,
`F(x) ⊆ T_Ω(x)`, for constraints that are strictly differentiable at `x` if active and continuous
at `x` if inactive. -/
theorem MFCQAt.linearizedCone_subset_posTangentConeAt (hM : MFCQAt E c x)
    (hx : x ∈ feasibleSet E c)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) :
    linearizedCone E c x ⊆ posTangentConeAt (feasibleSet E c) x := by
  classical
  obtain ⟨hli, w, hwE, hwI⟩ := hM
  -- directions with strict inequalities for the active inequality constraints are tangent
  have key : ∀ d, (∀ i ∈ E, ⟪gradient (c i) x, d⟫_ℝ = 0) →
      (∀ i ∉ E, c i x = 0 → 0 < ⟪gradient (c i) x, d⟫_ℝ) →
      d ∈ posTangentConeAt (feasibleSet E c) x := by
    intro d hdE hdI
    set G : H → E → ℝ := fun y i ↦ c i y
    set G' : H →L[ℝ] E → ℝ := ContinuousLinearMap.pi fun i : E ↦ fderiv ℝ (c i) x
    have hG : HasStrictFDerivAt G G' x := hasStrictFDerivAt_pi.2 fun i ↦ hc i (Or.inl i.2)
    have hG' : G'.range = ⊤ := by
      refine LinearMap.range_eq_top.2 fun t ↦ ?_
      obtain ⟨y, hy⟩ := exists_inner_eq_of_linearIndependent hli t
      exact ⟨y, funext fun i ↦ by simp [G', ← inner_gradient_left, hy]⟩
    obtain ⟨γ, hγ0, hγ, hγG⟩ := exists_hasDerivAt_eq_of_hasStrictFDerivAt hG hG' d
    refine HasDerivWithinAt.mem_posTangentConeAt hγ.hasDerivWithinAt hγ0 ?_
    have hE : ∀ᶠ t in 𝓝[>] 0, ∀ i ∈ E, c i (γ t) = 0 := by
      filter_upwards [nhdsWithin_le_nhds hγG] with t ht i hi
      have := congrFun ht ⟨i, hi⟩
      simpa [G, G', hx.1 i hi, ← inner_gradient_left, hdE i hi] using this
    have hI : ∀ i, ∀ᶠ t in 𝓝[>] 0, i ∉ E → 0 ≤ c i (γ t) := by
      intro i
      by_cases hi : i ∈ E
      · exact .of_forall fun _ h ↦ absurd hi h
      by_cases hci : c i x = 0
      · have hd : HasDerivAt (fun t ↦ c i (γ t)) ⟪gradient (c i) x, d⟫_ℝ 0 := by
          have h1 : HasFDerivAt (c i) (fderiv ℝ (c i) x) (γ 0) :=
            hγ0 ▸ (hc i (Or.inr hci)).hasFDerivAt
          rw [inner_gradient_left]
          exact h1.comp_hasDerivAt 0 hγ
        exact (HasDerivAt.eventually_pos hd (by simp [hγ0, hci]) (hdI i hi hci)).mono
          fun _ h _ ↦ h.le
      · have hpos : 0 < c i x := lt_of_le_of_ne (hx.2 i hi) (Ne.symm hci)
        have hca : ContinuousAt (fun t ↦ c i (γ t)) 0 := by
          have h1 : ContinuousAt (c i) (γ 0) := hγ0 ▸ hcont i fun h ↦ h.elim hi hci
          exact h1.comp hγ.continuousAt
        refine nhdsWithin_le_nhds ((hca.eventually (lt_mem_nhds ?_)).mono fun _ h _ ↦ h.le)
        simpa [hγ0] using hpos
    filter_upwards [hE, eventually_all.2 hI] with t htE htI
    exact ⟨htE, htI⟩
  intro d hd
  have hmem : ∀ ε > (0 : ℝ), d + ε • w ∈ posTangentConeAt (feasibleSet E c) x := by
    intro ε hε
    refine key _ (fun i hi ↦ ?_) fun i hi hci ↦ ?_
    · simp [inner_add_right, inner_smul_right, hd.1 i hi, hwE i hi]
    · rw [inner_add_right, inner_smul_right]
      exact add_pos_of_nonneg_of_pos (hd.2 i hi hci) (mul_pos hε (hwI i hi hci))
  have ht : Tendsto (fun ε : ℝ ↦ d + ε • w) (𝓝[>] 0) (𝓝 d) := by
    have : Tendsto (fun ε : ℝ ↦ d + ε • w) (𝓝 0) (𝓝 (d + (0 : ℝ) • w)) :=
      tendsto_const_nhds.add (tendsto_id.smul_const w)
    simpa using this.mono_left nhdsWithin_le_nhds
  exact (isClosed_posTangentConeAt _ _).mem_of_tendsto ht (eventually_nhdsWithin_of_forall hmem)

/-- The **Mangasarian–Fromovitz condition implies the Abadie condition** `T_Ω(x) = F(x)`, for
constraints that are strictly differentiable at `x` if active and continuous at `x` if inactive.
-/
theorem MFCQAt.abadieCQAt (hM : MFCQAt E c x) (hx : x ∈ feasibleSet E c)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) : AbadieCQAt E c x :=
  Subset.antisymm
    (posTangentConeAt_subset_linearizedCone hx fun i hi ↦ (hc i hi).differentiableAt)
    (hM.linearizedCone_subset_posTangentConeAt hx hc hcont)

/-- **LICQ implies MFCQ** [NW, Section 12.6][NW]: at a feasible point, take `w` with
`⟪∇c i x, w⟫ = 0` for `i ∈ E` and `= 1` for the active `i ∉ E`. -/
theorem LICQAt.mfcqAt (hL : LICQAt E c x) : MFCQAt E c x := by
  classical
  have hsub : E ⊆ activeSet E c x := fun i hi ↦ Or.inl hi
  refine ⟨hL.comp (inclusion hsub) (inclusion_injective hsub), ?_⟩
  obtain ⟨w, hw⟩ := exists_inner_eq_of_linearIndependent hL fun i ↦ if (i : ι) ∈ E then 0 else 1
  exact ⟨w, fun i hi ↦ by simpa [hi] using hw ⟨i, Or.inl hi⟩,
    fun i hi hci ↦ by
      have h := hw ⟨i, Or.inr hci⟩
      dsimp only at h
      simp only [hi, ↓reduceIte] at h
      rw [h]
      exact one_pos⟩

/-- **LICQ implies the Abadie condition**, `T_Ω(x) = F(x)` [NW, Lemma 12.2 (ii)][NW], for
constraints that are strictly differentiable at `x` if active and continuous at `x` if inactive
(NW assume continuously differentiable constraints). The proof goes through MFCQ and Lyusternik's
theorem `ConvexAnalysis.exists_hasDerivAt_eq_of_hasStrictFDerivAt` (NW use the implicit function
theorem directly). -/
theorem LICQAt.abadieCQAt (hL : LICQAt E c x) (hx : x ∈ feasibleSet E c)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) : AbadieCQAt E c x :=
  hL.mfcqAt.abadieCQAt hx hc hcont

/-- **Affine active constraints imply the Abadie condition**, `T_Ω(x) = F(x)`
[NW, Lemma 12.7][NW], if the inactive constraints are continuous at `x`. -/
theorem LinearCQAt.abadieCQAt (hlin : LinearCQAt E c x) (hx : x ∈ feasibleSet E c)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) : AbadieCQAt E c x := by
  have hlin' : ∀ i ∈ activeSet E c x, DifferentiableAt ℝ (c i) x ∧
      ∀ y, c i y = c i x + ⟪gradient (c i) x, y - x⟫_ℝ := by
    intro i hi
    obtain ⟨a, b, hab⟩ := hlin i hi
    have hg : HasGradientAt (c i) a x := by
      have hdual : InnerProductSpace.toDual ℝ H a = innerSL ℝ a := by
        ext y
        simp [InnerProductSpace.toDual_apply_apply]
      rw [show c i = fun y ↦ ⟪a, y⟫_ℝ + b from funext hab, hasGradientAt_iff_hasFDerivAt, hdual]
      exact (innerSL ℝ a).hasFDerivAt.add_const b
    refine ⟨hg.differentiableAt, fun y ↦ ?_⟩
    rw [hg.gradient, hab, hab, inner_sub_right]
    ring
  refine Subset.antisymm
    (posTangentConeAt_subset_linearizedCone hx fun i hi ↦ (hlin' i hi).1) fun d hd ↦ ?_
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  refine HasDerivWithinAt.mem_posTangentConeAt hγ.hasDerivWithinAt (by simp) ?_
  have hc : ∀ i ∈ activeSet E c x, ∀ t : ℝ, c i (x + t • d) = c i x + t * ⟪gradient (c i) x, d⟫_ℝ :=
    fun i hi t ↦ by rw [(hlin' i hi).2, add_sub_cancel_left, inner_smul_right]
  have hI : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), i ∉ E → 0 ≤ c i (x + t • d) := by
    intro i
    by_cases hi : i ∈ E
    · exact .of_forall fun _ h ↦ absurd hi h
    by_cases hci : c i x = 0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) _
      rw [hc i (Or.inr hci), hci, zero_add]
      exact mul_nonneg ht.le (hd.2 i hi hci)
    · have hpos : 0 < c i x := lt_of_le_of_ne (hx.2 i hi) (Ne.symm hci)
      have hca : ContinuousAt (fun t : ℝ ↦ c i (x + t • d)) 0 := by
        have h1 : ContinuousAt (c i) ((fun t : ℝ ↦ x + t • d) 0) := by
          simpa using hcont i fun h ↦ h.elim hi hci
        exact h1.comp (f := fun t : ℝ ↦ x + t • d) hγ.continuousAt
      refine nhdsWithin_le_nhds ((hca.eventually (lt_mem_nhds ?_)).mono fun _ h _ ↦ h.le)
      simpa using hpos
  filter_upwards [eventually_all.2 hI] with t ht
  exact ⟨fun i hi ↦ by rw [hc i (Or.inl hi), hx.1 i hi, hd.1 i hi, mul_zero, add_zero], ht⟩

/-- **KKT conditions under the Mangasarian–Fromovitz condition**: a local minimizer `x` of `f` on
the feasible set, with `f` differentiable at `x`, the active constraints strictly differentiable
and the inactive ones continuous at `x`, is a KKT point if MFCQ holds at `x`. -/
theorem IsLocalMinOn.exists_isKKTPoint_of_mfcqAt (h : IsLocalMinOn f (feasibleSet E c) x)
    (hx : x ∈ feasibleSet E c) (hf : DifferentiableAt ℝ f x) (hM : MFCQAt E c x)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) :
    ∃ lam, IsKKTPoint E f c x lam :=
  IsLocalMinOn.exists_isKKTPoint_of_abadieCQAt h hx hf (hM.abadieCQAt hx hc hcont)

/-- **Bounded multipliers under MFCQ**: if MFCQ holds at `x`, the set of KKT multiplier vectors at
`x` is bounded. This is one direction of Gauvin's theorem, stated in [NW, Section 12.6][NW] without
proof; the converse is not formalized. -/
theorem MFCQAt.isBounded_setOf_isKKTPoint (hM : MFCQAt E c x) :
    Bornology.IsBounded {lam | IsKKTPoint E f c x lam} := by
  classical
  obtain ⟨hli, w, hwE, hwI⟩ := hM
  -- the multipliers of the inequality constraints, from `⟪∇f x, w⟫ = ∑ j, λ j ⟪∇c j x, w⟫`
  set b : ι → ℝ := fun i ↦
    if i ∉ E ∧ c i x = 0 then |⟪gradient f x, w⟫_ℝ| / ⟪gradient (c i) x, w⟫_ℝ else 0
  have hb0 : ∀ i, 0 ≤ b i := fun i ↦ by
    by_cases h : i ∉ E ∧ c i x = 0
    · simp only [b, h]
      exact div_nonneg (abs_nonneg _) (hwI i h.1 h.2).le
    · simp [b, h]
  have hb : ∀ lam, IsKKTPoint E f c x lam → ∀ i ∉ E, |lam i| ≤ b i := by
    intro lam h i hi
    have hterm : ∀ j, 0 ≤ lam j * ⟪gradient (c j) x, w⟫_ℝ := by
      intro j
      by_cases hj : j ∈ E
      · rw [hwE j hj, mul_zero]
      by_cases hcj : c j x = 0
      · exact mul_nonneg (h.nonneg j hj) (hwI j hj hcj).le
      · rw [(mul_eq_zero.1 (h.complementary j)).resolve_right hcj, zero_mul]
    have hsum : ⟪gradient f x, w⟫_ℝ = ∑ j, lam j * ⟪gradient (c j) x, w⟫_ℝ := by
      rw [h.gradient_eq, sum_inner]
      simp [real_inner_smul_left]
    by_cases hci : c i x = 0
    · have hpos := hwI i hi hci
      rw [abs_of_nonneg (h.nonneg i hi)]
      simp only [b, hi, hci, not_false_eq_true, and_self, ite_true]
      rw [le_div_iff₀ hpos]
      calc lam i * ⟪gradient (c i) x, w⟫_ℝ ≤ ∑ j, lam j * ⟪gradient (c j) x, w⟫_ℝ :=
            Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ i)
        _ = ⟪gradient f x, w⟫_ℝ := hsum.symm
        _ ≤ |⟪gradient f x, w⟫_ℝ| := le_abs_self _
    · rw [(mul_eq_zero.1 (h.complementary i)).resolve_right hci, abs_zero]
      exact hb0 i
  -- the multipliers of the equality constraints, through the injective map `μ ↦ ∑ μ j ∇c j x`
  set T : (E → ℝ) →ₗ[ℝ] H := Fintype.linearCombination ℝ fun j : E ↦ gradient (c j) x
  obtain ⟨K, -, hK⟩ := T.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hli.fintypeLinearCombination_injective)
  set R := ‖gradient f x‖ + ∑ i, b i * ‖gradient (c i) x‖
  have he : ∀ lam, IsKKTPoint E f c x lam → ∀ i ∈ E, |lam i| ≤ K * R := by
    intro lam h i hi
    set μ : E → ℝ := fun j ↦ lam j
    have hTμ : T μ = gradient f x - ∑ j : {j // j ∉ E}, lam j • gradient (c j) x := by
      rw [h.gradient_eq, ← Fintype.sum_subtype_add_sum_subtype (· ∈ E), add_sub_cancel_right]
      simp [T, μ, Fintype.linearCombination_apply]
    have h1 : ‖μ‖ ≤ K * ‖T μ‖ := hK.le_mul_norm (map_zero T) μ
    have h2 : ‖T μ‖ ≤ R := by
      have h4 : ∑ j : {j // j ∉ E}, ‖lam j • gradient (c j) x‖ ≤
          ∑ j : {j // j ∉ E}, b j * ‖gradient (c j) x‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb lam h j j.2) (norm_nonneg _)
      have h5 : ∑ j : {j // j ∉ E}, b j * ‖gradient (c j) x‖ ≤
          ∑ i, b i * ‖gradient (c i) x‖ := by
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∉ E) (fun i ↦ b i * ‖gradient (c i) x‖)]
        exact le_add_of_nonneg_right
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb0 j) (norm_nonneg _))
      have h3 := norm_sum_le (Finset.univ : Finset {j // j ∉ E})
        fun j ↦ lam j • gradient (c j) x
      rw [hTμ]
      linarith [norm_sub_le (gradient f x) (∑ j : {j // j ∉ E}, lam j • gradient (c j) x)]
    calc |lam i| = ‖μ ⟨i, hi⟩‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖μ‖ := norm_le_pi_norm μ ⟨i, hi⟩
      _ ≤ K * ‖T μ‖ := h1
      _ ≤ K * R := by gcongr
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb0 i) (norm_nonneg _))
  rw [isBounded_iff_forall_norm_le]
  refine ⟨∑ i, b i + K * R, fun lam h ↦ ?_⟩
  have hM0 : 0 ≤ ∑ i, b i + K * R :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ hb0 i) (mul_nonneg K.coe_nonneg hR)
  refine (pi_norm_le_iff_of_nonneg hM0).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases hi : i ∈ E
  · exact (he lam h i hi).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hb0 i))
  · exact (hb lam h i hi).trans ((Finset.single_le_sum (fun j _ ↦ hb0 j)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right (mul_nonneg K.coe_nonneg hR)))

/-- **Uniqueness of the KKT multipliers under LICQ** [NW, Exercise 12.17][NW]. -/
theorem LICQAt.eq_of_isKKTPoint {lam₁ lam₂ : ι → ℝ} (hL : LICQAt E c x)
    (h₁ : IsKKTPoint E f c x lam₁) (h₂ : IsKKTPoint E f c x lam₂) : lam₁ = lam₂ := by
  classical
  -- the multipliers vanish off the active set
  have hz : ∀ lam, IsKKTPoint E f c x lam → ∀ i ∉ activeSet E c x, lam i = 0 :=
    fun lam h i hi ↦ (mul_eq_zero.1 (h.complementary i)).resolve_right fun hc ↦ hi (Or.inr hc)
  have hsum : ∑ i : activeSet E c x, (lam₁ i - lam₂ i) • gradient (c i) x = 0 := by
    have h0 : ∑ i, (lam₁ i - lam₂ i) • gradient (c i) x = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← h₁.gradient_eq, ← h₂.gradient_eq, sub_self]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ activeSet E c x),
      Finset.sum_eq_zero (s := Finset.univ) (f := fun i : {i // i ∉ activeSet E c x} ↦
        (lam₁ i - lam₂ i) • gradient (c i) x) (fun i _ ↦ by simp [hz _ h₁ i i.2, hz _ h₂ i i.2]),
      add_zero] at h0
    exact h0
  have h0 := Fintype.linearIndependent_iff.1 hL _ hsum
  funext i
  by_cases hi : i ∈ activeSet E c x
  · exact sub_eq_zero.1 (h0 ⟨i, hi⟩)
  · rw [hz _ h₁ i hi, hz _ h₂ i hi]

/-- **KKT conditions under LICQ** [NW, Theorem 12.1][NW], with the uniqueness of the multipliers
[NW, Exercise 12.17][NW]: a local minimizer `x` of `f` on the feasible set, with `f`
differentiable at `x`, the active constraints strictly differentiable and the inactive ones
continuous at `x`, has a unique KKT multiplier vector if LICQ holds at `x`. NW assume `f` and the
`c i` continuously differentiable. -/
theorem IsLocalMinOn.existsUnique_isKKTPoint_of_licqAt (h : IsLocalMinOn f (feasibleSet E c) x)
    (hx : x ∈ feasibleSet E c) (hf : DifferentiableAt ℝ f x) (hL : LICQAt E c x)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) :
    ∃! lam, IsKKTPoint E f c x lam := by
  obtain ⟨lam, hlam⟩ :=
    IsLocalMinOn.exists_isKKTPoint_of_abadieCQAt h hx hf (hL.abadieCQAt hx hc hcont)
  exact ⟨lam, hlam, fun _ h' ↦ hL.eq_of_isKKTPoint h' hlam⟩

/-- **KKT conditions under affine active constraints** [NW, Lemma 12.7][NW] with the argument of
[NW, Theorem 12.1][NW]: a local minimizer `x` of `f` on the feasible set, with `f` differentiable
at `x`, affine active constraints and continuous inactive ones, is a KKT point. -/
theorem IsLocalMinOn.exists_isKKTPoint_of_linearCQAt (h : IsLocalMinOn f (feasibleSet E c) x)
    (hx : x ∈ feasibleSet E c) (hf : DifferentiableAt ℝ f x) (hlin : LinearCQAt E c x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) :
    ∃ lam, IsKKTPoint E f c x lam :=
  IsLocalMinOn.exists_isKKTPoint_of_abadieCQAt h hx hf (hlin.abadieCQAt hx hcont)

end FirstOrder

section SecondOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Fintype ι] {E : Set ι} {c : ι → H → ℝ} {f : H → ℝ} {x : H} {lam : ι → ℝ}

omit [CompleteSpace H] in
/-- The derivative of the Lagrangian, `∇ₓL(y, λ) = ∇f y - ∑ i, λ i ∇c i y`. -/
theorem hasFDerivAt_nlpLagrangian {y : H} (hf : DifferentiableAt ℝ f y)
    (hc : ∀ i, DifferentiableAt ℝ (c i) y) :
    HasFDerivAt (nlpLagrangian f c lam) (fderiv ℝ f y - ∑ i, lam i • fderiv ℝ (c i) y) y :=
  hf.hasFDerivAt.sub (HasFDerivAt.fun_sum fun i _ ↦ (hc i).hasFDerivAt.const_mul (lam i))

omit [CompleteSpace H] in
/-- The Lagrangian is twice differentiable at `x` if `f` and the `c i` are: differentiable near
`x`, with derivatives differentiable at `x`. -/
theorem differentiableAt_fderiv_nlpLagrangian (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) x) (hc : ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (c i) y)
    (hc' : ∀ i, DifferentiableAt ℝ (fderiv ℝ (c i)) x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (nlpLagrangian f c lam) y) ∧
      DifferentiableAt ℝ (fderiv ℝ (nlpLagrangian f c lam)) x := by
  have hev := hf.and (eventually_all.2 hc)
  refine ⟨hev.mono fun y hy ↦ (hasFDerivAt_nlpLagrangian hy.1 hy.2).differentiableAt, ?_⟩
  have heq : fderiv ℝ (nlpLagrangian f c lam) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y - ∑ i, lam i • fderiv ℝ (c i) y :=
    hev.mono fun y hy ↦ (hasFDerivAt_nlpLagrangian hy.1 hy.2).fderiv
  rw [heq.differentiableAt_iff]
  exact hf'.sub (DifferentiableAt.fun_sum fun i _ ↦ (hc' i).const_smul (lam i))

/-- At a KKT point the derivative of the Lagrangian vanishes, `∇ₓL(x, λ) = 0` [NW, (12.34a)][NW].
-/
theorem IsKKTPoint.fderiv_nlpLagrangian_eq_zero (h : IsKKTPoint E f c x lam)
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, DifferentiableAt ℝ (c i) x) :
    fderiv ℝ (nlpLagrangian f c lam) x = 0 := by
  rw [(hasFDerivAt_nlpLagrangian hf hc).fderiv, sub_eq_zero, ← toDual_gradient, h.gradient_eq]
  simp [map_sum, toDual_gradient]

/-- At a KKT point `L(x, λ) = f x`, by complementary slackness. -/
theorem IsKKTPoint.nlpLagrangian_eq (h : IsKKTPoint E f c x lam) :
    nlpLagrangian f c lam x = f x := by
  simp [nlpLagrangian, h.complementary]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- On the feasible set `L(y, λ) ≤ f y` for multipliers with `λ i ≥ 0` for `i ∉ E`. -/
theorem nlpLagrangian_le_of_mem_feasibleSet (hlam : ∀ i ∉ E, 0 ≤ lam i) {y : H}
    (hy : y ∈ feasibleSet E c) : nlpLagrangian f c lam y ≤ f y := by
  rw [nlpLagrangian, sub_le_self_iff]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi : i ∈ E
  · simp [hy.1 i hi]
  · exact mul_nonneg (hlam i hi) (hy.2 i hi)

/-- **Second-order necessary conditions** [NW, Theorem 12.5][NW]: at a local minimizer `x` of `f`
on the feasible set where LICQ holds, the Hessian of the Lagrangian is positive semidefinite on the
critical cone, `⟪w, ∇²ₓₓL(x, λ) w⟫ ≥ 0` for `w ∈ C(x, λ)`, written with Mathlib's second derivative
`fderiv ℝ (fderiv ℝ L) x w w`. Here `f` and the `c i` are twice differentiable at `x`
(differentiable near `x`, with derivatives differentiable at `x`); NW assume them twice
continuously differentiable. Under LICQ the KKT multiplier `λ` is unique
(`ConvexAnalysis.LICQAt.eq_of_isKKTPoint`). -/
theorem IsLocalMinOn.fderiv_fderiv_nlpLagrangian_nonneg (h : IsLocalMinOn f (feasibleSet E c) x)
    (hKKT : IsKKTPoint E f c x lam) (hL : LICQAt E c x)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hc : ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (c i) y)
    (hc' : ∀ i, DifferentiableAt ℝ (fderiv ℝ (c i)) x) {w : H}
    (hw : w ∈ criticalCone E c x lam) :
    0 ≤ fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x w w := by
  classical
  have hx := hKKT.mem_feasibleSet
  have hcx : ∀ i, DifferentiableAt ℝ (c i) x := fun i ↦ (hc i).self_of_nhds
  have hcs : ∀ i, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x := fun i ↦
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt ((hc i).mono fun y hy ↦ hy.hasFDerivAt)
      (hc' i).continuousAt
  -- a curve along which the active constraints are linear (Lyusternik)
  set A := activeSet E c x
  set G : H → A → ℝ := fun y i ↦ c i y
  set G' : H →L[ℝ] A → ℝ := ContinuousLinearMap.pi fun i : A ↦ fderiv ℝ (c i) x
  have hG : HasStrictFDerivAt G G' x := hasStrictFDerivAt_pi.2 fun i ↦ hcs i
  have hG' : G'.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun t ↦ ?_
    obtain ⟨y, hy⟩ := exists_inner_eq_of_linearIndependent hL t
    exact ⟨y, funext fun i ↦ by simp [G', ← inner_gradient_left, hy]⟩
  obtain ⟨γ, hγ0, hγ, hγG⟩ := exists_hasDerivAt_eq_of_hasStrictFDerivAt hG hG' w
  have hA : ∀ᶠ t in 𝓝 0, ∀ i ∈ A, c i (γ t) = t * ⟪gradient (c i) x, w⟫_ℝ := by
    filter_upwards [hγG] with t ht i hi
    have := congrFun ht ⟨i, hi⟩
    simpa [G, G', (mem_activeSet_iff_of_mem_feasibleSet hx).1 hi, inner_gradient_left] using this
  -- `λ i ⟪∇c i x, w⟫ = 0` on the active set, `λ i = 0` off it
  have hlw : ∀ i ∈ A, lam i * ⟪gradient (c i) x, w⟫_ℝ = 0 := by
    intro i hi
    by_cases hiE : i ∈ E
    · rw [hw.1.1 i hiE, mul_zero]
    · have hci := (mem_activeSet_iff_of_mem_feasibleSet hx).1 hi
      rcases (hKKT.nonneg i hiE).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [hw.2 i hiE hci hpos, mul_zero]
  have hlam0 : ∀ i ∉ A, lam i = 0 := fun i hi ↦
    (mul_eq_zero.1 (hKKT.complementary i)).resolve_right fun hc ↦ hi (Or.inr hc)
  -- along the curve the Lagrangian equals `f`
  have hLf : ∀ᶠ t in 𝓝 0, nlpLagrangian f c lam (γ t) = f (γ t) := by
    filter_upwards [hA] with t ht
    rw [nlpLagrangian, sub_eq_self]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ A
    · rw [ht i hi, mul_left_comm, hlw i hi, mul_zero]
    · rw [hlam0 i hi, zero_mul]
  -- the curve is feasible for small `t > 0`
  have hI : ∀ i, ∀ᶠ t in 𝓝[>] 0, i ∉ E → 0 ≤ c i (γ t) := by
    intro i
    by_cases hi : i ∈ E
    · exact .of_forall fun _ h ↦ absurd hi h
    by_cases hci : c i x = 0
    · filter_upwards [nhdsWithin_le_nhds hA, self_mem_nhdsWithin] with t ht (ht0 : 0 < t) _
      rw [ht i (Or.inr hci)]
      exact mul_nonneg ht0.le (hw.1.2 i hi hci)
    · have hpos : 0 < c i x := lt_of_le_of_ne (hx.2 i hi) (Ne.symm hci)
      have hca : ContinuousAt (fun t ↦ c i (γ t)) 0 := by
        have h1 : ContinuousAt (c i) (γ 0) := hγ0 ▸ (hcx i).continuousAt
        exact h1.comp hγ.continuousAt
      refine nhdsWithin_le_nhds ((hca.eventually (lt_mem_nhds ?_)).mono fun _ h _ ↦ h.le)
      simpa [hγ0] using hpos
  have hfeas : ∀ᶠ t in 𝓝[>] 0, γ t ∈ feasibleSet E c := by
    filter_upwards [nhdsWithin_le_nhds hA, eventually_all.2 hI] with t ht htI
    exact ⟨fun i hi ↦ by rw [ht i (Or.inl hi), hw.1.1 i hi, mul_zero], htI⟩
  -- so `L(γ t) ≥ L(x)` for small `t > 0`
  have hγx : Tendsto γ (𝓝[>] 0) (𝓝 x) :=
    hγ0 ▸ hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmin : ∀ᶠ t in 𝓝[>] 0, f x ≤ f (γ t) :=
    (tendsto_nhdsWithin_iff.2 ⟨hγx, hfeas⟩).eventually h
  obtain ⟨hL1, hL2⟩ := differentiableAt_fderiv_nlpLagrangian (lam := lam) hf hf' hc hc'
  have hD := hKKT.fderiv_nlpLagrangian_eq_zero hf.self_of_nhds hcx
  -- Taylor's formula along the curve
  have hT := tendsto_div_sq_of_differentiableAt_fderiv hL1 hL2 (l := 𝓝[>] 0)
    (h := fun t ↦ γ t - x) (s := id) (w := w) ?_ ?_ ?_
  · have hnn : ∀ᶠ t in 𝓝[>] 0, 0 ≤ (nlpLagrangian f c lam (x + (γ t - x)) -
        nlpLagrangian f c lam x - fderiv ℝ (nlpLagrangian f c lam) x (γ t - x)) / id t ^ 2 := by
      filter_upwards [hmin, nhdsWithin_le_nhds hLf] with t ht hLt
      rw [add_sub_cancel, hD, zero_apply, sub_zero, hLt,
        hKKT.nlpLagrangian_eq]
      exact div_nonneg (sub_nonneg.2 ht) (sq_nonneg _)
    have := ge_of_tendsto hT hnn
    linarith
  · simpa using hγx.sub_const x
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact ht.ne'
  · have := (hasDerivAt_iff_tendsto_slope.1 hγ).mono_left (nhdsGT_le_nhdsNE 0)
    refine this.congr' (.of_forall fun t ↦ ?_)
    simp [slope, hγ0]

end SecondOrder

section SecondOrderSufficient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H] {ι : Type*}
  [Fintype ι] {E : Set ι} {c : ι → H → ℝ} {f : H → ℝ} {x : H} {lam : ι → ℝ}

/-- **Second-order sufficient conditions** [NW, Theorem 12.6][NW], with the quadratic growth that
NW's proof gives: if `(x, λ)` is a KKT point and the Hessian of the Lagrangian is positive definite
on the critical cone, `⟪w, ∇²ₓₓL(x, λ) w⟫ > 0` for `w ∈ C(x, λ)`, `w ≠ 0`, then
`f y ≥ f x + σ ‖y - x‖²` for some `σ > 0` and all feasible `y` near `x`. No constraint
qualification is needed. Here `f` and the `c i` are twice differentiable at `x` (differentiable
near `x`, with derivatives differentiable at `x`) and `H` is finite-dimensional (`ProperSpace`);
NW assume twice continuously differentiable functions on `ℝⁿ`. -/
theorem IsKKTPoint.exists_forall_add_sq_le (hKKT : IsKKTPoint E f c x lam)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hc : ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (c i) y)
    (hc' : ∀ i, DifferentiableAt ℝ (fderiv ℝ (c i)) x)
    (hpos : ∀ w ∈ criticalCone E c x lam, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x w w) :
    ∃ σ > 0, ∀ᶠ y in 𝓝[feasibleSet E c] x, f x + σ * ‖y - x‖ ^ 2 ≤ f y := by
  classical
  have hx := hKKT.mem_feasibleSet
  set B := fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x
  have hcx : ∀ i, DifferentiableAt ℝ (c i) x := fun i ↦ (hc i).self_of_nhds
  have hfx : DifferentiableAt ℝ f x := hf.self_of_nhds
  -- `σ`: the minimum of `B d d` over the unit vectors of the critical cone
  have hK : IsCompact (criticalCone E c x lam ∩ Metric.sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left isClosed_criticalCone
  have hBc : Continuous fun v ↦ B v v := B.continuous.clm_apply continuous_id
  obtain ⟨σ, hσ, hσB⟩ :
      ∃ σ > 0, ∀ d ∈ criticalCone E c x lam ∩ Metric.sphere 0 1, σ ≤ B d d := by
    rcases (criticalCone E c x lam ∩ Metric.sphere 0 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨d₀, hd₀, hmin⟩ := hK.exists_isMinOn hne hBc.continuousOn
      refine ⟨B d₀ d₀, hpos d₀ hd₀.1 ?_, fun d hd ↦ hmin hd⟩
      rintro rfl
      simp at hd₀
  refine ⟨σ / 4, by positivity, ?_⟩
  by_contra hcon
  rw [not_eventually] at hcon
  simp only [not_le] at hcon
  -- a cluster point `d` of the directions of the points that violate the growth condition
  set l := 𝓝[feasibleSet E c] x ⊓ 𝓟 {y | f y < f x + σ / 4 * ‖y - x‖ ^ 2}
  have hl : l.NeBot := frequently_iff_neBot.1 hcon
  have hlx : ∀ᶠ y in l, y ∈ feasibleSet E c ∧ y ≠ x ∧ f y < f x + σ / 4 * ‖y - x‖ ^ 2 := by
    filter_upwards [inf_le_left (b := 𝓟 {y | f y < f x + σ / 4 * ‖y - x‖ ^ 2})
      self_mem_nhdsWithin, inf_le_right (a := 𝓝[feasibleSet E c] x)
      (mem_principal_self {y | f y < f x + σ / 4 * ‖y - x‖ ^ 2})] with y hy hy'
    refine ⟨hy, fun hxy ↦ ?_, hy'⟩
    subst hxy
    simp at hy'
  set u : H → H := fun y ↦ ‖y - x‖⁻¹ • (y - x)
  have hus : map u l ≤ 𝓟 (Metric.sphere 0 1) := by
    rw [le_principal_iff, mem_map]
    filter_upwards [hlx] with y hy
    have : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy.2.1)
    simp [u, norm_smul, this]
  obtain ⟨d, hd1, hdc⟩ := (isCompact_sphere (0 : H) 1).exists_clusterPt hus
  set l' := l ⊓ comap u (𝓝 d)
  have hl' : l'.NeBot := neBot_inf_comap_iff_map.2 (by rw [inf_comm]; exact hdc)
  have hu : Tendsto u l' (𝓝 d) := tendsto_comap.mono_left inf_le_right
  have hl'x : ∀ᶠ y in l', y ∈ feasibleSet E c ∧ y ≠ x ∧ f y < f x + σ / 4 * ‖y - x‖ ^ 2 :=
    hlx.filter_mono inf_le_left
  have hyx : Tendsto (fun y ↦ y - x) l' (𝓝 0) := by
    have : Tendsto (fun y ↦ y) l' (𝓝 x) :=
      (inf_le_left.trans (inf_le_left.trans nhdsWithin_le_nhds) : l' ≤ 𝓝 x)
    simpa using this.sub_const x
  -- `d` is a tangent direction, hence a linearized feasible direction
  have hdT : d ∈ posTangentConeAt (feasibleSet E c) x := by
    refine mem_tangentConeAt_of_seq l' (fun y ↦ ‖y - x‖⁻¹.toNNReal) (fun y ↦ y - x) hyx ?_ ?_
    · filter_upwards [hl'x] with y hy
      simpa using hy.1
    · refine hu.congr fun y ↦ ?_
      rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 (norm_nonneg _))]
  have hdF := posTangentConeAt_subset_linearizedCone hx (fun i _ ↦ hcx i) hdT
  -- `⟪∇f x, d⟫ ≤ 0`
  have hfd : ⟪gradient f x, d⟫_ℝ ≤ 0 := by
    have h1 := (hfx.hasFDerivAt.hasFDerivWithinAt (s := univ)).lim (c := fun y ↦ ‖y - x‖⁻¹)
      hyx (by simp) hu
    have h2 : Tendsto (fun y ↦ σ / 4 * ‖y - x‖) l' (𝓝 0) := by
      simpa using hyx.norm.const_mul (σ / 4)
    rw [inner_gradient_left]
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hl'x] with y hy
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.2.1)
    rw [add_sub_cancel, smul_eq_mul, inv_mul_le_iff₀ hpos]
    nlinarith [hy.2.2]
  -- so `d` lies in the critical cone
  have hdC : d ∈ criticalCone E c x lam := by
    refine ⟨hdF, fun i hi hci hlpos ↦ ?_⟩
    have hterm : ∀ j, 0 ≤ lam j * ⟪gradient (c j) x, d⟫_ℝ := by
      intro j
      by_cases hj : j ∈ E
      · rw [hdF.1 j hj, mul_zero]
      by_cases hcj : c j x = 0
      · exact mul_nonneg (hKKT.nonneg j hj) (hdF.2 j hj hcj)
      · rw [(mul_eq_zero.1 (hKKT.complementary j)).resolve_right hcj, zero_mul]
    have hsum : ⟪gradient f x, d⟫_ℝ = ∑ j, lam j * ⟪gradient (c j) x, d⟫_ℝ := by
      rw [hKKT.gradient_eq, sum_inner]
      simp [real_inner_smul_left]
    have hle : lam i * ⟪gradient (c i) x, d⟫_ℝ ≤ 0 :=
      calc lam i * ⟪gradient (c i) x, d⟫_ℝ ≤ ∑ j, lam j * ⟪gradient (c j) x, d⟫_ℝ :=
            Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ i)
        _ ≤ 0 := hsum ▸ hfd
    exact (mul_eq_zero.1 (le_antisymm hle (hterm i))).resolve_left hlpos.ne'
  have hσd := hσB d ⟨hdC, hd1⟩
  -- Taylor's formula for the Lagrangian along the directions
  obtain ⟨hL1, hL2⟩ := differentiableAt_fderiv_nlpLagrangian (lam := lam) hf hf' hc hc'
  have hD := hKKT.fderiv_nlpLagrangian_eq_zero hfx hcx
  have hT := tendsto_div_sq_of_differentiableAt_fderiv hL1 hL2 (l := l') (h := fun y ↦ y - x)
    (s := fun y ↦ ‖y - x‖) (w := d) hyx ?_ hu
  · have hle : ∀ᶠ y in l', (nlpLagrangian f c lam (x + (y - x)) - nlpLagrangian f c lam x -
        fderiv ℝ (nlpLagrangian f c lam) x (y - x)) / ‖y - x‖ ^ 2 ≤ σ / 4 := by
      filter_upwards [hl'x] with y hy
      rw [add_sub_cancel, hD, zero_apply, sub_zero, hKKT.nlpLagrangian_eq]
      have hpos : 0 < ‖y - x‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hy.2.1)) 2
      rw [div_le_iff₀ hpos]
      have := nlpLagrangian_le_of_mem_feasibleSet (f := f) hKKT.nonneg hy.1
      linarith [hy.2.2]
    have := le_of_tendsto hT hle
    linarith
  · filter_upwards [hl'x] with y hy using norm_ne_zero_iff.2 (sub_ne_zero.2 hy.2.1)

/-- **Second-order sufficient conditions** [NW, Theorem 12.6][NW]: under the hypotheses of
`ConvexAnalysis.IsKKTPoint.exists_forall_add_sq_le`, `x` is a strict local minimizer of `f` on the
feasible set. -/
theorem IsKKTPoint.eventually_lt (hKKT : IsKKTPoint E f c x lam)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hc : ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (c i) y)
    (hc' : ∀ i, DifferentiableAt ℝ (fderiv ℝ (c i)) x)
    (hpos : ∀ w ∈ criticalCone E c x lam, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x w w) :
    ∀ᶠ y in 𝓝[feasibleSet E c \ {x}] x, f x < f y := by
  obtain ⟨σ, hσ, h⟩ := hKKT.exists_forall_add_sq_le hf hf' hc hc' hpos
  filter_upwards [nhdsWithin_mono _ sdiff_subset h, self_mem_nhdsWithin] with y hy hy'
  have : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy'.2)
  nlinarith [mul_pos hσ (pow_pos this 2)]

end SecondOrderSufficient

end ConvexAnalysis
