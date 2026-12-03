/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.NewtonLineSearch
public import ConvexAnalysis.CubicNewton

/-!
# Superlinear convergence of BFGS

The local superlinear convergence of the BFGS method [NW, Theorem 6.6][NW] in a
finite-dimensional real inner product space: near a point `x⋆` with `f' x⋆ = 0` at which the
Hessian is Lipschitz (NW's Assumption 6.2) and positive definite, BFGS iterates with Wolfe steps
and `∑ ‖x k - x⋆‖² < ∞` satisfy the Dennis–Moré condition; if the line search takes the unit
step whenever it is a Wolfe step and `c₁ < 1/2`, the unit step is eventually taken and the
convergence is superlinear. Counterexamples show that NW's statement needs these conditions on
the line search and a positive definite Hessian at `x⋆`.

## Main statements

* `ConvexAnalysis.trace_comp_bfgsUpdate`, `ConvexAnalysis.trace_comp_sub_log_det_bfgsUpdate`:
  the weighted trace and the weighted function `ψ(B) = trace (G⁻¹ B) - log (det B)` of the BFGS
  update, NW's (6.53) without the change of variables;
  `ConvexAnalysis.finrank_mul_le_trace_comp_sub_log_det`: `ψ` is bounded below.
* `ConvexAnalysis.bfgs_isLittleO_of_summable_sq`: **the BFGS matrices satisfy the Dennis–Moré
  condition** `(B k - G) (s k) = o(‖s k‖)` if the secant errors satisfy
  `‖y k - G (s k)‖ ≤ η k ‖s k‖` with `∑ η k² < ∞`, for any steps with `⟪y k, s k⟫ > 0`.
* `ConvexAnalysis.norm_sub_sub_apply_le_of_norm_sub_le`: the secant error under Assumption 6.2,
  [NW, (6.54)][NW].
* `ConvexAnalysis.bfgs_isLittleO_add_apply`: the BFGS method with Wolfe steps satisfies NW's
  (3.35) if `∑ ‖x k - x⋆‖² < ∞`.
* `ConvexAnalysis.bfgs_isLittleO_sub_of_eventually_eq_one`, `ConvexAnalysis.bfgs_isLittleO_sub`,
  `ConvexAnalysis.bfgs_isLittleO_sub_of_summable`: **superlinear convergence of BFGS**
  [NW, Theorem 6.6][NW], with eventually unit steps, with a line search that takes the unit step
  when it is a Wolfe step (`0 ≤ c₁ < 1/2`), and under NW's (6.52) `∑ ‖x k - x⋆‖ < ∞`.
* `ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_wolfeConditions`,
  `ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_half_lt`,
  `ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_quartic`,
  `ConvexAnalysis.not_isLittleO_of_armijoCondition_sq`: **NW's Theorem 6.6 fails as stated**:
  BFGS runs that satisfy all of NW's hypotheses converge only linearly, for `x²` with Wolfe steps
  that are not unit steps or with `c₁ > 1/2` (then no line search converges superlinearly on
  `x²`), and for `x⁴` (Hessian `0` at the minimizer) with unit steps.

## Implementation notes

NW's proof transforms by `G⋆^(-1/2)` and uses the function `ψ(B̃) = trace B̃ - log (det B̃)`.
Here the square root is avoided: `ψ(B) = trace (G⁻¹ B) - log (det B)` equals `ψ(B̃)` up to the
constant `log (det G⋆)`, and its change under the update is computed directly
(`ConvexAnalysis.trace_comp_sub_log_det_bfgsUpdate`); `G⁻¹` comes from the injectivity of the
coercive `G` (`ConvexAnalysis.isInvertible_of_mul_norm_sq_le_inner`, Lax–Milgram). The terms
`cos θ̃`, `q̃` of NW's (6.53) are replaced by `a = ⟪B s, G⁻¹ B s⟫ / ⟪s, B s⟫` and
`w = ⟪s, B s⟫² / (⟪G s, s⟫ ⟪B s, G⁻¹ B s⟫) ≤ 1` (Cauchy–Schwarz for `G`), and NW's last
display becomes `⟪G⁻¹ (B - G) s, (B - G) s⟫ / ⟪G s, s⟫ = a² w - 2 a w + 1`.

**The core lemma needs only square-summable secant errors.** NW bound the first term
`M̃ - log m̃ - 1` of (6.53) by `3 c εₖ` and need (6.52). With `e = y - G s` this term is at most
`⟪G⁻¹ e, e⟫ / ⟪y, s⟫` (using `log t ≥ 1 - 1/t`), which is quadratic in the secant error, so
`ConvexAnalysis.bfgs_isLittleO_of_summable_sq` assumes only `∑ η k² < ∞` for the relative secant
errors `η k`, for arbitrary steps. For Theorem 6.6 itself this gains nothing: the theorems below
assume `∑ ‖x k - x⋆‖² < ∞`, which is what the proof uses, but their conclusion, superlinear
convergence, implies (6.52), so they cover no run that NW's form
(`ConvexAnalysis.bfgs_isLittleO_sub_of_summable`) misses.

**NW's Theorem 6.6 needs conditions on the line search.** NW conclude: "The limit (3.36) and
Theorem 3.6 imply that the unit step length `α k = 1` will satisfy the Wolfe conditions near the
solution, and hence that the rate of convergence is superlinear." This needs that the line
search takes the unit step when it is admissible (NW recommend trying it first for
implementations, but their Algorithm 6.1 only asks for a Wolfe step) and `c₁ < 1/2` (Theorem 3.6
assumes `c₁ ≤ 1/2`; `c₁ = 1/2` fails, see `NewtonLineSearch.lean`), while the Wolfe conditions
allow `0 < c₁ < c₂ < 1`. The BFGS run for `x²` on `ℝ` with the Wolfe steps `1/2` and the
iterates `2⁻ᵏ` satisfies every hypothesis of Theorem 6.6, including (6.52), and converges only
linearly, for `(c₁, c₂) = (1/4, 1/2)`
(`ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_wolfeConditions`) and for `(3/4, 7/8)`, where
the unit step is never admissible, so trying it first does not help
(`ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_half_lt`);
`ConvexAnalysis.not_isLittleO_of_armijoCondition_sq` shows that no line search with
`1/2 < c₁ ≤ 1` converges superlinearly on `x²`.

**NW's Theorem 6.6 needs `∇²f x⋆` positive definite**, which "minimizer" does not give (NW's
proof uses `G⋆^(-1/2)`); it is assumed here as `μ ‖z‖² ≤ ⟪∇²f x⋆ z, z⟫`. The assumption is
needed even with unit steps: for `f x = x⁴`, which satisfies Assumption 6.2 with `L = 12` on
`[-1, 1]`, BFGS in one dimension is the secant method for `4 x³`; from `x 0 = 1` and
`B 0 = 4 / (1 - r)`, where `r³ + r² = 1` (`r ≈ 0.755`), it gives `x k = rᵏ` with unit steps that
are Wolfe steps for `(c₁, c₂) = (1/4, 9/10)`, so (6.52) holds, but the convergence is only linear
(`ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_quartic`). The Hessian is needed only on a
ball around `x⋆`, and its continuity away from `x⋆` is not needed.

Left out: the R-linear convergence of BFGS that NW claim without proof and that gives (6.52);
the extension of Theorem 6.6 to the restricted Broyden class `φ k ∈ [0, 1)` that NW mention after
Theorem 6.5 (the term `φ ⟪s, B s⟫ ‖v‖²_{G⁻¹}` that the Broyden update adds to `ψ` has no cheap
bound in this argument); the DFP method, for which NW say the argument breaks down.

Mathlib has no quasi-Newton methods and no Dennis–Moré theory, and no open Mathlib PR proposes
them (searched on 2026-12-03 for BFGS, quasi-Newton, SR1, DFP, Broyden, secant update,
Dennis–Moré, superlinear). optlib has no quasi-Newton method. ReasBook's formalization of
[Sun–Yuan][SunYuan2006] (branch v4.30.0, Chapter 5) states the superlinear convergence of DFP and
of the restricted Broyden class (Theorems 5.4.20, 5.4.24) with `sorry`. Nothing is adapted from
it.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 6.4
  (Assumption 6.2, (6.52)–(6.61), Theorem 6.6), Section 3.3 (Theorem 3.6).
* [W. Sun, Y.-X. Yuan, *Optimization Theory and Methods: Nonlinear Programming*][SunYuan2006],
  Springer, 2006, Chapter 5.

## Tags

quasi-Newton method, BFGS, superlinear convergence, Dennis–Moré condition, Wolfe conditions,
unit step, counterexample
-/

@[expose] public section

open Set Filter Topology Asymptotics Metric
open scoped InnerProductSpace
open InnerProductSpace (rankOne)

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The weighted trace–determinant function -/

section Weighted

variable [FiniteDimensional ℝ E]

/-- The weighted trace of the BFGS update: for any `Gi`,
`trace (Gi B⁺) = trace (Gi B) - ⟪B s, Gi (B s)⟫ / ⟪s, B s⟫ + ⟪y, Gi y⟫ / ⟪y, s⟫`; for `Gi = I`
this is [NW, (6.44)][NW], and for `Gi = G⋆⁻¹` the trace of NW's `B̃⁺` in the proof of
[NW, Theorem 6.6][NW]. -/
theorem trace_comp_bfgsUpdate (Gi B : E →L[ℝ] E) (s y : E) :
    LinearMap.trace ℝ E ((Gi ∘L bfgsUpdate B s y : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.trace ℝ E ((Gi ∘L B : E →L[ℝ] E) : E →ₗ[ℝ] E) -
        ⟪B s, Gi (B s)⟫_ℝ / ⟪s, B s⟫_ℝ + ⟪y, Gi y⟫_ℝ / ⟪y, s⟫_ℝ := by
  simp only [bfgsUpdate, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_smul, InnerProductSpace.comp_rankOne,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_sub, map_smul,
    InnerProductSpace.trace_rankOne, smul_eq_mul]
  ring

/-- `ν trace B ≤ trace (Gi B)` for symmetric positive definite `B` and `ν ‖z‖² ≤ ⟪Gi z, z⟫`
(computed in an orthonormal eigenbasis of `B`). -/
theorem mul_trace_le_trace_comp {B Gi : E →L[ℝ] E} (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hpd : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ) {ν : ℝ} (hGi : ∀ z, ν * ‖z‖ ^ 2 ≤ ⟪Gi z, z⟫_ℝ) :
    ν * LinearMap.trace ℝ E (B : E →ₗ[ℝ] E) ≤
      LinearMap.trace ℝ E ((Gi ∘L B : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  set b := hB.eigenvectorBasis rfl
  rw [hB.trace_eq_sum_eigenvalues rfl, LinearMap.trace_eq_sum_inner _ b]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have he : B (b i) = hB.eigenvalues rfl i • b i := by
    have := hB.apply_eigenvectorBasis rfl i
    simp only [ContinuousLinearMap.coe_coe, RCLike.ofReal_real_eq_id, id] at this
    exact this
  have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
  have key : ⟪b i, (Gi ∘L B) (b i)⟫_ℝ = hB.eigenvalues rfl i * ⟪Gi (b i), b i⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, he, map_smul, real_inner_smul_right, real_inner_comm]
  simp only [ContinuousLinearMap.coe_coe]
  rw [key]
  have h1 := hGi (b i)
  rw [hnorm, one_pow, mul_one] at h1
  have h2 := (eigenvalues_pos_of_isSymmetric hB hpd i).le
  nlinarith

/-- **The weighted trace–determinant function is bounded below**: for symmetric positive definite
`B` and `ν ‖z‖² ≤ ⟪Gi z, z⟫` with `ν > 0`,
`dim E (1 + log ν) ≤ trace (Gi B) - log (det B)`. For `Gi = I`, `ν = 1` this is
`ConvexAnalysis.log_det_add_finrank_le_trace`. -/
theorem finrank_mul_le_trace_comp_sub_log_det {B Gi : E →L[ℝ] E}
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hpd : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ) {ν : ℝ}
    (hν : 0 < ν) (hGi : ∀ z, ν * ‖z‖ ^ 2 ≤ ⟪Gi z, z⟫_ℝ) :
    Module.finrank ℝ E * (1 + Real.log ν) ≤
      LinearMap.trace ℝ E ((Gi ∘L B : E →L[ℝ] E) : E →ₗ[ℝ] E) -
        Real.log (LinearMap.det (B : E →ₗ[ℝ] E)) := by
  have hνB : ((ν • B : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
    intro u w
    simp only [ContinuousLinearMap.coe_coe, smul_apply, real_inner_smul_left,
      real_inner_smul_right]
    have := hB u w
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this]
  have hνpd : ∀ z, z ≠ 0 → 0 < ⟪(ν • B) z, z⟫_ℝ := fun z hz ↦ by
    rw [smul_apply, real_inner_smul_left]
    exact mul_pos hν (hpd z hz)
  have h1 := log_det_add_finrank_le_trace hνB hνpd
  have hdet := det_pos_of_isSymmetric hB hpd
  rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, map_smul, smul_eq_mul,
    Real.log_mul (by positivity) hdet.ne', Real.log_pow] at h1
  have h2 := mul_trace_le_trace_comp hB hpd hGi
  nlinarith

/-- **The weighted trace–determinant function along a BFGS step**: for symmetric positive
definite `B` and `⟪y, s⟫ > 0`, the function `ψ B = trace (Gi B) - log (det B)` satisfies
`ψ B⁺ = ψ B - ⟪B s, Gi (B s)⟫ / ⟪s, B s⟫ + ⟪y, Gi y⟫ / ⟪y, s⟫ - log ⟪y, s⟫ + log ⟪s, B s⟫`.
For `Gi = G⋆⁻¹` this is the identity behind [NW, (6.53)][NW]. -/
theorem trace_comp_sub_log_det_bfgsUpdate {B : E →L[ℝ] E} (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hpd : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ) (Gi : E →L[ℝ] E) {s y : E} (hτ : 0 < ⟪y, s⟫_ℝ) :
    LinearMap.trace ℝ E ((Gi ∘L bfgsUpdate B s y : E →L[ℝ] E) : E →ₗ[ℝ] E) -
        Real.log (LinearMap.det (bfgsUpdate B s y : E →ₗ[ℝ] E)) =
      LinearMap.trace ℝ E ((Gi ∘L B : E →L[ℝ] E) : E →ₗ[ℝ] E) -
        Real.log (LinearMap.det (B : E →ₗ[ℝ] E)) -
        ⟪B s, Gi (B s)⟫_ℝ / ⟪s, B s⟫_ℝ + ⟪y, Gi y⟫_ℝ / ⟪y, s⟫_ℝ - Real.log ⟪y, s⟫_ℝ +
        Real.log ⟪s, B s⟫_ℝ := by
  have hs : s ≠ 0 := fun h ↦ by rw [h, inner_zero_right] at hτ; exact lt_irrefl _ hτ
  have hσ : 0 < ⟪s, B s⟫_ℝ := by
    rw [real_inner_comm]
    exact hpd s hs
  have hdet := det_pos_of_isSymmetric hB hpd
  rw [trace_comp_bfgsUpdate, det_bfgsUpdate hB hσ.ne' y,
    Real.log_mul hdet.ne' (div_pos hτ hσ).ne', Real.log_div hτ.ne' hσ.ne']
  ring

end Weighted

/-! ### The Dennis–Moré condition for BFGS -/

section Core

variable [FiniteDimensional ℝ E]

/-- **The BFGS matrices satisfy the Dennis–Moré condition when the secant errors are
square-summable**, the core of [NW, Theorem 6.6][NW]: let `B (k + 1)` be the BFGS update of
`B k` with `⟪y k, s k⟫ > 0` (so `s k ≠ 0`), starting from a symmetric positive definite `B 0`,
and let `G` be symmetric with `μ ‖z‖² ≤ ⟪G z, z⟫` (`μ > 0`). If eventually
`‖y k - G (s k)‖ ≤ η k ‖s k‖` with `∑ η k² < ∞`, then `(B k - G) (s k) = o(‖s k‖)`.
NW's proof bounds the term `M̃ₖ - ln m̃ₖ - 1` of (6.53) by `3 c εₖ` and needs `∑ εₖ < ∞`; this
term is at most `⟪G⁻¹ e, e⟫ / ⟪y, s⟫` with `e = y - G s`, which is quadratic in the secant
error, so `∑ η k² < ∞` suffices. The proof uses NW's function `ψ` in the weighted form
`trace (G⁻¹ B) - log (det B)` in place of the transformation by `G^(-1/2)`. -/
theorem bfgs_isLittleO_of_summable_sq {B : ℕ → E →L[ℝ] E} {s y : ℕ → E} {G : E →L[ℝ] E}
    {η : ℕ → ℝ} {μ : ℝ} (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ) (hB : ∀ k, B (k + 1) = bfgsUpdate (B k) (s k) (y k))
    (hys : ∀ k, 0 < ⟪y k, s k⟫_ℝ) (hG : (G : E →ₗ[ℝ] E).IsSymmetric)
    (hμ : 0 < μ) (hGμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪G z, z⟫_ℝ) (hη : Summable fun k ↦ η k ^ 2)
    (hyG : ∀ᶠ k in atTop, ‖y k - G (s k)‖ ≤ η k * ‖s k‖) :
    (fun k ↦ (B k - G) (s k)) =o[atTop] s := by
  have hs : ∀ k, s k ≠ 0 := fun k h ↦ by
    have := hys k
    rw [h, inner_zero_right] at this
    exact lt_irrefl _ this
  -- positive definiteness along the run
  have hpd : ∀ k, (B k : E →ₗ[ℝ] E).IsSymmetric ∧ ∀ z, z ≠ 0 → 0 < ⟪B k z, z⟫_ℝ := by
    intro k
    induction k with
    | zero => exact ⟨hB0, hB0pd⟩
    | succ k ih =>
      rw [hB k]
      exact ⟨isSymmetric_bfgsUpdate ih.1 _ _,
        fun z hz ↦ inner_bfgsUpdate_apply_self_pos ih.1 ih.2 (hys k) hz⟩
  -- the inverse of `G` and its bounds
  obtain ⟨e, he⟩ := isInvertible_of_mul_norm_sq_le_inner hμ hGμ
  set Gi : E →L[ℝ] E := (e.symm : E →L[ℝ] E) with hGi_def
  have hGGi : ∀ z, G (Gi z) = z := fun z ↦ by rw [← he]; exact e.apply_symm_apply z
  have hGiG : ∀ z, Gi (G z) = z := fun z ↦ by rw [← he]; exact e.symm_apply_apply z
  have hGs : ∀ u v, ⟪G u, v⟫_ℝ = ⟪u, G v⟫_ℝ := fun u v ↦ hG u v
  have hG0 : ∀ z, 0 ≤ ⟪G z, z⟫_ℝ := fun z ↦ le_trans (by positivity) (hGμ z)
  set K := ‖G‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hGle : ∀ z, ⟪(G : E →ₗ[ℝ] E) z, z⟫_ℝ ≤ K * ‖z‖ ^ 2 := fun z ↦ by
    simp only [ContinuousLinearMap.coe_coe]
    calc ⟪G z, z⟫_ℝ ≤ ‖G z‖ * ‖z‖ := real_inner_le_norm _ _
      _ ≤ ‖G‖ * ‖z‖ * ‖z‖ := by gcongr; exact G.le_opNorm z
      _ ≤ K * ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hGiw : ∀ w, ‖w‖ ^ 2 ≤ K * ⟪Gi w, w⟫_ℝ := fun w ↦ by
    have h := norm_map_sq_le_mul_inner hG (fun z ↦ hG0 z) hGle (Gi w)
    simp only [ContinuousLinearMap.coe_coe, hGGi] at h
    rwa [real_inner_comm] at h
  have hν : ∀ z, K⁻¹ * ‖z‖ ^ 2 ≤ ⟪Gi z, z⟫_ℝ := fun z ↦ by
    rw [inv_mul_le_iff₀ hK0]
    exact hGiw z
  have hGinorm : ∀ z, ⟪Gi z, z⟫_ℝ ≤ ‖Gi‖ * ‖z‖ ^ 2 := fun z ↦
    calc ⟪Gi z, z⟫_ℝ ≤ ‖Gi z‖ * ‖z‖ := real_inner_le_norm _ _
      _ ≤ ‖Gi‖ * ‖z‖ * ‖z‖ := by gcongr; exact Gi.le_opNorm z
      _ = ‖Gi‖ * ‖z‖ ^ 2 := by ring
  -- the scalars of the proof
  set P : ℕ → ℝ := fun k ↦ ⟪s k, B k (s k)⟫_ℝ with hP_def
  set Q : ℕ → ℝ := fun k ↦ ⟪B k (s k), Gi (B k (s k))⟫_ℝ with hQ_def
  set σ : ℕ → ℝ := fun k ↦ ⟪G (s k), s k⟫_ℝ with hσ_def
  have hP : ∀ k, 0 < P k := fun k ↦ by
    simp only [P]
    rw [real_inner_comm]
    exact (hpd k).2 _ (hs k)
  have hBs0 : ∀ k, B k (s k) ≠ 0 := fun k h ↦ by
    have := hP k
    simp only [P, h, inner_zero_right] at this
    exact lt_irrefl _ this
  have hQ : ∀ k, 0 < Q k := fun k ↦ by
    have h := hν (B k (s k))
    have : 0 < ‖B k (s k)‖ ^ 2 := by
      have := norm_pos_iff.2 (hBs0 k)
      positivity
    simp only [Q]
    rw [real_inner_comm]
    have := inv_pos.2 hK0
    nlinarith
  have hσ : ∀ k, 0 < σ k := fun k ↦ by
    have h := hGμ (s k)
    have : 0 < ‖s k‖ ^ 2 := by
      have := norm_pos_iff.2 (hs k)
      positivity
    simp only [σ]
    nlinarith
  have hcs : ∀ k, P k ^ 2 ≤ σ k * Q k := fun k ↦ by
    have h := inner_map_sq_le_mul hG (fun z ↦ hG0 z) (s k) (Gi (B k (s k)))
    simp only [ContinuousLinearMap.coe_coe, hGGi] at h
    rw [hGs (s k) (Gi (B k (s k))), hGGi] at h
    exact h
  -- the weighted trace–determinant function and its decomposition (6.53)
  set ψ : ℕ → ℝ := fun k ↦ LinearMap.trace ℝ E ((Gi ∘L B k : E →L[ℝ] E) : E →ₗ[ℝ] E) -
    Real.log (LinearMap.det (B k : E →ₗ[ℝ] E)) with hψ_def
  have hψlow : ∀ k, Module.finrank ℝ E * (1 + Real.log K⁻¹) ≤ ψ k := fun k ↦
    finrank_mul_le_trace_comp_sub_log_det (hpd k).1 (hpd k).2 (inv_pos.2 hK0) hν
  set a : ℕ → ℝ := fun k ↦ Q k / P k with ha_def
  set w : ℕ → ℝ := fun k ↦ P k ^ 2 / (σ k * Q k) with hw_def
  set T : ℕ → ℝ := fun k ↦
    ⟪y k, Gi (y k)⟫_ℝ / ⟪y k, s k⟫_ℝ - 1 - Real.log (⟪y k, s k⟫_ℝ / σ k) with hT_def
  set u : ℕ → ℝ := fun k ↦ (a k - 1 - Real.log (a k)) - Real.log (w k) with hu_def
  have hstep : ∀ k, ψ (k + 1) = ψ k + T k - u k := fun k ↦ by
    have h := trace_comp_sub_log_det_bfgsUpdate (hpd k).1 (hpd k).2 Gi (hys k)
    simp only [ψ, T, u, a, w]
    rw [hB k, h, Real.log_div (hys k).ne' (hσ k).ne', Real.log_div (hQ k).ne' (hP k).ne',
      Real.log_div (pow_pos (hP k) 2).ne' (mul_pos (hσ k) (hQ k)).ne',
      Real.log_mul (hσ k).ne' (hQ k).ne', Real.log_pow]
    simp only [P, Q, σ]
    push_cast
    ring
  have hw1 : ∀ k, w k ≤ 1 := fun k ↦ by
    simp only [w]
    rw [div_le_one (mul_pos (hσ k) (hQ k))]
    exact hcs k
  have hwpos : ∀ k, 0 < w k := fun k ↦ div_pos (pow_pos (hP k) 2) (mul_pos (hσ k) (hQ k))
  have hapos : ∀ k, 0 < a k := fun k ↦ div_pos (hQ k) (hP k)
  have hpart1 : ∀ k, 0 ≤ a k - 1 - Real.log (a k) := fun k ↦ by
    have := Real.log_le_sub_one_of_pos (hapos k)
    linarith
  have hpart2 : ∀ k, 0 ≤ -Real.log (w k) := fun k ↦
    neg_nonneg.2 (Real.log_nonpos (hwpos k).le (hw1 k))
  have hu0 : ∀ k, 0 ≤ u k := fun k ↦ by
    have := hpart1 k
    have := hpart2 k
    simp only [u]
    linarith
  -- the first term of (6.53) is quadratic in the secant error
  have hη0 : Tendsto (fun k ↦ |η k|) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hη.tendsto_atTop_zero
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h
    exact h
  set C := 2 * ‖Gi‖ / μ with hC
  have hT : ∀ᶠ k in atTop, T k ≤ C * η k ^ 2 := by
    filter_upwards [hyG, hη0.eventually (gt_mem_nhds (half_pos hμ))] with k hk hk2
    set e := y k - G (s k) with he_def
    have hyk : y k = G (s k) + e := by rw [he_def]; abel
    have hY : ⟪y k, Gi (y k)⟫_ℝ = σ k + 2 * ⟪e, s k⟫_ℝ + ⟪e, Gi e⟫_ℝ := by
      have h1 : ⟪G (s k), Gi e⟫_ℝ = ⟪e, s k⟫_ℝ := by rw [hGs, hGGi, real_inner_comm]
      rw [hyk, map_add, hGiG, inner_add_left, inner_add_right, inner_add_right, h1]
      simp only [σ]
      ring
    have hτ : ⟪y k, s k⟫_ℝ = σ k + ⟪e, s k⟫_ℝ := by
      rw [hyk, inner_add_left]
    have hs2 : 0 < ‖s k‖ ^ 2 := by
      have := norm_pos_iff.2 (hs k)
      positivity
    have he1 : |⟪e, s k⟫_ℝ| ≤ |η k| * ‖s k‖ ^ 2 := by
      calc |⟪e, s k⟫_ℝ| ≤ ‖e‖ * ‖s k‖ := abs_real_inner_le_norm _ _
        _ ≤ (|η k| * ‖s k‖) * ‖s k‖ := by
          gcongr
          exact hk.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
        _ = |η k| * ‖s k‖ ^ 2 := by ring
    have he2 : ⟪e, Gi e⟫_ℝ ≤ ‖Gi‖ * η k ^ 2 * ‖s k‖ ^ 2 := by
      have h1 : ‖e‖ ^ 2 ≤ η k ^ 2 * ‖s k‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hk 2
      rw [real_inner_comm]
      calc ⟪Gi e, e⟫_ℝ ≤ ‖Gi‖ * ‖e‖ ^ 2 := hGinorm e
        _ ≤ ‖Gi‖ * (η k ^ 2 * ‖s k‖ ^ 2) := by gcongr
        _ = ‖Gi‖ * η k ^ 2 * ‖s k‖ ^ 2 := by ring
    have he3 : 0 ≤ ⟪e, Gi e⟫_ℝ := by
      rw [real_inner_comm]
      exact le_trans (by positivity) (hν e)
    have hσs : μ * ‖s k‖ ^ 2 ≤ σ k := hGμ _
    have hτlow : μ / 2 * ‖s k‖ ^ 2 ≤ ⟪y k, s k⟫_ℝ := by
      rw [hτ]
      nlinarith [(abs_le.1 he1).1, hk2]
    have hτpos := hys k
    have hlog : 1 - σ k / ⟪y k, s k⟫_ℝ ≤ Real.log (⟪y k, s k⟫_ℝ / σ k) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos hτpos (hσ k))
      rwa [inv_div] at this
    have hT1 : T k ≤ ⟪e, Gi e⟫_ℝ / ⟪y k, s k⟫_ℝ := by
      simp only [T]
      have e1 : ⟪y k, Gi (y k)⟫_ℝ / ⟪y k, s k⟫_ℝ - 1 - (1 - σ k / ⟪y k, s k⟫_ℝ) =
          ⟪e, Gi e⟫_ℝ / ⟪y k, s k⟫_ℝ := by
        rw [hY]
        field_simp
        rw [hτ]
        ring
      linarith
    have hT2 : ⟪e, Gi e⟫_ℝ / ⟪y k, s k⟫_ℝ ≤ (‖Gi‖ * η k ^ 2 * ‖s k‖ ^ 2) / (μ / 2 * ‖s k‖ ^ 2) :=
      div_le_div₀ (by positivity) he2 (by positivity) hτlow
    have e2 : (‖Gi‖ * η k ^ 2 * ‖s k‖ ^ 2) / (μ / 2 * ‖s k‖ ^ 2) = C * η k ^ 2 := by
      have : ‖s k‖ ≠ 0 := norm_ne_zero_iff.2 (hs k)
      simp only [C]
      field_simp
    linarith
  -- summability of the nonnegative terms
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hT
  have hη' : Summable fun i ↦ η (i + N0) ^ 2 := (summable_nat_add_iff N0).2 hη
  have htel : ∀ n, ψ (n + N0) = ψ N0 + ∑ i ∈ Finset.range n, (T (i + N0) - u (i + N0)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, show n + 1 + N0 = n + N0 + 1 by ring, hstep, ih]
      ring
  have hsumN : ∀ n, ∑ i ∈ Finset.range n, u (i + N0) ≤
      ψ N0 - Module.finrank ℝ E * (1 + Real.log K⁻¹) + C * ∑' i, η (i + N0) ^ 2 := by
    intro n
    have h1 := htel n
    have h2 := hψlow (n + N0)
    have h3 : ∑ i ∈ Finset.range n, T (i + N0) ≤ C * ∑ i ∈ Finset.range n, η (i + N0) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hN0 (i + N0) (Nat.le_add_left N0 i)
    have h4 : ∑ i ∈ Finset.range n, η (i + N0) ^ 2 ≤ ∑' i, η (i + N0) ^ 2 :=
      hη'.sum_le_tsum _ fun i _ ↦ sq_nonneg _
    have hC0 : 0 ≤ C := by positivity
    rw [Finset.sum_sub_distrib] at h1
    nlinarith [mul_le_mul_of_nonneg_left h4 hC0]
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N0).1
      (summable_of_sum_range_le (fun i ↦ hu0 _) hsumN).tendsto_atTop_zero
  -- `a k → 1` and `w k → 1`, NW's (6.61)
  have hlim1 : Tendsto (fun k ↦ a k - 1 - Real.log (a k)) atTop (𝓝 0) :=
    squeeze_zero hpart1 (fun k ↦ by have := hpart2 k; simp only [u] at hu0 ⊢; linarith) hu_lim
  have hlim2 : Tendsto (fun k ↦ -Real.log (w k)) atTop (𝓝 0) :=
    squeeze_zero hpart2 (fun k ↦ by have := hpart1 k; simp only [u]; linarith) hu_lim
  have ha : Tendsto a atTop (𝓝 1) := by
    have hsq : ∀ k, (Real.sqrt (a k) - 1) ^ 2 ≤ a k - 1 - Real.log (a k) := fun k ↦ by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (hapos k))
      rw [Real.log_sqrt (hapos k).le] at h1
      have h2 := Real.sq_sqrt (hapos k).le
      nlinarith
    have h1 : Tendsto (fun k ↦ (Real.sqrt (a k) - 1) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ sq_nonneg _) hsq hlim1
    have h2 : Tendsto (fun k ↦ |Real.sqrt (a k) - 1|) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
    have h3 : Tendsto (fun k ↦ Real.sqrt (a k)) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Real.norm_eq_abs] using h2
    have h4 := h3.pow 2
    simp only [one_pow] at h4
    refine h4.congr fun k ↦ ?_
    exact Real.sq_sqrt (hapos k).le
  have hw : Tendsto w atTop (𝓝 1) := by
    have h1 : Tendsto (fun k ↦ Real.exp (Real.log (w k))) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp (by simpa using hlim2.neg)
    rw [Real.exp_zero] at h1
    exact h1.congr fun k ↦ Real.exp_log (hwpos k)
  -- the Dennis–Moré quotient in the `G⁻¹`-norm, NW's last display
  have hρ : ∀ k, ⟪Gi ((B k - G) (s k)), (B k - G) (s k)⟫_ℝ =
      σ k * (a k ^ 2 * w k - 2 * (a k * w k) + 1) := fun k ↦ by
    have h1 : ⟪Gi (B k (s k)), G (s k)⟫_ℝ = P k := by
      rw [← hGs, hGGi, real_inner_comm]
    have h2 : ⟪Gi ((B k - G) (s k)), (B k - G) (s k)⟫_ℝ = Q k - 2 * P k + σ k := by
      rw [sub_apply, map_sub, hGiG, inner_sub_left, inner_sub_right, inner_sub_right, h1,
        real_inner_comm (B k (s k)) (Gi (B k (s k))), real_inner_comm (G (s k)) (s k)]
      simp only [P, Q, σ]
      ring
    rw [h2]
    have := hσ k
    have := hP k
    have := hQ k
    simp only [a, w]
    field_simp
  have hρlim : Tendsto (fun k ↦ a k ^ 2 * w k - 2 * (a k * w k) + 1) atTop (𝓝 0) := by
    have := (((ha.pow 2).mul hw).sub ((ha.mul hw).const_mul 2)).add_const 1
    norm_num at this
    exact this
  -- conclusion
  rw [isLittleO_iff]
  intro c hc
  have hc2 : 0 < c ^ 2 / K ^ 2 := by positivity
  filter_upwards [hρlim.eventually (gt_mem_nhds hc2)] with k hk
  set v := (B k - G) (s k)
  have h1 := hGiw v
  have h2 := hρ k
  have hσK : σ k ≤ K * ‖s k‖ ^ 2 := by simpa using hGle (s k)
  have hρ0 : 0 ≤ a k ^ 2 * w k - 2 * (a k * w k) + 1 := by
    have h3 : 0 ≤ ⟪Gi v, v⟫_ℝ := by
      have := hν v
      exact le_trans (by positivity) this
    rw [h2] at h3
    exact nonneg_of_mul_nonneg_right (by linarith) (hσ k)
  have h4 : ‖v‖ ^ 2 ≤ (c * ‖s k‖) ^ 2 := by
    calc ‖v‖ ^ 2 ≤ K * ⟪Gi v, v⟫_ℝ := h1
      _ = K * (σ k * (a k ^ 2 * w k - 2 * (a k * w k) + 1)) := by rw [h2]
      _ ≤ K * (K * ‖s k‖ ^ 2 * (c ^ 2 / K ^ 2)) := by gcongr
      _ = (c * ‖s k‖) ^ 2 := by field_simp
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 h4

end Core

/-! ### Superlinear convergence of BFGS -/

section Superlinear

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **The secant error near a point where the Hessian is Lipschitz** ([NW, (6.54)][NW] before the
change of variables): if `f'` has the derivative `Hs y` at every `y ∈ ball x⋆ ρ` and
`‖Hs y - Hs x⋆‖ ≤ L ‖y - x⋆‖` there (NW's Assumption 6.2), then for `a, b ∈ ball x⋆ ρ`,
`‖f' b - f' a - Hs x⋆ (b - a)‖ ≤ |L| max (‖a - x⋆‖, ‖b - x⋆‖) ‖b - a‖`. -/
theorem norm_sub_sub_apply_le_of_norm_sub_le {f' : E → E} {Hs : E → E →L[ℝ] E} {xs a b : E}
    {ρ L : ℝ} (hHs : ∀ y ∈ ball xs ρ, HasFDerivAt f' (Hs y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖Hs y - Hs xs‖ ≤ L * ‖y - xs‖) (ha : a ∈ ball xs ρ)
    (hb : b ∈ ball xs ρ) :
    ‖f' b - f' a - Hs xs (b - a)‖ ≤ |L| * max ‖a - xs‖ ‖b - xs‖ * ‖b - a‖ := by
  set r := max ‖a - xs‖ ‖b - xs‖
  have hseg : segment ℝ a b ⊆ ball xs ρ := (convex_ball xs ρ).segment_subset ha hb
  have hseg' : segment ℝ a b ⊆ closedBall xs r := (convex_closedBall xs r).segment_subset
    (by rw [mem_closedBall, dist_eq_norm]; exact le_max_left _ _)
    (by rw [mem_closedBall, dist_eq_norm]; exact le_max_right _ _)
  have h := (convex_segment a b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z ↦ f' z - Hs xs z) (f' := fun z ↦ Hs z - Hs xs)
    (C := |L| * r)
    (fun z hz ↦ ((hHs z (hseg hz)).sub (Hs xs).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz ↦ by
      have h2 : ‖z - xs‖ ≤ r := by
        have := hseg' hz
        rwa [mem_closedBall, dist_eq_norm] at this
      calc ‖Hs z - Hs xs‖ ≤ L * ‖z - xs‖ := hL z (hseg hz)
        _ ≤ |L| * ‖z - xs‖ := mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)
        _ ≤ |L| * r := by gcongr)
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  have e : f' b - f' a - Hs xs (b - a) = (f' b - Hs xs b) - (f' a - Hs xs a) := by
    rw [map_sub]
    abel
  rw [e]
  exact h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Square-summable distances `∑ ‖x k - x⋆‖² < ∞` imply `x k → x⋆`. -/
theorem tendsto_of_summable_norm_sub_sq {x : ℕ → E} {xs : E}
    (h : Summable fun k ↦ ‖x k - xs‖ ^ 2) : Tendsto x atTop (𝓝 xs) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h.tendsto_atTop_zero
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h1

/-- **The BFGS directions satisfy the Dennis–Moré condition** (NW's (3.35), the main step of
[NW, Theorem 6.6][NW]): let `f` have the gradient `f'` on `ball x⋆ ρ`, let `f'` have the
derivative `Hs y` there with `‖Hs y - Hs x⋆‖ ≤ L ‖y - x⋆‖` (NW's Assumption 6.2) and
`μ ‖z‖² ≤ ⟪Hs x⋆ z, z⟫` (`μ > 0`). Let `x k` be generated by BFGS from a symmetric positive
definite `B 0` with Wolfe steps `α k > 0` (`c₂ < 1`), with `∑ ‖x k - x⋆‖² < ∞` (so
`x k → x⋆`). Then `f' (x k) + Hs x⋆ (p k) = o(‖p k‖)`. NW assume (6.52),
`∑ ‖x k - x⋆‖ < ∞`; the proof uses only square-summability
(`ConvexAnalysis.bfgs_isLittleO_of_summable_sq`). The step lengths are arbitrary. -/
theorem bfgs_isLittleO_add_apply {f : E → ℝ} {f' : E → E} {Hs : E → E →L[ℝ] E} {xs : E}
    {ρ L μ c₁ c₂ : ℝ} {x p : ℕ → E} {α : ℕ → ℝ} {B : ℕ → E →L[ℝ] E} (hρ : 0 < ρ)
    (hf : ∀ y ∈ ball xs ρ, HasGradientAt f (f' y) y)
    (hHs : ∀ y ∈ ball xs ρ, HasFDerivAt f' (Hs y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖Hs y - Hs xs‖ ≤ L * ‖y - xs‖) (hμ : 0 < μ)
    (hGμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪Hs xs z, z⟫_ℝ)
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ)
    (hB : ∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (f' (x (k + 1)) - f' (x k)))
    (hp : ∀ k, B k (p k) = -f' (x k)) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k))
    (hc₂ : c₂ < 1) (hsum : Summable fun k ↦ ‖x k - xs‖ ^ 2) :
    (fun k ↦ f' (x k) + Hs xs (p k)) =o[atTop] p := by
  have hlim := tendsto_of_summable_norm_sub_sq hsum
  have hrun := bfgs_isSymmetric_and_pos hB0 hB0pd hB hp hx hα hW hc₂
  have hp0 : ∀ k, f' (x k) = 0 → p k = 0 := fun k hk ↦ by
    by_contra hpk
    have h := (hrun k).2.1 _ hpk
    rw [hp k, hk, neg_zero, inner_zero_left] at h
    exact lt_irrefl _ h
  by_cases hz : ∃ K, f' (x K) = 0
  · -- the method is stationary from a zero gradient on
    obtain ⟨K, hK⟩ := hz
    have hstat : ∀ n, x (K + n) = x K := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [← add_assoc, hx, hp0 _ (by rw [ih]; exact hK), smul_zero, add_zero, ih]
    refine (isLittleO_zero p atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop K] with k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 : f' (x (K + n)) = 0 := by rw [hstat n]; exact hK
    rw [h1, hp0 _ h1, map_zero, add_zero]
  push Not at hz
  have hpk : ∀ k, p k ≠ 0 := fun k h ↦ hz k (by rw [← neg_eq_zero, ← hp k, h, map_zero])
  have hs_eq : ∀ k, x (k + 1) - x k = α k • p k := fun k ↦ by rw [hx k, add_sub_cancel_left]
  have hs : ∀ k, x (k + 1) - x k ≠ 0 := fun k ↦ by
    rw [hs_eq]
    exact smul_ne_zero (hα k).ne' (hpk k)
  have hys : ∀ k, 0 < ⟪f' (x (k + 1)) - f' (x k), x (k + 1) - x k⟫_ℝ := fun k ↦ by
    have h := ((hW k).inner_sub_smul_pos (hα k) hc₂ ((hrun k).2.2.2 (hz k))).2
    rwa [← hx k, ← hs_eq] at h
  have hsym : (Hs xs : E →ₗ[ℝ] E).IsSymmetric :=
    isSymmetric_of_hasFDerivAt_gradient (Filter.eventually_of_mem (ball_mem_nhds xs hρ) hf)
      (hHs xs (mem_ball_self hρ))
  -- the secant errors
  have hsum1 : Summable fun k ↦ ‖x (k + 1) - xs‖ ^ 2 := (summable_nat_add_iff 1).2 hsum
  have hη : Summable fun k ↦ (|L| * max ‖x k - xs‖ ‖x (k + 1) - xs‖) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      ((hsum.add hsum1).mul_left (L ^ 2))
    have hm : max ‖x k - xs‖ ‖x (k + 1) - xs‖ ^ 2 ≤ ‖x k - xs‖ ^ 2 + ‖x (k + 1) - xs‖ ^ 2 := by
      rcases max_cases ‖x k - xs‖ ‖x (k + 1) - xs‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
        nlinarith [sq_nonneg ‖x k - xs‖, sq_nonneg ‖x (k + 1) - xs‖]
    rw [mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg L)
  have hyG : ∀ᶠ k in atTop, ‖f' (x (k + 1)) - f' (x k) - Hs xs (x (k + 1) - x k)‖ ≤
      |L| * max ‖x k - xs‖ ‖x (k + 1) - xs‖ * ‖x (k + 1) - x k‖ := by
    filter_upwards [hlim.eventually (ball_mem_nhds xs hρ),
      ((tendsto_add_atTop_iff_nat 1).2 hlim).eventually (ball_mem_nhds xs hρ)] with k h1 h2
    exact norm_sub_sub_apply_le_of_norm_sub_le hHs hL h1 h2
  have hDM := bfgs_isLittleO_of_summable_sq hB0 hB0pd hB hys hsym hμ hGμ hη hyG
  -- from the steps `s k = α k p k` to the directions
  have hDMp : (fun k ↦ (B k - Hs xs) (p k)) =o[atTop] p := by
    rw [isLittleO_iff] at hDM ⊢
    intro c hc
    filter_upwards [hDM hc] with k hk
    rw [hs_eq, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (hα k).le] at hk
    have := hα k
    nlinarith [norm_nonneg ((B k - Hs xs) (p k)), norm_nonneg (p k)]
  have e : (fun k ↦ f' (x k) + Hs xs (p k)) = fun k ↦ -((B k - Hs xs) (p k)) := by
    funext k
    rw [sub_apply, hp k]
    abel
  rw [e]
  exact hDMp.neg_left

/-- **Superlinear convergence of BFGS with eventually unit steps** ([NW, Theorem 6.6][NW] with the
unit steps made explicit): under the hypotheses of `ConvexAnalysis.bfgs_isLittleO_add_apply` and
`f' x⋆ = 0`, if `α k = 1` for all large `k`, then `x (k + 1) - x⋆ = o(‖x k - x⋆‖)`. -/
theorem bfgs_isLittleO_sub_of_eventually_eq_one {f : E → ℝ} {f' : E → E}
    {Hs : E → E →L[ℝ] E} {xs : E} {ρ L μ c₁ c₂ : ℝ} {x p : ℕ → E} {α : ℕ → ℝ}
    {B : ℕ → E →L[ℝ] E} (hρ : 0 < ρ) (hf : ∀ y ∈ ball xs ρ, HasGradientAt f (f' y) y)
    (hHs : ∀ y ∈ ball xs ρ, HasFDerivAt f' (Hs y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖Hs y - Hs xs‖ ≤ L * ‖y - xs‖) (hμ : 0 < μ)
    (hGμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪Hs xs z, z⟫_ℝ) (hxs : f' xs = 0)
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ)
    (hB : ∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (f' (x (k + 1)) - f' (x k)))
    (hp : ∀ k, B k (p k) = -f' (x k)) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k))
    (hc₂ : c₂ < 1) (hsum : Summable fun k ↦ ‖x k - xs‖ ^ 2) (hone : ∀ᶠ k in atTop, α k = 1) :
    (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs :=
  isLittleO_sub_of_eventually_eq_add (hHs xs (mem_ball_self hρ)) hμ hGμ hxs
    (tendsto_of_summable_norm_sub_sq hsum)
    (bfgs_isLittleO_add_apply hρ hf hHs hL hμ hGμ hB0 hB0pd hB hp hx hα hW hc₂ hsum)
    (by filter_upwards [hone] with k hk; rw [hx k, hk, one_smul])

/-- **Superlinear convergence of BFGS** [NW, Theorem 6.6][NW]: let `f` have the gradient `f'` on
`ball x⋆ ρ`, `f' x⋆ = 0`, let `f'` have the derivative `Hs y` there with
`‖Hs y - Hs x⋆‖ ≤ L ‖y - x⋆‖` (NW's Assumption 6.2) and `μ ‖z‖² ≤ ⟪Hs x⋆ z, z⟫` (`μ > 0`). Let
`x k` be generated by BFGS from a symmetric positive definite `B 0` with Wolfe steps `α k > 0`,
`0 ≤ c₁ < 1/2`, `0 < c₂ < 1`, chosen by a line search that takes the unit step whenever it
satisfies the Wolfe conditions, at least for all large `k`. If `∑ ‖x k - x⋆‖² < ∞`, then
`α k = 1` for all large `k` and `x (k + 1) - x⋆ = o(‖x k - x⋆‖)`.

NW state the theorem for the iterates of their Algorithm 6.1, whose line search finds any Wolfe
step with `0 < c₁ < c₂ < 1`, and assume `∑ ‖x k - x⋆‖ < ∞` (6.52). As stated it is false: the
last line of NW's proof needs the unit steps. A Wolfe line search may choose other steps
(`ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_wolfeConditions`), and for `c₁ > 1/2` no line
search gives superlinear convergence (`ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_half_lt`,
`ConvexAnalysis.not_isLittleO_of_armijoCondition_sq`), even one that tries the unit step first
as NW recommend for implementations. NW's statement also needs `∇²f x⋆` positive definite, which
the assumption that `x⋆` is a minimizer does not give, even with unit steps
(`ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_quartic`). Square-summability is what the
proof uses; since superlinear convergence implies (6.52), it covers no further runs. -/
theorem bfgs_isLittleO_sub {f : E → ℝ} {f' : E → E} {Hs : E → E →L[ℝ] E} {xs : E}
    {ρ L μ c₁ c₂ : ℝ} {x p : ℕ → E} {α : ℕ → ℝ} {B : ℕ → E →L[ℝ] E} (hρ : 0 < ρ)
    (hf : ∀ y ∈ ball xs ρ, HasGradientAt f (f' y) y)
    (hHs : ∀ y ∈ ball xs ρ, HasFDerivAt f' (Hs y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖Hs y - Hs xs‖ ≤ L * ‖y - xs‖) (hμ : 0 < μ)
    (hGμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪Hs xs z, z⟫_ℝ) (hxs : f' xs = 0)
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ)
    (hB : ∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (f' (x (k + 1)) - f' (x k)))
    (hp : ∀ k, B k (p k) = -f' (x k)) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k))
    (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ < 1 / 2) (hc₂0 : 0 < c₂) (hc₂ : c₂ < 1)
    (hone : ∀ᶠ k in atTop, WolfeConditions f f' c₁ c₂ (x k) (p k) 1 → α k = 1)
    (hsum : Summable fun k ↦ ‖x k - xs‖ ^ 2) :
    (∀ᶠ k in atTop, α k = 1) ∧ (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs := by
  have hlim := tendsto_of_summable_norm_sub_sq hsum
  have hres := bfgs_isLittleO_add_apply hρ hf hHs hL hμ hGμ hB0 hB0pd hB hp hx hα hW hc₂ hsum
  have h1 : ∀ᶠ k in atTop, α k = 1 := by
    filter_upwards [eventually_wolfeConditions_one
      (Filter.eventually_of_mem (ball_mem_nhds xs hρ) hf) (hHs xs (mem_ball_self hρ)) hμ hGμ hxs
      hlim hres hc₁0 hc₁ hc₂0, hone] with k hk h
    exact h hk
  exact ⟨h1, bfgs_isLittleO_sub_of_eventually_eq_one hρ hf hHs hL hμ hGμ hxs hB0 hB0pd hB hp hx
    hα hW hc₂ hsum h1⟩

/-- **Superlinear convergence of BFGS under NW's condition (6.52)**, `∑ ‖x k - x⋆‖ < ∞`: the
form of [NW, Theorem 6.6][NW] with NW's summability hypothesis, a special case of
`ConvexAnalysis.bfgs_isLittleO_sub`. -/
theorem bfgs_isLittleO_sub_of_summable {f : E → ℝ} {f' : E → E} {Hs : E → E →L[ℝ] E} {xs : E}
    {ρ L μ c₁ c₂ : ℝ} {x p : ℕ → E} {α : ℕ → ℝ} {B : ℕ → E →L[ℝ] E} (hρ : 0 < ρ)
    (hf : ∀ y ∈ ball xs ρ, HasGradientAt f (f' y) y)
    (hHs : ∀ y ∈ ball xs ρ, HasFDerivAt f' (Hs y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖Hs y - Hs xs‖ ≤ L * ‖y - xs‖) (hμ : 0 < μ)
    (hGμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪Hs xs z, z⟫_ℝ) (hxs : f' xs = 0)
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ)
    (hB : ∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (f' (x (k + 1)) - f' (x k)))
    (hp : ∀ k, B k (p k) = -f' (x k)) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k))
    (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ < 1 / 2) (hc₂0 : 0 < c₂) (hc₂ : c₂ < 1)
    (hone : ∀ᶠ k in atTop, WolfeConditions f f' c₁ c₂ (x k) (p k) 1 → α k = 1)
    (hsum : Summable fun k ↦ ‖x k - xs‖) :
    (∀ᶠ k in atTop, α k = 1) ∧ (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs := by
  refine bfgs_isLittleO_sub hρ hf hHs hL hμ hGμ hxs hB0 hB0pd hB hp hx hα hW hc₁0 hc₁ hc₂0 hc₂
    hone ?_
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [hsum.tendsto_atTop_zero.eventually (ge_mem_nhds one_pos)] with k hk
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_left (norm_nonneg _) hk

end Superlinear

/-! ### Counterexamples to NW's Theorem 6.6 as stated -/

section Counterexample

/-- A sequence with `x (k + 1) = r x k`, `r > 0`, and `x k ≠ 0` is not superlinearly
convergent to `0`. -/
theorem not_isLittleO_of_ratio {x : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hx : ∀ k, x (k + 1) - 0 = r * (x k - 0)) (hne : ∀ k, x k ≠ 0) :
    ¬ (fun k ↦ x (k + 1) - 0) =o[atTop] fun k ↦ x k - 0 := by
  intro ho
  obtain ⟨k, hk⟩ := (ho.def (half_pos hr)).exists
  rw [hx k, norm_mul, Real.norm_of_nonneg hr.le] at hk
  have := norm_pos_iff.2 (sub_ne_zero.2 (hne k))
  nlinarith

/-- **An Armijo step for `x²` cannot shrink the iterate by more than the factor `2 c₁ - 1`**: if
`c₁ ≤ 1` and the step `α` along `p` satisfies the Armijo condition for `f x = x²` at `x`, then
`(2 c₁ - 1) |x| ≤ |x + α p|`, whatever the direction `p`. -/
theorem abs_add_smul_ge_of_armijoCondition_sq {c₁ x p α : ℝ} (hc₁ : c₁ ≤ 1)
    (h : ArmijoCondition (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) c₁ x p α) :
    (2 * c₁ - 1) * |x| ≤ |x + α • p| := by
  simp only [ArmijoCondition, Real.inner_apply, smul_eq_mul] at h
  set t := α * p
  have h' : t * (t - 2 * (c₁ - 1) * x) ≤ 0 := by nlinarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have ht : 2 * (c₁ - 1) * x ≤ t := by
      by_contra hlt
      push Not at hlt
      have : t < 0 := lt_of_lt_of_le hlt (by nlinarith)
      nlinarith
    exact (by linarith : (2 * c₁ - 1) * x ≤ x + t).trans (le_abs_self _)
  · rw [abs_of_nonpos hx]
    have ht : t ≤ 2 * (c₁ - 1) * x := by
      by_contra hlt
      push Not at hlt
      have : 0 < t := lt_of_le_of_lt (by nlinarith) hlt
      nlinarith
    exact (by linarith : (2 * c₁ - 1) * -x ≤ -(x + t)).trans (neg_le_abs _)

/-- **No line search with `c₁ > 1/2` converges superlinearly on `x²`**: if every step of a run
`x (k + 1) = x k + α k p k` satisfies the Armijo condition for `f x = x²` with
`1/2 < c₁ ≤ 1` and `x 0 ≠ 0`, then `x (k + 1)` is not `o(|x k|)`. NW's Theorem 6.6 allows any
`0 < c₁ < c₂ < 1` ([NW, (3.6)][NW]), so it fails for `c₁ > 1/2`
(`ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_half_lt`). -/
theorem not_isLittleO_of_armijoCondition_sq {c₁ : ℝ} {x p α : ℕ → ℝ} (hc₁ : 1 / 2 < c₁)
    (hc₁' : c₁ ≤ 1) (hx0 : x 0 ≠ 0) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (h : ∀ k, ArmijoCondition (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) c₁ (x k) (p k) (α k)) :
    ¬ (fun k ↦ x (k + 1)) =o[atTop] x := by
  have hstep : ∀ k, (2 * c₁ - 1) * |x k| ≤ |x (k + 1)| := fun k ↦ by
    rw [hx k]
    exact abs_add_smul_ge_of_armijoCondition_sq hc₁' (h k)
  have hne : ∀ k, x k ≠ 0 := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k ih =>
      intro h0
      have := hstep k
      rw [h0, abs_zero] at this
      have : 0 < (2 * c₁ - 1) * |x k| := mul_pos (by linarith) (abs_pos.2 ih)
      linarith
  intro ho
  have hc : 0 < (2 * c₁ - 1) / 2 := by linarith
  obtain ⟨k, hk⟩ := (ho.def hc).exists
  have h1 := hstep k
  have h2 : 0 < |x k| := abs_pos.2 (hne k)
  simp only [Real.norm_eq_abs] at hk
  nlinarith

/-- In one dimension, the BFGS update of `c` along `s ≠ 0` is the secant slope `y / s`. -/
theorem bfgsUpdate_smul_id_real (c : ℝ) {s y : ℝ} (hs : s ≠ 0) :
    bfgsUpdate (c • ContinuousLinearMap.id ℝ ℝ) s y = (y / s) • ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext_ring ?_
  simp only [bfgsUpdate_apply, smul_apply, ContinuousLinearMap.id_apply, Real.inner_apply,
    smul_eq_mul]
  rcases eq_or_ne y 0 with rfl | hy
  · field_simp
    ring
  · field_simp
    ring

/-- The run `x k = 2⁻ᵏ`, `p k = -x k`, `α k = 1/2` for `x²` satisfies the Armijo condition with
`c₁ = 3/4`; hence it does not converge superlinearly. -/
private theorem not_isLittleO_half_pow :
    ¬ (fun k ↦ (1 / 2 : ℝ) ^ (k + 1) - 0) =o[atTop] fun k ↦ (1 / 2 : ℝ) ^ k - 0 := by
  have hpos : ∀ k, 0 < (1 / 2 : ℝ) ^ k := fun k ↦ pow_pos (by norm_num) k
  simp only [sub_zero]
  exact not_isLittleO_of_armijoCondition_sq (c₁ := 3 / 4) (p := fun k ↦ -(1 / 2 : ℝ) ^ k)
    (α := fun _ ↦ 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun k ↦ by rw [pow_succ, smul_eq_mul]; ring)
    (fun k ↦ by
      have := hpos k
      simp only [ArmijoCondition, Real.inner_apply, smul_eq_mul]
      nlinarith)

/-- The BFGS run for `x²` with `B k = 2`, `p k = -x k`, `α k = 1/2`, `x k = 2⁻ᵏ`. -/
private theorem bfgs_half_run :
    ((((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).IsSymmetric) ∧
    (∀ z : ℝ, z ≠ 0 → 0 < ⟪((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) z, z⟫_ℝ) ∧
    (∀ k, (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ = bfgsUpdate ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      ((1 / 2 : ℝ) ^ (k + 1) - (1 / 2) ^ k) (2 * (1 / 2 : ℝ) ^ (k + 1) - 2 * (1 / 2) ^ k)) ∧
    (∀ k, ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (-(1 / 2 : ℝ) ^ k) = -(2 * (1 / 2) ^ k)) ∧
    (∀ k, (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k + (1 / 2 : ℝ) • -(1 / 2 : ℝ) ^ k) ∧
    Summable (fun k ↦ ‖(1 / 2 : ℝ) ^ k - 0‖) := by
  have hpos : ∀ k, 0 < (1 / 2 : ℝ) ^ k := fun k ↦ pow_pos (by norm_num) k
  refine ⟨fun u v ↦ ?_, fun z hz ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, smul_apply, ContinuousLinearMap.id_apply,
      Real.inner_apply, smul_eq_mul]
    ring
  · simp only [smul_apply, ContinuousLinearMap.id_apply, Real.inner_apply, smul_eq_mul]
    nlinarith [mul_self_pos.2 hz]
  · have hs : (1 / 2 : ℝ) ^ (k + 1) - (1 / 2) ^ k ≠ 0 := by
      rw [pow_succ]
      nlinarith [hpos k]
    rw [bfgsUpdate_smul_id_real 2 hs]
    congr 1
    field_simp
  · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  · rw [pow_succ, smul_eq_mul]
    ring
  · simp only [sub_zero, Real.norm_eq_abs, abs_pow]
    norm_num

/-- **NW's Theorem 6.6 fails for Wolfe steps that are not unit steps** (a counterexample to
[NW, Theorem 6.6][NW] as stated): for `f x = x²` on `ℝ` (gradient `2 x`, constant Hessian `2`,
minimizer `0`), BFGS runs with Wolfe steps for `(c₁, c₂) = (1/4, 1/2)` and NW's (6.52) need not
converge superlinearly. The run `B k = 2`, `p k = -x k`, `α k = 1/2`, `x k = 2⁻ᵏ` satisfies all
hypotheses of `ConvexAnalysis.bfgs_isLittleO_sub` except that the line search takes the unit
step when it is a Wolfe step. -/
theorem not_forall_bfgs_isLittleO_sub_of_wolfeConditions :
    ¬ ∀ (x p α : ℕ → ℝ) (B : ℕ → ℝ →L[ℝ] ℝ), (B 0 : ℝ →ₗ[ℝ] ℝ).IsSymmetric →
      (∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ) →
      (∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (2 * x (k + 1) - 2 * x k)) →
      (∀ k, B k (p k) = -(2 * x k)) → (∀ k, x (k + 1) = x k + α k • p k) → (∀ k, 0 < α k) →
      (∀ k, WolfeConditions (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) (1 / 4) (1 / 2) (x k) (p k)
        (α k)) →
      Summable (fun k ↦ ‖x k - 0‖) → (fun k ↦ x (k + 1) - 0) =o[atTop] fun k ↦ x k - 0 := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bfgs_half_run
  refine not_isLittleO_half_pow (h (fun k ↦ (1 / 2 : ℝ) ^ k) (fun k ↦ -(1 / 2 : ℝ) ^ k)
    (fun _ ↦ 1 / 2) (fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) h1 h2 h3 h4 h5
    (fun _ ↦ by norm_num) (fun k ↦ ?_) h6)
  have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k
  refine ⟨?_, ?_⟩ <;> simp only [ArmijoCondition, Real.inner_apply, smul_eq_mul] <;> nlinarith

/-- **NW's Theorem 6.6 fails for `c₁ > 1/2`, even if the unit step is tried first** (a
counterexample to [NW, Theorem 6.6][NW] as stated, whose Wolfe conditions allow
`0 < c₁ < c₂ < 1`): for `f x = x²` on `ℝ` and `(c₁, c₂) = (3/4, 7/8)`, the run of
`ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_wolfeConditions` satisfies all hypotheses of
`ConvexAnalysis.bfgs_isLittleO_sub` except `c₁ < 1/2`, including that the unit step is taken
whenever it is a Wolfe step (it never is: the unit step `x + p = 0` violates the Armijo
condition), and converges only linearly. By `ConvexAnalysis.not_isLittleO_of_armijoCondition_sq`
no run with `c₁ > 1/2` converges superlinearly on `x²`. -/
theorem not_forall_bfgs_isLittleO_sub_of_half_lt :
    ¬ ∀ (x p α : ℕ → ℝ) (B : ℕ → ℝ →L[ℝ] ℝ), (B 0 : ℝ →ₗ[ℝ] ℝ).IsSymmetric →
      (∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ) →
      (∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (2 * x (k + 1) - 2 * x k)) →
      (∀ k, B k (p k) = -(2 * x k)) → (∀ k, x (k + 1) = x k + α k • p k) → (∀ k, 0 < α k) →
      (∀ k, WolfeConditions (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) (3 / 4) (7 / 8) (x k) (p k)
        (α k)) →
      (∀ k, WolfeConditions (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) (3 / 4) (7 / 8) (x k) (p k) 1 →
        α k = 1) →
      Summable (fun k ↦ ‖x k - 0‖) → (fun k ↦ x (k + 1) - 0) =o[atTop] fun k ↦ x k - 0 := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bfgs_half_run
  refine not_isLittleO_half_pow (h (fun k ↦ (1 / 2 : ℝ) ^ k) (fun k ↦ -(1 / 2 : ℝ) ^ k)
    (fun _ ↦ 1 / 2) (fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) h1 h2 h3 h4 h5
    (fun _ ↦ by norm_num) (fun k ↦ ?_) (fun k hk ↦ ?_) h6)
  · have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k
    refine ⟨?_, ?_⟩ <;> simp only [ArmijoCondition, Real.inner_apply, smul_eq_mul] <;> nlinarith
  · exfalso
    have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k
    have h := hk.1
    simp only [ArmijoCondition, Real.inner_apply, one_smul, add_neg_cancel] at h
    nlinarith

/-- **NW's Theorem 6.6 needs a positive definite Hessian at `x⋆`, even with unit steps** (a
counterexample to [NW, Theorem 6.6][NW] as stated, which assumes only that `x⋆` is a minimizer):
for `f x = x⁴` on `ℝ` (gradient `4 x³`, Hessian `12 x²`, Lipschitz at the minimizer `0` with
`L = 12` on `[-1, 1]`, NW's Assumption 6.2, but `∇²f 0 = 0`), let `r ∈ (0, 1)` solve
`r³ + r² = 1`. BFGS from `x 0 = 1` with `B 0 = 4 / (1 - r)` and unit steps is the secant method
for `4 x³`; it gives `x k = rᵏ` and `B (k + 1) = 4 r²ᵏ (r² + r + 1) > 0`, its unit steps are
Wolfe steps for `(c₁, c₂) = (1/4, 9/10)`, and (6.52) holds, but the convergence is only linear.
So the run satisfies all hypotheses of `ConvexAnalysis.bfgs_isLittleO_sub` except
`μ ‖z‖² ≤ ⟪∇²f x⋆ z, z⟫` with `μ > 0`. -/
theorem not_forall_bfgs_isLittleO_sub_of_quartic :
    (∀ y : ℝ, HasFDerivAt (fun x : ℝ ↦ 4 * x ^ 3)
      ((12 * y ^ 2) • ContinuousLinearMap.id ℝ ℝ) y) ∧
    (∀ y : ℝ, |y| ≤ 1 → ‖(12 * y ^ 2) • ContinuousLinearMap.id ℝ ℝ -
      (12 * 0 ^ 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ 12 * ‖y - 0‖) ∧
    ¬ ∀ (x p α : ℕ → ℝ) (B : ℕ → ℝ →L[ℝ] ℝ), (B 0 : ℝ →ₗ[ℝ] ℝ).IsSymmetric →
      (∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ) →
      (∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (4 * x (k + 1) ^ 3 - 4 * x k ^ 3)) →
      (∀ k, B k (p k) = -(4 * x k ^ 3)) → (∀ k, x (k + 1) = x k + α k • p k) →
      (∀ k, 0 < α k) →
      (∀ k, WolfeConditions (fun x : ℝ ↦ x ^ 4) (fun x ↦ 4 * x ^ 3) (1 / 4) (9 / 10) (x k) (p k)
        (α k)) →
      (∀ k, WolfeConditions (fun x : ℝ ↦ x ^ 4) (fun x ↦ 4 * x ^ 3) (1 / 4) (9 / 10) (x k) (p k)
        1 → α k = 1) →
      Summable (fun k ↦ ‖x k - 0‖) → (fun k ↦ x (k + 1) - 0) =o[atTop] fun k ↦ x k - 0 := by
  refine ⟨fun y ↦ ?_, fun y hy ↦ ?_, fun h ↦ ?_⟩
  · have h := ((hasDerivAt_pow 3 y).const_mul 4).hasFDerivAt
    convert h using 1
    ext
    simp
    ring
  · have h0 : (12 * 0 ^ 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ = 0 := by simp
    rw [h0, sub_zero, norm_smul, ContinuousLinearMap.norm_id, mul_one, sub_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_pow]
    have := abs_nonneg y
    nlinarith
  -- the root `r` of `r³ + r² = 1`
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ : ∃ r ∈ Set.Icc (0 : ℝ) 1, r ^ 3 + r ^ 2 = 1 := by
    have hc : ContinuousOn (fun r : ℝ ↦ r ^ 3 + r ^ 2) (Set.Icc 0 1) :=
      ((continuous_pow 3).add (continuous_pow 2)).continuousOn
    exact intermediate_value_Icc zero_le_one hc (by norm_num)
  have hrpos : 0 < r := by
    rcases hr0.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at hr
      norm_num at hr
  have hrlt : r < 1 := by
    rcases hr1.lt_or_eq with h1 | h1
    · exact h1
    · rw [h1] at hr
      norm_num at hr
  have hr3 : r ^ 3 ≤ 1 / 2 := by nlinarith [pow_pos hrpos 2, pow_pos hrpos 3]
  have hpos : ∀ k, 0 < r ^ k := fun k ↦ pow_pos hrpos k
  set c : ℕ → ℝ := fun k ↦ 4 * r ^ (2 * k) * (r ^ 2 + r + 1)
  set B : ℕ → ℝ →L[ℝ] ℝ := fun k ↦ Nat.casesOn k ((4 / (1 - r)) • ContinuousLinearMap.id ℝ ℝ)
    fun k ↦ c k • ContinuousLinearMap.id ℝ ℝ
  have hB0 : B 0 = (4 / (1 - r)) • ContinuousLinearMap.id ℝ ℝ := rfl
  have hBs : ∀ k, B (k + 1) = c k • ContinuousLinearMap.id ℝ ℝ := fun _ ↦ rfl
  have hBk : ∀ k, ∃ a : ℝ, B k = a • ContinuousLinearMap.id ℝ ℝ := fun k ↦ by
    rcases k with _ | k
    · exact ⟨_, hB0⟩
    · exact ⟨_, hBs k⟩
  have hsec : ∀ k, (4 * (r ^ (k + 1)) ^ 3 - 4 * (r ^ k) ^ 3) / (r ^ (k + 1) - r ^ k) = c k :=
    fun k ↦ by
      have h1 : r ^ (k + 1) - r ^ k ≠ 0 := by
        rw [pow_succ]
        nlinarith [hpos k]
      rw [div_eq_iff h1]
      simp only [c, pow_mul, pow_succ]
      ring
  have h1r : 0 < 1 - r := by linarith
  refine not_isLittleO_of_ratio (r := r) hrpos
    (fun k ↦ by rw [sub_zero, sub_zero, pow_succ, mul_comm])
    (fun k ↦ (hpos k).ne') (h (fun k ↦ r ^ k) (fun k ↦ r ^ (k + 1) - r ^ k) (fun _ ↦ 1) B
    ?_ ?_ (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ by simp) (fun _ ↦ one_pos) (fun k ↦ ?_)
    (fun _ _ ↦ rfl) ?_)
  · intro u v
    simp only [hB0, ContinuousLinearMap.coe_coe, smul_apply, ContinuousLinearMap.id_apply,
      Real.inner_apply, smul_eq_mul]
    ring
  · intro z hz
    simp only [hB0, smul_apply, ContinuousLinearMap.id_apply, Real.inner_apply, smul_eq_mul]
    have := mul_self_pos.2 hz
    have : 0 < 4 / (1 - r) := by positivity
    nlinarith
  · obtain ⟨a, hBa⟩ := hBk k
    have h1 : r ^ (k + 1) - r ^ k ≠ 0 := by
      rw [pow_succ]
      nlinarith [hpos k]
    rw [hBa, bfgsUpdate_smul_id_real a h1, hsec k, hBs k]
  · rcases k with _ | k
    · simp only [hB0, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      field_simp
      ring
    · simp only [hBs, c, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, pow_mul,
        pow_succ]
      linear_combination (4 * (r ^ k) ^ 3 * r) * hr
  · have ht := hpos k
    have ht4 : 0 < (r ^ k) ^ 4 := by positivity
    refine ⟨?_, ?_⟩ <;>
      simp only [ArmijoCondition, Real.inner_apply, smul_eq_mul, one_mul, add_sub_cancel,
        pow_succ]
    · have : r ^ 4 ≤ r := by nlinarith [pow_pos hrpos 3]
      nlinarith [mul_le_mul_of_nonneg_left this ht4.le]
    · have h1 : 0 ≤ (9 / 10 - r ^ 3) * (1 - r) * (r ^ k) ^ 4 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) ht4.le
      nlinarith
  · simp only [sub_zero, Real.norm_eq_abs, abs_pow, abs_of_pos hrpos]
    exact summable_geometric_of_lt_one hrpos.le hrlt

end Counterexample

end ConvexAnalysis
