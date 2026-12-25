/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.LineSearch
public import ConvexAnalysis.Cocoercive
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Quasi-Newton methods: the BFGS update and the Dennis–Moré theorem

The BFGS method `B k (p k) = -f' (x k)`, `x (k + 1) = x k + α k p k`, with the BFGS update of the
Hessian approximation `B k` [NW, Chapter 6][NW]: the secant equation, symmetry and positive
definiteness under the curvature condition, the curvature condition from Wolfe steps, the global
convergence of BFGS for strongly convex functions (Byrd–Nocedal–Yuan [ByrdNocedalYuan1987],
[NW, Theorem 6.5][NW]), and the Dennis–Moré characterization of superlinear convergence
[DennisMore1974], [NW, Theorem 3.7][NW].

## Main definitions

* `ConvexAnalysis.bfgsUpdate B s y`: the BFGS update
  `B⁺ = B - (B s) (B s)ᵀ / ⟪s, B s⟫ + y yᵀ / ⟪y, s⟫` [NW, (6.19)][NW].
* `ConvexAnalysis.bfgsInvUpdate Hm s y`: the update of the inverse approximation
  `H⁺ = (I - ρ s yᵀ) Hm (I - ρ y sᵀ) + ρ s sᵀ`, `ρ = 1 / ⟪y, s⟫` [NW, (6.17)][NW].

## Main statements

* `ConvexAnalysis.bfgsUpdate_apply_self`, `ConvexAnalysis.bfgsInvUpdate_apply_self`: the
  **secant equations** `B⁺ s = y`, `H⁺ y = s` [NW, (6.6)][NW].
* `ConvexAnalysis.isSymmetric_bfgsUpdate`, `ConvexAnalysis.inner_bfgsUpdate_apply_self_pos`,
  `ConvexAnalysis.isSymmetric_bfgsInvUpdate`, `ConvexAnalysis.inner_bfgsInvUpdate_apply_self_pos`:
  the updates **preserve symmetry and positive definiteness** under the curvature condition
  `⟪y, s⟫ > 0` [NW, Section 6.1][NW]; `ConvexAnalysis.bfgsUpdate_apply_bfgsInvUpdate_apply`: the
  update of the inverse is a right inverse of the update of `B`.
* `ConvexAnalysis.WolfeConditions.inner_sub_smul_pos`: **Wolfe steps give the curvature
  condition** [NW, (6.7), (6.8)][NW]; `ConvexAnalysis.bfgs_isSymmetric_and_pos`: along the BFGS
  method with Wolfe steps the matrices stay symmetric positive definite, the directions are
  descent directions, and the method is stationary after a zero gradient.
* `ConvexAnalysis.trace_bfgsUpdate`, `ConvexAnalysis.det_bfgsUpdate`,
  `ConvexAnalysis.log_det_add_finrank_le_trace`, `ConvexAnalysis.trace_sub_log_det_bfgsUpdate_le`:
  trace and determinant of the update [NW, (6.44), (6.45)][NW], `ψ = trace - log det ≥ dim E`,
  and the step `ψ B⁺ ≤ ψ B + c + log cos² θ` (the per-step form of [NW, (6.51)][NW]).
* `ConvexAnalysis.bfgs_frequently_norm_lt`, `ConvexAnalysis.bfgs_tendsto`,
  `ConvexAnalysis.bfgs_tendsto_of_lipschitzOn`, `ConvexAnalysis.bfgs_tendsto_of_strongConvexOn`:
  **global convergence of BFGS** [NW, Theorem 6.5][NW]: `liminf ‖f' (x k)‖ = 0` for any map `f'`
  that is strongly monotone and cocoercive on the level set, and `x k → x⋆`, the unique minimizer,
  for `f` strongly convex on its level set with a gradient that is cocoercive or Lipschitz there,
  or strongly convex with a Lipschitz gradient.
* `ConvexAnalysis.isLittleO_sub_iff_dennisMore`,
  `ConvexAnalysis.isLittleO_sub_iff_dennisMore_of_injective`: **the Dennis–Moré
  characterization** [NW, Theorem 3.7][NW]: for `x (k + 1) = x k + p k`, `B k (p k) = -G (x k)`
  and `x k → x⋆` with `G x⋆ = 0`, the convergence is superlinear iff
  `(B k - A) (p k) = o(‖p k‖)`, where `A` is the derivative of `G` at `x⋆` (bounded below; in
  finite dimension, injective). The two directions are
  `ConvexAnalysis.isLittleO_sub_of_dennisMore` and `ConvexAnalysis.dennisMore_of_isLittleO_sub`
  (the latter with no condition on `A` and no hypothesis `x k → x⋆`, which follows from the
  superlinear rate, `ConvexAnalysis.tendsto_of_isLittleO_sub`). The sufficiency is derived from
  `ConvexAnalysis.isLittleO_sub_of_isLittleO_add_apply`: `G (x k) + A (p k) = o(‖p k‖)` and unit
  steps give superlinear convergence, which `NewtonLineSearch.lean` uses for
  [NW, Theorem 3.6 (ii)][NW].

## Implementation notes

Hessian approximations are continuous linear maps `B : E →L[ℝ] E`, rank-one terms Mathlib's
`InnerProductSpace.rankOne`, symmetry `(B : E →ₗ[ℝ] E).IsSymmetric`, positive definiteness the
inequality `∀ z ≠ 0, 0 < ⟪B z, z⟫`. The updates and their algebraic properties hold in every
real inner product space; trace and determinant (`LinearMap.trace`, `LinearMap.det`) need finite
dimension. The determinant of the rank-two update comes from the Weinstein–Aronszajn identity
for linear maps (`ConvexAnalysis.det_one_add_comp_comm`, from Mathlib's matrix form
`Matrix.det_one_add_mul_comm`); for singular `B` both sides of (6.45) vanish, so no invertibility
is assumed. `log det B + dim E ≤ trace B` comes from Mathlib's spectral theorem. Finite dimension
enters the convergence theorems as `ProperSpace E`.

The convergence theorem is stated for the update of `B k` with `p k` given by
`B k (p k) = -f' (x k)`, the form in which NW prove it; the inverse form of Algorithm 6.1,
`p k = -H k (f' (x k))`, is the same method when `B 0 (H 0 z) = z`
(`ConvexAnalysis.bfgsUpdate_apply_bfgsInvUpdate_apply`). NW's Assumption 6.1 asks for `f`
twice continuously differentiable on a convex level set with `m ‖z‖² ≤ ⟪z, ∇²f x z⟫ ≤ M ‖z‖²`;
the proof uses only its consequences (6.40), (6.41) for consecutive iterates, so the core
theorem `ConvexAnalysis.bfgs_frequently_norm_lt` assumes strong monotonicity and cocoercivity of
`f'` on the level set, and the convergence of the iterates assumes strong convexity of `f` on
the level set (Mathlib's `StrongConvexOn`, which includes convexity of the level set) and
cocoercivity there, or a Lipschitz bound there, which gives cocoercivity with `M = L² / m`; no
second derivative is used. NW run Algorithm 6.1 with tolerance `0`; here a zero gradient is
allowed, after which `p k = 0`, `s = y = 0` and `bfgsUpdate B 0 0 = B`, so the method stays at
the minimizer.

The Dennis–Moré theorem is stated for any map `G` between real normed spaces with a derivative
`A` at its zero `x⋆` (NW: `G = ∇f` with `f` twice continuously differentiable and `A = ∇²f x⋆`
positive definite), superlinear convergence as `x (k + 1) - x⋆ = o(x k - x⋆)` and the condition
(3.36) as `(B k - A) (p k) = o(p k)`, both with Mathlib's `Asymptotics.IsLittleO`, which needs
no division by `‖p k‖`.

Left out: the linear rate behind (6.52) and the variational characterization (6.16) of the BFGS
update. The superlinear convergence of BFGS [NW, Theorem 6.6][NW] is in
`QuasiNewtonSuperlinear.lean`, the DFP, SR1 and Broyden-class updates are in
`QuasiNewtonUpdates.lean`, and the admissibility of the unit step [NW, Theorem 3.6][NW] is in
`NewtonLineSearch.lean`.

Mathlib has no quasi-Newton method, BFGS update or Dennis–Moré theorem, and no open Mathlib PR
proposes them (searched on 2026-12-02 for BFGS, quasi-Newton, Dennis, superlinear, secant). The
open PR #34875 (Sherman–Morrison formula for matrices) and the closed PR #43776 (rank-one
determinant formula) are related to the determinant computation here. optlib has no
quasi-Newton methods; ReasBook's formalization of Sun and Yuan's book (see `LineSearchRates.lean`)
treats them in its Chapter 5.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Sections
  3.3, 6.1 and 6.4 ((6.6)–(6.8), (6.17), (6.19), (6.39)–(6.51), Theorems 3.7 and 6.5,
  Exercises 6.8, 6.9).
* [R. H. Byrd, J. Nocedal, Y.-X. Yuan, *Global convergence of a class of quasi-Newton methods on
  convex problems*][ByrdNocedalYuan1987], SIAM J. Numer. Anal. 24 (1987), 1171–1190.
* [J. E. Dennis, J. J. Moré, *A characterization of superlinear convergence and its application
  to quasi-Newton methods*][DennisMore1974], Math. Comp. 28 (1974), 549–560.

## Tags

quasi-Newton method, BFGS, secant equation, curvature condition, positive definite update,
trace, determinant, global convergence, superlinear convergence, Dennis–Moré
-/

@[expose] public section

open Set Filter Topology Asymptotics
open scoped InnerProductSpace
open InnerProductSpace (rankOne)

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The BFGS update -/

section Update

/-- The **BFGS update** of a Hessian approximation `B` with the step `s` and the change of
gradients `y` [NW, (6.19)][NW]:
`B⁺ = B - (B s) (B s)ᵀ / ⟪s, B s⟫ + y yᵀ / ⟪y, s⟫`, written with Mathlib's rank-one operators
`rankOne ℝ u v = u ⟪v, ·⟫`. For symmetric `B`, `(B s) (B s)ᵀ` is NW's `B s sᵀ B`. -/
noncomputable def bfgsUpdate (B : E →L[ℝ] E) (s y : E) : E →L[ℝ] E :=
  B - (⟪s, B s⟫_ℝ)⁻¹ • rankOne ℝ (B s) (B s) + (⟪y, s⟫_ℝ)⁻¹ • rankOne ℝ y y

/-- The **BFGS update of the inverse Hessian approximation** `Hm` [NW, (6.17)][NW]:
`H⁺ = (I - ρ s yᵀ) Hm (I - ρ y sᵀ) + ρ s sᵀ` with `ρ = 1 / ⟪y, s⟫`. -/
noncomputable def bfgsInvUpdate (Hm : E →L[ℝ] E) (s y : E) : E →L[ℝ] E :=
  (1 - (⟪y, s⟫_ℝ)⁻¹ • rankOne ℝ s y) ∘L Hm ∘L (1 - (⟪y, s⟫_ℝ)⁻¹ • rankOne ℝ y s) +
    (⟪y, s⟫_ℝ)⁻¹ • rankOne ℝ s s

variable {B Hm : E →L[ℝ] E} {s y : E}

/-- The BFGS update applied to `z`:
`B⁺ z = B z - (⟪B s, z⟫ / ⟪s, B s⟫) B s + (⟪y, z⟫ / ⟪y, s⟫) y`. -/
theorem bfgsUpdate_apply (B : E →L[ℝ] E) (s y z : E) :
    bfgsUpdate B s y z =
      B z - (⟪B s, z⟫_ℝ / ⟪s, B s⟫_ℝ) • B s + (⟪y, z⟫_ℝ / ⟪y, s⟫_ℝ) • y := by
  simp [bfgsUpdate, div_eq_inv_mul, mul_smul]

/-- The inverse BFGS update applied to `z`: with `w = z - (⟪s, z⟫ / ⟪y, s⟫) y`,
`H⁺ z = Hm w - (⟪y, Hm w⟫ / ⟪y, s⟫) s + (⟪s, z⟫ / ⟪y, s⟫) s`. -/
theorem bfgsInvUpdate_apply (Hm : E →L[ℝ] E) (s y z : E) :
    bfgsInvUpdate Hm s y z =
      Hm (z - (⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ) • y) -
        (⟪y, Hm (z - (⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ) • y)⟫_ℝ / ⟪y, s⟫_ℝ) • s +
        (⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ) • s := by
  simp only [bfgsInvUpdate, add_apply, ContinuousLinearMap.comp_apply, sub_apply,
    one_apply_eq_self, smul_apply, InnerProductSpace.rankOne_apply, div_eq_inv_mul, mul_smul]

/-- The **secant equation** of the BFGS update, `B⁺ s = y` [NW, (6.6)][NW], if
`⟪s, B s⟫ ≠ 0` and `⟪y, s⟫ ≠ 0`. -/
theorem bfgsUpdate_apply_self (hσ : ⟪s, B s⟫_ℝ ≠ 0) (hτ : ⟪y, s⟫_ℝ ≠ 0) :
    bfgsUpdate B s y s = y := by
  rw [bfgsUpdate_apply, real_inner_comm s (B s), div_self hσ, div_self hτ]
  simp

/-- The **secant equation** of the inverse BFGS update, `H⁺ y = s` [NW, Section 6.1][NW], if
`⟪y, s⟫ ≠ 0`. -/
theorem bfgsInvUpdate_apply_self (hτ : ⟪y, s⟫_ℝ ≠ 0) : bfgsInvUpdate Hm s y y = s := by
  rw [bfgsInvUpdate_apply, real_inner_comm y s, div_self hτ]
  simp

/-- With `s = y = 0` the BFGS update leaves `B` unchanged (with Lean's `0⁻¹ = 0`): a method that
reaches a point with zero gradient stays there. -/
theorem bfgsUpdate_zero_zero (B : E →L[ℝ] E) : bfgsUpdate B 0 0 = B := by
  simp [bfgsUpdate]

/-- The quadratic form of the BFGS update:
`⟪B⁺ z, w⟫ = ⟪B z, w⟫ - ⟪B s, z⟫ ⟪B s, w⟫ / ⟪s, B s⟫ + ⟪y, z⟫ ⟪y, w⟫ / ⟪y, s⟫`. -/
theorem inner_bfgsUpdate_apply (B : E →L[ℝ] E) (s y z w : E) :
    ⟪bfgsUpdate B s y z, w⟫_ℝ = ⟪B z, w⟫_ℝ - ⟪B s, z⟫_ℝ * ⟪B s, w⟫_ℝ / ⟪s, B s⟫_ℝ +
      ⟪y, z⟫_ℝ * ⟪y, w⟫_ℝ / ⟪y, s⟫_ℝ := by
  rw [bfgsUpdate_apply, inner_add_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left]
  ring

/-- The quadratic form of the inverse BFGS update: with `ρ = 1 / ⟪y, s⟫`,
`⟪H⁺ z, w⟫ = ⟪Hm (z - ρ ⟪s, z⟫ y), w - ρ ⟪s, w⟫ y⟫ + ρ ⟪s, z⟫ ⟪s, w⟫`. -/
theorem inner_bfgsInvUpdate_apply (Hm : E →L[ℝ] E) (s y z w : E) :
    ⟪bfgsInvUpdate Hm s y z, w⟫_ℝ =
      ⟪Hm (z - (⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ) • y), w - (⟪s, w⟫_ℝ / ⟪y, s⟫_ℝ) • y⟫_ℝ +
        ⟪s, z⟫_ℝ * ⟪s, w⟫_ℝ / ⟪y, s⟫_ℝ := by
  rw [bfgsInvUpdate_apply, inner_add_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_comm (Hm _) y]
  ring

/-- The BFGS update of a symmetric `B` is symmetric. -/
theorem isSymmetric_bfgsUpdate (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (s y : E) :
    (bfgsUpdate B s y : E →ₗ[ℝ] E).IsSymmetric := by
  intro z w
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm (bfgsUpdate B s y w) z, inner_bfgsUpdate_apply, inner_bfgsUpdate_apply]
  have := hB z w
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [this, real_inner_comm (B w) z]
  ring

/-- The inverse BFGS update of a symmetric `Hm` is symmetric. -/
theorem isSymmetric_bfgsInvUpdate (hH : (Hm : E →ₗ[ℝ] E).IsSymmetric) (s y : E) :
    (bfgsInvUpdate Hm s y : E →ₗ[ℝ] E).IsSymmetric := by
  intro z w
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm (bfgsInvUpdate Hm s y w) z, inner_bfgsInvUpdate_apply,
    inner_bfgsInvUpdate_apply]
  have := hH (z - (⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ) • y) (w - (⟪s, w⟫_ℝ / ⟪y, s⟫_ℝ) • y)
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [this, real_inner_comm (Hm _) (z - _)]
  ring

/-- **The inverse BFGS update preserves positive definiteness** under the curvature condition
`⟪y, s⟫ > 0` [NW, Section 6.1][NW]: `⟪H⁺ z, z⟫ = ⟪Hm w, w⟫ + ⟪s, z⟫² / ⟪y, s⟫` with
`w = z - ⟪s, z⟫ / ⟪y, s⟫ y`. Symmetry of `Hm` is not needed. -/
theorem inner_bfgsInvUpdate_apply_self_pos (hH : ∀ z, z ≠ 0 → 0 < ⟪Hm z, z⟫_ℝ)
    (hτ : 0 < ⟪y, s⟫_ℝ) {z : E} (hz : z ≠ 0) : 0 < ⟪bfgsInvUpdate Hm s y z, z⟫_ℝ := by
  rw [inner_bfgsInvUpdate_apply]
  set w := z - (⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ) • y
  by_cases hsz : ⟪s, z⟫_ℝ = 0
  · have hw : w = z := by simp [w, hsz]
    rw [hw, hsz, zero_mul, zero_div, add_zero]
    exact hH z hz
  · have h1 : 0 ≤ ⟪Hm w, w⟫_ℝ := by
      by_cases hw : w = 0
      · simp [hw]
      · exact (hH w hw).le
    have h2 : 0 < ⟪s, z⟫_ℝ * ⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ := div_pos (mul_self_pos.2 hsz) hτ
    linarith

/-- **The BFGS update preserves positive definiteness** under the curvature condition
`⟪y, s⟫ > 0` [NW, Section 6.1][NW], for symmetric positive definite `B`:
`⟪B⁺ z, z⟫ = ⟪B w, w⟫ + ⟪y, z⟫² / ⟪y, s⟫` with `w = z - ⟪B s, z⟫ / ⟪s, B s⟫ s`. -/
theorem inner_bfgsUpdate_apply_self_pos (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hBpd : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ) (hτ : 0 < ⟪y, s⟫_ℝ) {z : E} (hz : z ≠ 0) :
    0 < ⟪bfgsUpdate B s y z, z⟫_ℝ := by
  have hs : s ≠ 0 := by
    rintro rfl
    simp at hτ
  have hσ : 0 < ⟪s, B s⟫_ℝ := by
    rw [real_inner_comm]
    exact hBpd s hs
  have hsym : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := fun u v ↦ hB u v
  have e1 : ∀ u, ⟪B u, s⟫_ℝ = ⟪B s, u⟫_ℝ := fun u ↦ (hsym u s).trans (real_inner_comm (B s) u)
  have e2 : ⟪B s, s⟫_ℝ = ⟪s, B s⟫_ℝ := real_inner_comm s (B s)
  set t := ⟪B s, z⟫_ℝ / ⟪s, B s⟫_ℝ with ht_def
  set w := z - t • s with hw_def
  have hw : ⟪B w, w⟫_ℝ = ⟪B z, z⟫_ℝ - ⟪B s, z⟫_ℝ * ⟪B s, z⟫_ℝ / ⟪s, B s⟫_ℝ := by
    have : ⟪B w, w⟫_ℝ = ⟪B z, z⟫_ℝ - 2 * t * ⟪B s, z⟫_ℝ + t * t * ⟪s, B s⟫_ℝ := by
      rw [hw_def, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, e1, e2]
      ring
    rw [this, ht_def]
    field_simp
    ring
  rw [inner_bfgsUpdate_apply, ← hw]
  by_cases hw0 : w = 0
  · have hzs : z = t • s := sub_eq_zero.1 hw0
    have ht : t ≠ 0 := by
      rintro h
      rw [h, zero_smul] at hzs
      exact hz hzs
    have : ⟪y, z⟫_ℝ ≠ 0 := by
      rw [hzs, real_inner_smul_right]
      exact mul_ne_zero ht hτ.ne'
    rw [hw0, map_zero, inner_zero_left, zero_add]
    exact div_pos (mul_self_pos.2 this) hτ
  · exact add_pos_of_pos_of_nonneg (hBpd w hw0) (div_nonneg (mul_self_nonneg _) hτ.le)

/-- The two forms of the BFGS update are inverse to each other: if `B` is symmetric,
`B (Hm z) = z` for all `z`, `⟪s, B s⟫ ≠ 0` and `⟪y, s⟫ ≠ 0`, then `B⁺ (H⁺ z) = z` for all `z`
(NW obtain (6.19) from (6.17) by the Sherman–Morrison–Woodbury formula). Only this direction is
proved; in finite dimension a right inverse is also a left inverse. -/
theorem bfgsUpdate_apply_bfgsInvUpdate_apply (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hBH : ∀ z, B (Hm z) = z) (hσ : ⟪s, B s⟫_ℝ ≠ 0) (hτ : ⟪y, s⟫_ℝ ≠ 0) (z : E) :
    bfgsUpdate B s y (bfgsInvUpdate Hm s y z) = z := by
  have hsym : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := fun u v ↦ hB u v
  set w := z - (⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ) • y with hw
  set c := ⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ - ⟪y, Hm w⟫_ℝ / ⟪y, s⟫_ℝ
  have hv : bfgsInvUpdate Hm s y z = Hm w + c • s := by
    rw [bfgsInvUpdate_apply, ← hw]
    simp only [c, sub_smul]
    abel
  have hsw : ⟪s, w⟫_ℝ = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_comm y s,
      div_mul_cancel₀ _ hτ, sub_self]
  have h1 : ⟪B s, Hm w + c • s⟫_ℝ = c * ⟪s, B s⟫_ℝ := by
    rw [inner_add_right, hsym, hBH, hsw, real_inner_smul_right, real_inner_comm s (B s)]
    ring
  have h2 : ⟪y, Hm w + c • s⟫_ℝ = ⟪s, z⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right]
    simp only [c]
    field_simp
    ring
  rw [hv, bfgsUpdate_apply, h1, h2, map_add, hBH, map_smul, mul_div_cancel_right₀ _ hσ, hw]
  abel

/-- **Wolfe steps give the curvature condition** [NW, (6.7)][NW]: for a Wolfe step `α > 0` along
a descent direction `p` with `c₂ < 1`, the step `s = α p` and `y = f' (x + α p) - f' x` satisfy
the bound (6.8) of NW, `(c₂ - 1) α ⟪f' x, p⟫ ≤ ⟪y, s⟫`, so `⟪y, s⟫ > 0`. -/
theorem WolfeConditions.inner_sub_smul_pos {f : E → ℝ} {f' : E → E} {c₁ c₂ : ℝ} {x p : E}
    {α : ℝ} (hW : WolfeConditions f f' c₁ c₂ x p α) (hα : 0 < α) (hc₂ : c₂ < 1)
    (hp : ⟪f' x, p⟫_ℝ < 0) :
    (c₂ - 1) * α * ⟪f' x, p⟫_ℝ ≤ ⟪f' (x + α • p) - f' x, α • p⟫_ℝ ∧
      0 < ⟪f' (x + α • p) - f' x, α • p⟫_ℝ := by
  have h := hW.2
  have e : ⟪f' (x + α • p) - f' x, α • p⟫_ℝ = α * (⟪f' (x + α • p), p⟫_ℝ - ⟪f' x, p⟫_ℝ) := by
    rw [real_inner_smul_right, inner_sub_left]
  rw [e]
  constructor
  · nlinarith
  · nlinarith [mul_pos hα (mul_pos (by linarith : (0 : ℝ) < 1 - c₂) (neg_pos.2 hp))]

end Update

/-! ### Trace and determinant of the BFGS update -/

section TraceDet

/-- The **Weinstein–Aronszajn identity** for linear maps between finite free modules,
`det (1 + A B) = det (1 + B A)`, from Mathlib's `Matrix.det_one_add_mul_comm`. -/
theorem det_one_add_comp_comm {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Free R N]
    [Module.Finite R N] (A : N →ₗ[R] M) (B : M →ₗ[R] N) :
    LinearMap.det (1 + A ∘ₗ B) = LinearMap.det (1 + B ∘ₗ A) := by
  classical
  rw [← LinearMap.det_toMatrix (Module.Free.chooseBasis R M),
    ← LinearMap.det_toMatrix (Module.Free.chooseBasis R N), map_add, map_add,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one,
    LinearMap.toMatrix_comp _ (Module.Free.chooseBasis R N),
    LinearMap.toMatrix_comp _ (Module.Free.chooseBasis R M), Matrix.det_one_add_mul_comm]

variable [FiniteDimensional ℝ E]

/-- The determinant of a rank-two perturbation of the identity:
`det (1 + a bᵀ + c dᵀ) = (1 + ⟪b, a⟫) (1 + ⟪d, c⟫) - ⟪b, c⟫ ⟪d, a⟫`. -/
theorem det_one_add_rankOne_add_rankOne (a b c d : E) :
    LinearMap.det ((1 + rankOne ℝ a b + rankOne ℝ c d : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (1 + ⟪b, a⟫_ℝ) * (1 + ⟪d, c⟫_ℝ) - ⟪b, c⟫_ℝ * ⟪d, a⟫_ℝ := by
  let A : (Fin 2 → ℝ) →ₗ[ℝ] E :=
    (LinearMap.proj 0).smulRight a + (LinearMap.proj 1).smulRight c
  let B' : E →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi ![((innerSL ℝ b : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ), ((innerSL ℝ d : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)]
  have h1 : ((1 + rankOne ℝ a b + rankOne ℝ c d : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 + A ∘ₗ B' := by
    ext z
    simp [A, B', add_assoc]
  rw [h1, det_one_add_comp_comm, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [A, B', LinearMap.toMatrix'_apply]

/-- The eigenvalues of a symmetric positive definite operator are positive. -/
theorem eigenvalues_pos_of_isSymmetric {B : E →L[ℝ] E} (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hpd : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ) (i : Fin (Module.finrank ℝ E)) :
    0 < hB.eigenvalues rfl i := by
  have he := hB.apply_eigenvectorBasis rfl i
  have hnorm : ‖hB.eigenvectorBasis rfl i‖ = 1 := (hB.eigenvectorBasis rfl).orthonormal.1 i
  have hne : hB.eigenvectorBasis rfl i ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have := hpd _ hne
  simp only [ContinuousLinearMap.coe_coe] at he
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm] at this
  simpa using this

/-- **The square root of a positive operator** on a finite-dimensional real inner product space: a
positive `S` with `S ∘ S = T`, from the spectral theorem. -/
theorem exists_isPositive_comp_self_eq {T : E →L[ℝ] E} (hT : T.IsPositive) :
    ∃ S : E →L[ℝ] E, S.IsPositive ∧ S ∘L S = T := by
  have hsymm := hT.isSymmetric
  set e := hsymm.eigenvectorBasis rfl
  set ev := hsymm.eigenvalues rfl
  have hev : ∀ i, 0 ≤ ev i := fun i ↦ hT.toLinearMap.nonneg_eigenvalues rfl i
  have hTe : ∀ i, T (e i) = ev i • e i := fun i ↦ hsymm.apply_eigenvectorBasis rfl i
  have hS : ∀ u, (∑ i, √(ev i) • rankOne ℝ (e i) (e i) : E →L[ℝ] E) u =
      ∑ i, (√(ev i) * ⟪e i, u⟫_ℝ) • e i := fun u ↦ by
    simp [smul_smul]
  refine ⟨∑ i, √(ev i) • rankOne ℝ (e i) (e i), ?_, ?_⟩
  · rw [ContinuousLinearMap.isPositive_iff]
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · rw [ContinuousLinearMap.coe_coe, hS, hS, sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (e i) u]
      ring
    · rw [hS, sum_inner]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [real_inner_smul_left, mul_assoc]
      exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
  · ext v
    have hTv : T v = ∑ i, (ev i * ⟪e i, v⟫_ℝ) • e i := by
      conv_lhs => rw [← e.sum_repr' v]
      simp only [map_sum, map_smul, hTe, smul_smul, mul_comm]
    rw [ContinuousLinearMap.comp_apply, hS, hTv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS, inner_sum]
    simp only [real_inner_smul_right, e.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← mul_assoc, Real.mul_self_sqrt (hev i)]

/-- A symmetric positive definite operator on a finite-dimensional space has a positive
determinant. -/
theorem det_pos_of_isSymmetric {B : E →L[ℝ] E} (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hpd : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ) : 0 < LinearMap.det (B : E →ₗ[ℝ] E) := by
  rw [hB.det_eq_prod_eigenvalues rfl]
  simp only [RCLike.ofReal_real_eq_id, id]
  exact Finset.prod_pos fun i _ ↦ eigenvalues_pos_of_isSymmetric hB hpd i

/-- For a symmetric positive definite operator `B` on a finite-dimensional space,
`log (det B) + dim E ≤ trace B` (from `log λ ≤ λ - 1` for its eigenvalues `λ > 0`), so
`ψ B = trace B - log (det B) ≥ dim E`, which is positive for `E ≠ 0`; NW use `ψ B > 0` in the
proof of [NW, Theorem 6.5][NW] (their Exercise 6.9). -/
theorem log_det_add_finrank_le_trace {B : E →L[ℝ] E} (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hpd : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ) :
    Real.log (LinearMap.det (B : E →ₗ[ℝ] E)) + Module.finrank ℝ E ≤
      LinearMap.trace ℝ E (B : E →ₗ[ℝ] E) := by
  rw [hB.det_eq_prod_eigenvalues rfl, hB.trace_eq_sum_eigenvalues rfl]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [Real.log_prod (fun i _ ↦ (eigenvalues_pos_of_isSymmetric hB hpd i).ne')]
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Real.log_le_sub_one_of_pos (eigenvalues_pos_of_isSymmetric hB hpd i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  linarith

/-- For a symmetric positive definite operator on a finite-dimensional space,
`0 < det B` and `log (det B) ≤ trace B`, so `ψ B = trace B - log (det B) ≥ 0`. -/
theorem log_det_le_trace {B : E →L[ℝ] E} (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hpd : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ) :
    0 < LinearMap.det (B : E →ₗ[ℝ] E) ∧
      Real.log (LinearMap.det (B : E →ₗ[ℝ] E)) ≤ LinearMap.trace ℝ E (B : E →ₗ[ℝ] E) :=
  ⟨det_pos_of_isSymmetric hB hpd, by
    have := log_det_add_finrank_le_trace hB hpd
    have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith⟩

/-- The **trace of the BFGS update** [NW, (6.44)][NW]:
`trace B⁺ = trace B - ‖B s‖² / ⟪s, B s⟫ + ‖y‖² / ⟪y, s⟫`. -/
theorem trace_bfgsUpdate (B : E →L[ℝ] E) (s y : E) :
    LinearMap.trace ℝ E (bfgsUpdate B s y : E →ₗ[ℝ] E) =
      LinearMap.trace ℝ E (B : E →ₗ[ℝ] E) - ‖B s‖ ^ 2 / ⟪s, B s⟫_ℝ + ‖y‖ ^ 2 / ⟪y, s⟫_ℝ := by
  simp only [bfgsUpdate, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_sub, map_smul,
    InnerProductSpace.trace_rankOne,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  ring

/-- The **determinant of the BFGS update** [NW, (6.45)][NW]:
`det B⁺ = det B ⟪y, s⟫ / ⟪s, B s⟫` for symmetric `B` with `⟪s, B s⟫ ≠ 0`. For invertible `B` it is
a rank-two determinant formula; for singular `B` both sides are `0`, since `B⁺` vanishes on a
nonzero combination of a kernel vector of `B` and `s`. -/
theorem det_bfgsUpdate {B : E →L[ℝ] E} (hB : (B : E →ₗ[ℝ] E).IsSymmetric) {s : E}
    (hσ : ⟪s, B s⟫_ℝ ≠ 0) (y : E) :
    LinearMap.det (bfgsUpdate B s y : E →ₗ[ℝ] E) =
      LinearMap.det (B : E →ₗ[ℝ] E) * (⟪y, s⟫_ℝ / ⟪s, B s⟫_ℝ) := by
  have hsym : ∀ v w, ⟪B v, w⟫_ℝ = ⟪v, B w⟫_ℝ := fun v w ↦ hB v w
  by_cases hinj : Function.Injective (B : E →ₗ[ℝ] E)
  · have hsurj : Function.Surjective B := by
      simpa using LinearMap.injective_iff_surjective.1 hinj
    obtain ⟨u, hu⟩ := hsurj y
    have h : (bfgsUpdate B s y : E →ₗ[ℝ] E) = (B : E →ₗ[ℝ] E) ∘ₗ
        ((1 + rankOne ℝ (-(⟪s, B s⟫_ℝ)⁻¹ • s) (B s) + rankOne ℝ ((⟪y, s⟫_ℝ)⁻¹ • u) y :
          E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      ext z
      simp [bfgsUpdate_apply, hu, smul_smul, div_eq_inv_mul]
      module
    rw [h, LinearMap.det_comp, det_one_add_rankOne_add_rankOne, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm s (B s), hsym s u, hu, real_inner_comm y s]
    by_cases hτ : ⟪y, s⟫_ℝ = 0
    · simp [hτ, hσ]
    · field_simp
      ring
  · -- `B` is singular: both determinants vanish
    have hdet : LinearMap.det (B : E →ₗ[ℝ] E) = 0 :=
      LinearMap.det_eq_zero_iff_ker_ne_bot.2 (by rwa [Ne, LinearMap.ker_eq_bot])
    rw [hdet, zero_mul, LinearMap.det_eq_zero_iff_ker_ne_bot]
    rw [← LinearMap.ker_eq_bot] at hinj
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hinj
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    have hBs : B s ≠ 0 := fun h ↦ hσ (by rw [h, inner_zero_right])
    refine (Submodule.ne_bot_iff _).2 ?_
    by_cases hτ : ⟪y, s⟫_ℝ = 0
    · refine ⟨s, ?_, fun h ↦ hBs (by rw [h, map_zero])⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, bfgsUpdate_apply, hτ, div_zero,
        zero_smul, add_zero, real_inner_comm s (B s), div_self hσ, one_smul, sub_self]
    · refine ⟨⟪y, s⟫_ℝ • v - ⟪y, v⟫_ℝ • s, ?_, fun h ↦ ?_⟩
      · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, map_smul,
          bfgsUpdate_apply_self hσ hτ, bfgsUpdate_apply, hv, hsym s v, hv, inner_zero_right,
          zero_div, zero_smul, sub_zero, zero_add, smul_smul, mul_div_cancel₀ _ hτ, sub_self]
      · have h1 := congrArg B h
        rw [map_sub, map_smul, map_smul, hv, smul_zero, zero_sub, map_zero, neg_eq_zero,
          smul_eq_zero] at h1
        rcases h1 with h1 | h1
        · rw [h1, zero_smul, sub_zero, smul_eq_zero] at h
          exact h.elim hτ hv0
        · exact hBs h1

/-- **One step of the trace–determinant argument** of Byrd, Nocedal and Yuan, the per-step form of
(6.51) in the proof of [NW, Theorem 6.5][NW]: (6.50) with the bounds (6.43) and
`1 - t + log t ≤ 0` [NW, Exercise 6.8][NW]. For symmetric positive definite `B`, `s ≠ 0`, `m > 0`
with `m ‖s‖² ≤ ⟪y, s⟫` and `‖y‖² ≤ M ⟪y, s⟫` ([NW, (6.40), (6.41)][NW]), the function
`ψ B = trace B - log (det B)` satisfies
`ψ B⁺ ≤ ψ B + (M - 1 - log m) + log cos² θ`, where `cos² θ = ⟪s, B s⟫² / (‖B s‖² ‖s‖²)` is the
squared cosine of the angle between `s` and `B s`. -/
theorem trace_sub_log_det_bfgsUpdate_le {B : E →L[ℝ] E} (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hpd : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ) {s y : E} (hs : s ≠ 0) {m M : ℝ} (hm : 0 < m)
    (hms : m * ‖s‖ ^ 2 ≤ ⟪y, s⟫_ℝ) (hMy : ‖y‖ ^ 2 ≤ M * ⟪y, s⟫_ℝ) :
    LinearMap.trace ℝ E (bfgsUpdate B s y : E →ₗ[ℝ] E) -
        Real.log (LinearMap.det (bfgsUpdate B s y : E →ₗ[ℝ] E)) ≤
      LinearMap.trace ℝ E (B : E →ₗ[ℝ] E) - Real.log (LinearMap.det (B : E →ₗ[ℝ] E)) +
        (M - 1 - Real.log m) + Real.log (⟪s, B s⟫_ℝ ^ 2 / (‖B s‖ ^ 2 * ‖s‖ ^ 2)) := by
  have hσ : 0 < ⟪s, B s⟫_ℝ := by
    rw [real_inner_comm]
    exact hpd s hs
  have hs2 : 0 < ‖s‖ ^ 2 := by positivity
  have hτ : 0 < ⟪y, s⟫_ℝ := lt_of_lt_of_le (mul_pos hm hs2) hms
  have hBs : B s ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at hσ
    exact lt_irrefl _ hσ
  have hBs2 : 0 < ‖B s‖ ^ 2 := by positivity
  have hdet := det_pos_of_isSymmetric hB hpd
  rw [trace_bfgsUpdate, det_bfgsUpdate hB hσ.ne' y,
    Real.log_mul hdet.ne' (div_pos hτ hσ).ne', Real.log_div hτ.ne' hσ.ne']
  have h1 : Real.log (‖B s‖ ^ 2 / ⟪s, B s⟫_ℝ) ≤ ‖B s‖ ^ 2 / ⟪s, B s⟫_ℝ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hBs2 hσ)
  rw [Real.log_div hBs2.ne' hσ.ne'] at h1
  have h2 : Real.log m + Real.log (‖s‖ ^ 2) ≤ Real.log ⟪y, s⟫_ℝ := by
    rw [← Real.log_mul hm.ne' hs2.ne']
    exact Real.log_le_log (mul_pos hm hs2) hms
  have h3 : ‖y‖ ^ 2 / ⟪y, s⟫_ℝ ≤ M := (div_le_iff₀ hτ).2 hMy
  have h4 : Real.log (⟪s, B s⟫_ℝ ^ 2 / (‖B s‖ ^ 2 * ‖s‖ ^ 2)) =
      2 * Real.log ⟪s, B s⟫_ℝ - Real.log (‖B s‖ ^ 2) - Real.log (‖s‖ ^ 2) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hBs2.ne' hs2.ne',
      Real.log_pow]
    push_cast
    ring
  rw [h4]
  linarith

end TraceDet

/-! ### Global convergence of BFGS -/

section Convergence

/-- If `∑_{k < N} -log C k ≤ a + c N` for all `N`, where `0 < C k ≤ 1`, then `C k ≥ δ` for some
`δ > 0` and infinitely many `k`. This is the counting step at the end of the proof of
[NW, Theorem 6.5][NW]. -/
theorem exists_frequently_le_of_sum_neg_log_le {C : ℕ → ℝ} (hC : ∀ k, 0 < C k)
    (hC1 : ∀ k, C k ≤ 1) {a c : ℝ}
    (h : ∀ N, ∑ k ∈ Finset.range N, -Real.log (C k) ≤ a + c * N) :
    ∃ δ > 0, ∃ᶠ k in atTop, δ ≤ C k := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hcon (Real.exp (-(|c| + 1))) (Real.exp_pos _))
  have hlarge : ∀ k, K ≤ k → |c| + 1 < -Real.log (C k) := fun k hk ↦ by
    have := Real.log_lt_log (hC k) (hK k hk)
    rw [Real.log_exp] at this
    linarith
  have hlow : ∀ n : ℕ, n * (|c| + 1) ≤ ∑ k ∈ Finset.range (K + n), -Real.log (C k) := by
    intro n
    induction n with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_mul, add_zero]
      exact Finset.sum_nonneg fun k _ ↦ neg_nonneg.2 (Real.log_nonpos (hC k).le (hC1 k))
    | succ n ih =>
      rw [← add_assoc, Finset.sum_range_succ]
      push_cast
      linarith [hlarge (K + n) (Nat.le_add_right K n)]
  obtain ⟨n, hn⟩ := exists_nat_gt (a + |c| * K)
  have h1 := (hlow n).trans (h (K + n))
  push_cast at h1
  have h2 : c * (K + n) ≤ |c| * (K + n) := mul_le_mul_of_nonneg_right (le_abs_self c)
    (by positivity)
  nlinarith [abs_nonneg c]

/-- Along the BFGS method with Wolfe steps, **the matrices stay symmetric positive definite** and
the directions `p k` are descent directions where the gradient does not vanish
[NW, Section 6.1][NW]: if `B 0` is symmetric positive definite, `B k (p k) = -f' (x k)`,
`x (k + 1) = x k + α k p k`, the steps `α k > 0` satisfy the Wolfe conditions with `c₂ < 1`, and
`B (k + 1)` is the BFGS update of `B k` with `s = x (k + 1) - x k`,
`y = f' (x (k + 1)) - f' (x k)`, then every `B k` is symmetric positive definite,
`⟪f' (x k), p k⟫ ≤ 0`, and `⟪f' (x k), p k⟫ < 0` if `f' (x k) ≠ 0`. At a zero gradient `p k = 0`,
so `s = y = 0` and `B (k + 1) = B k` (`ConvexAnalysis.bfgsUpdate_zero_zero`). -/
theorem bfgs_isSymmetric_and_pos {f : E → ℝ} {f' : E → E} {x p : ℕ → E} {α : ℕ → ℝ}
    {B : ℕ → E →L[ℝ] E} {c₁ c₂ : ℝ}
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ)
    (hB : ∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (f' (x (k + 1)) - f' (x k)))
    (hp : ∀ k, B k (p k) = -f' (x k)) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k))
    (hc₂ : c₂ < 1) (k : ℕ) :
    (B k : E →ₗ[ℝ] E).IsSymmetric ∧ (∀ z, z ≠ 0 → 0 < ⟪B k z, z⟫_ℝ) ∧
      ⟪f' (x k), p k⟫_ℝ ≤ 0 ∧ (f' (x k) ≠ 0 → ⟪f' (x k), p k⟫_ℝ < 0) := by
  have hs_eq : ∀ k, x (k + 1) - x k = α k • p k := fun k ↦ by rw [hx k, add_sub_cancel_left]
  have hgp : ∀ k, ⟪f' (x k), p k⟫_ℝ = -⟪B k (p k), p k⟫_ℝ := fun k ↦ by
    rw [hp k, inner_neg_left, neg_neg]
  have hp0 : ∀ k, f' (x k) ≠ 0 → p k ≠ 0 := fun k hg h ↦
    hg (by rw [← neg_eq_zero, ← hp k, h, map_zero])
  have hpd : ∀ k, (B k : E →ₗ[ℝ] E).IsSymmetric ∧ ∀ z, z ≠ 0 → 0 < ⟪B k z, z⟫_ℝ := by
    intro k
    induction k with
    | zero => exact ⟨hB0, hB0pd⟩
    | succ k ih =>
      by_cases hg : f' (x k) = 0
      · -- a zero gradient: `p k = 0`, and the update leaves `B k` unchanged
        have hpk : p k = 0 := by
          by_contra hne
          have := ih.2 _ hne
          rw [hp k, hg, neg_zero, inner_zero_left] at this
          exact lt_irrefl _ this
        have hxk : x (k + 1) = x k := by rw [hx k, hpk, smul_zero, add_zero]
        rw [hB k, hxk, sub_self, sub_self, bfgsUpdate_zero_zero]
        exact ih
      · have hdesc : ⟪f' (x k), p k⟫_ℝ < 0 := by
          rw [hgp k]
          exact neg_neg_of_pos (ih.2 _ (hp0 k hg))
        have hcurv := ((hW k).inner_sub_smul_pos (hα k) hc₂ hdesc).2
        rw [← hx k, ← hs_eq k] at hcurv
        rw [hB k]
        exact ⟨isSymmetric_bfgsUpdate ih.1 _ _,
          fun z hz ↦ inner_bfgsUpdate_apply_self_pos ih.1 ih.2 hcurv hz⟩
  refine ⟨(hpd k).1, (hpd k).2, ?_, fun hg ↦ ?_⟩
  · rw [hgp k, neg_nonpos]
    by_cases hpk : p k = 0
    · rw [hpk, inner_zero_right]
    · exact ((hpd k).2 _ hpk).le
  · rw [hgp k]
    exact neg_neg_of_pos ((hpd k).2 _ (hp0 k hg))

variable [ProperSpace E] {f : E → ℝ} {f' : E → E} {x p : ℕ → E} {α : ℕ → ℝ}
  {B : ℕ → E →L[ℝ] E} {c₁ c₂ m M : ℝ}

/-- The case of `ConvexAnalysis.bfgs_frequently_norm_lt` in which no gradient vanishes. -/
private theorem bfgs_frequently_norm_lt_of_ne (hm : 0 < m)
    (hmono : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → m * ‖y - z‖ ^ 2 ≤ ⟪f' y - f' z, y - z⟫_ℝ)
    (hcoco : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) →
      ‖f' y - f' z‖ ^ 2 ≤ M * ⟪f' y - f' z, y - z⟫_ℝ)
    (hbdd : BddBelow (range fun k ↦ f (x k)))
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ)
    (hB : ∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (f' (x (k + 1)) - f' (x k)))
    (hp : ∀ k, B k (p k) = -f' (x k)) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hg : ∀ k, f' (x k) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ‖f' (x k)‖ < ε := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  have hs_eq : ∀ k, x (k + 1) - x k = α k • p k := fun k ↦ by rw [hx k, add_sub_cancel_left]
  have hp0 : ∀ k, p k ≠ 0 := fun k h ↦ hg k (by rw [← neg_eq_zero, ← hp k, h, map_zero])
  have hpd := bfgs_isSymmetric_and_pos hB0 hB0pd hB hp hx hα hW hc₂
  have hdesc : ∀ k, ⟪f' (x k), p k⟫_ℝ < 0 := fun k ↦ (hpd k).2.2.2 (hg k)
  have hlev : ∀ k, f (x k) ≤ f (x 0) := fun k ↦
    antitone_of_wolfeConditions hx (fun k ↦ (hα k).le) (fun k ↦ (hdesc k).le) hW hc₁.le
      (Nat.zero_le k)
  have hsne : ∀ k, x (k + 1) - x k ≠ 0 := fun k ↦ by
    rw [hs_eq k]
    exact smul_ne_zero (hα k).ne' (hp0 k)
  -- the trace–determinant function
  set ψ : ℕ → ℝ := fun k ↦ LinearMap.trace ℝ E (B k : E →ₗ[ℝ] E) -
    Real.log (LinearMap.det (B k : E →ₗ[ℝ] E)) with hψ
  set C : ℕ → ℝ := fun k ↦ ⟪f' (x k), p k⟫_ℝ ^ 2 / (‖f' (x k)‖ ^ 2 * ‖p k‖ ^ 2) with hC
  have hψ0 : ∀ k, 0 ≤ ψ k := fun k ↦ sub_nonneg.2 (log_det_le_trace (hpd k).1 (hpd k).2.1).2
  have hCeq : ∀ k, ⟪x (k + 1) - x k, B k (x (k + 1) - x k)⟫_ℝ ^ 2 /
      (‖B k (x (k + 1) - x k)‖ ^ 2 * ‖x (k + 1) - x k‖ ^ 2) = C k := fun k ↦ by
    have hαk := (hα k).ne'
    rw [hs_eq k, map_smul, hp k, norm_smul, norm_smul, norm_neg, real_inner_smul_left,
      real_inner_smul_right, inner_neg_right, real_inner_comm, Real.norm_eq_abs]
    simp only [hC, mul_pow, sq_abs, neg_sq]
    have : ‖f' (x k)‖ ≠ 0 := norm_ne_zero_iff.2 (hg k)
    have : ‖p k‖ ≠ 0 := norm_ne_zero_iff.2 (hp0 k)
    field_simp
  have hstep : ∀ k, ψ (k + 1) ≤ ψ k + (M - 1 - Real.log m) + Real.log (C k) := fun k ↦ by
    simp only [hψ]
    rw [hB k, ← hCeq k]
    exact trace_sub_log_det_bfgsUpdate_le (hpd k).1 (hpd k).2.1 (hsne k) hm
      (hmono _ _ (hlev (k + 1)) (hlev k)) (hcoco _ _ (hlev (k + 1)) (hlev k))
  have hCpos : ∀ k, 0 < C k := fun k ↦ by
    have : ⟪f' (x k), p k⟫_ℝ ≠ 0 := (hdesc k).ne
    have : ‖f' (x k)‖ ≠ 0 := norm_ne_zero_iff.2 (hg k)
    have : ‖p k‖ ≠ 0 := norm_ne_zero_iff.2 (hp0 k)
    positivity
  have hC1 : ∀ k, C k ≤ 1 := fun k ↦ by
    have : ‖f' (x k)‖ ≠ 0 := norm_ne_zero_iff.2 (hg k)
    have : ‖p k‖ ≠ 0 := norm_ne_zero_iff.2 (hp0 k)
    rw [hC, div_le_one (by positivity), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  -- the sum of `-log C k` grows at most linearly
  have hsum : ∀ N, ∑ k ∈ Finset.range N, -Real.log (C k) ≤ ψ 0 + (M - 1 - Real.log m) * N := by
    intro N
    have : ∀ N, ∑ k ∈ Finset.range N, -Real.log (C k) ≤ ψ 0 - ψ N + (M - 1 - Real.log m) * N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        push_cast
        linarith [hstep N]
    linarith [this N, hψ0 N]
  obtain ⟨δ, hδ, hfreq⟩ := exists_frequently_le_of_sum_neg_log_le hCpos hC1 hsum
  -- Zoutendijk's condition
  have hlip : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → ‖f' y - f' z‖ ≤ |M| * ‖y - z‖ := by
    intro y z hy hz
    have h1 := hcoco y z hy hz
    have h2 := real_inner_le_norm (f' y - f' z) (y - z)
    have h3 : M * ⟪f' y - f' z, y - z⟫_ℝ ≤ |M| * (‖f' y - f' z‖ * ‖y - z‖) := by
      calc M * ⟪f' y - f' z, y - z⟫_ℝ ≤ |M * ⟪f' y - f' z, y - z⟫_ℝ| := le_abs_self _
        _ = |M| * |⟪f' y - f' z, y - z⟫_ℝ| := abs_mul _ _
        _ ≤ |M| * (‖f' y - f' z‖ * ‖y - z‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    rcases (norm_nonneg (f' y - f' z)).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · nlinarith
  have hZ := (summable_inner_sq_div_norm_sq_of_wolfeConditions hx (fun k ↦ (hα k).le) hdesc hW
    hc₁ hc₂ hlip hbdd).tendsto_atTop_zero
  have hev : ∀ᶠ k in atTop, ⟪f' (x k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2 < δ * ε ^ 2 :=
    hZ.eventually (gt_mem_nhds (by positivity))
  refine (hfreq.and_eventually hev).mono fun k ⟨h1, h2⟩ ↦ ?_
  have hpk : 0 < ‖p k‖ ^ 2 := by
    have := norm_pos_iff.2 (hp0 k)
    positivity
  have hgk : 0 < ‖f' (x k)‖ ^ 2 := by
    have := norm_pos_iff.2 (hg k)
    positivity
  have e : ⟪f' (x k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2 = C k * ‖f' (x k)‖ ^ 2 := by
    have : ‖f' (x k)‖ ≠ 0 := norm_ne_zero_iff.2 (hg k)
    have : ‖p k‖ ≠ 0 := norm_ne_zero_iff.2 (hp0 k)
    simp only [hC]
    field_simp
  rw [e] at h2
  have : ‖f' (x k)‖ ^ 2 < ε ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le this

/-- **Global convergence of BFGS**, the core of [NW, Theorem 6.5][NW] (Byrd–Nocedal–Yuan): for
the BFGS method `B k (p k) = -f' (x k)`, `x (k + 1) = x k + α k p k`, `B (k + 1) = B⁺` with
`s = x (k + 1) - x k` and `y = f' (x (k + 1)) - f' (x k)`, a symmetric positive definite `B 0`,
Wolfe steps `α k > 0` with `0 < c₁`, `c₂ < 1`, values `f (x k)` bounded below, and a map `f'`
that is `m`-strongly monotone and `1 / M`-cocoercive on the level set `{y | f y ≤ f (x 0)}`
([NW, (6.40), (6.41)][NW]), the gradients come arbitrarily close to `0`:
`liminf ‖f' (x k)‖ = 0`. No differentiability of `f` is needed; `f'` is any map. NW's
Assumption 6.1 (`f` twice continuously differentiable on a convex level set with
`m ‖z‖² ≤ ⟪z, ∇²f x z⟫ ≤ M ‖z‖²`) gives both bounds. If a gradient vanishes,
the method is stationary from then on (`ConvexAnalysis.bfgs_isSymmetric_and_pos`). -/
theorem bfgs_frequently_norm_lt (hm : 0 < m)
    (hmono : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → m * ‖y - z‖ ^ 2 ≤ ⟪f' y - f' z, y - z⟫_ℝ)
    (hcoco : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) →
      ‖f' y - f' z‖ ^ 2 ≤ M * ⟪f' y - f' z, y - z⟫_ℝ)
    (hbdd : BddBelow (range fun k ↦ f (x k)))
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ)
    (hB : ∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (f' (x (k + 1)) - f' (x k)))
    (hp : ∀ k, B k (p k) = -f' (x k)) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ‖f' (x k)‖ < ε := by
  by_cases hg : ∀ k, f' (x k) ≠ 0
  · exact bfgs_frequently_norm_lt_of_ne hm hmono hcoco hbdd hB0 hB0pd hB hp hx hα hW hc₁ hc₂ hg
      hε
  · -- a gradient vanishes at `x K`, and the iterates stay at `x K`
    push Not at hg
    obtain ⟨K, hK⟩ := hg
    have hpd := bfgs_isSymmetric_and_pos hB0 hB0pd hB hp hx hα hW hc₂
    have hstat : ∀ n, x (K + n) = x K := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hpk : p (K + n) = 0 := by
          by_contra hne
          have := (hpd (K + n)).2.1 _ hne
          rw [hp, ih, hK, neg_zero, inner_zero_left] at this
          exact lt_irrefl _ this
        rw [← add_assoc, hx, hpk, smul_zero, add_zero, ih]
    refine Filter.frequently_atTop.2 fun a ↦ ⟨K + a, by omega, ?_⟩
    rw [hstat a, hK, norm_zero]
    exact hε

/-- **Global convergence of BFGS** [NW, Theorem 6.5][NW]: for `f` with gradient `f'`,
`m`-strongly convex (`m > 0`) on its level set `{y | f y ≤ f (x 0)}` (which is then convex), with
`f'` `1 / M`-cocoercive there, the BFGS method from a symmetric positive definite `B 0` with
Wolfe steps (`0 < c₁`, `c₂ < 1`) converges to the minimizer of `f`, which exists and is unique.
NW assume `f` twice continuously differentiable with `m ‖z‖² ≤ ⟪z, ∇²f x z⟫ ≤ M ‖z‖²` on
a convex level set, which gives both hypotheses; here only a gradient is needed. -/
theorem bfgs_tendsto (hf' : ∀ y, HasGradientAt f (f' y) y) (hm : 0 < m)
    (hconv : StrongConvexOn {y | f y ≤ f (x 0)} m f)
    (hcoco : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) →
      ‖f' y - f' z‖ ^ 2 ≤ M * ⟪f' y - f' z, y - z⟫_ℝ)
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ)
    (hB : ∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (f' (x (k + 1)) - f' (x k)))
    (hp : ∀ k, B k (p k) = -f' (x k)) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) :
    ∃ xs, IsMinOn f univ xs ∧ (∀ y, IsMinOn f univ y → y = xs) ∧ Tendsto x atTop (𝓝 xs) := by
  set S := {y | f y ≤ f (x 0)} with hS
  have hx0 : x 0 ∈ S := le_refl (f (x 0))
  have hgrad : ∀ y, HasGradientWithinAt f (f' y) S y := fun y ↦
    HasGradientAt.hasGradientWithinAt (hf' y)
  have hgrowth : ∀ a ∈ S, ∀ b ∈ S, f a + ⟪f' a, b - a⟫_ℝ + m / 2 * ‖b - a‖ ^ 2 ≤ f b :=
    fun a ha b hb ↦ StrongConvexOn.add_hasGradientWithinAt_add_le hconv ha hb (hgrad a)
  have hmono : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) →
      m * ‖y - z‖ ^ 2 ≤ ⟪f' y - f' z, y - z⟫_ℝ := fun y z hy hz ↦ by
    have := StrongConvexOn.mul_norm_sub_sq_le_inner_of_hasGradientWithinAt hconv hy hz
      (hgrad y) (hgrad z)
    rwa [real_inner_comm] at this
  -- the level set is compact, so `f` has a minimizer
  have hcont : Continuous f :=
    continuous_iff_continuousAt.2 fun y ↦ (hf' y).differentiableAt.continuousAt
  have hclosed : IsClosed S := isClosed_le hcont continuous_const
  have hbound : S ⊆ Metric.closedBall (x 0) (2 * ‖f' (x 0)‖ / m) := by
    intro z hz
    have h := hgrowth (x 0) hx0 z hz
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (f' (x 0)) (z - x 0))
    have hz' : f z ≤ f (x 0) := hz
    rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hm]
    rcases (norm_nonneg (z - x 0)).eq_or_lt with h0 | h0
    · rw [← h0]
      nlinarith [norm_nonneg (f' (x 0))]
    · nlinarith
  have hcomp : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hclosed (Metric.isBounded_closedBall.subset hbound)
  obtain ⟨xs, hxsS, hxs⟩ := hcomp.exists_isMinOn ⟨x 0, hx0⟩ hcont.continuousOn
  have hmin : IsMinOn f univ xs := fun y _ ↦ by
    by_cases hy : y ∈ S
    · exact hxs hy
    · have hy' : f (x 0) < f y := not_le.1 hy
      exact (hxs hx0).trans hy'.le
  have hg0 : f' xs = 0 := gradient_eq_zero_of_isMinOn (hf' xs) hmin
  have hbdd : BddBelow (range fun k ↦ f (x k)) := ⟨f xs, by
    rintro _ ⟨k, rfl⟩
    exact hmin (mem_univ _)⟩
  have hlim := fun ε (hε : 0 < ε) ↦ bfgs_frequently_norm_lt hm hmono hcoco hbdd hB0 hB0pd hB hp
    hx hα hW hc₁ hc₂ hε
  have hpd := bfgs_isSymmetric_and_pos hB0 hB0pd hB hp hx hα hW hc₂
  have hanti := antitone_of_wolfeConditions hx (fun k ↦ (hα k).le) (fun k ↦ (hpd k).2.2.1) hW
    hc₁.le
  have hlev : ∀ k, x k ∈ S := fun k ↦ hanti (Nat.zero_le k)
  -- the values converge
  have hval : ∀ k, f (x k) - f xs ≤ ‖f' (x k)‖ ^ 2 / (2 * m) := by
    intro k
    have h := hgrowth (x k) (hlev k) xs hxsS
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (f' (x k)) (xs - x k))
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (m * ‖xs - x k‖ - ‖f' (x k)‖)]
  have hfval : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xs)) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (hmin (mem_univ _)),
      fun a ha ↦ ?_⟩
    have hε : 0 < Real.sqrt (m * (a - f xs)) := Real.sqrt_pos.2 (mul_pos hm (by linarith))
    obtain ⟨K, hK⟩ := (hlim _ hε).exists
    have hK2 : ‖f' (x K)‖ ^ 2 < m * (a - f xs) := by
      have := pow_lt_pow_left₀ hK (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (mul_pos hm (by linarith)).le] at this
    have hfK : f (x K) < a := by
      have h1 := hval K
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    filter_upwards [eventually_ge_atTop K] with k hk
    exact (hanti hk).trans_lt hfK
  -- the minimizer is unique
  have huniq : ∀ y, IsMinOn f univ y → y = xs := fun y hy ↦ by
    have hyS : y ∈ S := (hy (mem_univ xs)).trans (hmin (mem_univ (x 0)))
    have h := hgrowth xs hxsS y hyS
    rw [hg0, inner_zero_left, add_zero] at h
    have h1 : f y ≤ f xs := hy (mem_univ xs)
    have h2 : ‖y - xs‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h2 (sq_nonneg _))))
  -- the iterates converge
  refine ⟨xs, hmin, huniq, tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_tendsto_norm_sq ?_)⟩
  have hsq : ∀ k, ‖x k - xs‖ ^ 2 ≤ 2 / m * (f (x k) - f xs) := fun k ↦ by
    have h := hgrowth xs hxsS (x k) (hlev k)
    rw [hg0, inner_zero_left, add_zero] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  have hT : Tendsto (fun k ↦ 2 / m * (f (x k) - f xs)) atTop (𝓝 0) := by
    simpa using (hfval.sub_const (f xs)).const_mul (2 / m)
  exact squeeze_zero (fun k ↦ sq_nonneg _) hsq hT

/-- **Global convergence of BFGS with a Lipschitz gradient on the level set** [NW, Theorem 6.5][NW]:
for `f` with gradient `f'`, `m`-strongly convex (`m > 0`) on its level set `{y | f y ≤ f (x 0)}`
with `f'` `L`-Lipschitz there, the BFGS method from a symmetric positive definite `B 0` with
Wolfe steps converges to the unique minimizer of `f`. The two bounds give the cocoercivity
`‖f' y - f' z‖² ≤ (L² / m) ⟪f' y - f' z, y - z⟫` on the level set; NW's Hessian bounds (6.39)
give both, with `L = M`. -/
theorem bfgs_tendsto_of_lipschitzOn (hf' : ∀ y, HasGradientAt f (f' y) y) (hm : 0 < m)
    (hconv : StrongConvexOn {y | f y ≤ f (x 0)} m f) {L : ℝ}
    (hL : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ)
    (hB : ∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (f' (x (k + 1)) - f' (x k)))
    (hp : ∀ k, B k (p k) = -f' (x k)) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) :
    ∃ xs, IsMinOn f univ xs ∧ (∀ y, IsMinOn f univ y → y = xs) ∧ Tendsto x atTop (𝓝 xs) := by
  refine bfgs_tendsto (M := L ^ 2 / m) hf' hm hconv (fun y z hy hz ↦ ?_) hB0 hB0pd hB hp hx hα hW
    hc₁ hc₂
  have hmono := StrongConvexOn.mul_norm_sub_sq_le_inner_of_hasGradientWithinAt hconv hy hz
    (HasGradientAt.hasGradientWithinAt (hf' y)) (HasGradientAt.hasGradientWithinAt (hf' z))
  rw [real_inner_comm] at hmono
  have h1 : ‖f' y - f' z‖ ^ 2 ≤ L ^ 2 * ‖y - z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL y z hy hz) 2
  have h2 : L ^ 2 * ‖y - z‖ ^ 2 = L ^ 2 / m * (m * ‖y - z‖ ^ 2) := by
    field_simp
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hmono (by positivity))

/-- **Global convergence of BFGS for strongly convex functions with a Lipschitz gradient** (the
case of [NW, Theorem 6.5][NW] where the Hessian bounds hold on the whole space): for `f`
`m`-strongly convex on `E` (`m > 0`) with an `L`-Lipschitz gradient, the BFGS method from a
symmetric positive definite `B 0` with Wolfe steps converges to the unique minimizer of `f`. -/
theorem bfgs_tendsto_of_strongConvexOn (hf' : ∀ y, HasGradientAt f (f' y) y) (hm : 0 < m)
    (hf : StrongConvexOn univ m f) {L : ℝ} (hL : ∀ y z, ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ)
    (hB : ∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (f' (x (k + 1)) - f' (x k)))
    (hp : ∀ k, B k (p k) = -f' (x k)) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) :
    ∃ xs, IsMinOn f univ xs ∧ (∀ y, IsMinOn f univ y → y = xs) ∧ Tendsto x atTop (𝓝 xs) := by
  have hcvx : ConvexOn ℝ univ f := UniformConvexOn.convexOn hf fun r ↦ by
    simp only [Pi.zero_apply]
    positivity
  have hS : StrongConvexOn {y | f y ≤ f (x 0)} m f :=
    ⟨by simpa using hcvx.convex_le (f (x 0)),
      fun a _ b _ s t hs ht hst ↦ hf.2 (mem_univ a) (mem_univ b) hs ht hst⟩
  exact bfgs_tendsto_of_lipschitzOn hf' hm hS (fun y z _ _ ↦ hL y z) hB0 hB0pd hB hp hx hα hW hc₁
    hc₂

end Convergence

/-! ### The Dennis–Moré characterization of superlinear convergence -/

section DennisMore

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {G : E → F} {A : E →L[ℝ] F} {B : ℕ → E →L[ℝ] F} {x p : ℕ → E} {xs : E}

/-- The error of a quasi-Newton step:
`A (x (k + 1) - x⋆) = (A - B k) (p k) - (G (x k) - A (x k - x⋆))` for `x (k + 1) = x k + p k`
and `B k (p k) = -G (x k)`. -/
private theorem apply_sub_eq (hx : ∀ k, x (k + 1) = x k + p k) (hB : ∀ k, B k (p k) = -G (x k))
    (k : ℕ) :
    A (x (k + 1) - xs) = (A - B k) (p k) - (G (x k) - A (x k - xs)) := by
  rw [sub_apply, hB k, hx k, show x k + p k - xs = (x k - xs) + p k by abel,
    map_add]
  abel

/-- `G (x k) - A (x k - x⋆) = o(x k - x⋆)` along a sequence `x k → x⋆` if `A` is the derivative
of `G` at `x⋆` and `G x⋆ = 0`. -/
private theorem isLittleO_apply_sub (hG : HasFDerivAt G A xs) (hGxs : G xs = 0)
    (hlim : Tendsto x atTop (𝓝 xs)) :
    (fun k ↦ G (x k) - A (x k - xs)) =o[atTop] fun k ↦ x k - xs := by
  have := hG.isLittleO.comp_tendsto hlim
  simpa [Function.comp_def, hGxs] using this

omit [NormedSpace ℝ E] in
/-- Superlinear convergence `x (k + 1) - x⋆ = o(x k - x⋆)` implies `x k → x⋆`: eventually
`‖x (k + 1) - x⋆‖ ≤ ‖x k - x⋆‖ / 2`. -/
theorem tendsto_of_isLittleO_sub (hsup : (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs) :
    Tendsto x atTop (𝓝 xs) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hsup.def (by norm_num : (0 : ℝ) < 1 / 2))
  have hgeom : ∀ n, ‖x (n + K) - xs‖ ≤ (1 / 2) ^ n * ‖x K - xs‖ := fun n ↦ by
    simpa using le_geom (u := fun n ↦ ‖x (n + K) - xs‖) (c := 1 / 2) (by norm_num) n fun n _ ↦ by
      rw [show n + 1 + K = n + K + 1 by ring]
      exact hK (n + K) (Nat.le_add_left K n)
  refine tendsto_sub_nhds_zero_iff.1 ((tendsto_add_atTop_iff_nat K).1 ?_)
  refine squeeze_zero_norm hgeom ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_const ‖x K - xs‖

/-- **Superlinear convergence from a vanishing residual of the linearization**: for steps
`x (k + 1) = x k + p k` (for all large `k`) converging to a zero `x⋆` of `G` at which `G` has a
derivative `A` with `μ ‖v‖ ≤ ‖A v‖` (`μ > 0`), the condition `G (x k) + A (p k) = o(‖p k‖)`
implies superlinear convergence, `x (k + 1) - x⋆ = o(‖x k - x⋆‖)`. This is the core of the
sufficiency part of [NW, Theorem 3.7][NW] (`ConvexAnalysis.isLittleO_sub_of_dennisMore`, where
`G (x k) + A (p k) = -(B k - A) (p k)`) and of [NW, Theorem 3.6 (ii)][NW], where the condition
is (3.35) with the Hessian at `x⋆`. -/
theorem isLittleO_sub_of_isLittleO_add_apply (hG : HasFDerivAt G A xs) (hGxs : G xs = 0)
    (hx : ∀ᶠ k in atTop, x (k + 1) = x k + p k) (hlim : Tendsto x atTop (𝓝 xs)) {μ : ℝ}
    (hμ : 0 < μ) (hA : ∀ v, μ * ‖v‖ ≤ ‖A v‖)
    (hres : (fun k ↦ G (x k) + A (p k)) =o[atTop] p) :
    (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs := by
  have hR := isLittleO_apply_sub hG hGxs hlim
  rw [isLittleO_iff]
  intro c hc
  set d := min (μ / 2) (μ * c / 4) with hd
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  filter_upwards [hR.def hd0, hres.def hd0, hx] with k h1 h2 hxk
  have hp : p k = (x (k + 1) - xs) - (x k - xs) := by rw [hxk]; abel
  have h3 : ‖p k‖ ≤ ‖x (k + 1) - xs‖ + ‖x k - xs‖ := by
    rw [hp]
    exact norm_sub_le _ _
  have heq : A (x (k + 1) - xs) = (G (x k) + A (p k)) - (G (x k) - A (x k - xs)) := by
    rw [hxk, show x k + p k - xs = (x k - xs) + p k by abel, map_add]
    abel
  have h5 : μ * ‖x (k + 1) - xs‖ ≤ d * ‖x (k + 1) - xs‖ + 2 * d * ‖x k - xs‖ := by
    calc μ * ‖x (k + 1) - xs‖ ≤ ‖A (x (k + 1) - xs)‖ := hA _
      _ ≤ ‖G (x k) + A (p k)‖ + ‖G (x k) - A (x k - xs)‖ := by
        rw [heq]
        exact norm_sub_le _ _
      _ ≤ d * (‖x (k + 1) - xs‖ + ‖x k - xs‖) + d * ‖x k - xs‖ := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hd0.le)
      _ = d * ‖x (k + 1) - xs‖ + 2 * d * ‖x k - xs‖ := by ring
  have hd1 : d ≤ μ / 2 := min_le_left _ _
  have hd2 : d ≤ μ * c / 4 := min_le_right _ _
  have h6 : μ / 2 * ‖x (k + 1) - xs‖ ≤ μ / 2 * (c * ‖x k - xs‖) := by
    nlinarith [norm_nonneg (x (k + 1) - xs), norm_nonneg (x k - xs)]
  exact le_of_mul_le_mul_left h6 (by positivity)

/-- **Dennis–Moré, sufficiency** ([NW, Theorem 3.7][NW], the direction "(3.36) ⇒ superlinear"):
for the iteration `x (k + 1) = x k + p k` with `B k (p k) = -G (x k)`, converging to a zero `x⋆`
of `G` at which `G` has a derivative `A` with `μ ‖v‖ ≤ ‖A v‖` (`μ > 0`), the condition
`(B k - A) (p k) = o(‖p k‖)` implies superlinear convergence,
`x (k + 1) - x⋆ = o(‖x k - x⋆‖)`. For `G = ∇f`, `A = ∇²f x⋆` positive definite and `B k` the
quasi-Newton matrices this is NW's statement; here `G` is any map between normed spaces that is
differentiable at `x⋆` (NW: `f` twice continuously differentiable). -/
theorem isLittleO_sub_of_dennisMore (hG : HasFDerivAt G A xs) (hGxs : G xs = 0)
    (hx : ∀ k, x (k + 1) = x k + p k) (hB : ∀ k, B k (p k) = -G (x k))
    (hlim : Tendsto x atTop (𝓝 xs)) {μ : ℝ} (hμ : 0 < μ) (hA : ∀ v, μ * ‖v‖ ≤ ‖A v‖)
    (hDM : (fun k ↦ (B k - A) (p k)) =o[atTop] p) :
    (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs := by
  refine isLittleO_sub_of_isLittleO_add_apply hG hGxs (Eventually.of_forall hx) hlim hμ hA ?_
  have e : (fun k ↦ G (x k) + A (p k)) = fun k ↦ -((B k - A) (p k)) := by
    funext k
    rw [sub_apply, hB k]
    abel
  rw [e]
  exact hDM.neg_left

/-- **Dennis–Moré, necessity** ([NW, Theorem 3.7][NW], the direction "superlinear ⇒ (3.36)"):
for the iteration `x (k + 1) = x k + p k` with `B k (p k) = -G (x k)`, converging superlinearly
to a zero `x⋆` of `G` at which `G` has the derivative `A`, `(B k - A) (p k) = o(‖p k‖)`. No
condition on `A` is needed in this direction, and the convergence `x k → x⋆` follows from the
superlinear rate (`ConvexAnalysis.tendsto_of_isLittleO_sub`). -/
theorem dennisMore_of_isLittleO_sub (hG : HasFDerivAt G A xs) (hGxs : G xs = 0)
    (hx : ∀ k, x (k + 1) = x k + p k) (hB : ∀ k, B k (p k) = -G (x k))
    (hsup : (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs) :
    (fun k ↦ (B k - A) (p k)) =o[atTop] p := by
  have hR := isLittleO_apply_sub hG hGxs (tendsto_of_isLittleO_sub hsup)
  -- `x k - x⋆ = O(p k)`
  have hep : (fun k ↦ x k - xs) =O[atTop] p := by
    rw [isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hsup.def (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
    have hp : x k - xs = (x (k + 1) - xs) - p k := by rw [hx k]; abel
    have : ‖x k - xs‖ ≤ ‖x (k + 1) - xs‖ + ‖p k‖ := by
      rw [hp]
      exact norm_sub_le _ _
    linarith
  have h1 : (fun k ↦ A (x (k + 1) - xs)) =o[atTop] fun k ↦ x k - xs :=
    (A.isBigO_comp _ _).trans_isLittleO hsup
  have h2 : (fun k ↦ (B k - A) (p k)) =
      fun k ↦ -(A (x (k + 1) - xs) + (G (x k) - A (x k - xs))) := by
    funext k
    have h := apply_sub_eq (A := A) (xs := xs) hx hB k
    rw [← neg_sub A (B k), neg_apply]
    congr 1
    rw [h]
    abel
  rw [h2]
  exact ((h1.add hR).trans_isBigO hep).neg_left

/-- **The Dennis–Moré characterization of superlinear convergence** [NW, Theorem 3.7][NW]: for
the iteration `x (k + 1) = x k + p k`, `B k (p k) = -G (x k)`, converging to a zero `x⋆` of `G` at
which `G` has the derivative `A` with `μ ‖v‖ ≤ ‖A v‖` (`μ > 0`), the convergence is superlinear,
`x (k + 1) - x⋆ = o(‖x k - x⋆‖)`, iff `(B k - A) (p k) = o(‖p k‖)`. -/
theorem isLittleO_sub_iff_dennisMore (hG : HasFDerivAt G A xs) (hGxs : G xs = 0)
    (hx : ∀ k, x (k + 1) = x k + p k) (hB : ∀ k, B k (p k) = -G (x k))
    (hlim : Tendsto x atTop (𝓝 xs)) {μ : ℝ} (hμ : 0 < μ) (hA : ∀ v, μ * ‖v‖ ≤ ‖A v‖) :
    ((fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs) ↔
      (fun k ↦ (B k - A) (p k)) =o[atTop] p :=
  ⟨dennisMore_of_isLittleO_sub hG hGxs hx hB,
    isLittleO_sub_of_dennisMore hG hGxs hx hB hlim hμ hA⟩

/-- **The Dennis–Moré characterization in finite dimension** [NW, Theorem 3.7][NW]: as
`isLittleO_sub_iff_dennisMore`, for an injective derivative `A` on a finite-dimensional space
(for instance a positive definite Hessian `∇²f x⋆`, as in NW). -/
theorem isLittleO_sub_iff_dennisMore_of_injective [ProperSpace E]
    (hG : HasFDerivAt G A xs) (hGxs : G xs = 0) (hx : ∀ k, x (k + 1) = x k + p k)
    (hB : ∀ k, B k (p k) = -G (x k)) (hlim : Tendsto x atTop (𝓝 xs))
    (hA : Function.Injective A) :
    ((fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs) ↔
      (fun k ↦ (B k - A) (p k)) =o[atTop] p := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨K, hK, hAK⟩ := (LinearMap.injective_iff_antilipschitz (A : E →ₗ[ℝ] F)).1 hA
  have hK' : (0 : ℝ) < K := hK
  refine isLittleO_sub_iff_dennisMore hG hGxs hx hB hlim (inv_pos.2 hK') fun v ↦ ?_
  have := ContinuousLinearMap.bound_of_antilipschitz A hAK v
  rw [inv_mul_le_iff₀ hK']
  exact this

end DennisMore

end ConvexAnalysis
