/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.TrustRegion

/-!
# Nonlinear least squares

Least-squares problems `f (x) = ‖r (x)‖² / 2` [NW, Chapter 10][NW] for a residual `r : E → F`
between real Hilbert spaces with Jacobian `J (x)` (the derivative of `r`, written
`HasFDerivAt r (J x) x`): the gradient `J† r` and the Hessian, the Gauss–Newton method (descent,
angle condition, global convergence with Wolfe steps, local convergence), and the
Levenberg–Marquardt method (the subproblem and its multiplier, the step `p (λ)` as a function of
`λ`, global convergence as a trust-region method).

## Main definitions

* `ConvexAnalysis.levenbergMarquardtStep A r λ`: the Levenberg–Marquardt step
  `p (λ) = -(A† A + λ I)⁻¹ A† r` [NW, (10.33)][NW].

## Main statements

* `ConvexAnalysis.hasGradientAt_norm_sq_div_two`, `ConvexAnalysis.hasFDerivAt_adjoint_apply`: the
  gradient `∇f = J† r` (10.4) and the Hessian `J† J + (v ↦ (J' v)† r)` (10.5).
* `ConvexAnalysis.quadraticModel_adjoint_comp_self`: the Gauss–Newton model (10.32) is
  `‖J p + r‖² / 2`; `ConvexAnalysis.isMinOn_univ_norm_apply_add_sq_iff`: Gauss–Newton steps
  (10.23) are the minimizers of `‖J p + r‖² / 2` (10.26).
* `ConvexAnalysis.inner_adjoint_apply_eq_neg_norm_sq`, `ConvexAnalysis.gaussNewton_inner_neg`:
  **Gauss–Newton directions are descent directions** (10.25), strictly unless `J† r = 0` (no full
  rank needed); `ConvexAnalysis.gaussNewton_angle`: the angle condition `cos θ ≥ γ / β` under the
  full-rank condition (10.28) and `‖J‖ ≤ β` (NW: `γ² / β²`).
* `ConvexAnalysis.gaussNewton_tendsto_gradient`,
  `ConvexAnalysis.gaussNewton_tendsto_gradient_of_lipschitz`: **global convergence of the
  Gauss–Newton method with Wolfe steps** [NW, Theorem 10.1][NW], `J (x k)† r (x k) → 0`.
* `ConvexAnalysis.gaussNewton_norm_add_sub_le`: one Gauss–Newton step near a stationary point,
  `‖x + p - xs‖ ≤ σ / γ² ‖x - xs‖ + (L / (2 γ) + M / γ²) ‖x - xs‖²` (the estimate (10.30));
  `ConvexAnalysis.gaussNewton_mem_closedBall_and_norm_sub_le`, `ConvexAnalysis.gaussNewton_tendsto`:
  **local linear convergence**; `ConvexAnalysis.gaussNewton_tendsto_of_sq`: **local quadratic
  convergence** for `σ = 0` (NW's case `H (x⋆) = 0`), and
  `ConvexAnalysis.gaussNewton_tendsto_of_eq_zero` for zero residuals.
* `ConvexAnalysis.isMinOn_closedBall_norm_apply_add_sq_iff`: **the Levenberg–Marquardt subproblem**
  [NW, Lemma 10.2][NW]; `ConvexAnalysis.levenbergMarquardt_pos_iff`: its multiplier is positive iff
  no Gauss–Newton step lies in the trust region;
  `ConvexAnalysis.levenbergMarquardt_decrease_of_isMinOn`: exact solutions satisfy (10.42) with
  `c₁ = 1/2`.
* `ConvexAnalysis.norm_le_norm_of_apply_add_smul_eq_neg`,
  `ConvexAnalysis.norm_lt_norm_of_apply_add_smul_eq_neg`,
  `ConvexAnalysis.antitoneOn_norm_levenbergMarquardtStep`,
  `ConvexAnalysis.strictAntiOn_norm_levenbergMarquardtStep`,
  `ConvexAnalysis.tendsto_levenbergMarquardtStep_atTop`: **`‖p (λ)‖` decreases to `0`**, strictly
  if `A† r ≠ 0` ([NW, (4.39), (4.40)][NW]);
  `ConvexAnalysis.adjoint_apply_levenbergMarquardtStep_add`,
  `ConvexAnalysis.adjoint_apply_levenbergMarquardtStep_zero`,
  `ConvexAnalysis.eq_levenbergMarquardtStep_of_pos`,
  `ConvexAnalysis.eq_levenbergMarquardtStep_zero`,
  `ConvexAnalysis.isMinOn_levenbergMarquardtStep`: `p (λ)` is the solution of (10.33), the
  Gauss–Newton step for `λ = 0` under the full-rank condition, and solves the subproblem with
  `Δ = ‖p (λ)‖`.
* `ConvexAnalysis.levenbergMarquardt_tendsto_gradient`,
  `ConvexAnalysis.levenbergMarquardt_tendsto_gradient_of_isBounded`: **global convergence of the
  Levenberg–Marquardt method** [NW, Theorem 10.3][NW], from Theorem 4.6;
  `ConvexAnalysis.levenbergMarquardt_frequently_norm_lt`: the form of Theorem 4.5 for
  `0 ≤ η < 1/4`.

## Implementation notes

Residuals map a real Hilbert space `E` to a real Hilbert space `F` (NW: `ℝⁿ → ℝᵐ` with `m ≥ n`,
which plays no role); NW's `Jᵀ` is Mathlib's adjoint `ContinuousLinearMap.adjoint`, which needs
complete spaces (finite-dimensional spaces are complete). The Jacobian is a map
`J : E → E →L[ℝ] F` with `HasFDerivAt r (J x) x` where differentiability is needed, as the
Hessians of `NewtonLineSearch.lean`. Gauss–Newton directions are given by the normal equations
`J† J p = -J† r` (10.23), and Levenberg–Marquardt steps by `J† J p + λ p = -J† r` (10.33), as
hypotheses on `p`; `ConvexAnalysis.levenbergMarquardtStep` solves the latter.

Theorem 10.1 follows from Zoutendijk's theorem in the library form
`ConvexAnalysis.tendsto_gradient_of_wolfeConditions` and the angle condition, as in NW. Its
hypotheses are needed only on the level set `{y | ‖r y‖ ≤ ‖r (x 0)‖}` (NW: on a neighbourhood of
a bounded level set), the full-rank condition only at the iterates, and no differentiability is
used: the Wolfe conditions are taken with the field `J† r` in place of the gradient, which it is
when `J` is the derivative of `r`, and then the conclusion is `∇f (x k) → 0`. A run may reach a
stationary point, where the direction is `0` (`ConvexAnalysis.gaussNewton_gradient_eq_zero_of_le`).
The angle bound `γ / β` is sharper than NW's `γ² / β²`.

NW derive the local estimate (10.30),
`‖x k + p k - x⋆‖ ≲ ‖(J† J (x⋆))⁻¹ H (x⋆)‖ ‖x k - x⋆‖ + O (‖x k - x⋆‖²)` with
`H = ∑ r_j ∇² r_j`, by an argument "similar to" the one for Newton's method, assuming a Lipschitz
`H`, and conclude quadratic convergence for `H (x⋆) = 0`. Here the estimate is proved without
second derivatives: `H (x⋆)` is replaced by constants `σ`, `M` with
`‖(J (x) - J (x⋆))† r (x⋆)‖ ≤ σ ‖x - x⋆‖ + M ‖x - x⋆‖²` near `x⋆` (if `J` is differentiable at
`x⋆`, the derivative of `x ↦ J (x)† r (x⋆)` there is `H (x⋆)`, so `‖H (x⋆)‖ ≤ σ` and `σ / γ²`
bounds NW's constant; `σ = L ‖r (x⋆)‖`, `M = 0` is always admissible, and `σ = 0` when
`H (x⋆) = 0` and `H` is Lipschitz), `(J† J)⁻¹` by the full-rank constant `1 / γ²`, and the
Lipschitz constant of `H` by that of `J`. NW's quadratic case `H (x⋆) = 0` is `σ = 0`, and zero
residuals give `σ = M = 0`. The asymptotic constant `‖(J† J (x⋆))⁻¹ H (x⋆)‖` itself is not
formalized.

Lemma 10.2 is the Moré–Sorensen theorem `ConvexAnalysis.isMinOn_quadraticModel_iff` for the model
Hessian `J† J`, whose condition (4.8c) holds automatically. NW's text before the lemma says that
when the Gauss–Newton step does not lie strictly inside the trust region, the multiplier is
positive. This fails on the boundary: if `‖p^GN‖ = Δ` (full rank), `p^GN` is the solution and
`λ = 0` is its only multiplier (for `A = id` on `ℝ`, `r = -1`, `Δ = 1`). For rank-deficient `J`
it fails also strictly outside, unless `p^GN` is the minimum-norm Gauss–Newton step: for
`J = [1 0]`, `r = -1`, `Δ = 2`, the step `p^GN = (1, 5)` lies outside, but the Gauss–Newton step
`(1, 0)` lies inside, so every multiplier is `0` (both in `verify/NonVacuity.lean`). The correct
dichotomy is `ConvexAnalysis.levenbergMarquardt_pos_iff`: `λ > 0` iff no Gauss–Newton step lies
in the closed trust region. The monotonicity of `‖p (λ)‖`, which NW read off the eigenvalue
decomposition (4.38), (4.39) (as nonincreasing), is proved from the two equations only, for any
positive semidefinite `B` (not necessarily symmetric), strictly if `g ≠ 0`.

Theorem 10.3 follows from the trust-region theorems of `TrustRegion.lean`, as in NW, with the
model Hessians `B k = J (x k)† J (x k)`. `ConvexAnalysis.levenbergMarquardt_tendsto_gradient` takes
the hypotheses on a set `N` containing a uniform neighbourhood `S (R₀)` of the level set (the
level set may be unbounded): `J` is the derivative of `r`, bounded by `β` and Lipschitz on `N`,
and (10.42) holds with a bound `β²` of `‖J k† J k‖`, which NW's form implies. No Lipschitz or norm
bound of `r` is assumed: on `S (R₀ / 2)` both follow from `‖J‖ ≤ β` by the mean value theorem on
balls of radius `R₀ / 2`, which lie in `S (R₀)`.
`ConvexAnalysis.levenbergMarquardt_tendsto_gradient_of_isBounded` has NW's hypotheses (finite
dimension, `r` continuous, bounded level set, an open `N` around it on which `J` is the Lipschitz
derivative of `r`, (10.42) with `‖J k† J k‖`) and obtains `S (R₀) ⊆ N` and the bounds by
compactness.

The local convergence of the Levenberg–Marquardt method for zero residuals is
`ConvexAnalysis.levenbergMarquardt_convergesQQuadratically` and
`ConvexAnalysis.levenbergMarquardt_convergesQSuperlinearly` in `TrustRegionLocal.lean`.

Left out: the linear least-squares algorithms of Section 10.2 (QR, SVD, conjugate gradients); the
implementation of the Levenberg–Marquardt method (the QR updates (10.36)–(10.38) and the scaled
trust regions (10.39)–(10.41)); the methods for large-residual
problems and orthogonal distance regression (Sections 10.3, 10.4); the continuity of
`λ ↦ p (λ)` and the existence of `λ` with `‖p (λ)‖ = Δ`; and the monotonicity of `‖p (λ)‖` for
`-γ² < λ < 0` under full rank (NW's interval `(-λ₁, ∞)`; the method uses `λ ≥ 0`).

Mathlib has no Gauss–Newton or Levenberg–Marquardt method; it characterizes linear least-squares
minimizers by the normal equations
(`ContinuousLinearMap.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero`, from Mathlib PR
#42122). No open Mathlib PR proposes these methods (searched on 2026-12-03 for Gauss-Newton,
Levenberg, Marquardt, nonlinear least squares, least squares; the open PR #39735 on the limit of
Tikhonov-regularized inverses of matrices is related to `p (λ)` as `λ → 0` but not used). optlib
has none. ReasBook's formalization of [Sun–Yuan][SunYuan2006] (branch v4.30.0) treats nonlinear
least squares in its Chapter 7 with matrices on `EuclideanSpace ℝ (Fin n)`: local rates of the
Gauss–Newton method for `C²` residuals (its Theorems 7.2.2–7.2.4), the strict decrease of the
Levenberg–Marquardt step norm and of its angle with `-g` (Theorems 7.3.1, 7.3.2), the subproblem
(Theorems 7.3.3, 7.3.4), condition numbers (Theorem 7.3.5) and a Levenberg–Marquardt method with
Armijo steps (Theorem 7.3.6); its Theorems 7.3.7, 7.3.8, 7.3.10 and 7.4.3 contain `sorry` there and
are proved, 7.4.3 with changed hypotheses, on its later branch `book/optimization-lean432`. Nothing
is adapted from it.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Chapter 10
  ((10.4), (10.5), (10.23)–(10.34), (10.42), Theorems 10.1, 10.3, Lemma 10.2), and Section 4.3
  ((4.38)–(4.40)).
* [K. Levenberg, *A method for the solution of certain non-linear problems in least
  squares*][Levenberg1944], Quart. Appl. Math. 2 (1944), 164–168.
* [D. W. Marquardt, *An algorithm for least-squares estimation of nonlinear
  parameters*][Marquardt1963], J. SIAM 11 (1963), 431–441.
* [J. J. Moré, D. C. Sorensen, *Computing a trust region step*][MoreSorensen1983], SIAM J. Sci.
  Stat. Comput. 4 (1983), 553–572.
* [W. Sun, Y.-X. Yuan, *Optimization Theory and Methods: Nonlinear Programming*][SunYuan2006],
  Springer, 2006, Chapter 7.

## Tags

nonlinear least squares, Gauss–Newton method, Levenberg–Marquardt method, normal equations,
trust region, global convergence, local convergence
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-! ### The least-squares function, its gradient and Hessian -/

section Basic

variable {r : E → F} {J : E → E →L[ℝ] F} {x : E}

/-- **The gradient of a least-squares function** [NW, (10.4)][NW]: if `J x` is the derivative
(Jacobian) of the residual `r` at `x`, then `f = ‖r‖² / 2` has the gradient `∇f (x) = J† r`. -/
theorem hasGradientAt_norm_sq_div_two (hr : HasFDerivAt r (J x) x) :
    HasGradientAt (fun y ↦ ‖r y‖ ^ 2 / 2) ((J x).adjoint (r x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := hr.norm_sq.mul_const (2⁻¹ : ℝ)
  convert h using 1
  · funext y
    ring
  ext v
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- **The Hessian of a least-squares function** [NW, (10.5)][NW]: if `J x` is the derivative of
`r` at `x` and `J'` the derivative of `J` at `x`, then the map `y ↦ J (y)† r (y)` has the
derivative `T v = J† J v + (J' v)† r`, the sum of the Gauss–Newton term `J† J` and of the term
`∑ r_j ∇² r_j` of [NW], written `v ↦ (J' v)† r`. `T` is the Hessian `∇² f (x)` of
`f = ‖r‖² / 2` when `J y` is the derivative of `r` at every `y` near `x` (then `y ↦ J (y)† r (y)`
is the gradient of `f` near `x`, `ConvexAnalysis.hasGradientAt_norm_sq_div_two`). -/
theorem hasFDerivAt_adjoint_apply {J' : E →L[ℝ] E →L[ℝ] F} {T : E →L[ℝ] E}
    (hr : HasFDerivAt r (J x) x) (hJ : HasFDerivAt J J' x)
    (hT : ∀ v, T v = (J x).adjoint (J x v) + (J' v).adjoint (r x)) :
    HasFDerivAt (fun y ↦ (J y).adjoint (r y)) T x := by
  have h1 := ((ContinuousLinearMap.adjoint : (E →L[ℝ] F) ≃ₗᵢ⋆[ℝ] (F →L[ℝ] E)
    ).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := J x)).comp x hJ
  have h2 := h1.clm_apply hr
  convert h2 using 1
  · rfl
  · ext v
    rw [hT]
    simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [InnerProductSpace ℝ F]
  [CompleteSpace F] in
/-- `‖u‖² / 2 ≤ ‖v‖² / 2` iff `‖u‖ ≤ ‖v‖`. -/
theorem norm_sq_div_two_le_iff {u v : F} : ‖u‖ ^ 2 / 2 ≤ ‖v‖ ^ 2 / 2 ↔ ‖u‖ ≤ ‖v‖ := by
  rw [div_le_div_iff_of_pos_right two_pos, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
    two_ne_zero]

/-- `⟪A† A z, z⟫ = ‖A z‖²` (Mathlib's `ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left`,
in the real form without `A† ∘L A`). -/
theorem inner_adjoint_apply_apply_self (A : E →L[ℝ] F) (z : E) :
    ⟪A.adjoint (A z), z⟫_ℝ = ‖A z‖ ^ 2 := by
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left, RCLike.re_to_real,
    ContinuousLinearMap.comp_apply]

/-- `A† A` is symmetric. -/
theorem isSymmetric_adjoint_comp_self (A : E →L[ℝ] F) :
    ((A.adjoint ∘L A : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
  A.isPositive_adjoint_comp_self.isSymmetric

/-- **The Gauss–Newton model** [NW, (10.32)][NW]: the quadratic model with value `‖r‖² / 2`,
gradient `A† r` and model Hessian `A† A` is `p ↦ ‖A p + r‖² / 2`, the objective of
[NW, (10.26), (10.31)][NW]. -/
theorem quadraticModel_adjoint_comp_self (A : E →L[ℝ] F) (r : F) (p : E) :
    quadraticModel (‖r‖ ^ 2 / 2) (A.adjoint r) (A.adjoint ∘L A) p = ‖A p + r‖ ^ 2 / 2 := by
  rw [quadraticModel, ContinuousLinearMap.comp_apply, inner_adjoint_apply_apply_self,
    ContinuousLinearMap.adjoint_inner_left,
    norm_add_sq_real, real_inner_comm]
  ring

end Basic

/-! ### The Gauss–Newton method -/

section GaussNewton

variable {A : E →L[ℝ] F} {r : F} {p : E} {γ β : ℝ}

/-- **The Gauss–Newton step minimizes the linearized least-squares function**
[NW, (10.23), (10.26)][NW]: `p` minimizes `‖A p + r‖² / 2` iff `A† A p = -A† r` (Mathlib's
`ContinuousLinearMap.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero`). -/
theorem isMinOn_univ_norm_apply_add_sq_iff :
    IsMinOn (fun q ↦ ‖A q + r‖ ^ 2 / 2) univ p ↔ A.adjoint (A p) = -A.adjoint r := by
  have e : ∀ q, ‖A q + r‖ = ‖-r - A q‖ := fun q ↦ by
    rw [← norm_neg, neg_add', sub_eq_add_neg, add_comm, ← sub_eq_add_neg]
  rw [isMinOn_univ_iff]
  simp only [norm_sq_div_two_le_iff, e]
  rw [A.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero, map_sub, map_neg,
    sub_eq_zero, eq_comm]

/-- **The Gauss–Newton direction is a descent direction** [NW, (10.25)][NW]:
`⟪∇f, p⟫ = ⟪A† r, p⟫ = -‖A p‖²`. -/
theorem inner_adjoint_apply_eq_neg_norm_sq (h : A.adjoint (A p) = -A.adjoint r) :
    ⟪A.adjoint r, p⟫_ℝ = -‖A p‖ ^ 2 := by
  rw [← neg_neg (A.adjoint r), ← h, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The full-rank condition `γ ‖z‖ ≤ ‖A z‖` with `γ > 0` [NW, (10.28)][NW] makes `A` injective. -/
theorem injective_of_mul_norm_le (hγ : 0 < γ) (hA : ∀ z, γ * ‖z‖ ≤ ‖A z‖) :
    Function.Injective A := by
  refine (injective_iff_map_eq_zero A).2 fun z hz ↦ norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
  have := hA z
  rw [hz, norm_zero] at this
  exact nonpos_of_mul_nonpos_right this hγ

/-- For injective `A` (for example under the full-rank condition (10.28),
`ConvexAnalysis.injective_of_mul_norm_le`), the Gauss–Newton direction is zero iff the gradient
`A† r` is. -/
theorem gaussNewton_eq_zero_iff (hA : Function.Injective A)
    (h : A.adjoint (A p) = -A.adjoint r) : p = 0 ↔ A.adjoint r = 0 := by
  constructor
  · rintro rfl
    simpa using h.symm
  · intro hg
    have h1 := inner_adjoint_apply_eq_neg_norm_sq h
    rw [hg, inner_zero_left] at h1
    have h2 : ‖A p‖ = 0 := by nlinarith [norm_nonneg (A p)]
    exact hA (by rw [norm_eq_zero.1 h2, map_zero])

/-- **Strict descent** [NW, (10.25)][NW]: the Gauss–Newton direction satisfies `⟪∇f, p⟫ < 0`
unless `∇f = A† r = 0`. No full rank is needed: `A† r ≠ 0` forces `A p ≠ 0` (NW argue with full
rank). -/
theorem gaussNewton_inner_neg (h : A.adjoint (A p) = -A.adjoint r) (hg : A.adjoint r ≠ 0) :
    ⟪A.adjoint r, p⟫_ℝ < 0 := by
  rw [inner_adjoint_apply_eq_neg_norm_sq h, neg_lt_zero]
  refine pow_pos (norm_pos_iff.2 fun hAp ↦ hg ?_) 2
  simpa [hAp] using h.symm

/-- **The angle condition of the Gauss–Newton method** (the proof of [NW, Theorem 10.1][NW]): if
`γ ‖z‖ ≤ ‖A z‖` and `‖A‖ ≤ β`, then `cos θ = -⟪∇f, p⟫ / (‖∇f‖ ‖p‖) ≥ γ / β` for the angle `θ`
between the Gauss–Newton direction `p` and `-∇f = -A† r`, in the form free of division. NW's
bound `γ² / β²` is weaker (`γ ≤ β` unless `E = 0`): from `‖A† r‖ = ‖A† A p‖ ≤ β ‖A p‖` and
`γ ‖p‖ ≤ ‖A p‖` instead of `‖A† A p‖ ≤ β² ‖p‖`. -/
theorem gaussNewton_angle (hγ : 0 ≤ γ) (hA : ∀ z, γ * ‖z‖ ≤ ‖A z‖) (hβ : ‖A‖ ≤ β)
    (h : A.adjoint (A p) = -A.adjoint r) :
    γ / β * (‖A.adjoint r‖ * ‖p‖) ≤ -⟪A.adjoint r, p⟫_ℝ := by
  rw [inner_adjoint_apply_eq_neg_norm_sq h, neg_neg]
  have h2 : ‖A.adjoint r‖ ≤ β * ‖A p‖ := by
    have e : ‖A.adjoint r‖ = ‖A.adjoint (A p)‖ := by rw [h, norm_neg]
    rw [e]
    refine (A.adjoint.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right hβ (norm_nonneg _)
  rcases eq_or_ne β 0 with rfl | hβ0
  · simp
  · have hβ' : 0 < β := lt_of_le_of_ne ((norm_nonneg _).trans hβ) (Ne.symm hβ0)
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ']
    calc γ * (‖A.adjoint r‖ * ‖p‖) = ‖A.adjoint r‖ * (γ * ‖p‖) := by ring
      _ ≤ (β * ‖A p‖) * ‖A p‖ := mul_le_mul h2 (hA p) (by positivity) (by positivity)
      _ = ‖A p‖ ^ 2 * β := by ring

/-- The gradient `J† r` of a least-squares function is Lipschitz where `r` and `J` are bounded and
Lipschitz: `‖A† u - B† v‖ ≤ ‖A - B‖ ‖u‖ + ‖B‖ ‖u - v‖`. -/
theorem norm_adjoint_apply_sub_adjoint_apply_le (A B : E →L[ℝ] F) (u v : F) :
    ‖A.adjoint u - B.adjoint v‖ ≤ ‖A - B‖ * ‖u‖ + ‖B‖ * ‖u - v‖ := by
  have e : A.adjoint u - B.adjoint v = (A - B).adjoint u + B.adjoint (u - v) := by
    simp only [map_sub, sub_apply]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((A - B).adjoint.le_opNorm u).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map]
  · refine (B.adjoint.le_opNorm _).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map]

/-- **The gradient of a least-squares function is Lipschitz** on a set `s` where `‖r‖ ≤ ρ`,
`‖J‖ ≤ β`, `r` is `Lr`-Lipschitz and `J` is `LJ`-Lipschitz (the first step of the proof of
[NW, Theorem 10.1][NW]). -/
theorem norm_adjoint_apply_sub_le_of_lipschitz {r : E → F} {J : E → E →L[ℝ] F} {s : Set E}
    {ρ Lr LJ : ℝ} (hρ : ∀ y ∈ s, ‖r y‖ ≤ ρ) (hβ : ∀ y ∈ s, ‖J y‖ ≤ β)
    (hr : ∀ y ∈ s, ∀ z ∈ s, ‖r y - r z‖ ≤ Lr * ‖y - z‖)
    (hJ : ∀ y ∈ s, ∀ z ∈ s, ‖J y - J z‖ ≤ LJ * ‖y - z‖) :
    ∀ y ∈ s, ∀ z ∈ s,
      ‖(J y).adjoint (r y) - (J z).adjoint (r z)‖ ≤ (LJ * ρ + β * Lr) * ‖y - z‖ := by
  intro y hy z hz
  refine (norm_adjoint_apply_sub_adjoint_apply_le _ _ _ _).trans ?_
  have h1 : ‖J y - J z‖ * ‖r y‖ ≤ LJ * ‖y - z‖ * ρ :=
    mul_le_mul (hJ y hy z hz) (hρ y hy) (norm_nonneg _) ((norm_nonneg _).trans (hJ y hy z hz))
  have h2 : ‖J z‖ * ‖r y - r z‖ ≤ β * (Lr * ‖y - z‖) :=
    mul_le_mul (hβ z hz) (hr y hy z hz) (norm_nonneg _) ((norm_nonneg _).trans (hβ z hz))
  nlinarith

end GaussNewton

/-! ### Global convergence of the Gauss–Newton method -/

section GaussNewtonGlobal

variable {r : E → F} {J : E → E →L[ℝ] F} {x p : ℕ → E} {α : ℕ → ℝ} {c₁ c₂ γ β : ℝ}

/-- A run of the Gauss–Newton method under the full-rank condition stays at a stationary point
once it reaches one: then the direction is `0`. -/
theorem gaussNewton_gradient_eq_zero_of_le
    (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hp : ∀ k, (J (x k)).adjoint (J (x k) (p k)) = -(J (x k)).adjoint (r (x k)))
    (hγ : 0 < γ) (hJγ : ∀ k z, γ * ‖z‖ ≤ ‖J (x k) z‖) {k₀ : ℕ}
    (hk₀ : (J (x k₀)).adjoint (r (x k₀)) = 0) {k : ℕ} (hk : k₀ ≤ k) :
    (J (x k)).adjoint (r (x k)) = 0 := by
  induction k, hk using Nat.le_induction with
  | base => exact hk₀
  | succ k _ ih =>
    have h0 := (gaussNewton_eq_zero_iff (injective_of_mul_norm_le hγ (hJγ k)) (hp k)).2 ih
    rwa [hx k, h0, smul_zero, add_zero]

/-- **Global convergence of the Gauss–Newton method** [NW, Theorem 10.1][NW], with the gradient
Lipschitz on the level set as hypothesis: for Gauss–Newton directions `p k` (10.23), steps
`α k ≥ 0` satisfying the Wolfe conditions (3.6) with `0 < c₁` and `c₂ < 1` for `f = ‖r‖² / 2`
with the field `J† r` in place of the gradient (it is the gradient `∇f` when `J` is the derivative
of `r`, `ConvexAnalysis.hasGradientAt_norm_sq_div_two`), the full-rank condition
`γ ‖z‖ ≤ ‖J (x k) z‖` (10.28) and `‖J (x k)‖ ≤ β` at the iterates, and `J† r` `L`-Lipschitz on
the level set `{y | ‖r y‖ ≤ ‖r (x 0)‖}`, `J (x k)† r (x k) → 0`; this is `∇f (x k) → 0` when `J`
is the derivative of `r`. As in Zoutendijk's theorem
`ConvexAnalysis.summable_inner_sq_div_norm_sq_of_wolfeConditions`, no differentiability is used:
`J` is any map, and `J† r` enters only through the Wolfe conditions. The iterates may reach a
stationary point, where the direction is `0`. -/
theorem gaussNewton_tendsto_gradient_of_lipschitz {L : ℝ}
    (hx : ∀ k, x (k + 1) = x k + α k • p k) (hα : ∀ k, 0 ≤ α k)
    (hp : ∀ k, (J (x k)).adjoint (J (x k) (p k)) = -(J (x k)).adjoint (r (x k)))
    (hW : ∀ k, WolfeConditions (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y)) c₁ c₂
      (x k) (p k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hγ : 0 < γ) (hJγ : ∀ k z, γ * ‖z‖ ≤ ‖J (x k) z‖)
    (hJβ : ∀ k, ‖J (x k)‖ ≤ β)
    (hL : ∀ y z, ‖r y‖ ≤ ‖r (x 0)‖ → ‖r z‖ ≤ ‖r (x 0)‖ →
      ‖(J y).adjoint (r y) - (J z).adjoint (r z)‖ ≤ L * ‖y - z‖) :
    Tendsto (fun k ↦ (J (x k)).adjoint (r (x k))) atTop (𝓝 0) := by
  by_cases h0 : ∃ k₀, (J (x k₀)).adjoint (r (x k₀)) = 0
  · obtain ⟨k₀, hk₀⟩ := h0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    exact (gaussNewton_gradient_eq_zero_of_le hx hp hγ hJγ hk₀ hk).symm
  push Not at h0
  -- `β ≥ γ > 0`, from a nonzero gradient
  have hβ : 0 < β := by
    set g := (J (x 0)).adjoint (r (x 0))
    have h1 := hJγ 0 g
    have h2 := (J (x 0)).le_opNorm g
    have h3 : 0 < ‖g‖ := norm_pos_iff.2 (h0 0)
    have h4 := mul_le_mul_of_nonneg_right (hJβ 0) h3.le
    have h5 : 0 < β * ‖g‖ := by linarith [mul_pos hγ h3]
    exact pos_of_mul_pos_left h5 h3.le
  refine tendsto_gradient_of_wolfeConditions (f := fun y ↦ ‖r y‖ ^ 2 / 2)
    (f' := fun y ↦ (J y).adjoint (r y)) hx hα
    (fun k ↦ gaussNewton_inner_neg (hp k) (h0 k)) hW hc₁ hc₂
    (fun y z hy hz ↦ hL y z (norm_sq_div_two_le_iff.1 hy) (norm_sq_div_two_le_iff.1 hz))
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ (δ := γ / β) (by positivity)
    fun k ↦ gaussNewton_angle hγ.le (hJγ k) (hJβ k) (hp k)

/-- **Global convergence of the Gauss–Newton method** [NW, Theorem 10.1][NW]: for Gauss–Newton
directions (10.23) with Wolfe steps (3.6), `0 < c₁`, `c₂ < 1`, if on the level set
`{y | ‖r y‖ ≤ ‖r (x 0)‖}` the residual `r` is `Lr`-Lipschitz, its Jacobian `J` is `LJ`-Lipschitz
and bounded by `β`, and the full-rank condition (10.28) holds at the iterates, then
`J (x k)† r (x k) → 0`; the Wolfe conditions are taken with the field `J† r` in place of the
gradient, so the conclusion is `∇f (x k) → 0` when `J` is the derivative of `r`. NW assume a
bounded level set and the smoothness and full-rank conditions on a neighbourhood of it; here the
level set may be unbounded, the conditions are needed only on the level set (the full rank only
at the iterates), and the spaces are real Hilbert spaces. -/
theorem gaussNewton_tendsto_gradient {Lr LJ : ℝ}
    (hx : ∀ k, x (k + 1) = x k + α k • p k) (hα : ∀ k, 0 ≤ α k)
    (hp : ∀ k, (J (x k)).adjoint (J (x k) (p k)) = -(J (x k)).adjoint (r (x k)))
    (hW : ∀ k, WolfeConditions (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y)) c₁ c₂
      (x k) (p k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hγ : 0 < γ) (hJγ : ∀ k z, γ * ‖z‖ ≤ ‖J (x k) z‖)
    (hJβ : ∀ y, ‖r y‖ ≤ ‖r (x 0)‖ → ‖J y‖ ≤ β)
    (hr : ∀ y z, ‖r y‖ ≤ ‖r (x 0)‖ → ‖r z‖ ≤ ‖r (x 0)‖ → ‖r y - r z‖ ≤ Lr * ‖y - z‖)
    (hJ : ∀ y z, ‖r y‖ ≤ ‖r (x 0)‖ → ‖r z‖ ≤ ‖r (x 0)‖ → ‖J y - J z‖ ≤ LJ * ‖y - z‖) :
    Tendsto (fun k ↦ (J (x k)).adjoint (r (x k))) atTop (𝓝 0) := by
  have hanti := antitone_of_wolfeConditions (f' := fun y ↦ (J y).adjoint (r y)) hx hα
    (fun k ↦ by
      rw [inner_adjoint_apply_eq_neg_norm_sq (hp k), neg_nonpos]
      positivity) hW hc₁.le
  have hS : ∀ k, ‖r (x k)‖ ≤ ‖r (x 0)‖ := fun k ↦ norm_sq_div_two_le_iff.1 (hanti (Nat.zero_le k))
  exact gaussNewton_tendsto_gradient_of_lipschitz hx hα hp hW hc₁ hc₂ hγ hJγ
    (fun k ↦ hJβ _ (hS k)) fun y z hy hz ↦
      norm_adjoint_apply_sub_le_of_lipschitz (s := {y | ‖r y‖ ≤ ‖r (x 0)‖}) (fun y hy ↦ hy)
        hJβ (fun y hy z hz ↦ hr y z hy hz) (fun y hy z hz ↦ hJ y z hy hz) y hy z hz

end GaussNewtonGlobal

/-! ### Local convergence of the Gauss–Newton method -/

section GaussNewtonLocal

variable {r : E → F} {J : E → E →L[ℝ] F} {xs : E} {γ L σ M : ℝ}

/-- **One step of the Gauss–Newton method near a stationary point** (the estimate (10.30) of
[NW, Section 10.3][NW]): let `xs` be a stationary point, `J xs† r xs = 0`, let `J` be the
derivative of `r` on a convex set `s` containing `xs` and `y`, `L`-Lipschitz relative to `y` on
`s`, let `J y` satisfy the full-rank condition `γ ‖z‖ ≤ ‖J y z‖` with `γ > 0`, and let
`‖(J y - J xs)† r xs‖ ≤ σ ‖y - xs‖ + M ‖y - xs‖²`. Then the unit Gauss–Newton step `p` from `y`
satisfies `‖y + p - xs‖ ≤ σ / γ² ‖y - xs‖ + (L / (2 γ) + M / γ²) ‖y - xs‖²`. The constants `σ`,
`M` measure the second-order term `H = ∑ r_j ∇² r_j` of the Hessian (10.5) at `xs`: if `J` is
differentiable at `xs`, the derivative of `y ↦ J (y)† r xs` there is `H (xs)`, and every
admissible `σ` has `‖H (xs)‖ ≤ σ`, so `σ / γ²` bounds NW's constant `‖(J† J)⁻¹ H‖`. The choice
`σ = L ‖r xs‖`, `M = 0` is always admissible, and so is `σ = 0` when `H (xs) = 0` and `H` is
Lipschitz near `xs` (NW's case of quadratic convergence), with `M` half its Lipschitz constant. -/
theorem gaussNewton_norm_add_sub_le {s : Set E} (hs : Convex ℝ s) {y p : E} (hy : y ∈ s)
    (hxs : xs ∈ s) (hr : ∀ z ∈ s, HasFDerivWithinAt r (J z) s z)
    (hJ : ∀ z ∈ s, ‖J z - J y‖ ≤ L * ‖z - y‖) (hγ : 0 < γ) (hJγ : ∀ z, γ * ‖z‖ ≤ ‖J y z‖)
    (hs0 : (J xs).adjoint (r xs) = 0)
    (hσ : ‖(J y - J xs).adjoint (r xs)‖ ≤ σ * ‖y - xs‖ + M * ‖y - xs‖ ^ 2)
    (hp : (J y).adjoint (J y p) = -(J y).adjoint (r y)) :
    ‖y + p - xs‖ ≤ σ / γ ^ 2 * ‖y - xs‖ + (L / (2 * γ) + M / γ ^ 2) * ‖y - xs‖ ^ 2 := by
  set A := J y
  set e := ‖y - xs‖ with he
  have hseg := hs.segment_subset hy hxs
  have hd : ‖r xs - r y - A (xs - y)‖ ≤ L / 2 * e ^ 2 := by
    have := norm_sub_sub_apply_le_of_segment_subset hseg hr
      (fun z hz ↦ hJ z (hseg hz))
    rwa [norm_sub_rev xs y] at this
  set d := r xs - r y - A (xs - y)
  set t := (J y - J xs).adjoint (r xs)
  set w := y + p - xs
  set T := σ * e + M * e ^ 2 with hT
  have key : A.adjoint (A w) = A.adjoint d - t := by
    have ht : t = A.adjoint (r xs) := by
      simp only [t, map_sub, sub_apply, hs0, sub_zero, A]
    have hw : w = (y - xs) + p := by simp only [w]; abel
    rw [ht, hw, map_add, map_add, hp]
    simp only [d, map_sub]
    abel
  -- `‖A w‖² ≤ ‖d‖ ‖A w‖ + ‖t‖ ‖w‖`
  have h1 : ‖A w‖ ^ 2 ≤ ‖d‖ * ‖A w‖ + ‖t‖ * ‖w‖ := by
    rw [← inner_adjoint_apply_apply_self, key, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left]
    have := real_inner_le_norm d (A w)
    have := neg_le_of_abs_le (abs_real_inner_le_norm t w)
    linarith
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hσ
  have e_rhs : σ / γ ^ 2 * e + (L / (2 * γ) + M / γ ^ 2) * e ^ 2 =
      T / γ ^ 2 + L / (2 * γ) * e ^ 2 := by
    rw [hT]; field_simp; ring
  rw [e_rhs]
  have hw1 := hJγ w
  rcases (norm_nonneg w).eq_or_lt with hw0 | hw0
  · -- `w = 0`: the right-hand side is nonnegative
    rw [← hw0]
    rcases (norm_nonneg (y - xs)).eq_or_lt with he0 | he0
    · have he' : e = 0 := he.trans he0.symm
      rw [he', zero_pow two_ne_zero, mul_zero, add_zero]
      exact div_nonneg hT0 (sq_nonneg _)
    have hL : 0 ≤ L := by
      have := hJ xs hxs
      rw [norm_sub_rev xs y] at this
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans this) he0
    exact add_nonneg (div_nonneg hT0 (sq_nonneg _)) (by positivity)
  have ha : 0 < ‖A w‖ := lt_of_lt_of_le (mul_pos hγ hw0) hw1
  -- `‖A w‖ ≤ ‖d‖ + ‖t‖ / γ`
  have h2 : ‖t‖ * ‖w‖ ≤ ‖t‖ / γ * ‖A w‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ, mul_assoc, mul_comm ‖w‖ γ]
    exact mul_le_mul_of_nonneg_left hw1 (norm_nonneg _)
  have h3 : ‖A w‖ ≤ ‖d‖ + ‖t‖ / γ := by
    have : ‖A w‖ * ‖A w‖ ≤ (‖d‖ + ‖t‖ / γ) * ‖A w‖ := by nlinarith
    exact le_of_mul_le_mul_right this ha
  -- `‖w‖ ≤ ‖A w‖ / γ`
  have h4 : ‖w‖ ≤ ‖A w‖ / γ := by rw [le_div_iff₀ hγ, mul_comm]; exact hw1
  have h5 : ‖t‖ / γ ≤ T / γ := div_le_div_of_nonneg_right hσ hγ.le
  calc ‖w‖ ≤ ‖A w‖ / γ := h4
    _ ≤ (L / 2 * e ^ 2 + T / γ) / γ := by gcongr; linarith
    _ = T / γ ^ 2 + L / (2 * γ) * e ^ 2 := by field_simp; ring

variable {x p : ℕ → E} {δ : ℝ}

/-- The step bound of the local theorems: `‖x (k + 1) - xs‖ ≤ q ‖x k - xs‖` for
`q = σ / γ² + (L / (2 γ) + M / γ²) δ` while `x k` lies in the ball. -/
private theorem gaussNewton_succ_le (hx : ∀ k, x (k + 1) = x k + p k)
    (hp : ∀ k, (J (x k)).adjoint (J (x k) (p k)) = -(J (x k)).adjoint (r (x k)))
    (hr : ∀ y ∈ closedBall xs δ, HasFDerivWithinAt r (J y) (closedBall xs δ) y)
    (hJ : ∀ y ∈ closedBall xs δ, ∀ z ∈ closedBall xs δ, ‖J y - J z‖ ≤ L * ‖y - z‖)
    (hγ : 0 < γ) (hJγ : ∀ y ∈ closedBall xs δ, ∀ z, γ * ‖z‖ ≤ ‖J y z‖)
    (hs0 : (J xs).adjoint (r xs) = 0) (hM : 0 ≤ M)
    (hσ : ∀ y ∈ closedBall xs δ,
      ‖(J y - J xs).adjoint (r xs)‖ ≤ σ * ‖y - xs‖ + M * ‖y - xs‖ ^ 2)
    {k : ℕ} (hk : x k ∈ closedBall xs δ) :
    ‖x (k + 1) - xs‖ ≤ σ / γ ^ 2 * ‖x k - xs‖ + (L / (2 * γ) + M / γ ^ 2) * ‖x k - xs‖ ^ 2 ∧
      ‖x (k + 1) - xs‖ ≤ (σ / γ ^ 2 + (L / (2 * γ) + M / γ ^ 2) * δ) * ‖x k - xs‖ := by
  have hxs : xs ∈ closedBall xs δ := mem_closedBall_self (dist_nonneg.trans hk)
  have h1 : ‖x (k + 1) - xs‖ ≤
      σ / γ ^ 2 * ‖x k - xs‖ + (L / (2 * γ) + M / γ ^ 2) * ‖x k - xs‖ ^ 2 := by
    rw [hx k]
    exact gaussNewton_norm_add_sub_le (convex_closedBall xs δ) hk hxs hr
      (fun z hz ↦ hJ z hz (x k) hk) hγ (hJγ _ hk) hs0 (hσ _ hk) (hp k)
  refine ⟨h1, h1.trans ?_⟩
  have he : ‖x k - xs‖ ≤ δ := by rwa [mem_closedBall, dist_eq_norm] at hk
  rcases (norm_nonneg (x k - xs)).eq_or_lt with he0 | he0
  · rw [← he0]; simp
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hJ _ hk xs hxs)) he0
  have : (L / (2 * γ) + M / γ ^ 2) * ‖x k - xs‖ ^ 2 ≤
      (L / (2 * γ) + M / γ ^ 2) * δ * ‖x k - xs‖ := by
    rw [mul_assoc, sq ‖x k - xs‖]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (norm_nonneg _))
      (by positivity)
  linarith

/-- **Local linear convergence of the Gauss–Newton method** (the estimate (10.30) of
[NW, Section 10.3][NW]): under the hypotheses of `ConvexAnalysis.gaussNewton_norm_add_sub_le` on
the ball `closedBall xs δ` (with `M ≥ 0`), with the full-rank condition on the ball and
`q = σ / γ² + (L / (2 γ) + M / γ²) δ ≤ 1`, the unit Gauss–Newton steps from `x 0` in the ball stay
in it and `‖x k - xs‖ ≤ qᵏ ‖x 0 - xs‖`. -/
theorem gaussNewton_mem_closedBall_and_norm_sub_le (hx : ∀ k, x (k + 1) = x k + p k)
    (hp : ∀ k, (J (x k)).adjoint (J (x k) (p k)) = -(J (x k)).adjoint (r (x k)))
    (hr : ∀ y ∈ closedBall xs δ, HasFDerivWithinAt r (J y) (closedBall xs δ) y)
    (hJ : ∀ y ∈ closedBall xs δ, ∀ z ∈ closedBall xs δ, ‖J y - J z‖ ≤ L * ‖y - z‖)
    (hγ : 0 < γ) (hJγ : ∀ y ∈ closedBall xs δ, ∀ z, γ * ‖z‖ ≤ ‖J y z‖)
    (hs0 : (J xs).adjoint (r xs) = 0) (hM : 0 ≤ M)
    (hσ : ∀ y ∈ closedBall xs δ,
      ‖(J y - J xs).adjoint (r xs)‖ ≤ σ * ‖y - xs‖ + M * ‖y - xs‖ ^ 2)
    (hq : σ / γ ^ 2 + (L / (2 * γ) + M / γ ^ 2) * δ ≤ 1) (hx0 : x 0 ∈ closedBall xs δ)
    (k : ℕ) : x k ∈ closedBall xs δ ∧
      ‖x k - xs‖ ≤ (σ / γ ^ 2 + (L / (2 * γ) + M / γ ^ 2) * δ) ^ k * ‖x 0 - xs‖ := by
  have hxs : xs ∈ closedBall xs δ := mem_closedBall_self (dist_nonneg.trans hx0)
  set q := σ / γ ^ 2 + (L / (2 * γ) + M / γ ^ 2) * δ
  have step : ∀ k, x k ∈ closedBall xs δ → ‖x (k + 1) - xs‖ ≤ q * ‖x k - xs‖ := fun k hk ↦
    (gaussNewton_succ_le hx hp hr hJ hγ hJγ hs0 hM hσ hk).2
  by_cases hne : x 0 = xs
  · -- the run stays at `xs`
    have h : ∀ k, x k = xs := fun k ↦ by
      induction k with
      | zero => exact hne
      | succ k ih =>
        have := step k (ih ▸ hxs)
        rw [ih, sub_self, norm_zero, mul_zero] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    simp [h, hxs]
  have he0 : 0 < ‖x 0 - xs‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hq0 : 0 ≤ q :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (step 0 hx0)) he0
  induction k with
  | zero => simp [hx0]
  | succ k ih =>
    have hk := ih.1
    have he : ‖x k - xs‖ ≤ δ := by rwa [mem_closedBall, dist_eq_norm] at hk
    have h1 := step k hk
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]
      calc ‖x (k + 1) - xs‖ ≤ q * ‖x k - xs‖ := h1
        _ ≤ 1 * δ := mul_le_mul hq he (norm_nonneg _) zero_le_one
        _ = δ := one_mul δ
    · calc ‖x (k + 1) - xs‖ ≤ q * ‖x k - xs‖ := h1
        _ ≤ q * (q ^ k * ‖x 0 - xs‖) := mul_le_mul_of_nonneg_left ih.2 hq0
        _ = q ^ (k + 1) * ‖x 0 - xs‖ := by ring

/-- **Local convergence of the Gauss–Newton method** [NW, Section 10.3][NW]: under the hypotheses
of `ConvexAnalysis.gaussNewton_mem_closedBall_and_norm_sub_le` with
`σ / γ² + (L / (2 γ) + M / γ²) δ < 1`, the unit Gauss–Newton steps converge to `xs`, linearly,
and each step satisfies
`‖x (k + 1) - xs‖ ≤ σ / γ² ‖x k - xs‖ + (L / (2 γ) + M / γ²) ‖x k - xs‖²` ((10.30)). -/
theorem gaussNewton_tendsto (hx : ∀ k, x (k + 1) = x k + p k)
    (hp : ∀ k, (J (x k)).adjoint (J (x k) (p k)) = -(J (x k)).adjoint (r (x k)))
    (hr : ∀ y ∈ closedBall xs δ, HasFDerivWithinAt r (J y) (closedBall xs δ) y)
    (hJ : ∀ y ∈ closedBall xs δ, ∀ z ∈ closedBall xs δ, ‖J y - J z‖ ≤ L * ‖y - z‖)
    (hγ : 0 < γ) (hJγ : ∀ y ∈ closedBall xs δ, ∀ z, γ * ‖z‖ ≤ ‖J y z‖)
    (hs0 : (J xs).adjoint (r xs) = 0) (hM : 0 ≤ M)
    (hσ : ∀ y ∈ closedBall xs δ,
      ‖(J y - J xs).adjoint (r xs)‖ ≤ σ * ‖y - xs‖ + M * ‖y - xs‖ ^ 2)
    (hq : σ / γ ^ 2 + (L / (2 * γ) + M / γ ^ 2) * δ < 1) (hx0 : x 0 ∈ closedBall xs δ) :
    Tendsto x atTop (𝓝 xs) ∧ ∀ k, ‖x (k + 1) - xs‖ ≤
      σ / γ ^ 2 * ‖x k - xs‖ + (L / (2 * γ) + M / γ ^ 2) * ‖x k - xs‖ ^ 2 := by
  have h := gaussNewton_mem_closedBall_and_norm_sub_le hx hp hr hJ hγ hJγ hs0 hM hσ hq.le hx0
  refine ⟨?_, fun k ↦ (gaussNewton_succ_le hx hp hr hJ hγ hJγ hs0 hM hσ (h k).1).1⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  by_cases hne : x 0 = xs
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have := (h k).2
    rw [hne, sub_self, norm_zero, mul_zero] at this
    exact (le_antisymm this (norm_nonneg _)).symm
  have he0 : 0 < ‖x 0 - xs‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hq0 : 0 ≤ σ / γ ^ 2 + (L / (2 * γ) + M / γ ^ 2) * δ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (gaussNewton_succ_le hx hp hr hJ hγ hJγ hs0 hM hσ hx0).2) he0
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (h k).2) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const ‖x 0 - xs‖

/-- **Quadratic convergence of the Gauss–Newton method** [NW, Section 10.3][NW], in NW's case
`H (xs) = 0`: if `‖(J y - J xs)† r xs‖ ≤ M ‖y - xs‖²` on the ball (`σ = 0`; this holds when the
second-order term `H` vanishes at `xs` and is Lipschitz near it, and with `M = 0` for zero
residuals), `J` is the derivative of `r` and `L`-Lipschitz on `closedBall xs δ`, the full-rank
condition holds there and `(L / (2 γ) + M / γ²) δ < 1`, then the unit Gauss–Newton steps from
`x 0` in the ball converge to `xs` with
`‖x (k + 1) - xs‖ ≤ (L / (2 γ) + M / γ²) ‖x k - xs‖²`. -/
theorem gaussNewton_tendsto_of_sq (hx : ∀ k, x (k + 1) = x k + p k)
    (hp : ∀ k, (J (x k)).adjoint (J (x k) (p k)) = -(J (x k)).adjoint (r (x k)))
    (hr : ∀ y ∈ closedBall xs δ, HasFDerivWithinAt r (J y) (closedBall xs δ) y)
    (hJ : ∀ y ∈ closedBall xs δ, ∀ z ∈ closedBall xs δ, ‖J y - J z‖ ≤ L * ‖y - z‖)
    (hγ : 0 < γ) (hJγ : ∀ y ∈ closedBall xs δ, ∀ z, γ * ‖z‖ ≤ ‖J y z‖)
    (hs0 : (J xs).adjoint (r xs) = 0) (hM : 0 ≤ M)
    (hσ : ∀ y ∈ closedBall xs δ, ‖(J y - J xs).adjoint (r xs)‖ ≤ M * ‖y - xs‖ ^ 2)
    (hq : (L / (2 * γ) + M / γ ^ 2) * δ < 1) (hx0 : x 0 ∈ closedBall xs δ) :
    Tendsto x atTop (𝓝 xs) ∧
      ∀ k, ‖x (k + 1) - xs‖ ≤ (L / (2 * γ) + M / γ ^ 2) * ‖x k - xs‖ ^ 2 := by
  have h := gaussNewton_tendsto (σ := 0) hx hp hr hJ hγ hJγ hs0 hM
    (fun y hy ↦ by simpa using hσ y hy) (by simpa using hq) hx0
  exact ⟨h.1, fun k ↦ by simpa using h.2 k⟩

/-- **Quadratic convergence of the Gauss–Newton method for zero residuals** [NW, Section 10.3][NW]:
if `r xs = 0`, `J` is the derivative of `r` and `L`-Lipschitz on `closedBall xs δ`, the full-rank
condition holds there and `L δ / (2 γ) < 1`, then the unit Gauss–Newton steps from `x 0` in the
ball converge to `xs` with `‖x (k + 1) - xs‖ ≤ L / (2 γ) ‖x k - xs‖²` (the case `M = 0` of
`ConvexAnalysis.gaussNewton_tendsto_of_sq`). -/
theorem gaussNewton_tendsto_of_eq_zero (hx : ∀ k, x (k + 1) = x k + p k)
    (hp : ∀ k, (J (x k)).adjoint (J (x k) (p k)) = -(J (x k)).adjoint (r (x k)))
    (hr : ∀ y ∈ closedBall xs δ, HasFDerivWithinAt r (J y) (closedBall xs δ) y)
    (hJ : ∀ y ∈ closedBall xs δ, ∀ z ∈ closedBall xs δ, ‖J y - J z‖ ≤ L * ‖y - z‖)
    (hγ : 0 < γ) (hJγ : ∀ y ∈ closedBall xs δ, ∀ z, γ * ‖z‖ ≤ ‖J y z‖) (hr0 : r xs = 0)
    (hq : L * δ / (2 * γ) < 1) (hx0 : x 0 ∈ closedBall xs δ) :
    Tendsto x atTop (𝓝 xs) ∧ ∀ k, ‖x (k + 1) - xs‖ ≤ L / (2 * γ) * ‖x k - xs‖ ^ 2 := by
  have h := gaussNewton_tendsto_of_sq (M := 0) hx hp hr hJ hγ hJγ (by simp [hr0]) le_rfl
    (fun y _ ↦ by simp [hr0]) (by rw [zero_div, add_zero, div_mul_eq_mul_div]; exact hq) hx0
  exact ⟨h.1, fun k ↦ by simpa using h.2 k⟩

end GaussNewtonLocal

/-! ### Solutions of `(B + λ I) p = -g` as functions of `λ` -/

section Monotone

variable {B : E →L[ℝ] E} {g p p₁ p₂ : E} {l l₁ l₂ : ℝ}

omit [CompleteSpace E] in
/-- For `B` positive semidefinite, solutions of `(B + λ I) p = -g` satisfy `λ ‖p‖ ≤ ‖g‖`. -/
theorem norm_le_div_of_apply_add_smul_eq_neg (hB : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ) (hl : 0 < l)
    (h : B p + l • p = -g) : ‖p‖ ≤ ‖g‖ / l := by
  rw [le_div_iff₀ hl]
  have e : ⟪B p, p⟫_ℝ + l * ‖p‖ ^ 2 = -⟪g, p⟫_ℝ := by
    rw [← inner_neg_left, ← h, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h1 := neg_le_of_abs_le (abs_real_inner_le_norm g p)
  have h2 := hB p
  have h3 : l * ‖p‖ * ‖p‖ ≤ ‖g‖ * ‖p‖ := by nlinarith
  rcases (norm_nonneg p).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · nlinarith [le_of_mul_le_mul_right h3 h0]

omit [CompleteSpace E] in
/-- The inequality behind the monotonicity of `‖p (λ)‖`: for `(B + λᵢ I) pᵢ = -g`,
`λ₁ ‖p₁‖² + λ₂ ‖p₂‖² + ⟪B (p₁ - p₂), p₁ - p₂⟫ = (λ₁ + λ₂) ⟪p₁, p₂⟫`. -/
private theorem add_smul_eq_identity (h₁ : B p₁ + l₁ • p₁ = -g) (h₂ : B p₂ + l₂ • p₂ = -g) :
    l₁ * ‖p₁‖ ^ 2 + l₂ * ‖p₂‖ ^ 2 + ⟪B (p₁ - p₂), p₁ - p₂⟫_ℝ = (l₁ + l₂) * ⟪p₁, p₂⟫_ℝ := by
  have hd : B (p₁ - p₂) = l₂ • p₂ - l₁ • p₁ := by
    rw [map_sub, eq_sub_of_add_eq h₁, eq_sub_of_add_eq h₂]
    abel
  rw [hd]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm p₁ p₂]
  ring

omit [CompleteSpace E] in
/-- **`‖p (λ)‖` is antitone in `λ`** ([NW, (4.39)][NW], used for the Levenberg–Marquardt method in
[NW, Section 10.3][NW]): for `B` positive semidefinite (not necessarily symmetric),
`0 ≤ λ₁ ≤ λ₂`, `λ₂ > 0` and `(B + λᵢ I) pᵢ = -g`, `‖p₂‖ ≤ ‖p₁‖`. NW read this off the
eigenvalue decomposition (4.38), (4.39) of a symmetric `B` in `ℝⁿ`; the proof here uses only the
two equations, in any real inner product space. For `λ₁ = λ₂ = 0` the statement fails for
singular `B`, whose solutions differ by `ker B`. -/
theorem norm_le_norm_of_apply_add_smul_eq_neg (hB : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ) (hl₁ : 0 ≤ l₁)
    (hl : l₁ ≤ l₂)
    (hl₂ : 0 < l₂) (h₁ : B p₁ + l₁ • p₁ = -g) (h₂ : B p₂ + l₂ • p₂ = -g) : ‖p₂‖ ≤ ‖p₁‖ := by
  have hid := add_smul_eq_identity h₁ h₂
  have hB' := hB (p₁ - p₂)
  have hcs := real_inner_le_norm p₁ p₂
  have h1 : l₁ * ‖p₁‖ ^ 2 + l₂ * ‖p₂‖ ^ 2 ≤ (l₁ + l₂) * (‖p₁‖ * ‖p₂‖) := by
    have := mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ l₁ + l₂)
    linarith
  by_contra hlt
  push Not at hlt
  set a := ‖p₁‖
  set b := ‖p₂‖
  have ha : 0 ≤ a := norm_nonneg _
  -- `(b - a) (λ₂ b - λ₁ a) ≤ 0`, but both factors are positive
  have h2 : 0 < l₂ * b - l₁ * a := by nlinarith
  nlinarith [mul_pos (sub_pos.2 hlt) h2]

omit [CompleteSpace E] in
/-- **`‖p (λ)‖` is strictly antitone in `λ`** for `g ≠ 0`: `0 ≤ λ₁ < λ₂` and `(B + λᵢ I) pᵢ = -g`
give `‖p₂‖ < ‖p₁‖`. -/
theorem norm_lt_norm_of_apply_add_smul_eq_neg (hB : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ) (hl₁ : 0 ≤ l₁)
    (hl : l₁ < l₂)
    (h₁ : B p₁ + l₁ • p₁ = -g) (h₂ : B p₂ + l₂ • p₂ = -g) (hg : g ≠ 0) : ‖p₂‖ < ‖p₁‖ := by
  refine (norm_le_norm_of_apply_add_smul_eq_neg hB hl₁ hl.le (by linarith) h₁ h₂).lt_of_ne
    fun heq ↦ hg ?_
  have hid := add_smul_eq_identity h₁ h₂
  have hB' := hB (p₁ - p₂)
  rw [heq] at hid
  -- `‖p₁‖² ≤ ⟪p₁, p₂⟫`, so `p₁ = p₂`
  have h1 : ‖p₁‖ ^ 2 ≤ ⟪p₁, p₂⟫_ℝ := by
    have : (l₁ + l₂) * ‖p₁‖ ^ 2 ≤ (l₁ + l₂) * ⟪p₁, p₂⟫_ℝ := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h2 : ‖p₁ - p₂‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, heq]
    linarith
  have hp : p₁ = p₂ := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h2 (sq_nonneg _))))
  subst hp
  have : (l₂ - l₁) • p₁ = 0 := by
    rw [sub_smul]
    have := h₂.trans h₁.symm
    rw [add_right_inj] at this
    rw [this, sub_self]
  have hp0 : p₁ = 0 := (smul_eq_zero.1 this).resolve_left (by linarith)
  rw [hp0, map_zero, smul_zero, add_zero] at h₁
  exact neg_eq_zero.1 h₁.symm

end Monotone

/-! ### The Levenberg–Marquardt subproblem -/

section LevenbergMarquardtStep

variable {A : E →L[ℝ] F} {r : F} {p : E} {Δ lam : ℝ}

/-- `p` minimizes `‖A q + r‖²` on a set iff it minimizes the Gauss–Newton model there. -/
private theorem isMinOn_norm_apply_add_sq_iff_quadraticModel {s : Set E} :
    IsMinOn (fun q ↦ ‖A q + r‖ ^ 2) s p ↔
      IsMinOn (quadraticModel (‖r‖ ^ 2 / 2) (A.adjoint r) (A.adjoint ∘L A)) s p := by
  simp only [isMinOn_iff, quadraticModel_adjoint_comp_self]
  exact forall₂_congr fun q _ ↦ by constructor <;> intro h <;> linarith

/-- **Sufficiency in [NW, Lemma 10.2][NW]**: if `(A† A + λ I) p = -A† r` (10.34a) and
`λ (Δ - ‖p‖) = 0` (10.34b) with `λ ≥ 0`, then `‖A p + r‖² ≤ ‖A q + r‖²` for all `‖q‖ ≤ Δ`.
`IsMinOn` does not assert `‖p‖ ≤ Δ`: for `λ > 0` it follows from (10.34b), but for `λ = 0` every
Gauss–Newton step satisfies the hypotheses, also one outside the ball; it is a solution of the
subproblem only if `‖p‖ ≤ Δ`. -/
theorem isMinOn_closedBall_norm_apply_add_sq_of_add_smul_eq (hlam : 0 ≤ lam)
    (h : A.adjoint (A p) + lam • p = -A.adjoint r) (hc : lam * (Δ - ‖p‖) = 0) :
    IsMinOn (fun q ↦ ‖A q + r‖ ^ 2) (closedBall 0 Δ) p :=
  isMinOn_norm_apply_add_sq_iff_quadraticModel.2 <|
    isMinOn_quadraticModel_of_moreSorensen (isSymmetric_adjoint_comp_self A) hlam
      (by simpa using h) hc fun z ↦ by
        rw [ContinuousLinearMap.comp_apply, inner_adjoint_apply_apply_self]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))

/-- **The Levenberg–Marquardt subproblem** [NW, Lemma 10.2][NW]: for `Δ > 0`, a feasible `p`
(`‖p‖ ≤ Δ`) minimizes `‖A q + r‖²` on the ball of radius `Δ` (10.31) iff there is `λ ≥ 0` with
`(A† A + λ I) p = -A† r` (10.34a) and `λ (Δ - ‖p‖) = 0` (10.34b). From the Moré–Sorensen theorem
`ConvexAnalysis.isMinOn_quadraticModel_iff`, whose condition (4.8c) holds since `A† A ⪰ 0`. Any
real Hilbert spaces (NW: `ℝⁿ`, `ℝᵐ`). -/
theorem isMinOn_closedBall_norm_apply_add_sq_iff (hΔ : 0 < Δ) (hpΔ : ‖p‖ ≤ Δ) :
    IsMinOn (fun q ↦ ‖A q + r‖ ^ 2) (closedBall 0 Δ) p ↔
      ∃ lam, 0 ≤ lam ∧ A.adjoint (A p) + lam • p = -A.adjoint r ∧ lam * (Δ - ‖p‖) = 0 := by
  refine ⟨fun hp ↦ ?_, fun ⟨lam, hlam, h, hc⟩ ↦
    isMinOn_closedBall_norm_apply_add_sq_of_add_smul_eq hlam h hc⟩
  obtain ⟨lam, hlam, h, hc, -⟩ := (isMinOn_quadraticModel_iff (isSymmetric_adjoint_comp_self A)
    hΔ hpΔ).1 (isMinOn_norm_apply_add_sq_iff_quadraticModel.1 hp)
  exact ⟨lam, hlam, by simpa using h, hc⟩

/-- The Levenberg–Marquardt direction is a descent direction:
`⟪∇f, p⟫ = ⟪A† r, p⟫ = -(‖A p‖² + λ ‖p‖²)` for `(A† A + λ I) p = -A† r`. -/
theorem inner_adjoint_apply_eq_of_add_smul_eq (h : A.adjoint (A p) + lam • p = -A.adjoint r) :
    ⟪A.adjoint r, p⟫_ℝ = -(‖A p‖ ^ 2 + lam * ‖p‖ ^ 2) := by
  rw [← neg_neg (A.adjoint r), ← h, inner_neg_left, inner_add_left, inner_adjoint_apply_apply_self,
    real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- **The multiplier of the Levenberg–Marquardt subproblem is positive iff no Gauss–Newton step
lies in the trust region**: for `Δ > 0` and `p`, `λ ≥ 0` as in [NW, Lemma 10.2][NW], `λ > 0` iff
every solution `q` of `A† A q = -A† r` has `‖q‖ > Δ` (and then `‖p‖ = Δ` by (10.34b)). NW's text
before Lemma 10.2 says that `λ > 0` whenever the Gauss–Newton step does not lie strictly inside
the trust region. This fails if it lies on the boundary (then `λ = 0`), and for rank-deficient
`A` also if it lies strictly outside but another Gauss–Newton step, such as the minimum-norm one,
lies in the trust region (for `A = [1 0]`, `r = -1`, `Δ = 2`: `p^GN = (1, 5)`, but `(1, 0)` is a
Gauss–Newton step inside, so `λ = 0`). -/
theorem levenbergMarquardt_pos_iff (hΔ : 0 < Δ) (hpΔ : ‖p‖ ≤ Δ) (hlam : 0 ≤ lam)
    (h : A.adjoint (A p) + lam • p = -A.adjoint r) (hc : lam * (Δ - ‖p‖) = 0) :
    0 < lam ↔ ∀ q, A.adjoint (A q) = -A.adjoint r → Δ < ‖q‖ := by
  constructor
  · intro hl q hq
    have hpn : ‖p‖ = Δ := by
      rcases mul_eq_zero.1 hc with h0 | h0
      · exact absurd h0 hl.ne'
      · linarith
    by_cases hg : A.adjoint r = 0
    · -- then `p = 0`, against `‖p‖ = Δ > 0`
      have h1 := inner_adjoint_apply_eq_of_add_smul_eq h
      rw [hg, inner_zero_left] at h1
      have : lam * ‖p‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖A p‖, sq_nonneg ‖p‖]
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hl.ne'
      · rw [pow_eq_zero_iff two_ne_zero] at h0
        linarith
    have hB : ∀ z, 0 ≤ ⟪(A.adjoint ∘L A) z, z⟫_ℝ := fun z ↦ by
      rw [ContinuousLinearMap.comp_apply, inner_adjoint_apply_apply_self]; positivity
    rw [← hpn]
    exact norm_lt_norm_of_apply_add_smul_eq_neg hB le_rfl hl (by simpa using hq)
      (by simpa using h) hg
  · intro hall
    by_contra hl
    obtain rfl : lam = 0 := le_antisymm (not_lt.1 hl) hlam
    rw [zero_smul, add_zero] at h
    exact absurd (hall p h) (not_lt.2 hpΔ)

/-- An exact solution of the Levenberg–Marquardt subproblem achieves the decrease (10.42) of
[NW, Theorem 10.3][NW] with `c₁ = 1/2` and `‖A† A‖ ≤ β²` in place of `‖A† A‖`
(`ConvexAnalysis.decrease_of_isMinOn`, [NW, Theorem 4.4][NW]). -/
theorem levenbergMarquardt_decrease_of_isMinOn {β : ℝ} (hΔ : 0 ≤ Δ) (hβ : ‖A‖ ≤ β)
    (hp : IsMinOn (fun q ↦ ‖A q + r‖ ^ 2) (closedBall 0 Δ) p) :
    1 / 2 * ‖A.adjoint r‖ * min Δ (‖A.adjoint r‖ / β ^ 2) ≤ (‖r‖ ^ 2 - ‖A p + r‖ ^ 2) / 2 := by
  have hβ' : ⟪(A.adjoint ∘L A) (A.adjoint r), A.adjoint r⟫_ℝ ≤ β ^ 2 * ‖A.adjoint r‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, inner_adjoint_apply_apply_self, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))) 2
  have := decrease_of_isMinOn hΔ hβ' (isMinOn_norm_apply_add_sq_iff_quadraticModel.1 hp)
  rw [quadraticModel_adjoint_comp_self, quadraticModel_adjoint_comp_self, map_zero,
    zero_add] at this
  linarith

end LevenbergMarquardtStep


/-! ### The Levenberg–Marquardt step as a function of `λ` -/

section LevenbergMarquardtFunction

variable {A : E →L[ℝ] F} {r : F} {p : E} {lam γ : ℝ}

/-- The **Levenberg–Marquardt step** `p (λ) = -(A† A + λ I)⁻¹ A† r` [NW, (10.33)][NW], with
Mathlib's `ContinuousLinearMap.inverse` (which is `0` for maps that are not invertible). For
`λ > 0`, and for `λ = 0` under the full-rank condition (where it is the Gauss–Newton step), the
map is invertible: `ConvexAnalysis.adjoint_apply_levenbergMarquardtStep_add`. -/
noncomputable def levenbergMarquardtStep (A : E →L[ℝ] F) (r : F) (lam : ℝ) : E :=
  -(A.adjoint ∘L A + lam • (1 : E →L[ℝ] E)).inverse (A.adjoint r)

/-- `(A† A + λ I) z = A† A z + λ z`. -/
private theorem adjoint_comp_self_add_smul_apply (z : E) :
    (A.adjoint ∘L A + lam • (1 : E →L[ℝ] E)) z = A.adjoint (A z) + lam • z := by
  simp

/-- `A† A + λ I` is invertible if `μ ‖z‖² ≤ ‖A z‖² + λ ‖z‖²` with `μ > 0`. -/
private theorem isInvertible_adjoint_comp_self_add_smul {μ : ℝ} (hμ : 0 < μ)
    (hA : ∀ z, μ * ‖z‖ ^ 2 ≤ ‖A z‖ ^ 2 + lam * ‖z‖ ^ 2) :
    (A.adjoint ∘L A + lam • (1 : E →L[ℝ] E)).IsInvertible :=
  isInvertible_of_mul_norm_sq_le_inner hμ fun v ↦ by
    rw [adjoint_comp_self_add_smul_apply, inner_add_left, inner_adjoint_apply_apply_self,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact hA v

omit [CompleteSpace E] [CompleteSpace F] in
/-- The condition `μ ‖z‖² ≤ ‖A z‖² + λ ‖z‖²` holds with `μ = λ + γ²` under the full-rank
condition `γ ‖z‖ ≤ ‖A z‖` with `γ ≥ 0`. -/
private theorem mul_norm_sq_le (hγ : 0 ≤ γ) (hA : ∀ z, γ * ‖z‖ ≤ ‖A z‖) (z : E) :
    (lam + γ ^ 2) * ‖z‖ ^ 2 ≤ ‖A z‖ ^ 2 + lam * ‖z‖ ^ 2 := by
  have : (γ * ‖z‖) ^ 2 ≤ ‖A z‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hA z) 2
  nlinarith

/-- **The Levenberg–Marquardt step solves (10.33)**, `(A† A + λ I) p (λ) = -A† r`, and it is the
only solution, whenever `λ + γ² > 0` for some `γ ≥ 0` with `γ ‖z‖ ≤ ‖A z‖`: for every `λ > 0`
(with `γ = 0`), and for `λ = 0` under the full-rank condition. -/
theorem adjoint_apply_levenbergMarquardtStep_add (hγ : 0 ≤ γ)
    (hpos : 0 < lam + γ ^ 2) (hA : ∀ z, γ * ‖z‖ ≤ ‖A z‖) :
    A.adjoint (A (levenbergMarquardtStep A r lam)) + lam • levenbergMarquardtStep A r lam =
        -A.adjoint r ∧
      ∀ p, A.adjoint (A p) + lam • p = -A.adjoint r → p = levenbergMarquardtStep A r lam := by
  have hinv := isInvertible_adjoint_comp_self_add_smul hpos (mul_norm_sq_le hγ hA)
  have hspec : A.adjoint (A (levenbergMarquardtStep A r lam)) +
      lam • levenbergMarquardtStep A r lam = -A.adjoint r := by
    rw [← adjoint_comp_self_add_smul_apply, levenbergMarquardtStep, map_neg,
      hinv.self_apply_inverse]
  refine ⟨hspec, fun p hp ↦ hinv.injective ?_⟩
  rw [adjoint_comp_self_add_smul_apply, adjoint_comp_self_add_smul_apply, hp, hspec]

/-- The Levenberg–Marquardt step for `λ > 0` solves (10.33). -/
theorem adjoint_apply_levenbergMarquardtStep_add_of_pos (hlam : 0 < lam) :
    A.adjoint (A (levenbergMarquardtStep A r lam)) + lam • levenbergMarquardtStep A r lam =
      -A.adjoint r :=
  (adjoint_apply_levenbergMarquardtStep_add (γ := 0) le_rfl (by simpa using hlam)
    (fun z ↦ by simp)).1

/-- **For `λ = 0` the Levenberg–Marquardt step is the Gauss–Newton step** (10.23) under the
full-rank condition `γ ‖z‖ ≤ ‖A z‖`, `γ > 0`. -/
theorem adjoint_apply_levenbergMarquardtStep_zero (hγ : 0 < γ) (hA : ∀ z, γ * ‖z‖ ≤ ‖A z‖) :
    A.adjoint (A (levenbergMarquardtStep A r 0)) = -A.adjoint r := by
  simpa using (adjoint_apply_levenbergMarquardtStep_add (r := r) (lam := 0) hγ.le
    (by positivity) hA).1

/-- For `λ > 0`, `p (λ)` is the only solution of (10.33). -/
theorem eq_levenbergMarquardtStep_of_pos (hlam : 0 < lam)
    (h : A.adjoint (A p) + lam • p = -A.adjoint r) : p = levenbergMarquardtStep A r lam :=
  (adjoint_apply_levenbergMarquardtStep_add (γ := 0) le_rfl (by simpa using hlam)
    (fun z ↦ by simp)).2 p h

/-- Under the full-rank condition, `p (0)` is the only Gauss–Newton step. -/
theorem eq_levenbergMarquardtStep_zero (hγ : 0 < γ) (hA : ∀ z, γ * ‖z‖ ≤ ‖A z‖)
    (h : A.adjoint (A p) = -A.adjoint r) : p = levenbergMarquardtStep A r 0 :=
  (adjoint_apply_levenbergMarquardtStep_add (lam := 0) hγ.le (by positivity) hA).2 p
    (by simpa using h)

/-- The Levenberg–Marquardt step `p (λ)`, `λ > 0`, solves the subproblem (10.31) with the radius
`Δ = ‖p (λ)‖` ([NW, Lemma 10.2][NW]). -/
theorem isMinOn_levenbergMarquardtStep (hlam : 0 < lam) :
    IsMinOn (fun q ↦ ‖A q + r‖ ^ 2) (closedBall 0 ‖levenbergMarquardtStep A r lam‖)
      (levenbergMarquardtStep A r lam) :=
  isMinOn_closedBall_norm_apply_add_sq_of_add_smul_eq hlam.le
    (adjoint_apply_levenbergMarquardtStep_add_of_pos hlam) (by ring)

/-- `⟪A† A z, z⟫ ≥ 0` in the form of `ConvexAnalysis.norm_le_norm_of_apply_add_smul_eq_neg`. -/
private theorem inner_comp_nonneg (z : E) : 0 ≤ ⟪(A.adjoint ∘L A) z, z⟫_ℝ := by
  rw [ContinuousLinearMap.comp_apply, inner_adjoint_apply_apply_self]; positivity

/-- **`‖p (λ)‖` is antitone on `λ > 0`** ([NW, (4.39)][NW] for `B = A† A`; no eigenvalue
decomposition is needed). -/
theorem antitoneOn_norm_levenbergMarquardtStep :
    AntitoneOn (fun lam ↦ ‖levenbergMarquardtStep A r lam‖) (Ioi 0) := by
  intro l₁ hl₁ l₂ _ hl
  have hl₂ : 0 < l₂ := lt_of_lt_of_le hl₁ hl
  have h₁ := adjoint_apply_levenbergMarquardtStep_add_of_pos (A := A) (r := r) hl₁
  have h₂ := adjoint_apply_levenbergMarquardtStep_add_of_pos (A := A) (r := r) hl₂
  rw [← ContinuousLinearMap.comp_apply] at h₁ h₂
  exact norm_le_norm_of_apply_add_smul_eq_neg inner_comp_nonneg (le_of_lt hl₁) hl hl₂ h₁ h₂

/-- **`‖p (λ)‖` is strictly antitone on `λ > 0`** if `A† r ≠ 0` (NW, (4.39), state that it is
nonincreasing; the strictness is added here). -/
theorem strictAntiOn_norm_levenbergMarquardtStep (hg : A.adjoint r ≠ 0) :
    StrictAntiOn (fun lam ↦ ‖levenbergMarquardtStep A r lam‖) (Ioi 0) := by
  intro l₁ hl₁ l₂ _ hl
  have h₁ := adjoint_apply_levenbergMarquardtStep_add_of_pos (A := A) (r := r) hl₁
  have h₂ := adjoint_apply_levenbergMarquardtStep_add_of_pos (A := A) (r := r)
    (lt_trans (show (0 : ℝ) < l₁ from hl₁) hl)
  rw [← ContinuousLinearMap.comp_apply] at h₁ h₂
  exact norm_lt_norm_of_apply_add_smul_eq_neg inner_comp_nonneg (le_of_lt hl₁) hl h₁ h₂ hg

/-- **`‖p (λ)‖` is strictly antitone on `λ ≥ 0`** under the full-rank condition if `A† r ≠ 0`;
`p (0)` is the Gauss–Newton step. -/
theorem strictAntiOn_Ici_norm_levenbergMarquardtStep (hγ : 0 < γ) (hA : ∀ z, γ * ‖z‖ ≤ ‖A z‖)
    (hg : A.adjoint r ≠ 0) :
    StrictAntiOn (fun lam ↦ ‖levenbergMarquardtStep A r lam‖) (Ici 0) := by
  intro l₁ hl₁ l₂ _ hl
  have hl₁' : 0 ≤ l₁ := hl₁
  have h₁ := (adjoint_apply_levenbergMarquardtStep_add (r := r) (lam := l₁) hγ.le
    (by positivity) hA).1
  have h₂ := adjoint_apply_levenbergMarquardtStep_add_of_pos (A := A) (r := r)
    (lt_of_le_of_lt hl₁' hl)
  rw [← ContinuousLinearMap.comp_apply] at h₁ h₂
  exact norm_lt_norm_of_apply_add_smul_eq_neg inner_comp_nonneg hl₁' hl h₁ h₂ hg

/-- `‖p (λ)‖ ≤ ‖A† r‖ / λ` for `λ > 0`, so `p (λ) → 0` as `λ → ∞`. -/
theorem norm_levenbergMarquardtStep_le (hlam : 0 < lam) :
    ‖levenbergMarquardtStep A r lam‖ ≤ ‖A.adjoint r‖ / lam :=
  norm_le_div_of_apply_add_smul_eq_neg (B := A.adjoint ∘L A) inner_comp_nonneg hlam (by
    rw [ContinuousLinearMap.comp_apply]
    exact adjoint_apply_levenbergMarquardtStep_add_of_pos hlam)

/-- `p (λ) → 0` as `λ → ∞`. -/
theorem tendsto_levenbergMarquardtStep_atTop :
    Tendsto (levenbergMarquardtStep A r) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun lam hlam ↦ norm_levenbergMarquardtStep_le hlam) ?_
  exact tendsto_const_nhds.div_atTop tendsto_id

end LevenbergMarquardtFunction

/-! ### Global convergence of the Levenberg–Marquardt method -/

section LevenbergMarquardtGlobal

variable {r : E → F} {J : E → E →L[ℝ] F} {x p : ℕ → E} {Δ : ℕ → ℝ}
  {Δmax η β LJ R₀ c₁ : ℝ} {N : Set E}

/-- **The gradient `J† r` of `‖r‖² / 2` is Lipschitz near a set where `r` is bounded**: if `J`
is the derivative of `r` on a set `N` containing the neighbourhood `S (R₀)` of `S`, `‖J‖ ≤ β`
and `J` is Lipschitz on `N`, and `‖r‖ ≤ c` on `S`, then `J† r` is Lipschitz on `S (R₀ / 2)`: on
it `r` is bounded and Lipschitz by the mean value theorem on balls of radius `R₀ / 2`, which lie
in `S (R₀) ⊆ N`. No convexity of `N` is needed. -/
theorem exists_lipschitz_adjoint_apply_thickening {S : Set E} {c : ℝ} (hR₀ : 0 < R₀)
    (hN : thickening R₀ S ⊆ N)
    (hr : ∀ y ∈ N, HasFDerivAt r (J y) y) (hβ : 0 < β) (hJβ : ∀ y ∈ N, ‖J y‖ ≤ β)
    (hJL : ∀ y ∈ N, ∀ z ∈ N, ‖J y - J z‖ ≤ LJ * ‖y - z‖) (hS : ∀ y ∈ S, ‖r y‖ ≤ c) :
    ∃ L, ∀ y ∈ thickening (R₀ / 2) S, ∀ z ∈ thickening (R₀ / 2) S,
      ‖(J y).adjoint (r y) - (J z).adjoint (r z)‖ ≤ L * ‖y - z‖ := by
  set R₁ := R₀ / 2 with hR₁
  have hR₁0 : 0 < R₁ := by positivity
  have hT : thickening R₁ S ⊆ thickening R₀ S := thickening_mono (by linarith) S
  -- balls of radius `R₁` around points of `S (R₁)` lie in `S (R₀) ⊆ N`
  have hball : ∀ y ∈ thickening R₁ S, ∃ y₀ ∈ S, y₀ ∈ ball y R₁ ∧ ball y R₁ ⊆ N := fun y hy ↦ by
    obtain ⟨y₀, hy₀, hyy₀⟩ := mem_thickening_iff.1 hy
    refine ⟨y₀, hy₀, by rw [mem_ball, dist_comm]; exact hyy₀, fun z hz ↦ hN ?_⟩
    refine mem_thickening_iff.2 ⟨y₀, hy₀, ?_⟩
    calc dist z y₀ ≤ dist z y + dist y y₀ := dist_triangle _ _ _
      _ < R₁ + R₁ := add_lt_add (mem_ball.1 hz) hyy₀
      _ = R₀ := by rw [hR₁]; ring
  -- the mean value theorem on such a ball
  have hmvt : ∀ y ∈ thickening R₁ S, ∀ z ∈ ball y R₁, ‖r z - r y‖ ≤ β * ‖z - y‖ :=
    fun y hy z hz ↦ by
      obtain ⟨-, -, -, hsub⟩ := hball y hy
      exact (convex_ball y R₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w hw ↦ (hr w (hsub hw)).hasFDerivWithinAt) (fun w hw ↦ hJβ w (hsub hw))
        (mem_ball_self hR₁0) hz
  set ρ := max c 0 + β * R₁
  have hρ : ∀ y ∈ thickening R₁ S, ‖r y‖ ≤ ρ := fun y hy ↦ by
    obtain ⟨y₀, hy₀, hyy₀, -⟩ := hball y hy
    have h1 := hmvt y hy y₀ hyy₀
    have h2 : β * ‖y₀ - y‖ ≤ β * R₁ := by
      rw [← dist_eq_norm, dist_comm]
      exact mul_le_mul_of_nonneg_left (mem_ball'.1 hyy₀).le hβ.le
    have h3 := norm_le_insert' (r y) (r y₀)
    have hz' : ‖r y₀‖ ≤ max c 0 := (hS y₀ hy₀).trans (le_max_left _ _)
    rw [norm_sub_rev] at h1
    linarith
  have hρ0 : 0 ≤ ρ := by positivity
  have hrL : ∀ y ∈ thickening R₁ S, ∀ z ∈ thickening R₁ S,
      ‖r y - r z‖ ≤ (2 * ρ / R₁ + β) * ‖y - z‖ := fun y hy z hz ↦ by
    by_cases hyz : ‖y - z‖ < R₁
    · have h1 := hmvt y hy z (by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hyz)
      rw [norm_sub_rev (r z), norm_sub_rev z] at h1
      nlinarith [norm_nonneg (y - z), div_nonneg (mul_nonneg zero_le_two hρ0) hR₁0.le]
    · push Not at hyz
      have h1 : ‖r y - r z‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by linarith [hρ y hy, hρ z hz])
      have h2 : 2 * ρ ≤ 2 * ρ / R₁ * ‖y - z‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR₁0]
        exact mul_le_mul_of_nonneg_left hyz (by positivity)
      nlinarith [norm_nonneg (y - z)]
  exact ⟨_, norm_adjoint_apply_sub_le_of_lipschitz hρ (fun y hy ↦ hJβ y (hN (hT hy))) hrL
    (fun y hy z hz ↦ hJL y (hN (hT hy)) z (hN (hT hz)))⟩

/-- The hypotheses of [NW, Theorem 10.3][NW] give those of the trust-region theorems
`ConvexAnalysis.IsTrustRegionRun.frequently_norm_lt` and
`ConvexAnalysis.IsTrustRegionRun.tendsto_gradient` for `f = ‖r‖² / 2`, `∇f = J† r`, `B k = J† J`,
the bound `β²` of `‖B k‖` and the neighbourhood `S (R₀ / 2)`: on it `r` is bounded and Lipschitz
by the mean value theorem on balls of radius `R₀ / 2`, which lie in `S (R₀) ⊆ N`. -/
private theorem levenbergMarquardt_aux
    (h : IsTrustRegionRun (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y))
      (fun k ↦ (J (x k)).adjoint ∘L J (x k)) Δmax η x p Δ) (hη : 0 ≤ η) (hR₀ : 0 < R₀)
    (hN : thickening R₀ {y | ‖r y‖ ≤ ‖r (x 0)‖} ⊆ N) (hr : ∀ y ∈ N, HasFDerivAt r (J y) y)
    (hβ : 0 < β) (hJβ : ∀ y ∈ N, ‖J y‖ ≤ β)
    (hJL : ∀ y ∈ N, ∀ z ∈ N, ‖J y - J z‖ ≤ LJ * ‖y - z‖) (hc₁ : 0 < c₁)
    (hdec : ∀ k, c₁ * ‖(J (x k)).adjoint (r (x k))‖ *
      min (Δ k) (‖(J (x k)).adjoint (r (x k))‖ / β ^ 2) ≤
        (‖r (x k)‖ ^ 2 - ‖J (x k) (p k) + r (x k)‖ ^ 2) / 2) :
    (∀ k, ‖(J (x k)).adjoint ∘L J (x k)‖ ≤ β ^ 2) ∧
    BddBelow ((fun y ↦ ‖r y‖ ^ 2 / 2) '' {y | ‖r y‖ ^ 2 / 2 ≤ ‖r (x 0)‖ ^ 2 / 2}) ∧
    (∀ y ∈ thickening (R₀ / 2) {y | ‖r y‖ ^ 2 / 2 ≤ ‖r (x 0)‖ ^ 2 / 2},
      HasGradientAt (fun y ↦ ‖r y‖ ^ 2 / 2) ((J y).adjoint (r y)) y) ∧
    (∃ L, ∀ y ∈ thickening (R₀ / 2) {y | ‖r y‖ ^ 2 / 2 ≤ ‖r (x 0)‖ ^ 2 / 2},
      ∀ z ∈ thickening (R₀ / 2) {y | ‖r y‖ ^ 2 / 2 ≤ ‖r (x 0)‖ ^ 2 / 2},
      ‖(J y).adjoint (r y) - (J z).adjoint (r z)‖ ≤ L * ‖y - z‖) ∧
    (∀ k, c₁ * ‖(J (x k)).adjoint (r (x k))‖ *
      min (Δ k) (‖(J (x k)).adjoint (r (x k))‖ / β ^ 2) ≤
        quadraticModel (‖r (x k)‖ ^ 2 / 2) ((J (x k)).adjoint (r (x k)))
            ((J (x k)).adjoint ∘L J (x k)) 0 -
          quadraticModel (‖r (x k)‖ ^ 2 / 2) ((J (x k)).adjoint (r (x k)))
            ((J (x k)).adjoint ∘L J (x k)) (p k)) := by
  set S := {y | ‖r y‖ ≤ ‖r (x 0)‖}
  have hSet : {y | ‖r y‖ ^ 2 / 2 ≤ ‖r (x 0)‖ ^ 2 / 2} = S := by
    ext y
    exact norm_sq_div_two_le_iff
  rw [hSet]
  have hdec' : ∀ k, c₁ * ‖(J (x k)).adjoint (r (x k))‖ *
      min (Δ k) (‖(J (x k)).adjoint (r (x k))‖ / β ^ 2) ≤
        quadraticModel (‖r (x k)‖ ^ 2 / 2) ((J (x k)).adjoint (r (x k)))
            ((J (x k)).adjoint ∘L J (x k)) 0 -
          quadraticModel (‖r (x k)‖ ^ 2 / 2) ((J (x k)).adjoint (r (x k)))
            ((J (x k)).adjoint ∘L J (x k)) (p k) := fun k ↦ by
    rw [quadraticModel_zero, quadraticModel_adjoint_comp_self]
    linarith [hdec k]
  have hpred : ∀ k, 0 ≤ quadraticModel (‖r (x k)‖ ^ 2 / 2) ((J (x k)).adjoint (r (x k)))
      ((J (x k)).adjoint ∘L J (x k)) 0 - quadraticModel (‖r (x k)‖ ^ 2 / 2)
        ((J (x k)).adjoint (r (x k))) ((J (x k)).adjoint ∘L J (x k)) (p k) := fun k ↦
    (mul_nonneg (mul_nonneg hc₁.le (norm_nonneg _))
      (le_min (h.radius_pos k).le (by positivity))).trans (hdec' k)
  have hanti := h.antitone_apply hη hpred
  have hST : S ⊆ thickening R₀ S := self_subset_thickening hR₀ S
  have hxN : ∀ k, x k ∈ N := fun k ↦
    hN (hST (norm_sq_div_two_le_iff.1 (hanti (Nat.zero_le k))))
  have hT : thickening (R₀ / 2) S ⊆ thickening R₀ S := thickening_mono (by linarith) S
  obtain ⟨L, hL⟩ := exists_lipschitz_adjoint_apply_thickening hR₀ hN hr hβ hJβ hJL
    (c := ‖r (x 0)‖) fun y hy ↦ hy
  refine ⟨fun k ↦ ?_, ⟨0, by rintro _ ⟨y, -, rfl⟩; positivity⟩,
    fun y hy ↦ hasGradientAt_norm_sq_div_two (hr y (hN (hT hy))), ⟨L, hL⟩, hdec'⟩
  rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
  exact mul_self_le_mul_self (norm_nonneg _) (hJβ _ (hxN k))

/-- **Global convergence of the Levenberg–Marquardt method** [NW, Theorem 10.3][NW]: a run of the
trust-region method (Algorithm 4.1, `ConvexAnalysis.IsTrustRegionRun`) for `f = ‖r‖² / 2` with
the model Hessians `B k = J (x k)† J (x k)` (10.32), `0 < η < 1/4`, steps with the decrease
(10.42) and `‖p k‖ ≤ γ Δ k`, on a set `N` that contains the neighbourhood `S (R₀)` of the level
set `{y | ‖r y‖ ≤ ‖r (x 0)‖}`, where `J` is the derivative of `r`, `‖J‖ ≤ β` and `J` is
Lipschitz, has `∇f (x k) = J (x k)† r (x k) → 0`. From
`ConvexAnalysis.IsTrustRegionRun.tendsto_gradient` [NW, Theorem 4.6][NW], applied on
`S (R₀ / 2)`. In (10.42), NW's `‖J k† J k‖` is replaced by its bound `β²` (NW's form implies this
one). NW assume a bounded level set in `ℝⁿ`, which gives `N`, `R₀` and the bounds; here the level
set may be unbounded, the spaces are real Hilbert spaces, and `r` needs no Lipschitz or norm
bound: both follow on `S (R₀ / 2)` from `‖J‖ ≤ β` by the mean value theorem on balls of radius
`R₀ / 2`. -/
theorem levenbergMarquardt_tendsto_gradient {γ : ℝ}
    (h : IsTrustRegionRun (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y))
      (fun k ↦ (J (x k)).adjoint ∘L J (x k)) Δmax η x p Δ) (hη : 0 < η) (hη' : η < 1 / 4)
    (hR₀ : 0 < R₀) (hN : thickening R₀ {y | ‖r y‖ ≤ ‖r (x 0)‖} ⊆ N)
    (hr : ∀ y ∈ N, HasFDerivAt r (J y) y) (hβ : 0 < β) (hJβ : ∀ y ∈ N, ‖J y‖ ≤ β)
    (hJL : ∀ y ∈ N, ∀ z ∈ N, ‖J y - J z‖ ≤ LJ * ‖y - z‖) (hc₁ : 0 < c₁)
    (hdec : ∀ k, c₁ * ‖(J (x k)).adjoint (r (x k))‖ *
      min (Δ k) (‖(J (x k)).adjoint (r (x k))‖ / β ^ 2) ≤
        (‖r (x k)‖ ^ 2 - ‖J (x k) (p k) + r (x k)‖ ^ 2) / 2)
    (hp : ∀ k, ‖p k‖ ≤ γ * Δ k) :
    Tendsto (fun k ↦ (J (x k)).adjoint (r (x k))) atTop (𝓝 0) := by
  obtain ⟨hB, hbdd, hf, ⟨L, hL⟩, hdec'⟩ :=
    levenbergMarquardt_aux h hη.le hR₀ hN hr hβ hJβ hJL hc₁ hdec
  exact h.tendsto_gradient hη hη' (by positivity) hB hbdd (by positivity) hf hL hc₁ hdec' hp

/-- **Global convergence of the Levenberg–Marquardt method for `0 ≤ η < 1/4`**: under the
hypotheses of `ConvexAnalysis.levenbergMarquardt_tendsto_gradient`, `‖J (x k)† r (x k)‖ < ε`
infinitely often for every `ε > 0` (from `ConvexAnalysis.IsTrustRegionRun.frequently_norm_lt`,
[NW, Theorem 4.5][NW]; NW state Theorem 10.3 only for `η > 0`). -/
theorem levenbergMarquardt_frequently_norm_lt {γ : ℝ}
    (h : IsTrustRegionRun (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y))
      (fun k ↦ (J (x k)).adjoint ∘L J (x k)) Δmax η x p Δ) (hη : 0 ≤ η) (hη' : η < 1 / 4)
    (hR₀ : 0 < R₀) (hN : thickening R₀ {y | ‖r y‖ ≤ ‖r (x 0)‖} ⊆ N)
    (hr : ∀ y ∈ N, HasFDerivAt r (J y) y) (hβ : 0 < β) (hJβ : ∀ y ∈ N, ‖J y‖ ≤ β)
    (hJL : ∀ y ∈ N, ∀ z ∈ N, ‖J y - J z‖ ≤ LJ * ‖y - z‖) (hc₁ : 0 < c₁)
    (hdec : ∀ k, c₁ * ‖(J (x k)).adjoint (r (x k))‖ *
      min (Δ k) (‖(J (x k)).adjoint (r (x k))‖ / β ^ 2) ≤
        (‖r (x k)‖ ^ 2 - ‖J (x k) (p k) + r (x k)‖ ^ 2) / 2)
    (hp : ∀ k, ‖p k‖ ≤ γ * Δ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ‖(J (x k)).adjoint (r (x k))‖ < ε := by
  obtain ⟨hB, hbdd, hf, ⟨L, hL⟩, hdec'⟩ :=
    levenbergMarquardt_aux h hη hR₀ hN hr hβ hJβ hJL hc₁ hdec
  exact h.frequently_norm_lt hη hη' (by positivity) hB hbdd (by positivity) hf hL hc₁ hdec' hp hε

/-- **[NW, Theorem 10.3][NW] with NW's hypotheses**: in a finite-dimensional space (`ProperSpace`),
for continuous `r` (NW's standing smoothness assumption) with a bounded level set
`{y | ‖r y‖ ≤ ‖r (x 0)‖}`, an open set `N` containing it on which `J` is the derivative of `r` and
Lipschitz, and steps with NW's decrease
(10.42) (with `‖J k† J k‖`) and `‖p k‖ ≤ γ Δ k`, a run of the Levenberg–Marquardt method with
`0 < η < 1/4` has `J (x k)† r (x k) → 0`. The neighbourhood `S (R₀) ⊆ N` and the bound `β` of
`ConvexAnalysis.levenbergMarquardt_tendsto_gradient` come from compactness. -/
theorem levenbergMarquardt_tendsto_gradient_of_isBounded [ProperSpace E] {γ : ℝ}
    (h : IsTrustRegionRun (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y))
      (fun k ↦ (J (x k)).adjoint ∘L J (x k)) Δmax η x p Δ) (hη : 0 < η) (hη' : η < 1 / 4)
    (hrc : Continuous r) (hS : Bornology.IsBounded {y | ‖r y‖ ≤ ‖r (x 0)‖}) (hNo : IsOpen N)
    (hSN : {y | ‖r y‖ ≤ ‖r (x 0)‖} ⊆ N) (hr : ∀ y ∈ N, HasFDerivAt r (J y) y)
    (hJL : ∀ y ∈ N, ∀ z ∈ N, ‖J y - J z‖ ≤ LJ * ‖y - z‖) (hc₁ : 0 < c₁)
    (hdec : ∀ k, c₁ * ‖(J (x k)).adjoint (r (x k))‖ *
      min (Δ k) (‖(J (x k)).adjoint (r (x k))‖ / ‖(J (x k)).adjoint ∘L J (x k)‖) ≤
        (‖r (x k)‖ ^ 2 - ‖J (x k) (p k) + r (x k)‖ ^ 2) / 2)
    (hp : ∀ k, ‖p k‖ ≤ γ * Δ k) :
    Tendsto (fun k ↦ (J (x k)).adjoint (r (x k))) atTop (𝓝 0) := by
  set S := {y | ‖r y‖ ≤ ‖r (x 0)‖}
  have hSc : IsCompact S :=
    isCompact_of_isClosed_isBounded (isClosed_le hrc.norm continuous_const) hS
  obtain ⟨R₀, hR₀, hR₀N⟩ := hSc.exists_thickening_subset_open hNo hSN
  set N' := thickening R₀ S
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hS.thickening (δ := R₀))
  have hx0 : x 0 ∈ N' := self_subset_thickening hR₀ S (le_refl ‖r (x 0)‖)
  set β := ‖J (x 0)‖ + |LJ| * (max C 0 + ‖x 0‖) + 1
  have hβ : 0 < β := by positivity
  have hJβ : ∀ y ∈ N', ‖J y‖ ≤ β := fun y hy ↦ by
    have h1 := hJL y (hR₀N hy) (x 0) (hR₀N hx0)
    have h2 : ‖y - x 0‖ ≤ max C 0 + ‖x 0‖ :=
      (norm_sub_le _ _).trans (by linarith [hC y hy, le_max_left C 0])
    have h3 : ‖J y‖ ≤ ‖J (x 0)‖ + ‖J y - J (x 0)‖ := norm_le_insert' _ _
    have h4 : LJ * ‖y - x 0‖ ≤ |LJ| * (max C 0 + ‖x 0‖) :=
      (mul_le_mul_of_nonneg_right (le_abs_self LJ) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    linarith
  -- the iterates stay in the level set
  have hpred : ∀ k, 0 ≤ quadraticModel (‖r (x k)‖ ^ 2 / 2) ((J (x k)).adjoint (r (x k)))
      ((J (x k)).adjoint ∘L J (x k)) 0 - quadraticModel (‖r (x k)‖ ^ 2 / 2)
        ((J (x k)).adjoint (r (x k))) ((J (x k)).adjoint ∘L J (x k)) (p k) := fun k ↦ by
    rw [quadraticModel_zero, quadraticModel_adjoint_comp_self]
    have := (mul_nonneg (mul_nonneg hc₁.le (norm_nonneg _))
      (le_min (h.radius_pos k).le (by positivity))).trans (hdec k)
    linarith
  have hxS : ∀ k, x k ∈ S := fun k ↦
    norm_sq_div_two_le_iff.1 (h.antitone_apply hη.le hpred (Nat.zero_le k))
  -- the decrease with `β²` in place of `‖J k† J k‖`
  have hdec' : ∀ k, c₁ * ‖(J (x k)).adjoint (r (x k))‖ *
      min (Δ k) (‖(J (x k)).adjoint (r (x k))‖ / β ^ 2) ≤
        (‖r (x k)‖ ^ 2 - ‖J (x k) (p k) + r (x k)‖ ^ 2) / 2 := fun k ↦ by
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) (by positivity)) (hdec k)
    rcases (norm_nonneg ((J (x k)).adjoint ∘L J (x k))).eq_or_lt with hB | hB
    · -- `J k = 0`, so the gradient is `0`
      have hJ0 : J (x k) = 0 := by
        rw [ContinuousLinearMap.norm_adjoint_comp_self] at hB
        exact norm_eq_zero.1 (by nlinarith [norm_nonneg (J (x k))])
      simp [hJ0]
    · refine div_le_div_of_nonneg_left (norm_nonneg _) hB ?_
      rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
      have := hJβ _ (self_subset_thickening hR₀ S (hxS k))
      exact mul_self_le_mul_self (norm_nonneg _) this
  exact levenbergMarquardt_tendsto_gradient h hη hη' hR₀ subset_rfl
    (fun y hy ↦ hr y (hR₀N hy)) hβ hJβ (fun y hy z hz ↦ hJL y (hR₀N hy) z (hR₀N hz)) hc₁ hdec' hp

end LevenbergMarquardtGlobal

end ConvexAnalysis
