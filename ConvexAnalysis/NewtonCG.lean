/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ConjugateGradient
public import ConvexAnalysis.ConvergenceRateBridges
public import ConvexAnalysis.CubicNewton
public import ConvexAnalysis.NewtonLineSearch
public import ConvexAnalysis.TrustRegionLocal

/-!
# Newton–CG methods

The inexact Newton methods of [NW, Section 7.1][NW] for unconstrained minimization, which solve the
Newton equation `B p = -g` approximately by the conjugate gradient method of
`ConjugateGradient.lean` from the starting point `0`: the CG–Steihaug step for the trust-region
subproblem [Steihaug][Steihaug1983], the trust-region Newton–CG method, and the line search
Newton–CG method (truncated Newton method). The Hessian `B` may be indefinite.

## Main definitions

* `ConvexAnalysis.IsSteihaugStep B g Δ ε p`: `p` is a step of the CG–Steihaug method
  [NW, Algorithm 7.2][NW].
* `ConvexAnalysis.IsNewtonCGDirection B g ε p`: `p` is a direction of the inner loop of the line
  search Newton–CG method [NW, Algorithm 7.1][NW].

## Main statements

The CG–Steihaug step:
* `ConvexAnalysis.IsCGRun.strictMonoOn_norm`, `ConvexAnalysis.IsSteihaugStep.norm_le`: **the norms
  of the iterates increase and the step is in the trust region** [NW, Theorem 7.3][NW], together in
  `ConvexAnalysis.IsSteihaugStep.exists_strictMonoOn_norm`.
* `ConvexAnalysis.IsSteihaugStep.quadraticModel_le_cauchyPoint`: **the step is at least as good as
  the Cauchy point**; `ConvexAnalysis.IsSteihaugStep.decrease` is the decrease (4.20).
* `ConvexAnalysis.IsSteihaugStep.apply_add_eq_zero_or_norm_lt`: for a positive semidefinite `B`
  whose Newton step is inside the trust region, the step is an inexact Newton step.
* `ConvexAnalysis.exists_isSteihaugStep`: existence in finite dimension.

The trust-region Newton–CG method:
* `ConvexAnalysis.IsTrustRegionRun.tendsto_gradient_of_isSteihaugStep`: **global convergence**;
  `ConvexAnalysis.exists_isTrustRegionRun_isSteihaugStep`: existence of runs.
* `ConvexAnalysis.IsTrustRegionRun.convergesQSuperlinearly_of_isSteihaugStep`,
  `ConvexAnalysis.IsTrustRegionRun.convergesQQuadratically_of_isSteihaugStep`: **local superlinear
  and quadratic convergence**.

The line search Newton–CG method:
* `ConvexAnalysis.IsNewtonCGDirection.inner_neg`: the directions are **descent directions**, for
  every symmetric `B`; `ConvexAnalysis.IsNewtonCGDirection.angle`: the angle condition.
* `ConvexAnalysis.tendsto_gradient_of_isNewtonCGDirection`: **global convergence** with Wolfe steps,
  if the directions are `-∇f (x k)` or have uniformly positive curvature, and
  `ConvexAnalysis.tendsto_gradient_of_isNewtonCGDirection_of_le` for uniformly positive definite
  Hessians; `ConvexAnalysis.exists_isNewtonCGDirection_run`: existence of runs.
* `ConvexAnalysis.convergesQSuperlinearly_of_isNewtonCGDirection`,
  `ConvexAnalysis.convergesQQuadratically_of_isNewtonCGDirection`: the local rates for unit steps,
  which the line search eventually accepts
  (`ConvexAnalysis.eventually_strongWolfeConditions_one_of_isNewtonCGDirection`).

Local convergence of inexact Newton methods for minimization:
* `ConvexAnalysis.inexactNewton_gradient_tendsto`: [NW, Theorem 7.1][NW].
* `ConvexAnalysis.inexactNewton_gradient_convergesQSuperlinearly`,
  `ConvexAnalysis.inexactNewton_gradient_convergesQQuadratically`: [NW, Theorem 7.2][NW].

## Implementation notes

The space is a real inner product space, complete where derivatives of gradients occur; finite
dimension is needed only for the existence of steps, where the mutually orthogonal residuals show
that the conjugate gradient method stops. Both predicates speak of a run `z`, `r`, `d` of the
conjugate gradient method and of the index `j` at which it stops. The runs are sequences for all
indices; what happens after the index `j` is not used. The tests of NW are `‖r‖ < ε` with `ε > 0`;
here the methods also stop at `r = 0`, so that `ε ≤ 0` (the exact conjugate gradient method) is
allowed, and `p = 0` at a critical point.

*Theorem 7.3.* The proof in NW uses the expanding subspace property [NW, Theorem 5.2][NW], which the
book states for positive definite matrices, for a possibly indefinite `B`. Only the curvatures
`⟪B (d i), d i⟫` of the previous directions have to be positive; `ConjugateGradient.lean` proves the
orthogonality relations in this form (`ConvexAnalysis.IsCGRun.inner_r_r_eq_zero_of_pos`). The
strict chain `0 = ‖z 0‖ < ⋯ < ‖z j‖ < ‖p‖ ≤ Δ` with the last iterate `z j` before the step holds at
every exit from the loop (`ConvexAnalysis.IsSteihaugStep.exists_strictMonoOn_norm`); if already `g`
passes the residual test, `p = z 0 = 0`.

*Local convergence.* NW remark that the trust region becomes inactive and the method reduces to an
inexact Newton method. The proof here: if the Newton step `pN` satisfies `‖pN‖ < Δ`, then all
iterates have `‖z i‖ ≤ ‖pN‖` (`ConvexAnalysis.IsCGRun.norm_sub_le_of_apply_eq`), so the boundary is
not reached and the method stops with the residual test. The superlinear rate then follows from [NW,
Theorem 4.9][NW], `ConvexAnalysis.IsTrustRegionRun.convergesQSuperlinearly_of_hessian`.

*Theorems 7.1 and 7.2* are special cases of the theorems for nonlinear equations in
`NonlinearEquations.lean` (`r = f'`). NW give an informal derivation instead of a proof.

Left out: preconditioning ([NW, (7.13)][NW]), the trust-region Newton–Lanczos method, and the claim
that for positive definite `B` the decrease is at least half the optimal one, which NW cite from
Yuan; the Armijo and Goldstein variants of the global theorem (the angle condition is available).

Mathlib has no conjugate gradient, trust-region or inexact Newton method, and no open pull request
covers them (searched on 2026-12-25). ReasBook (branch v4.30.0, [Sun–Yuan][SunYuan2006], Section
6.1) has the preconditioned method with matrices, the model decrease and the monotonicity of the
norms, without the comparison with the Cauchy point and without convergence. Nothing is adapted.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 7.1.
* [T. Steihaug, *The conjugate gradient method and trust regions in large scale optimization*,
  SIAM J. Numer. Anal. 20 (1983), 626–637][Steihaug1983].
* [R. S. Dembo, S. C. Eisenstat, T. Steihaug, *Inexact Newton methods*][DemboEisenstatSteihaug1982],
  SIAM J. Numer. Anal. 19 (1982), 400–408.
* [W. Sun, Y.-X. Yuan, *Optimization Theory and Methods: Nonlinear Programming*][SunYuan2006],
  Springer, 2006.

## Tags

Newton–CG method, truncated Newton method, inexact Newton method, CG–Steihaug method, trust region,
conjugate gradient method, negative curvature
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The conjugate gradient method for the Newton equation -/

section InnerCG

variable {B : E →L[ℝ] E} {g : E} {z r d : ℕ → E} {c : ℝ}

namespace IsCGRun

/-- The conjugate gradient method for `B p = -g` from `z 0 = 0` starts with the residual `g`. -/
theorem r_zero_eq (h : IsCGRun B (-g) z r d) (hz : z 0 = 0) : r 0 = g := by
  rw [h.r_zero, hz, map_zero, zero_sub, neg_neg]

/-- The residual is `B z + g`, the gradient of the model `quadraticModel c g B` at `z`. -/
theorem r_eq_add (h : IsCGRun B (-g) z r d) (k : ℕ) : r k = B (z k) + g := by
  rw [h.r_eq, sub_neg_eq_add]

/-- The model along the direction `d k`:
`m (z k + τ d k) = m (z k) - τ ‖r k‖² + τ² ⟪B d k, d k⟫ / 2`, for a symmetric `B` with
`⟪B (d i), d i⟫ > 0` for `i < k`. The curvature along `d k` is arbitrary. -/
theorem quadraticModel_add_smul (h : IsCGRun B (-g) z r d) (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    {k : ℕ} (hd : ∀ i < k, 0 < ⟪B (d i), d i⟫_ℝ) (τ : ℝ) :
    quadraticModel c g B (z k + τ • d k) =
      quadraticModel c g B (z k) - τ * ‖r k‖ ^ 2 + τ ^ 2 * ⟪B (d k), d k⟫_ℝ / 2 := by
  have := h.apply_add_smul_of_pos (f := fun p ↦ quadraticModel c g B p - c) hB
    (fun p ↦ by simp only [quadraticModel, inner_neg_left]; ring) (fun i hi _ ↦ hd i hi) τ
  linarith

/-- **The decrease of the model in one step of the conjugate gradient method**:
`m (z (k + 1)) = m (z k) - ‖r k‖⁴ / (2 ⟪B d k, d k⟫)`, for a symmetric `B` with
`⟪B (d i), d i⟫ > 0` for `i ≤ k`. -/
theorem quadraticModel_succ (h : IsCGRun B (-g) z r d) (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    {k : ℕ} (hd : ∀ i ≤ k, 0 < ⟪B (d i), d i⟫_ℝ) :
    quadraticModel c g B (z (k + 1)) =
      quadraticModel c g B (z k) - ‖r k‖ ^ 4 / (2 * ⟪B (d k), d k⟫_ℝ) := by
  have := h.apply_x_succ_of_pos (f := fun p ↦ quadraticModel c g B p - c) hB
    (fun p ↦ by simp only [quadraticModel, inner_neg_left]; ring) (fun i hi _ ↦ hd i hi)
  linarith

/-- The model decreases along the iterates `z i`, `i ≤ k`, as long as `⟪B (d i), d i⟫ > 0`. -/
theorem quadraticModel_le_of_le (h : IsCGRun B (-g) z r d) (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    {i k : ℕ} (hik : i ≤ k) (hd : ∀ i < k, 0 < ⟪B (d i), d i⟫_ℝ) :
    quadraticModel c g B (z k) ≤ quadraticModel c g B (z i) := by
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [h.quadraticModel_succ hB fun i hi ↦ hd i (by omega)]
    have := hd k (by omega)
    have h1 : 0 ≤ ‖r k‖ ^ 4 / (2 * ⟪B (d k), d k⟫_ℝ) := by positivity
    linarith [ih fun i hi ↦ hd i (by omega)]

/-- **The first iterate is at least as good as every point `-t g`**: it minimizes the model along
the steepest descent direction if `⟪B g, g⟫ > 0`. -/
theorem quadraticModel_one_le (h : IsCGRun B (-g) z r d) (hz : z 0 = 0)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hd : 0 < ⟪B (d 0), d 0⟫_ℝ) (t : ℝ) :
    quadraticModel c g B (z 1) ≤ quadraticModel c g B (-(t • g)) := by
  have h1 := h.quadraticModel_succ (c := c) (k := 0) hB (by simpa using hd)
  have h2 := h.quadraticModel_add_smul (c := c) (k := 0) hB (by simp) t
  have e : z 0 + t • d 0 = -(t • g) := by rw [hz, zero_add, h.p_zero, h.r_zero_eq hz, smul_neg]
  rw [e, hz] at h2
  rw [zero_add, hz] at h1
  rw [h1, h2]
  have h3 : ‖r 0‖ ^ 4 / (2 * ⟪B (d 0), d 0⟫_ℝ) - t * ‖r 0‖ ^ 2 + t ^ 2 * ⟪B (d 0), d 0⟫_ℝ / 2 =
      (‖r 0‖ ^ 2 - t * ⟪B (d 0), d 0⟫_ℝ) ^ 2 / (2 * ⟪B (d 0), d 0⟫_ℝ) := by
    field_simp
    ring
  have h4 : 0 ≤ (‖r 0‖ ^ 2 - t * ⟪B (d 0), d 0⟫_ℝ) ^ 2 / (2 * ⟪B (d 0), d 0⟫_ℝ) := by positivity
  linarith

/-- **The norms of the iterates increase** [NW, Theorem 7.3][NW]: `‖z k‖ < ‖z (k + 1)‖` while
`r k ≠ 0` and `⟪B (d i), d i⟫ > 0` for `i ≤ k`. `B` need not be positive definite. -/
theorem norm_lt_norm_succ (h : IsCGRun B (-g) z r d) (hz : z 0 = 0)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) {k : ℕ} (hd : ∀ i ≤ k, 0 < ⟪B (d i), d i⟫_ℝ)
    (hr : r k ≠ 0) : ‖z k‖ < ‖z (k + 1)‖ := by
  simpa [hz] using h.norm_sub_lt_of_pos hB (fun i hi _ ↦ hd i hi) hr

/-- **Descent**: `⟪g, z k⟫ ≤ -‖g‖⁴ / ⟪B g, g⟫` for `k ≥ 1`, if `⟪B (d i), d i⟫ > 0` for `i < k`. -/
theorem inner_le_of_pos (h : IsCGRun B (-g) z r d) (hz : z 0 = 0)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) {k : ℕ} (hk : 1 ≤ k)
    (hd : ∀ i < k, 0 < ⟪B (d i), d i⟫_ℝ) : ⟪g, z k⟫_ℝ ≤ -(‖g‖ ^ 4 / ⟪B g, g⟫_ℝ) := by
  have hstep : ∀ i < k, ⟪g, z (i + 1)⟫_ℝ = ⟪g, z i⟫_ℝ - ‖r i‖ ^ 4 / ⟪B (d i), d i⟫_ℝ :=
    fun i hi ↦ by
      have h1 := h.inner_r_zero_p_of_pos hB (k := i) fun j hj _ ↦ hd j (hj.trans hi)
      rw [h.r_zero_eq hz] at h1
      rw [h.x_succ, inner_add_right, real_inner_smul_right, h1]
      ring
  induction k, hk using Nat.le_induction with
  | base =>
    rw [hstep 0 one_pos, hz, h.r_zero_eq hz, h.p_zero, h.r_zero_eq hz]
    simp
  | succ k hk ih =>
    rw [hstep k k.lt_succ_self]
    have := hd k k.lt_succ_self
    have h1 : 0 ≤ ‖r k‖ ^ 4 / ⟪B (d k), d k⟫_ℝ := by positivity
    linarith [ih (fun i hi ↦ hd i (by omega)) fun i hi ↦ hstep i (by omega)]

/-- `‖g‖² ≤ M (-⟪g, z k⟫)` for `k ≥ 1`, if `⟪B (d i), d i⟫ > 0` for `i < k` and
`⟪B g, g⟫ ≤ M ‖g‖²`. -/
theorem sq_norm_le_mul (h : IsCGRun B (-g) z r d) (hz : z 0 = 0)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) {k : ℕ} (hk : 1 ≤ k)
    (hd : ∀ i < k, 0 < ⟪B (d i), d i⟫_ℝ) {M : ℝ} (hBM : ⟪B g, g⟫_ℝ ≤ M * ‖g‖ ^ 2) :
    ‖g‖ ^ 2 ≤ M * -⟪g, z k⟫_ℝ := by
  have h0 : 0 < ⟪B g, g⟫_ℝ := by simpa [h.p_zero, h.r_zero_eq hz] using hd 0 hk
  have h1 := h.inner_le_of_pos hz hB hk hd
  have hn : 0 < ‖g‖ ^ 2 := by
    have : g ≠ 0 := by rintro rfl; simp at h0
    have := norm_pos_iff.2 this
    positivity
  have hM : 0 < M := (mul_pos_iff_of_pos_right hn).1 (h0.trans_le hBM)
  have h2 : ‖g‖ ^ 2 / M ≤ ‖g‖ ^ 4 / ⟪B g, g⟫_ℝ := by
    rw [div_le_div_iff₀ hM h0]
    nlinarith [mul_le_mul_of_nonneg_left hBM hn.le]
  rw [← div_le_iff₀' hM]
  linarith

/-- `⟪B (z k), z k⟫ = -⟪g, z k⟫`, since `z k` is orthogonal to the residual, [NW, (7.12)][NW]. -/
theorem inner_apply_self_eq (h : IsCGRun B (-g) z r d) (hz : z 0 = 0)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) {k : ℕ} (hd : ∀ i < k, 0 < ⟪B (d i), d i⟫_ℝ) :
    ⟪B (z k), z k⟫_ℝ = -⟪g, z k⟫_ℝ := by
  have := h.inner_r_sub_eq_zero_of_pos hB (fun i hi _ ↦ hd i hi) le_rfl
  rw [hz, sub_zero, h.r_eq_add, inner_add_left] at this
  linarith

/-- In finite dimension the conjugate gradient method for a symmetric `B` cannot run forever: there
is an index with `⟪B (d j), d j⟫ ≤ 0` or `r (j + 1) = 0`. -/
theorem exists_inner_nonpos_or_r_eq_zero [FiniteDimensional ℝ E] {b : E} {x : ℕ → E}
    (h : IsCGRun B b x r d) (hB : (B : E →ₗ[ℝ] E).IsSymmetric) :
    ∃ j, ⟪B (d j), d j⟫_ℝ ≤ 0 ∨ r (j + 1) = 0 := by
  by_contra! hc
  have hlt : ∀ {i j : ℕ}, i < j → ⟪r j, r i⟫_ℝ = 0 := fun hij ↦
    h.inner_r_r_eq_zero_of_pos hB (fun i _ _ ↦ (hc i).1) hij
  have hli : LinearIndependent ℝ fun i : ℕ ↦ r (i + 1) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun i ↦ (hc i).2) fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt' | hlt'
      · change ⟪r (i + 1), r (j + 1)⟫_ℝ = 0
        rw [real_inner_comm]
        exact hlt (by omega)
      · exact hlt (by omega)
  exact not_finite_iff_infinite.2 inferInstance hli.finite_of_isNoetherian

end IsCGRun

/-- A ray from a point of a ball leaves the ball: if `‖z‖ ≤ Δ` and `d ≠ 0`, there is `τ ≥ 0` with
`‖z + τ d‖ = Δ`. -/
theorem exists_norm_add_smul_eq {z d : E} {Δ : ℝ} (hz : ‖z‖ ≤ Δ) (hd : d ≠ 0) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ‖z + τ • d‖ = Δ := by
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hT : 0 ≤ (Δ + ‖z‖) / ‖d‖ := by have := norm_nonneg z; have := this.trans hz; positivity
  have hc : ContinuousOn (fun τ : ℝ ↦ ‖z + τ • d‖) (Icc 0 ((Δ + ‖z‖) / ‖d‖)) := by fun_prop
  obtain ⟨τ, hτ, h⟩ := intermediate_value_Icc hT hc ⟨by simpa using hz, by
    have h1 : ‖((Δ + ‖z‖) / ‖d‖) • d‖ = Δ + ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hT, div_mul_cancel₀ _ hd0.ne']
    have h2 := norm_sub_le (z + ((Δ + ‖z‖) / ‖d‖) • d) z
    rw [add_sub_cancel_left, h1] at h2
    linarith⟩
  exact ⟨τ, hτ.1, h⟩

/-- The norm increases along a ray `z + τ d`, `τ ≥ 0`, with `⟪z, d⟫ ≥ 0`, `d ≠ 0`. -/
theorem strictMonoOn_norm_add_smul {z d : E} (hd : d ≠ 0) (h : 0 ≤ ⟪z, d⟫_ℝ) :
    StrictMonoOn (fun τ : ℝ ↦ ‖z + τ • d‖) (Ici 0) := fun s hs t ht hst ↦ by
  have hs : 0 ≤ s := hs
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  have h1 := mul_le_mul_of_nonneg_right hst.le h
  have h2 : (s * ‖d‖) ^ 2 < (t * ‖d‖) ^ 2 := by
    have := norm_pos_iff.2 hd
    gcongr
  linarith

end InnerCG

/-! ### The Steihaug step -/

section Steihaug

/-- `p` is a step of the **CG–Steihaug method** [NW, Algorithm 7.2][NW], [Steihaug][Steihaug1983],
for the model with the gradient `g` and the Hessian `B`, the radius `Δ` and the tolerance `ε`. The
conjugate gradient method for `B p = -g` starts at `z 0 = 0`; `p = 0` if `g` passes the test
`‖r‖ < ε` or `r = 0`. Otherwise the method makes steps while the curvature `⟪B (d i), d i⟫` is
positive, `z (i + 1)` is inside the trust region and `r (i + 1)` fails the test, and it stops at the
first index `j` where this is violated:
* if `⟪B (d j), d j⟫ ≤ 0` or `‖z (j + 1)‖ ≥ Δ`, then `p` is a point of the line `z j + τ d j` with
  `‖p‖ = Δ`, at least as good for the model as the one with `τ ≥ 0`;
* otherwise `r (j + 1)` passes the test and `p = z (j + 1)`.

NW take the better one of the two points of the line with norm `Δ` for `⟪B (d j), d j⟫ ≤ 0` and the
one with `τ ≥ 0` for `‖z (j + 1)‖ ≥ Δ`; Steihaug takes `τ ≥ 0` in both cases. Both choices satisfy
the condition here. NW have `ε > 0`; with the test `r = 0` every `ε` is allowed. -/
def IsSteihaugStep (B : E →L[ℝ] E) (g : E) (Δ ε : ℝ) (p : E) : Prop :=
  (g = 0 ∨ ‖g‖ < ε) ∧ p = 0 ∨
  (g ≠ 0 ∧ ε ≤ ‖g‖) ∧ ∃ (z r d : ℕ → E) (j : ℕ), IsCGRun B (-g) z r d ∧ z 0 = 0 ∧
    (∀ i < j, 0 < ⟪B (d i), d i⟫_ℝ ∧ ‖z (i + 1)‖ < Δ ∧ r (i + 1) ≠ 0 ∧ ε ≤ ‖r (i + 1)‖) ∧
    ((⟪B (d j), d j⟫_ℝ ≤ 0 ∨ Δ ≤ ‖z (j + 1)‖) ∧ ‖p‖ = Δ ∧ (∃ τ : ℝ, p = z j + τ • d j) ∧
        (∀ σ : ℝ, 0 ≤ σ → ‖z j + σ • d j‖ = Δ →
          quadraticModel 0 g B p ≤ quadraticModel 0 g B (z j + σ • d j)) ∨
      0 < ⟪B (d j), d j⟫_ℝ ∧ ‖z (j + 1)‖ < Δ ∧ (r (j + 1) = 0 ∨ ‖r (j + 1)‖ < ε) ∧
        p = z (j + 1))

variable {B : E →L[ℝ] E} {g p : E} {Δ ε c : ℝ}

/-- The Steihaug step for `g = 0` is `0`. -/
theorem IsSteihaugStep.eq_zero (h : IsSteihaugStep B g Δ ε p) (hg : g = 0) : p = 0 := by
  rcases h with h | h
  · exact h.2
  · exact absurd hg h.1.1

/-- **The Steihaug step lies in the trust region**, [NW, Theorem 7.3][NW]. -/
theorem IsSteihaugStep.norm_le (h : IsSteihaugStep B g Δ ε p) (hΔ : 0 ≤ Δ) : ‖p‖ ≤ Δ := by
  rcases h with ⟨-, rfl⟩ | ⟨-, z, r, d, j, -, -, -, ⟨-, h, -⟩ | ⟨-, h, -, rfl⟩⟩
  · simpa using hΔ
  · exact h.le
  · exact h.le

/-- **[NW, Theorem 7.3][NW]** for the iterates of Algorithm 7.2: let the conjugate gradient method
for `B z = -g` from `z 0 = 0` have positive curvatures and nonzero residuals at the steps `i < j`.
Then `0 = ‖z 0‖ < ‖z 1‖ < … < ‖z j‖`. `B` is symmetric and may be indefinite. -/
theorem IsCGRun.strictMonoOn_norm {z r d : ℕ → E} (h : IsCGRun B (-g) z r d) (hz : z 0 = 0)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) {j : ℕ}
    (hd : ∀ i < j, 0 < ⟪B (d i), d i⟫_ℝ ∧ r i ≠ 0) :
    StrictMonoOn (fun i ↦ ‖z i‖) (Iic j) := by
  refine strictMonoOn_of_lt_add_one ordConnected_Iic fun i _ _ hi ↦ ?_
  have hi : i < j := hi
  exact h.norm_lt_norm_succ hz hB (fun k hk ↦ (hd k (by omega)).1) (hd i hi).2

/-- **The Steihaug step is at least as good as the Cauchy point** [NW, p. 172][NW]:
`m (p) ≤ m (p^C)` for a symmetric `B`, if `ε ≤ ‖g‖`. -/
theorem IsSteihaugStep.quadraticModel_le_cauchyPoint (h : IsSteihaugStep B g Δ ε p) (hΔ : 0 < Δ)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hε : ε ≤ ‖g‖) :
    quadraticModel c g B p ≤ quadraticModel c g B (cauchyPoint g B Δ) := by
  suffices h0 : quadraticModel 0 g B p ≤ quadraticModel 0 g B (cauchyPoint g B Δ) by
    have := quadraticModel_sub_quadraticModel (c := c) (g := g) (B := B) 0 p (cauchyPoint g B Δ)
    linarith
  rcases h with ⟨hg | hg, rfl⟩ | ⟨⟨hg, -⟩, z, r, d, j, hrun, hz, hi, h⟩
  · simp [hg, cauchyPoint]
  · exact absurd hε (not_le.2 hg)
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hr0 : r 0 = g := hrun.r_zero_eq hz
  have hd0 : d 0 = -g := by rw [hrun.p_zero, hr0]
  have hBd : ⟪B (d 0), d 0⟫_ℝ = ⟪B g, g⟫_ℝ := by simp [hd0]
  -- if the first step is taken, all later points are at least as good as `z 1`
  have key : ∀ k, 1 ≤ k → (∀ i < k, 0 < ⟪B (d i), d i⟫_ℝ) →
      quadraticModel 0 g B (z k) ≤ quadraticModel 0 g B (cauchyPoint g B Δ) := fun k hk hd ↦ by
    refine (hrun.quadraticModel_le_of_le hB hk hd).trans ?_
    exact hrun.quadraticModel_one_le hz hB (hd 0 hk) (cauchyTau g B Δ * Δ / ‖g‖)
  rcases h with ⟨hex, -, -, hp⟩ | ⟨hpos, -, -, rfl⟩
  swap
  · exact key _ (by omega) fun i hi' ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
      exacts [(hi i h).1, hpos]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · -- the boundary point on the steepest descent ray is the Cauchy point
    have hC : cauchyPoint g B Δ = z 0 + (Δ / ‖g‖) • d 0 := by
      rw [hz, zero_add, hd0, smul_neg]
      by_cases hc : ⟪B g, g⟫_ℝ ≤ 0
      · exact cauchyPoint_eq_of_nonpos hc
      · push Not at hc
        rw [cauchyPoint_eq_of_pos hΔ hc]
        rcases hex with hex | hex
        · rw [hBd] at hex; exact absurd hc (not_lt.2 hex)
        rw [zero_add, hrun.x_succ, hz, zero_add, hBd, hr0, hd0, norm_smul, norm_neg,
          Real.norm_of_nonneg (by positivity)] at hex
        rw [min_eq_right ((div_le_iff₀ hn).2 hex)]
    rw [hC]
    refine hp _ (by positivity) ?_
    rw [hz, zero_add, hd0, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn.ne']
  · -- the last step along `d j` does not increase the model
    have hdj := fun i hi' ↦ (hi i hi').1
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hrj : r (j + 1) ≠ 0 := (hi j (by omega)).2.2.1
    have hdne := hrun.p_ne_zero_of_pos (fun i hi' _ ↦ hdj i hi') hrj
    obtain ⟨σ, hσ, hσΔ⟩ := exists_norm_add_smul_eq (hi j (by omega)).2.1.le hdne
    refine (hp σ hσ hσΔ).trans (le_trans ?_ (key _ hj hdj))
    rw [hrun.quadraticModel_add_smul hB hdj]
    rcases le_or_gt ⟪B (d (j + 1)), d (j + 1)⟫_ℝ 0 with hc | hc
    · nlinarith [mul_nonneg hσ (sq_nonneg ‖r (j + 1)‖),
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) hc]
    · -- `σ` is at most the exact step
      have hex := hex.resolve_left (not_le.2 hc)
      set α := ‖r (j + 1)‖ ^ 2 / ⟪B (d (j + 1)), d (j + 1)⟫_ℝ with hα
      have hα0 : 0 ≤ α := by positivity
      have h1 : 0 ≤ ⟪z (j + 1), d (j + 1)⟫_ℝ := by
        simpa [hz] using hrun.inner_sub_p_nonneg_of_pos hB (fun i hi' _ ↦ hdj i hi') le_rfl
      have h2 : σ ≤ α := by
        by_contra! hlt
        have h3 := strictMonoOn_norm_add_smul hdne h1 hα0 hσ hlt
        rw [hrun.x_succ, ← hα] at hex
        simp only at h3
        linarith
      have h3 : σ * ⟪B (d (j + 1)), d (j + 1)⟫_ℝ ≤ ‖r (j + 1)‖ ^ 2 := by
        rwa [hα, le_div_iff₀ hc] at h2
      nlinarith [mul_le_mul_of_nonneg_left h3 hσ, mul_nonneg hσ (sq_nonneg ‖r (j + 1)‖)]

/-- **The decrease (4.20) for Steihaug steps**, with `c₁ = 1/2`: for a symmetric `B` with
`⟪B g, g⟫ ≤ β ‖g‖²` and `ε ≤ ‖g‖`,
`‖g‖ min (Δ, ‖g‖ / β) / 2 ≤ m (0) - m (p)`. -/
theorem IsSteihaugStep.decrease (h : IsSteihaugStep B g Δ ε p) (hΔ : 0 < Δ)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hε : ε ≤ ‖g‖) {β : ℝ} (hβ : ⟪B g, g⟫_ℝ ≤ β * ‖g‖ ^ 2) :
    1 / 2 * ‖g‖ * min Δ (‖g‖ / β) ≤ quadraticModel c g B 0 - quadraticModel c g B p := by
  refine decrease_of_cauchyPoint hΔ.le hβ zero_le_one ?_
  have := h.quadraticModel_le_cauchyPoint (c := c) hΔ hB hε
  linarith

/-- **If the Newton step is inside the trust region, the Steihaug step is an inexact Newton step**:
for a symmetric positive semidefinite `B` with `B pN = -g`, `‖pN‖ < Δ` and `ε > 0`, the method ends
with the residual test, `‖B p + g‖ < ε`; for `ε ≤ 0`, `B p + g = 0`. -/
theorem IsSteihaugStep.apply_add_eq_zero_or_norm_lt (h : IsSteihaugStep B g Δ ε p)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hB0 : ∀ v, 0 ≤ ⟪B v, v⟫_ℝ) {pN : E}
    (hpN : B pN = -g) (hN : ‖pN‖ < Δ) : B p + g = 0 ∨ ‖B p + g‖ < ε := by
  rcases h with ⟨hg, rfl⟩ | ⟨⟨hg, -⟩, z, r, d, j, hrun, hz, hi, h⟩
  · simpa using hg
  have hr0 : r 0 = g := hrun.r_zero_eq hz
  have hrj : r j ≠ 0 := by
    rcases j with - | j
    · rwa [hr0]
    · exact (hi j j.lt_succ_self).2.2.1
  rcases h with ⟨hex, -⟩ | ⟨-, -, h, rfl⟩
  · exfalso
    rcases hex with hex | hex
    · have hc := hrun.inner_map_p_p_pos_of_apply_eq hB hB0 hpN
      exact absurd (hc j (hrun.p_ne_zero_of_pos (fun i _ ↦ hc i) hrj)) (not_lt.2 hex)
    · have := hrun.norm_sub_le_of_apply_eq hB hB0 hpN (j + 1)
      rw [hz, sub_zero, sub_zero] at this
      linarith
  · rwa [hrun.r_eq_add] at h

/-- **The chain of [NW, Theorem 7.3][NW]** for a step with `g ≠ 0`, `ε ≤ ‖g‖`, `Δ > 0` and a
symmetric `B`: the step comes from a run of the conjugate gradient method and an index `j` with
`0 = ‖z 0‖ < ‖z 1‖ < ⋯ < ‖z j‖ < ‖p‖ ≤ Δ`. Here `z j` is the last iterate before the step; at the
exit through the residual test `p` is the next iterate `z (j + 1)`. -/
theorem IsSteihaugStep.exists_strictMonoOn_norm (h : IsSteihaugStep B g Δ ε p) (hΔ : 0 < Δ)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) (hε : ε ≤ ‖g‖) :
    ∃ (z r d : ℕ → E) (j : ℕ), IsCGRun B (-g) z r d ∧ z 0 = 0 ∧
      StrictMonoOn (fun i ↦ ‖z i‖) (Iic j) ∧ ‖z j‖ < ‖p‖ ∧ ‖p‖ ≤ Δ := by
  have hle := h.norm_le hΔ.le
  rcases h with ⟨h | h, -⟩ | ⟨-, z, r, d, j, hrun, hz, hi, h⟩
  · exact absurd h hg
  · exact absurd hε (not_le.2 h)
  have hr : ∀ i ≤ j, r i ≠ 0 := fun i hij ↦ by
    rcases i with - | i
    · rwa [hrun.r_zero_eq hz]
    · exact (hi i hij).2.2.1
  refine ⟨z, r, d, j, hrun, hz, hrun.strictMonoOn_norm hz hB fun i h ↦ ⟨(hi i h).1, hr i h.le⟩,
    ?_, hle⟩
  rcases h with ⟨-, h, -⟩ | ⟨hc, -, -, rfl⟩
  · rw [h]
    rcases j with - | j
    · rwa [hz, norm_zero]
    · exact (hi j j.lt_succ_self).2.1
  · refine hrun.norm_lt_norm_succ hz hB (fun i h ↦ ?_) (hr j le_rfl)
    rcases h.lt_or_eq with h | rfl
    exacts [(hi i h).1, hc]

/-- For `ε ≤ 0` the method is the one for `ε = 0`: only a zero residual stops it. -/
theorem isSteihaugStep_iff_zero (hε : ε ≤ 0) :
    IsSteihaugStep B g Δ ε p ↔ IsSteihaugStep B g Δ 0 p := by
  have h1 : ∀ v : E, ¬ ‖v‖ < ε := fun v ↦ not_lt.2 (hε.trans (norm_nonneg v))
  have h2 : ∀ v : E, ¬ ‖v‖ < 0 := fun v ↦ not_lt.2 (norm_nonneg v)
  have h3 : ∀ v : E, ε ≤ ‖v‖ := fun v ↦ hε.trans (norm_nonneg v)
  simp only [IsSteihaugStep, h1, h2, h3, norm_nonneg]

/-- **Existence of Steihaug steps** in finite dimension, for every symmetric `B`, `Δ > 0` and every
`ε`: the conjugate gradient method stops after finitely many steps. -/
theorem exists_isSteihaugStep [FiniteDimensional ℝ E] (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (g : E)
    (hΔ : 0 < Δ) (ε : ℝ) : ∃ p, IsSteihaugStep B g Δ ε p := by
  classical
  by_cases hg : g = 0 ∨ ‖g‖ < ε
  · exact ⟨0, .inl ⟨hg, rfl⟩⟩
  have hg' : g ≠ 0 ∧ ε ≤ ‖g‖ := by push Not at hg; exact hg
  have hrun := isCGRun_cgState B (-g) 0
  set z := fun k ↦ (cgState B (-g) 0 k).1
  set r := fun k ↦ (cgState B (-g) 0 k).2.1
  set d := fun k ↦ (cgState B (-g) 0 k).2.2
  have hz : z 0 = 0 := rfl
  have hex : ∃ j, ¬ (0 < ⟪B (d j), d j⟫_ℝ ∧ ‖z (j + 1)‖ < Δ ∧ r (j + 1) ≠ 0 ∧
      ε ≤ ‖r (j + 1)‖) := by
    obtain ⟨j, hj⟩ := hrun.exists_inner_nonpos_or_r_eq_zero hB
    refine ⟨j, fun h ↦ ?_⟩
    rcases hj with hj | hj
    exacts [absurd h.1 (not_lt.2 hj), h.2.2.1 hj]
  set j := Nat.find hex
  have hj := Nat.find_spec hex
  have hi : ∀ i < j, 0 < ⟪B (d i), d i⟫_ℝ ∧ ‖z (i + 1)‖ < Δ ∧ r (i + 1) ≠ 0 ∧
      ε ≤ ‖r (i + 1)‖ := fun i hi ↦ not_not.1 (Nat.find_min hex hi)
  by_cases hb : ⟪B (d j), d j⟫_ℝ ≤ 0 ∨ Δ ≤ ‖z (j + 1)‖
  · have hzj : ‖z j‖ < Δ ∧ r j ≠ 0 := by
      rcases hj0 : j with - | i
      · exact ⟨by rwa [hz, norm_zero], by rw [hrun.r_zero_eq hz]; exact hg'.1⟩
      · have := hi i (by omega)
        exact ⟨this.2.1, this.2.2.1⟩
    have hdne := hrun.p_ne_zero_of_pos (fun i hi' _ ↦ (hi i hi').1) hzj.2
    have h1 : 0 ≤ ⟪z j, d j⟫_ℝ := by
      simpa [hz] using hrun.inner_sub_p_nonneg_of_pos hB (fun i hi' _ ↦ (hi i hi').1) le_rfl
    obtain ⟨τ, hτ, hτΔ⟩ := exists_norm_add_smul_eq hzj.1.le hdne
    refine ⟨z j + τ • d j, .inr ⟨hg', z, r, d, j, hrun, hz, hi, .inl ⟨hb, hτΔ, ⟨τ, rfl⟩,
      fun σ hσ hσΔ ↦ ?_⟩⟩⟩
    -- the point with `τ ≥ 0` is unique
    rw [(strictMonoOn_norm_add_smul hdne h1).injOn hτ hσ (hτΔ.trans hσΔ.symm)]
  · push Not at hb
    refine ⟨z (j + 1), .inr ⟨hg', z, r, d, j, hrun, hz, hi, .inr ⟨hb.1, hb.2, ?_, rfl⟩⟩⟩
    by_contra! hc
    exact hj ⟨hb.1, hb.2, hc.1, hc.2⟩

end Steihaug

/-! ### Local convergence of inexact Newton methods for optimization -/

section Local

variable [CompleteSpace E] {f' : E → E} {H : E → E →L[ℝ] E} {xs : E} {μ : ℝ}

/-- **[NW, Theorem 7.1][NW]** [Dembo–Eisenstat–Steihaug][DemboEisenstatSteihaug1982]: let `H` be the
Hessian of a function with the gradient `f'`, continuous at `x⋆`, with `f' x⋆ = 0` and `H x⋆`
coercive. For `0 ≤ η < η̂ < 1`, every run `x (k + 1) = x k + p k` with
`‖H (x k) (p k) + f' (x k)‖ ≤ η k ‖f' (x k)‖`, `η k ≤ η`, from a point close to `x⋆` converges to
`x⋆` and satisfies (7.4), `‖H x⋆ (x (k + 1) - x⋆)‖ ≤ η̂ ‖H x⋆ (x k - x⋆)‖`. This is
`ConvexAnalysis.inexactNewton_tendsto_of_lt_one` for `r = f'`. -/
theorem inexactNewton_gradient_tendsto (hH : HasFDerivAt f' (H xs) xs) (hHc : ContinuousAt H xs)
    (hfs : f' xs = 0) (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) {η q : ℝ}
    (hη : 0 ≤ η) (hq : η < q) (hq1 : q < 1) :
    ∃ δ > 0, ∀ (x p : ℕ → E) (ηk : ℕ → ℝ), x 0 ∈ ball xs δ → (∀ k, x (k + 1) = x k + p k) →
      (∀ k, ηk k ≤ η) → (∀ k, ‖H (x k) (p k) + f' (x k)‖ ≤ ηk k * ‖f' (x k)‖) →
      Tendsto x atTop (𝓝 xs) ∧
        ∀ k, ‖H xs (x (k + 1) - xs)‖ ≤ q * ‖H xs (x k - xs)‖ := by
  obtain ⟨δ, hδ, h⟩ := inexactNewton_tendsto_of_lt_one hH hfs hHc
    (isInvertible_of_mul_norm_sq_le_inner hμ hAμ) hη hq hq1
  refine ⟨δ, hδ, fun x p ηk h0 hx hη' hp ↦ ?_⟩
  have := h x p ηk h0 hx hη' fun k ↦ by rw [add_comm]; exact hp k
  exact ⟨this.2, fun k ↦ (this.1 k).1⟩

/-- **[NW, Theorem 7.2][NW]**, first part: under the hypotheses on `f'`, `H` and `x⋆` of
`ConvexAnalysis.inexactNewton_gradient_tendsto`, a run of an inexact Newton method that converges to
`x⋆`, with forcing terms `η k → 0`, converges Q-superlinearly. The method has to be followed only
from some index on. -/
theorem inexactNewton_gradient_convergesQSuperlinearly (hH : HasFDerivAt f' (H xs) xs)
    (hHc : ContinuousAt H xs) (hfs : f' xs = 0) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) {x p : ℕ → E} {ηk : ℕ → ℝ}
    (hx : ∀ᶠ k in atTop, x (k + 1) = x k + p k)
    (hp : ∀ᶠ k in atTop, ‖H (x k) (p k) + f' (x k)‖ ≤ ηk k * ‖f' (x k)‖)
    (hlim : Tendsto x atTop (𝓝 xs)) (hη : Tendsto ηk atTop (𝓝 0)) :
    ConvergesQSuperlinearly x xs := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hx.and hp)
  refine (convergesQSuperlinearly_comp_add_iff K).1 ?_
  exact inexactNewton_convergesQSuperlinearly (p := fun k ↦ p (k + K)) (η := fun k ↦ ηk (k + K))
    hH hfs hHc (isInvertible_of_mul_norm_sq_le_inner hμ hAμ)
    (fun k ↦ by rw [← (hK (k + K) (by omega)).1, Nat.add_right_comm])
    (fun k ↦ by rw [add_comm]; exact (hK (k + K) (by omega)).2)
    (hlim.comp (tendsto_add_atTop_nat K)) (hη.comp (tendsto_add_atTop_nat K))

/-- **[NW, Theorem 7.2][NW]**, second part: if `H` is the derivative of `f'` on a ball around `x⋆`
with `‖H y - H x⋆‖ ≤ L ‖y - x⋆‖` there, `f' x⋆ = 0` and `H x⋆` is coercive, a run of an inexact
Newton method (from some index on) that converges to `x⋆`, with forcing terms
`η k ≤ C ‖f' (x k)‖`, converges Q-quadratically. -/
theorem inexactNewton_gradient_convergesQQuadratically {ρ L C : ℝ} (hρ : 0 < ρ)
    (hH : ∀ y ∈ ball xs ρ, HasFDerivAt f' (H y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖H y - H xs‖ ≤ L * ‖y - xs‖) (hfs : f' xs = 0) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) {x p : ℕ → E} {ηk : ℕ → ℝ}
    (hx : ∀ᶠ k in atTop, x (k + 1) = x k + p k)
    (hp : ∀ᶠ k in atTop, ‖H (x k) (p k) + f' (x k)‖ ≤ ηk k * ‖f' (x k)‖)
    (hη : ∀ᶠ k in atTop, ηk k ≤ C * ‖f' (x k)‖) (hlim : Tendsto x atTop (𝓝 xs)) :
    ConvergesQQuadratically x xs := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hx.and hp)
  refine (convergesQQuadratically_comp_add_iff K).1 ?_
  exact inexactNewton_convergesQQuadratically (p := fun k ↦ p (k + K)) (η := fun k ↦ ηk (k + K))
    hρ hH hL hfs (isInvertible_of_mul_norm_sq_le_inner hμ hAμ)
    (fun k ↦ by rw [← (hK (k + K) (by omega)).1, Nat.add_right_comm])
    (fun k ↦ by rw [add_comm]; exact (hK (k + K) (by omega)).2)
    ((tendsto_add_atTop_nat K).eventually hη) (hlim.comp (tendsto_add_atTop_nat K))

end Local

/-! ### The trust-region Newton–CG method -/

section TrustRegionNewtonCG

variable [CompleteSpace E] {f : E → ℝ} {f' : E → E} {B : ℕ → E →L[ℝ] E} {Δmax η : ℝ}
  {x p : ℕ → E} {Δ ε : ℕ → ℝ}

/-- **Global convergence of the trust-region Newton–CG method, `η = 0`** [NW, Section 7.1][NW]:
under the hypotheses of `ConvexAnalysis.IsTrustRegionRun.tendsto_gradient_of_isSteihaugStep`, but
with `0 ≤ η < 1/4`, `liminf ‖∇f (x k)‖ = 0`. This is [NW, Theorem 4.5][NW],
`ConvexAnalysis.IsTrustRegionRun.frequently_norm_lt`, for these steps. -/
theorem IsTrustRegionRun.frequently_norm_lt_of_isSteihaugStep
    (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : 0 ≤ η) (hη' : η < 1 / 4) {β L R₀ : ℝ}
    (hB : ∀ k, ‖B k‖ ≤ β) (hBs : ∀ k, (B k : E →ₗ[ℝ] E).IsSymmetric)
    (hbdd : BddBelow (f '' {y | f y ≤ f (x 0)})) (hR₀ : 0 < R₀)
    (hf : ∀ y ∈ thickening R₀ {y | f y ≤ f (x 0)}, HasGradientAt f (f' y) y)
    (hL : ∀ y ∈ thickening R₀ {y | f y ≤ f (x 0)}, ∀ z ∈ thickening R₀ {y | f y ≤ f (x 0)},
      ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hp : ∀ k, IsSteihaugStep (B k) (f' (x k)) (Δ k) (ε k) (p k))
    (hε : ∀ k, ε k ≤ ‖f' (x k)‖) {δ : ℝ} (hδ : 0 < δ) : ∃ᶠ k in atTop, ‖f' (x k)‖ < δ :=
  have hB' : ∀ k, ‖B k‖ ≤ max β 1 := fun k ↦ (hB k).trans (le_max_left _ _)
  h.frequently_norm_lt hη hη' (lt_max_of_lt_right one_pos) hB' hbdd hR₀ hf hL (c₁ := 1 / 2)
    (γ := 1) (by norm_num) (fun k ↦ (hp k).decrease (h.radius_pos k) (hBs k) (hε k)
      (inner_apply_self_le_of_norm_le (hB' k) _))
    (fun k ↦ by rw [one_mul]; exact (hp k).norm_le (h.radius_pos k).le) hδ

/-- **Global convergence of the trust-region Newton–CG method** [NW, Section 7.1][NW]: runs of the
trust-region method ([NW, Algorithm 4.1][NW]) with CG–Steihaug steps for symmetric, uniformly
bounded model Hessians and tolerances `ε k ≤ ‖∇f (x k)‖` satisfy `∇f (x k) → 0`, for `0 < η < 1/4`,
`f` bounded below on the level set of `x 0`, and `∇f` Lipschitz on a neighbourhood of it. This is
[NW, Theorem 4.6][NW], `ConvexAnalysis.IsTrustRegionRun.tendsto_gradient`, for these steps. The
model Hessians need not be positive definite. -/
theorem IsTrustRegionRun.tendsto_gradient_of_isSteihaugStep
    (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : 0 < η) (hη' : η < 1 / 4) {β L R₀ : ℝ}
    (hB : ∀ k, ‖B k‖ ≤ β) (hBs : ∀ k, (B k : E →ₗ[ℝ] E).IsSymmetric)
    (hbdd : BddBelow (f '' {y | f y ≤ f (x 0)})) (hR₀ : 0 < R₀)
    (hf : ∀ y ∈ thickening R₀ {y | f y ≤ f (x 0)}, HasGradientAt f (f' y) y)
    (hL : ∀ y ∈ thickening R₀ {y | f y ≤ f (x 0)}, ∀ z ∈ thickening R₀ {y | f y ≤ f (x 0)},
      ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hp : ∀ k, IsSteihaugStep (B k) (f' (x k)) (Δ k) (ε k) (p k))
    (hε : ∀ k, ε k ≤ ‖f' (x k)‖) : Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) :=
  have hB' : ∀ k, ‖B k‖ ≤ max β 1 := fun k ↦ (hB k).trans (le_max_left _ _)
  h.tendsto_gradient hη hη' (lt_max_of_lt_right one_pos) hB' hbdd hR₀ hf hL (c₁ := 1 / 2) (γ := 1)
    (by norm_num) (fun k ↦ (hp k).decrease (h.radius_pos k) (hBs k) (hε k)
      (inner_apply_self_le_of_norm_le (hB' k) _))
    fun k ↦ by rw [one_mul]; exact (hp k).norm_le (h.radius_pos k).le

omit [CompleteSpace E] in
/-- **Existence of runs of the trust-region Newton–CG method** in finite dimension: for symmetric
Hessians `H y` and any rule `e y` for the tolerance, from every `x₀` and `Δ₀ ∈ (0, Δmax)`. -/
theorem exists_isTrustRegionRun_isSteihaugStep [FiniteDimensional ℝ E] (f : E → ℝ) (f' : E → E)
    {H : E → E →L[ℝ] E} (hH : ∀ y, (H y : E →ₗ[ℝ] E).IsSymmetric) (e : E → ℝ) (η : ℝ) (x₀ : E)
    {Δ₀ Δmax : ℝ} (hΔ₀ : 0 < Δ₀) (hΔmax : Δ₀ < Δmax) :
    ∃ (x p : ℕ → E) (Δ : ℕ → ℝ), x 0 = x₀ ∧ Δ 0 = Δ₀ ∧
      IsTrustRegionRun f f' (fun k ↦ H (x k)) Δmax η x p Δ ∧
      ∀ k, IsSteihaugStep (H (x k)) (f' (x k)) (Δ k) (e (x k)) (p k) :=
  exists_isTrustRegionRun f f' H η (P := fun y Δ p ↦ IsSteihaugStep (H y) (f' y) Δ (e y) p)
    (fun y _ hΔ ↦ exists_isSteihaugStep (hH y) (f' y) hΔ (e y)) x₀ hΔ₀ hΔmax

variable {xs : E} {H : E → E →L[ℝ] E} {μ : ℝ} {ηk : ℕ → ℝ}

/-- The common part of the local results: eventually, the Hessians are symmetric and coercive, the
steps have the decrease (4.20) and are inexact Newton steps if the trust region is large enough. -/
private theorem eventually_steihaug (h : IsLocalTrustRegionRun f f' B η x p Δ)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hH : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (H y) y) (hHc : ContinuousAt H xs)
    (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k))
    (hp : ∀ᶠ k in atTop, IsSteihaugStep (B k) (f' (x k)) (Δ k) (ε k) (p k))
    (hηk0 : ∀ᶠ k in atTop, 0 ≤ ηk k) (hε : ∀ᶠ k in atTop, ε k ≤ ηk k * ‖f' (x k)‖)
    (hηk : Tendsto ηk atTop (𝓝 0)) :
    (∀ᶠ k in atTop, 1 / 2 * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / (‖H xs‖ + 1)) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k)) ∧
    (∀ᶠ k in atTop, B k (-(B k).inverse (f' (x k))) = -f' (x k)) ∧
    ∀ᶠ k in atTop, ‖-(B k).inverse (f' (x k))‖ ≤ Δ k / 2 →
      ‖B k (p k) + f' (x k)‖ ≤ ηk k * ‖f' (x k)‖ := by
  have hHx : Tendsto (fun k ↦ H (x k)) atTop (𝓝 (H xs)) := hHc.tendsto.comp hlim
  have hsym : ∀ᶠ k in atTop, (B k : E →ₗ[ℝ] E).IsSymmetric := by
    filter_upwards [hBH, hlim.eventually hf.eventually_nhds, hlim.eventually hH] with k h1 h2 h3
    rw [h1]
    exact isSymmetric_of_hasFDerivAt_gradient h2 h3
  have hnorm : ∀ᶠ k in atTop, ‖B k‖ ≤ ‖H xs‖ + 1 := by
    filter_upwards [hBH, hHx.norm.eventually_lt_const (lt_add_one _)] with k h1 h2
    rw [h1]
    exact h2.le
  have hcoer : ∀ᶠ k in atTop, ∀ z, μ / 2 * ‖z‖ ^ 2 ≤ ⟪B k z, z⟫_ℝ := by
    have : ∀ᶠ k in atTop, ‖H (x k) - H xs‖ ≤ μ / 2 := by
      have := (hHx.sub_const (H xs)).norm
      rw [sub_self, norm_zero] at this
      exact this.eventually (ge_mem_nhds (half_pos hμ))
    filter_upwards [hBH, this] with k h1 h2 z
    rw [h1]
    simpa only [sub_half] using mul_norm_sq_le_inner_of_norm_sub_le hAμ h2 z
  have hinv : ∀ᶠ k in atTop, B k (-(B k).inverse (f' (x k))) = -f' (x k) := by
    filter_upwards [hcoer] with k h1
    rw [map_neg, (isInvertible_of_mul_norm_sq_le_inner (half_pos hμ) h1).self_apply_inverse]
  refine ⟨?_, hinv, ?_⟩
  · filter_upwards [hsym, hnorm, hp, hε, hηk.eventually_le_const one_pos, h.radius_pos]
      with k h1 h2 h3 h4 h5 h6
    rcases eq_or_ne (f' (x k)) 0 with hg | hg
    · simp [h3.eq_zero hg, hg]
    refine h3.decrease (h6 hg) h1 (h4.trans ?_) (inner_apply_self_le_of_norm_le h2 _)
    calc _ ≤ 1 * ‖f' (x k)‖ := by gcongr
      _ = _ := one_mul _
  · filter_upwards [hsym, hcoer, hinv, hp, hε, hηk0, h.radius_pos] with k h1 h2 h3 h4 h5 h6 h7 hN
    rcases eq_or_ne (f' (x k)) 0 with hg | hg
    · simp [h4.eq_zero hg, hg]
    have hB0 : ∀ v, 0 ≤ ⟪B k v, v⟫_ℝ := fun v ↦ le_trans (by positivity) (h2 v)
    rcases h4.apply_add_eq_zero_or_norm_lt h1 hB0 h3 (by linarith [h7 hg]) with h8 | h8
    · rw [h8, norm_zero]; positivity
    · exact h8.le.trans h5

/-- **Local superlinear convergence of the trust-region Newton–CG method** (the remark on
Algorithm 7.2 in [NW, Section 7.1][NW], with [NW, Theorem 4.9][NW]) for local runs: let `f` have the
gradient `f'` and the Hessian `H y` near `x⋆`, `H` continuous at `x⋆`, `f' x⋆ = 0` and `H x⋆`
coercive. If a run of the trust-region method with `η < 1`, `B k = H (x k)` and CG–Steihaug steps
converges to `x⋆` and the tolerances are `ε k ≤ ηk k ‖∇f (x k)‖` with `0 ≤ ηk k → 0`, for all large
`k`, then the trust region becomes inactive, all steps are taken, they are inexact Newton steps with
the forcing terms `ηk k`, and the convergence is Q-superlinear. -/
theorem IsLocalTrustRegionRun.convergesQSuperlinearly_of_isSteihaugStep
    (h : IsLocalTrustRegionRun f f' B η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hH : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (H y) y) (hHc : ContinuousAt H xs) (hfs : f' xs = 0)
    (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k))
    (hp : ∀ᶠ k in atTop, IsSteihaugStep (B k) (f' (x k)) (Δ k) (ε k) (p k))
    (hηk0 : ∀ᶠ k in atTop, 0 ≤ ηk k) (hε : ∀ᶠ k in atTop, ε k ≤ ηk k * ‖f' (x k)‖)
    (hηk : Tendsto ηk atTop (𝓝 0)) :
    (∀ᶠ k in atTop, (f' (x k) ≠ 0 → ‖p k‖ < Δ k) ∧ x (k + 1) = x k + p k ∧
      ‖H (x k) (p k) + f' (x k)‖ ≤ ηk k * ‖f' (x k)‖) ∧ ConvergesQSuperlinearly x xs := by
  obtain ⟨hdec, hpN, hres⟩ := eventually_steihaug h hf hH hHc hμ hAμ hlim hBH hp hηk0 hε hηk
  have hB : Tendsto B atTop (𝓝 (H xs)) :=
    (hHc.tendsto.comp hlim).congr' (hBH.mono fun k hk ↦ hk.symm)
  have hsim := forall_eventually_norm_sub_le_of_norm_apply_add_le (Δ := Δ) hB hμ hAμ hpN hηk0 hηk
    hres
  obtain ⟨h1, h2⟩ := h.convergesQSuperlinearly_of_hessian hη hf hH hHc hfs hμ hAμ hlim hBH
    (by positivity) (c₁ := 1 / 2) (by norm_num) hdec (γ := 1)
    ((hp.and h.radius_nonneg).mono fun k hk ↦ by rw [one_mul]; exact hk.1.norm_le hk.2) hpN hsim
  refine ⟨?_, h2⟩
  filter_upwards [h1, hres, hBH] with k h3 h4 h5
  exact ⟨h3.2.2, h3.2.1, by rw [← h5]; exact h4 h3.1⟩

/-- **Local quadratic convergence of the trust-region Newton–CG method** for local runs: under the
hypotheses of `ConvexAnalysis.IsLocalTrustRegionRun.convergesQSuperlinearly_of_isSteihaugStep`, with
the Hessian `H` the derivative of `f'` on a ball around `x⋆` and `‖H y - H x⋆‖ ≤ L ‖y - x⋆‖` there,
the convergence is Q-quadratic if `ε k ≤ C ‖∇f (x k)‖²` for all large `k`. -/
theorem IsLocalTrustRegionRun.convergesQQuadratically_of_isSteihaugStep {ρ L C : ℝ}
    (h : IsLocalTrustRegionRun f f' B η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hρ : 0 < ρ)
    (hH : ∀ y ∈ ball xs ρ, HasFDerivAt f' (H y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖H y - H xs‖ ≤ L * ‖y - xs‖) (hfs : f' xs = 0)
    (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k))
    (hp : ∀ᶠ k in atTop, IsSteihaugStep (B k) (f' (x k)) (Δ k) (ε k) (p k))
    (hε : ∀ᶠ k in atTop, ε k ≤ C * ‖f' (x k)‖ ^ 2) : ConvergesQQuadratically x xs := by
  obtain ⟨hHc, -, -⟩ := continuousAt_and_hasStrictFDerivAt_of_norm_sub_le hρ hH hL hfs
  have hf'c : Tendsto (fun k ↦ max C 0 * ‖f' (x k)‖) atTop (𝓝 0) := by
    have := ((hH xs (mem_ball_self hρ)).continuousAt.tendsto.comp hlim).norm.const_mul (max C 0)
    simpa [hfs] using this
  obtain ⟨h1, -⟩ := h.convergesQSuperlinearly_of_isSteihaugStep hη hf
    (eventually_of_mem (ball_mem_nhds xs hρ) hH) hHc hfs hμ hAμ hlim hBH hp
    (.of_forall fun k ↦ by positivity) (hε.mono fun k hk ↦ hk.trans (by
      rw [mul_assoc, ← sq]; gcongr; exact le_max_left _ _)) hf'c
  exact inexactNewton_gradient_convergesQQuadratically hρ hH hL hfs hμ hAμ
    (h1.mono fun k hk ↦ hk.2.1) (h1.mono fun k hk ↦ hk.2.2) (.of_forall fun _ ↦ le_rfl) hlim

/-- **Local superlinear convergence of the trust-region Newton–CG method** for runs of
[NW, Algorithm 4.1][NW]: the statement of
`ConvexAnalysis.IsLocalTrustRegionRun.convergesQSuperlinearly_of_isSteihaugStep`, with `‖p k‖ < Δ k`
for all large `k`. -/
theorem IsTrustRegionRun.convergesQSuperlinearly_of_isSteihaugStep
    (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hH : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (H y) y) (hHc : ContinuousAt H xs) (hfs : f' xs = 0)
    (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k))
    (hp : ∀ᶠ k in atTop, IsSteihaugStep (B k) (f' (x k)) (Δ k) (ε k) (p k))
    (hηk0 : ∀ᶠ k in atTop, 0 ≤ ηk k) (hε : ∀ᶠ k in atTop, ε k ≤ ηk k * ‖f' (x k)‖)
    (hηk : Tendsto ηk atTop (𝓝 0)) :
    (∀ᶠ k in atTop, ‖p k‖ < Δ k ∧ x (k + 1) = x k + p k ∧
      ‖H (x k) (p k) + f' (x k)‖ ≤ ηk k * ‖f' (x k)‖) ∧ ConvergesQSuperlinearly x xs := by
  obtain ⟨h1, h2⟩ := h.isLocalTrustRegionRun.convergesQSuperlinearly_of_isSteihaugStep hη hf hH hHc
    hfs hμ hAμ hlim hBH hp hηk0 hε hηk
  refine ⟨(h1.and hp).mono fun k hk ↦ ⟨?_, hk.1.2⟩, h2⟩
  rcases eq_or_ne (f' (x k)) 0 with hg | hg
  · rw [hk.2.eq_zero hg, norm_zero]; exact h.radius_pos k
  · exact hk.1.1 hg

/-- **Local quadratic convergence of the trust-region Newton–CG method** for runs of
[NW, Algorithm 4.1][NW]: the statement of
`ConvexAnalysis.IsLocalTrustRegionRun.convergesQQuadratically_of_isSteihaugStep`. -/
theorem IsTrustRegionRun.convergesQQuadratically_of_isSteihaugStep {ρ L C : ℝ}
    (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : η < 1)
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hρ : 0 < ρ)
    (hH : ∀ y ∈ ball xs ρ, HasFDerivAt f' (H y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖H y - H xs‖ ≤ L * ‖y - xs‖) (hfs : f' xs = 0)
    (hμ : 0 < μ) (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) (hlim : Tendsto x atTop (𝓝 xs))
    (hBH : ∀ᶠ k in atTop, B k = H (x k))
    (hp : ∀ᶠ k in atTop, IsSteihaugStep (B k) (f' (x k)) (Δ k) (ε k) (p k))
    (hε : ∀ᶠ k in atTop, ε k ≤ C * ‖f' (x k)‖ ^ 2) : ConvergesQQuadratically x xs :=
  h.isLocalTrustRegionRun.convergesQQuadratically_of_isSteihaugStep hη hf hρ hH hL hfs hμ hAμ hlim
    hBH hp hε

end TrustRegionNewtonCG

/-! ### The line search Newton–CG method -/

section LineSearchNewtonCG

/-- `p` is a direction of the **line search Newton–CG method** (truncated Newton method), the inner
loop of [NW, Algorithm 7.1][NW], for the gradient `g`, the Hessian `B` and the tolerance `ε`. The
conjugate gradient method for `B p = -g` starts at `z 0 = 0` and makes steps while the curvature
`⟪B (d i), d i⟫` is positive and `r (i + 1)` fails the test `‖r‖ < ε` or `r = 0`. At the first index
`j` where this is violated,
* if `⟪B (d j), d j⟫ ≤ 0`, then `p = -g` for `j = 0` and `p = z j` for `j > 0`;
* otherwise `r (j + 1)` passes the test and `p = z (j + 1)`. -/
def IsNewtonCGDirection (B : E →L[ℝ] E) (g : E) (ε : ℝ) (p : E) : Prop :=
  ∃ (z r d : ℕ → E) (j : ℕ), IsCGRun B (-g) z r d ∧ z 0 = 0 ∧
    (∀ i < j, 0 < ⟪B (d i), d i⟫_ℝ ∧ r (i + 1) ≠ 0 ∧ ε ≤ ‖r (i + 1)‖) ∧
    (⟪B (d j), d j⟫_ℝ ≤ 0 ∧ p = (if j = 0 then -g else z j) ∨
      0 < ⟪B (d j), d j⟫_ℝ ∧ (r (j + 1) = 0 ∨ ‖r (j + 1)‖ < ε) ∧ p = z (j + 1))

variable {B : E →L[ℝ] E} {g p : E} {ε : ℝ}

/-- A Newton–CG direction is `-g`, after negative curvature at the first step, or an iterate `z k`,
`k ≥ 1`, of the conjugate gradient method with positive curvatures. -/
theorem IsNewtonCGDirection.eq_neg_or_exists (h : IsNewtonCGDirection B g ε p) :
    (⟪B g, g⟫_ℝ ≤ 0 ∧ p = -g) ∨ ∃ (z r d : ℕ → E) (k : ℕ), IsCGRun B (-g) z r d ∧ z 0 = 0 ∧ 1 ≤ k ∧
      (∀ i < k, 0 < ⟪B (d i), d i⟫_ℝ) ∧ p = z k := by
  obtain ⟨z, r, d, j, hrun, hz, hi, ⟨hc, rfl⟩ | ⟨hc, -, rfl⟩⟩ := h
  · rcases eq_or_ne j 0 with rfl | hj
    · rw [hrun.p_zero, hrun.r_zero_eq hz] at hc
      exact .inl ⟨by simpa using hc, by simp⟩
    · exact .inr ⟨z, r, d, j, hrun, hz, by omega, fun i h ↦ (hi i h).1, by simp [hj]⟩
  · refine .inr ⟨z, r, d, j + 1, hrun, hz, by omega, fun i h ↦ ?_, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    exacts [(hi i h).1, hc]

/-- The Newton–CG direction for `g = 0` is `0`. -/
theorem IsNewtonCGDirection.eq_zero (h : IsNewtonCGDirection B g ε p) (hg : g = 0) : p = 0 := by
  rcases h.eq_neg_or_exists with ⟨-, rfl⟩ | ⟨z, r, d, k, hrun, hz, hk, hd, rfl⟩
  · simp [hg]
  · have := hd 0 hk
    simp [hrun.p_zero, hrun.r_zero_eq hz, hg] at this

/-- **Quantitative descent**: `‖g‖² ≤ M (-⟪g, p⟫)` for a Newton–CG direction, a symmetric `B` with
`⟪B g, g⟫ ≤ M ‖g‖²` and `M ≥ 1`. `B` may be indefinite. -/
theorem IsNewtonCGDirection.sq_norm_le (h : IsNewtonCGDirection B g ε p)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) {M : ℝ} (hM : 1 ≤ M) (hBM : ⟪B g, g⟫_ℝ ≤ M * ‖g‖ ^ 2) :
    ‖g‖ ^ 2 ≤ M * -⟪g, p⟫_ℝ := by
  rcases h.eq_neg_or_exists with ⟨-, rfl⟩ | ⟨z, r, d, k, hrun, hz, hk, hd, rfl⟩
  · rw [inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    exact le_mul_of_one_le_left (sq_nonneg _) hM
  · exact hrun.sq_norm_le_mul hz hB hk hd hBM

/-- **Newton–CG directions are descent directions** [NW, Section 7.1][NW]: `⟪g, p⟫ < 0` for `g ≠ 0`
and every symmetric `B`. -/
theorem IsNewtonCGDirection.inner_neg (h : IsNewtonCGDirection B g ε p)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) : ⟪g, p⟫_ℝ < 0 := by
  have hn : 0 < ‖g‖ ^ 2 := by have := norm_pos_iff.2 hg; positivity
  have h1 := h.sq_norm_le hB (M := max 1 ‖B‖) (le_max_left _ _)
    (inner_apply_self_le_of_norm_le (le_max_right _ _) g)
  have hM : 0 < max 1 ‖B‖ := lt_max_of_lt_left one_pos
  exact neg_pos.1 ((mul_pos_iff_of_pos_left hM).1 (hn.trans_le h1))

/-- **The angle condition for Newton–CG directions**: for a symmetric, possibly indefinite `B` and
`0 < m ≤ M` with `⟪B g, g⟫ ≤ M ‖g‖²`, if the direction is `p = -g` or has the curvature
`m ‖p‖² ≤ ⟪B p, p⟫`, then `√(m / M) ‖g‖ ‖p‖ ≤ -⟪g, p⟫`. -/
theorem IsNewtonCGDirection.angle (h : IsNewtonCGDirection B g ε p)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hBm : p = -g ∨ m * ‖p‖ ^ 2 ≤ ⟪B p, p⟫_ℝ) (hBM : ⟪B g, g⟫_ℝ ≤ M * ‖g‖ ^ 2) :
    √(m / M) * (‖g‖ * ‖p‖) ≤ -⟪g, p⟫_ℝ := by
  have hM : 0 < M := hm.trans_le hmM
  have neg : ∀ q, q = -g → √(m / M) * (‖g‖ * ‖q‖) ≤ -⟪g, q⟫_ℝ := by
    rintro _ rfl
    rw [norm_neg, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, ← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.sqrt_le_one.2 ((div_le_one hM).2 hmM))
  rcases hBm with hp | h2
  · exact neg p hp
  rcases h.eq_neg_or_exists with ⟨-, hp⟩ | ⟨z, r, d, k, hrun, hz, hk, hd, rfl⟩
  · exact neg p hp
  have h1 := hrun.sq_norm_le_mul hz hB hk hd hBM
  rw [hrun.inner_apply_self_eq hz hB hd] at h2
  set s := -⟪g, z k⟫_ℝ
  have hs : 0 ≤ s := (by positivity : (0 : ℝ) ≤ m * ‖z k‖ ^ 2).trans h2
  refine le_of_sq_le_sq ?_ hs
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, div_mul_eq_mul_div, div_le_iff₀ hM]
  calc m * (‖g‖ ^ 2 * ‖z k‖ ^ 2) = ‖g‖ ^ 2 * (m * ‖z k‖ ^ 2) := by ring
    _ ≤ M * s * s := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- For `B` with `⟪B v, v⟫ > 0` for `v ≠ 0`, a Newton–CG direction passes the residual test: it is
an inexact Newton step. -/
theorem IsNewtonCGDirection.apply_add_eq_zero_or_norm_lt (h : IsNewtonCGDirection B g ε p)
    (hB0 : ∀ v ≠ 0, 0 < ⟪B v, v⟫_ℝ) : B p + g = 0 ∨ ‖B p + g‖ < ε := by
  rcases eq_or_ne g 0 with hg | hg
  · simp [h.eq_zero hg, hg]
  obtain ⟨z, r, d, j, hrun, hz, hi, ⟨hc, -⟩ | ⟨-, h, rfl⟩⟩ := h
  · have hrj : r j ≠ 0 := by
      rcases j with - | j
      · rwa [hrun.r_zero_eq hz]
      · exact (hi j j.lt_succ_self).2.1
    exact absurd (hB0 _ (hrun.p_ne_zero hB0 hrj)) (not_lt.2 hc)
  · rwa [hrun.r_eq_add] at h

/-- For a symmetric positive semidefinite `B` and a solvable Newton equation `B pN = -g`, a
Newton–CG direction passes the residual test: it is an inexact Newton step. -/
theorem IsNewtonCGDirection.apply_add_eq_zero_or_norm_lt_of_apply_eq
    (h : IsNewtonCGDirection B g ε p) (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hB0 : ∀ v, 0 ≤ ⟪B v, v⟫_ℝ) {pN : E} (hpN : B pN = -g) : B p + g = 0 ∨ ‖B p + g‖ < ε := by
  rcases eq_or_ne g 0 with hg | hg
  · simp [h.eq_zero hg, hg]
  obtain ⟨z, r, d, j, hrun, hz, hi, ⟨hc, -⟩ | ⟨-, h, rfl⟩⟩ := h
  · have hrj : r j ≠ 0 := by
      rcases j with - | j
      · rwa [hrun.r_zero_eq hz]
      · exact (hi j j.lt_succ_self).2.1
    have hd := hrun.inner_map_p_p_pos_of_apply_eq hB hB0 hpN
    exact absurd (hd j (hrun.p_ne_zero_of_pos (fun i _ ↦ hd i) hrj)) (not_lt.2 hc)
  · rwa [hrun.r_eq_add] at h

/-- **Existence of Newton–CG directions** in finite dimension, for every symmetric `B` and every
`ε`. -/
theorem exists_isNewtonCGDirection [FiniteDimensional ℝ E] (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (g : E) (ε : ℝ) : ∃ p, IsNewtonCGDirection B g ε p := by
  classical
  have hrun := isCGRun_cgState B (-g) 0
  set z := fun k ↦ (cgState B (-g) 0 k).1
  set r := fun k ↦ (cgState B (-g) 0 k).2.1
  set d := fun k ↦ (cgState B (-g) 0 k).2.2
  have hex : ∃ j, ¬ (0 < ⟪B (d j), d j⟫_ℝ ∧ r (j + 1) ≠ 0 ∧ ε ≤ ‖r (j + 1)‖) := by
    obtain ⟨j, hj⟩ := hrun.exists_inner_nonpos_or_r_eq_zero hB
    refine ⟨j, fun h ↦ ?_⟩
    rcases hj with hj | hj
    exacts [absurd h.1 (not_lt.2 hj), h.2.1 hj]
  set j := Nat.find hex
  have hj := Nat.find_spec hex
  have hi : ∀ i < j, 0 < ⟪B (d i), d i⟫_ℝ ∧ r (i + 1) ≠ 0 ∧ ε ≤ ‖r (i + 1)‖ :=
    fun i hi ↦ not_not.1 (Nat.find_min hex hi)
  rcases le_or_gt ⟪B (d j), d j⟫_ℝ 0 with hc | hc
  · exact ⟨_, z, r, d, j, hrun, rfl, hi, .inl ⟨hc, rfl⟩⟩
  · refine ⟨_, z, r, d, j, hrun, rfl, hi, .inr ⟨hc, ?_, rfl⟩⟩
    by_contra! h
    exact hj ⟨hc, h.1, h.2⟩

/-- **Global convergence of the line search Newton–CG method** ([NW, Algorithm 7.1][NW] with Wolfe
steps), for symmetric, possibly indefinite Hessians `B k` with `⟪B k g, g⟫ ≤ M ‖g‖²` at the gradient
`g = ∇f (x k)`: if every direction is the steepest descent direction or has the curvature
`m ‖p k‖² ≤ ⟪B k (p k), p k⟫`, `0 < m ≤ M`, `∇f` is Lipschitz on the level set of `x 0` and `f` is
bounded below along the run, then `∇f (x k) → 0`. The tolerances `ε k` are arbitrary. For uniformly
positive definite Hessians see `ConvexAnalysis.tendsto_gradient_of_isNewtonCGDirection_of_le`. -/
theorem tendsto_gradient_of_isNewtonCGDirection {f : E → ℝ} {f' : E → E} {B : ℕ → E →L[ℝ] E}
    {x p : ℕ → E} {α ε : ℕ → ℝ} {c₁ c₂ L m M : ℝ}
    (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 ≤ α k) (hBs : ∀ k, (B k : E →ₗ[ℝ] E).IsSymmetric) (hm : 0 < m) (hmM : m ≤ M)
    (hBm : ∀ k, p k = -f' (x k) ∨ m * ‖p k‖ ^ 2 ≤ ⟪B k (p k), p k⟫_ℝ)
    (hBM : ∀ k, ⟪B k (f' (x k)), f' (x k)⟫_ℝ ≤ M * ‖f' (x k)‖ ^ 2)
    (hp : ∀ k, IsNewtonCGDirection (B k) (f' (x k)) (ε k) (p k))
    (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hL : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hbdd : BddBelow (range fun k ↦ f (x k))) : Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) := by
  by_cases h0 : ∃ K, f' (x K) = 0
  · -- the run stays at a critical point
    obtain ⟨K, hK⟩ := h0
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩)
    induction k, hk using Nat.le_induction with
    | base => exact hK.symm
    | succ k _ ih =>
      simp only at ih ⊢
      rw [hx, (hp k).eq_zero ih.symm, smul_zero, add_zero, ih]
  push Not at h0
  exact tendsto_gradient_of_wolfeConditions hx hα (fun k ↦ (hp k).inner_neg (hBs k) (h0 k)) hW
    hc₁ hc₂ hL hbdd (δ := √(m / M)) (Real.sqrt_pos.2 (div_pos hm (hm.trans_le hmM)))
    fun k ↦ (hp k).angle (hBs k) hm hmM (hBm k) (hBM k)

/-- **Global convergence of the line search Newton–CG method for uniformly positive definite
Hessians**, `m ‖v‖² ≤ ⟪B k v, v⟫ ≤ M ‖v‖²` for all `v` and `k`, `m > 0`. -/
theorem tendsto_gradient_of_isNewtonCGDirection_of_le {f : E → ℝ} {f' : E → E}
    {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {α ε : ℕ → ℝ} {c₁ c₂ L m M : ℝ}
    (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 ≤ α k) (hBs : ∀ k, (B k : E →ₗ[ℝ] E).IsSymmetric) (hm : 0 < m)
    (hBm : ∀ k v, m * ‖v‖ ^ 2 ≤ ⟪B k v, v⟫_ℝ) (hBM : ∀ k v, ⟪B k v, v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (hp : ∀ k, IsNewtonCGDirection (B k) (f' (x k)) (ε k) (p k))
    (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hL : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hbdd : BddBelow (range fun k ↦ f (x k))) : Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) :=
  tendsto_gradient_of_isNewtonCGDirection (M := max m M) hx hα hBs hm (le_max_left _ _)
    (fun k ↦ .inr (hBm k _)) (fun k ↦ (hBM k _).trans (by gcongr; exact le_max_right _ _)) hp hW
    hc₁ hc₂ hL hbdd

/-- **Existence of runs of the line search Newton–CG method** in finite dimension: for symmetric
Hessians `H y`, any rule `e y` for the tolerance, `f` bounded below with gradient `f'`, `0 < c₁ < 1`
and `c₁ ≤ c₂`, there is a run with strong Wolfe steps from every `x₀`. -/
theorem exists_isNewtonCGDirection_run [FiniteDimensional ℝ E] {f : E → ℝ} {f' : E → E}
    {H : E → E →L[ℝ] E} (hH : ∀ y, (H y : E →ₗ[ℝ] E).IsSymmetric) (e : E → ℝ)
    (hf : ∀ y, HasGradientAt f (f' y) y) (hbdd : BddBelow (range f)) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₁1 : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) (x₀ : E) :
    ∃ (x p : ℕ → E) (α : ℕ → ℝ), x 0 = x₀ ∧ ∀ k, x (k + 1) = x k + α k • p k ∧ 0 < α k ∧
      IsNewtonCGDirection (H (x k)) (f' (x k)) (e (x k)) (p k) ∧
      StrongWolfeConditions f f' c₁ c₂ (x k) (p k) (α k) := by
  have hstep : ∀ y, ∃ (p : E) (α : ℝ), 0 < α ∧ IsNewtonCGDirection (H y) (f' y) (e y) p ∧
      StrongWolfeConditions f f' c₁ c₂ y p α := fun y ↦ by
    obtain ⟨p, hp⟩ := exists_isNewtonCGDirection (hH y) (f' y) (e y)
    rcases eq_or_ne (f' y) 0 with hg | hg
    · refine ⟨p, 1, one_pos, hp, ?_⟩
      simp [hp.eq_zero hg, StrongWolfeConditions, ArmijoCondition]
    · obtain ⟨α, hα, h⟩ := exists_strongWolfeConditions (fun t _ ↦ hf (y + t • p))
        (hbdd.mono (by rintro _ ⟨t, -, rfl⟩; exact mem_range_self _)) hc₁ hc₁1 hc₁₂
        (hp.inner_neg (hH y) hg)
      exact ⟨p, α, hα, hp, h⟩
  choose P A hA hP hW using hstep
  let x : ℕ → E := fun k ↦ k.rec x₀ fun _ y ↦ y + A y • P y
  exact ⟨x, fun k ↦ P (x k), fun k ↦ A (x k), rfl, fun k ↦ ⟨rfl, hA _, hP _, hW _⟩⟩

/-- Near `x⋆` with `f' x⋆ = 0` and `H x⋆` coercive, Newton–CG directions with tolerances
`ε k ≤ ηk k ‖f' (x k)‖`, `ηk k ≥ 0`, are inexact Newton steps with the forcing terms `ηk k`. -/
theorem eventually_norm_apply_add_le_of_isNewtonCGDirection {f' : E → E} {H : E → E →L[ℝ] E}
    {xs : E} {μ : ℝ} (hHc : ContinuousAt H xs) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) {x p : ℕ → E} {ε ηk : ℕ → ℝ}
    (hp : ∀ᶠ k in atTop, IsNewtonCGDirection (H (x k)) (f' (x k)) (ε k) (p k))
    (hηk0 : ∀ᶠ k in atTop, 0 ≤ ηk k) (hε : ∀ᶠ k in atTop, ε k ≤ ηk k * ‖f' (x k)‖)
    (hlim : Tendsto x atTop (𝓝 xs)) :
    ∀ᶠ k in atTop, ‖H (x k) (p k) + f' (x k)‖ ≤ ηk k * ‖f' (x k)‖ := by
  have hs : ∀ᶠ k in atTop, ‖H (x k) - H xs‖ ≤ μ / 2 := by
    have := ((hHc.tendsto.comp hlim).sub_const (H xs)).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually (ge_mem_nhds (half_pos hμ))
  filter_upwards [hs, hp, hε, hηk0] with k h1 h2 h3 h5
  have hB0 : ∀ v ≠ 0, 0 < ⟪H (x k) v, v⟫_ℝ := fun v hv ↦ by
    have := norm_pos_iff.2 hv
    have h4 := mul_norm_sq_le_inner_of_norm_sub_le hAμ h1 v
    exact lt_of_lt_of_le (by rw [sub_half]; positivity) h4
  rcases h2.apply_add_eq_zero_or_norm_lt hB0 with h6 | h6
  · rw [h6, norm_zero]; positivity
  · exact h6.le.trans h3

/-- **The line search eventually accepts the unit step for Newton–CG directions** (NW's remark on
Algorithm 7.1, with [NW, Theorem 3.6 (i)][NW]): if the run converges to `x⋆` with `f' x⋆ = 0` and
`H x⋆` coercive and the tolerances satisfy `ε k ≤ ηk k ‖f' (x k)‖` with `0 ≤ ηk k → 0`, then the
step `1` satisfies the strong Wolfe conditions with `0 ≤ c₁ < 1/2` and `0 < c₂` for large `k`. -/
theorem eventually_strongWolfeConditions_one_of_isNewtonCGDirection [CompleteSpace E] {f : E → ℝ}
    {f' : E → E} {H : E → E →L[ℝ] E} {xs : E} {μ c₁ c₂ : ℝ}
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hH : HasFDerivAt f' (H xs) xs)
    (hHc : ContinuousAt H xs) (hfs : f' xs = 0) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) {x p : ℕ → E} {ε ηk : ℕ → ℝ}
    (hp : ∀ᶠ k in atTop, IsNewtonCGDirection (H (x k)) (f' (x k)) (ε k) (p k))
    (hηk0 : ∀ᶠ k in atTop, 0 ≤ ηk k) (hε : ∀ᶠ k in atTop, ε k ≤ ηk k * ‖f' (x k)‖)
    (hlim : Tendsto x atTop (𝓝 xs)) (hη : Tendsto ηk atTop (𝓝 0)) (hc₁0 : 0 ≤ c₁)
    (hc₁ : c₁ < 1 / 2) (hc₂ : 0 < c₂) :
    ∀ᶠ k in atTop, StrongWolfeConditions f f' c₁ c₂ (x k) (p k) 1 := by
  refine eventually_strongWolfeConditions_one hf hH hμ hAμ hfs hlim ?_ hc₁0 hc₁ hc₂
  have hHx : Tendsto (fun k ↦ H (x k)) atTop (𝓝 (H xs)) := hHc.tendsto.comp hlim
  have hres := eventually_norm_apply_add_le_of_isNewtonCGDirection hHc hμ hAμ hp hηk0 hε hlim
  have hd : Tendsto (fun k ↦ ηk k * (2 * (‖H xs‖ + 1)) + ‖H (x k) - H xs‖) atTop (𝓝 0) := by
    have h1 := (hHx.sub_const (H xs)).norm
    rw [sub_self, norm_zero] at h1
    simpa using (hη.mul_const (2 * (‖H xs‖ + 1))).add h1
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  filter_upwards [hres, hηk0, hd.eventually_le_const hc,
    hη.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    hHx.norm.eventually_le_const (lt_add_one ‖H xs‖)] with k h1 h2 h3 h4 h5
  -- `‖f' (x k)‖ ≤ 2 (‖H x⋆‖ + 1) ‖p k‖`
  have h6 : ‖H (x k) (p k)‖ ≤ (‖H xs‖ + 1) * ‖p k‖ := (H (x k)).le_of_opNorm_le h5 _
  have h7 : ‖f' (x k)‖ ≤ ‖H (x k) (p k) + f' (x k)‖ + ‖H (x k) (p k)‖ := by
    simpa using norm_sub_le (H (x k) (p k) + f' (x k)) (H (x k) (p k))
  have h8 : ηk k * ‖f' (x k)‖ ≤ 1 / 2 * ‖f' (x k)‖ := by gcongr
  have h9 : ‖f' (x k)‖ ≤ 2 * (‖H xs‖ + 1) * ‖p k‖ := by linarith
  have h10 : ‖(H (x k) - H xs) (p k)‖ ≤ ‖H (x k) - H xs‖ * ‖p k‖ := (H (x k) - H xs).le_opNorm _
  have e : f' (x k) + H xs (p k) = (H (x k) (p k) + f' (x k)) - (H (x k) - H xs) (p k) := by
    rw [sub_apply]; abel
  calc ‖f' (x k) + H xs (p k)‖ ≤ ηk k * ‖f' (x k)‖ + ‖H (x k) - H xs‖ * ‖p k‖ := by
        rw [e]; exact (norm_sub_le _ _).trans (add_le_add h1 h10)
    _ ≤ ηk k * (2 * (‖H xs‖ + 1) * ‖p k‖) + ‖H (x k) - H xs‖ * ‖p k‖ := by gcongr
    _ = (ηk k * (2 * (‖H xs‖ + 1)) + ‖H (x k) - H xs‖) * ‖p k‖ := by ring
    _ ≤ c * ‖p k‖ := by gcongr

/-- **Local superlinear convergence of the line search Newton–CG method** [NW, Section 7.1][NW]: if
the unit step is taken for all large `k`, the run converges to `x⋆` with `f' x⋆ = 0` and `H x⋆`
coercive, and the tolerances satisfy `ε k ≤ ηk k ‖f' (x k)‖` with `0 ≤ ηk k → 0`, then the
convergence is Q-superlinear. The line search accepts the unit steps by
`ConvexAnalysis.eventually_strongWolfeConditions_one_of_isNewtonCGDirection`. -/
theorem convergesQSuperlinearly_of_isNewtonCGDirection [CompleteSpace E] {f' : E → E}
    {H : E → E →L[ℝ] E} {xs : E} {μ : ℝ} (hH : HasFDerivAt f' (H xs) xs)
    (hHc : ContinuousAt H xs) (hfs : f' xs = 0) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) {x p : ℕ → E} {ε ηk : ℕ → ℝ}
    (hx : ∀ᶠ k in atTop, x (k + 1) = x k + p k)
    (hp : ∀ᶠ k in atTop, IsNewtonCGDirection (H (x k)) (f' (x k)) (ε k) (p k))
    (hηk0 : ∀ᶠ k in atTop, 0 ≤ ηk k) (hε : ∀ᶠ k in atTop, ε k ≤ ηk k * ‖f' (x k)‖)
    (hlim : Tendsto x atTop (𝓝 xs)) (hη : Tendsto ηk atTop (𝓝 0)) :
    ConvergesQSuperlinearly x xs :=
  inexactNewton_gradient_convergesQSuperlinearly hH hHc hfs hμ hAμ hx
    (eventually_norm_apply_add_le_of_isNewtonCGDirection hHc hμ hAμ hp hηk0 hε hlim) hlim hη

/-- **Local quadratic convergence of the line search Newton–CG method** with unit steps for all
large `k`, if `‖H y - H x⋆‖ ≤ L ‖y - x⋆‖` near `x⋆` and `ε k ≤ C ‖f' (x k)‖²`. -/
theorem convergesQQuadratically_of_isNewtonCGDirection [CompleteSpace E] {f' : E → E}
    {H : E → E →L[ℝ] E} {xs : E} {μ ρ L C : ℝ} (hρ : 0 < ρ)
    (hH : ∀ y ∈ ball xs ρ, HasFDerivAt f' (H y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖H y - H xs‖ ≤ L * ‖y - xs‖) (hfs : f' xs = 0) (hμ : 0 < μ)
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪H xs z, z⟫_ℝ) {x p : ℕ → E} {ε : ℕ → ℝ}
    (hx : ∀ᶠ k in atTop, x (k + 1) = x k + p k)
    (hp : ∀ᶠ k in atTop, IsNewtonCGDirection (H (x k)) (f' (x k)) (ε k) (p k))
    (hε : ∀ᶠ k in atTop, ε k ≤ C * ‖f' (x k)‖ ^ 2) (hlim : Tendsto x atTop (𝓝 xs)) :
    ConvergesQQuadratically x xs :=
  inexactNewton_gradient_convergesQQuadratically hρ hH hL hfs hμ hAμ hx
    (eventually_norm_apply_add_le_of_isNewtonCGDirection (ηk := fun k ↦ max C 0 * ‖f' (x k)‖)
      (continuousAt_and_hasStrictFDerivAt_of_norm_sub_le hρ hH hL hfs).1 hμ hAμ hp
      (.of_forall fun k ↦ by positivity) (hε.mono fun k hk ↦ hk.trans (by
        rw [mul_assoc, ← sq]; gcongr; exact le_max_left _ _)) hlim)
    (.of_forall fun _ ↦ le_rfl) hlim

end LineSearchNewtonCG

end ConvexAnalysis
