/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.MeritFunctions
public import ConvexAnalysis.ConvergenceRates

/-!
# Local convergence of the method of multipliers

For `min f` subject to `c i = 0`, the method of multipliers minimizes the augmented Lagrangian
`L_A(·, λ k; μ k)` near the solution and updates `λ (k + 1) = λ k - μ k c(x k)`. At a KKT point
`(x⋆, λ⋆)` with LICQ and the second-order sufficient conditions it converges without `μ k → ∞`:
[NW, Theorem 17.6][NW] (Bertsekas) bounds the errors of the minimizer and of the updated multipliers
by `M ‖λ k - λ⋆‖ / μ k`, uniformly for `μ k ≥ μ̄`. So for large constant `μ` the multipliers
converge linearly, and for `μ k → ∞` superlinearly.

## Main definitions

* `ConvexAnalysis.augmentedLagrangianHessian Hf Hc c c' λ μ x`: the Hessian of `L_A(·, λ; μ)`.
* `ConvexAnalysis.perturbedKKTMatrix B a γ`: the KKT matrix with the block `γ I`, `γ = 1 / μ`.

## Main statements

* `ConvexAnalysis.exists_forall_isMinOn_augmentedLagrangian`: **[NW, Theorem 17.6][NW]** for a given
  `μ̄ > 0` with a positive definite Hessian of `L_A(·, λ⋆; μ̄)` at `x⋆`;
  `ConvexAnalysis.IsKKTPoint.exists_forall_isMinOn_augmentedLagrangian`: at a KKT point with LICQ
  and the second-order sufficient conditions, for some `μ̄`;
  `ConvexAnalysis.IsKKTPoint.exists_forall_isMinOn_augmentedLagrangian_of_isLocalMin`: for every
  threshold `μ₁ > μ̄`, if `x⋆` is a local minimizer of `L_A(·, λ⋆; μ̄)`.
* `ConvexAnalysis.exists_forall_methodOfMultipliers`,
  `ConvexAnalysis.IsKKTPoint.exists_forall_methodOfMultipliers`: **local convergence of the method
  of multipliers**, Q-linear for the multipliers and R-linear for the iterates with any given factor
  `q ∈ (0, 1)`, superlinear if `μ k → ∞`; from every `λ₀` if the `μ k` are large enough.
* `ConvexAnalysis.inner_augmentedLagrangianHessian_pos_of_isLocalMin`: if `x⋆` is a local minimizer
  of `L_A(·, λ⋆; μ̄)`, the Hessian is positive definite for every `μ > μ̄`.
* `ConvexAnalysis.exists_forall_norm_le_perturbedKKTMatrix`: the perturbed KKT matrices are
  uniformly invertible for `γ ∈ [0, 1 / μ̄]`.
* `ConvexAnalysis.exists_forall_exists_lt_norm_sub_augmentedLagrangian`: the bounds of Theorem 17.6
  fail for a `μ̄` such that `x⋆` is a strict local minimizer of `L_A(·, λ⋆; μ)` for all `μ ≥ μ̄`,
  but the Hessian at `μ̄` is only positive semidefinite; they fail at `μ = μ̄` and also on `μ > μ̄`.

## Implementation notes

* **The choice of `μ̄`.** NW let `μ̄` in Theorem 17.6 "be chosen as in" Theorem 17.5. That theorem
  states that `x⋆` is a strict local minimizer of `L_A(·, λ⋆; μ)` for all `μ ≥ μ̄`; its proof
  chooses `μ̄` such that the Hessian is positive definite [NW, (17.41)][NW]. With `μ̄` as in the
  proof the theorem holds. The property in the statement alone does not suffice, by the example
  above: the constants `δ, ε, M` exist neither for `μ = μ̄` nor for all `μ > μ̄` together. They
  exist for all `μ ≥ μ₁` with any fixed `μ₁ > μ̄`, and depend on `μ₁`. In Bertsekas' version,
  [Bertsekas, Proposition 2.4][Bertsekas1982], the positive definite Hessian at the threshold is an
  explicit hypothesis.
* Theorem 17.6 is quoted in NW without proof, from Bertsekas' *Nonlinear Programming* (Proposition
  4.2.3, not consulted). The proof here follows the idea of Bertsekas' proof of
  [Bertsekas, Proposition 2.4][Bertsekas1982] (pp. 108–110): with `λ⁺ = λ - μ c(x)`, a stationary
  point `x` of `L_A(·, λ; μ)` solves `∇f x = ∑ i, λ⁺ i ∇c i x`, `c(x) + (1 / μ) λ⁺ = (1 / μ) λ`, a
  system whose Jacobian at `(x⋆, λ⋆)` is the perturbed KKT matrix with `γ = 1 / μ`, and this matrix
  is invertible for all `γ` in the compact interval `[0, 1 / μ̄]`. Bertsekas then applies an
  implicit function theorem near a compact set and integrates the derivative of the solution, which
  also shows that `x` depends continuously differentiably on `(λ, μ)`; this is not proved here. Here
  the inverses are uniformly bounded by compactness, and strict differentiability makes the system
  uniformly well-conditioned in a neighborhood that does not depend on `μ`. This gives uniqueness of
  the stationary point and both error bounds. Existence is by minimization over the closed ball; the
  minimizer is interior by comparison with a point `y₀` with `c(y₀) = (λ - λ⋆) / μ` (metric
  regularity), for which the terms with the factor `μ` cancel, and the quadratic growth of
  `L_A(·, λ⋆; μ̄)`.
* NW's claim (a) is about the minimizer over the ball `‖x - x⋆‖ ≤ ε`. Here it is shown in addition
  that the minimizer lies in the open ball and is the only stationary point there; so a method for
  unconstrained minimization that stops at a stationary point in the ball finds it.
* As in `ConvexAnalysis.IsKKTPoint.exists_forall_add_sq_le_augmentedLagrangian`, NW's assumption
  that `x⋆` is a local solution is redundant. The second derivatives need to exist near `x⋆` and to
  be continuous at `x⋆`.
* In the convergence theorems `x k` is an exact minimizer of `L_A(·, λ k; μ k)` over the closed
  ball; [NW, Framework 17.3][NW] allows approximate minimizers, which are not treated. The
  inequality constraints of [NW, Section 17.4][NW] are not treated either.

Mathlib search (December 2026): neither Mathlib nor its pull requests have an augmented Lagrangian
or a method of multipliers (searched for both), and optlib has no
local theory of it. ReasBook (version branches, searched on 2026-12-26) has the global convergence
of an augmented Lagrangian method in its formalization of [Sun–Yuan][SunYuan2006] (Theorems 10.4.2
and 10.4.3) and the convex methods of [Beck, Chapter 15][Beck], but no local theory either.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 17.3
  ((17.36)–(17.46), Theorems 17.5, 17.6).
* [D. P. Bertsekas, *Nonlinear Programming*][Bertsekas1999], 2nd ed., Athena Scientific, 1999,
  Proposition 4.2.3; the source of Theorem 17.6 according to NW, not consulted.
* [D. P. Bertsekas, *Constrained Optimization and Lagrange Multiplier Methods*][Bertsekas1982],
  Academic Press, 1982, Proposition 2.4.

## Tags

augmented Lagrangian, method of multipliers, local convergence, linear convergence, superlinear
convergence, second-order sufficient conditions, KKT point
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### The Hessian of the augmented Lagrangian -/

section Hessian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {Hf : H → H →L[ℝ] H}
  {Hc : ι → H → H →L[ℝ] H} {lam : ι → ℝ} {μ : ℝ} {x : H}

/-- The **Hessian of the augmented Lagrangian**
`∇²ₓₓL_A(x, λ; μ) = ∇²ₓₓL(x, λ - μ c(x)) + μ ∑ i, ∇c i x ∇c i xᵀ`, for Hessians `Hf`, `Hc i` and
constraint gradients `c' i` (`ConvexAnalysis.hasFDerivAt_gradient_augmentedLagrangian`). -/
noncomputable def augmentedLagrangianHessian (Hf : H → H →L[ℝ] H) (Hc : ι → H → H →L[ℝ] H)
    (c : ι → H → ℝ) (c' : ι → H → H) (lam : ι → ℝ) (μ : ℝ) (x : H) : H →L[ℝ] H :=
  Hf x - ∑ i, multiplierUpdate c lam μ x i • Hc i x +
    μ • ∑ i, (innerSL ℝ (c' i x)).smulRight (c' i x)

/-- The quadratic form of the Hessian of the augmented Lagrangian:
`⟪∇²ₓₓL_A w, w⟫ = ⟪∇²ₓₓL(x, λ - μ c(x)) w, w⟫ + μ ∑ i, ⟪∇c i x, w⟫²`. -/
theorem inner_augmentedLagrangianHessian (w : H) :
    ⟪augmentedLagrangianHessian Hf Hc c c' lam μ x w, w⟫_ℝ =
      ⟪(Hf x - ∑ i, multiplierUpdate c lam μ x i • Hc i x) w, w⟫_ℝ +
        μ * ∑ i, ⟪c' i x, w⟫_ℝ ^ 2 := by
  simp only [augmentedLagrangianHessian, add_apply, smul_apply, sum_apply, inner_add_left,
    real_inner_smul_left, sum_inner, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sq]

/-- The gradient of the augmented Lagrangian [NW, (17.37)][NW] for given gradients `f'`, `c' i`. -/
theorem hasGradientAt_augmentedLagrangian_of_hasGradientAt [CompleteSpace H]
    (hf : HasGradientAt f (f' x) x) (hc : ∀ i, HasGradientAt (c i) (c' i x) x) :
    HasGradientAt (augmentedLagrangian f c lam μ)
      (f' x - ∑ i, multiplierUpdate c lam μ x i • c' i x) x := by
  have h := hasGradientAt_augmentedLagrangian (lam := lam) (μ := μ) hf.differentiableAt
    fun i ↦ (hc i).differentiableAt
  simpa only [hf.gradient, fun i ↦ (hc i).gradient] using h

/-- The gradient of the augmented Lagrangian has the derivative
`ConvexAnalysis.augmentedLagrangianHessian`. -/
theorem hasFDerivAt_gradient_augmentedLagrangian [CompleteSpace H] (hf : HasFDerivAt f' (Hf x) x)
    (hc : ∀ i, HasGradientAt (c i) (c' i x) x) (hc' : ∀ i, HasFDerivAt (c' i) (Hc i x) x) :
    HasFDerivAt (fun y ↦ f' y - ∑ i, multiplierUpdate c lam μ y i • c' i y)
      (augmentedLagrangianHessian Hf Hc c c' lam μ x) x := by
  have h1 : ∀ i, HasFDerivAt (fun y ↦ multiplierUpdate c lam μ y i)
      (-(μ • innerSL ℝ (c' i x))) x := fun i ↦ by
    exact ((hasGradientAt_iff_hasFDerivAt_innerSL.1 (hc i)).const_mul μ).const_sub (lam i)
  convert hf.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (h1 i).smul (hc' i)) using 1
  ext v
  simp only [augmentedLagrangianHessian, add_apply, sub_apply, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, neg_apply, Finset.sum_add_distrib,
    neg_smul, Finset.sum_neg_distrib, Finset.smul_sum, smul_eq_mul, smul_smul]
  abel

/-- **The Hessian of the augmented Lagrangian** as the derivative of its gradient at `x`, for `f`,
`c i` differentiable near `x` with gradients differentiable at `x`. -/
theorem hasFDerivAt_gradient_augmentedLagrangian_of_eventually [CompleteSpace H]
    (hfg : ∀ᶠ y in 𝓝 x, HasGradientAt f (f' y) y) (hf : HasFDerivAt f' (Hf x) x)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 x, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i x) x) :
    HasFDerivAt (gradient (augmentedLagrangian f c lam μ))
      (augmentedLagrangianHessian Hf Hc c c' lam μ x) x := by
  refine (hasFDerivAt_gradient_augmentedLagrangian hf (fun i ↦ (hcg i).self_of_nhds)
    hc').congr_of_eventuallyEq ?_
  filter_upwards [hfg, eventually_all.2 hcg] with y h1 h2
  exact (hasGradientAt_augmentedLagrangian_of_hasGradientAt h1 h2).gradient

/-- **The second derivative of the augmented Lagrangian** is the quadratic form of
`ConvexAnalysis.augmentedLagrangianHessian`. -/
theorem hasFDerivAt_fderiv_augmentedLagrangian [CompleteSpace H]
    (hfg : ∀ᶠ y in 𝓝 x, HasGradientAt f (f' y) y) (hf : HasFDerivAt f' (Hf x) x)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 x, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i x) x) :
    HasFDerivAt (fderiv ℝ (augmentedLagrangian f c lam μ))
      ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp (augmentedLagrangianHessian Hf Hc c c' lam μ x)) x := by
  refine ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).hasFDerivAt.comp x
    (hasFDerivAt_gradient_augmentedLagrangian_of_eventually hfg hf hcg
      hc')).congr_of_eventuallyEq ?_
  filter_upwards [hfg, eventually_all.2 hcg] with y h1 h2
  have h3 := hasGradientAt_augmentedLagrangian_of_hasGradientAt (lam := lam) (μ := μ) h1 h2
  rw [Function.comp_apply, h3.gradient]
  exact (hasGradientAt_iff_hasFDerivAt_innerSL.1 h3).fderiv

/-- **Every larger threshold works**: let `c x = 0`, let the Hessian of the Lagrangian be positive
definite on the null space of the constraint gradients, and let `x` be a local minimizer of
`L_A(·, λ; μ̄)`, for example a strict one as in the conclusion of [NW, Theorem 17.5][NW]. Then
`∇²ₓₓL_A(x, λ; μ)` is positive definite for every `μ > μ̄`. At `μ = μ̄` it is only positive
semidefinite in general (`ConvexAnalysis.exists_forall_exists_lt_norm_sub_augmentedLagrangian`). -/
theorem inner_augmentedLagrangianHessian_pos_of_isLocalMin [CompleteSpace H] {μbar : ℝ}
    (hc0 : ∀ i, c i x = 0)
    (hpos : ∀ w, (∀ i, ⟪c' i x, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪(Hf x - ∑ i, lam i • Hc i x) w, w⟫_ℝ)
    (hfg : ∀ᶠ y in 𝓝 x, HasGradientAt f (f' y) y) (hf : HasFDerivAt f' (Hf x) x)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 x, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i x) x)
    (hmin : IsLocalMin (augmentedLagrangian f c lam μbar) x) (hμ : μbar < μ) :
    ∀ w ≠ 0, 0 < ⟪augmentedLagrangianHessian Hf Hc c c' lam μ x w, w⟫_ℝ := fun w hw ↦ by
  have hd := hasFDerivAt_fderiv_augmentedLagrangian (lam := lam) (μ := μbar) hfg hf hcg hc'
  have h1 := IsLocalMin.fderiv_fderiv_nonneg hmin (by
    filter_upwards [hfg, eventually_all.2 hcg] with y h1 h2
    exact (hasGradientAt_augmentedLagrangian_of_hasGradientAt h1 h2).differentiableAt)
    hd.differentiableAt w
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_augmentedLagrangianHessian] at h1
  rw [inner_augmentedLagrangianHessian]
  simp only [multiplierUpdate, hc0, mul_zero, sub_zero] at h1 ⊢
  by_cases h : ∀ i, ⟪c' i x, w⟫_ℝ = 0
  · simpa [h] using hpos w h hw
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have h2 : 0 < ∑ i, ⟪c' i x, w⟫_ℝ ^ 2 := Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, by positivity⟩
    nlinarith

/-- **The second part of [NW, (17.41)][NW]**: if the Hessian of the Lagrangian is positive definite
on the null space of the constraint gradients at a point `x` with `c x = 0`, there is `μ̄ > 0` such
that `∇²ₓₓL_A(x, λ; μ)` is positive definite for all `μ ≥ μ̄`. -/
theorem exists_forall_inner_augmentedLagrangianHessian_pos [ProperSpace H]
    (hc0 : ∀ i, c i x = 0)
    (hpos : ∀ w, (∀ i, ⟪c' i x, w⟫_ℝ = 0) → w ≠ 0 →
      0 < ⟪(Hf x - ∑ i, lam i • Hc i x) w, w⟫_ℝ) :
    ∃ μbar > 0, ∀ μ ≥ μbar, ∀ w ≠ 0,
      0 < ⟪augmentedLagrangianHessian Hf Hc c c' lam μ x w, w⟫_ℝ := by
  obtain ⟨μ₀, σ, hσ, h⟩ := exists_forall_mul_sq_le_add_mul_sum_sq
    ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp (Hf x - ∑ i, lam i • Hc i x)) (fun i ↦ c' i x)
    fun w hw ha ↦ hpos w ha hw
  refine ⟨max μ₀ 1, lt_max_of_lt_right one_pos, fun μ hμ w hw ↦ ?_⟩
  have h1 := h w
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply] at h1
  have h2 : μ₀ * ∑ i, ⟪c' i x, w⟫_ℝ ^ 2 ≤ μ * ∑ i, ⟪c' i x, w⟫_ℝ ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hμ)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have h3 : 0 < σ * ‖w‖ ^ 2 := by positivity
  rw [inner_augmentedLagrangianHessian]
  simp only [multiplierUpdate, hc0, mul_zero, sub_zero]
  linarith

end Hessian

/-! ### The perturbed KKT system -/

section PerturbedKKT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {B : H →L[ℝ] H} {a : ι → H} {μbar γ : ℝ}

/-- The matrix `[[B, -Aᵀ], [A, γ I]]` of the KKT system perturbed by `γ = 1 / μ`: the Jacobian of
the optimality conditions of the augmented Lagrangian in the variables `(x, λ⁺)`. For `γ = 0` it is
the KKT matrix. -/
noncomputable def perturbedKKTMatrix (B : H →L[ℝ] H) (a : ι → H) (γ : ℝ) :
    (H × (ι → ℝ)) →L[ℝ] (H × (ι → ℝ)) :=
  kktMatrix B a + γ • (ContinuousLinearMap.inr ℝ H (ι → ℝ)).comp (.snd ℝ H (ι → ℝ))

/-- `[[B, -Aᵀ], [A, γ I]] (p, q) = (B p - ∑ i, q i • a i, (⟪a i, p⟫ + γ q i)ᵢ)`. -/
theorem perturbedKKTMatrix_apply (z : H × (ι → ℝ)) :
    perturbedKKTMatrix B a γ z = kktMatrix B a z + (0, γ • z.2) := by
  simp [perturbedKKTMatrix]

/-- **The perturbed KKT matrix is injective for all `γ ∈ [0, 1 / μ̄]`** if the `a i` are linearly
independent and `B + μ̄ ∑ i, a i a iᵀ` is positive definite. -/
theorem perturbedKKTMatrix_injective (ha : LinearIndependent ℝ a) (hμ : 0 < μbar)
    (hpos : ∀ w ≠ 0, 0 < ⟪B w, w⟫_ℝ + μbar * ∑ i, ⟪a i, w⟫_ℝ ^ 2) (hγ : γ ∈ Icc 0 μbar⁻¹) :
    Function.Injective (perturbedKKTMatrix B a γ) := by
  refine (injective_iff_map_eq_zero (perturbedKKTMatrix B a γ)).2 fun z hz ↦ ?_
  rw [perturbedKKTMatrix_apply, kktMatrix_apply, Prod.mk_add_mk, Prod.mk_eq_zero, add_zero] at hz
  obtain ⟨h1, h2⟩ := hz
  have h3 : ∀ i, ⟪a i, z.1⟫_ℝ = -(γ * z.2 i) := fun i ↦ by
    have := congrFun h2 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith
  have h4 : ⟪B z.1, z.1⟫_ℝ = -(γ * ∑ i, z.2 i ^ 2) := by
    rw [sub_eq_zero.1 h1, sum_inner, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, h3 i]
    ring
  have h5 : ∑ i, ⟪a i, z.1⟫_ℝ ^ 2 = γ ^ 2 * ∑ i, z.2 i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h3 i]
    ring
  have hz1 : z.1 = 0 := by
    by_contra hne
    have h6 := hpos z.1 hne
    rw [h4, h5] at h6
    have h7 : μbar * γ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hγ.2 hμ.le
      rwa [mul_inv_cancel₀ hμ.ne'] at this
    have h8 : 0 ≤ γ * ∑ i, z.2 i ^ 2 :=
      mul_nonneg hγ.1 (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right h7 h8]
  rw [hz1, map_zero, zero_sub, neg_eq_zero] at h1
  exact Prod.ext hz1 (funext (Fintype.linearIndependent_iff.1 ha z.2 h1))

/-- **The perturbed KKT matrices are uniformly invertible on `[0, 1 / μ̄]`**: under the hypotheses
of `ConvexAnalysis.perturbedKKTMatrix_injective`, in finite dimension,
`‖z‖ ≤ C ‖[[B, -Aᵀ], [A, γ I]] z‖` with one constant for all `γ ∈ [0, 1 / μ̄]`. -/
theorem exists_forall_norm_le_perturbedKKTMatrix [ProperSpace H] (ha : LinearIndependent ℝ a)
    (hμ : 0 < μbar) (hpos : ∀ w ≠ 0, 0 < ⟪B w, w⟫_ℝ + μbar * ∑ i, ⟪a i, w⟫_ℝ ^ 2) :
    ∃ C, 0 ≤ C ∧ ∀ γ ∈ Icc 0 μbar⁻¹, ∀ z, ‖z‖ ≤ C * ‖perturbedKKTMatrix B a γ z‖ := by
  have : FiniteDimensional ℝ H := .of_locallyCompactSpace ℝ
  have hcont : Continuous fun γ : ℝ ↦ perturbedKKTMatrix B a γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine isCompact_Icc.induction_on
    (p := fun S ↦ ∃ C, 0 ≤ C ∧ ∀ γ ∈ S, ∀ z, ‖z‖ ≤ C * ‖perturbedKKTMatrix B a γ z‖)
    ⟨0, le_rfl, by simp⟩ ?_ ?_ fun γ hγ ↦ ?_
  · rintro S T hST ⟨C, hC0, hC⟩
    exact ⟨C, hC0, fun γ hγ ↦ hC γ (hST hγ)⟩
  · rintro S T ⟨C, hC0, hC⟩ ⟨D, hD0, hD⟩
    refine ⟨max C D, hC0.trans (le_max_left _ _), fun γ hγ z ↦ ?_⟩
    rcases hγ with h | h
    · exact (hC γ h z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hD γ h z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · have hinv : (perturbedKKTMatrix B a γ).IsInvertible :=
      ⟨(LinearEquiv.ofInjectiveEndo (perturbedKKTMatrix B a γ : _ →ₗ[ℝ] _)
        (perturbedKKTMatrix_injective ha hμ hpos hγ)).toContinuousLinearEquiv, rfl⟩
    obtain ⟨C, hC⟩ := exists_eventually_norm_le_of_tendsto hinv (hcont.tendsto γ)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hC, |C|, abs_nonneg C, fun γ' hγ' z ↦ ?_⟩
    exact (hγ' z).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))

end PerturbedKKT

/-! ### Theorem 17.6 -/

section Bertsekas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H] {ι : Type*}
  [Fintype ι] {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {Hf : H → H →L[ℝ] H}
  {Hc : ι → H → H →L[ℝ] H} {xs : H} {lams : ι → ℝ} {μbar : ℝ}

/-- Completing the square: for `λ = λ⋆ + μ t`,
`L_A(y, λ; μ) = L(y, λ⋆) + (μ / 2) ∑ i, (c i y - t i)² - (μ / 2) ∑ i, t i²`. -/
private theorem augmentedLagrangian_eq_completeSquare {H : Type*} {f : H → ℝ} {c : ι → H → ℝ}
    (t : ι → ℝ) (μ : ℝ) (y : H) :
    augmentedLagrangian f c (fun i ↦ lams i + μ * t i) μ y =
      nlpLagrangian f c lams y + μ / 2 * ∑ i, (c i y - t i) ^ 2 - μ / 2 * ∑ i, t i ^ 2 := by
  simp only [augmentedLagrangian, nlpLagrangian, Finset.mul_sum, add_mul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Quadratic growth of `L_A(·, λ⋆; μ̄)` at `x⋆` if its Hessian there is positive definite. -/
private theorem exists_eventually_growth
    (hstat : f' xs = ∑ i, lams i • c' i xs) (hfeas : ∀ i, c i xs = 0)
    (hpos : ∀ w ≠ 0, 0 < ⟪augmentedLagrangianHessian Hf Hc c c' lams μbar xs w, w⟫_ℝ)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hf : HasFDerivAt f' (Hf xs) xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i xs) xs) :
    ∃ σ > 0, ∀ᶠ y in 𝓝 xs, augmentedLagrangian f c lams μbar xs + σ * ‖y - xs‖ ^ 2 ≤
      augmentedLagrangian f c lams μbar y := by
  have hd := hasFDerivAt_fderiv_augmentedLagrangian (lam := lams) (μ := μbar) hfg hf hcg hc'
  have hLG : ∀ᶠ y in 𝓝 xs, HasGradientAt (augmentedLagrangian f c lams μbar)
      (f' y - ∑ i, multiplierUpdate c lams μbar y i • c' i y) y := by
    filter_upwards [hfg, eventually_all.2 hcg] with y h1 h2
    exact hasGradientAt_augmentedLagrangian_of_hasGradientAt h1 h2
  obtain ⟨μ₀, σ, hσ, h⟩ := exists_forall_add_sq_le_add_sum_sq (κ := PEmpty.{1})
    (L := augmentedLagrangian f c lams μbar) (x := xs)
    (g := fun i ↦ i.elim) (hLG.mono fun y hy ↦ hy.differentiableAt) hd.differentiableAt
    (by
      rw [(hasGradientAt_iff_hasFDerivAt_innerSL.1 hLG.self_of_nhds).fderiv]
      simp [multiplierUpdate, hfeas, hstat]) (fun i ↦ i.elim) (fun i ↦ i.elim)
    fun w hw _ ↦ by
      rw [hd.fderiv]
      simpa using hpos w hw
  exact ⟨σ, hσ, (h μ₀ le_rfl).mono fun y hy ↦ by simpa using hy⟩

/-- The perturbed KKT system is uniformly well-conditioned near `(x⋆, λ⋆)`: for
`G_γ (x, ν) = F(x, ν) + (0, γ ν)` with the KKT map `F`, `‖z₁ - z₂‖ ≤ 2 C ‖G_γ z₁ - G_γ z₂‖` for all
`z₁`, `z₂` near `(x⋆, λ⋆)` and all `γ ∈ [0, 1 / μ̄]`. -/
private theorem exists_eventually_norm_sub_le_kktMap_add
    (hLI : LinearIndependent ℝ fun i ↦ c' i xs) (hμbar : 0 < μbar)
    (hposL : ∀ w ≠ 0, 0 < ⟪(Hf xs - ∑ i, lams i • Hc i xs) w, w⟫_ℝ +
      μbar * ∑ i, ⟪c' i xs, w⟫_ℝ ^ 2)
    (hf : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (Hf y) y)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, ∀ᶠ y in 𝓝 xs, HasFDerivAt (c' i) (Hc i y) y)
    (hLc : ContinuousAt (fun z : H × (ι → ℝ) ↦ Hf z.1 - ∑ i, z.2 i • Hc i z.1) (xs, lams)) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ q : (H × (ι → ℝ)) × (H × (ι → ℝ)) in 𝓝 ((xs, lams), (xs, lams)),
      ∀ γ ∈ Icc 0 μbar⁻¹, ‖q.1 - q.2‖ ≤
        2 * C *
          ‖(kktMap f' c c' q.1 + (0, γ • q.1.2)) - (kktMap f' c c' q.2 + (0, γ • q.2.2))‖ := by
  set HL : H →L[ℝ] H := Hf xs - ∑ i, lams i • Hc i xs
  have hfst : Tendsto (fun z : H × (ι → ℝ) ↦ z.1) (𝓝 (xs, lams)) (𝓝 xs) :=
    continuousAt_fst.tendsto
  obtain ⟨C, hC0, hC⟩ := exists_forall_norm_le_perturbedKKTMatrix hLI hμbar hposL
  have hJ : ContinuousAt (kktJacobian Hf Hc c') (xs, lams) :=
    tendsto_kktMatrix (B := fun z : H × (ι → ℝ) ↦ Hf z.1 - ∑ i, z.2 i • Hc i z.1)
      (a := fun z i ↦ c' i z.1) hLc.tendsto
      fun i ↦ ((hc' i).self_of_nhds.continuousAt.fst' (y := lams)).tendsto
  have hJ0 : kktJacobian Hf Hc c' (xs, lams) = kktMatrix HL fun i ↦ c' i xs := rfl
  have hstrict : HasStrictFDerivAt (kktMap f' c c') (kktMatrix HL fun i ↦ c' i xs) (xs, lams) := by
    rw [← hJ0]
    refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt ?_ hJ
    filter_upwards [hfst.eventually hf, hfst.eventually (eventually_all.2 hcg),
      hfst.eventually (eventually_all.2 hc')] with z h1 h2 h3
    exact hasFDerivAt_kktMap h1 h2 h3
  refine ⟨C, hC0, ?_⟩
  have hη : (0 : ℝ) < 1 / (2 * (C + 1)) := by positivity
  filter_upwards [hstrict.isLittleO.def hη] with q hq γ hγ
  have h1 := hC γ hγ (q.1 - q.2)
  have h2 : perturbedKKTMatrix HL (fun i ↦ c' i xs) γ (q.1 - q.2) =
      ((kktMap f' c c' q.1 + (0, γ • q.1.2)) - (kktMap f' c c' q.2 + (0, γ • q.2.2))) -
        (kktMap f' c c' q.1 - kktMap f' c c' q.2 -
          kktMatrix HL (fun i ↦ c' i xs) (q.1 - q.2)) := by
    have h3 : ((0 : H), γ • (q.1 - q.2).2) = (0, γ • q.1.2) - (0, γ • q.2.2) := by
      rw [Prod.snd_sub, Prod.mk_sub_mk, sub_zero, smul_sub]
    rw [perturbedKKTMatrix_apply, h3]
    abel
  rw [h2] at h1
  have h4 := h1.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC0)
  have h5 : C * (1 / (2 * (C + 1)) * ‖q.1 - q.2‖) ≤ 1 / 2 * ‖q.1 - q.2‖ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h6 := mul_le_mul_of_nonneg_left hq hC0
  linarith

/-- Positive definiteness of `∇²ₓₓL(x, ν) + μ̄ ∑ i, ∇c i x ∇c i xᵀ` persists near `(x⋆, λ⋆)`. -/
private theorem eventually_forall_inner_add_pos
    (hposL : ∀ w ≠ 0, 0 < ⟪(Hf xs - ∑ i, lams i • Hc i xs) w, w⟫_ℝ +
      μbar * ∑ i, ⟪c' i xs, w⟫_ℝ ^ 2) (hc' : ∀ i, ContinuousAt (c' i) xs)
    (hLc : ContinuousAt (fun z : H × (ι → ℝ) ↦ Hf z.1 - ∑ i, z.2 i • Hc i z.1) (xs, lams)) :
    ∀ᶠ z : H × (ι → ℝ) in 𝓝 (xs, lams), ∀ w ≠ 0,
      0 < ⟪(Hf z.1 - ∑ i, z.2 i • Hc i z.1) w, w⟫_ℝ + μbar * ∑ i, ⟪c' i z.1, w⟫_ℝ ^ 2 := by
  have hform : ∀ (z : H × (ι → ℝ)) (w : H), ⟪(Hf z.1 - ∑ i, z.2 i • Hc i z.1 +
      μbar • ∑ i, (innerSL ℝ (c' i z.1)).smulRight (c' i z.1)) w, w⟫_ℝ =
      ⟪(Hf z.1 - ∑ i, z.2 i • Hc i z.1) w, w⟫_ℝ + μbar * ∑ i, ⟪c' i z.1, w⟫_ℝ ^ 2 := by
    intro z w
    simp only [add_apply, smul_apply, sum_apply, inner_add_left, real_inner_smul_left, sum_inner,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sq]
  have hTc : ContinuousAt (fun z : H × (ι → ℝ) ↦ Hf z.1 - ∑ i, z.2 i • Hc i z.1 +
      μbar • ∑ i, (innerSL ℝ (c' i z.1)).smulRight (c' i z.1)) (xs, lams) := by
    refine hLc.fun_add (ContinuousAt.const_smul (tendsto_finsetSum Finset.univ fun i _ ↦ ?_) μbar)
    have h1 : ContinuousAt (fun z : H × (ι → ℝ) ↦ c' i z.1) (xs, lams) :=
      (hc' i).fst'
    exact isBoundedBilinearMap_smulRight.continuous.continuousAt.comp
      (((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).continuous.continuousAt.comp h1).prodMk h1)
  have h := eventually_forall_inner_pos (ι := PEmpty.{1}) (a := fun _ i ↦ i.elim) hTc
    (fun i ↦ i.elim) fun w _ hw ↦ by rw [hform]; exact hposL w hw
  exact h.mono fun z hz w hw ↦ by rw [← hform]; exact hz w (fun i ↦ i.elim) hw

/-- **Minimizers over the ball are interior**, uniformly in `μ ≥ μ̄`: if `L_A(·, λ⋆; μ̄)` grows
quadratically on the closed ball of radius `ε`, then for small `t` and all `μ ≥ μ̄` the minimizers
of `L_A(·, λ⋆ + μ t; μ)` over the ball lie in its interior. The comparison point `y₀` solves
`c y₀ = t`, so that the terms with `μ` cancel. -/
private theorem exists_forall_mem_ball_of_isMinOn (hfeas : ∀ i, c i xs = 0)
    (hLI : LinearIndependent ℝ fun i ↦ c' i xs) (hμbar : 0 < μbar) {σ ε : ℝ} (hσ : 0 < σ)
    (hε : 0 < ε) (hfc : ContinuousAt f xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, ContinuousAt (c' i) xs)
    (hgrow : ∀ y ∈ closedBall xs ε, augmentedLagrangian f c lams μbar xs + σ * ‖y - xs‖ ^ 2 ≤
      augmentedLagrangian f c lams μbar y ∧ ∀ i, |c i y| ≤ 1) :
    ∃ δ > 0, ∀ t : ι → ℝ, ‖t‖ < δ → ∀ μ ≥ μbar, ∀ y ∈ closedBall xs ε,
      IsMinOn (augmentedLagrangian f c (fun i ↦ lams i + μ * t i) μ) (closedBall xs ε) y →
        y ∈ ball xs ε := by
  have hcG : HasStrictFDerivAt (fun y i ↦ c i y)
      (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (c' i xs)) xs := by
    refine hasStrictFDerivAt_pi.2 fun i ↦ ?_
    have h1 : ∀ᶠ y in 𝓝 xs, HasFDerivAt (c i) (innerSL ℝ (c' i y)) y :=
      (hcg i).mono fun y hy ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1 hy
    exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt h1
      ((innerSL ℝ).continuous.continuousAt.comp (hc' i))
  obtain ⟨K, hK0, hK⟩ := HasStrictFDerivAt.exists_eventually_norm_sub_le hcG
    (LinearMap.range_eq_top.2 fun t ↦ by
      obtain ⟨y, hy⟩ := exists_inner_eq_of_linearIndependent hLI t
      exact ⟨y, funext fun i ↦ by simp [hy]⟩)
  have hcxs : (fun i ↦ c i xs) = 0 := funext hfeas
  rw [hcxs] at hK
  have hLcont : ContinuousAt (nlpLagrangian f c lams) xs :=
    hfc.sub (tendsto_finsetSum Finset.univ fun i _ ↦
      (hcg i).self_of_nhds.differentiableAt.continuousAt.const_mul (lams i))
  obtain ⟨d₁, hd₁, hd₁L⟩ := Metric.eventually_nhds_iff.1 (hLcont.eventually
    (gt_mem_nhds (show nlpLagrangian f c lams xs < nlpLagrangian f c lams xs + σ * ε ^ 2 / 2 by
      linarith [show 0 < σ * ε ^ 2 by positivity])))
  have hKt : ∀ᶠ t : ι → ℝ in 𝓝 0, (∃ p, (fun i ↦ c i p) = t ∧ ‖p - xs‖ ≤ K * ‖t‖) ∧
      K * ‖t‖ < min ε d₁ ∧ μbar * (Fintype.card ι * ‖t‖) < σ * ε ^ 2 / 2 := by
    have h1 : Tendsto (fun t : ι → ℝ ↦ (xs, t)) (𝓝 0) (𝓝 (xs, 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have h2 : ∀ k : ℝ, Tendsto (fun t : ι → ℝ ↦ k * ‖t‖) (𝓝 0) (𝓝 0) := fun k ↦ by
      simpa using (continuous_norm.tendsto (0 : ι → ℝ)).const_mul k
    have h3 := h2 (μbar * Fintype.card ι)
    simp only [mul_assoc] at h3
    filter_upwards [h1.eventually hK, (h2 K).eventually (gt_mem_nhds (lt_min hε hd₁)),
      h3.eventually (gt_mem_nhds (show 0 < σ * ε ^ 2 / 2 by positivity))] with t ht1 ht2 ht3
    refine ⟨?_, ht2, ht3⟩
    obtain ⟨p, hp1, hp2⟩ := ht1
    exact ⟨p, hp1, by simpa [hcxs] using hp2⟩
  obtain ⟨δ', hδ', hδt⟩ := Metric.eventually_nhds_iff.1 hKt
  refine ⟨δ', hδ', fun t ht μ hμ y hy hmin ↦ ?_⟩
  obtain ⟨⟨y₀, hy₀c, hy₀⟩, htK, htc⟩ := hδt (by rwa [dist_zero_right])
  have hy₀ε : y₀ ∈ ball xs ε := mem_ball_iff_norm.2 (hy₀.trans_lt (htK.trans_le (min_le_left _ _)))
  by_contra hyb
  have hyε : ‖y - xs‖ = ε := le_antisymm (mem_closedBall_iff_norm.1 hy)
    (not_lt.1 fun h ↦ hyb (mem_ball_iff_norm.2 h))
  have h1 := isMinOn_iff.1 hmin y₀ (ball_subset_closedBall hy₀ε)
  rw [augmentedLagrangian_eq_completeSquare, augmentedLagrangian_eq_completeSquare] at h1
  have h2 : ∑ i, (c i y₀ - t i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [congrFun hy₀c i, sub_self, sq, zero_mul]
  have h3 := hd₁L (y := y₀) (by
    rw [dist_eq_norm]; exact hy₀.trans_lt (htK.trans_le (min_le_right _ _)))
  obtain ⟨h4, h5⟩ := hgrow y hy
  have h6 : nlpLagrangian f c lams xs = augmentedLagrangian f c lams μbar xs := by
    simp [augmentedLagrangian, hfeas]
  have h7 : augmentedLagrangian f c lams μbar y =
      nlpLagrangian f c lams y + μbar / 2 * ∑ i, c i y ^ 2 := rfl
  have h8 : ∑ i, c i y ^ 2 - 2 * (Fintype.card ι * ‖t‖) ≤ ∑ i, (c i y - t i) ^ 2 := by
    have h9 : ∑ i, c i y * t i ≤ Fintype.card ι * ‖t‖ := by
      calc ∑ i, c i y * t i ≤ ∑ _i : ι, ‖t‖ := Finset.sum_le_sum fun i _ ↦ by
            calc c i y * t i ≤ |c i y| * |t i| := by rw [← abs_mul]; exact le_abs_self _
              _ ≤ 1 * ‖t‖ := mul_le_mul (h5 i) (norm_le_pi_norm t i) (abs_nonneg _) zero_le_one
              _ = ‖t‖ := one_mul _
        _ = _ := by simp
    have h10 : ∑ i, (c i y - t i) ^ 2 =
        ∑ i, c i y ^ 2 - 2 * ∑ i, c i y * t i + ∑ i, t i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h11 : 0 ≤ ∑ i, t i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith
  have h12 : μbar / 2 * ∑ i, (c i y - t i) ^ 2 ≤ μ / 2 * ∑ i, (c i y - t i) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have h13 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ μbar / 2)
  rw [h2, mul_zero] at h1
  rw [hyε, h7] at h4
  linarith

/-- **Local existence, uniqueness and error bounds for the minimizers of the augmented Lagrangian**
([NW, Theorem 17.6][NW], after Bertsekas): let `x⋆` be feasible for `c i = 0` with
`f' x⋆ = ∑ i, λ⋆ i c' i x⋆` in finite dimension, with linearly independent constraint gradients, let
`f`, `c i` be twice differentiable near `x⋆` with Hessians continuous at `x⋆`, and let `μ̄ > 0` be
such that `∇²ₓₓL_A(x⋆, λ⋆; μ̄)` is positive definite. There are `δ, ε, M > 0` such that for all
`μ ≥ μ̄` and all `λ` with `‖λ - λ⋆‖ ≤ μ δ`:
* `L_A(·, λ; μ)` has exactly one minimizer `x` on the closed ball of radius `ε` around `x⋆`; it lies
  in the open ball and is the only stationary point of `L_A(·, λ; μ)` there;
* `‖x - x⋆‖ ≤ M ‖λ - λ⋆‖ / μ` [NW, (17.45)][NW];
* `‖λ⁺ - λ⋆‖ ≤ M ‖λ - λ⋆‖ / μ` for the updated multipliers `λ⁺ = λ - μ c(x)` [NW, (17.46)][NW];
* `ConvexAnalysis.augmentedLagrangianHessian` is the derivative `∇²ₓₓL_A(x, λ; μ)` of the gradient
  at `x`, it is positive definite, and the gradients `c' i x` are linearly independent. -/
theorem exists_forall_isMinOn_augmentedLagrangian
    (hstat : f' xs = ∑ i, lams i • c' i xs) (hfeas : ∀ i, c i xs = 0)
    (hLI : LinearIndependent ℝ fun i ↦ c' i xs) (hμbar : 0 < μbar)
    (hpos : ∀ w ≠ 0, 0 < ⟪augmentedLagrangianHessian Hf Hc c c' lams μbar xs w, w⟫_ℝ)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hf : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (Hf y) y) (hHf : ContinuousAt Hf xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, ∀ᶠ y in 𝓝 xs, HasFDerivAt (c' i) (Hc i y) y)
    (hHc : ∀ i, ContinuousAt (Hc i) xs) :
    ∃ δ > 0, ∃ ε > 0, ∃ M > 0, ∀ (lam : ι → ℝ) (μ : ℝ), μbar ≤ μ → ‖lam - lams‖ ≤ μ * δ →
      ∃ x ∈ ball xs ε, IsMinOn (augmentedLagrangian f c lam μ) (closedBall xs ε) x ∧
        (∀ y ∈ closedBall xs ε, IsMinOn (augmentedLagrangian f c lam μ) (closedBall xs ε) y →
          y = x) ∧
        (∀ y ∈ ball xs ε, gradient (augmentedLagrangian f c lam μ) y = 0 → y = x) ∧
        ‖x - xs‖ ≤ M * (‖lam - lams‖ / μ) ∧
        ‖multiplierUpdate c lam μ x - lams‖ ≤ M * (‖lam - lams‖ / μ) ∧
        HasFDerivAt (gradient (augmentedLagrangian f c lam μ))
          (augmentedLagrangianHessian Hf Hc c c' lam μ x) x ∧
        (∀ w ≠ 0, 0 < ⟪augmentedLagrangianHessian Hf Hc c c' lam μ x w, w⟫_ℝ) ∧
        LinearIndependent ℝ fun i ↦ c' i x := by
  have : FiniteDimensional ℝ H := .of_locallyCompactSpace ℝ
  set HL : H →L[ℝ] H := Hf xs - ∑ i, lams i • Hc i xs
  have hposL : ∀ w ≠ 0, 0 < ⟪HL w, w⟫_ℝ + μbar * ∑ i, ⟪c' i xs, w⟫_ℝ ^ 2 := fun w hw ↦ by
    have h := hpos w hw
    rw [inner_augmentedLagrangianHessian] at h
    simpa only [multiplierUpdate, hfeas, mul_zero, sub_zero] using h
  have hpos0 : ∀ w, (∀ i, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪HL w, w⟫_ℝ := fun w hw hw0 ↦ by
    simpa [hw] using hposL w hw0
  have hLc : ContinuousAt (fun z : H × (ι → ℝ) ↦ Hf z.1 - ∑ i, z.2 i • Hc i z.1) (xs, lams) :=
    hHf.fst'.sub (tendsto_finsetSum Finset.univ fun i _ ↦
      (((continuous_apply i).comp continuous_snd).continuousAt (x := (xs, lams))).smul (hHc i).fst')
  -- 1. the perturbed KKT system: `‖z₁ - z₂‖ ≤ 2 C ‖G_γ z₁ - G_γ z₂‖` near `(x⋆, λ⋆)`
  obtain ⟨C, hC0, hinj⟩ := exists_eventually_norm_sub_le_kktMap_add hLI hμbar hposL hf hcg hc' hLc
  obtain ⟨r₀, hr₀, hr₀inj⟩ := Metric.eventually_nhds_iff.1 hinj
  -- 2. the multipliers of stationary points near `x⋆` are near `λ⋆`; positivity and LICQ persist
  obtain ⟨D, hD⟩ := exists_eventually_norm_le_of_tendsto (isInvertible_kktMatrix hLI hpos0)
    (tendsto_kktMatrix (l := 𝓝 xs) tendsto_const_nhds
      fun i ↦ (hc' i).self_of_nhds.continuousAt.tendsto)
  obtain ⟨r₁, hr₁, hr₁pos⟩ := Metric.eventually_nhds_iff.1
    (eventually_forall_inner_add_pos hposL (fun i ↦ (hc' i).self_of_nhds.continuousAt) hLc)
  set r := min (r₀ / 2) r₁
  have hr : 0 < r := lt_min (by positivity) hr₁
  have hrr₀ : r < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hgrad0 : Tendsto (fun y ↦ D * ‖f' y - ∑ i, lams i • c' i y‖) (𝓝 xs) (𝓝 0) := by
    have h1 : Tendsto (fun y ↦ f' y - ∑ i, lams i • c' i y) (𝓝 xs)
        (𝓝 (f' xs - ∑ i, lams i • c' i xs)) :=
      hf.self_of_nhds.continuousAt.tendsto.sub (tendsto_finsetSum Finset.univ fun i _ ↦
        (hc' i).self_of_nhds.continuousAt.tendsto.const_smul (lams i))
    rw [hstat, sub_self] at h1
    simpa using h1.norm.const_mul D
  -- 3. quadratic growth
  obtain ⟨σ, hσ, hgrow⟩ := exists_eventually_growth hstat hfeas hpos hfg hf.self_of_nhds hcg
    fun i ↦ (hc' i).self_of_nhds
  have hcb : ∀ᶠ y in 𝓝 xs, ∀ i, |c i y| ≤ 1 := eventually_all.2 fun i ↦ by
    have h1 := (hcg i).self_of_nhds.differentiableAt.continuousAt.abs.tendsto
    simp only [hfeas i, abs_zero] at h1
    exact h1.eventually (ge_mem_nhds one_pos)
  obtain ⟨e, he, hball'⟩ := Metric.eventually_nhds_iff.1 ((((((hfg.and (eventually_all.2 hcg)).and
    hD).and (hgrad0.eventually (gt_mem_nhds hr))).and hgrow).and hcb).and
      (hf.and (eventually_all.2 hc')))
  have hball := fun {y} (hy : dist y xs < e) ↦ (hball' hy).1
  set ε := min (e / 2) (r / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεe : ∀ y ∈ closedBall xs ε, dist y xs < e := fun y hy ↦
    (mem_closedBall.1 hy).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hεr : ε < r := (min_le_right _ _).trans_lt (by linarith)
  -- 4. minimizers are interior
  obtain ⟨δ', hδ', hint⟩ := exists_forall_mem_ball_of_isMinOn (f := f) hfeas hLI hμbar hσ hε
    hfg.self_of_nhds.differentiableAt.continuousAt hcg
    (fun i ↦ (hc' i).self_of_nhds.continuousAt)
    fun y hy ↦ ⟨(hball (hεe y hy)).1.2, (hball (hεe y hy)).2⟩
  refine ⟨δ' / 2, by positivity, ε, hε, 2 * C + 1, by positivity, fun lam μ hμ hlam ↦ ?_⟩
  have hμ0 : 0 < μ := hμbar.trans_le hμ
  set t : ι → ℝ := fun i ↦ (lam i - lams i) / μ
  have ht : ‖t‖ = ‖lam - lams‖ / μ := by
    have h1 : t = μ⁻¹ • (lam - lams) := funext fun i ↦ by simp [t, div_eq_inv_mul]
    rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hμ0.le, div_eq_inv_mul]
  have hlamt : lam = fun i ↦ lams i + μ * t i := funext fun i ↦ by
    simp only [t]
    field_simp
    ring
  have htδ : ‖t‖ < δ' := by
    rw [ht, div_lt_iff₀ hμ0]
    nlinarith
  have hγ : μ⁻¹ ∈ Icc 0 μbar⁻¹ := ⟨by positivity, inv_anti₀ hμbar hμ⟩
  have hinterior : ∀ y ∈ closedBall xs ε,
      IsMinOn (augmentedLagrangian f c lam μ) (closedBall xs ε) y → y ∈ ball xs ε := by
    rw [hlamt]
    exact hint t htδ μ hμ
  -- stationary points in the ball solve the perturbed KKT system near `(x⋆, λ⋆)`
  have hstatz : ∀ y ∈ ball xs ε, gradient (augmentedLagrangian f c lam μ) y = 0 →
      dist (y, multiplierUpdate c lam μ y) (xs, lams) < r ∧
        kktMap f' c c' (y, multiplierUpdate c lam μ y) + (0, μ⁻¹ • multiplierUpdate c lam μ y) =
          (0, μ⁻¹ • lam) := by
    intro y hy hy0
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩ := hball (hεe y (ball_subset_closedBall hy))
    rw [(hasGradientAt_augmentedLagrangian_of_hasGradientAt h1 h2).gradient] at hy0
    constructor
    · rw [dist_eq_norm, Prod.mk_sub_mk, Prod.norm_def]
      refine max_lt ((mem_ball_iff_norm.1 hy).trans hεr) ?_
      have h5 := h3 (0, multiplierUpdate c lam μ y - lams)
      have h6 : kktMatrix HL (fun i ↦ c' i y) (0, multiplierUpdate c lam μ y - lams) =
          (-(f' y - ∑ i, lams i • c' i y), 0) := by
        rw [kktMatrix_apply]
        refine Prod.ext ?_ (funext fun i ↦ inner_zero_right _)
        simp only [map_zero, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← sub_eq_zero.1 hy0]
        abel
      have h7 : ‖(-(f' y - ∑ i, lams i • c' i y), (0 : ι → ℝ))‖ =
          ‖f' y - ∑ i, lams i • c' i y‖ := by
        rw [Prod.norm_mk, norm_neg, norm_zero, max_eq_left (norm_nonneg _)]
      rw [h6, h7] at h5
      exact ((norm_snd_le ((0 : H), multiplierUpdate c lam μ y - lams)).trans h5).trans_lt h4
    · refine Prod.ext ?_ (funext fun i ↦ ?_)
      · simpa [kktMap] using hy0
      · simp only [kktMap, multiplierUpdate, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
  have huniq : ∀ y ∈ ball xs ε, ∀ y' ∈ ball xs ε,
      gradient (augmentedLagrangian f c lam μ) y = 0 →
      gradient (augmentedLagrangian f c lam μ) y' = 0 → y' = y := by
    intro y hy y' hy' h h'
    obtain ⟨h1, h2⟩ := hstatz y hy h
    obtain ⟨h3, h4⟩ := hstatz y' hy' h'
    have h5 := hr₀inj (y := ((y', multiplierUpdate c lam μ y'), (y, multiplierUpdate c lam μ y)))
      (by rw [Prod.dist_eq]; exact max_lt (h3.trans hrr₀) (h1.trans hrr₀)) μ⁻¹ hγ
    simp only [h2, h4, sub_self, norm_zero, mul_zero] at h5
    exact congrArg (fun z : H × (ι → ℝ) ↦ z.1) (sub_eq_zero.1 (norm_le_zero_iff.1 h5))
  -- existence of a minimizer
  have hcontA : ContinuousOn (augmentedLagrangian f c lam μ) (closedBall xs ε) := fun y hy ↦ by
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩ := hball (hεe y hy)
    exact (hasGradientAt_augmentedLagrangian_of_hasGradientAt h1
      h2).differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨x, hx, hxmin⟩ := (isCompact_closedBall xs ε).exists_isMinOn
    ⟨xs, mem_closedBall_self hε.le⟩ hcontA
  have hgrad : ∀ y ∈ closedBall xs ε,
      IsMinOn (augmentedLagrangian f c lam μ) (closedBall xs ε) y →
      gradient (augmentedLagrangian f c lam μ) y = 0 := fun y hy hmin ↦ by
    have h1 : closedBall xs ε ∈ 𝓝 y :=
      mem_of_superset (isOpen_ball.mem_nhds (hinterior y hy hmin)) ball_subset_closedBall
    have h2 := (hmin.isLocalMin h1).fderiv_eq_zero
    rw [gradient, h2, map_zero]
  have hxb := hinterior x hx hxmin
  obtain ⟨hz1, hz2⟩ := hstatz x hxb (hgrad x hx hxmin)
  have hest : ‖(x, multiplierUpdate c lam μ x) - (xs, lams)‖ ≤ 2 * C * ‖t‖ := by
    have h5 := hr₀inj (y := ((x, multiplierUpdate c lam μ x), (xs, lams)))
      (by rw [Prod.dist_eq]; exact max_lt (hz1.trans hrr₀) (by simpa using hr₀)) μ⁻¹ hγ
    have h6 : kktMap f' c c' (xs, lams) = 0 := kktMap_eq_zero_iff.2 ⟨hstat, hfeas⟩
    simp only [hz2, h6, zero_add] at h5
    have h7 : ((0 : H), μ⁻¹ • lam) - (0, μ⁻¹ • lams) = (0, t) := by
      rw [Prod.mk_sub_mk, sub_zero, ← smul_sub]
      refine Prod.ext rfl (funext fun i ↦ ?_)
      simp [t, div_eq_inv_mul]
    have h8 : ‖((0 : H), t)‖ = ‖t‖ := by
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    rwa [h7, h8] at h5
  have hestM : ‖(x, multiplierUpdate c lam μ x) - (xs, lams)‖ ≤
      (2 * C + 1) * (‖lam - lams‖ / μ) := by
    rw [← ht]
    linarith [norm_nonneg t]
  obtain ⟨⟨⟨⟨-, h3⟩, -⟩, -⟩, -⟩ := hball (hεe x hx)
  refine ⟨x, hxb, hxmin, fun y hy hmin ↦ huniq x hxb y (hinterior y hy hmin) (hgrad x hx hxmin)
    (hgrad y hy hmin), fun y hy hy0 ↦ huniq x hxb y hy (hgrad x hx hxmin) hy0,
    (norm_fst_le ((x, multiplierUpdate c lam μ x) - (xs, lams))).trans hestM,
    (norm_snd_le ((x, multiplierUpdate c lam μ x) - (xs, lams))).trans hestM, ?_, fun w hw ↦ ?_, ?_⟩
  · have h4 := (hball' (hεe x hx)).2
    exact hasFDerivAt_gradient_augmentedLagrangian_of_eventually
      (mem_of_superset (isOpen_ball.mem_nhds hxb) fun y hy ↦
        (hball (hεe y (ball_subset_closedBall hy))).1.1.1.1.1) h4.1
      (fun i ↦ mem_of_superset (isOpen_ball.mem_nhds hxb) fun y hy ↦
        (hball (hεe y (ball_subset_closedBall hy))).1.1.1.1.2 i) h4.2
  · have h4 := hr₁pos (hz1.trans_le (min_le_right _ _)) w hw
    have h5 : μbar * ∑ i, ⟪c' i x, w⟫_ℝ ^ 2 ≤ μ * ∑ i, ⟪c' i x, w⟫_ℝ ^ 2 :=
      mul_le_mul_of_nonneg_right hμ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [inner_augmentedLagrangianHessian]
    linarith
  · refine linearIndependent_of_injective_kktMatrix (B := HL)
      ((injective_iff_map_eq_zero _).2 fun z hz ↦ ?_)
    have h4 := h3 z
    rw [hz, norm_zero, mul_zero] at h4
    exact norm_le_zero_iff.1 h4

/-- **Theorem 17.6 for the method of multipliers**: under the hypotheses of
`ConvexAnalysis.exists_forall_isMinOn_augmentedLagrangian` there are `δ, ε, M > 0` such that for all
penalty parameters `μ k ≥ μ̄` with `M ≤ q μ k` for some `q < 1`, and all `λ₀` with
`‖λ₀ - λ⋆‖ ≤ μ k δ` for all `k` (so every `λ₀` is allowed if all `μ k` are large enough):
* the method of multipliers runs from `λ₀`: there are `x k`, `λ k` with `λ 0 = λ₀` such that `x k`
  minimizes `L_A(·, λ k; μ k)` on the closed ball of radius `ε` around `x⋆` and
  `λ (k + 1) = λ k - μ k c(x k)`;
* for every such run `‖x k - x⋆‖ ≤ M ‖λ k - λ⋆‖ / μ k` and
  `‖λ (k + 1) - λ⋆‖ ≤ M ‖λ k - λ⋆‖ / μ k`, the multipliers converge Q-linearly and the iterates
  R-linearly with factor `q`, and if `μ k → ∞`, the multipliers converge Q-superlinearly and the
  iterates R-superlinearly. -/
theorem exists_forall_methodOfMultipliers
    (hstat : f' xs = ∑ i, lams i • c' i xs) (hfeas : ∀ i, c i xs = 0)
    (hLI : LinearIndependent ℝ fun i ↦ c' i xs) (hμbar : 0 < μbar)
    (hpos : ∀ w ≠ 0, 0 < ⟪augmentedLagrangianHessian Hf Hc c c' lams μbar xs w, w⟫_ℝ)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hf : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (Hf y) y) (hHf : ContinuousAt Hf xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, ∀ᶠ y in 𝓝 xs, HasFDerivAt (c' i) (Hc i y) y)
    (hHc : ∀ i, ContinuousAt (Hc i) xs) :
    ∃ δ > 0, ∃ ε > 0, ∃ M > 0, ∀ (μ : ℕ → ℝ) (q : ℝ), (∀ k, μbar ≤ μ k) → q < 1 →
      (∀ k, M ≤ q * μ k) → ∀ lam₀, (∀ k, ‖lam₀ - lams‖ ≤ μ k * δ) →
      (∃ (x : ℕ → H) (lam : ℕ → ι → ℝ), lam 0 = lam₀ ∧ ∀ k, x k ∈ closedBall xs ε ∧
        IsMinOn (augmentedLagrangian f c (lam k) (μ k)) (closedBall xs ε) (x k) ∧
        lam (k + 1) = multiplierUpdate c (lam k) (μ k) (x k)) ∧
      ∀ (x : ℕ → H) (lam : ℕ → ι → ℝ), lam 0 = lam₀ → (∀ k, x k ∈ closedBall xs ε ∧
        IsMinOn (augmentedLagrangian f c (lam k) (μ k)) (closedBall xs ε) (x k) ∧
        lam (k + 1) = multiplierUpdate c (lam k) (μ k) (x k)) →
        (∀ k, ‖x k - xs‖ ≤ M * (‖lam k - lams‖ / μ k) ∧
          ‖lam (k + 1) - lams‖ ≤ M * (‖lam k - lams‖ / μ k)) ∧
        ConvergesQLinearly q lam lams ∧ ConvergesRLinearly q x xs ∧
        (Tendsto μ atTop atTop → ConvergesQSuperlinearly lam lams ∧
          ConvergesRSuperlinearly x xs) := by
  obtain ⟨δ, hδ, ε, hε, M, hM, h⟩ := exists_forall_isMinOn_augmentedLagrangian hstat hfeas hLI
    hμbar hpos hfg hf hHf hcg hc' hHc
  refine ⟨δ, hδ, ε, hε, M, hM, fun μ q hμ hq1 hMq lam₀ hlam₀ ↦ ?_⟩
  have hμ0 : ∀ k, 0 < μ k := fun k ↦ hμbar.trans_le (hμ k)
  have hcontr : ∀ k (l : ι → ℝ), M * (‖l - lams‖ / μ k) ≤ q * ‖l - lams‖ := fun k l ↦ by
    rw [← mul_div_assoc, div_le_iff₀ (hμ0 k)]
    nlinarith [mul_le_mul_of_nonneg_right (hMq k) (norm_nonneg (l - lams))]
  have hstep : ∀ k (l : ι → ℝ), ‖l - lams‖ ≤ ‖lam₀ - lams‖ → ∀ y ∈ closedBall xs ε,
      IsMinOn (augmentedLagrangian f c l (μ k)) (closedBall xs ε) y →
      ‖y - xs‖ ≤ M * (‖l - lams‖ / μ k) ∧
        ‖multiplierUpdate c l (μ k) y - lams‖ ≤ M * (‖l - lams‖ / μ k) ∧
        ‖multiplierUpdate c l (μ k) y - lams‖ ≤ ‖lam₀ - lams‖ := fun k l hl y hy hmin ↦ by
    obtain ⟨x, -, -, huniq, -, h1, h2, -⟩ := h l (μ k) (hμ k) (hl.trans (hlam₀ k))
    obtain rfl := huniq y hy hmin
    refine ⟨h1, h2, (h2.trans (hcontr k l)).trans (le_trans ?_ hl)⟩
    exact mul_le_of_le_one_left (norm_nonneg _) hq1.le
  constructor
  · have hex : ∀ k (l : ι → ℝ), ∃ x, ‖l - lams‖ ≤ ‖lam₀ - lams‖ → x ∈ closedBall xs ε ∧
        IsMinOn (augmentedLagrangian f c l (μ k)) (closedBall xs ε) x := fun k l ↦ by
      by_cases hl : ‖l - lams‖ ≤ ‖lam₀ - lams‖
      · obtain ⟨x, hx, hmin, -⟩ := h l (μ k) (hμ k) (hl.trans (hlam₀ k))
        exact ⟨x, fun _ ↦ ⟨ball_subset_closedBall hx, hmin⟩⟩
      · exact ⟨xs, fun hl' ↦ absurd hl' hl⟩
    choose X hX using hex
    let lam : ℕ → ι → ℝ := fun k ↦ Nat.rec lam₀ (fun k l ↦ multiplierUpdate c l (μ k) (X k l)) k
    have hlam : ∀ k, ‖lam k - lams‖ ≤ ‖lam₀ - lams‖ := fun k ↦ by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hstep k (lam k) ih _ (hX k _ ih).1 (hX k _ ih).2).2.2
    exact ⟨fun k ↦ X k (lam k), lam, rfl, fun k ↦
      ⟨(hX k _ (hlam k)).1, (hX k _ (hlam k)).2, rfl⟩⟩
  · intro x lam h0 hrun
    have hlam : ∀ k, ‖lam k - lams‖ ≤ ‖lam₀ - lams‖ := fun k ↦ by
      induction k with
      | zero => rw [h0]
      | succ k ih =>
        rw [(hrun k).2.2]
        exact (hstep k (lam k) ih _ (hrun k).1 (hrun k).2.1).2.2
    have hest : ∀ k, ‖x k - xs‖ ≤ M * (‖lam k - lams‖ / μ k) ∧
        ‖lam (k + 1) - lams‖ ≤ M * (‖lam k - lams‖ / μ k) := fun k ↦ by
      obtain ⟨h1, h2, -⟩ := hstep k (lam k) (hlam k) _ (hrun k).1 (hrun k).2.1
      rw [(hrun k).2.2]
      exact ⟨h1, h2⟩
    have hx : ∀ᶠ k in atTop, ‖x k - xs‖ ≤ q * ‖lam k - lams‖ :=
      .of_forall fun k ↦ (hest k).1.trans (hcontr k _)
    have hQ : ConvergesQLinearly q lam lams :=
      ⟨hq1, .of_forall fun k ↦ (hest k).2.trans (hcontr k _)⟩
    refine ⟨hest, hQ, hQ.convergesRLinearly.of_norm_le_mul hx, fun hμtop ↦ ?_⟩
    have hS : ConvergesQSuperlinearly lam lams := isLittleO_iff.2 fun e he ↦ by
      filter_upwards [hμtop.eventually_ge_atTop (M / e)] with k hk
      refine (hest k).2.trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (hμ0 k)]
      rw [div_le_iff₀ he] at hk
      nlinarith [mul_le_mul_of_nonneg_right hk (norm_nonneg (lam k - lams))]
    exact ⟨hS, hS.convergesRSuperlinearly.of_norm_le_mul hx⟩

/-! ### At a KKT point with the second-order sufficient conditions -/

/-- For equality constraints the second-order sufficient conditions say that the Hessian of the
Lagrangian is positive definite on the null space of the constraint gradients. -/
private theorem inner_pos_of_criticalCone_univ
    (hsosc : ∀ w ∈ criticalCone univ c xs lams, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hf : HasFDerivAt f' (Hf xs) xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i xs) xs) (w : H) (hw : ∀ i, ⟪c' i xs, w⟫_ℝ = 0)
    (hw0 : w ≠ 0) : 0 < ⟪(Hf xs - ∑ i, lams i • Hc i xs) w, w⟫_ℝ := by
  rw [← fderiv_fderiv_nlpLagrangian_apply_eq hfg hcg hf hc']
  exact hsosc w ⟨⟨fun i _ ↦ by rw [(hcg i).self_of_nhds.gradient]; exact hw i,
    fun i hi ↦ absurd (mem_univ i) hi⟩, fun i hi ↦ absurd (mem_univ i) hi⟩ hw0

/-- At a KKT point of `min f` subject to `c i = 0` with the second-order sufficient conditions,
`∇²ₓₓL_A(x⋆, λ⋆; μ)` is positive definite for all large `μ`: the hypothesis on `μ̄` of
`ConvexAnalysis.exists_forall_isMinOn_augmentedLagrangian` holds for every large `μ̄`. -/
theorem IsKKTPoint.exists_forall_inner_augmentedLagrangianHessian_pos
    (hKKT : IsKKTPoint univ f c xs lams)
    (hsosc : ∀ w ∈ criticalCone univ c xs lams, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hf : HasFDerivAt f' (Hf xs) xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i xs) xs) :
    ∃ μbar > 0, ∀ μ ≥ μbar, ∀ w ≠ 0,
      0 < ⟪augmentedLagrangianHessian Hf Hc c c' lams μ xs w, w⟫_ℝ := by
  exact ConvexAnalysis.exists_forall_inner_augmentedLagrangianHessian_pos
    (fun i ↦ hKKT.mem_feasibleSet.1 i (mem_univ i))
    (inner_pos_of_criticalCone_univ hsosc hfg hf hcg hc')

/-- **[NW, Theorem 17.6][NW] at a KKT point**: let `(x⋆, λ⋆)` be a KKT point of `min f` subject to
`c i = 0` in finite dimension at which LICQ and the second-order sufficient conditions hold, and
let `f`, `c i` be twice differentiable near `x⋆` with Hessians continuous at `x⋆`. Then there are
`μ̄, δ, ε, M > 0` such that for all `μ ≥ μ̄` and all `λ` with `‖λ - λ⋆‖ ≤ μ δ`, `L_A(·, λ; μ)` has
exactly one minimizer `x` on the closed ball of radius `ε` around `x⋆`, `x` lies in the open ball,
the error bounds [NW, (17.45), (17.46)][NW] hold, `∇²ₓₓL_A(x, λ; μ)` is positive definite and
the gradients `c' i x` are linearly independent. For a given `μ̄` see
`ConvexAnalysis.exists_forall_isMinOn_augmentedLagrangian`. -/
theorem IsKKTPoint.exists_forall_isMinOn_augmentedLagrangian
    (hKKT : IsKKTPoint univ f c xs lams) (hLICQ : LICQAt univ c xs)
    (hsosc : ∀ w ∈ criticalCone univ c xs lams, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hf : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (Hf y) y) (hHf : ContinuousAt Hf xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, ∀ᶠ y in 𝓝 xs, HasFDerivAt (c' i) (Hc i y) y)
    (hHc : ∀ i, ContinuousAt (Hc i) xs) :
    ∃ μbar > 0, ∃ δ > 0, ∃ ε > 0, ∃ M > 0, ∀ (lam : ι → ℝ) (μ : ℝ), μbar ≤ μ →
      ‖lam - lams‖ ≤ μ * δ →
      ∃ x ∈ ball xs ε, IsMinOn (augmentedLagrangian f c lam μ) (closedBall xs ε) x ∧
        (∀ y ∈ closedBall xs ε, IsMinOn (augmentedLagrangian f c lam μ) (closedBall xs ε) y →
          y = x) ∧
        (∀ y ∈ ball xs ε, gradient (augmentedLagrangian f c lam μ) y = 0 → y = x) ∧
        ‖x - xs‖ ≤ M * (‖lam - lams‖ / μ) ∧
        ‖multiplierUpdate c lam μ x - lams‖ ≤ M * (‖lam - lams‖ / μ) ∧
        HasFDerivAt (gradient (augmentedLagrangian f c lam μ))
          (augmentedLagrangianHessian Hf Hc c c' lam μ x) x ∧
        (∀ w ≠ 0, 0 < ⟪augmentedLagrangianHessian Hf Hc c c' lam μ x w, w⟫_ℝ) ∧
        LinearIndependent ℝ fun i ↦ c' i x := by
  obtain ⟨μbar, hμbar, hpos⟩ := hKKT.exists_forall_inner_augmentedLagrangianHessian_pos hsosc hfg
    hf.self_of_nhds hcg fun i ↦ (hc' i).self_of_nhds
  refine ⟨μbar, hμbar, ConvexAnalysis.exists_forall_isMinOn_augmentedLagrangian ?_
    (fun i ↦ hKKT.mem_feasibleSet.1 i (mem_univ i)) ?_ hμbar (hpos μbar le_rfl) hfg hf hHf hcg hc'
    hHc⟩
  · rw [← hfg.self_of_nhds.gradient, hKKT.gradient_eq]
    simp only [fun i ↦ (hcg i).self_of_nhds.gradient]
  · simpa only [fun i ↦ (hcg i).self_of_nhds.gradient] using hLICQ.linearIndependent_univ

/-- **[NW, Theorem 17.6][NW] with a threshold from the statement of [NW, Theorem 17.5][NW]**: in the
setting of `ConvexAnalysis.IsKKTPoint.exists_forall_isMinOn_augmentedLagrangian`, let `x⋆` be a
local minimizer of `L_A(·, λ⋆; μ̄)`. Then the conclusions hold with every threshold `μ₁ > μ̄`, `μ₁ >
0`, in place of `μ̄`. The constants `δ`, `ε`, `M` depend on `μ₁`; there need not be common ones for
all `μ > μ̄` (`ConvexAnalysis.exists_forall_exists_lt_norm_sub_augmentedLagrangian`). -/
theorem IsKKTPoint.exists_forall_isMinOn_augmentedLagrangian_of_isLocalMin {μ₁ : ℝ}
    (hKKT : IsKKTPoint univ f c xs lams) (hLICQ : LICQAt univ c xs)
    (hsosc : ∀ w ∈ criticalCone univ c xs lams, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w)
    (hmin : IsLocalMin (augmentedLagrangian f c lams μbar) xs) (hμ₁ : μbar < μ₁) (hμ₁0 : 0 < μ₁)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hf : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (Hf y) y) (hHf : ContinuousAt Hf xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, ∀ᶠ y in 𝓝 xs, HasFDerivAt (c' i) (Hc i y) y)
    (hHc : ∀ i, ContinuousAt (Hc i) xs) :
    ∃ δ > 0, ∃ ε > 0, ∃ M > 0, ∀ (lam : ι → ℝ) (μ : ℝ), μ₁ ≤ μ →
      ‖lam - lams‖ ≤ μ * δ →
      ∃ x ∈ ball xs ε, IsMinOn (augmentedLagrangian f c lam μ) (closedBall xs ε) x ∧
        (∀ y ∈ closedBall xs ε, IsMinOn (augmentedLagrangian f c lam μ) (closedBall xs ε) y →
          y = x) ∧
        (∀ y ∈ ball xs ε, gradient (augmentedLagrangian f c lam μ) y = 0 → y = x) ∧
        ‖x - xs‖ ≤ M * (‖lam - lams‖ / μ) ∧
        ‖multiplierUpdate c lam μ x - lams‖ ≤ M * (‖lam - lams‖ / μ) ∧
        HasFDerivAt (gradient (augmentedLagrangian f c lam μ))
          (augmentedLagrangianHessian Hf Hc c c' lam μ x) x ∧
        (∀ w ≠ 0, 0 < ⟪augmentedLagrangianHessian Hf Hc c c' lam μ x w, w⟫_ℝ) ∧
        LinearIndependent ℝ fun i ↦ c' i x := by
  have hc0 := fun i ↦ hKKT.mem_feasibleSet.1 i (mem_univ i)
  refine ConvexAnalysis.exists_forall_isMinOn_augmentedLagrangian ?_ hc0 ?_ hμ₁0
    (inner_augmentedLagrangianHessian_pos_of_isLocalMin hc0
      (inner_pos_of_criticalCone_univ hsosc hfg hf.self_of_nhds hcg
        fun i ↦ (hc' i).self_of_nhds) hfg hf.self_of_nhds hcg
      (fun i ↦ (hc' i).self_of_nhds) hmin hμ₁) hfg hf hHf hcg hc' hHc
  · rw [← hfg.self_of_nhds.gradient, hKKT.gradient_eq]
    simp only [fun i ↦ (hcg i).self_of_nhds.gradient]
  · simpa only [fun i ↦ (hcg i).self_of_nhds.gradient] using hLICQ.linearIndependent_univ

/-- **Local convergence of the method of multipliers**: let `(x⋆, λ⋆)` be a KKT point of `min f`
subject to `c i = 0` in finite dimension at which LICQ and the second-order sufficient conditions
hold, and let `f`, `c i` be twice differentiable near `x⋆` with Hessians continuous at `x⋆`. Then
there are `δ, ε > 0` and for every rate `q ∈ (0, 1)` a `μ̄ > 0` such that for all `μ k ≥ μ̄` and all
`λ₀` with `‖λ₀ - λ⋆‖ ≤ μ k δ` for all `k` the method of multipliers (`x k` a minimizer of
`L_A(·, λ k; μ k)` on the closed ball of radius `ε` around `x⋆`, `λ (k + 1) = λ k - μ k c(x k)`)
runs from `λ₀`, and for every run the multipliers converge Q-linearly and the iterates R-linearly,
with factor `q`; if `μ k → ∞`, the convergence is superlinear. The penalty parameters need not tend
to infinity, and every `λ₀` is allowed if all `μ k` are large enough, `μ k ≥ ‖λ₀ - λ⋆‖ / δ`. For a
given `μ̄` see `ConvexAnalysis.exists_forall_methodOfMultipliers`. -/
theorem IsKKTPoint.exists_forall_methodOfMultipliers
    (hKKT : IsKKTPoint univ f c xs lams) (hLICQ : LICQAt univ c xs)
    (hsosc : ∀ w ∈ criticalCone univ c xs lams, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hf : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (Hf y) y) (hHf : ContinuousAt Hf xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, ∀ᶠ y in 𝓝 xs, HasFDerivAt (c' i) (Hc i y) y)
    (hHc : ∀ i, ContinuousAt (Hc i) xs) :
    ∃ δ > 0, ∃ ε > 0, ∀ q ∈ Ioo (0 : ℝ) 1, ∃ μbar > 0, ∀ μ : ℕ → ℝ, (∀ k, μbar ≤ μ k) →
      ∀ lam₀, (∀ k, ‖lam₀ - lams‖ ≤ μ k * δ) →
      (∃ (x : ℕ → H) (lam : ℕ → ι → ℝ), lam 0 = lam₀ ∧ ∀ k, x k ∈ closedBall xs ε ∧
        IsMinOn (augmentedLagrangian f c (lam k) (μ k)) (closedBall xs ε) (x k) ∧
        lam (k + 1) = multiplierUpdate c (lam k) (μ k) (x k)) ∧
      ∀ (x : ℕ → H) (lam : ℕ → ι → ℝ), lam 0 = lam₀ → (∀ k, x k ∈ closedBall xs ε ∧
        IsMinOn (augmentedLagrangian f c (lam k) (μ k)) (closedBall xs ε) (x k) ∧
        lam (k + 1) = multiplierUpdate c (lam k) (μ k) (x k)) →
        ConvergesQLinearly q lam lams ∧ ConvergesRLinearly q x xs ∧
        (Tendsto μ atTop atTop → ConvergesQSuperlinearly lam lams ∧
          ConvergesRSuperlinearly x xs) := by
  obtain ⟨μ₀, hμ₀, hpos⟩ := hKKT.exists_forall_inner_augmentedLagrangianHessian_pos hsosc hfg
    hf.self_of_nhds hcg fun i ↦ (hc' i).self_of_nhds
  obtain ⟨δ, hδ, ε, hε, M, hM, h⟩ := ConvexAnalysis.exists_forall_methodOfMultipliers
    (by
      rw [← hfg.self_of_nhds.gradient, hKKT.gradient_eq]
      simp only [fun i ↦ (hcg i).self_of_nhds.gradient])
    (fun i ↦ hKKT.mem_feasibleSet.1 i (mem_univ i))
    (by simpa only [fun i ↦ (hcg i).self_of_nhds.gradient] using hLICQ.linearIndependent_univ)
    hμ₀ (hpos μ₀ le_rfl) hfg hf hHf hcg hc' hHc
  refine ⟨δ, hδ, ε, hε, fun q hq ↦
    ⟨max μ₀ (M / q), lt_max_of_lt_left hμ₀, fun μ hμ lam₀ hlam₀ ↦ ?_⟩⟩
  obtain ⟨h1, h2⟩ := h μ q (fun k ↦ (le_max_left _ _).trans (hμ k)) hq.2
    (fun k ↦ (div_le_iff₀' hq.1).1 ((le_max_right μ₀ (M / q)).trans (hμ k))) lam₀ hlam₀
  exact ⟨h1, fun x lam h0 hrun ↦ (h2 x lam h0 hrun).2⟩

end Bertsekas

/-! ### The choice of `μ̄` -/

section Example

/-- **In [NW, Theorem 17.6][NW] the Hessian of `L_A(·, λ⋆; μ̄)` must be positive definite**: for
`min -y² / 2 + y⁴` subject to `y = 0` on `ℝ`, `(0, 0)` is a KKT point with LICQ, and the
second-order sufficient conditions hold (the critical cone is `{0}`). The point `0` is a strict
minimizer of `L_A(·, 0; μ)` for all `μ ≥ 1`, so that `μ̄ = 1` has the property stated in
[NW, Theorem 17.5][NW]; but `L_A(y, 0; 1) = y⁴` has the Hessian `0` at `0`, and no `δ, ε, M > 0`
give the error bounds of [NW, Theorem 17.6][NW]:
* for `μ = 1`, `L_A(y, 4 s³; 1) = y⁴ - 4 s³ y` has the only minimizer `y = s`, and `λ⁺ = 4 s³ - s`;
* also not for all `μ > 1`: `L_A(y, 5 s³; 1 + s²) = y⁴ + s² y² / 2 - 5 s³ y` has the only minimizer
  `y = s`, and `λ⁺ = 4 s³ - s`; here `μ = 1 + s²` is as close to `1` as one likes.

For every fixed threshold `μ₁ > 1` the bounds hold for `μ ≥ μ₁`
(`ConvexAnalysis.IsKKTPoint.exists_forall_isMinOn_augmentedLagrangian_of_isLocalMin`). The proof of
[NW, Theorem 17.5][NW] chooses `μ̄` with a positive definite Hessian, which is what
`ConvexAnalysis.exists_forall_isMinOn_augmentedLagrangian` assumes. -/
theorem exists_forall_exists_lt_norm_sub_augmentedLagrangian :
    ∃ (f : ℝ → ℝ) (c : Unit → ℝ → ℝ), ContDiff ℝ 2 f ∧ (∀ i, ContDiff ℝ 2 (c i)) ∧
      IsKKTPoint univ f c 0 0 ∧ LICQAt univ c 0 ∧ criticalCone univ c 0 0 = {0} ∧
      (∀ μ : ℝ, 1 ≤ μ → ∀ y ≠ 0, augmentedLagrangian f c 0 μ 0 < augmentedLagrangian f c 0 μ y) ∧
      ∀ δ > 0, ∀ ε > 0, ∀ M > 0, ∀ η > 0, ∀ S ∈ ({{1}, Ioo 1 (1 + η)} : Set (Set ℝ)), ∃ μ ∈ S,
        ∃ lam : Unit → ℝ, ‖lam - 0‖ ≤ μ * δ ∧
        ∃ x ∈ ball (0 : ℝ) ε,
          (∀ y ≠ x, augmentedLagrangian f c lam μ x < augmentedLagrangian f c lam μ y) ∧
          M * (‖lam - 0‖ / μ) < ‖x - 0‖ ∧
          M * (‖lam - 0‖ / μ) < ‖multiplierUpdate c lam μ x - 0‖ := by
  have hfd : HasGradientAt (fun y : ℝ ↦ -(y ^ 2 / 2) + y ^ 4) 0 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2) + y ^ 4) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).fun_neg.fun_add (hasDerivAt_pow 4 0)
    simpa using h1.hasGradientAt
  have hcg : gradient (fun y : ℝ ↦ y) 0 = 1 := (hasDerivAt_id (0 : ℝ)).hasGradientAt.gradient
  refine ⟨fun y ↦ -(y ^ 2 / 2) + y ^ 4, fun _ y ↦ y, by fun_prop, fun _ ↦ by fun_prop,
    ⟨⟨fun _ _ ↦ rfl, fun i hi ↦ absurd (mem_univ i) hi⟩, by simp [hfd.gradient],
      fun i hi ↦ absurd (mem_univ i) hi, fun _ ↦ by simp⟩, ?_, ?_, fun μ hμ y hy ↦ ?_,
    fun δ hδ ε hε M hM η hη S hS ↦ ?_⟩
  · have := Fintype.ofFinite (activeSet univ (fun (_ : Unit) (y : ℝ) ↦ y) 0)
    refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
    simp only [hcg, smul_eq_mul, mul_one] at hg
    rwa [Fintype.sum_subsingleton _ i] at hg
  · refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2 ⟨⟨by simp, by simp⟩, by simp⟩)
    simpa [hcg] using hw.1.1 () (mem_univ _)
  · have h1 : 0 < y ^ 2 := by positivity
    have h2 : 0 < y ^ 4 := by positivity
    simp only [augmentedLagrangian, nlpLagrangian, Finset.univ_unique, Finset.sum_singleton,
      Pi.zero_apply]
    nlinarith
  · obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧
        s < min (min ε 1) (min (min η (δ / 5)) (1 / (8 * (M + 1)))) :=
      exists_between (by positivity)
    simp only [lt_min_iff] at hs
    obtain ⟨⟨hsε, hs1⟩, ⟨hsη, hsδ⟩, hsM⟩ := hs
    rw [lt_div_iff₀ (by positivity)] at hsM
    have h2 : s ^ 2 ≤ s := by nlinarith
    -- `a = 0` for `μ = 1`, `a = 1` for `μ = 1 + s²`
    obtain ⟨a, ha0, ha1, haS⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 1 + a * s ^ 2 ∈ S := by
      rcases hS with rfl | rfl
      · exact ⟨0, le_rfl, zero_le_one, by simp⟩
      · exact ⟨1, zero_le_one, le_rfl, by constructor <;> nlinarith [pow_pos hs0 2]⟩
    have h3 : s ^ 3 ≤ s := by nlinarith
    have h4 : (M + 1) * s ^ 2 ≤ (M + 1) * s := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h6 : 0 < s ^ 3 := by positivity
    have hμ1 : 1 ≤ 1 + a * s ^ 2 := by nlinarith [mul_nonneg ha0 (sq_nonneg s)]
    have hl5 : (4 + a) * s ^ 3 ≤ 5 * s ^ 3 := by nlinarith
    have hl0 : 0 < (4 + a) * s ^ 3 := by positivity
    have h5 : M * (5 * s ^ 3) < s - 4 * s ^ 3 := by
      nlinarith [mul_pos hs0 (show 0 < 1 - 5 * ((M + 1) * s ^ 2) by linarith)]
    have hn : ‖(fun _ : Unit ↦ (4 + a) * s ^ 3) - 0‖ = (4 + a) * s ^ 3 := by
      rw [sub_zero, pi_norm_const, Real.norm_of_nonneg hl0.le]
    have h7 : M * ((4 + a) * s ^ 3 / (1 + a * s ^ 2)) < s - 4 * s ^ 3 :=
      (mul_le_mul_of_nonneg_left ((div_le_self hl0.le hμ1).trans hl5) hM.le).trans_lt h5
    refine ⟨1 + a * s ^ 2, haS, fun _ ↦ (4 + a) * s ^ 3, ?_, s, ?_, fun y hy ↦ ?_, ?_, ?_⟩
    · rw [hn]
      nlinarith
    · rwa [mem_ball_zero_iff, Real.norm_of_nonneg hs0.le]
    · have h8 : 0 < (y - s) ^ 2 := by
        have := sub_ne_zero.2 hy
        positivity
      have h9 : 0 < (y - s) ^ 2 * ((y + s) ^ 2 + 2 * s ^ 2 + a * s ^ 2 / 2) := by positivity
      simp only [augmentedLagrangian, nlpLagrangian, Finset.univ_unique, Finset.sum_singleton]
      nlinarith
    · rw [hn, sub_zero, Real.norm_of_nonneg hs0.le]
      linarith
    · have h9 : multiplierUpdate (fun (_ : Unit) (y : ℝ) ↦ y) (fun _ ↦ (4 + a) * s ^ 3)
          (1 + a * s ^ 2) s - 0 = fun _ ↦ -(s - 4 * s ^ 3) := by
        funext i
        simp only [multiplierUpdate, sub_zero]
        ring
      rw [h9, hn, pi_norm_const, norm_neg, Real.norm_of_nonneg (by nlinarith)]
      exact h7

end Example

end ConvexAnalysis
