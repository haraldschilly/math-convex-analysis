/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.AugmentedLagrangian
public import ConvexAnalysis.NewtonLineSearch
public import ConvexAnalysis.TrustRegion
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Sequential quadratic programming

The local SQP method for the equality-constrained problem `min f` subject to `c i = 0`
[NW, Chapter 18][NW]: the KKT matrix and its nonsingularity, the equivalence of the Newton step
on the KKT system with the quadratic subproblem, local quadratic convergence of the method
(Theorem 18.4), the `ℓ₁` merit function along the SQP step (Theorem 18.2), and the projected
Dennis–Moré characterization of superlinear convergence of quasi-Newton SQP methods
(Theorem 18.5).

## Main definitions

* `ConvexAnalysis.kktMatrix B a`: the KKT matrix `[[B, -Aᵀ], [A, 0]]` on `H × ℝ^ι`
  [NW, (18.6)][NW], with the constraint gradients `a i` as the rows of `A`.
* `ConvexAnalysis.kktMap f' c c'`: the KKT map `F(x, λ) = (∇f x - ∑ i, λ i ∇c i x, c x)`
  [NW, (18.3)][NW]; `ConvexAnalysis.kktJacobian Hf Hc c'`: its Jacobian [NW, (18.4)][NW].
* `ConvexAnalysis.nullSpaceProj a`: the orthogonal projection `P = I - Aᵀ (A Aᵀ)⁻¹ A` onto the
  null space of the constraint gradients [NW, Section 18.7][NW].

## Main statements

* `ConvexAnalysis.isInvertible_kktMatrix`: **the KKT matrix is nonsingular** under LICQ and
  positive definiteness of `B` on the null space [NW, Lemma 16.1][NW] (finite dimension);
  `ConvexAnalysis.kktMatrix_injective` in any inner product space;
  `ConvexAnalysis.linearIndependent_of_injective_kktMatrix`: LICQ is necessary.
* `ConvexAnalysis.isMinOn_quadraticModel_of_kktMatrix`,
  `ConvexAnalysis.eq_of_kktMatrix_of_quadraticModel_le`,
  `ConvexAnalysis.IsLocalMinOn.exists_kktMatrix_eq`: **the Newton–KKT system (18.9) and the
  subproblem (18.7) have the same solutions** (with multipliers), and the solution is unique
  under the conditions of Lemma 16.1 [NW, Theorem 16.2][NW].
* `ConvexAnalysis.hasFDerivAt_kktMap`, `ConvexAnalysis.kktJacobian_apply_sub_eq_neg_iff`: the
  derivative of the KKT map is the KKT matrix, and Newton's step on `F = 0` is the SQP step.
* `ConvexAnalysis.sqp_quadratic`, `ConvexAnalysis.kktMap_newtonSeq_quadratic`: **local
  quadratic convergence of the Newton–KKT iteration** (18.9) (Algorithm 18.1 with the subproblem
  replaced by its first-order conditions) [NW, Theorem 18.4][NW] at a KKT point with a
  nonsingular KKT matrix; `ConvexAnalysis.IsKKTPoint.sqp_quadratic`: under Assumptions 18.2, in
  the notions of `ConvexAnalysis.NonlinearProgramming`, with each step the unique solution of the
  quadratic program (18.7).
* `ConvexAnalysis.sqp_hasDerivAt_l1Penalty`: **the directional derivative of the `ℓ₁` merit
  function along the SQP step** (18.29) and the bound (18.30) [NW, Theorem 18.2][NW];
  `ConvexAnalysis.inner_sub_mul_sum_abs_neg_of_kktMatrix`: descent for positive definite `B` and
  `μ ≥ ‖λ‖∞`; `ConvexAnalysis.inner_sub_mul_sum_abs_neg_of_kktMatrix_of_eq_zero`: descent at
  feasible points for a positive definite reduced Hessian;
  `ConvexAnalysis.exists_inner_sub_mul_sum_abs_neg`: descent for a positive definite reduced
  Hessian when `μ - ‖λ‖∞` exceeds a multiple of `‖c‖₁`.
* `ConvexAnalysis.not_forall_l1Penalty_lt_of_reducedHessian`: **NW's remark after Theorem 18.2
  is false as literally stated**: a positive definite reduced Hessian and `μ > ‖λ_{k+1}‖∞` do not
  make the SQP step a descent direction for `φ₁`, also under LICQ and for symmetric `B`.
* `ConvexAnalysis.sqp_isLittleO_sub_iff_nullSpaceProj`: **the projected Dennis–Moré
  characterization** of superlinear convergence of quasi-Newton SQP [NW, Theorem 18.5][NW]
  ([BoggsTolleWang1982]); `ConvexAnalysis.sqp_isLittleO_sub_iff_exists`: the form with
  multipliers; `ConvexAnalysis.sqp_isLittleO_sub_sum_of_isLittleO_sub`,
  `ConvexAnalysis.sqp_isLittleO_sub_of_isLittleO_sub_sum`: the two directions.

* `ConvexAnalysis.IsKKTPoint.eventually_lt_of_hasGradientAt`: the second-order sufficient
  conditions with gradients `f'`, `c' i` and Hessians `Hf`, `Hc i`, with inequality constraints.

## Implementation notes

* The setting is that of `ConvexAnalysis.NonlinearProgramming` with only equality constraints:
  finitely many `c : ι → H → ℝ` on a real inner product space `H` (complete where gradients
  enter through `HasGradientAt`), multipliers `λ : ι → ℝ`, and pairs `(x, λ)` in `H × (ι → ℝ)`
  with its sup norm, a Banach space, which is all Newton's method needs. As in
  `ConvexAnalysis.NewtonLineSearch`, gradients are maps `f'`, `c' i` and Hessians maps `Hf`,
  `Hc i` with `HasFDerivAt f' (Hf x) x`; the Hessian of the Lagrangian is
  `∇²ₓₓL(x, λ) = Hf x - ∑ i, λ i • Hc i x`, and
  `ConvexAnalysis.fderiv_fderiv_nlpLagrangian_apply_eq` identifies it with the form
  `fderiv ℝ (fderiv ℝ L) x w w` of the second-order conditions.
* Nonsingularity of the KKT matrix is proved in finite dimension (`ProperSpace`; injective
  endomorphisms are bijective); in infinite dimension it would need coercivity on the null space.
* Theorem 18.4 is derived, as NW say, from Newton's method for equations, their Theorem 11.2,
  in the form `ConvexAnalysis.exists_forall_newtonSeq_quadratic` (`NewtonLineSearch.lean`), with
  the Lipschitz Jacobian from Assumption 18.2 (a) (`ConvexAnalysis.exists_lipschitz_kktJacobian`).
  `ConvexAnalysis.sqp_quadratic` treats the Newton–KKT iteration: a run is any pair of sequences
  whose steps and multipliers solve (18.9) with the exact Hessian, and every run from near
  `(x⋆, λ⋆)` is the sequence of Newton iterates. Here only a nonsingular KKT matrix at
  `(x⋆, λ⋆)` is needed (LICQ is necessary for it, the second-order conditions are not), so the
  iteration also converges to constrained local maximizers; this is the textbook Newton argument.
  Algorithm 18.1 as stated solves the quadratic program (18.7), which has a minimizer only if the
  reduced Hessian is positive semidefinite; for a nonsingular KKT matrix this holds near
  `(x⋆, λ⋆)` iff the second-order sufficient conditions hold, so for the algorithm with (18.7)
  NW's assumptions are the right ones. `ConvexAnalysis.IsKKTPoint.sqp_quadratic` proves, under
  them, that each step is the unique solution of (18.7): the Hessians are symmetric (Schwarz,
  `ConvexAnalysis.isSymmetric_of_hasFDerivAt_gradient`) and the reduced Hessian stays positive
  definite near `(x⋆, λ⋆)` (`ConvexAnalysis.eventually_forall_inner_pos`, from Finsler's lemma).
  NW's assumption of a local solution is redundant (`ConvexAnalysis.IsKKTPoint.eventually_lt`).
* The subproblem (18.7) uses the model `ConvexAnalysis.quadraticModel` of the trust-region
  methods, with symmetric `B`; the converse direction (a local solution of the subproblem solves
  (18.9)) is the KKT theorem for affine constraints,
  `ConvexAnalysis.IsLocalMinOn.exists_isKKTPoint_of_linearCQAt`.
* Theorem 18.2: the directional derivative exists as a two-sided derivative of
  `t ↦ φ₁(x + t p; μ)` at `0`; only differentiability of `f` and the `c i` at `x` is used (NW's
  proof bounds second derivatives), and the bound (18.30) holds for any `B` in (18.9). NW remark
  after the theorem that `p k` is a descent direction if `∇²ₓₓL k` is positive definite and
  `μ > ‖λ_{k+1}‖∞` (18.32), and add in parentheses that "a more detailed analysis shows that this
  assumption on `∇²ₓₓL k` can be relaxed; we need only the reduced Hessian `Z kᵀ ∇²ₓₓL k Z k` to
  be positive definite". Read literally, together with (18.32), this is false
  (`ConvexAnalysis.not_forall_l1Penalty_lt_of_reducedHessian`, on `ℝ²` with a nontrivial null
  space, under LICQ and with symmetric `B`): the range-space component of `p k` can carry
  negative curvature larger than `(μ - ‖λ_{k+1}‖∞) ‖c k‖₁`, at points arbitrarily close to the
  solution when the margin is small. The true statement, presumably NW's "more detailed
  analysis": with `⟪B w, w⟫ ≥ m ‖w‖²` on the null space and `‖B‖ ≤ β`, splitting
  `p = p_Z + p_Y` gives `‖p_Y‖ ≤ κ ‖c‖₁` and `-⟪B p, p⟫ ≤ (β² / m + β) κ² ‖c‖₁²`, so `p k` is a
  descent direction once `μ - ‖λ_{k+1}‖∞ > K ‖c k‖₁`
  (`ConvexAnalysis.exists_inner_sub_mul_sum_abs_le`,
  `ConvexAnalysis.exists_inner_sub_mul_sum_abs_neg`); a fixed margin suffices near feasibility,
  and at feasible iterates no margin is needed.
* Theorem 18.5: NW state it without proof and attribute it to Boggs, Tolle and Wang. The proof
  here expands around `x⋆` with `e k = x k - x⋆`, `s k = x (k + 1) - x k` and
  `G = ∇ₓL(·, λ⋆)`: the first row of (18.9) gives
  `(B k - ∇²ₓₓL⋆) s k - A kᵀ (λ (k + 1) - λ⋆) = -(G (x k) - ∇²ₓₓL⋆ e k) - ∇²ₓₓL⋆ e (k + 1)`, the
  second `⟪∇c i (x k), e (k + 1)⟫ = o(‖e k‖)`. Necessity needs only `G (x k) - ∇²ₓₓL⋆ e k =
  o(‖e k‖)` and `e k = O(‖s k‖)`; for sufficiency the KKT matrices
  `[[∇²ₓₓL⋆, -A kᵀ], [A k, 0]]` are uniformly invertible near `x⋆`
  (`ConvexAnalysis.exists_eventually_norm_le_of_tendsto`), which gives
  `e (k + 1) = o(‖e (k + 1)‖ + ‖e k‖)`, that is, superlinear convergence. NW assume Assumptions
  18.2; here `G` and the `c i` are only differentiable at `x⋆` (no second-order conditions, no
  Lipschitz second derivatives), the vectors `c' i (x k)` in the iteration need only be
  continuous at `x⋆` (an approximate Jacobian), the multipliers `λ k` do not enter the step, the
  `B k` need not be bounded, and `H` is any real inner product space. `‖P k v‖` is the distance
  from `v` to the span of the `∇c i (x k)` (`ConvexAnalysis.norm_nullSpaceProj_apply_le_sub`,
  `ConvexAnalysis.exists_sum_eq_sub_nullSpaceProj`), which gives the equivalence of (18.63) with
  the form with multipliers.
* The inequality-constrained subproblem (18.11) is treated in `ConvexAnalysis.LineSearchSQP`, its
  local theory (Theorem 18.1, Robinson's active-set identification, and local convergence with
  inequality constraints) in `ConvexAnalysis.ActiveSetIdentification`.
* Left out: Theorem 18.6 (BFGS SQP without damping, (18.16) with `r k = y k`, under a positive
  definite `∇²ₓₓL⋆`, without proof in NW; NW print "with `r k = s k`", evidently a misprint for `r k
  = y k`, and mention the damped update of Procedure 18.2 only afterwards, with an R-superlinear
  rate and no theorem) and Theorem 18.7 (two-step superlinear convergence of reduced-Hessian
  methods, without proof in NW); the practical algorithms of Sections 18.2–18.6 (trust-region SQP,
  SLQP, reduced-Hessian and null-space methods). Theorem 18.3 (global convergence of line search
  SQP) is in `ConvexAnalysis.LineSearchSQP`, the second-order correction in
  `ConvexAnalysis.MeritFunctions`.
* Mathlib has Newton's method only for polynomials (`Polynomial.newtonMap`) and no SQP method,
  KKT matrix or merit function; no open Mathlib PR covers them (searched on 2026-12-03 for SQP,
  sequential quadratic, KKT matrix, saddle point matrix, Newton KKT, Lagrange-Newton, Dennis More,
  merit function). optlib has no SQP method (its `Optlib/Optimality/Constrained_Problem.lean`
  treats optimality conditions). ReasBook's formalization of [Sun–Yuan][SunYuan2006] (branch
  v4.30.0) states the Lagrange–Newton method and its quadratic and superlinear convergence in its
  Chapter 12 (Theorems 12.1.4, 12.1.6, 12.3.3, Corollary 12.3.4), there with `sorry` in the main
  theorems; its later branch `book/optimization-lean432` has complete proofs, partly with added
  hypotheses (read on 2026-12-26, not built). Nothing is adapted.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Chapter 18
  ((18.3)–(18.9), (18.16), (18.27)–(18.33), (18.63), Algorithm 18.1, Procedure 18.2,
  Assumptions 18.1, 18.2, Theorems 18.2, 18.4–18.6), Lemma 16.1, Theorem 16.2, Theorem 11.2.
* [P. T. Boggs, J. W. Tolle, P. Wang, *On the local convergence of quasi-Newton methods for
  constrained optimization*][BoggsTolleWang1982], SIAM J. Control Optim. 20 (1982), 161–171.
* [W. Sun, Y.-X. Yuan, *Optimization Theory and Methods: Nonlinear Programming*][SunYuan2006],
  Springer, 2006, Chapter 12.

## Tags

sequential quadratic programming, SQP, KKT matrix, Newton's method, Lagrange–Newton method,
quadratic convergence, merit function, exact penalty, quasi-Newton, Dennis–Moré, superlinear
convergence
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### The KKT matrix -/

section KKTMatrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {B B' : H →L[ℝ] H} {a a' : ι → H}

/-- The **KKT matrix** `[[B, -Aᵀ], [A, 0]]` of [NW, (18.4), (18.6)][NW] on `H × ℝ^ι`, for a
(model) Hessian `B` and constraint gradients `a i` (the rows of `A`):
`(p, q) ↦ (B p - ∑ i, q i • a i, (⟪a i, p⟫)ᵢ)`. -/
noncomputable def kktMatrix (B : H →L[ℝ] H) (a : ι → H) :
    (H × (ι → ℝ)) →L[ℝ] (H × (ι → ℝ)) :=
  (B.comp (.fst ℝ H (ι → ℝ)) -
      ∑ i, ((ContinuousLinearMap.proj i).comp (.snd ℝ H (ι → ℝ))).smulRight (a i)).prod
    (ContinuousLinearMap.pi fun i ↦ (innerSL ℝ (a i)).comp (.fst ℝ H (ι → ℝ)))

/-- `[[B, -Aᵀ], [A, 0]] (p, q) = (B p - ∑ i, q i • a i, (⟪a i, p⟫)ᵢ)`. -/
@[simp]
theorem kktMatrix_apply (z : H × (ι → ℝ)) :
    kktMatrix B a z = (B z.1 - ∑ i, z.2 i • a i, fun i ↦ ⟪a i, z.1⟫_ℝ) := by
  simp [kktMatrix]

/-- The KKT matrix is linear in `(B, a)`. -/
theorem kktMatrix_sub : kktMatrix (B - B') (a - a') = kktMatrix B a - kktMatrix B' a' := by
  refine ContinuousLinearMap.ext fun z ↦ Prod.ext ?_ ?_
  · simp only [kktMatrix_apply, sub_apply, Pi.sub_apply, smul_sub,
      Finset.sum_sub_distrib, Prod.fst_sub]
    abel
  · funext i
    simp [inner_sub_left]

/-- `‖[[B, -Aᵀ], [A, 0]]‖ ≤ ‖B‖ + ∑ i, ‖a i‖` (with the sup norms of `H × ℝ^ι` and `ℝ^ι`). -/
theorem norm_kktMatrix_le : ‖kktMatrix B a‖ ≤ ‖B‖ + ∑ i, ‖a i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ∀ i, ‖z.2 i‖ ≤ ‖z‖ := fun i ↦ (norm_le_pi_norm z.2 i).trans (norm_snd_le z)
  rw [kktMatrix_apply, Prod.norm_def, max_le_iff]
  constructor
  · calc ‖B z.1 - ∑ i, z.2 i • a i‖ ≤ ‖B z.1‖ + ∑ i, ‖z.2 i • a i‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ ‖B‖ * ‖z‖ + ∑ i, ‖z‖ * ‖a i‖ := by
          gcongr with i
          · exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
          · rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (h2 i) (norm_nonneg _)
      _ = (‖B‖ + ∑ i, ‖a i‖) * ‖z‖ := by rw [← Finset.mul_sum]; ring
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    calc ‖⟪a i, z.1⟫_ℝ‖ ≤ ‖a i‖ * ‖z.1‖ := by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      _ ≤ (∑ j, ‖a j‖) * ‖z‖ := mul_le_mul
          (Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j)) (Finset.mem_univ i)) h1
          (norm_nonneg _) (by positivity)
      _ ≤ (‖B‖ + ∑ i, ‖a i‖) * ‖z‖ := by
          gcongr
          exact le_add_of_nonneg_left (norm_nonneg _)

/-- **The KKT matrix is injective** under LICQ (linearly independent `a i`) and positive
definiteness of `B` on the null space `{w | ⟪a i, w⟫ = 0 for all i}` (Assumptions 18.1 of
[NW][NW]). -/
theorem kktMatrix_injective (ha : LinearIndependent ℝ a)
    (hB : ∀ w, (∀ i, ⟪a i, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪B w, w⟫_ℝ) :
    Function.Injective (kktMatrix B a) := by
  refine (injective_iff_map_eq_zero (kktMatrix B a)).2 fun z hz ↦ ?_
  have hz' := hz
  simp only [kktMatrix_apply, Prod.mk_eq_zero] at hz'
  obtain ⟨h1, h2⟩ := hz'
  have hA : ∀ i, ⟪a i, z.1⟫_ℝ = 0 := fun i ↦ congrFun h2 i
  have hBz : B z.1 = ∑ i, z.2 i • a i := sub_eq_zero.1 h1
  have hz1 : z.1 = 0 := by
    by_contra hne
    have := hB z.1 hA hne
    rw [hBz, sum_inner] at this
    simp [inner_smul_left, hA] at this
  rw [hz1, map_zero, eq_comm] at hBz
  have hz2 : z.2 = 0 := funext (Fintype.linearIndependent_iff.1 ha z.2 hBz)
  exact Prod.ext hz1 hz2

/-- **The KKT matrix is nonsingular** [NW, Lemma 16.1][NW]: in finite dimension, under LICQ and
positive definiteness of `B` on the null space of the constraint gradients, the KKT matrix is
invertible. -/
theorem isInvertible_kktMatrix [ProperSpace H] (ha : LinearIndependent ℝ a)
    (hB : ∀ w, (∀ i, ⟪a i, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪B w, w⟫_ℝ) :
    (kktMatrix B a).IsInvertible :=
  haveI : FiniteDimensional ℝ H := .of_locallyCompactSpace ℝ
  ⟨(LinearEquiv.ofInjectiveEndo (kktMatrix B a : _ →ₗ[ℝ] _)
    (kktMatrix_injective ha hB)).toContinuousLinearEquiv, rfl⟩

/-- LICQ is necessary: if the KKT matrix is injective, the `a i` are linearly independent. -/
theorem linearIndependent_of_injective_kktMatrix (h : Function.Injective (kktMatrix B a)) :
    LinearIndependent ℝ a := by
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  have : kktMatrix B a (0, -g) = kktMatrix B a 0 := by
    simp [hg]
  have := congrArg (fun z : H × (ι → ℝ) ↦ z.2 i) (h this)
  simpa using this

/-- The KKT matrix depends continuously on `(B, a)`. -/
theorem tendsto_kktMatrix {α : Type*} {l : Filter α} {B : α → H →L[ℝ] H} {B₀ : H →L[ℝ] H}
    {a : α → ι → H} {a₀ : ι → H} (hB : Tendsto B l (𝓝 B₀))
    (ha : ∀ i, Tendsto (fun x ↦ a x i) l (𝓝 (a₀ i))) :
    Tendsto (fun x ↦ kktMatrix (B x) (a x)) l (𝓝 (kktMatrix B₀ a₀)) := by
  refine (tendsto_iff_norm_sub_tendsto_zero (b := kktMatrix B₀ a₀)).2 ?_
  have h1 : Tendsto (fun x ↦ ‖B x - B₀‖ + ∑ i, ‖a x i - a₀ i‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hB).add
      (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_iff_norm_sub_tendsto_zero.1 (ha i))
  refine squeeze_zero (fun x ↦ norm_nonneg (kktMatrix (B x) (a x) - kktMatrix B₀ a₀))
    (fun x ↦ ?_) h1
  rw [← kktMatrix_sub]
  exact norm_kktMatrix_le

end KKTMatrix

/-! ### The SQP subproblem -/

section Subproblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {B : H →L[ℝ] H} {a : ι → H} {g p : H} {cx l : ι → ℝ} {fk : ℝ}

/-- On the feasible set of the linearized constraints `⟪a i, p'⟫ + c i = 0`, the model
`m (p') = f_k + ⟪g, p'⟫ + ⟪B p', p'⟫ / 2` of [NW, (18.7)][NW] (the trust-region model
`ConvexAnalysis.quadraticModel`) differs from its value at a solution `(p, l)` of the
Newton–KKT system (18.9) by `⟪B (p' - p), p' - p⟫ / 2`, for symmetric `B`. -/
theorem quadraticModel_eq_add_of_kktMatrix (hBs : (B : H →ₗ[ℝ] H).IsSymmetric)
    (h : kktMatrix B a (p, l) = (-g, -cx)) {p' : H} (hp' : ∀ i, ⟪a i, p'⟫_ℝ + cx i = 0) :
    quadraticModel fk g B p' = quadraticModel fk g B p + ⟪B (p' - p), p' - p⟫_ℝ / 2 := by
  simp only [kktMatrix_apply, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hgB : g + B p = ∑ i, l i • a i := by
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    abel
  have hw : ∀ i, ⟪a i, p' - p⟫_ℝ = 0 := fun i ↦ by
    rw [inner_sub_right, congrFun h2 i]
    have := hp' i
    simp only [Pi.neg_apply]
    linarith
  have := quadraticModel_add (c := fk) (g := g) hBs p (p' - p)
  rw [add_sub_cancel] at this
  rw [this, hgB, sum_inner]
  simp [inner_smul_left, hw]

/-- **A solution of the Newton–KKT system solves the SQP subproblem** [NW, (18.7)–(18.9)][NW]: if
`(p, l)` solves (18.9), `B p - ∑ i, l i • a i = -g`, `⟪a i, p⟫ = -c i`, and the symmetric `B` is
positive semidefinite on the null space of the `a i`, then `p` minimizes the model
`f_k + ⟪g, p'⟫ + ⟪B p', p'⟫ / 2` subject to `⟪a i, p'⟫ + c i = 0`. -/
theorem isMinOn_quadraticModel_of_kktMatrix (hBs : (B : H →ₗ[ℝ] H).IsSymmetric)
    (hB : ∀ w, (∀ i, ⟪a i, w⟫_ℝ = 0) → 0 ≤ ⟪B w, w⟫_ℝ)
    (h : kktMatrix B a (p, l) = (-g, -cx)) :
    IsMinOn (quadraticModel fk g B) {p' | ∀ i, ⟪a i, p'⟫_ℝ + cx i = 0} p := by
  have h2 : ∀ i, ⟪a i, p⟫_ℝ = -cx i := fun i ↦ by
    simpa using congrArg (fun z : H × (ι → ℝ) ↦ z.2 i) h
  refine isMinOn_iff.2 fun p' hp' ↦ ?_
  rw [quadraticModel_eq_add_of_kktMatrix hBs h hp']
  have : 0 ≤ ⟪B (p' - p), p' - p⟫_ℝ := hB _ fun i ↦ by
    rw [inner_sub_right, h2 i]
    have := hp' i
    linarith
  linarith

/-- **The SQP subproblem has a unique solution** [NW, Theorem 16.2][NW]: if `(p, l)` solves the
Newton–KKT system (18.9) and the symmetric `B` is positive definite on the null space of the
`a i`, every feasible `p'` of the subproblem with a model value `≤` that of `p` is `p`. -/
theorem eq_of_kktMatrix_of_quadraticModel_le (hBs : (B : H →ₗ[ℝ] H).IsSymmetric)
    (hB : ∀ w, (∀ i, ⟪a i, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪B w, w⟫_ℝ)
    (h : kktMatrix B a (p, l) = (-g, -cx)) {p' : H} (hp' : ∀ i, ⟪a i, p'⟫_ℝ + cx i = 0)
    (hle : quadraticModel fk g B p' ≤ quadraticModel fk g B p) : p' = p := by
  have h2 : ∀ i, ⟪a i, p⟫_ℝ = -cx i := fun i ↦ by
    simpa using congrArg (fun z : H × (ι → ℝ) ↦ z.2 i) h
  rw [quadraticModel_eq_add_of_kktMatrix hBs h hp'] at hle
  by_contra hne
  have := hB (p' - p) (fun i ↦ by rw [inner_sub_right, h2 i]; have := hp' i; linarith)
    (sub_ne_zero.2 hne)
  linarith

/-- **A solution of the SQP subproblem solves the Newton–KKT system** [NW, (18.8)][NW]: if `p` is a
local minimizer of the model `f_k + ⟪g, p'⟫ + ⟪B p', p'⟫ / 2` (symmetric `B`) subject to
`⟪a i, p'⟫ + c i = 0`, there are multipliers `l` with `B p - ∑ i, l i • a i = -g` and
`⟪a i, p⟫ = -c i`. The constraints are affine, so no constraint qualification is needed
(`ConvexAnalysis.IsLocalMinOn.exists_isKKTPoint_of_linearCQAt`). -/
theorem IsLocalMinOn.exists_kktMatrix_eq [CompleteSpace H] (hBs : (B : H →ₗ[ℝ] H).IsSymmetric)
    (h : IsLocalMinOn (quadraticModel fk g B) {p' | ∀ i, ⟪a i, p'⟫_ℝ + cx i = 0} p)
    (hp : ∀ i, ⟪a i, p⟫_ℝ + cx i = 0) : ∃ l, kktMatrix B a (p, l) = (-g, -cx) := by
  set cq : ι → H → ℝ := fun i y ↦ ⟪a i, y⟫_ℝ + cx i
  have hset : feasibleSet univ cq = {p' | ∀ i, ⟪a i, p'⟫_ℝ + cx i = 0} := by
    ext y
    simp [feasibleSet, cq]
  have hgr : ∀ i y, HasGradientAt (cq i) (a i) y := fun i ↦
    hasGradientAt_of_forall_eq_inner_add fun _ ↦ rfl
  rw [← hset] at h
  obtain ⟨l, hl⟩ := IsLocalMinOn.exists_isKKTPoint_of_linearCQAt h
    (by rw [hset]; exact hp) (hasGradientAt_quadraticModel hBs p).differentiableAt
    (fun i _ ↦ ⟨a i, cx i, fun _ ↦ rfl⟩)
    (fun i hi ↦ absurd (Or.inl (mem_univ i)) hi)
  refine ⟨l, ?_⟩
  have hg := hl.gradient_eq
  rw [(hasGradientAt_quadraticModel hBs p).gradient] at hg
  simp only [(hgr _ _).gradient] at hg
  rw [kktMatrix_apply]
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp only
    rw [← hg]
    abel
  · simp only [Pi.neg_apply]
    linarith [hp i]

end Subproblem

/-! ### Newton's method on the KKT system -/

section KKTMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {Hf : H → H →L[ℝ] H}
  {Hc : ι → H → H →L[ℝ] H}

/-- The **KKT map** `F(x, λ) = (∇f x - ∑ i, λ i ∇c i x, c x)` of the equality-constrained problem
`min f` subject to `c i = 0` [NW, (18.3)][NW], with the gradient `f'` of `f` and the gradients
`c'` of the constraints. Its zeros are the KKT points. -/
noncomputable def kktMap (f' : H → H) (c : ι → H → ℝ) (c' : ι → H → H)
    (z : H × (ι → ℝ)) : H × (ι → ℝ) :=
  (f' z.1 - ∑ i, z.2 i • c' i z.1, fun i ↦ c i z.1)

/-- The **Jacobian of the KKT map** [NW, (18.4)][NW]: the KKT matrix with the Hessian of the
Lagrangian `∇²ₓₓL(x, λ) = Hf x - ∑ i, λ i • Hc i x` (`Hf`, `Hc i` the derivatives of `f'`, `c' i`)
and the constraint gradients at `x`. -/
noncomputable def kktJacobian (Hf : H → H →L[ℝ] H) (Hc : ι → H → H →L[ℝ] H)
    (c' : ι → H → H) (z : H × (ι → ℝ)) : (H × (ι → ℝ)) →L[ℝ] (H × (ι → ℝ)) :=
  kktMatrix (Hf z.1 - ∑ i, z.2 i • Hc i z.1) fun i ↦ c' i z.1

/-- The KKT map vanishes at `(x, λ)` iff `∇f x = ∑ i, λ i ∇c i x` and `c x = 0`. -/
theorem kktMap_eq_zero_iff {z : H × (ι → ℝ)} :
    kktMap f' c c' z = 0 ↔ f' z.1 = ∑ i, z.2 i • c' i z.1 ∧ ∀ i, c i z.1 = 0 := by
  simp [kktMap, Prod.ext_iff, sub_eq_zero, funext_iff]

/-- **Newton's step on the KKT system is the SQP step** [NW, (18.6), (18.9)][NW]: the Newton
equation `F'(z) (z' - z) = -F(z)` for `z = (x, λ)`, `z' = (x', λ')` is the system (18.9) for the
step `x' - x` and the new multipliers `λ'`. -/
theorem kktJacobian_apply_sub_eq_neg_iff {z z' : H × (ι → ℝ)} :
    kktJacobian Hf Hc c' z (z' - z) = -kktMap f' c c' z ↔
      kktMatrix (Hf z.1 - ∑ i, z.2 i • Hc i z.1) (fun i ↦ c' i z.1) (z'.1 - z.1, z'.2) =
        (-f' z.1, fun i ↦ -c i z.1) := by
  simp only [kktJacobian, kktMap, kktMatrix_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Prod.neg_mk, Prod.mk.injEq]
  refine and_congr ?_ Iff.rfl
  rw [← sub_eq_zero, ← sub_eq_zero (a := _ - ∑ i, z'.2 i • c' i z.1)]
  have : ∀ v : H, v - ∑ i, (z'.2 i - z.2 i) • c' i z.1 - -(f' z.1 - ∑ i, z.2 i • c' i z.1) =
      v - ∑ i, z'.2 i • c' i z.1 - -f' z.1 := fun v ↦ by
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  rw [this]

variable [CompleteSpace H]

/-- **The derivative of the KKT map** is the KKT matrix [NW, (18.4)][NW]: if `f'` and the `c' i`
have the derivatives `Hf x`, `Hc i x` at `x` and `c' i x` is the gradient of `c i` at `x`, the
KKT map has the derivative `kktJacobian Hf Hc c' (x, λ)` at `(x, λ)`. -/
theorem hasFDerivAt_kktMap {z : H × (ι → ℝ)} (hf : HasFDerivAt f' (Hf z.1) z.1)
    (hc : ∀ i, HasGradientAt (c i) (c' i z.1) z.1)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i z.1) z.1) :
    HasFDerivAt (kktMap f' c c') (kktJacobian Hf Hc c' z) z := by
  have h1 : HasFDerivAt (fun z : H × (ι → ℝ) ↦ f' z.1)
      ((Hf z.1).comp (.fst ℝ H (ι → ℝ))) z := hf.comp z hasFDerivAt_fst
  have h2 : ∀ i, HasFDerivAt (fun z : H × (ι → ℝ) ↦ z.2 i • c' i z.1)
      (z.2 i • (Hc i z.1).comp (.fst ℝ H (ι → ℝ)) +
        ((ContinuousLinearMap.proj i).comp (.snd ℝ H (ι → ℝ))).smulRight (c' i z.1)) z :=
    fun i ↦ ((hasFDerivAt_apply i z.2).comp z hasFDerivAt_snd).smul
      ((hc' i).comp z hasFDerivAt_fst)
  have h3 : HasFDerivAt (fun z : H × (ι → ℝ) ↦ fun i ↦ c i z.1)
      (ContinuousLinearMap.pi fun i ↦
        (InnerProductSpace.toDual ℝ H (c' i z.1) : H →L[ℝ] ℝ).comp (.fst ℝ H (ι → ℝ))) z :=
    hasFDerivAt_pi.2 fun i ↦ (hasGradientAt_iff_hasFDerivAt.1 (hc i)).comp z hasFDerivAt_fst
  have := (h1.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ h2 i)).prodMk h3
  convert this using 1
  · funext w
    simp [kktMap]
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    refine Prod.ext ?_ ?_
    · simp [kktJacobian, Finset.sum_add_distrib, sub_sub]
    · funext i
      simp [kktJacobian, InnerProductSpace.toDual_apply_apply]

end KKTMap

/-! ### Local quadratic convergence of the local SQP method -/

section LocalSQP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H}
  {Hf : H → H →L[ℝ] H} {Hc : ι → H → H →L[ℝ] H} {xs : H} {lams : ι → ℝ} {r L : ℝ}

omit [CompleteSpace H] in
/-- **The Jacobian of the KKT map is Lipschitz** near `(x⋆, λ⋆)` if the Hessians `Hf`, `Hc i` are
`L`-Lipschitz on `closedBall x⋆ r` and the `Hc i` are the derivatives of the `c' i` there
(Assumption 18.2 (a) of [NW][NW]). -/
theorem exists_lipschitz_kktJacobian
    (hc' : ∀ i, ∀ x ∈ closedBall xs r, HasFDerivAt (c' i) (Hc i x) x)
    (hLf : ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r, ‖Hf x - Hf y‖ ≤ L * ‖x - y‖)
    (hLc : ∀ i, ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r, ‖Hc i x - Hc i y‖ ≤ L * ‖x - y‖) :
    ∃ K, ∀ z ∈ closedBall (xs, lams) r, ∀ w ∈ closedBall (xs, lams) r,
      ‖kktJacobian Hf Hc c' z - kktJacobian Hf Hc c' w‖ ≤ K * ‖z - w‖ := by
  set M := ∑ i, ‖Hc i xs‖ + |L| * |r|
  set Λ := ‖lams‖ + r
  have hM : ∀ i, ∀ y ∈ closedBall xs r, ‖Hc i y‖ ≤ M := fun i y hy ↦ by
    have h1 := hLc i y hy xs (mem_closedBall_self (dist_nonneg.trans hy))
    have h2 : ‖y - xs‖ ≤ |r| := (mem_closedBall_iff_norm.1 hy).trans (le_abs_self r)
    have h3 : ‖Hc i xs‖ ≤ ∑ j, ‖Hc j xs‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (Hc j xs)) (Finset.mem_univ i)
    calc ‖Hc i y‖ ≤ ‖Hc i xs‖ + ‖Hc i y - Hc i xs‖ := norm_le_insert' _ _
      _ ≤ ‖Hc i xs‖ + |L| * |r| := by
          gcongr
          exact h1.trans (mul_le_mul (le_abs_self L) h2 (norm_nonneg _) (abs_nonneg L))
      _ ≤ M := by simp only [M]; linarith
  have hM0 : 0 ≤ M := by positivity
  have hcl : ∀ i, ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r,
      ‖c' i x - c' i y‖ ≤ M * ‖x - y‖ := fun i x hx y hy ↦
    (convex_closedBall xs r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hc' i z hz).hasFDerivWithinAt) (hM i) hy hx
  refine ⟨|L| + ∑ _i : ι, (Λ * |L| + M) + ∑ _i : ι, M, fun z hz w hw ↦ ?_⟩
  have hz1 : z.1 ∈ closedBall xs r := by
    rw [mem_closedBall_iff_norm] at hz ⊢
    exact (norm_fst_le (z - (xs, lams))).trans hz
  have hw1 : w.1 ∈ closedBall xs r := by
    rw [mem_closedBall_iff_norm] at hw ⊢
    exact (norm_fst_le (w - (xs, lams))).trans hw
  have hzl : ∀ i, |z.2 i| ≤ Λ := fun i ↦ by
    have h1 : ‖z.2 - lams‖ ≤ r := (norm_snd_le (z - (xs, lams))).trans
      (mem_closedBall_iff_norm.1 hz)
    calc |z.2 i| = ‖z.2 i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z.2‖ := norm_le_pi_norm z.2 i
      _ ≤ ‖lams‖ + ‖z.2 - lams‖ := norm_le_insert' _ _
      _ ≤ Λ := by simp only [Λ]; linarith
  have hd1 : ‖z.1 - w.1‖ ≤ ‖z - w‖ := norm_fst_le (z - w)
  have hd2 : ∀ i, |z.2 i - w.2 i| ≤ ‖z - w‖ := fun i ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (z.2 - w.2) i).trans (norm_snd_le (z - w))
  have hsub : kktJacobian Hf Hc c' z - kktJacobian Hf Hc c' w =
      kktMatrix ((Hf z.1 - ∑ i, z.2 i • Hc i z.1) - (Hf w.1 - ∑ i, w.2 i • Hc i w.1))
        ((fun i ↦ c' i z.1) - fun i ↦ c' i w.1) := by
    rw [kktMatrix_sub]
    rfl
  rw [hsub]
  refine norm_kktMatrix_le.trans ?_
  have hHL : ‖(Hf z.1 - ∑ i, z.2 i • Hc i z.1) - (Hf w.1 - ∑ i, w.2 i • Hc i w.1)‖ ≤
      (|L| + ∑ _i : ι, (Λ * |L| + M)) * ‖z - w‖ := by
    have e : (Hf z.1 - ∑ i, z.2 i • Hc i z.1) - (Hf w.1 - ∑ i, w.2 i • Hc i w.1) =
        (Hf z.1 - Hf w.1) -
          ∑ i, (z.2 i • (Hc i z.1 - Hc i w.1) + (z.2 i - w.2 i) • Hc i w.1) := by
      simp only [smul_sub, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      abel
    rw [e, add_mul, Finset.sum_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)))
    · exact (hLf _ hz1 _ hw1).trans (mul_le_mul (le_abs_self L) hd1 (norm_nonneg _)
        (abs_nonneg L))
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
      refine add_le_add ?_ ?_
      · calc |z.2 i| * ‖Hc i z.1 - Hc i w.1‖ ≤ Λ * (|L| * ‖z - w‖) :=
              mul_le_mul (hzl i) ((hLc i _ hz1 _ hw1).trans (mul_le_mul (le_abs_self L) hd1
                  (norm_nonneg _) (abs_nonneg L))) (norm_nonneg _)
                ((abs_nonneg _).trans (hzl i))
          _ = Λ * |L| * ‖z - w‖ := by ring
      · calc |z.2 i - w.2 i| * ‖Hc i w.1‖ ≤ ‖z - w‖ * M :=
              mul_le_mul (hd2 i) (hM i _ hw1) (norm_nonneg _) (norm_nonneg _)
          _ = M * ‖z - w‖ := mul_comm _ _
  have hA : ∑ i, ‖((fun i ↦ c' i z.1) - fun i ↦ c' i w.1) i‖ ≤ (∑ _i : ι, M) * ‖z - w‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ (hcl i _ hz1 _ hw1).trans
      (mul_le_mul_of_nonneg_left hd1 hM0)
  calc _ ≤ (|L| + ∑ _i : ι, (Λ * |L| + M)) * ‖z - w‖ + (∑ _i : ι, M) * ‖z - w‖ :=
        add_le_add hHL hA
    _ = _ := by ring

section Hyp

variable (hr : 0 < r) (hf : ∀ x ∈ closedBall xs r, HasFDerivAt f' (Hf x) x)
  (hc : ∀ i, ∀ x ∈ closedBall xs r, HasGradientAt (c i) (c' i x) x)
  (hc' : ∀ i, ∀ x ∈ closedBall xs r, HasFDerivAt (c' i) (Hc i x) x)
  (hLf : ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r, ‖Hf x - Hf y‖ ≤ L * ‖x - y‖)
  (hLc : ∀ i, ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r, ‖Hc i x - Hc i y‖ ≤ L * ‖x - y‖)
  (hstat : f' xs = ∑ i, lams i • c' i xs) (hfeas : ∀ i, c i xs = 0)
  (hK : (kktMatrix (Hf xs - ∑ i, lams i • Hc i xs) fun i ↦ c' i xs).IsInvertible)

include hr hf hc hc' hLf hLc hstat hfeas hK

/-- **Local quadratic convergence of Newton's method on the KKT system** ([NW, Theorem 18.4][NW]
in the form of NW's proof): under the smoothness of Assumption 18.2 (a) (Hessians `Hf`, `Hc i` of
`f` and the `c i`, `L`-Lipschitz on `closedBall x⋆ r`), at a KKT point `(x⋆, λ⋆)` whose KKT matrix
is nonsingular, there are `0 < ρ ≤ r` and `C` such that from every `(x₀, λ₀)` within `ρ` of
`(x⋆, λ⋆)` the Newton iterates of the KKT map stay within `ρ`, are defined, converge to
`(x⋆, λ⋆)` and satisfy `‖z (k + 1) - z⋆‖ ≤ C ‖z k - z⋆‖²`. -/
theorem kktMap_newtonSeq_quadratic :
    ∃ ρ > 0, ρ ≤ r ∧ ∃ C, ∀ z₀ ∈ closedBall (xs, lams) ρ,
      Tendsto (newtonSeq (kktMap f' c c') (kktJacobian Hf Hc c') z₀) atTop (𝓝 (xs, lams)) ∧
      ∀ k, newtonSeq (kktMap f' c c') (kktJacobian Hf Hc c') z₀ k ∈ closedBall (xs, lams) ρ ∧
        (kktJacobian Hf Hc c'
          (newtonSeq (kktMap f' c c') (kktJacobian Hf Hc c') z₀ k)).IsInvertible ∧
        ‖newtonSeq (kktMap f' c c') (kktJacobian Hf Hc c') z₀ (k + 1) - (xs, lams)‖ ≤
          C * ‖newtonSeq (kktMap f' c c') (kktJacobian Hf Hc c') z₀ k - (xs, lams)‖ ^ 2 := by
  obtain ⟨K, hKL⟩ := exists_lipschitz_kktJacobian (lams := lams) hc' hLf hLc
  have hd : ∀ z ∈ closedBall (xs, lams) r, HasFDerivAt (kktMap f' c c')
      (kktJacobian Hf Hc c' z) z := fun z hz ↦ by
    have hz1 : z.1 ∈ closedBall xs r := by
      rw [mem_closedBall_iff_norm] at hz ⊢
      exact (norm_fst_le (z - (xs, lams))).trans hz
    exact hasFDerivAt_kktMap (hf _ hz1) (fun i ↦ hc i _ hz1) fun i ↦ hc' i _ hz1
  have hd' : ∀ z ∈ closedBall (xs, lams) r, HasFDerivWithinAt (kktMap f' c c')
      (kktJacobian Hf Hc c' z) (closedBall (xs, lams) r) z :=
    fun z hz ↦ (hd z hz).hasFDerivWithinAt
  have hF : kktMap f' c c' (xs, lams) = 0 := kktMap_eq_zero_iff.2 ⟨hstat, hfeas⟩
  exact exists_forall_newtonSeq_quadratic hr hF hK hd' hKL

/-- **Local quadratic convergence of the local SQP method** [NW, Theorem 18.4][NW], for the runs
of Algorithm 18.1: under the smoothness of Assumption 18.2 (a) (Hessians `Hf`, `Hc i`,
`L`-Lipschitz on `closedBall x⋆ r`), at a KKT point `(x⋆, λ⋆)` with a nonsingular KKT matrix
(given by LICQ and the second-order sufficient conditions, `ConvexAnalysis.isInvertible_kktMatrix`)
there are `0 < ρ ≤ r` and `C` such that (i) from every `(x₀, λ₀)` within `ρ` of `(x⋆, λ⋆)`
the Newton–KKT iteration (18.9) runs (Algorithm 18.1 with the subproblem (18.7) replaced by its
first-order conditions): there are iterates whose steps `p k = x (k + 1) - x k` and multipliers
`λ (k + 1)` solve (18.9) with the exact Hessian `∇²ₓₓL(x k, λ k)`; and (ii) every such run stays
within `ρ` of `(x⋆, λ⋆)` and converges to it quadratically,
`‖(x (k + 1), λ (k + 1)) - (x⋆, λ⋆)‖ ≤ C ‖(x k, λ k) - (x⋆, λ⋆)‖²`. Here the second-order
conditions are not assumed: the KKT point may be a constrained local maximizer or a saddle point.
For Algorithm 18.1 as stated, with the quadratic program (18.7), they are what is needed: (18.7)
has a minimizer only if the reduced Hessian is positive semidefinite, and for a nonsingular KKT
matrix this holds at all `(x, λ)` near `(x⋆, λ⋆)` iff the second-order sufficient conditions hold;
under them each step is the unique solution of (18.7)
(`ConvexAnalysis.IsKKTPoint.sqp_quadratic`). -/
theorem sqp_quadratic :
    ∃ ρ > 0, ρ ≤ r ∧ ∃ C,
      (∀ z₀ ∈ closedBall (xs, lams) ρ, ∃ (x : ℕ → H) (lam : ℕ → ι → ℝ), (x 0, lam 0) = z₀ ∧
        ∀ k, kktMatrix (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c' i (x k))
          (x (k + 1) - x k, lam (k + 1)) = (-f' (x k), fun i ↦ -c i (x k))) ∧
      ∀ (x : ℕ → H) (lam : ℕ → ι → ℝ), (x 0, lam 0) ∈ closedBall (xs, lams) ρ →
        (∀ k, kktMatrix (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c' i (x k))
          (x (k + 1) - x k, lam (k + 1)) = (-f' (x k), fun i ↦ -c i (x k))) →
        Tendsto (fun k ↦ (x k, lam k)) atTop (𝓝 (xs, lams)) ∧
          ∀ k, (x k, lam k) ∈ closedBall (xs, lams) ρ ∧
            ‖(x (k + 1), lam (k + 1)) - (xs, lams)‖ ≤ C * ‖(x k, lam k) - (xs, lams)‖ ^ 2 := by
  obtain ⟨ρ, hρ, hρr, C, h⟩ := kktMap_newtonSeq_quadratic hr hf hc hc' hLf hLc hstat hfeas hK
  set N := newtonSeq (kktMap f' c c') (kktJacobian Hf Hc c')
  have hstepN : ∀ z₀ ∈ closedBall (xs, lams) ρ, ∀ k,
      kktJacobian Hf Hc c' (N z₀ k) (N z₀ (k + 1) - N z₀ k) = -kktMap f' c c' (N z₀ k) :=
    fun z₀ hz₀ k ↦ by
      simp only [N, newtonSeq_succ]
      exact apply_newtonMap_sub ((h z₀ hz₀).2 k).2.1
  refine ⟨ρ, hρ, hρr, C, fun z₀ hz₀ ↦ ⟨fun k ↦ (N z₀ k).1, fun k ↦ (N z₀ k).2, rfl, fun k ↦ ?_⟩,
    fun x lam h0 hrun ↦ ?_⟩
  · exact kktJacobian_apply_sub_eq_neg_iff.1 (hstepN z₀ hz₀ k)
  -- every run is the Newton sequence
  have heq : ∀ k, (x k, lam k) = N (x 0, lam 0) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hinv := ((h _ h0).2 k).2.1
      have h1 : kktJacobian Hf Hc c' (x k, lam k) ((x (k + 1), lam (k + 1)) - (x k, lam k)) =
          -kktMap f' c c' (x k, lam k) :=
        kktJacobian_apply_sub_eq_neg_iff.2 (hrun k)
      rw [ih] at h1
      rw [show N (x 0, lam 0) (k + 1) = newtonMap (kktMap f' c c') (kktJacobian Hf Hc c')
        (N (x 0, lam 0) k) from newtonSeq_succ k, newtonMap]
      have h2 := congrArg (kktJacobian Hf Hc c' (N (x 0, lam 0) k)).inverse h1
      rw [hinv.inverse_apply_self, map_neg] at h2
      rw [sub_eq_iff_eq_add.1 h2]
      abel
  have hfun : (fun k ↦ (x k, lam k)) = N (x 0, lam 0) := funext heq
  refine ⟨hfun ▸ (h _ h0).1, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [heq k]
    exact ((h _ h0).2 k).1
  · rw [heq k, heq (k + 1)]
    exact ((h _ h0).2 k).2.2

end Hyp

end LocalSQP

/-! ### Theorem 18.4 under Assumptions 18.2 -/

section Assumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H}
  {Hf : H → H →L[ℝ] H} {Hc : ι → H → H →L[ℝ] H} {xs : H} {lams : ι → ℝ} {r L : ℝ}

/-- The Hessian of the Lagrangian in the form of `ConvexAnalysis.NonlinearProgramming`,
`fderiv ℝ (fderiv ℝ L) x w w`, is `⟪(Hf x - ∑ i, λ i • Hc i x) w, w⟫` if `f'`, `c' i` are the
gradients of `f`, `c i` near `x` with derivatives `Hf x`, `Hc i x` at `x`. -/
theorem fderiv_fderiv_nlpLagrangian_apply_eq
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hf : HasFDerivAt f' (Hf xs) xs) (hc' : ∀ i, HasFDerivAt (c' i) (Hc i xs) xs) (w : H) :
    fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w =
      ⟪(Hf xs - ∑ i, lams i • Hc i xs) w, w⟫_ℝ := by
  have hev : fderiv ℝ (nlpLagrangian f c lams) =ᶠ[𝓝 xs]
      fun y ↦ innerSL ℝ (f' y - ∑ i, lams i • c' i y) := by
    filter_upwards [hfg, eventually_all.2 hcg] with y hy hcy
    have h1 := hasGradientAt_iff_hasFDerivAt_innerSL.1 hy
    have h2 := fun i ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1 (hcy i)
    rw [(hasFDerivAt_nlpLagrangian h1.differentiableAt fun i _ ↦ (h2 i).differentiableAt).fderiv,
      h1.fderiv]
    simp only [fun i ↦ (h2 i).fderiv, map_sub, map_sum, map_smul]
  have hd : HasFDerivAt (fun y ↦ innerSL ℝ (f' y - ∑ i, lams i • c' i y))
      ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp (Hf xs - ∑ i, lams i • Hc i xs)) xs := by
    refine (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).hasFDerivAt.comp xs ?_
    exact hf.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hc' i).const_smul (lams i))
  rw [hev.fderiv_eq, hd.fderiv]
  simp [inner_sub_left, sum_inner, inner_smul_left]

end Assumptions

section SufficientConditions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
  {ι : Type*} [Fintype ι] {E : Set ι} {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H}
  {xs : H} {lams : ι → ℝ}

/-- The **second-order sufficient conditions in terms of gradients and Hessians**
[NW, Theorem 12.6][NW]: if `f'`, `c' i` are the gradients of `f`, `c i` near a KKT point `x⋆` and
have the derivatives `Hf`, `Hc i` at `x⋆`, and `⟪(Hf - ∑ i, λ i • Hc i) w, w⟫ > 0` for every
nonzero `w` in the critical cone, then `x⋆` is a strict local solution. This is
`ConvexAnalysis.IsKKTPoint.eventually_lt` with the Hessian of the Lagrangian as an operator on `H`
in place of `fderiv ℝ (fderiv ℝ L) x⋆`. -/
theorem IsKKTPoint.eventually_lt_of_hasGradientAt {Hf : H →L[ℝ] H} {Hc : ι → H →L[ℝ] H}
    (hKKT : IsKKTPoint E f c xs lams)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hf : HasFDerivAt f' Hf xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc : ∀ i, HasFDerivAt (c' i) (Hc i) xs)
    (hpos : ∀ w ∈ criticalCone E c xs lams, w ≠ 0 → 0 < ⟪(Hf - ∑ i, lams i • Hc i) w, w⟫_ℝ) :
    ∀ᶠ y in 𝓝[feasibleSet E c \ {xs}] xs, f xs < f y := by
  have twice : ∀ {g : H → ℝ} {g' : H → H} {G : H →L[ℝ] H},
      (∀ᶠ y in 𝓝 xs, HasGradientAt g (g' y) y) → HasFDerivAt g' G xs →
      (∀ᶠ y in 𝓝 xs, DifferentiableAt ℝ g y) ∧ DifferentiableAt ℝ (fderiv ℝ g) xs :=
    fun {g g' G} hg hG ↦ ⟨hg.mono fun y hy ↦ hy.differentiableAt, by
      have h : (fun y ↦ innerSL ℝ (g' y)) =ᶠ[𝓝 xs] fderiv ℝ g :=
        hg.mono fun y hy ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.1 hy).fderiv.symm
      exact (((innerSL ℝ).hasFDerivAt.comp xs hG).differentiableAt).congr_of_eventuallyEq
        h.symm⟩
  refine hKKT.eventually_lt (twice hfg hf).1 (twice hfg hf).2 (fun i _ ↦ (twice (hcg i) (hc i)).1)
    (fun i _ ↦ (twice (hcg i) (hc i)).2) fun w hw hw0 ↦ ?_
  rw [fderiv_fderiv_nlpLagrangian_apply_eq (Hf := fun _ ↦ Hf) (Hc := fun i _ ↦ Hc i) hfg hcg hf hc]
  exact hpos w hw hw0

end SufficientConditions

section AssumptionsProper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
  {ι : Type*} [Fintype ι] {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H}
  {Hf : H → H →L[ℝ] H} {Hc : ι → H → H →L[ℝ] H} {xs : H} {lams : ι → ℝ} {r L : ℝ}

omit [InnerProductSpace ℝ H] [ProperSpace H] in
/-- A map with `‖g y - g x‖ ≤ L ‖y - x‖` on a ball around `x` is continuous at `x`. -/
theorem continuousAt_of_norm_sub_le {F : Type*} [NormedAddCommGroup F] {g : H → F} {x : H}
    (hr : 0 < r) (h : ∀ y ∈ closedBall x r, ‖g y - g x‖ ≤ L * ‖y - x‖) : ContinuousAt g x := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun y ↦ |L| * ‖y - x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := x))).norm.tendsto x).const_mul |L|
  refine squeeze_zero' (Eventually.of_forall fun y ↦ norm_nonneg _) ?_ ht
  filter_upwards [closedBall_mem_nhds x hr] with y hy
  exact (h y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))

/-- **Positive definiteness on the null space persists**: if `⟪T x₀ w, w⟫ > 0` for all nonzero
`w` with `⟪a x₀ i, w⟫ = 0`, and `T`, `a` are continuous at `x₀`, the same holds for `T x`, `a x`
near `x₀` (in finite dimension, from Finsler's lemma
`ConvexAnalysis.exists_forall_mul_sq_le_add_mul_sum_sq`). -/
theorem eventually_forall_inner_pos {X : Type*} [TopologicalSpace X] {x₀ : X}
    {T : X → H →L[ℝ] H} {a : X → ι → H} (hT : ContinuousAt T x₀)
    (ha : ∀ i, ContinuousAt (fun x ↦ a x i) x₀)
    (hpos : ∀ w, (∀ i, ⟪a x₀ i, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪T x₀ w, w⟫_ℝ) :
    ∀ᶠ x in 𝓝 x₀, ∀ w, (∀ i, ⟪a x i, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪T x w, w⟫_ℝ := by
  obtain ⟨μ, σ, hσ, hF⟩ := exists_forall_mul_sq_le_add_mul_sum_sq
    ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp (T x₀)) (a x₀) fun w hw ha0 ↦ by
      simpa using hpos w ha0 hw
  have hcont : Tendsto (fun x ↦ ‖T x - T x₀‖ + |μ| * ∑ i, ‖a x i - a x₀ i‖ ^ 2) (𝓝 x₀)
      (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ ‖T x - T x₀‖) (𝓝 x₀) (𝓝 0) := by
      simpa using (hT.tendsto.sub_const (T x₀)).norm
    have h2 : Tendsto (fun x ↦ ∑ i, ‖a x i - a x₀ i‖ ^ 2) (𝓝 x₀) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦
        (((ha i).tendsto.sub_const (a x₀ i)).norm).pow 2
    simpa using h1.add (h2.const_mul |μ|)
  filter_upwards [hcont.eventually (gt_mem_nhds hσ)] with x hx w hw hw0
  have h1 := hF w
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply] at h1
  have h2 : ∑ i, ⟪a x₀ i, w⟫_ℝ ^ 2 ≤ (∑ i, ‖a x i - a x₀ i‖ ^ 2) * ‖w‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have e : ⟪a x₀ i, w⟫_ℝ = -⟪a x i - a x₀ i, w⟫_ℝ := by
      rw [inner_sub_left, hw i]
      ring
    rw [e, neg_sq, ← mul_pow]
    have hb := abs_real_inner_le_norm (a x i - a x₀ i) w
    exact sq_le_sq' (by linarith [neg_abs_le ⟪a x i - a x₀ i, w⟫_ℝ]) ((le_abs_self _).trans hb)
  have h3 : ⟪T x₀ w, w⟫_ℝ ≤ ⟪T x w, w⟫_ℝ + ‖T x - T x₀‖ * ‖w‖ ^ 2 := by
    have : ⟪T x₀ w, w⟫_ℝ = ⟪T x w, w⟫_ℝ - ⟪(T x - T x₀) w, w⟫_ℝ := by
      rw [sub_apply, inner_sub_left]
      ring
    rw [this]
    have h4 := (abs_real_inner_le_norm ((T x - T x₀) w) w).trans
      (mul_le_mul_of_nonneg_right ((T x - T x₀).le_opNorm w) (norm_nonneg _))
    nlinarith [neg_abs_le ⟪(T x - T x₀) w, w⟫_ℝ]
  have hS : 0 ≤ ∑ i, ⟪a x₀ i, w⟫_ℝ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h5 : μ * ∑ i, ⟪a x₀ i, w⟫_ℝ ^ 2 ≤ |μ| * ((∑ i, ‖a x i - a x₀ i‖ ^ 2) * ‖w‖ ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self μ) hS).trans
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg μ))
  have hw2 : 0 < ‖w‖ ^ 2 := by positivity
  nlinarith

/-- **Local quadratic convergence of the local SQP method under Assumptions 18.2**
[NW, Theorem 18.4][NW]: in finite dimension, let `(x⋆, λ⋆)` be a KKT point of
`min f` subject to `c i = 0` at which LICQ and the second-order sufficient conditions hold, in the
notions of `ConvexAnalysis.NonlinearProgramming`, and let `f`, `c i` have gradients `f'`, `c' i`
with `L`-Lipschitz derivatives `Hf`, `Hc i` on `closedBall x⋆ r`. Then Algorithm 18.1 runs from
every `(x₀, λ₀)` near `(x⋆, λ⋆)`, every run converges quadratically, and each step
`p k = x (k + 1) - x k` is the unique solution of the quadratic program (18.7),
`min f (x k) + ⟪∇f (x k), p⟫ + ⟪∇²ₓₓL k p, p⟫ / 2` subject to `⟪∇c i (x k), p⟫ + c i (x k) = 0`
(the reduced Hessian stays positive definite near `(x⋆, λ⋆)`,
`ConvexAnalysis.eventually_forall_inner_pos`); conversely a solution of (18.7) gives (18.9) with
some multipliers (`ConvexAnalysis.IsLocalMinOn.exists_kktMatrix_eq`). NW assume moreover that
`x⋆` is a local solution, which the second-order sufficient conditions imply
(`ConvexAnalysis.IsKKTPoint.eventually_lt`). -/
theorem IsKKTPoint.sqp_quadratic
    (hKKT : IsKKTPoint univ f c xs lams) (hLICQ : LICQAt univ c xs)
    (hsosc : ∀ w ∈ criticalCone univ c xs lams, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w)
    (hr : 0 < r) (hfg : ∀ x ∈ closedBall xs r, HasGradientAt f (f' x) x)
    (hf : ∀ x ∈ closedBall xs r, HasFDerivAt f' (Hf x) x)
    (hc : ∀ i, ∀ x ∈ closedBall xs r, HasGradientAt (c i) (c' i x) x)
    (hc' : ∀ i, ∀ x ∈ closedBall xs r, HasFDerivAt (c' i) (Hc i x) x)
    (hLf : ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r, ‖Hf x - Hf y‖ ≤ L * ‖x - y‖)
    (hLc : ∀ i, ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r,
      ‖Hc i x - Hc i y‖ ≤ L * ‖x - y‖) :
    ∃ ρ > 0, ∃ C,
      (∀ z₀ ∈ closedBall (xs, lams) ρ, ∃ (x : ℕ → H) (lam : ℕ → ι → ℝ), (x 0, lam 0) = z₀ ∧
        ∀ k, kktMatrix (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c' i (x k))
          (x (k + 1) - x k, lam (k + 1)) = (-f' (x k), fun i ↦ -c i (x k))) ∧
      ∀ (x : ℕ → H) (lam : ℕ → ι → ℝ), (x 0, lam 0) ∈ closedBall (xs, lams) ρ →
        (∀ k, kktMatrix (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c' i (x k))
          (x (k + 1) - x k, lam (k + 1)) = (-f' (x k), fun i ↦ -c i (x k))) →
        Tendsto (fun k ↦ (x k, lam k)) atTop (𝓝 (xs, lams)) ∧
          ∀ k, ‖(x (k + 1), lam (k + 1)) - (xs, lams)‖ ≤ C * ‖(x k, lam k) - (xs, lams)‖ ^ 2 ∧
            IsMinOn (quadraticModel (f (x k)) (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)))
              {p | ∀ i, ⟪c' i (x k), p⟫_ℝ + c i (x k) = 0} (x (k + 1) - x k) ∧
            ∀ p, (∀ i, ⟪c' i (x k), p⟫_ℝ + c i (x k) = 0) →
              quadraticModel (f (x k)) (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) p ≤
                quadraticModel (f (x k)) (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k))
                  (x (k + 1) - x k) →
              p = x (k + 1) - x k := by
  have hxs : xs ∈ closedBall xs r := mem_closedBall_self hr.le
  have hball : closedBall xs r ∈ 𝓝 xs := closedBall_mem_nhds xs hr
  have hgc : ∀ i, gradient (c i) xs = c' i xs := fun i ↦ (hc i xs hxs).gradient
  have hstat : f' xs = ∑ i, lams i • c' i xs := by
    rw [← (hfg xs hxs).gradient, hKKT.gradient_eq]
    simp only [hgc]
  have hfeas : ∀ i, c i xs = 0 := fun i ↦ hKKT.mem_feasibleSet.1 i (mem_univ i)
  have hLI : LinearIndependent ℝ fun i ↦ c' i xs := by
    have := hLICQ.comp (fun i : ι ↦ (⟨i, Or.inl (mem_univ i)⟩ : activeSet univ c xs))
      fun i j h ↦ congrArg Subtype.val h
    simpa [Function.comp_def, hgc] using this
  have hpos : ∀ w, (∀ i, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 →
      0 < ⟪(Hf xs - ∑ i, lams i • Hc i xs) w, w⟫_ℝ := fun w hw hw0 ↦ by
    rw [← fderiv_fderiv_nlpLagrangian_apply_eq (Filter.mem_of_superset hball hfg)
      (fun i ↦ Filter.mem_of_superset hball (hc i)) (hf xs hxs) (fun i ↦ hc' i xs hxs)]
    refine hsosc w ⟨⟨fun i _ ↦ by rw [hgc]; exact hw i, fun i hi ↦ absurd (mem_univ i) hi⟩,
      fun i hi ↦ absurd (mem_univ i) hi⟩ hw0
  -- the reduced Hessian stays positive definite near `(x⋆, λ⋆)`
  have hHf : ContinuousAt Hf xs := continuousAt_of_norm_sub_le hr fun y hy ↦ hLf y hy xs hxs
  have hHc : ∀ i, ContinuousAt (Hc i) xs := fun i ↦
    continuousAt_of_norm_sub_le hr fun y hy ↦ hLc i y hy xs hxs
  have hT : ContinuousAt (fun z : H × (ι → ℝ) ↦ Hf z.1 - ∑ i, z.2 i • Hc i z.1) (xs, lams) :=
    (hHf.comp continuousAt_fst).sub (tendsto_finsetSum Finset.univ fun i _ ↦
      (((continuous_apply i).continuousAt.comp continuousAt_snd).smul
        ((hHc i).comp continuousAt_fst)))
  have hev := eventually_forall_inner_pos (a := fun (z : H × (ι → ℝ)) i ↦ c' i z.1) hT
    (fun i ↦ (hc' i xs hxs).continuousAt.comp continuousAt_fst) hpos
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hev
  set r' := min (r / 2) (ε / 2)
  have hr' : 0 < r' := lt_min (by linarith) (by linarith)
  have hr'r : r' ≤ r / 2 := min_le_left _ _
  have hr'ε : r' ≤ ε / 2 := min_le_right _ _
  have hsub : closedBall xs r' ⊆ closedBall xs r := closedBall_subset_closedBall (by linarith)
  obtain ⟨ρ, hρ, hρr, C, hrun, hconv⟩ := _root_.ConvexAnalysis.sqp_quadratic hr'
    (fun x hx ↦ hf x (hsub hx)) (fun i x hx ↦ hc i x (hsub hx)) (fun i x hx ↦ hc' i x (hsub hx))
    (fun x hx y hy ↦ hLf x (hsub hx) y (hsub hy))
    (fun i x hx y hy ↦ hLc i x (hsub hx) y (hsub hy)) hstat hfeas
    (isInvertible_kktMatrix hLI hpos)
  refine ⟨ρ, hρ, C, hrun, fun x lam h0 hstep ↦ ?_⟩
  obtain ⟨hlim, hk⟩ := hconv x lam h0 hstep
  refine ⟨hlim, fun k ↦ ⟨(hk k).2, ?_⟩⟩
  have hd : dist (x k, lam k) (xs, lams) ≤ r' :=
    (mem_closedBall.1 (hk k).1).trans hρr
  have hxk : x k ∈ ball xs r := by
    rw [mem_ball]
    exact lt_of_le_of_lt (((le_max_left _ _).trans_eq Prod.dist_eq.symm).trans hd)
      (by linarith)
  have hpd := hεb (lt_of_le_of_lt hd (by linarith))
  have hnb : ∀ᶠ y in 𝓝 (x k), y ∈ closedBall xs r :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hxk) ball_subset_closedBall
  have hxk' : x k ∈ closedBall xs r := ball_subset_closedBall hxk
  have s1 : ∀ v w, ⟪Hf (x k) v, w⟫_ℝ = ⟪v, Hf (x k) w⟫_ℝ :=
    isSymmetric_of_hasFDerivAt_gradient (hnb.mono fun y hy ↦ hfg y hy) (hf _ hxk')
  have s2 : ∀ i v w, ⟪Hc i (x k) v, w⟫_ℝ = ⟪v, Hc i (x k) w⟫_ℝ := fun i ↦
    isSymmetric_of_hasFDerivAt_gradient (hnb.mono fun y hy ↦ hc i y hy) (hc' i _ hxk')
  have hsym : ((Hf (x k) - ∑ i, lam k i • Hc i (x k) : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric := by
    intro v w
    simp only [ContinuousLinearMap.coe_coe, sub_apply, sum_apply,
      smul_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, s1, s2]
  refine ⟨isMinOn_quadraticModel_of_kktMatrix (cx := fun i ↦ c i (x k)) hsym
    (fun w hw ↦ (eq_or_ne w 0).elim (fun h ↦ by simp [h]) fun h ↦ (hpd w hw h).le) (hstep k),
    fun p hp hle ↦ eq_of_kktMatrix_of_quadraticModel_le (cx := fun i ↦ c i (x k)) hsym hpd
      (hstep k) hp hle⟩

end AssumptionsProper

/-! ### The `ℓ₁` merit function along the SQP step -/

section Merit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {f : H → ℝ} {c : ι → H → ℝ} {g x p : H} {a : ι → H}
  {B : H →L[ℝ] H} {l : ι → ℝ} {μ : ℝ}

/-- `|u|` has the derivative `0` at a zero of `u` with derivative `0`. -/
theorem HasDerivAt.abs_of_eq_zero {u : ℝ → ℝ} {t : ℝ} (hu : HasDerivAt u 0 t) (h0 : u t = 0) :
    HasDerivAt (fun s ↦ |u s|) 0 t := by
  rw [hasDerivAt_iff_isLittleO] at hu ⊢
  simp only [smul_zero, sub_zero, h0, abs_zero] at hu ⊢
  exact hu.norm_left

/-- **The directional derivative of the `ℓ₁` merit function along the SQP step**
[NW, (18.29) in Theorem 18.2][NW]: if `f` and the `c i` have gradients `g`, `a i` at `x` and the
step satisfies the linearized constraints `⟪a i, p⟫ = -c i x` (the second row of (18.9)), then
`t ↦ φ₁(x + t p; μ) = f (x + t p) + μ ‖c (x + t p)‖₁` has the derivative
`D(φ₁(x; μ); p) = ⟪g, p⟫ - μ ‖c x‖₁` at `0` (two-sided). Only differentiability at `x` is used;
NW's proof bounds second derivatives. -/
theorem hasDerivAt_l1Penalty_of_inner_eq (hf : HasGradientAt f g x)
    (hc : ∀ i, HasGradientAt (c i) (a i) x) (hp : ∀ i, ⟪a i, p⟫_ℝ = -c i x) :
    HasDerivAt (fun t : ℝ ↦ l1Penalty univ f c μ (x + t • p))
      (⟪g, p⟫_ℝ - μ * ∑ i, |c i x|) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add x
  have hf' : HasDerivAt (fun t : ℝ ↦ f (x + t • p)) ⟪g, p⟫_ℝ 0 := by
    have := (hasGradientAt_iff_hasFDerivAt.1 hf).comp_hasDerivAt_of_eq 0 hline (by simp)
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using this
  have hc' : ∀ i, HasDerivAt (fun t : ℝ ↦ |c i (x + t • p)|) (-|c i x|) 0 := fun i ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c i (x + t • p)) (-c i x) 0 := by
      have := (hasGradientAt_iff_hasFDerivAt.1 (hc i)).comp_hasDerivAt_of_eq 0 hline (by simp)
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, hp i] using this
    by_cases h0 : c i x = 0
    · have h1' : HasDerivAt (fun t : ℝ ↦ c i (x + t • p)) 0 0 := by simpa [h0] using h1
      simpa [h0] using HasDerivAt.abs_of_eq_zero h1' (by simpa using h0)
    · have h0' : c i (x + (0 : ℝ) • p) ≠ 0 := by simpa using h0
      have h2 := (hasDerivAt_abs h0').comp (0 : ℝ) h1
      convert h2 using 1
      · rfl
      · rw [zero_smul, add_zero, mul_neg, sign_mul_self]
  have := hf'.add ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hc' i).const_mul μ)
  convert this using 1
  · funext t
    simp [l1Penalty, l1Infeasibility_univ]
  · simp [Finset.sum_neg_distrib, sub_eq_add_neg]

omit [CompleteSpace H] in
/-- The first row of the Newton–KKT system (18.9) gives
`⟪g, p⟫ = -⟪B p, p⟫ - ∑ i, l i c i`, as in the proof of [NW, Theorem 18.2][NW]. -/
theorem inner_eq_of_kktMatrix {cx : ι → ℝ} (h : kktMatrix B a (p, l) = (-g, -cx)) :
    ⟪g, p⟫_ℝ = -⟪B p, p⟫_ℝ - ∑ i, l i * cx i := by
  simp only [kktMatrix_apply, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hg : g = -(B p - ∑ i, l i • a i) := by rw [h1, neg_neg]
  rw [hg, inner_neg_left, inner_sub_left, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real]
  have : ∀ i, ⟪a i, p⟫_ℝ = -cx i := fun i ↦ congrFun h2 i
  simp only [this]
  simp [Finset.sum_neg_distrib]
  ring

omit [CompleteSpace H] in
/-- **The bound (18.30)** of [NW, Theorem 18.2][NW]: for a solution `(p, l)` of the Newton–KKT
system (18.9) with any symmetric or nonsymmetric `B`,
`⟪g, p⟫ - μ ‖c x‖₁ ≤ -⟪B p, p⟫ - (μ - ‖l‖∞) ‖c x‖₁` (the norm on `ι → ℝ` is the sup norm). -/
theorem inner_sub_mul_sum_abs_le_of_kktMatrix {cx : ι → ℝ}
    (h : kktMatrix B a (p, l) = (-g, -cx)) :
    ⟪g, p⟫_ℝ - μ * ∑ i, |cx i| ≤ -⟪B p, p⟫_ℝ - (μ - ‖l‖) * ∑ i, |cx i| := by
  rw [inner_eq_of_kktMatrix h]
  have : -∑ i, l i * cx i ≤ ‖l‖ * ∑ i, |cx i| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc -(l i * cx i) ≤ |l i * cx i| := neg_le_abs _
      _ = |l i| * |cx i| := abs_mul _ _
      _ ≤ ‖l‖ * |cx i| := by
          gcongr
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm l i
  linarith

/-- **[NW, Theorem 18.2][NW]**: for a solution `(p, l)` of the SQP system (18.9) at `x`
(`B p - ∑ i, l i • a i = -g`, `⟪a i, p⟫ = -c i x`, with `g`, `a i` the gradients of `f`, `c i`
at `x`), the directional derivative of the `ℓ₁` merit function `φ₁(·; μ)` along `p` is
`D = ⟪g, p⟫ - μ ‖c x‖₁` (18.29), and `D ≤ -⟪B p, p⟫ - (μ - ‖l‖∞) ‖c x‖₁` (18.30). NW state it
for `B = ∇²ₓₓL(x k, λ k)`; any `B` works. -/
theorem sqp_hasDerivAt_l1Penalty (hf : HasGradientAt f g x)
    (hc : ∀ i, HasGradientAt (c i) (a i) x)
    (h : kktMatrix B a (p, l) = (-g, fun i ↦ -c i x)) :
    HasDerivAt (fun t : ℝ ↦ l1Penalty univ f c μ (x + t • p))
        (⟪g, p⟫_ℝ - μ * ∑ i, |c i x|) 0 ∧
      ⟪g, p⟫_ℝ - μ * ∑ i, |c i x| ≤ -⟪B p, p⟫_ℝ - (μ - ‖l‖) * ∑ i, |c i x| := by
  have hp : ∀ i, ⟪a i, p⟫_ℝ = -c i x := fun i ↦ by
    simpa using congrArg (fun z : H × (ι → ℝ) ↦ z.2 i) h
  exact ⟨hasDerivAt_l1Penalty_of_inner_eq hf hc hp,
    inner_sub_mul_sum_abs_le_of_kktMatrix (cx := fun i ↦ c i x) h⟩

omit [CompleteSpace H] in
/-- **The SQP step is a descent direction for `φ₁`** (NW's remark after Theorem 18.2): if `B` is
positive definite, `p ≠ 0` and `μ ≥ ‖l‖∞` (NW's (18.32) asks `μ > ‖λ_{k+1}‖∞`), the directional
derivative `⟪g, p⟫ - μ ‖c x‖₁` is negative. -/
theorem inner_sub_mul_sum_abs_neg_of_kktMatrix {cx : ι → ℝ}
    (h : kktMatrix B a (p, l) = (-g, -cx)) (hB : ∀ w, w ≠ 0 → 0 < ⟪B w, w⟫_ℝ) (hp : p ≠ 0)
    (hμ : ‖l‖ ≤ μ) : ⟪g, p⟫_ℝ - μ * ∑ i, |cx i| < 0 := by
  have h1 := inner_sub_mul_sum_abs_le_of_kktMatrix (μ := μ) h
  have h2 := hB p hp
  have h3 : 0 ≤ (μ - ‖l‖) * ∑ i, |cx i| :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  linarith

omit [CompleteSpace H] in
/-- At a feasible point (`c x = 0`) the SQP step is a descent direction for `φ₁(·; μ)`, for every
`μ`, if `B` is positive definite on the null space of the `a i` (the reduced Hessian is positive
definite) and `p ≠ 0`: the step lies in the null space and `D = -⟪B p, p⟫`. -/
theorem inner_sub_mul_sum_abs_neg_of_kktMatrix_of_eq_zero {cx : ι → ℝ}
    (h : kktMatrix B a (p, l) = (-g, -cx))
    (hB : ∀ w, (∀ i, ⟪a i, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪B w, w⟫_ℝ) (hp : p ≠ 0)
    (hc : ∀ i, cx i = 0) : ⟪g, p⟫_ℝ - μ * ∑ i, |cx i| < 0 := by
  have hpa : ∀ i, ⟪a i, p⟫_ℝ = 0 := fun i ↦ by
    have := congrArg (fun z : H × (ι → ℝ) ↦ z.2 i) h
    simp only [kktMatrix_apply, Pi.neg_apply] at this
    rw [this, hc i, neg_zero]
  rw [inner_eq_of_kktMatrix h]
  simp only [hc, mul_zero, Finset.sum_const_zero, abs_zero, sub_zero]
  linarith [hB p hpa hp]

end Merit

/-! ### The reduced Hessian does not suffice with `μ > ‖λ‖∞` -/

section Counterexample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Hessian `2 I - 4 e eᵀ` of `‖y‖² - 2 ⟪e, y⟫²`: negative definite along `e`, positive on
`e⊥`. -/
noncomputable def reflHessian (e : H) : H →L[ℝ] H :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ H - (4 : ℝ) • (innerSL ℝ e).smulRight e

/-- `(2 I - 4 e eᵀ) y = 2 y - 4 ⟪e, y⟫ e`. -/
theorem reflHessian_apply (e y : H) : reflHessian e y = (2 : ℝ) • y - (4 * ⟪e, y⟫_ℝ) • e := by
  simp [reflHessian, mul_smul]

/-- `⟪(2 I - 4 e eᵀ) y, z⟫ = 2 ⟪y, z⟫ - 4 ⟪e, y⟫ ⟪e, z⟫`. -/
theorem inner_reflHessian_apply (e y z : H) :
    ⟪reflHessian e y, z⟫_ℝ = 2 * ⟪y, z⟫_ℝ - 4 * ⟪e, y⟫_ℝ * ⟪e, z⟫_ℝ := by
  rw [reflHessian_apply, inner_sub_left, inner_smul_left, inner_smul_left]
  simp [mul_assoc]

/-- `2 I - 4 e eᵀ` is symmetric. -/
theorem reflHessian_isSymmetric (e : H) : (reflHessian e : H →ₗ[ℝ] H).IsSymmetric := fun y z ↦ by
  simp only [ContinuousLinearMap.coe_coe, inner_reflHessian_apply]
  rw [real_inner_comm (reflHessian e z) y, inner_reflHessian_apply, real_inner_comm z y]
  ring

/-- The data of the counterexample, for a unit vector `e`: `f y = ⟪B y, y⟫ / 2` with
`B = 2 I - 4 e eᵀ`, the constraint `⟪e, y⟫ = 0`, the iterate `x = e`, any `λ`. The SQP step is
`p = -e` with multiplier `0`, the reduced Hessian is positive definite, and `φ₁(·; 1)` increases
along `p`: `φ₁(e - t e) = φ₁(e) + t (1 - t)`. -/
theorem sqp_reflHessian {e : H} (he : ‖e‖ = 1) :
    kktMatrix (reflHessian e) (fun _ : Unit ↦ e) (-e, fun _ ↦ 0) =
        (-reflHessian e e, fun _ ↦ -⟪e, e⟫_ℝ) ∧
      (∀ w, (∀ _ : Unit, ⟪e, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪reflHessian e w, w⟫_ℝ) ∧
      ∀ t : ℝ, t ≤ 1 → l1Penalty univ (quadraticModel 0 0 (reflHessian e))
        (fun (_ : Unit) y ↦ ⟪e, y⟫_ℝ) 1 (e + t • -e) =
          l1Penalty univ (quadraticModel 0 0 (reflHessian e)) (fun (_ : Unit) y ↦ ⟪e, y⟫_ℝ) 1 e +
            t * (1 - t) := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  refine ⟨?_, fun w hw hw0 ↦ ?_, fun t ht ↦ ?_⟩
  · rw [kktMatrix_apply]
    refine Prod.ext ?_ (funext fun _ ↦ ?_)
    · simp [reflHessian_apply, he]
      module
    · simp
  · rw [inner_reflHessian_apply, hw (), real_inner_self_eq_norm_sq]
    have : 0 < ‖w‖ := norm_pos_iff.2 hw0
    nlinarith
  · have h1 : e + t • -e = (1 - t) • e := by
      rw [smul_neg, sub_smul, one_smul, sub_eq_add_neg]
    simp only [l1Penalty, l1Infeasibility_univ, quadraticModel, h1, inner_zero_left,
      inner_reflHessian_apply, inner_smul_left, inner_smul_right, hee, Finset.univ_unique,
      Finset.sum_singleton, RCLike.conj_to_real, map_smul]
    rw [abs_of_nonneg (by linarith), abs_one]
    ring

/-- **The remark after [NW, Theorem 18.2][NW] is false as literally stated**: NW write that
`p k` is a descent direction for `φ₁` if `p k ≠ 0`, `∇²ₓₓL k` is positive definite and
`μ > ‖λ_{k+1}‖∞` (18.32), and, in parentheses, that "this assumption on `∇²ₓₓL k` can be relaxed;
we need only the reduced Hessian `Z kᵀ ∇²ₓₓL k Z k` to be positive definite". With (18.32) this
fails, also under LICQ and for symmetric `B`: on `ℝ²` with `e = (1, 0)`, `f y = ‖y‖² - 2 y₁²`
(gradient `f' y = B y`, `B = 2 I - 4 e eᵀ`, constant Hessian) and the linear constraint
`c y = y₁` (so `B = ∇²ₓₓL(x, λ)` for every `λ`), the SQP step at `x = e` is `p = -e` with
`λ_{k+1} = 0`, the reduced Hessian is `2 > 0` on the null space `{y₁ = 0}`, `μ = 1 > 0`, and yet
`φ₁(e - t e; 1) = φ₁(e; 1) + t (1 - t)` increases for `t ∈ (0, 1)`. At `x = δ e`, `δ > 0`, the step
is `-δ e`, again with `λ_{k+1} = 0`, and `D = 2 δ² - μ δ`, which is positive for `μ < 2 δ = 2 ‖c‖`:
the failure occurs arbitrarily close to the solution `0` when the margin `μ - ‖λ_{k+1}‖∞` is
small. The relaxation holds at feasible iterates
(`ConvexAnalysis.inner_sub_mul_sum_abs_neg_of_kktMatrix_of_eq_zero`) and, in general, when the
margin exceeds a multiple of `‖c k‖₁` (`ConvexAnalysis.exists_inner_sub_mul_sum_abs_neg`). -/
theorem not_forall_l1Penalty_lt_of_reducedHessian :
    ¬ ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (c : Unit → EuclideanSpace ℝ (Fin 2) → ℝ) (a : Unit → EuclideanSpace ℝ (Fin 2))
      (x p : EuclideanSpace ℝ (Fin 2)) (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (l : Unit → ℝ) (μ : ℝ),
      (∀ y, HasGradientAt f (f' y) y) → HasFDerivAt f' B x → (∀ i y, HasGradientAt (c i) (a i) y) →
      LinearIndependent ℝ a →
      (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric →
      kktMatrix B a (p, l) = (-f' x, fun i ↦ -c i x) →
      (∀ w, (∀ i, ⟪a i, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪B w, w⟫_ℝ) → ‖l‖ < μ → p ≠ 0 →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), l1Penalty univ f c μ (x + t • p) < l1Penalty univ f c μ x := by
  intro h
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨h1, h2, h3⟩ := sqp_reflHessian he
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hgrad : ∀ y, HasGradientAt (quadraticModel 0 0 (reflHessian e)) (reflHessian e y) y :=
    fun y ↦ by
      simpa using hasGradientAt_quadraticModel (c := 0) (g := 0) (B := reflHessian e)
        (reflHessian_isSymmetric e) y
  have hp0 : -e ≠ 0 := by
    rw [neg_ne_zero, ← norm_ne_zero_iff, he]
    exact one_ne_zero
  have hev := h (quadraticModel 0 0 (reflHessian e)) (reflHessian e) (fun _ y ↦ ⟪e, y⟫_ℝ)
    (fun _ ↦ e) e (-e) (reflHessian e) (fun _ ↦ 0) 1 hgrad (reflHessian e).hasFDerivAt
    (fun _ y ↦ hasGradientAt_of_forall_eq_inner_add (b := 0) (fun _ ↦ (add_zero _).symm) y)
    (linearIndependent_unique_iff.2 (neg_ne_zero.1 hp0)) (reflHessian_isSymmetric e)
    h1 h2 (by simp) hp0
  obtain ⟨t, ht, ht'⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  rw [h3 t ht'.2.le] at ht
  nlinarith [ht'.1, ht'.2]

end Counterexample

/-! ### Quasi-Newton SQP: the projected Dennis–Moré condition -/

section NullSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
  {a : ι → H}

/-- The span of finitely many vectors has an orthogonal projection. -/
instance hasOrthogonalProjection_span_range [Finite ι] (a : ι → H) :
    (Submodule.span ℝ (Set.range a)).HasOrthogonalProjection :=
  haveI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range a)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range a)
  haveI : CompleteSpace (Submodule.span ℝ (Set.range a)) := FiniteDimensional.completeSpace ℝ _
  inferInstance

/-- The **orthogonal projection onto the null space** `{w | ⟪a i, w⟫ = 0 for all i}` of the
constraint Jacobian, NW's `P = I - Aᵀ (A Aᵀ)⁻¹ A` [NW, Section 18.7][NW] (for linearly independent
`a i`; here for any `a`). -/
noncomputable def nullSpaceProj [Finite ι] (a : ι → H) : H →L[ℝ] H :=
  (Submodule.span ℝ (Set.range a))ᗮ.starProjection

/-- The projection lies in the null space: `⟪a i, P v⟫ = 0`. -/
theorem inner_nullSpaceProj_apply [Finite ι] (v : H) (i : ι) : ⟪a i, nullSpaceProj a v⟫_ℝ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i))
    (Submodule.starProjection_apply_mem _ v)

/-- `v - P v` is a combination of the `a i`. -/
theorem exists_sum_eq_sub_nullSpaceProj [Fintype ι] (v : H) :
    ∃ μ : ι → ℝ, ∑ i, μ i • a i = v - nullSpaceProj a v := by
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).1 ?_
  rw [nullSpaceProj, Submodule.starProjection_orthogonal]
  simp

/-- `P` vanishes on the combinations of the `a i`. -/
theorem nullSpaceProj_sum [Fintype ι] (μ : ι → ℝ) : nullSpaceProj a (∑ i, μ i • a i) = 0 := by
  have hm : ∑ i, μ i • a i ∈ Submodule.span ℝ (Set.range a) :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨μ, rfl⟩
  rw [nullSpaceProj, Submodule.starProjection_orthogonal, sub_apply,
    (Submodule.starProjection_eq_self_iff).2 hm]
  simp

/-- `‖P v‖ ≤ ‖v‖`. -/
theorem norm_nullSpaceProj_apply_le [Finite ι] (v : H) : ‖nullSpaceProj a v‖ ≤ ‖v‖ :=
  Submodule.norm_starProjection_apply_le _ v

/-- `‖P v‖ ≤ ‖v - ∑ i, μ i a i‖` for all `μ`: `‖P v‖` is the distance of `v` to the span of the
`a i`. -/
theorem norm_nullSpaceProj_apply_le_sub [Fintype ι] (v : H) (μ : ι → ℝ) :
    ‖nullSpaceProj a v‖ ≤ ‖v - ∑ i, μ i • a i‖ := by
  have : nullSpaceProj a v = nullSpaceProj a (v - ∑ i, μ i • a i) := by
    rw [map_sub, nullSpaceProj_sum, sub_zero]
  rw [this]
  exact norm_nullSpaceProj_apply_le _

end NullSpace

/-! ### Descent with a margin -/

section Margin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]

/-- On the span of finitely many vectors `a i` the norm is bounded by the values `⟪a i, y⟫`:
`‖y‖ ≤ κ ∑ i, |⟪a i, y⟫|` (`κ` plays the role of `‖A⁺‖`). -/
theorem exists_norm_le_mul_sum_abs_inner (a : ι → H) :
    ∃ κ, 0 ≤ κ ∧ ∀ y ∈ Submodule.span ℝ (Set.range a), ‖y‖ ≤ κ * ∑ i, |⟪a i, y⟫_ℝ| := by
  set S := Submodule.span ℝ (Set.range a)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range a)
  let T : S →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i ↦ (innerₛₗ ℝ (a i)).comp S.subtype
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun y hy ↦ ?_
    have hy' : ∀ i, ⟪a i, (y : H)⟫_ℝ = 0 := fun i ↦ by simpa [T] using congrFun hy i
    obtain ⟨ν, hν⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 y.2
    have h0 : ⟪(y : H), (y : H)⟫_ℝ = 0 := by
      calc ⟪(y : H), (y : H)⟫_ℝ = ⟪∑ i, ν i • a i, (y : H)⟫_ℝ := by rw [hν]
        _ = ∑ i, ν i * ⟪a i, (y : H)⟫_ℝ := by simp [sum_inner, inner_smul_left]
        _ = 0 := by simp [hy']
    exact Subtype.ext (inner_self_eq_zero.1 h0)
  obtain ⟨K, -, hK⟩ := T.injective_iff_antilipschitz.1 hT
  refine ⟨K, K.2, fun y hy ↦ ?_⟩
  have h1 := ZeroHomClass.bound_of_antilipschitz T hK ⟨y, hy⟩
  have h2 : ‖T ⟨y, hy⟩‖ ≤ ∑ i, |⟪a i, y⟫_ℝ| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    simp only [T, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, innerₛₗ_apply_apply, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j ↦ |⟪a j, y⟫_ℝ|) (fun j _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
  calc ‖y‖ = ‖(⟨y, hy⟩ : S)‖ := rfl
    _ ≤ K * ‖T ⟨y, hy⟩‖ := h1
    _ ≤ K * ∑ i, |⟪a i, y⟫_ℝ| := mul_le_mul_of_nonneg_left h2 K.2

/-- **The directional derivative of `φ₁` along the SQP step, with a margin**: let `B` satisfy
`⟪B w, w⟫ ≥ m ‖w‖²` (`m > 0`) on the null space of the `a i` and `‖B‖ ≤ β`. There is `K`
(depending on `a`, `m` and `β`) such that every solution `(p, l)` of the Newton–KKT system (18.9)
satisfies `⟪g, p⟫ - μ ‖c‖₁ ≤ K ‖c‖₁² - (μ - ‖l‖∞) ‖c‖₁`. The proof splits `p = p_Z + p_Y` into
its null-space and range-space components: `‖p_Y‖ ≤ κ ‖c‖₁` and
`-⟪B p, p⟫ ≤ (β² / m + β) ‖p_Y‖²`, and uses (18.30). -/
theorem exists_inner_sub_mul_sum_abs_le (a : ι → H) {m β : ℝ} (hm : 0 < m) :
    ∃ K, ∀ (B : H →L[ℝ] H) (g p : H) (l cx : ι → ℝ) (μ : ℝ), ‖B‖ ≤ β →
      (∀ w, (∀ i, ⟪a i, w⟫_ℝ = 0) → m * ‖w‖ ^ 2 ≤ ⟪B w, w⟫_ℝ) →
      kktMatrix B a (p, l) = (-g, -cx) →
      ⟪g, p⟫_ℝ - μ * ∑ i, |cx i| ≤ K * (∑ i, |cx i|) ^ 2 - (μ - ‖l‖) * ∑ i, |cx i| := by
  obtain ⟨κ, hκ0, hκ⟩ := exists_norm_le_mul_sum_abs_inner a
  refine ⟨(β ^ 2 / m + β) * κ ^ 2, fun B g p l cx μ hBβ hBm h ↦ ?_⟩
  have h1 := inner_sub_mul_sum_abs_le_of_kktMatrix (μ := μ) h
  have h2 : ∀ i, ⟪a i, p⟫_ℝ = -cx i := fun i ↦ by
    simpa using congrArg (fun z : H × (ι → ℝ) ↦ z.2 i) h
  have hz : ∀ i, ⟪a i, nullSpaceProj a p⟫_ℝ = 0 := inner_nullSpaceProj_apply p
  have hyS : p - nullSpaceProj a p ∈ Submodule.span ℝ (Set.range a) := by
    obtain ⟨ν, hν⟩ := exists_sum_eq_sub_nullSpaceProj (a := a) p
    rw [← hν]
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨ν, rfl⟩
  have hya : ∀ i, ⟪a i, p - nullSpaceProj a p⟫_ℝ = -cx i := fun i ↦ by
    rw [inner_sub_right, hz i, h2 i, sub_zero]
  have hy : ‖p - nullSpaceProj a p‖ ≤ κ * ∑ i, |cx i| := by
    simpa [hya, abs_neg] using hκ _ hyS
  set z := nullSpaceProj a p
  set y := p - z
  have hβ0 : 0 ≤ β := (norm_nonneg B).trans hBβ
  have hp : p = z + y := by simp [y]
  have hzz := hBm z hz
  have e1 : |⟪B z, y⟫_ℝ| ≤ β * ‖z‖ * ‖y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((B.le_opNorm z).trans (mul_le_mul_of_nonneg_right hBβ (norm_nonneg _))) (norm_nonneg _))
  have e2 : |⟪B y, z⟫_ℝ| ≤ β * ‖z‖ * ‖y‖ := by
    have := (abs_real_inner_le_norm (B y) z).trans (mul_le_mul_of_nonneg_right
      ((B.le_opNorm y).trans (mul_le_mul_of_nonneg_right hBβ (norm_nonneg _))) (norm_nonneg _))
    linarith
  have e3 : |⟪B y, y⟫_ℝ| ≤ β * ‖y‖ ^ 2 := by
    have := (abs_real_inner_le_norm (B y) y).trans (mul_le_mul_of_nonneg_right
      ((B.le_opNorm y).trans (mul_le_mul_of_nonneg_right hBβ (norm_nonneg _))) (norm_nonneg _))
    nlinarith
  have hexp : ⟪B p, p⟫_ℝ = ⟪B z, z⟫_ℝ + ⟪B z, y⟫_ℝ + ⟪B y, z⟫_ℝ + ⟪B y, y⟫_ℝ := by
    rw [hp, map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  have key : 0 ≤ m * ‖z‖ ^ 2 - 2 * (β * ‖z‖ * ‖y‖) + β ^ 2 / m * ‖y‖ ^ 2 := by
    have : m * ‖z‖ ^ 2 - 2 * (β * ‖z‖ * ‖y‖) + β ^ 2 / m * ‖y‖ ^ 2 =
        (m * ‖z‖ - β * ‖y‖) ^ 2 / m := by
      field_simp
      ring
    rw [this]
    positivity
  have hq : -⟪B p, p⟫_ℝ ≤ (β ^ 2 / m + β) * ‖y‖ ^ 2 := by
    rw [hexp]
    linarith [neg_abs_le ⟪B z, y⟫_ℝ, neg_abs_le ⟪B y, z⟫_ℝ, neg_abs_le ⟪B y, y⟫_ℝ]
  have hy2 : ‖y‖ ^ 2 ≤ κ ^ 2 * (∑ i, |cx i|) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hc : 0 ≤ β ^ 2 / m + β := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hy2 hc]

/-- **The SQP step is a descent direction for `φ₁` with a margin** (the remark after
[NW, Theorem 18.2][NW], made precise): let `B` satisfy `⟪B w, w⟫ ≥ m ‖w‖²` (`m > 0`) on the null
space of the `a i` (a positive definite reduced Hessian) and `‖B‖ ≤ β`. There is `K` such that for
every solution `(p, l)` of (18.9) with `p ≠ 0` the directional derivative `⟪g, p⟫ - μ ‖c‖₁` is
negative as soon as `μ - ‖l‖∞ > K ‖c‖₁`. A fixed margin `μ - ‖l‖∞ > 0` suffices near feasibility;
`ConvexAnalysis.not_forall_l1Penalty_lt_of_reducedHessian` shows that some margin is needed. -/
theorem exists_inner_sub_mul_sum_abs_neg (a : ι → H) {m β : ℝ} (hm : 0 < m) :
    ∃ K, ∀ (B : H →L[ℝ] H) (g p : H) (l cx : ι → ℝ) (μ : ℝ), ‖B‖ ≤ β →
      (∀ w, (∀ i, ⟪a i, w⟫_ℝ = 0) → m * ‖w‖ ^ 2 ≤ ⟪B w, w⟫_ℝ) →
      kktMatrix B a (p, l) = (-g, -cx) → p ≠ 0 → K * ∑ i, |cx i| < μ - ‖l‖ →
      ⟪g, p⟫_ℝ - μ * ∑ i, |cx i| < 0 := by
  obtain ⟨K, hK⟩ := exists_inner_sub_mul_sum_abs_le a (β := β) hm
  refine ⟨K, fun B g p l cx μ hBβ hBm h hp hμ ↦ ?_⟩
  have hS : 0 ≤ ∑ i, |cx i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  rcases hS.eq_or_lt with h0 | hpos
  · have hc : ∀ i, cx i = 0 := fun i ↦ abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (cx j)).1 h0.symm i
        (Finset.mem_univ i))
    exact inner_sub_mul_sum_abs_neg_of_kktMatrix_of_eq_zero h
      (fun w hw hw0 ↦ lt_of_lt_of_le (by positivity) (hBm w hw)) hp hc
  · have := hK B g p l cx μ hBβ hBm h
    nlinarith

end Margin

section Asymptotics

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Absorption: if `e = o(‖e‖ + ‖s‖)`, then `e = o(s)`. -/
theorem isLittleO_of_isLittleO_norm_add {l : Filter ℕ} {e : ℕ → E} {s : ℕ → F}
    (h : e =o[l] fun k ↦ ‖e k‖ + ‖s k‖) : e =o[l] s := by
  rw [isLittleO_iff] at h ⊢
  intro c hc
  set d := min (1 / 2) (c / 2)
  have hd0 : 0 < d := lt_min (by norm_num) (by positivity)
  filter_upwards [h hd0] with k hk
  rw [Real.norm_of_nonneg (by positivity)] at hk
  have h1 : d ≤ 1 / 2 := min_le_left _ _
  have h2 : d ≤ c / 2 := min_le_right _ _
  have : ‖e k‖ ≤ 2 * d * ‖s k‖ := by nlinarith [norm_nonneg (e k), norm_nonneg (s k)]
  calc ‖e k‖ ≤ 2 * d * ‖s k‖ := this
    _ ≤ c * ‖s k‖ := by gcongr; linarith

/-- A sequence with `e (k + 1) = o(e k)` tends to `0`. -/
theorem tendsto_zero_of_isLittleO_succ {e : ℕ → E} (h : (fun k ↦ e (k + 1)) =o[atTop] e) :
    Tendsto e atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.def (by norm_num : (0 : ℝ) < 1 / 2))
  have hb : ∀ n, ‖e (n + N)‖ ≤ (1 / 2) ^ n * ‖e N‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hN (n + N) (Nat.le_add_left N n)
      rw [show n + 1 + N = n + N + 1 by ring, pow_succ]
      nlinarith [norm_nonneg (e (n + N))]
  rw [← tendsto_add_atTop_iff_nat N]
  refine squeeze_zero_norm hb ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_const ‖e N‖

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- A uniform lower bound for operators near an invertible one: if `T k → T` with `T` invertible,
there is `C` with `‖z‖ ≤ C ‖T k z‖` for all `z` and all large `k`. -/
theorem exists_eventually_norm_le_of_tendsto {α : Type*} {l : Filter α} {T : E →L[ℝ] F}
    (hT : T.IsInvertible) {Tk : α → E →L[ℝ] F} (hk : Tendsto Tk l (𝓝 T)) :
    ∃ C, ∀ᶠ k in l, ∀ z, ‖z‖ ≤ C * ‖Tk k z‖ := by
  set β := ‖T.inverse‖
  have hβ : 0 ≤ β := norm_nonneg _
  have h0 : Tendsto (fun k ↦ ‖Tk k - T‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hk
  refine ⟨2 * β, ?_⟩
  filter_upwards [h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (β + 1))))]
    with k hk z
  have h1 : ‖z‖ ≤ β * ‖T z‖ := by
    calc ‖z‖ = ‖T.inverse (T z)‖ := by rw [hT.inverse_apply_self]
      _ ≤ β * ‖T z‖ := T.inverse.le_opNorm _
  have h2 : ‖T z‖ ≤ ‖Tk k z‖ + ‖Tk k - T‖ * ‖z‖ := by
    calc ‖T z‖ = ‖Tk k z - (Tk k - T) z‖ := by simp
      _ ≤ ‖Tk k z‖ + ‖(Tk k - T) z‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl ((Tk k - T).le_opNorm z)
  have h3 : β * ‖Tk k - T‖ ≤ 1 / 2 := by
    calc β * ‖Tk k - T‖ ≤ β * (1 / (2 * (β + 1))) := by gcongr
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  nlinarith [norm_nonneg z, norm_nonneg (Tk k z), mul_nonneg hβ (norm_nonneg (Tk k z)),
    mul_le_mul_of_nonneg_left h2 hβ, mul_le_mul_of_nonneg_right h3 (norm_nonneg z)]

end Asymptotics

section QuasiNewton

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {HL : H →L[ℝ] H} {xs : H} {lams : ι → ℝ}
  {x : ℕ → H} {lam : ℕ → ι → ℝ} {B : ℕ → H →L[ℝ] H}

/-- `⟪u k, s k⟫ = o(s k)` for `u k → 0`. -/
theorem isLittleO_inner_of_tendsto_zero {l : Filter ℕ} {u s : ℕ → H}
    (hu : Tendsto u l (𝓝 0)) : (fun k ↦ ⟪u k, s k⟫_ℝ) =o[l] s := by
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [hu (closedBall_mem_nhds 0 hε)] with k hk
  have hk : ‖u k‖ ≤ ε := by simpa using hk
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

section Hyp

variable (hL : HasFDerivAt (fun y ↦ f' y - ∑ i, lams i • c' i y) HL xs)
  (hc : ∀ i, HasFDerivAt (c i) (innerSL ℝ (c' i xs)) xs)
  (hc'c : ∀ i, ContinuousAt (c' i) xs)
  (hstat : f' xs = ∑ i, lams i • c' i xs) (hfeas : ∀ i, c i xs = 0)
  (hx : Tendsto x atTop (𝓝 xs))
  (hstep : ∀ k, kktMatrix (B k) (fun i ↦ c' i (x k)) (x (k + 1) - x k, lam (k + 1)) =
    (-f' (x k), fun i ↦ -c i (x k)))

include hstep in
/-- The first row of the step, expanded around `x⋆`: with `G = ∇ₓL(·, λ⋆)`, `e k = x k - x⋆`,
`(B k - ∇²ₓₓL⋆) s k - ∑ i, (λ (k + 1) i - λ⋆ i) ∇c i (x k) =
-(G (x k) - ∇²ₓₓL⋆ e k) - ∇²ₓₓL⋆ e (k + 1)`. -/
private theorem sqp_qn_row1 (k : ℕ) :
    (B k - HL) (x (k + 1) - x k) - ∑ i, (lam (k + 1) i - lams i) • c' i (x k) =
      -((f' (x k) - ∑ i, lams i • c' i (x k)) - HL (x k - xs)) - HL (x (k + 1) - xs) := by
  have h1 : B k (x (k + 1) - x k) - ∑ i, lam (k + 1) i • c' i (x k) = -f' (x k) := by
    simpa using congrArg Prod.fst (hstep k)
  have hs : HL (x (k + 1) - x k) = HL (x (k + 1) - xs) - HL (x k - xs) := by
    rw [← map_sub]
    congr 1
    abel
  rw [sub_eq_iff_eq_add] at h1
  rw [sub_apply, h1, hs]
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel

include hL hstat hx in
/-- `G (x k) - ∇²ₓₓL⋆ e k = o(e k)` for `G = ∇ₓL(·, λ⋆)`. -/
private theorem sqp_qn_isLittleO_grad :
    (fun k ↦ (f' (x k) - ∑ i, lams i • c' i (x k)) - HL (x k - xs)) =o[atTop]
      fun k ↦ x k - xs := by
  simpa [Function.comp_def, hstat] using hL.isLittleO.comp_tendsto hx

include hc hc'c hfeas hx hstep in
/-- The second row of the step, expanded around `x⋆`: `⟪∇c i (x k), e (k + 1)⟫ = o(e k)`. -/
private theorem sqp_qn_row2 (i : ι) :
    (fun k ↦ ⟪c' i (x k), x (k + 1) - xs⟫_ℝ) =o[atTop] fun k ↦ x k - xs := by
  have h1 : (fun k ↦ c i (x k) - ⟪c' i xs, x k - xs⟫_ℝ) =o[atTop] fun k ↦ x k - xs := by
    simpa [Function.comp_def, hfeas i] using (hc i).isLittleO.comp_tendsto hx
  have h2 : (fun k ↦ ⟪c' i (x k) - c' i xs, x k - xs⟫_ℝ) =o[atTop] fun k ↦ x k - xs :=
    isLittleO_inner_of_tendsto_zero (by simpa using ((hc'c i).tendsto.comp hx).sub_const (c' i xs))
  refine (h2.sub h1).congr_left fun k ↦ ?_
  have hrow2 : ⟪c' i (x k), x (k + 1) - x k⟫_ℝ = -c i (x k) := by
    simpa using congrFun (congrArg Prod.snd (hstep k)) i
  have he : x (k + 1) - xs = (x k - xs) + (x (k + 1) - x k) := by abel
  rw [he, inner_add_right, hrow2, inner_sub_left]
  ring

include hL hstat hstep in
/-- **Projected Dennis–Moré, necessity** ([NW, Theorem 18.5][NW], the direction
"superlinear ⇒ (18.63)", in the form with multipliers): for the quasi-Newton SQP iteration
(18.9) with matrices `B k`, if `x k` converges superlinearly to a point `x⋆` with
`∇ₓL(x⋆, λ⋆) = 0`, then `(B k - ∇²ₓₓL⋆) s k - ∑ i, μ k i ∇c i (x k) = o(‖s k‖)` with
`μ k = λ (k + 1) - λ⋆`. Only the differentiability of `∇ₓL(·, λ⋆)` at `x⋆` (with derivative
`∇²ₓₓL⋆`) is used: neither the constraints nor a nonsingular KKT matrix enter this direction. -/
theorem sqp_isLittleO_sub_sum_of_isLittleO_sub
    (hsup : (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs) :
    (fun k ↦ (B k - HL) (x (k + 1) - x k) - ∑ i, (lam (k + 1) i - lams i) • c' i (x k))
      =o[atTop] fun k ↦ x (k + 1) - x k := by
  have hx : Tendsto x atTop (𝓝 xs) :=
    tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_isLittleO_succ hsup)
  have hR := sqp_qn_isLittleO_grad hL hstat hx
  -- `e k = O(s k)`
  have hds : (fun k ↦ x k - xs) =O[atTop] fun k ↦ x (k + 1) - x k := by
    rw [isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hsup.def (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
    have : ‖x k - xs‖ ≤ ‖x (k + 1) - xs‖ + ‖x (k + 1) - x k‖ := by
      calc ‖x k - xs‖ = ‖(x (k + 1) - xs) - (x (k + 1) - x k)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hes := hsup.trans_isBigO hds
  exact ((hR.trans_isBigO hds).neg_left.sub ((HL.isBigO_comp _ atTop).trans_isLittleO hes))
    |>.congr_left fun k ↦ (sqp_qn_row1 hstep k).symm

include hL hc hc'c hstat hfeas hx hstep in
/-- **Projected Dennis–Moré, sufficiency** ([NW, Theorem 18.5][NW], the direction
"(18.63) ⇒ superlinear", in the form with multipliers): for the quasi-Newton SQP iteration (18.9)
with `x k → x⋆` at a KKT point `(x⋆, λ⋆)` whose KKT matrix `[[∇²ₓₓL⋆, -Aᵀ], [A, 0]]` is
invertible, if `(B k - ∇²ₓₓL⋆) s k - ∑ i, μ k i ∇c i (x k) = o(‖s k‖)` for some `μ k`, then `x k`
converges superlinearly. -/
theorem sqp_isLittleO_sub_of_isLittleO_sub_sum
    (hK : (kktMatrix HL fun i ↦ c' i xs).IsInvertible) {μ : ℕ → ι → ℝ}
    (hDM : (fun k ↦ (B k - HL) (x (k + 1) - x k) - ∑ i, μ k i • c' i (x k))
      =o[atTop] fun k ↦ x (k + 1) - x k) :
    (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs := by
  have hR := sqp_qn_isLittleO_grad hL hstat hx
  have hrow2 := sqp_qn_row2 hc hc'c hfeas hx hstep
  -- `N k = ‖e (k + 1)‖ + ‖e k‖`
  have he1N : (fun k ↦ x (k + 1) - xs) =O[atTop] fun k ↦ ‖x (k + 1) - xs‖ + ‖x k - xs‖ :=
    IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      exact le_add_of_nonneg_right (norm_nonneg _))
  have he0N : (fun k ↦ x k - xs) =O[atTop] fun k ↦ ‖x (k + 1) - xs‖ + ‖x k - xs‖ :=
    IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      exact le_add_of_nonneg_left (norm_nonneg _))
  have hsN : (fun k ↦ x (k + 1) - x k) =O[atTop] fun k ↦ ‖x (k + 1) - xs‖ + ‖x k - xs‖ :=
    IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      calc ‖x (k + 1) - x k‖ = ‖(x (k + 1) - xs) - (x k - xs)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _)
  -- the KKT matrices at the iterates converge to the one at `x⋆`
  have hT : Tendsto (fun k ↦ kktMatrix HL fun i ↦ c' i (x k)) atTop
      (𝓝 (kktMatrix HL fun i ↦ c' i xs)) :=
    tendsto_kktMatrix tendsto_const_nhds fun i ↦ (hc'c i).tendsto.comp hx
  obtain ⟨C, hC⟩ := exists_eventually_norm_le_of_tendsto hK hT
  -- the residual `T k (e (k + 1), ν k) = o(N k)`, `ν k = λ (k + 1) - λ⋆ - μ k`
  have h1 : (fun k ↦ HL (x (k + 1) - xs) -
      ∑ i, (lam (k + 1) i - lams i - μ k i) • c' i (x k)) =o[atTop]
        fun k ↦ ‖x (k + 1) - xs‖ + ‖x k - xs‖ := by
    refine ((hR.trans_isBigO he0N).neg_left.sub (hDM.trans_isBigO hsN)).congr_left fun k ↦ ?_
    have h := sqp_qn_row1 (HL := HL) (xs := xs) (lams := lams) hstep k
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  have h2 : (fun k i ↦ ⟪c' i (x k), x (k + 1) - xs⟫_ℝ) =o[atTop]
      fun k ↦ ‖x (k + 1) - xs‖ + ‖x k - xs‖ :=
    isLittleO_pi.2 fun i ↦ (hrow2 i).trans_isBigO he0N
  have hz : (fun k ↦ kktMatrix HL (fun i ↦ c' i (x k))
      (x (k + 1) - xs, fun i ↦ lam (k + 1) i - lams i - μ k i)) =o[atTop]
        fun k ↦ ‖x (k + 1) - xs‖ + ‖x k - xs‖ := by
    refine (h1.prod_left h2).congr_left fun k ↦ ?_
    simp
  have hzN : (fun k ↦ ((x (k + 1) - xs, fun i ↦ lam (k + 1) i - lams i - μ k i) :
      H × (ι → ℝ))) =o[atTop] fun k ↦ ‖x (k + 1) - xs‖ + ‖x k - xs‖ := by
    refine IsBigO.trans_isLittleO ?_ hz
    rw [isBigO_iff]
    exact ⟨C, hC.mono fun k hk ↦ hk _⟩
  exact isLittleO_of_isLittleO_norm_add (isBigO_fst_prod.trans_isLittleO hzN)

include hL hc hc'c hstat hfeas hx hstep in
/-- **[NW, Theorem 18.5][NW]** (Boggs–Tolle–Wang), the form with multipliers: for the
quasi-Newton SQP iteration (18.9) with matrices `B k` and `x k → x⋆` at a KKT point
`(x⋆, λ⋆)` with an invertible KKT matrix, `x k` converges superlinearly iff
`(B k - ∇²ₓₓL⋆) s k - ∑ i, μ k i ∇c i (x k) = o(‖s k‖)` for some multipliers `μ k`. -/
theorem sqp_isLittleO_sub_iff_exists
    (hK : (kktMatrix HL fun i ↦ c' i xs).IsInvertible) :
    ((fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs) ↔
      ∃ μ : ℕ → ι → ℝ, (fun k ↦ (B k - HL) (x (k + 1) - x k) - ∑ i, μ k i • c' i (x k))
        =o[atTop] fun k ↦ x (k + 1) - x k :=
  ⟨fun h ↦ ⟨_, sqp_isLittleO_sub_sum_of_isLittleO_sub hL hstat hstep h⟩,
    fun ⟨_, h⟩ ↦ sqp_isLittleO_sub_of_isLittleO_sub_sum hL hc hc'c hstat hfeas hx hstep hK h⟩

include hL hc hc'c hstat hfeas hx hstep in
/-- **[NW, Theorem 18.5][NW]** (Boggs–Tolle–Wang): for the quasi-Newton SQP iteration (18.9) with
matrices `B k` and `x k → x⋆` at a KKT point `(x⋆, λ⋆)` with an invertible KKT matrix (given by
LICQ and the second-order sufficient conditions, `ConvexAnalysis.isInvertible_kktMatrix`), `x k`
converges superlinearly iff the projected Dennis–Moré condition (18.63) holds,
`P k (B k - ∇²ₓₓL⋆) s k = o(‖s k‖)`, with `P k` the orthogonal projection onto the null space of
the constraint gradients at `x k`. NW assume Assumptions 18.2 (a local solution, `C²` data with
Lipschitz second derivatives, LICQ, second-order sufficiency) and give no proof. Here
`∇ₓL(·, λ⋆)` and the `c i` are differentiable at `x⋆`, the vectors `c' i (x k)` used in the
iteration need only converge to the gradients `c' i x⋆` (continuity of `c' i` at `x⋆`: an
approximate Jacobian), the multipliers `λ k` do not enter the step, the `B k` need not be
bounded, and the space is any real inner product space. -/
theorem sqp_isLittleO_sub_iff_nullSpaceProj
    (hK : (kktMatrix HL fun i ↦ c' i xs).IsInvertible) :
    ((fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs) ↔
      (fun k ↦ nullSpaceProj (fun i ↦ c' i (x k)) ((B k - HL) (x (k + 1) - x k)))
        =o[atTop] fun k ↦ x (k + 1) - x k := by
  rw [sqp_isLittleO_sub_iff_exists hL hc hc'c hstat hfeas hx hstep hK]
  constructor
  · rintro ⟨μ, hμ⟩
    exact IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by
      rw [one_mul]; exact norm_nullSpaceProj_apply_le_sub _ (μ k))) hμ
  · intro h
    choose μ hμ using fun k ↦ exists_sum_eq_sub_nullSpaceProj (a := fun i ↦ c' i (x k))
      ((B k - HL) (x (k + 1) - x k))
    refine ⟨μ, h.congr_left fun k ↦ ?_⟩
    rw [hμ k]
    abel

end Hyp

end QuasiNewton

end ConvexAnalysis
