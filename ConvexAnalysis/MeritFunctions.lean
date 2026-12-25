/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.SQP
public import ConvexAnalysis.PenaltyMethods
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Merit functions, the Maratos effect and the second-order correction

Merit functions for the nonlinear program `min f` subject to `c i = 0` (`i ∈ E`), `c i ≥ 0`
(`i ∉ E`) of `ConvexAnalysis.NonlinearProgramming`, following [NW, Sections 15.4–15.6][NW]:
exactness, the example of Powell in which every merit function `f + μ h(c)` rejects the SQP step
(the Maratos effect), and the second-order correction, with which the full step is accepted near a
solution that satisfies the second-order sufficient conditions. The last part treats Fletcher's
augmented Lagrangian, which NW call smooth and exact; proved here are stationarity and a strict
local minimum with quadratic growth at a solution, with a threshold for `μ` that depends on the
solution.

## Main definitions

* `ConvexAnalysis.IsExactMeritFunction f S φ`: exact merit functions [NW, Definition 15.1][NW].
* `ConvexAnalysis.l2Penalty f c μ`: the `ℓ₂` merit function `f + μ ‖c‖₂` [NW, (15.25)][NW].
* `ConvexAnalysis.maratosObjective`, `ConvexAnalysis.maratosConstraint`,
  `ConvexAnalysis.maratosStep`: the data of [NW, Example 15.4][NW].
* `ConvexAnalysis.minNormSolution a t`: `Aᵀ (A Aᵀ)⁻¹ t`;
  `ConvexAnalysis.secondOrderCorrection c c' x p`: the second-order correction [NW, (15.36)][NW].
* `ConvexAnalysis.leastSquaresMultiplier g a`: `(A Aᵀ)⁻¹ A g` [NW, (15.27)][NW];
  `ConvexAnalysis.fletcherPenalty f f' c c' μ`: Fletcher's augmented Lagrangian
  [NW, (15.26)][NW].

## Main statements

* `ConvexAnalysis.IsLocalMinOn.isLocalMin_add_mul_comp`: **exactness of `f + μ N(c)`** for equality
  constraints under LICQ, for a function `N` that dominates the norm and `-⟪λ, ·⟫`;
  `ConvexAnalysis.IsLocalMinOn.isLocalMin_l2Penalty`: **the `ℓ₂` function** with threshold `‖λ‖₂`.
* `ConvexAnalysis.isExactMeritFunction_l1Penalty`, `ConvexAnalysis.isExactMeritFunction_l2Penalty`:
  exactness in the sense of Definition 15.1 if the multipliers of all local solutions have a common
  bound; `ConvexAnalysis.licqAt_sin_and_not_isExactMeritFunction_l1Penalty`: LICQ at every
  feasible point does not suffice.
* `ConvexAnalysis.maratos_lt`, `ConvexAnalysis.maratos_merit_lt`: **the Maratos effect**
  [NW, Example 15.4][NW]; `ConvexAnalysis.kktMatrix_maratosStep`: the step is the SQP step;
  `ConvexAnalysis.norm_add_maratosStep_sub`: its error is quadratic.
* `ConvexAnalysis.exists_forall_abs_secondOrderCorrection_le`: **after the second-order correction
  the constraint violation is `O(‖p‖³)`**;
  `ConvexAnalysis.exists_forall_abs_apply_add_add_le`: the same for every correction of size
  `O(‖p‖²)` that solves the linearized constraints at `x + p`;
  `ConvexAnalysis.not_exists_abs_secondOrderCorrection_le_sub`: the order `O(‖x - x⋆‖³)` needs a
  bound on `p`; `ConvexAnalysis.exists_forall_norm_sqpStep_le`: SQP steps near a solution are
  `O(‖x - x⋆‖)`.
* `ConvexAnalysis.exists_forall_l1Penalty_add_lt`: **the corrected full SQP step satisfies the
  sufficient decrease condition** with `η < 1/2` near a solution with LICQ and the second-order
  sufficient conditions, for `μ > ‖λ⋆‖∞` and model Hessians near `∇²ₓₓL(x⋆, λ⋆)`, in finite
  dimension, for all corrections of this kind; for (15.36) it is
  `ConvexAnalysis.exists_forall_l1Penalty_secondOrderCorrection_lt` (with the exact Hessian
  `ConvexAnalysis.IsKKTPoint.exists_forall_l1Penalty_secondOrderCorrection_lt`), for the subproblem
  of [NW, Section 18.3][NW] `ConvexAnalysis.exists_forall_l1Penalty_resolvedStep_lt`.
* `ConvexAnalysis.IsKKTPoint.hasGradientAt_fletcherPenalty`,
  `ConvexAnalysis.IsKKTPoint.exists_forall_add_sq_le_fletcherPenalty`: a KKT point with LICQ is a
  stationary point of Fletcher's function for every `μ`, and under the second-order sufficient
  conditions a strict local minimizer with quadratic growth for all large `μ`.

## Implementation notes

* Exactness of the `ℓ₁` function at one solution is
  `ConvexAnalysis.IsLocalMinOn.isLocalMin_l1Penalty` (`PenaltyMethods.lean`). Definition 15.1 asks
  for one threshold `μ⋆` for all local solutions, while the threshold `‖λ⋆‖∞` belongs to one
  solution. With infinitely many local solutions the two differ: for `min x² / 2` subject to
  `sin x = 0` every `n π` is a local solution with LICQ and multiplier `± n π`, so no `μ` works for
  all of them. NW claim exactness only "under certain assumptions"; a common bound on the
  multipliers is one that suffices.
* The Maratos example is stated in any real inner product space, for a unit vector `e` in place of
  `(1, 0)` and a point `x` of the unit sphere in place of `(cos θ, sin θ)`: the step (15.35) is
  `e - ⟪e, x⟫ x`, and NW's `sin² θ` is `1 - ⟪e, x⟫²`. In dimension one there are no feasible points
  other than `± e`.
* NW write that the correction decreases `‖c(x)‖` "to the order of `‖x k - x⋆‖³`, provided the
  primary step `p k` satisfies `A k p k + c(x k) = 0`". This needs `‖p k‖ = O(‖x k - x⋆‖)` as well,
  which holds for the SQP steps near a solution with LICQ and the second-order sufficient conditions
  if the model Hessians are near `∇²ₓₓL(x⋆, λ⋆)` (`ConvexAnalysis.exists_forall_norm_sqpStep_le`;
  NW may have this case in mind), but does not follow from the linearized constraint:
  at `x k = x⋆` every tangential `p` is allowed, and on the unit sphere the violation after the
  correction is `‖p‖⁴ / 4` (`ConvexAnalysis.maratosConstraint_add_secondOrderCorrection`). The
  statement in terms of `‖p‖` is the correct one.
* The acceptance theorem makes precise what NW say in Sections 15.6 and 18.3 without proof. The two
  sections use different corrections: the minimum norm solution (15.36), and the difference
  `p' - p` to the solution `p'` of the subproblem with the constraint values
  `c i (x + p) - ⟪∇c i x, p⟫`. The theorem assumes that the Hessian `B` of the subproblem is close
  to `∇²ₓₓL(x⋆, λ⋆)`; the exact Hessian `∇²ₓₓL(x, λ)` is, for `(x, λ)` near `(x⋆, λ⋆)`
  (`ConvexAnalysis.IsKKTPoint.exists_forall_l1Penalty_secondOrderCorrection_lt`). No condition on
  `B` alone, such as a positive definite reduced Hessian, is claimed to be enough. `η` may be any
  number `< 1/2`. The proof compares both sides up to `o(‖x - x⋆‖²)`: with `w = x - x⋆` the merit
  function after the step is `f x⋆ + o(‖w‖²)`, and `φ₁(x; μ) + η D` is
  `f x⋆ + (1/2 - η) ⟪∇²ₓₓL⋆ w, w⟫ + (1 - η) (⟪λ⋆, c x⟫ + μ ‖c x‖₁) + o(‖w‖²)`; Finsler's lemma
  bounds this below. The constraint gradients are Lipschitz near `x⋆`; second derivatives are used
  only at `x⋆`.
* For Fletcher's function the least-squares multipliers `λ(y)` satisfy `|λ(y) - λ⋆| ≤ C ‖y - x⋆‖`,
  so it differs from the augmented Lagrangian with fixed `λ⋆` by at most `C ‖y - x⋆‖ ‖c y‖₁`, and
  the results follow from those on the augmented Lagrangian (`AugmentedLagrangian.lean`).
* Left out: the watchdog strategy [NW, Algorithm 15.3][NW], and the second-order correction for
  inequality constraints ([NW, Section 18.3][NW]).
* Mathlib search (December 2026): Mathlib has no merit functions or second-order corrections, and
  searches of its pull requests for "merit function", "Maratos", "exact penalty",
  "second-order correction" and "augmented Lagrangian" found nothing related. Used from Mathlib:
  Gram matrices (`Matrix.det_gram_ne_zero_iff_linearIndependent`).

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006,
  Sections 15.4–15.6 and 18.3 (with Example 18.1).
* [M. J. D. Powell, *Convergence properties of algorithms for nonlinear optimization*][Powell1986],
  SIAM Rev. 28 (1986), 487–500 (the source of Example 15.4, according to NW).

## Tags

merit function, exact penalty, Maratos effect, second-order correction, SQP, augmented Lagrangian,
least-squares multipliers
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### Exact merit functions -/

section Exact

variable {H : Type*} {ι : Type*} [Fintype ι]

/-- **Exact merit functions** [NW, Definition 15.1][NW]: the family `φ(·; μ)` is exact for
`min f` on `S` if there is one `μ₀ > 0` such that for every `μ > μ₀` every local solution is a
local minimizer of `φ(·; μ)`. -/
def IsExactMeritFunction [TopologicalSpace H] (f : H → ℝ) (S : Set H) (φ : ℝ → H → ℝ) : Prop :=
  ∃ μ₀ > 0, ∀ μ > μ₀, ∀ x ∈ S, IsLocalMinOn f S x → IsLocalMin (φ μ) x

/-- The **exact `ℓ₂` merit function** `φ₂(x; μ) = f x + μ ‖c x‖₂` for equality constraints
[NW, (15.25)][NW]. -/
noncomputable def l2Penalty (f : H → ℝ) (c : ι → H → ℝ) (μ : ℝ) (x : H) : ℝ :=
  f x + μ * √(∑ i, c i x ^ 2)

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {c : ι → H → ℝ}
  {f : H → ℝ} {x : H} {lam : ι → ℝ} {μ κ C : ℝ}

omit [Fintype ι] in
/-- Under LICQ with equality constraints only, the gradients of all constraints are linearly
independent. -/
theorem LICQAt.linearIndependent_univ (hL : LICQAt univ c x) :
    LinearIndependent ℝ fun i ↦ gradient (c i) x := by
  simpa [Function.comp_def] using
    hL.comp (fun i : ι ↦ (⟨i, Or.inl (mem_univ i)⟩ : activeSet univ c x))
      fun i j h ↦ congrArg Subtype.val h

/-- **Exactness of `f + μ N(c)`** for equality constraints: let `x` be a local solution of `min f`
subject to `c i = 0` at which LICQ holds, with KKT multiplier `λ`, and let `N ≥ 0` be a function on
`ℝ^ι` with `N 0 = 0`, `‖t‖ ≤ C N t` and `-⟪λ, t⟫ ≤ κ N t` (for a norm `N`, `κ` is the dual norm of
`λ`). Then `x` is a local minimizer of `f + μ N(c)` for every `μ > κ`. Here `f` and the `c i` are
strictly differentiable at `x`. -/
theorem IsLocalMinOn.isLocalMin_add_mul_comp {N : (ι → ℝ) → ℝ}
    (h : IsLocalMinOn f (feasibleSet univ c) x) (hKKT : IsKKTPoint univ f c x lam)
    (hL : LICQAt univ c x) (hN0 : N 0 = 0) (hNC : ∀ t, ‖t‖ ≤ C * N t)
    (hNl : ∀ t, -∑ i, lam i * t i ≤ κ * N t) (hN : ∀ t, 0 ≤ N t) (hκ : κ < μ)
    (hf : HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hc : ∀ i, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x) :
    IsLocalMin (fun y ↦ f y + μ * N (fun i ↦ c i y)) x := by
  have hcx : ∀ i, c i x = 0 := fun i ↦ hKKT.mem_feasibleSet.1 i (mem_univ i)
  set G : H → ι → ℝ := fun y i ↦ c i y
  have hGx : G x = 0 := funext hcx
  set G' : H →L[ℝ] ι → ℝ := ContinuousLinearMap.pi fun i ↦ fderiv ℝ (c i) x
  have hG : HasStrictFDerivAt G G' x := hasStrictFDerivAt_pi.2 hc
  have hG' : G'.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun t ↦ ?_
    obtain ⟨y, hy⟩ := exists_inner_eq_of_linearIndependent hL.linearIndependent_univ t
    exact ⟨y, funext fun i ↦ by simp [G', ← inner_gradient_left, hy]⟩
  obtain ⟨K, hK0, hK⟩ := HasStrictFDerivAt.exists_eventually_norm_sub_le hG hG'
  have hK' : ∀ᶠ y in 𝓝 x, ∃ p, G p = 0 ∧ ‖p - y‖ ≤ K * ‖G y‖ := by
    have h1 : Tendsto (fun y : H ↦ (y, (0 : ι → ℝ))) (𝓝 x) (𝓝 (x, G x)) := by
      rw [hGx]
      exact (continuous_id.prodMk continuous_const).tendsto x
    filter_upwards [h1.eventually hK] with y hy
    simpa using hy
  -- the Lagrangian is strictly differentiable at `x` with derivative `0`
  have hLag : HasStrictFDerivAt (nlpLagrangian f c lam) (0 : H →L[ℝ] ℝ) x := by
    have h1 : HasStrictFDerivAt (nlpLagrangian f c lam)
        (fderiv ℝ f x - ∑ i, lam i • fderiv ℝ (c i) x) x :=
      hf.sub (HasStrictFDerivAt.fun_sum fun i _ ↦ (hc i).const_mul (lam i))
    have h2 := hKKT.fderiv_nlpLagrangian_eq_zero hf.differentiableAt fun i _ ↦
      (hc i).differentiableAt
    rwa [← h1.hasFDerivAt.fderiv, h2] at h1
  set ε := (μ - κ) / (K * |C| + 1)
  have hd : 0 < K * |C| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) hd
  have hs := hLag.isLittleO.def hε
  obtain ⟨δ₁, hδ₁, hs⟩ := Metric.eventually_nhds_iff.1 hs
  obtain ⟨U, hU, hUf⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  obtain ⟨δ₂, hδ₂, hU⟩ := Metric.mem_nhds_iff.1 hU
  have hGc : Tendsto (fun y ↦ K * ‖G y‖ + ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have h1 := (hG.continuousAt.norm.const_mul K).add
      ((continuous_id.sub (continuous_const (y := x))).norm.continuousAt (x := x))
    simpa [ContinuousAt, hGx, Pi.add_def] using h1
  filter_upwards [hK', hGc.eventually (gt_mem_nhds (lt_min hδ₁ hδ₂))] with y ⟨p, hp0, hpy⟩ hy
  have hpx : ‖p - x‖ < min δ₁ δ₂ := by
    calc ‖p - x‖ ≤ ‖p - y‖ + ‖y - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ K * ‖G y‖ + ‖y - x‖ := by gcongr
      _ < _ := hy
  have hyx : ‖y - x‖ < min δ₁ δ₂ := lt_of_le_of_lt
    (le_add_of_nonneg_left (by positivity)) hy
  have hpF : p ∈ feasibleSet univ c := ⟨fun i _ ↦ congrFun hp0 i, fun i hi ↦ absurd (mem_univ i) hi⟩
  have h1 : f x ≤ f p := hUf ⟨hU (by
    rw [mem_ball, dist_eq_norm]; exact hpx.trans_le (min_le_right _ _)), hpF⟩
  have h2 := hs (y := (p, y)) (by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (hpx.trans_le (min_le_left _ _)) (hyx.trans_le (min_le_left _ _)))
  simp only [zero_apply, sub_zero, Real.norm_eq_abs] at h2
  have h3 : nlpLagrangian f c lam p = f p := by
    have : ∀ i, c i p = 0 := congrFun hp0
    simp [nlpLagrangian, this]
  have h4 : ‖p - y‖ ≤ K * (|C| * N (G y)) := by
    refine hpy.trans ?_
    gcongr
    exact (hNC _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hN _))
  have h5 := (le_abs_self _).trans h2
  have h6 : ε * ‖p - y‖ ≤ (μ - κ) * N (G y) := by
    calc ε * ‖p - y‖ ≤ ε * (K * (|C| * N (G y))) := by gcongr
      _ = ε * (K * |C|) * N (G y) := by ring
      _ ≤ ε * (K * |C| + 1) * N (G y) := by
          gcongr
          · exact hN _
          · linarith
      _ = _ := by rw [div_mul_cancel₀ _ hd.ne']
  have h7 := hNl (G y)
  rw [h3, nlpLagrangian] at h5
  have h8 : N (fun i ↦ c i x) = 0 := by rw [← hN0]; exact congrArg N hGx
  rw [h8]
  change _ ≤ f y + μ * N (G y)
  linarith

/-- **Exactness of the `ℓ₂` merit function** [NW, (15.25)][NW]: a local solution of the
equality-constrained problem at which LICQ holds, with multiplier `λ`, is a local minimizer of
`φ₂(·; μ) = f + μ ‖c‖₂` for every `μ > ‖λ‖₂` (the euclidean norm of the multipliers, the dual norm
of the euclidean norm). -/
theorem IsLocalMinOn.isLocalMin_l2Penalty
    (h : IsLocalMinOn f (feasibleSet univ c) x) (hKKT : IsKKTPoint univ f c x lam)
    (hL : LICQAt univ c x) (hμ : √(∑ i, lam i ^ 2) < μ)
    (hf : HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hc : ∀ i, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x) :
    IsLocalMin (l2Penalty f c μ) x := by
  refine IsLocalMinOn.isLocalMin_add_mul_comp (N := fun t ↦ √(∑ i, t i ^ 2)) (C := 1)
    (κ := √(∑ i, lam i ^ 2)) h hKKT hL (by simp) (fun t ↦ ?_) (fun t ↦ ?_)
    (fun t ↦ Real.sqrt_nonneg _) hμ hf hc
  · rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ t j ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  · have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ -lam i) t
    simpa [Finset.sum_neg_distrib] using this

/-- **The `ℓ₁` merit function is exact** in the sense of [NW, Definition 15.1][NW] if at every local
solution LICQ holds and there is a KKT multiplier with `|λ i| ≤ M`, for one `M`, and at every
feasible point `f` and the active `c i` are strictly differentiable and the inactive `c i`
continuous. The common bound is needed:
`ConvexAnalysis.licqAt_sin_and_not_isExactMeritFunction_l1Penalty`. -/
theorem isExactMeritFunction_l1Penalty {E : Set ι} {M : ℝ}
    (h : ∀ x ∈ feasibleSet E c, IsLocalMinOn f (feasibleSet E c) x →
      LICQAt E c x ∧ ∃ lam, IsKKTPoint E f c x lam ∧ ∀ i, |lam i| ≤ M)
    (hf : ∀ x ∈ feasibleSet E c, HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hc : ∀ x ∈ feasibleSet E c, ∀ i ∈ activeSet E c x,
      HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hcont : ∀ x ∈ feasibleSet E c, ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) :
    IsExactMeritFunction f (feasibleSet E c) (l1Penalty E f c) := by
  refine ⟨max M 1, by positivity, fun μ hμ x hx hmin ↦ ?_⟩
  obtain ⟨hL, lam, hKKT, hlam⟩ := h x hx hmin
  exact IsLocalMinOn.isLocalMin_l1Penalty hmin hKKT hL
    (fun i ↦ (hlam i).trans_lt ((le_max_left _ _).trans_lt hμ)) (hf x hx) (hc x hx)
    (hcont x hx)

/-- **The `ℓ₂` merit function is exact** in the sense of [NW, Definition 15.1][NW], for equality
constraints, if at every local solution LICQ holds and there is a KKT multiplier with `‖λ‖₂ ≤ M`,
for one `M`, and `f`, `c i` are strictly differentiable at every feasible point. -/
theorem isExactMeritFunction_l2Penalty {M : ℝ}
    (h : ∀ x ∈ feasibleSet univ c, IsLocalMinOn f (feasibleSet univ c) x →
      LICQAt univ c x ∧ ∃ lam, IsKKTPoint univ f c x lam ∧ √(∑ i, lam i ^ 2) ≤ M)
    (hf : ∀ x ∈ feasibleSet univ c, HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hc : ∀ x ∈ feasibleSet univ c, ∀ i, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x) :
    IsExactMeritFunction f (feasibleSet univ c) (l2Penalty f c) := by
  refine ⟨max M 1, by positivity, fun μ hμ x hx hmin ↦ ?_⟩
  obtain ⟨hL, lam, hKKT, hlam⟩ := h x hx hmin
  exact IsLocalMinOn.isLocalMin_l2Penalty hmin hKKT hL (hlam.trans_lt ((le_max_left _ _).trans_lt
    hμ)) (hf x hx) (hc x hx)

/-- **LICQ at every feasible point does not make the `ℓ₁` merit function exact** in the sense of
[NW, Definition 15.1][NW], which asks for one threshold for all local solutions: for `min x² / 2`
subject to `sin x = 0` every `n π` is a local solution with multiplier `± n π`, and it is not a
local minimizer of `x² / 2 + μ |sin x|` for `n π > μ > 0`. -/
theorem licqAt_sin_and_not_isExactMeritFunction_l1Penalty :
    (∀ x ∈ feasibleSet univ fun _ : Unit ↦ Real.sin,
      LICQAt univ (fun _ : Unit ↦ Real.sin) x) ∧
    ¬IsExactMeritFunction (fun x : ℝ ↦ x ^ 2 / 2) (feasibleSet univ fun _ : Unit ↦ Real.sin)
      (l1Penalty univ (fun x ↦ x ^ 2 / 2) fun _ : Unit ↦ Real.sin) := by
  constructor
  · intro x hx
    have h0 : Real.sin x = 0 := hx.1 () (mem_univ _)
    refine (linearIndependent_subsingleton_index_iff _).2 fun i hi ↦ ?_
    have h1 : fderiv ℝ Real.sin x 1 = Real.cos x := by
      rw [fderiv_apply_one_eq_deriv, Real.deriv_sin]
    rw [← inner_gradient_left, hi, inner_zero_left] at h1
    have := Real.sin_sq_add_cos_sq x
    rw [h0, ← h1] at this
    norm_num at this
  · rintro ⟨μ₀, hμ₀, h⟩
    set μ := μ₀ + 1
    obtain ⟨n, hn⟩ := exists_nat_gt μ
    set x : ℝ := n * Real.pi with hx
    have hxμ : μ < x := by nlinarith [Real.pi_gt_three, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hsx : Real.sin x = 0 := Real.sin_nat_mul_pi n
    have hxF : x ∈ feasibleSet univ fun _ : Unit ↦ Real.sin :=
      ⟨fun _ _ ↦ hsx, fun i hi ↦ absurd (mem_univ i) hi⟩
    have hmin : IsLocalMinOn (fun x : ℝ ↦ x ^ 2 / 2)
        (feasibleSet univ fun _ : Unit ↦ Real.sin) x := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x Real.pi_pos),
        self_mem_nhdsWithin] with y hy hyF
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 (hyF.1 () (mem_univ _))
      rw [mem_ball, Real.dist_eq, ← hm, hx] at hy
      have h1 : |((m - n : ℤ) : ℝ)| * Real.pi < 1 * Real.pi := by
        rw [one_mul]
        calc |((m - n : ℤ) : ℝ)| * Real.pi = |(m : ℝ) * Real.pi - n * Real.pi| := by
              rw [← sub_mul, abs_mul, abs_of_pos Real.pi_pos]
              push_cast
              rfl
          _ < Real.pi := hy
      have h2 := lt_of_mul_lt_mul_right h1 Real.pi_pos.le
      have h3 : m - n = 0 := by
        rw [← Int.abs_lt_one_iff]
        exact_mod_cast h2
      have h4 : (m : ℝ) = n := by
        have : m = n := by omega
        rw [this]
        simp
      have h5 : y = x := by rw [← hm, h4, hx]
      rw [h5]
    have h1 := h μ (by simp [μ]) x hxF hmin
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    set t := min (δ / 2) (x - μ)
    have ht0 : 0 < t := lt_min (half_pos hδ) (by linarith)
    have ht1 : t ≤ δ / 2 := min_le_left _ _
    have ht2 : t ≤ x - μ := min_le_right _ _
    have h3 := h2 (y := x - t) (by
      rw [Real.dist_eq, show x - t - x = -t by ring, abs_neg, abs_of_pos ht0]
      linarith)
    simp only [l1Penalty, l1Infeasibility_univ, Finset.univ_unique, Finset.sum_singleton, hsx,
      abs_zero, mul_zero, add_zero] at h3
    have h4 : |Real.sin (x - t)| ≤ t := by
      rw [Real.sin_sub, hsx, zero_mul, zero_sub, abs_neg, abs_mul]
      calc |Real.cos x| * |Real.sin t| ≤ 1 * |t| :=
            mul_le_mul (Real.abs_cos_le_one x) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
        _ = t := by rw [one_mul, abs_of_pos ht0]
    have h5 : μ * |Real.sin (x - t)| ≤ μ * t := by gcongr
    nlinarith

end Exact

/-! ### The Maratos effect -/

section Maratos

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e x : H}

/-- The objective `f y = 2 (‖y‖² - 1) - ⟪e, y⟫` of [NW, Example 15.4][NW], for a unit vector `e`
(`e = (1, 0)` in NW). -/
noncomputable def maratosObjective (e y : H) : ℝ := 2 * (‖y‖ ^ 2 - 1) - ⟪e, y⟫_ℝ

/-- The constraint `c y = ‖y‖² - 1 = 0` of [NW, Example 15.4][NW]. -/
def maratosConstraint (_ : Unit) (y : H) : ℝ := ‖y‖ ^ 2 - 1

/-- The step `p = e - ⟪e, x⟫ x` of [NW, (15.35)][NW], the projection of `e` onto the tangent space
of the sphere at `x`. For `e = (1, 0)` and `x = (cos θ, sin θ)` it is
`(sin² θ, -sin θ cos θ)`. -/
noncomputable def maratosStep (e x : H) : H := e - ⟪e, x⟫_ℝ • x

/-- `‖p‖² = 1 - ⟪e, x⟫²`. -/
theorem norm_maratosStep_sq (he : ‖e‖ = 1) (hx : ‖x‖ = 1) :
    ‖maratosStep e x‖ ^ 2 = 1 - ⟪e, x⟫_ℝ ^ 2 := by
  rw [maratosStep, norm_sub_sq_real, real_inner_smul_right, norm_smul, he, hx, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

/-- The step is tangential: `⟪x, p⟫ = 0`. -/
theorem inner_maratosStep (hx : ‖x‖ = 1) : ⟪x, maratosStep e x⟫_ℝ = 0 := by
  rw [maratosStep, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx,
    real_inner_comm]
  ring

/-- **The step (15.35) is the SQP step** for `B = I = ∇²ₓₓL(x⋆, λ⋆)` at every point of the unit
sphere [NW, Example 18.1][NW], with the multiplier `2 - ⟪e, x⟫ / 2`. -/
theorem kktMatrix_maratosStep (hx : ‖x‖ = 1) :
    kktMatrix (ContinuousLinearMap.id ℝ H) (fun _ : Unit ↦ (2 : ℝ) • x)
      (maratosStep e x, fun _ ↦ 2 - ⟪e, x⟫_ℝ / 2) =
      (-((4 : ℝ) • x - e), fun i ↦ -maratosConstraint i x) := by
  rw [kktMatrix_apply]
  refine Prod.ext ?_ (funext fun _ ↦ ?_)
  · simp only [ContinuousLinearMap.id_apply, Finset.univ_unique, Finset.sum_singleton, maratosStep]
    module
  · simp only [real_inner_smul_left, inner_maratosStep hx, maratosConstraint, hx]
    norm_num

/-- **The error of the step is quadratic**: `‖x + p - x⋆‖ = ‖x - x⋆‖² / 2` for `x⋆ = e`. -/
theorem norm_add_maratosStep_sub (he : ‖e‖ = 1) (hx : ‖x‖ = 1) :
    ‖x + maratosStep e x - e‖ = ‖x - e‖ ^ 2 / 2 := by
  have h1 : x + maratosStep e x - e = (1 - ⟪e, x⟫_ℝ) • x := by
    rw [maratosStep]
    module
  have h2 : ⟪e, x⟫_ℝ ≤ 1 := by
    have := real_inner_le_norm e x
    rwa [he, hx, one_mul] at this
  rw [h1, norm_smul, hx, mul_one, Real.norm_of_nonneg (by linarith), norm_sub_sq_real, he, hx,
    real_inner_comm]
  ring

/-- The constraint after the step: `c (x + p) = 1 - ⟪e, x⟫²`. -/
theorem maratosConstraint_add_maratosStep (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (i : Unit) :
    maratosConstraint i (x + maratosStep e x) = 1 - ⟪e, x⟫_ℝ ^ 2 := by
  rw [maratosConstraint, norm_add_sq_real, inner_maratosStep hx, norm_maratosStep_sq he hx, hx]
  ring

/-- The objective after the step: `f (x + p) = f x + (1 - ⟪e, x⟫²)`. -/
theorem maratosObjective_add_maratosStep (he : ‖e‖ = 1) (hx : ‖x‖ = 1) :
    maratosObjective e (x + maratosStep e x) = maratosObjective e x + (1 - ⟪e, x⟫_ℝ ^ 2) := by
  have h1 := maratosConstraint_add_maratosStep he hx ()
  rw [maratosConstraint] at h1
  rw [maratosObjective, maratosObjective, h1, inner_add_right, maratosStep, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, he, hx]
  ring

/-- `⟪e, x⟫² < 1` for unit vectors `x ≠ ±e`. -/
theorem inner_sq_lt_one (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (h1 : x ≠ e) (h2 : x ≠ -e) :
    ⟪e, x⟫_ℝ ^ 2 < 1 := by
  have h3 : 0 < ‖x - e‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 h1)
    positivity
  have h4 : 0 < ‖x + e‖ ^ 2 := by
    have := norm_pos_iff.2 (fun h ↦ h2 (eq_neg_of_add_eq_zero_left h) : x + e ≠ 0)
    positivity
  rw [norm_sub_sq_real, he, hx, real_inner_comm] at h3
  rw [norm_add_sq_real, he, hx, real_inner_comm] at h4
  nlinarith

/-- **The Maratos effect** [NW, Example 15.4][NW]: from every feasible `x ≠ ±e`, also arbitrarily
close to the solution `e`, the step (15.35) increases both the objective and the constraint
violation, although its error is quadratic (`ConvexAnalysis.norm_add_maratosStep_sub`) and it is
the SQP step for the Hessian of the Lagrangian at the solution
(`ConvexAnalysis.kktMatrix_maratosStep`). -/
theorem maratos_lt (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (h1 : x ≠ e) (h2 : x ≠ -e) :
    maratosObjective e x < maratosObjective e (x + maratosStep e x) ∧
      |maratosConstraint () x| < |maratosConstraint () (x + maratosStep e x)| := by
  have h3 := inner_sq_lt_one he hx h1 h2
  rw [maratosObjective_add_maratosStep he hx, maratosConstraint_add_maratosStep he hx,
    maratosConstraint, hx]
  refine ⟨by linarith, ?_⟩
  rw [abs_of_pos (by linarith : 0 < 1 - ⟪e, x⟫_ℝ ^ 2)]
  norm_num
  exact (sq_lt_one_iff_abs_lt_one _).1 h3

/-- **Every merit function `f + μ h(c)` rejects the step** [NW, Section 15.5][NW]: for `h ≥ 0` with
`h 0 = 0` and `μ ≥ 0`, the step (15.35) from a feasible `x ≠ ±e` increases `f + μ h(c)`. -/
theorem maratos_merit_lt (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (h1 : x ≠ e) (h2 : x ≠ -e) {h : ℝ → ℝ}
    (hh : ∀ t, 0 ≤ h t) (hh0 : h 0 = 0) {μ : ℝ} (hμ : 0 ≤ μ) :
    maratosObjective e x + μ * h (maratosConstraint () x) <
      maratosObjective e (x + maratosStep e x) +
        μ * h (maratosConstraint () (x + maratosStep e x)) := by
  have h3 : maratosConstraint () x = 0 := by rw [maratosConstraint, hx]; norm_num
  rw [h3, hh0, mul_zero, add_zero]
  exact (maratos_lt he hx h1 h2).1.trans_le (le_add_of_nonneg_right (mul_nonneg hμ (hh _)))

variable [CompleteSpace H]

/-- `∇c y = 2 y`. -/
theorem hasGradientAt_maratosConstraint (i : Unit) (y : H) :
    HasGradientAt (maratosConstraint i) ((2 : ℝ) • y) y := by
  have hdual : InnerProductSpace.toDual ℝ H ((2 : ℝ) • y) = (2 : ℕ) • innerSL ℝ y := by
    ext z
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hasGradientAt_iff_hasFDerivAt, hdual]
  exact (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const 1

/-- `∇f y = 4 y - e`. -/
theorem hasGradientAt_maratosObjective (e y : H) :
    HasGradientAt (maratosObjective e) ((4 : ℝ) • y - e) y := by
  have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_maratosConstraint () y)).const_mul 2
  have h2 := h1.sub (innerSL ℝ e).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h2 using 1
  · funext z
    simp [maratosObjective, maratosConstraint]
  · ext z
    simp [InnerProductSpace.toDual_apply_apply]
    ring

/-- `x⋆ = e` is a KKT point with multiplier `3/2` [NW, Example 15.4][NW]. -/
theorem isKKTPoint_maratos (he : ‖e‖ = 1) :
    IsKKTPoint univ (maratosObjective e) maratosConstraint e fun _ ↦ 3 / 2 := by
  have h0 : ∀ i, maratosConstraint i e = 0 := fun i ↦ by rw [maratosConstraint, he]; norm_num
  refine ⟨⟨fun i _ ↦ h0 i, fun i hi ↦ absurd (mem_univ i) hi⟩, ?_,
    fun i hi ↦ absurd (mem_univ i) hi, fun i ↦ by rw [h0, mul_zero]⟩
  rw [(hasGradientAt_maratosObjective e e).gradient]
  simp only [(hasGradientAt_maratosConstraint _ e).gradient, Finset.univ_unique,
    Finset.sum_singleton]
  module

omit [CompleteSpace H] in
/-- `x⋆ = e` is a global solution of the problem of [NW, Example 15.4][NW]. -/
theorem isMinOn_maratos (he : ‖e‖ = 1) :
    IsMinOn (maratosObjective e) (feasibleSet univ maratosConstraint) e := by
  refine isMinOn_iff.2 fun y hy ↦ ?_
  have h1 : ‖y‖ ^ 2 - 1 = 0 := hy.1 () (mem_univ _)
  have h2 : ‖y‖ = 1 := by
    have := norm_nonneg y
    nlinarith
  have h3 := real_inner_le_norm e y
  rw [he, h2, one_mul] at h3
  rw [maratosObjective, maratosObjective, h1, he, real_inner_self_eq_norm_sq, he]
  linarith

/-- The gradient of the Lagrangian with multiplier `3/2` is `y - e`, so its Hessian
`∇²ₓₓL(x⋆, λ⋆)` is the identity [NW, Example 15.4][NW]. -/
theorem hasGradientAt_nlpLagrangian_maratos (e y : H) :
    HasGradientAt (nlpLagrangian (maratosObjective e) maratosConstraint fun _ : Unit ↦ 3 / 2)
      (y - e) y := by
  have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_maratosObjective e y)).sub
    ((hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_maratosConstraint () y)).const_mul (3 / 2))
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h1 using 1
  · funext z
    simp [nlpLagrangian]
  · ext z
    simp [InnerProductSpace.toDual_apply_apply]
    ring

end Maratos

/-! ### The second-order correction -/

section Correction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {a : ι → H} {t : ι → ℝ}

open Classical in
/-- The combination `Aᵀ (A Aᵀ)⁻¹ t` of the vectors `a i` (the rows of `A`): the minimum norm
solution of `⟪a i, v⟫ = t i` for linearly independent `a i`
(`ConvexAnalysis.inner_minNormSolution`, `ConvexAnalysis.norm_minNormSolution_le`). -/
noncomputable def minNormSolution (a : ι → H) (t : ι → ℝ) : H :=
  ∑ i, ((Matrix.gram ℝ a)⁻¹.mulVec t) i • a i

/-- The **second-order correction** `p̂ = -Aᵀ (A Aᵀ)⁻¹ c(x + p)` of [NW, (15.36)][NW] for
equality constraints, with `A` the Jacobian of `c` at `x`. -/
noncomputable def secondOrderCorrection (c : ι → H → ℝ) (c' : ι → H → H) (x p : H) : H :=
  -minNormSolution (fun i ↦ c' i x) fun i ↦ c i (x + p)

open Classical in
/-- `⟪a i, Aᵀ (A Aᵀ)⁻¹ t⟫ = t i` for linearly independent `a i`. -/
theorem inner_minNormSolution (ha : LinearIndependent ℝ a) (i : ι) :
    ⟪a i, minNormSolution a t⟫_ℝ = t i := by
  have hdet : IsUnit (Matrix.gram ℝ a).det :=
    isUnit_iff_ne_zero.2 (Matrix.det_gram_ne_zero_iff_linearIndependent.2 ha)
  have h1 : (Matrix.gram ℝ a).mulVec ((Matrix.gram ℝ a)⁻¹.mulVec t) = t := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h2 := congrFun h1 i
  rw [Matrix.mulVec, dotProduct] at h2
  rw [minNormSolution, inner_sum, ← h2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, Matrix.gram_apply, mul_comm]

open Classical in
/-- `Aᵀ (A Aᵀ)⁻¹ t` has the least norm among the solutions of `⟪a i, v⟫ = t i`. -/
theorem norm_minNormSolution_le (ha : LinearIndependent ℝ a) {v : H}
    (hv : ∀ i, ⟪a i, v⟫_ℝ = t i) : ‖minNormSolution a t‖ ≤ ‖v‖ := by
  have h1 : ⟪minNormSolution a t, v - minNormSolution a t⟫_ℝ = 0 := by
    conv_lhs => rw [minNormSolution, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right, hv, ← minNormSolution, inner_minNormSolution ha,
      sub_self, mul_zero]
  have h2 : ‖v‖ ^ 2 = ‖minNormSolution a t‖ ^ 2 + ‖v - minNormSolution a t‖ ^ 2 := by
    have := norm_add_sq_real (minNormSolution a t) (v - minNormSolution a t)
    rw [add_sub_cancel, h1] at this
    linarith
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖v - minNormSolution a t‖]) (norm_nonneg _)

/-- **The second-order correction solves the linearization at `x + p`** [NW, Section 15.6][NW]:
`⟪∇c i x, p̂⟫ + c i (x + p) = 0`, for linearly independent gradients. -/
theorem inner_secondOrderCorrection {c : ι → H → ℝ} {c' : ι → H → H} {x p : H}
    (ha : LinearIndependent ℝ fun i ↦ c' i x) (i : ι) :
    ⟪c' i x, secondOrderCorrection c c' x p⟫_ℝ + c i (x + p) = 0 := by
  rw [secondOrderCorrection, inner_neg_right, inner_minNormSolution ha]
  ring

/-- **The second-order correction is the minimum norm solution** of `⟪∇c i x, q⟫ + c i (x + p) = 0`
[NW, Section 15.6][NW]. -/
theorem norm_secondOrderCorrection_le {c : ι → H → ℝ} {c' : ι → H → H} {x p q : H}
    (ha : LinearIndependent ℝ fun i ↦ c' i x) (hq : ∀ i, ⟪c' i x, q⟫_ℝ + c i (x + p) = 0) :
    ‖secondOrderCorrection c c' x p‖ ≤ ‖q‖ := by
  rw [secondOrderCorrection, norm_neg, ← norm_neg q]
  refine norm_minNormSolution_le ha fun i ↦ ?_
  rw [inner_neg_right]
  linarith [hq i]

open Classical in
/-- Near linearly independent vectors `a₀ i`, the vectors `a i` are linearly independent and the
entries of `(A Aᵀ)⁻¹` are bounded. -/
theorem exists_eventually_abs_gram_inv_le {a₀ : ι → H} (ha : LinearIndependent ℝ a₀) :
    ∃ κ, 0 ≤ κ ∧ ∀ᶠ a in 𝓝 a₀, LinearIndependent ℝ a ∧ ∀ i j, |(Matrix.gram ℝ a)⁻¹ i j| ≤ κ := by
  have hdet : (Matrix.gram ℝ a₀).det ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.2 ha
  have hG : Continuous fun a : ι → H ↦ Matrix.gram ℝ a :=
    continuous_matrix fun i j ↦ (continuous_apply i).inner (continuous_apply j)
  have hinv : ContinuousAt (fun a : ι → H ↦ (Matrix.gram ℝ a)⁻¹) a₀ := by
    refine ContinuousAt.comp (f := fun a : ι → H ↦ Matrix.gram ℝ a) (g := Inv.inv)
      (continuousAt_matrix_inv _ ?_) hG.continuousAt
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
  have hM : ContinuousAt (fun a : ι → H ↦ ∑ i, ∑ j, |(Matrix.gram ℝ a)⁻¹ i j|) a₀ :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      ((continuous_apply_apply i j).continuousAt.comp hinv).abs
  have hdet' : ∀ᶠ a in 𝓝 a₀, (Matrix.gram ℝ a).det ≠ 0 :=
    (hG.matrix_det.continuousAt (x := a₀)).eventually_ne hdet
  refine ⟨∑ i, ∑ j, |(Matrix.gram ℝ a₀)⁻¹ i j| + 1, by positivity, ?_⟩
  filter_upwards [hdet', hM.eventually (gt_mem_nhds (lt_add_one _))] with a h1 h2
  refine ⟨Matrix.det_gram_ne_zero_iff_linearIndependent.1 h1, fun i j ↦ le_trans ?_ h2.le⟩
  exact (Finset.single_le_sum (f := fun j ↦ |(Matrix.gram ℝ a)⁻¹ i j|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun i ↦ ∑ j, |(Matrix.gram ℝ a)⁻¹ i j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

open Classical in
/-- The entries of `(A Aᵀ)⁻¹ t` are bounded by `κ ∑ j, |t j|`. -/
theorem abs_gram_inv_mulVec_le {κ : ℝ} (h : ∀ i j, |(Matrix.gram ℝ a)⁻¹ i j| ≤ κ) (i : ι) :
    |((Matrix.gram ℝ a)⁻¹.mulVec t) i| ≤ κ * ∑ j, |t j| := by
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)

open Classical in
/-- **The minimum norm solution is bounded uniformly** near linearly independent vectors. -/
theorem exists_eventually_norm_minNormSolution_le {a₀ : ι → H} (ha : LinearIndependent ℝ a₀) :
    ∃ κ, 0 ≤ κ ∧ ∀ᶠ a in 𝓝 a₀, LinearIndependent ℝ a ∧
      ∀ t, ‖minNormSolution a t‖ ≤ κ * ∑ j, |t j| := by
  obtain ⟨κ, hκ, h⟩ := exists_eventually_abs_gram_inv_le ha
  have hS : ContinuousAt (fun a : ι → H ↦ ∑ i, ‖a i‖) a₀ :=
    tendsto_finsetSum _ fun i _ ↦ (continuous_apply i).continuousAt.norm
  refine ⟨κ * (∑ i, ‖a₀ i‖ + 1), by positivity, ?_⟩
  filter_upwards [h, hS.eventually (gt_mem_nhds (lt_add_one _))] with a ⟨h1, h2⟩ h3
  refine ⟨h1, fun t ↦ ?_⟩
  have ht : 0 ≤ ∑ j, |t j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc ‖minNormSolution a t‖ ≤ ∑ i, ‖((Matrix.gram ℝ a)⁻¹.mulVec t) i • a i‖ := norm_sum_le _ _
    _ ≤ ∑ i, κ * (∑ j, |t j|) * ‖a i‖ := by
        gcongr with i
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (abs_gram_inv_mulVec_le h2 i) (norm_nonneg _)
    _ = κ * (∑ j, |t j|) * ∑ i, ‖a i‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ κ * (∑ j, |t j|) * (∑ i, ‖a₀ i‖ + 1) := by gcongr
    _ = _ := by ring

omit [Fintype ι] in
/-- **Linearization error against a fixed vector**: if `g` has the gradient `g'` on the segment
from `y` to `z` and `‖g' ξ - v‖ ≤ C` there, then `|g z - g y - ⟪v, z - y⟫| ≤ C ‖z - y‖`. -/
theorem abs_sub_sub_inner_le_of_segment [CompleteSpace H] {g : H → ℝ} {g' : H → H} {y z v : H}
    {C : ℝ} (hg : ∀ ξ ∈ segment ℝ y z, HasGradientAt g (g' ξ) ξ)
    (hC : ∀ ξ ∈ segment ℝ y z, ‖g' ξ - v‖ ≤ C) : |g z - g y - ⟪v, z - y⟫_ℝ| ≤ C * ‖z - y‖ := by
  have h1 := (convex_segment (𝕜 := ℝ) y z).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := g) (f' := fun ξ ↦ (InnerProductSpace.toDual ℝ H (g' ξ) : H →L[ℝ] ℝ))
    (φ := (InnerProductSpace.toDual ℝ H v : H →L[ℝ] ℝ)) (C := C)
    (fun ξ hξ ↦ (hasGradientAt_iff_hasFDerivAt.1 (hg ξ hξ)).hasFDerivWithinAt)
    (fun ξ hξ ↦ by rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hC ξ hξ)
    (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
  simpa [InnerProductSpace.toDual_apply_apply] using h1

variable [CompleteSpace H] {c : ι → H → ℝ} {c' : ι → H → H} {xs : H} {r L : ℝ}

omit [Fintype ι] in
/-- The constraint violation after a step that satisfies the linearized constraint is quadratic in
the step, for a gradient that is `L`-Lipschitz on a ball. -/
theorem abs_apply_add_le_mul_sq {i : ι} (hc : ∀ y ∈ ball xs r, HasGradientAt (c i) (c' i y) y)
    (hL : ∀ y ∈ ball xs r, ∀ z ∈ ball xs r, ‖c' i y - c' i z‖ ≤ L * ‖y - z‖) {x p : H}
    (hx : x ∈ ball xs r) (hxp : x + p ∈ ball xs r) (hp : ⟪c' i x, p⟫_ℝ = -c i x) :
    |c i (x + p)| ≤ |L| * ‖p‖ ^ 2 := by
  have hseg := (convex_ball xs r).segment_subset hx hxp
  have h2 := abs_sub_sub_inner_le_of_segment (g := c i) (g' := c' i) (v := c' i x)
    (C := |L| * ‖p‖) (fun ξ hξ ↦ hc ξ (hseg hξ)) fun ξ hξ ↦ by
      refine (hL ξ (hseg hξ) x hx).trans ?_
      have h3 := norm_sub_le_of_mem_segment hξ
      rw [add_sub_cancel_left] at h3
      exact (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)).trans (by gcongr)
  rw [add_sub_cancel_left, hp, sub_neg_eq_add, sub_add_cancel] at h2
  linarith [h2]

omit [Fintype ι] in
/-- **Every correction `q = O(‖p‖²)` that solves the constraint linearized at `x + p`,
`⟪∇c i x, q⟫ + c i (x + p) = 0`, makes the violation cubic in the step**, for gradients that are
`L`-Lipschitz on a ball around `x⋆`: for every `K` there are `C` and `δ > 0` such that
`|c i (x + p + q)| ≤ C ‖p‖³` for all `x` within `δ` of `x⋆`, `‖p‖ < δ` and such `q` with
`‖q‖ ≤ K ‖p‖²`. The step `p` may be any vector. The corrections of [NW, (15.36)][NW] and
[NW, Section 18.3][NW] are of this kind. -/
theorem exists_forall_abs_apply_add_add_le (hr : 0 < r)
    (hc : ∀ i, ∀ y ∈ ball xs r, HasGradientAt (c i) (c' i y) y)
    (hL : ∀ i, ∀ y ∈ ball xs r, ∀ z ∈ ball xs r, ‖c' i y - c' i z‖ ≤ L * ‖y - z‖) (K : ℝ) :
    ∃ C, 0 ≤ C ∧ ∃ δ > 0, ∀ x p q : H, ‖x - xs‖ < δ → ‖p‖ < δ →
      (∀ i, ⟪c' i x, q⟫_ℝ = -c i (x + p)) → ‖q‖ ≤ K * ‖p‖ ^ 2 →
      ∀ i, |c i (x + p + q)| ≤ C * ‖p‖ ^ 3 := by
  set C₁ := |K|
  have hC₁ : 0 ≤ C₁ := abs_nonneg K
  set δ := min 1 (r / (3 + C₁))
  have hδr : δ * (3 + C₁) ≤ r := by
    have : δ ≤ r / (3 + C₁) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨|L| * (1 + C₁) * C₁, by positivity, δ, hδ0, fun x p q hx hp hAq hqK i ↦ ?_⟩
  have hp1 : ‖p‖ ≤ 1 := hp.le.trans (min_le_left _ _)
  have hp0 := norm_nonneg p
  have hq : ‖q‖ ≤ C₁ * ‖p‖ ^ 2 := hqK.trans (by gcongr; exact le_abs_self K)
  have hq' : ‖q‖ ≤ C₁ * ‖p‖ := hq.trans (by gcongr; nlinarith)
  have hxr : x ∈ ball xs r := by
    rw [mem_ball, dist_eq_norm]
    nlinarith [mul_nonneg hδ0.le hC₁]
  have hxpr : x + p ∈ ball xs r := by
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    have := norm_add_le (x - xs) p
    nlinarith [mul_nonneg hδ0.le hC₁]
  have hxqr : x + p + q ∈ ball xs r := by
    rw [mem_ball, dist_eq_norm, show x + p + q - xs = (x - xs) + p + q by abel]
    have h2 := norm_add₃_le (a := x - xs) (b := p) (c := q)
    have h3 : C₁ * ‖p‖ ≤ C₁ * δ := by gcongr
    nlinarith
  have hball := convex_ball xs r
  have h2 := abs_sub_sub_inner_le_of_segment (g := c i) (g' := c' i) (v := c' i x)
    (C := |L| * (‖p‖ + ‖q‖)) (fun ξ hξ ↦ hc i ξ (hball.segment_subset hxpr hxqr hξ)) fun ξ hξ ↦ by
      refine (hL i ξ (hball.segment_subset hxpr hxqr hξ) x hxr).trans ?_
      have h3 := norm_sub_le_of_mem_segment hξ
      rw [add_sub_cancel_left] at h3
      have h4 : ‖ξ - x‖ ≤ ‖p‖ + ‖q‖ := by
        calc ‖ξ - x‖ = ‖p + (ξ - (x + p))‖ := by congr 1; abel
          _ ≤ ‖p‖ + ‖ξ - (x + p)‖ := norm_add_le _ _
          _ ≤ _ := by gcongr
      exact (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)).trans (by gcongr)
  rw [add_sub_cancel_left, hAq i, sub_neg_eq_add, sub_add_cancel] at h2
  calc |c i (x + p + q)| ≤ |L| * (‖p‖ + ‖q‖) * ‖q‖ := h2
    _ ≤ |L| * (‖p‖ + C₁ * ‖p‖) * (C₁ * ‖p‖ ^ 2) := by gcongr
    _ = |L| * (1 + C₁) * C₁ * ‖p‖ ^ 3 := by ring

/-- **The second-order correction makes the constraint violation cubic in the step**
[NW, Section 15.6][NW]: let the `c i` have gradients `c' i` that are `L`-Lipschitz on a ball around
`x⋆` and linearly independent at `x⋆`. Then there are `C` and `δ > 0` such that for `x` within `δ`
of `x⋆` and every step `‖p‖ < δ` with `⟪∇c i x, p⟫ + c i x = 0`, the correction `p̂` satisfies
`‖p̂‖ ≤ C ‖p‖²` and `|c i (x + p + p̂)| ≤ C ‖p‖³`. The point `x⋆` need not be feasible. NW write
`‖x - x⋆‖³`, which is false without a bound on `p`
(`ConvexAnalysis.not_exists_abs_secondOrderCorrection_le_sub`). -/
theorem exists_forall_abs_secondOrderCorrection_le (hr : 0 < r)
    (hc : ∀ i, ∀ y ∈ ball xs r, HasGradientAt (c i) (c' i y) y)
    (hL : ∀ i, ∀ y ∈ ball xs r, ∀ z ∈ ball xs r, ‖c' i y - c' i z‖ ≤ L * ‖y - z‖)
    (ha : LinearIndependent ℝ fun i ↦ c' i xs) :
    ∃ C, 0 ≤ C ∧ ∃ δ > 0, ∀ x p : H, ‖x - xs‖ < δ → ‖p‖ < δ →
      (∀ i, ⟪c' i x, p⟫_ℝ = -c i x) →
      ‖secondOrderCorrection c c' x p‖ ≤ C * ‖p‖ ^ 2 ∧
        ∀ i, |c i (x + p + secondOrderCorrection c c' x p)| ≤ C * ‖p‖ ^ 3 := by
  obtain ⟨κ, hκ, hev⟩ := exists_eventually_norm_minNormSolution_le ha
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hcont : ContinuousAt (fun x i ↦ c' i x) xs := continuousAt_pi.2 fun i ↦ by
    have h1 : Tendsto (fun y ↦ |L| * ‖y - xs‖) (𝓝 xs) (𝓝 0) := by
      simpa using ((continuous_id.sub (continuous_const (y := xs))).norm.tendsto xs).const_mul |L|
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1
    filter_upwards [ball_mem_nhds xs hr] with y hy
    exact (hL i y hy xs (mem_ball_self hr)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  obtain ⟨δ₁, hδ₁, hκ'⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually hev)
  set C₁ := κ * (m * |L|)
  have hC₁ : 0 ≤ C₁ := by positivity
  obtain ⟨C₂, hC₂, δ₂, hδ₂, hcub⟩ := exists_forall_abs_apply_add_add_le hr hc hL C₁
  refine ⟨C₁ + C₂, by positivity, min (min δ₁ δ₂) (r / 2), by positivity,
    fun x p hx hp hAp ↦ ?_⟩
  obtain ⟨hx₁₂, hxr'⟩ := lt_min_iff.1 hx
  obtain ⟨hx₁, hx₂⟩ := lt_min_iff.1 hx₁₂
  obtain ⟨hp₁₂, hpr'⟩ := lt_min_iff.1 hp
  obtain ⟨hLI, hbd⟩ := hκ' (y := x) (by rwa [dist_eq_norm])
  have hxr : x ∈ ball xs r := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hxpr : x + p ∈ ball xs r := by
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    linarith [norm_add_le (x - xs) p]
  set q := secondOrderCorrection c c' x p
  have hq : ‖q‖ ≤ C₁ * ‖p‖ ^ 2 := by
    calc ‖q‖ = ‖minNormSolution (fun i ↦ c' i x) fun i ↦ c i (x + p)‖ := norm_neg _
      _ ≤ κ * ∑ j, |c j (x + p)| := hbd _
      _ ≤ κ * ∑ _j : ι, |L| * ‖p‖ ^ 2 := by
          gcongr with j
          exact abs_apply_add_le_mul_sq (hc j) (hL j) hxr hxpr (hAp j)
      _ = C₁ * ‖p‖ ^ 2 := by simp [C₁, m]; ring
  refine ⟨hq.trans (by gcongr; exact le_add_of_nonneg_right hC₂), fun i ↦ ?_⟩
  refine (hcub x p q hx₂ (hp₁₂.trans_le (min_le_right _ _)) (fun j ↦ ?_) hq i).trans
    (by gcongr; exact le_add_of_nonneg_left hC₁)
  linarith [inner_secondOrderCorrection (c := c) (p := p) hLI j]

omit [CompleteSpace H] in
/-- On the unit sphere, at `x = e`, the step `s u` along a unit vector `u ⊥ e` satisfies the
linearized constraint, and after the second-order correction the constraint has the value
`s⁴ / 4`. -/
theorem maratosConstraint_add_secondOrderCorrection {e u : H} (he : ‖e‖ = 1) (hu : ‖u‖ = 1)
    (heu : ⟪e, u⟫_ℝ = 0) (s : ℝ) :
    (∀ i : Unit, ⟪(2 : ℝ) • e, s • u⟫_ℝ = -maratosConstraint i e) ∧
      maratosConstraint () (e + s • u +
        secondOrderCorrection maratosConstraint (fun _ y ↦ (2 : ℝ) • y) e (s • u)) = s ^ 4 / 4 := by
  have h1 : ∀ i, maratosConstraint i (e + s • u) = s ^ 2 := fun i ↦ by
    rw [maratosConstraint, norm_add_sq_real, real_inner_smul_right, heu, norm_smul, he, hu,
      mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hLI : LinearIndependent ℝ fun _ : Unit ↦ (2 : ℝ) • e := by
    refine linearIndependent_unique_iff.2 fun h ↦ ?_
    have := congrArg norm h
    rw [norm_smul, he] at this
    norm_num at this
  have h2 := inner_secondOrderCorrection (c := maratosConstraint)
    (c' := fun _ y ↦ (2 : ℝ) • y) (x := e) (p := s • u) hLI ()
  obtain ⟨b, hb⟩ : ∃ b : ℝ, secondOrderCorrection maratosConstraint (fun _ y ↦ (2 : ℝ) • y) e
      (s • u) = b • e := by
    simp only [secondOrderCorrection, minNormSolution, Finset.univ_unique, Finset.sum_singleton]
    exact ⟨_, by rw [smul_smul, ← neg_smul]⟩
  rw [hb, h1, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he] at h2
  have hb' : b = -s ^ 2 / 2 := by linarith
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, heu, maratosConstraint, he]
    ring
  · rw [hb, hb', show e + s • u + (-s ^ 2 / 2) • e = (1 - s ^ 2 / 2) • e + s • u by module,
      maratosConstraint, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, heu,
      norm_smul, norm_smul, he, hu, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    ring

omit [CompleteSpace H] in
/-- **The order `O(‖x - x⋆‖³)` of the corrected constraint violation requires a bound on `p`**:
[NW, Section 15.6][NW] states this order "provided the primary step `p k` satisfies
`A k p k + c(x k) = 0`". This condition alone does not suffice: on the unit sphere (Example 15.4)
with `x⋆ = e` no bound `C ‖x - x⋆‖³` holds for all `x` near `x⋆` and all small such `p`: at `x = x⋆`
the violation is `‖p‖⁴ / 4`. The bound `C ‖p‖³` holds
(`ConvexAnalysis.exists_forall_abs_secondOrderCorrection_le`), and for SQP steps
`‖p‖ = O(‖x - x⋆‖)` near a solution (`ConvexAnalysis.exists_forall_norm_sqpStep_le`). -/
theorem not_exists_abs_secondOrderCorrection_le_sub {e u : H} (he : ‖e‖ = 1) (hu : ‖u‖ = 1)
    (heu : ⟪e, u⟫_ℝ = 0) :
    ¬∃ C, ∃ δ > 0, ∀ x p : H, ‖x - e‖ < δ → ‖p‖ < δ →
      (∀ i : Unit, ⟪(2 : ℝ) • x, p⟫_ℝ = -maratosConstraint i x) →
      |maratosConstraint () (x + p +
        secondOrderCorrection maratosConstraint (fun _ y ↦ (2 : ℝ) • y) x p)| ≤
          C * ‖x - e‖ ^ 3 := by
  rintro ⟨C, δ, hδ, h⟩
  obtain ⟨h1, h2⟩ := maratosConstraint_add_secondOrderCorrection he hu heu (δ / 2)
  have h3 := h e ((δ / 2) • u) (by simpa using hδ)
    (by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]; linarith) h1
  rw [h2, sub_self, norm_zero, abs_of_pos (by positivity)] at h3
  have : 0 < (δ / 2) ^ 4 / 4 := by positivity
  norm_num at h3
  linarith

end Correction

/-! ### The corrected full step is accepted -/

section Acceptance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H] {ι : Type*}
  [Fintype ι] {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H}
  {Hf : H →L[ℝ] H} {Hc : ι → H →L[ℝ] H} {xs : H} {lams : ι → ℝ} {r L μ η : ℝ}

omit [ProperSpace H] in
/-- `⟪u n, v n⟫ = o(‖w n‖²)` if `u = o(w)` and `v = O(w)`. -/
private theorem isLittleO_inner_mul {u v w : ℕ → H} (hu : u =o[atTop] w) (hv : v =O[atTop] w) :
    (fun n ↦ ⟪u n, v n⟫_ℝ) =o[atTop] fun n ↦ ‖w n‖ ^ 2 := by
  have h1 : (fun n ↦ ⟪u n, v n⟫_ℝ) =O[atTop] fun n ↦ ‖u n‖ * ‖v n‖ :=
    IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
      rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg (u n)) (norm_nonneg (v n)))]
      exact abs_real_inner_le_norm _ _)
  refine h1.trans_isLittleO ?_
  simpa [sq] using hu.norm_norm.mul_isBigO hv.norm_norm

/-- **The KKT matrices of the SQP subproblems are uniformly invertible near a solution** with
linearly independent constraint gradients and a Hessian `A` that is positive definite on their null
space: `‖v‖ ≤ C ‖K v‖` for `K = [[B, -Aᵀ(x)], [A(x), 0]]`, `(x, B)` near `(x⋆, A)`. -/
theorem exists_eventually_norm_le_kktMatrix {A : H →L[ℝ] H} (hc' : ∀ i, ContinuousAt (c' i) xs)
    (ha : LinearIndependent ℝ fun i ↦ c' i xs)
    (hpos : ∀ w, (∀ i, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪A w, w⟫_ℝ) :
    ∃ C, ∀ᶠ z : H × (H →L[ℝ] H) in 𝓝 (xs, A), ∀ v,
      ‖v‖ ≤ C * ‖kktMatrix z.2 (fun i ↦ c' i z.1) v‖ := by
  refine exists_eventually_norm_le_of_tendsto (isInvertible_kktMatrix ha hpos) ?_
  refine (tendsto_iff_norm_sub_tendsto_zero (b := kktMatrix A fun i ↦ c' i xs)).2 ?_
  have h1 : Tendsto (fun z : H × (H →L[ℝ] H) ↦ ‖z.2 - A‖ + ∑ i, ‖c' i z.1 - c' i xs‖)
      (𝓝 (xs, A)) (𝓝 0) := by
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1 (continuousAt_snd (p := (xs, A))).tendsto
    have h3 : Tendsto (fun z : H × (H →L[ℝ] H) ↦ ∑ i, ‖c' i z.1 - c' i xs‖) (𝓝 (xs, A)) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_iff_norm_sub_tendsto_zero.1
        ((hc' i).tendsto.comp (continuousAt_fst (p := (xs, A))).tendsto)
    simpa using h2.add h3
  refine squeeze_zero (fun z ↦ norm_nonneg ((kktMatrix z.2 fun i ↦ c' i z.1) -
    kktMatrix A fun i ↦ c' i xs)) (fun z ↦ ?_) h1
  have h4 : (kktMatrix z.2 fun i ↦ c' i z.1) - kktMatrix A (fun i ↦ c' i xs) =
      kktMatrix (z.2 - A) ((fun i ↦ c' i z.1) - fun i ↦ c' i xs) := kktMatrix_sub.symm
  rw [h4]
  exact norm_kktMatrix_le

/-- **SQP steps near a solution are `O(‖x - x⋆‖)`**: under the hypotheses on `x⋆`, `λ⋆` of
`ConvexAnalysis.exists_forall_l1Penalty_add_lt` (independent constraint gradients, positive
definite Hessian of the Lagrangian on their null space), for `x` near `x⋆` and `B` near
`∇²ₓₓL(x⋆, λ⋆)`. This is what makes `O(‖p‖³)` the order `‖x - x⋆‖³` of [NW, Section 15.6][NW]. -/
theorem exists_forall_norm_sqpStep_le (hf : HasFDerivAt f' Hf xs)
    (hcg : ∀ i, HasGradientAt (c i) (c' i xs) xs) (hc' : ∀ i, HasFDerivAt (c' i) (Hc i) xs)
    (hstat : f' xs = ∑ i, lams i • c' i xs) (hfeas : ∀ i, c i xs = 0)
    (ha : LinearIndependent ℝ fun i ↦ c' i xs)
    (hpos : ∀ w, (∀ i, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 →
      0 < ⟪(Hf - ∑ i, lams i • Hc i) w, w⟫_ℝ) :
    ∃ C, 0 ≤ C ∧ ∃ δ > 0, ∀ (x p : H) (B : H →L[ℝ] H) (l : ι → ℝ), ‖x - xs‖ < δ →
      ‖B - (Hf - ∑ i, lams i • Hc i)‖ < δ →
      kktMatrix B (fun i ↦ c' i x) (p, l) = (-f' x, fun i ↦ -c i x) → ‖p‖ ≤ C * ‖x - xs‖ := by
  obtain ⟨C, hC⟩ := exists_eventually_norm_le_kktMatrix (fun i ↦ (hc' i).continuousAt) ha hpos
  have hG : (fun x ↦ (-(f' x - ∑ i, lams i • c' i x), fun i ↦ -c i x)) =O[𝓝 xs]
      fun x ↦ x - xs := by
    refine IsBigO.prod_left ?_ (isBigO_pi.2 fun i ↦ ?_)
    · have h := (hf.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hc' i).const_smul (lams i))).isBigO_sub
      exact (h.congr_left fun x ↦ by simp [hstat]).neg_left
    · have h := (hasGradientAt_iff_hasFDerivAt.1 (hcg i)).isBigO_sub
      exact (h.congr_left fun x ↦ by simp [hfeas]).neg_left
  obtain ⟨D, hD⟩ := hG.bound
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 hC
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.1 hD
  refine ⟨|C| * |D|, by positivity, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x p B l hx hB hstep ↦ ?_⟩
  have h3 := h₁ (y := (x, B)) (by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (hx.trans_le (min_le_left _ _)) (hB.trans_le (min_le_left _ _))) (p, l - lams)
  have h4 := h₂ (y := x) (by rw [dist_eq_norm]; exact hx.trans_le (min_le_right _ _))
  have h5 : kktMatrix B (fun i ↦ c' i x) (p, l - lams) =
      (-(f' x - ∑ i, lams i • c' i x), fun i ↦ -c i x) := by
    have h6 : (p, l - lams) = (p, l) + (0, -lams) := by simp [sub_eq_add_neg]
    rw [h6, map_add, hstep, kktMatrix_apply]
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · simp
      abel
    · simp
  rw [h5] at h3
  calc ‖p‖ ≤ ‖(p, l - lams)‖ := norm_fst_le (p, l - lams)
    _ ≤ _ := h3
    _ ≤ |C| * (|D| * ‖x - xs‖) := by
        refine mul_le_mul (le_abs_self C) (h4.trans ?_) (norm_nonneg _) (abs_nonneg C)
        exact mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _)
    _ = _ := by ring

/-- The sequential core of `ConvexAnalysis.exists_forall_l1Penalty_add_lt`. -/
private theorem eventually_l1Penalty_add_lt (hr : 0 < r)
    (hfg : ∀ y ∈ ball xs r, HasGradientAt f (f' y) y) (hf : HasFDerivAt f' Hf xs)
    (hc : ∀ i, ∀ y ∈ ball xs r, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i) xs)
    (hL : ∀ i, ∀ y ∈ ball xs r, ∀ z ∈ ball xs r, ‖c' i y - c' i z‖ ≤ L * ‖y - z‖)
    (hstat : f' xs = ∑ i, lams i • c' i xs) (hfeas : ∀ i, c i xs = 0)
    (ha : LinearIndependent ℝ fun i ↦ c' i xs)
    (hpos : ∀ w, (∀ i, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 →
      0 < ⟪(Hf - ∑ i, lams i • Hc i) w, w⟫_ℝ)
    (hη : η < 1 / 2) (hμ : ‖lams‖ < μ) {x p q : ℕ → H} {B : ℕ → H →L[ℝ] H} {l : ℕ → ι → ℝ}
    {K : ℝ}
    (hx : Tendsto x atTop (𝓝 xs)) (hxne : ∀ n, x n ≠ xs)
    (hB : Tendsto B atTop (𝓝 (Hf - ∑ i, lams i • Hc i)))
    (hstep : ∀ n, kktMatrix (B n) (fun i ↦ c' i (x n)) (p n, l n) =
      (-f' (x n), fun i ↦ -c i (x n)))
    (hqA : ∀ n i, ⟪c' i (x n), q n⟫_ℝ = -c i (x n + p n)) (hqK : ∀ n, ‖q n‖ ≤ K * ‖p n‖ ^ 2) :
    ∀ᶠ n in atTop, l1Penalty univ f c μ (x n + p n + q n) <
      l1Penalty univ f c μ (x n) + η * (⟪f' (x n), p n⟫_ℝ - μ * ∑ i, |c i (x n)|) := by
  set A := Hf - ∑ i, lams i • Hc i with hA
  set G : H → H := fun y ↦ f' y - ∑ i, lams i • c' i y with hGdef
  have hGxs : G xs = 0 := by simp only [hGdef, hstat, sub_self]
  have hGd : HasFDerivAt G A xs :=
    hf.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hc' i).const_smul (lams i))
  have hLg : ∀ y ∈ ball xs r, HasGradientAt (nlpLagrangian f c lams) (G y) y := fun y hy ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hfg y hy)).sub
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hasGradientAt_iff_hasFDerivAt.1 (hc i y hy)).const_mul (lams i))
    convert h1 using 1
    · rfl
    · simp [hGdef, map_sum]
  have hLxs : nlpLagrangian f c lams xs = f xs := by simp [nlpLagrangian, hfeas]
  -- Taylor's formula for the Lagrangian at `x⋆`
  have hT : (fun y ↦ nlpLagrangian f c lams y - f xs - ⟪A (y - xs), y - xs⟫_ℝ / 2) =o[𝓝 xs]
      fun y ↦ ‖y - xs‖ ^ 2 := by
    refine IsLittleO.of_bound fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h1⟩ := exists_forall_norm_sub_sub_le_of_hasFDerivAt hGd hε
    filter_upwards [ball_mem_nhds xs (lt_min hr hδ)] with y hy
    have h2 := abs_sub_sub_inner_sub_le (s := ball xs (min r δ)) (convex_ball _ _)
      (fun z hz ↦ hLg z (ball_subset_ball (min_le_left _ _) hz))
      (mem_ball_self (lt_min hr hδ))
      (fun z hz ↦ h1 z (ball_subset_ball (min_le_right _ _) hz)) hy
    rw [hGxs, inner_zero_left, sub_zero, hLxs] at h2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact h2.trans (by gcongr; linarith)
  set w : ℕ → H := fun n ↦ x n - xs with hw
  have hw0 : Tendsto w atTop (𝓝 0) := by simpa using hx.sub_const xs
  have hxb : ∀ᶠ n in atTop, x n ∈ ball xs r := hx.eventually (ball_mem_nhds xs hr)
  have hc'c : ∀ i, ContinuousAt (c' i) xs := fun i ↦ (hc' i).continuousAt
  -- `c i (x n) = ⟪∇c i (x n), w n⟫ + o(w n)` and `c i (x n) = O(w n)`
  have hcw : ∀ i, (fun n ↦ c i (x n) - ⟪c' i (x n), w n⟫_ℝ) =o[atTop] w := fun i ↦ by
    have h1 : (fun n ↦ c i (x n) - ⟪c' i (x n), w n⟫_ℝ) =O[atTop] fun n ↦ ‖w n‖ * ‖w n‖ := by
      refine IsBigO.of_bound |L| ?_
      filter_upwards [hxb] with n hn
      have h2 := abs_sub_sub_inner_le_of_segment (g := c i) (g' := c' i) (v := c' i (x n))
        (C := |L| * ‖w n‖) (y := x n) (z := xs)
        (fun ξ hξ ↦ hc i ξ ((convex_ball xs r).segment_subset hn (mem_ball_self hr) hξ))
        fun ξ hξ ↦ by
          refine (hL i ξ ((convex_ball xs r).segment_subset hn (mem_ball_self hr) hξ) _ hn).trans ?_
          have h3 := norm_sub_le_of_mem_segment hξ
          rw [norm_sub_rev xs] at h3
          exact (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)).trans (by gcongr)
      have h4 : c i xs - c i (x n) - ⟪c' i (x n), xs - x n⟫_ℝ =
          -(c i (x n) - ⟪c' i (x n), w n⟫_ℝ) := by
        rw [hfeas, ← neg_sub (x n) xs, inner_neg_right]
        ring
      rw [h4, abs_neg, norm_sub_rev xs] at h2
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      linarith
    refine h1.trans_isLittleO ?_
    have h5 : (fun n ↦ ‖w n‖) =o[atTop] fun _ ↦ (1 : ℝ) := (isLittleO_one_iff ℝ).2 (by
      simpa using hw0.norm)
    have h6 := h5.mul_isBigO (isBigO_refl (fun n ↦ ‖w n‖) atTop)
    simp only [one_mul] at h6
    exact h6.norm_right.trans_isBigO (by simpa using (isBigO_refl w atTop).norm_left)
  have hcO : ∀ i, (fun n ↦ c i (x n)) =O[atTop] w := fun i ↦ by
    have h1 : (fun n ↦ ⟪c' i (x n), w n⟫_ℝ) =O[atTop] w := by
      obtain ⟨M, hM⟩ := ((hc'c i).tendsto.comp hx).norm.isBoundedUnder_le
      rw [eventually_map] at hM
      refine IsBigO.of_bound M ?_
      filter_upwards [hM] with n hn
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    simpa using (hcw i).isBigO.add h1
  -- the KKT matrices are uniformly invertible
  obtain ⟨C, hC'⟩ := exists_eventually_norm_le_kktMatrix hc'c ha hpos
  have hC := (hx.prodMk_nhds hB).eventually hC'
  -- the residual of `(-w, λ⋆)` in the KKT system is `o(w)`
  have hBA : (fun n ↦ (B n - A) (w n)) =o[atTop] w := by
    refine IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 hB).eventually (gt_mem_nhds hε)] with n hn
    exact ((B n - A).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
  have hGw : (fun n ↦ G (x n) - A (w n)) =o[atTop] w := by
    have h1 := (hasFDerivAt_iff_isLittleO.1 hGd).comp_tendsto hx
    simpa [Function.comp_def, hGxs, hw] using h1
  have hres : (fun n ↦ kktMatrix (B n) (fun i ↦ c' i (x n)) (p n + w n, l n - lams)) =o[atTop]
      w := by
    have h1 : ∀ n, kktMatrix (B n) (fun i ↦ c' i (x n)) (p n + w n, l n - lams) =
        ((B n - A) (w n) - (G (x n) - A (w n)), fun i ↦ -(c i (x n) - ⟪c' i (x n), w n⟫_ℝ)) := by
      intro n
      have h2 : (p n + w n, l n - lams) = (p n, l n) + (w n, -lams) := by
        rw [Prod.mk_add_mk, sub_eq_add_neg]
      rw [h2, map_add, hstep n, kktMatrix_apply]
      refine Prod.ext ?_ (funext fun i ↦ ?_)
      · simp [hGdef]
        abel
      · simp
        ring
    simp only [h1]
    exact (hBA.sub hGw).prod_left (isLittleO_pi.2 fun i ↦ (hcw i).neg_left)
  have hsum : (fun n ↦ (p n + w n, l n - lams)) =o[atTop] w :=
    (IsBigO.of_bound C (hC.mono fun n hn ↦ hn _)).trans_isLittleO hres
  have hpw : (fun n ↦ p n + w n) =o[atTop] w :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
      rw [one_mul]; exact norm_fst_le (p n + w n, l n - lams))).trans_isLittleO hsum
  have hll : ∀ i, (fun n ↦ l n i - lams i) =o[atTop] w := fun i ↦
    (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
      rw [one_mul]
      exact (norm_le_pi_norm (l n - lams) i).trans
        (norm_snd_le (p n + w n, l n - lams)))).trans_isLittleO hsum
  have hpO : p =O[atTop] w := by
    simpa using hpw.isBigO.sub (isBigO_refl w atTop)
  have hp0 : Tendsto p atTop (𝓝 0) := hpO.trans_tendsto hw0
  -- the second-order correction
  obtain ⟨C', hC'0, δ, hδ, hcub⟩ := exists_forall_abs_apply_add_add_le hr hc hL K
  have hcub' : ∀ᶠ n in atTop, ∀ i, |c i (x n + p n + q n)| ≤ C' * ‖p n‖ ^ 3 := by
    filter_upwards [hw0.norm.eventually (gt_mem_nhds (by simpa using hδ)),
      hp0.norm.eventually (gt_mem_nhds (by simpa using hδ))] with n h1 h2
    exact hcub (x n) (p n) (q n) h1 h2 (hqA n) (hqK n)
  have hpp : (fun n ↦ ‖p n‖ ^ 2) =O[atTop] fun n ↦ ‖w n‖ ^ 2 := hpO.norm_norm.pow 2
  have hp1 : (fun n ↦ ‖p n‖) =o[atTop] fun _ ↦ (1 : ℝ) := (isLittleO_one_iff ℝ).2 (by
    simpa using hp0.norm)
  have hcu : ∀ i, (fun n ↦ c i (x n + p n + q n)) =o[atTop] fun n ↦ ‖w n‖ ^ 2 := fun i ↦ by
    have h1 : (fun n ↦ c i (x n + p n + q n)) =O[atTop] fun n ↦ ‖p n‖ * ‖p n‖ ^ 2 := by
      refine IsBigO.of_bound C' (hcub'.mono fun n hn ↦ ?_)
      rw [← pow_succ', Real.norm_of_nonneg (pow_nonneg (norm_nonneg (p n)) _)]
      exact hn i
    refine h1.trans_isLittleO ?_
    simpa using hp1.mul_isBigO hpp
  have hqw : q =o[atTop] w := by
    have h1 : q =O[atTop] fun n ↦ ‖p n‖ * ‖p n‖ := by
      refine IsBigO.of_bound K (Eventually.of_forall fun n ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), ← sq]
      exact hqK n
    refine h1.trans_isLittleO ?_
    have h2 := hp1.mul_isBigO hpO.norm_norm
    simp only [one_mul] at h2
    exact h2.trans_isBigO (by simpa using (isBigO_refl w atTop).norm_left)
  set z : ℕ → H := fun n ↦ x n + p n + q n - xs with hz
  have hzw : z =o[atTop] w := by
    refine (hpw.add hqw).congr_left fun n ↦ ?_
    simp only [hz, hw]
    abel
  have hz0 : Tendsto (fun n ↦ x n + p n + q n) atTop (𝓝 xs) := by
    have h1 := hzw.isBigO.trans_tendsto hw0
    simpa [hz] using h1.add_const xs
  -- all remainders are `o(‖w n‖²)`
  have hw2 : ∀ {u : ℕ → H}, u =O[atTop] w → (fun n ↦ A (u n)) =O[atTop] w := fun hu ↦
    (A.isBigO_comp _ _).trans hu
  have r1 : (fun n ↦ nlpLagrangian f c lams (x n + p n + q n) - f xs) =o[atTop]
      fun n ↦ ‖w n‖ ^ 2 := by
    have h1 := (hT.comp_tendsto hz0).trans_isBigO
      (hzw.isBigO.norm_norm.pow 2 : (fun n ↦ ‖z n‖ ^ 2) =O[atTop] fun n ↦ ‖w n‖ ^ 2)
    have h2 := (isLittleO_inner_mul (hzw : z =o[atTop] w) (hw2 hzw.isBigO)).const_mul_left (1 / 2)
    refine (h1.add h2).congr_left fun n ↦ ?_
    simp only [Function.comp_def, hz]
    rw [real_inner_comm (A _)]
    ring
  have r2 : (fun n ↦ nlpLagrangian f c lams (x n) - f xs - ⟪A (w n), w n⟫_ℝ / 2) =o[atTop]
      fun n ↦ ‖w n‖ ^ 2 := hT.comp_tendsto hx
  have r3 : (fun n ↦ ⟪B n (p n), p n⟫_ℝ - ⟪A (w n), w n⟫_ℝ) =o[atTop] fun n ↦ ‖w n‖ ^ 2 := by
    have hBp : (fun n ↦ (B n - A) (p n)) =o[atTop] w := by
      have h1 : (fun n ↦ (B n - A) (p n)) =o[atTop] p := by
        refine IsLittleO.of_bound fun ε hε ↦ ?_
        filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 hB).eventually (gt_mem_nhds hε)]
          with n hn
        exact ((B n - A).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
      exact h1.trans_isBigO hpO
    have hApw : (fun n ↦ A (p n + w n)) =o[atTop] w := (A.isBigO_comp _ _).trans_isLittleO hpw
    have h1 := (isLittleO_inner_mul hBp hpO).add ((isLittleO_inner_mul hApw hpO).sub
      (isLittleO_inner_mul hpw (hw2 (isBigO_refl w atTop))))
    refine h1.congr_left fun n ↦ ?_
    rw [real_inner_comm (A (w n))]
    simp only [sub_apply, map_add, inner_sub_left, inner_add_left, inner_add_right]
    ring
  have r4 : (fun n ↦ ∑ i, (l n i - lams i) * c i (x n)) =o[atTop] fun n ↦ ‖w n‖ ^ 2 := by
    refine IsLittleO.fun_sum fun i _ ↦ ?_
    simpa [sq] using (hll i).norm_right.mul_isBigO (hcO i).norm_right
  have r5 : (fun n ↦ ∑ i, |c i (x n + p n + q n)|) =o[atTop] fun n ↦ ‖w n‖ ^ 2 :=
    IsLittleO.fun_sum fun i _ ↦ (hcu i).abs_left
  have r6 : (fun n ↦ ∑ i, (⟪c' i xs, w n⟫_ℝ ^ 2 - c i (x n) ^ 2)) =o[atTop]
      fun n ↦ ‖w n‖ ^ 2 := by
    refine IsLittleO.fun_sum fun i _ ↦ ?_
    have h1 : (fun n ↦ ⟪c' i xs, w n⟫_ℝ - c i (x n)) =o[atTop] w := by
      have h2 : (fun n ↦ ⟪c' i xs - c' i (x n), w n⟫_ℝ) =o[atTop] w := by
        refine IsLittleO.of_bound fun ε hε ↦ ?_
        have h3 := tendsto_iff_norm_sub_tendsto_zero.1 ((hc'c i).tendsto.comp hx)
        filter_upwards [h3.eventually (gt_mem_nhds hε)] with n hn
        rw [Function.comp_apply, norm_sub_rev] at hn
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
      refine (h2.sub (hcw i)).congr_left fun n ↦ ?_
      rw [inner_sub_left]
      ring
    have h2 : (fun n ↦ ⟪c' i xs, w n⟫_ℝ + c i (x n)) =O[atTop] w :=
      (((innerSL ℝ (c' i xs)).isBigO_comp w atTop).congr_left fun n ↦ by simp).add (hcO i)
    have h3 := h1.norm_right.mul_isBigO h2.norm_right
    refine (h3.congr_left fun n ↦ ?_).congr_right fun n ↦ (sq _).symm
    ring
  -- Finsler's lemma
  obtain ⟨ν, σ, hσ, hF⟩ := exists_forall_mul_sq_le_add_mul_sum_sq
    ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp A) (fun i ↦ c' i xs) fun w hw ha0 ↦ by
      simpa using hpos w ha0 hw
  set S : ℕ → ℝ := fun n ↦ ∑ i, |c i (x n)|
  have hS0 : ∀ n, 0 ≤ S n := fun n ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hSt : Tendsto S atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ ↦ ((hcO i).trans_tendsto hw0).abs
    simpa using this
  have hη' : 0 < 1 / 2 - η := by linarith
  have hμ' : 0 < (1 - η) * (μ - ‖lams‖) := mul_pos (by linarith) (by linarith)
  -- the remainders together are at most `(1/2 - η) σ ‖w‖² / 2`
  set M := 2 * (1 + (‖lams‖ + |μ|) + 1 + |η| + |η| + (1 / 2 - η) * |ν|) with hM
  have hM0 : 0 < M := by positivity
  set ε := (1 / 2 - η) * σ / M with hε
  have hε0 : 0 < ε := by positivity
  have hSs : ∀ᶠ n in atTop, (1 / 2 - η) * |ν| * S n < (1 - η) * (μ - ‖lams‖) := by
    have := hSt.const_mul ((1 / 2 - η) * |ν|)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hμ')
  filter_upwards [r1.def hε0, r2.def hε0, r3.def hε0, r4.def hε0, r5.def hε0, r6.def hε0, hSs]
    with n e1 e2 e3 e4 e5 e6 e7
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖w n‖)] at e1 e2 e3 e4 e5 e6
  set W := ‖w n‖ ^ 2 with hW
  have hW0 : 0 < W := by
    have := norm_pos_iff.2 (sub_ne_zero.2 (hxne n) : w n ≠ 0)
    positivity
  set Q := ⟪A (w n), w n⟫_ℝ
  have hF' := hF (w n)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply] at hF'
  -- the constraint terms
  have g1 : ∀ y, -∑ i, lams i * c i y ≤ ‖lams‖ * ∑ i, |c i y| := fun y ↦ by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm lams i) (abs_nonneg _)
  have g2 : ∀ y, ∑ i, lams i * c i y ≤ ‖lams‖ * ∑ i, |c i y| := fun y ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm lams i) (abs_nonneg _)
  have g3 : ∑ i, c i (x n) ^ 2 ≤ S n ^ 2 := by
    calc ∑ i, c i (x n) ^ 2 = ∑ i, |c i (x n)| * |c i (x n)| := by simp [← sq]
      _ ≤ ∑ i, |c i (x n)| * S n := by
          gcongr with i
          exact Finset.single_le_sum (f := fun j ↦ |c j (x n)|) (fun j _ ↦ abs_nonneg _)
            (Finset.mem_univ i)
      _ = S n ^ 2 := by rw [← Finset.sum_mul, sq]
  -- the derivative of the merit function
  have g4 := inner_eq_of_kktMatrix (cx := fun i ↦ c i (x n)) (hstep n)
  have g5 : ∑ i, l n i * c i (x n) =
      ∑ i, (l n i - lams i) * c i (x n) + ∑ i, lams i * c i (x n) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have g6 : ∑ i, (⟪c' i xs, w n⟫_ℝ ^ 2 - c i (x n) ^ 2) =
      ∑ i, ⟪c' i xs, w n⟫_ℝ ^ 2 - ∑ i, c i (x n) ^ 2 := Finset.sum_sub_distrib _ _
  have hP : ∑ i, ⟪c' i xs, w n⟫_ℝ ^ 2 ≤ S n ^ 2 + ε * W := by
    have := (le_abs_self _).trans e6
    linarith
  have hP0 : 0 ≤ ∑ i, ⟪c' i xs, w n⟫_ℝ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have g7 : σ * W ≤ Q + |ν| * (S n ^ 2 + ε * W) := by
    have h1 : ν * ∑ i, ⟪c' i xs, w n⟫_ℝ ^ 2 ≤ |ν| * (S n ^ 2 + ε * W) :=
      (mul_le_mul_of_nonneg_right (le_abs_self ν) hP0).trans
        (mul_le_mul_of_nonneg_left hP (abs_nonneg ν))
    linarith
  -- the left-hand side
  have hS5 : 0 ≤ ∑ i, |c i (x n + p n + q n)| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have k1 : l1Penalty univ f c μ (x n + p n + q n) ≤ f xs + ε * W + (‖lams‖ + |μ|) * (ε * W) := by
    have h1 := g2 (x n + p n + q n)
    have h2 := (le_abs_self _).trans e1
    have h3 := (le_abs_self _).trans e5
    have h4 : μ * ∑ i, |c i (x n + p n + q n)| ≤ |μ| * (ε * W) :=
      (mul_le_mul_of_nonneg_right (le_abs_self μ) hS5).trans
        (mul_le_mul_of_nonneg_left h3 (abs_nonneg μ))
    have h5 := mul_le_mul_of_nonneg_left h3 (norm_nonneg lams)
    rw [l1Penalty, l1Infeasibility_univ]
    rw [nlpLagrangian] at h2
    linarith
  -- the right-hand side
  have k2 : f xs + (1 / 2 - η) * Q + (1 - η) * (μ - ‖lams‖) * S n - (1 + |η| + |η|) * (ε * W) ≤
      l1Penalty univ f c μ (x n) + η * (⟪f' (x n), p n⟫_ℝ - μ * ∑ i, |c i (x n)|) := by
    have h1 := (abs_le.1 e2).1
    rw [nlpLagrangian] at h1
    have h2 : η * (⟪B n (p n), p n⟫_ℝ - Q) ≤ |η| * (ε * W) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left e3 (abs_nonneg η)
    have h3 : η * ∑ i, (l n i - lams i) * c i (x n) ≤ |η| * (ε * W) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left e4 (abs_nonneg η)
    have h4 : 0 ≤ (1 - η) * (‖lams‖ * S n + ∑ i, lams i * c i (x n)) :=
      mul_nonneg (by linarith) (by linarith [g1 (x n)])
    rw [l1Penalty, l1Infeasibility_univ, g4, g5]
    change _ ≤ f (x n) + μ * S n + η * (_ - μ * S n)
    nlinarith
  have k3 : (1 / 2 - η) * |ν| * S n * S n ≤ (1 - η) * (μ - ‖lams‖) * S n :=
    mul_le_mul_of_nonneg_right e7.le (hS0 n)
  have k4 : (1 / 2 - η) * (σ * W) ≤ (1 / 2 - η) * (Q + |ν| * (S n ^ 2 + ε * W)) :=
    mul_le_mul_of_nonneg_left g7 hη'.le
  have k5 : M * (ε * W) = (1 / 2 - η) * σ * W := by
    rw [hε]
    field_simp
  have k6 : 0 < (1 / 2 - η) * σ * W := by positivity
  rw [hM] at k5
  nlinarith

/-- **The full SQP step with a second-order correction is accepted near the solution** (claimed in
[NW, Sections 15.6 and 18.3][NW] without proof), for every correction `q` of the size `O(‖p‖²)`
that solves the constraints linearized at `x + p`, `⟪∇c i x, q⟫ + c i (x + p) = 0`. In finite
dimension, let `x⋆` be feasible for `c i = 0`, `∇f x⋆ = ∑ i, λ⋆ i ∇c i x⋆`, with linearly
independent `∇c i x⋆` and `⟪∇²ₓₓL(x⋆, λ⋆) w, w⟫ > 0` for `w ≠ 0` in the null space; let `f`, `c i`
be differentiable near `x⋆` with gradients differentiable at `x⋆`, the `∇c i` Lipschitz near `x⋆`.
If `η < 1/2` and `μ > ‖λ⋆‖∞`, then for every `K`, for all `x ≠ x⋆` near `x⋆` and all `B` near
`∇²ₓₓL(x⋆, λ⋆)`, every solution `(p, l)` of the Newton–KKT system (18.9) and every such `q` with
`‖q‖ ≤ K ‖p‖²` satisfy `φ₁(x + p + q; μ) < φ₁(x; μ) + η D(φ₁(x; μ); p)`, with
`D = ⟪∇f x, p⟫ - μ ‖c x‖₁` (18.29). Instances:
`ConvexAnalysis.exists_forall_l1Penalty_secondOrderCorrection_lt` (15.36) and
`ConvexAnalysis.exists_forall_l1Penalty_resolvedStep_lt` (Section 18.3). Without the correction this
fails (`ConvexAnalysis.maratos_merit_lt`). -/
theorem exists_forall_l1Penalty_add_lt (hr : 0 < r)
    (hfg : ∀ y ∈ ball xs r, HasGradientAt f (f' y) y) (hf : HasFDerivAt f' Hf xs)
    (hc : ∀ i, ∀ y ∈ ball xs r, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i) xs)
    (hL : ∀ i, ∀ y ∈ ball xs r, ∀ z ∈ ball xs r, ‖c' i y - c' i z‖ ≤ L * ‖y - z‖)
    (hstat : f' xs = ∑ i, lams i • c' i xs) (hfeas : ∀ i, c i xs = 0)
    (ha : LinearIndependent ℝ fun i ↦ c' i xs)
    (hpos : ∀ w, (∀ i, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 →
      0 < ⟪(Hf - ∑ i, lams i • Hc i) w, w⟫_ℝ)
    (hη : η < 1 / 2) (hμ : ‖lams‖ < μ) (K : ℝ) :
    ∃ δ > 0, ∀ (x p q : H) (B : H →L[ℝ] H) (l : ι → ℝ), ‖x - xs‖ < δ → x ≠ xs →
      ‖B - (Hf - ∑ i, lams i • Hc i)‖ < δ →
      kktMatrix B (fun i ↦ c' i x) (p, l) = (-f' x, fun i ↦ -c i x) →
      (∀ i, ⟪c' i x, q⟫_ℝ = -c i (x + p)) → ‖q‖ ≤ K * ‖p‖ ^ 2 →
      l1Penalty univ f c μ (x + p + q) <
        l1Penalty univ f c μ x + η * (⟪f' x, p⟫_ℝ - μ * ∑ i, |c i x|) := by
  by_contra! hcon
  choose x p q B l hx hxne hB hstep hqA hqK hfail using
    fun n : ℕ ↦ hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hev := eventually_l1Penalty_add_lt hr hfg hf hc hc' hL hstat hfeas ha
    hpos hη hμ (x := x) (p := p) (q := q) (B := B) (l := l)
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hx n).le) hlim)) hxne
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hB n).le) hlim)) hstep hqA hqK
  obtain ⟨n, hn⟩ := hev.exists
  exact absurd hn (not_lt.2 (hfail n))

/-- **The full SQP step with the minimum norm correction (15.36) is accepted near the solution**:
`ConvexAnalysis.exists_forall_l1Penalty_add_lt` for the correction
`p̂ = -Aᵀ (A Aᵀ)⁻¹ c(x + p)` of [NW, Section 15.6][NW]. -/
theorem exists_forall_l1Penalty_secondOrderCorrection_lt (hr : 0 < r)
    (hfg : ∀ y ∈ ball xs r, HasGradientAt f (f' y) y) (hf : HasFDerivAt f' Hf xs)
    (hc : ∀ i, ∀ y ∈ ball xs r, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i) xs)
    (hL : ∀ i, ∀ y ∈ ball xs r, ∀ z ∈ ball xs r, ‖c' i y - c' i z‖ ≤ L * ‖y - z‖)
    (hstat : f' xs = ∑ i, lams i • c' i xs) (hfeas : ∀ i, c i xs = 0)
    (ha : LinearIndependent ℝ fun i ↦ c' i xs)
    (hpos : ∀ w, (∀ i, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 →
      0 < ⟪(Hf - ∑ i, lams i • Hc i) w, w⟫_ℝ)
    (hη : η < 1 / 2) (hμ : ‖lams‖ < μ) :
    ∃ δ > 0, ∀ (x p : H) (B : H →L[ℝ] H) (l : ι → ℝ), ‖x - xs‖ < δ → x ≠ xs →
      ‖B - (Hf - ∑ i, lams i • Hc i)‖ < δ →
      kktMatrix B (fun i ↦ c' i x) (p, l) = (-f' x, fun i ↦ -c i x) →
      l1Penalty univ f c μ (x + p + secondOrderCorrection c c' x p) <
        l1Penalty univ f c μ x + η * (⟪f' x, p⟫_ℝ - μ * ∑ i, |c i x|) := by
  obtain ⟨K, -, δ₁, hδ₁, h₁⟩ := exists_forall_abs_secondOrderCorrection_le hr hc hL ha
  obtain ⟨M, hM, δ₂, hδ₂, h₂⟩ := exists_forall_norm_sqpStep_le hf
    (fun i ↦ hc i xs (mem_ball_self hr)) hc' hstat hfeas ha hpos
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_forall_l1Penalty_add_lt hr hfg hf hc hc' hL hstat hfeas ha hpos
    hη hμ K
  have hcont : ContinuousAt (fun x i ↦ c' i x) xs :=
    continuousAt_pi.2 fun i ↦ (hc' i).continuousAt
  obtain ⟨κ, -, hev⟩ := exists_eventually_norm_minNormSolution_le ha
  obtain ⟨δ₄, hδ₄, h₄⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually hev)
  refine ⟨min (min δ₁ (δ₁ / (M + 1))) (min δ₂ (min δ₃ δ₄)), by positivity,
    fun x p B l hx hxne hB hstep ↦ ?_⟩
  simp only [lt_min_iff] at hx hB
  have hAp : ∀ i, ⟪c' i x, p⟫_ℝ = -c i x := fun i ↦ by
    simpa using congrArg (fun z : H × (ι → ℝ) ↦ z.2 i) hstep
  have hp : ‖p‖ < δ₁ := by
    have h5 := h₂ x p B l hx.2.1 hB.2.1 hstep
    have h6 := (lt_div_iff₀ (by positivity)).1 hx.1.2
    nlinarith [norm_nonneg (x - xs)]
  refine h₃ x p _ B l hx.2.2.1 hxne hB.2.2.1 hstep (fun i ↦ ?_) (h₁ x p hx.1.1 hp hAp).1
  have h7 := (h₄ (y := x) (by rw [dist_eq_norm]; exact hx.2.2.2)).1
  linarith [inner_secondOrderCorrection (c := c) (p := p) h7 i]

/-- **The second-order correction of [NW, Section 18.3][NW]**, for equality constraints: the
subproblem is solved again with the constraints `⟪∇c i x, p'⟫ + d i = 0`,
`d i = c i (x + p) - ⟪∇c i x, p⟫`, and the new step `p'` replaces `p`. Under the hypotheses of
`ConvexAnalysis.exists_forall_l1Penalty_add_lt` the step `p'` satisfies the sufficient decrease
condition `φ₁(x + p'; μ) < φ₁(x; μ) + η D(φ₁(x; μ); p)`. In general `p' - p` is not the correction
(15.36): it depends on `B`. -/
theorem exists_forall_l1Penalty_resolvedStep_lt (hr : 0 < r)
    (hfg : ∀ y ∈ ball xs r, HasGradientAt f (f' y) y) (hf : HasFDerivAt f' Hf xs)
    (hc : ∀ i, ∀ y ∈ ball xs r, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i) xs)
    (hL : ∀ i, ∀ y ∈ ball xs r, ∀ z ∈ ball xs r, ‖c' i y - c' i z‖ ≤ L * ‖y - z‖)
    (hstat : f' xs = ∑ i, lams i • c' i xs) (hfeas : ∀ i, c i xs = 0)
    (ha : LinearIndependent ℝ fun i ↦ c' i xs)
    (hpos : ∀ w, (∀ i, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 →
      0 < ⟪(Hf - ∑ i, lams i • Hc i) w, w⟫_ℝ)
    (hη : η < 1 / 2) (hμ : ‖lams‖ < μ) :
    ∃ δ > 0, ∀ (x p p' : H) (B : H →L[ℝ] H) (l l' : ι → ℝ), ‖x - xs‖ < δ → x ≠ xs →
      ‖B - (Hf - ∑ i, lams i • Hc i)‖ < δ →
      kktMatrix B (fun i ↦ c' i x) (p, l) = (-f' x, fun i ↦ -c i x) →
      kktMatrix B (fun i ↦ c' i x) (p', l') = (-f' x, fun i ↦ -(c i (x + p) - ⟪c' i x, p⟫_ℝ)) →
      l1Penalty univ f c μ (x + p') <
        l1Penalty univ f c μ x + η * (⟪f' x, p⟫_ℝ - μ * ∑ i, |c i x|) := by
  obtain ⟨C, hC⟩ := exists_eventually_norm_le_kktMatrix (fun i ↦ (hc' i).continuousAt) ha hpos
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 hC
  obtain ⟨M, hM, δ₂, hδ₂, h₂⟩ := exists_forall_norm_sqpStep_le hf
    (fun i ↦ hc i xs (mem_ball_self hr)) hc' hstat hfeas ha hpos
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_forall_l1Penalty_add_lt hr hfg hf hc hc' hL hstat hfeas ha hpos
    hη hμ (|C| * |L|)
  refine ⟨min (r / (M + 1)) (min δ₁ (min δ₂ δ₃)), by positivity,
    fun x p p' B l l' hx hxne hB hstep hstep' ↦ ?_⟩
  simp only [lt_min_iff] at hx hB
  have hAp : ∀ i, ⟪c' i x, p⟫_ℝ = -c i x := fun i ↦ by
    simpa using congrArg (fun z : H × (ι → ℝ) ↦ z.2 i) hstep
  have hAp' : ∀ i, ⟪c' i x, p'⟫_ℝ = -(c i (x + p) - ⟪c' i x, p⟫_ℝ) := fun i ↦ by
    simpa using congrArg (fun z : H × (ι → ℝ) ↦ z.2 i) hstep'
  have h4 := h₂ x p B l hx.2.2.1 hB.2.2.1 hstep
  have h5 := (lt_div_iff₀ (by positivity)).1 hx.1
  have hxr : x ∈ ball xs r := by
    rw [mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (x - xs)]
  have hxpr : x + p ∈ ball xs r := by
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    nlinarith [norm_add_le (x - xs) p]
  have h6 : kktMatrix B (fun i ↦ c' i x) (p' - p, l' - l) = (0, fun i ↦ -c i (x + p)) := by
    rw [← Prod.mk_sub_mk, map_sub, hstep, hstep']
    refine Prod.ext (by simp) (funext fun i ↦ ?_)
    simp [hAp i]
    ring
  have h7 := h₁ (y := (x, B)) (by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt hx.2.1 hB.2.1) (p' - p, l' - l)
  have h8 : ‖((0 : H), fun i ↦ -c i (x + p))‖ ≤ |L| * ‖p‖ ^ 2 := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [norm_neg]
    exact abs_apply_add_le_mul_sq (hc i) (hL i) hxr hxpr (hAp i)
  rw [h6] at h7
  have h9 := h₃ x p (p' - p) B l hx.2.2.2 hxne hB.2.2.2 hstep
    (fun i ↦ by rw [inner_sub_right, hAp' i]; ring) (by
      calc ‖p' - p‖ ≤ ‖(p' - p, l' - l)‖ := norm_fst_le (p' - p, l' - l)
        _ ≤ _ := h7
        _ ≤ |C| * (|L| * ‖p‖ ^ 2) :=
            mul_le_mul (le_abs_self C) h8 (norm_nonneg _) (abs_nonneg C)
        _ = _ := by ring)
  rwa [add_assoc, add_sub_cancel] at h9

/-- **The Maratos effect does not occur with the second-order correction**, in the notions of
`ConvexAnalysis.NonlinearProgramming` and for the exact Hessian of the Lagrangian: let `(x⋆, λ⋆)` be
a KKT point of `min f` subject to `c i = 0` at which LICQ and the second-order sufficient conditions
hold, with `f`, `c i` differentiable near `x⋆`, the `∇c i` Lipschitz near `x⋆`, and Hessians `Hf`,
`Hc i` that are continuous at `x⋆` (and are the derivatives of the gradients there); NW's
Assumptions 18.2 imply this. If `η < 1/2` and `μ > ‖λ⋆‖∞`, then for all `(x, λ)` near `(x⋆, λ⋆)`
with `x ≠ x⋆`, every solution `(p, l)` of the Newton–KKT system (18.9) with `B = ∇²ₓₓL(x, λ)`
satisfies `φ₁(x + p + p̂; μ) < φ₁(x; μ) + η D(φ₁(x; μ); p)`. -/
theorem IsKKTPoint.exists_forall_l1Penalty_secondOrderCorrection_lt
    {Hf : H → H →L[ℝ] H} {Hc : ι → H → H →L[ℝ] H}
    (hKKT : IsKKTPoint univ f c xs lams) (hLICQ : LICQAt univ c xs)
    (hsosc : ∀ w ∈ criticalCone univ c xs lams, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w)
    (hr : 0 < r) (hfg : ∀ y ∈ ball xs r, HasGradientAt f (f' y) y)
    (hf : HasFDerivAt f' (Hf xs) xs)
    (hc : ∀ i, ∀ y ∈ ball xs r, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i xs) xs)
    (hL : ∀ i, ∀ y ∈ ball xs r, ∀ z ∈ ball xs r, ‖c' i y - c' i z‖ ≤ L * ‖y - z‖)
    (hHf : ContinuousAt Hf xs) (hHc : ∀ i, ContinuousAt (Hc i) xs)
    (hη : η < 1 / 2) (hμ : ‖lams‖ < μ) :
    ∃ δ > 0, ∀ (x p : H) (lam l : ι → ℝ), ‖x - xs‖ < δ → x ≠ xs → ‖lam - lams‖ < δ →
      kktMatrix (Hf x - ∑ i, lam i • Hc i x) (fun i ↦ c' i x) (p, l) =
        (-f' x, fun i ↦ -c i x) →
      l1Penalty univ f c μ (x + p + secondOrderCorrection c c' x p) <
        l1Penalty univ f c μ x + η * (⟪f' x, p⟫_ℝ - μ * ∑ i, |c i x|) := by
  have hball : ball xs r ∈ 𝓝 xs := ball_mem_nhds xs hr
  have hgc : ∀ i, gradient (c i) xs = c' i xs := fun i ↦ (hc i xs (mem_ball_self hr)).gradient
  have hstat : f' xs = ∑ i, lams i • c' i xs := by
    rw [← (hfg xs (mem_ball_self hr)).gradient, hKKT.gradient_eq]
    simp only [hgc]
  have hLI : LinearIndependent ℝ fun i ↦ c' i xs := by
    simpa only [hgc] using hLICQ.linearIndependent_univ
  have hpos : ∀ w, (∀ i, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 →
      0 < ⟪(Hf xs - ∑ i, lams i • Hc i xs) w, w⟫_ℝ := fun w hw hw0 ↦ by
    rw [← fderiv_fderiv_nlpLagrangian_apply_eq (Filter.mem_of_superset hball hfg)
      (fun i ↦ Filter.mem_of_superset hball (hc i)) hf hc']
    exact hsosc w ⟨⟨fun i _ ↦ by rw [hgc]; exact hw i, fun i hi ↦ absurd (mem_univ i) hi⟩,
      fun i hi ↦ absurd (mem_univ i) hi⟩ hw0
  obtain ⟨δ, hδ, h⟩ := _root_.ConvexAnalysis.exists_forall_l1Penalty_secondOrderCorrection_lt hr
    hfg hf hc hc' hL hstat (fun i ↦ hKKT.mem_feasibleSet.1 i (mem_univ i)) hLI hpos hη hμ
  have hT : ContinuousAt (fun z : H × (ι → ℝ) ↦ Hf z.1 - ∑ i, z.2 i • Hc i z.1) (xs, lams) :=
    (hHf.comp continuousAt_fst).sub (tendsto_finsetSum Finset.univ fun i _ ↦
      (((continuous_apply i).continuousAt.comp continuousAt_snd).smul
        ((hHc i).comp continuousAt_fst)))
  obtain ⟨δ', hδ', h'⟩ := Metric.continuousAt_iff.1 hT δ hδ
  refine ⟨min δ δ', lt_min hδ hδ', fun x p lam l hx hxne hlam hstep ↦
    h x p _ l (hx.trans_le (min_le_left _ _)) hxne ?_ hstep⟩
  have h1 := h' (x := (x, lam)) (by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (hx.trans_le (min_le_right _ _)) (hlam.trans_le (min_le_right _ _)))
  rwa [dist_eq_norm] at h1

end Acceptance

/-! ### Fletcher's augmented Lagrangian -/

section Fletcher

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {x : H}
  {lam : ι → ℝ} {μ : ℝ}

open Classical in
/-- The **least-squares multipliers** `(A Aᵀ)⁻¹ A g` of [NW, (15.27)][NW], for the gradient `g` of
the objective and the constraint gradients `a i`, the rows of `A`. -/
noncomputable def leastSquaresMultiplier (g : H) (a : ι → H) : ι → ℝ :=
  (Matrix.gram ℝ a)⁻¹.mulVec fun i ↦ ⟪a i, g⟫_ℝ

/-- **Fletcher's augmented Lagrangian** `φ_F(x; μ) = f x - ∑ i, λ i (x) c i x + (μ / 2) ∑ i, c i x²`
with the least-squares multipliers `λ(x)` [NW, (15.26)][NW]. -/
noncomputable def fletcherPenalty (f : H → ℝ) (f' : H → H) (c : ι → H → ℝ) (c' : ι → H → H)
    (μ : ℝ) (x : H) : ℝ :=
  augmentedLagrangian f c (leastSquaresMultiplier (f' x) fun i ↦ c' i x) μ x

open Classical in
/-- The error of the least-squares multipliers: `λ - ν = (A Aᵀ)⁻¹ A (g - Aᵀ ν)`. -/
theorem leastSquaresMultiplier_sub {g : H} {a : ι → H} (ha : LinearIndependent ℝ a)
    (ν : ι → ℝ) :
    leastSquaresMultiplier g a - ν = leastSquaresMultiplier (g - ∑ i, ν i • a i) a := by
  have hdet : IsUnit (Matrix.gram ℝ a).det :=
    isUnit_iff_ne_zero.2 (Matrix.det_gram_ne_zero_iff_linearIndependent.2 ha)
  have h1 : (fun i ↦ ⟪a i, g - ∑ j, ν j • a j⟫_ℝ) =
      (fun i ↦ ⟪a i, g⟫_ℝ) - (Matrix.gram ℝ a).mulVec ν := by
    funext i
    simp only [Pi.sub_apply, inner_sub_right, inner_sum, real_inner_smul_right, Matrix.mulVec,
      dotProduct, Matrix.gram_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [leastSquaresMultiplier, leastSquaresMultiplier, h1, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

open Classical in
/-- Where the gradient of the objective is `∑ i, λ i • a i`, the least-squares multipliers are
`λ`. -/
theorem leastSquaresMultiplier_sum {a : ι → H} (ha : LinearIndependent ℝ a) :
    leastSquaresMultiplier (∑ i, lam i • a i) a = lam := by
  have h1 := leastSquaresMultiplier_sub (g := ∑ i, lam i • a i) ha lam
  rw [sub_self] at h1
  have h2 : leastSquaresMultiplier (0 : H) a = 0 := by
    simp only [leastSquaresMultiplier, inner_zero_right]
    exact Matrix.mulVec_zero _
  rwa [h2, sub_eq_zero] at h1

variable [CompleteSpace H]

omit [CompleteSpace H] in
open Classical in
/-- Near a point with linearly independent `∇c i x`, the error of the least-squares multipliers is
bounded by the residual of stationarity: `|λ i (y) - λ i| ≤ C ‖∇f y - ∑ j, λ j ∇c j y‖`, for any
`λ`, if the `∇c i` are continuous at `x`. -/
theorem exists_eventually_abs_leastSquaresMultiplier_sub_le_norm (f' : H → H)
    (hc' : ∀ i, ContinuousAt (c' i) x) (ha : LinearIndependent ℝ fun i ↦ c' i x) (lam : ι → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ i,
      |leastSquaresMultiplier (f' y) (fun i ↦ c' i y) i - lam i| ≤
        C * ‖f' y - ∑ j, lam j • c' j y‖ := by
  obtain ⟨κ, hκ, h⟩ := exists_eventually_abs_gram_inv_le ha
  have hcont : ContinuousAt (fun y i ↦ c' i y) x := continuousAt_pi.2 hc'
  have hS : ContinuousAt (fun y ↦ ∑ i, ‖c' i y‖) x := tendsto_finsetSum _ fun i _ ↦ (hc' i).norm
  refine ⟨κ * (∑ i, ‖c' i x‖ + 1), by positivity, ?_⟩
  filter_upwards [hcont.eventually h, hS.eventually (gt_mem_nhds (lt_add_one _))]
    with y ⟨h1, h2⟩ h4 i
  rw [← Pi.sub_apply, leastSquaresMultiplier_sub h1, leastSquaresMultiplier]
  refine (abs_gram_inv_mulVec_le h2 i).trans ?_
  calc κ * ∑ j, |⟪c' j y, f' y - ∑ i, lam i • c' i y⟫_ℝ|
      ≤ κ * ∑ j, ‖c' j y‖ * ‖f' y - ∑ i, lam i • c' i y‖ := by
        gcongr with j
        exact abs_real_inner_le_norm _ _
    _ = κ * ((∑ j, ‖c' j y‖) * ‖f' y - ∑ i, lam i • c' i y‖) := by rw [Finset.sum_mul]
    _ ≤ κ * ((∑ j, ‖c' j x‖ + 1) * ‖f' y - ∑ i, lam i • c' i y‖) := by gcongr
    _ = _ := by ring

omit [CompleteSpace H] in
/-- Near a point with `∇f x = ∑ i, λ i ∇c i x` and linearly independent `∇c i x`, the least-squares
multipliers satisfy `|λ i (y) - λ i| ≤ C ‖y - x‖`, if the gradients are differentiable at `x`. -/
theorem exists_eventually_abs_leastSquaresMultiplier_sub_le {Hf : H →L[ℝ] H}
    {Hc : ι → H →L[ℝ] H} (hf : HasFDerivAt f' Hf x) (hc' : ∀ i, HasFDerivAt (c' i) (Hc i) x)
    (hstat : f' x = ∑ i, lam i • c' i x) (ha : LinearIndependent ℝ fun i ↦ c' i x) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ i,
      |leastSquaresMultiplier (f' y) (fun i ↦ c' i y) i - lam i| ≤ C * ‖y - x‖ := by
  obtain ⟨C, hC, h⟩ := exists_eventually_abs_leastSquaresMultiplier_sub_le_norm f'
    (fun i ↦ (hc' i).continuousAt) ha lam
  have hG : HasFDerivAt (fun y ↦ f' y - ∑ i, lam i • c' i y) (Hf - ∑ i, lam i • Hc i) x :=
    hf.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hc' i).const_smul (lam i))
  obtain ⟨M, hM⟩ := hG.isBigO_sub.bound
  refine ⟨C * |M|, by positivity, ?_⟩
  filter_upwards [h, hM] with y h1 h3 i
  rw [hstat, sub_self, sub_zero] at h3
  calc _ ≤ C * ‖f' y - ∑ j, lam j • c' j y‖ := h1 i
    _ ≤ C * (|M| * ‖y - x‖) := by
        gcongr
        exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _))
    _ = _ := by ring

omit [CompleteSpace H] in
/-- The difference of Fletcher's function and the augmented Lagrangian with the fixed multiplier
`λ` is at most `D ∑ i, |c i y|` if the least-squares multipliers at `y` are within `D` of `λ`. -/
private theorem abs_fletcherPenalty_sub_le {y : H} {D : ℝ}
    (h : ∀ i, |leastSquaresMultiplier (f' y) (fun i ↦ c' i y) i - lam i| ≤ D) :
    |fletcherPenalty f f' c c' μ y - augmentedLagrangian f c lam μ y| ≤ D * ∑ i, |c i y| := by
  have h1 : fletcherPenalty f f' c c' μ y - augmentedLagrangian f c lam μ y =
      -∑ i, (leastSquaresMultiplier (f' y) (fun i ↦ c' i y) i - lam i) * c i y := by
    simp only [fletcherPenalty, augmentedLagrangian, nlpLagrangian, sub_mul,
      Finset.sum_sub_distrib]
    ring
  rw [h1, abs_neg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

/-- **A KKT point is a stationary point of Fletcher's augmented Lagrangian** [NW, (15.26)][NW], for
every `μ`: for equality constraints under LICQ, with gradients that are continuous at `x`, the
function has the gradient `0` at `x`. No second derivatives are needed. -/
theorem IsKKTPoint.hasGradientAt_fletcherPenalty
    (hKKT : IsKKTPoint univ f c x lam) (hL : LICQAt univ c x)
    (hfg : HasGradientAt f (f' x) x) (hcg : ∀ i, HasGradientAt (c i) (c' i x) x)
    (hf' : ContinuousAt f' x) (hc' : ∀ i, ContinuousAt (c' i) x) :
    HasGradientAt (fletcherPenalty f f' c c' μ) 0 x := by
  have hcx : ∀ i, c i x = 0 := fun i ↦ hKKT.mem_feasibleSet.1 i (mem_univ i)
  have hgc : ∀ i, gradient (c i) x = c' i x := fun i ↦ (hcg i).gradient
  have hstat : f' x = ∑ i, lam i • c' i x := by
    rw [← hfg.gradient, hKKT.gradient_eq]
    simp only [hgc]
  have hLI : LinearIndependent ℝ fun i ↦ c' i x := by
    simpa only [hgc] using hL.linearIndependent_univ
  obtain ⟨C, hC, hev⟩ := exists_eventually_abs_leastSquaresMultiplier_sub_le_norm f' hc' hLI lam
  -- the augmented Lagrangian with the multiplier `λ` is stationary at `x`
  have h1 : HasGradientAt (augmentedLagrangian f c lam μ) 0 x := by
    have h2 := hasGradientAt_augmentedLagrangian (lam := lam) (μ := μ) hfg.differentiableAt
      fun i ↦ (hcg i).differentiableAt
    convert h2 using 1
    simp [multiplierUpdate, hcx, hKKT.gradient_eq]
  have hcO : (fun y ↦ ∑ i, |c i y|) =O[𝓝 x] fun y ↦ y - x := IsBigO.fun_sum fun i _ ↦ by
    have h2 := (hasGradientAt_iff_hasFDerivAt.1 (hcg i)).isBigO_sub
    exact (h2.congr_left fun y ↦ by simp [hcx]).abs_left
  have hG : Tendsto (fun y ↦ C * ‖f' y - ∑ j, lam j • c' j y‖) (𝓝 x) (𝓝 0) := by
    have := ((hf'.tendsto.sub (tendsto_finsetSum Finset.univ fun j _ ↦
      (hc' j).tendsto.const_smul (lam j))).norm).const_mul C
    simpa [hstat] using this
  have hx0 : fletcherPenalty f f' c c' μ x - augmentedLagrangian f c lam μ x = 0 := by
    have := abs_fletcherPenalty_sub_le (f := f) (c := c) (μ := μ) hev.self_of_nhds
    simpa [hcx] using this
  have h3 : HasFDerivAt (fun y ↦ fletcherPenalty f f' c c' μ y - augmentedLagrangian f c lam μ y)
      (0 : H →L[ℝ] ℝ) x := by
    rw [hasFDerivAt_iff_isLittleO]
    have h4 := ((isLittleO_one_iff ℝ).2 hG).mul_isBigO hcO.norm_right
    simp only [one_mul] at h4
    refine (IsBigO.trans_isLittleO (IsBigO.of_bound 1 (hev.mono fun y hy ↦ ?_)) h4).of_norm_right
    rw [hx0, zero_apply, sub_zero, sub_zero, one_mul, Real.norm_eq_abs]
    exact (abs_fletcherPenalty_sub_le hy).trans (le_abs_self _)
  rw [hasGradientAt_iff_hasFDerivAt] at h1 ⊢
  convert h3.add h1 using 1
  · funext y
    simp
  · simp

end Fletcher

section FletcherExact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H] {ι : Type*}
  [Fintype ι] {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {x : H}
  {lam : ι → ℝ}

/-- **A solution is a strict local minimizer of Fletcher's augmented Lagrangian for large `μ`**,
with quadratic growth (NW call (15.26) smooth and exact, without a statement): in finite dimension,
let `(x, λ)` be a KKT point of the equality-constrained problem at which LICQ and the second-order
sufficient conditions hold, with `f`, `c i` differentiable near `x` and gradients differentiable at
`x`. Then there are `μ̄` and `σ > 0` such that for every `μ ≥ μ̄`,
`φ_F(y; μ) ≥ φ_F(x; μ) + σ ‖y - x‖²` near `x`. -/
theorem IsKKTPoint.exists_forall_add_sq_le_fletcherPenalty {Hf : H →L[ℝ] H} {Hc : ι → H →L[ℝ] H}
    (hKKT : IsKKTPoint univ f c x lam) (hL : LICQAt univ c x)
    (hsosc : ∀ w ∈ criticalCone univ c x lam, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x w w)
    (hfg : ∀ᶠ y in 𝓝 x, HasGradientAt f (f' y) y)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 x, HasGradientAt (c i) (c' i y) y)
    (hf : HasFDerivAt f' Hf x) (hc' : ∀ i, HasFDerivAt (c' i) (Hc i) x) :
    ∃ μbar, ∃ σ > 0, ∀ μ ≥ μbar, ∀ᶠ y in 𝓝 x,
      fletcherPenalty f f' c c' μ x + σ * ‖y - x‖ ^ 2 ≤ fletcherPenalty f f' c c' μ y := by
  have hdual : ∀ {g : H → ℝ} {g' : H → H} {D : H →L[ℝ] H},
      (∀ᶠ y in 𝓝 x, HasGradientAt g (g' y) y) → HasFDerivAt g' D x →
      DifferentiableAt ℝ (fderiv ℝ g) x := fun {g g' D} hg hD ↦ by
    have h1 : fderiv ℝ g =ᶠ[𝓝 x] fun y ↦ innerSL ℝ (g' y) := by
      filter_upwards [hg] with y hy
      rw [(hasGradientAt_iff_hasFDerivAt.1 hy).fderiv]
      ext
      simp [InnerProductSpace.toDual_apply_apply]
    exact (((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).differentiableAt.comp x
      hD.differentiableAt).congr_of_eventuallyEq h1)
  have hgc : ∀ i, gradient (c i) x = c' i x := fun i ↦ (hcg i).self_of_nhds.gradient
  have hstat : f' x = ∑ i, lam i • c' i x := by
    rw [← hfg.self_of_nhds.gradient, hKKT.gradient_eq]
    simp only [hgc]
  have hLI : LinearIndependent ℝ fun i ↦ c' i x := by
    simpa only [hgc] using hL.linearIndependent_univ
  obtain ⟨C, hC, hev⟩ := exists_eventually_abs_leastSquaresMultiplier_sub_le hf hc' hstat hLI
  obtain ⟨μ₁, σ, hσ, hA⟩ := hKKT.exists_forall_add_sq_le_augmentedLagrangian
    (hfg.mono fun y hy ↦ hy.differentiableAt) (hdual hfg hf)
    (fun i ↦ (hcg i).self_of_nhds.differentiableAt)
    (fun i _ ↦ (hcg i).mono fun y hy ↦ hy.differentiableAt) (fun i _ ↦ hdual (hcg i) (hc' i)) hsosc
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨μ₁ + C ^ 2 * m / σ, σ / 2, half_pos hσ, fun μ hμ ↦ ?_⟩
  filter_upwards [hA μ₁ le_rfl, hev] with y h1 h2
  have h3 := (abs_le.1 (abs_fletcherPenalty_sub_le (f := f) (c := c) (μ := μ) h2)).1
  have h4 : fletcherPenalty f f' c c' μ x = augmentedLagrangian f c lam μ₁ x := by
    have h5 : leastSquaresMultiplier (f' x) (fun i ↦ c' i x) = lam := by
      rw [hstat]
      exact leastSquaresMultiplier_sum hLI
    rw [fletcherPenalty, h5, augmentedLagrangian_eq_of_mem_feasibleSet hKKT.mem_feasibleSet,
      augmentedLagrangian_eq_of_mem_feasibleSet hKKT.mem_feasibleSet]
  have h6 : augmentedLagrangian f c lam μ y =
      augmentedLagrangian f c lam μ₁ y + (μ - μ₁) / 2 * ∑ i, c i y ^ 2 := by
    simp only [augmentedLagrangian]
    ring
  -- `C ‖y - x‖ |c i y| ≤ σ / (2 m) ‖y - x‖² + ...`, summed over `i`
  have h7 : C * ‖y - x‖ * ∑ i, |c i y| ≤
      σ / 2 * ‖y - x‖ ^ 2 + C ^ 2 * m / σ / 2 * ∑ i, c i y ^ 2 := by
    have h8 : (∑ i, |c i y|) ^ 2 ≤ m * ∑ i, c i y ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ |c i y|)
      simpa [m] using this
    have h9 : C ^ 2 * (∑ i, |c i y|) ^ 2 / σ / 2 ≤ C ^ 2 * m / σ / 2 * ∑ i, c i y ^ 2 := by
      calc C ^ 2 * (∑ i, |c i y|) ^ 2 / σ / 2 ≤ C ^ 2 * (m * ∑ i, c i y ^ 2) / σ / 2 := by gcongr
        _ = _ := by ring
    have h10 : 0 ≤ (σ * ‖y - x‖ - C * ∑ i, |c i y|) ^ 2 / σ / 2 := by positivity
    have h11 : (σ * ‖y - x‖ - C * ∑ i, |c i y|) ^ 2 / σ / 2 =
        σ / 2 * ‖y - x‖ ^ 2 - C * ‖y - x‖ * ∑ i, |c i y| +
          C ^ 2 * (∑ i, |c i y|) ^ 2 / σ / 2 := by
      field_simp
      ring
    linarith
  have h12 : C ^ 2 * m / σ / 2 * ∑ i, c i y ^ 2 ≤ (μ - μ₁) / 2 * ∑ i, c i y ^ 2 := by
    gcongr
    linarith
  rw [h4]
  linarith

end FletcherExact

end ConvexAnalysis
