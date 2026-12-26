/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ADMM
public import ConvexAnalysis.LagrangeDual
public import ConvexAnalysis.SriQualification
public import ConvexAnalysis.UniformConvexity
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The ergodic rate of ADMM and of its proximal and linearized variants

The **proximal alternating direction method of multipliers** (AD-PMM, [Beck, Section 15.2][Beck])
for `min f x + g z` subject to `A x + B z = c` adds a quadratic form to each subproblem of ADMM:
* `x (k + 1) ∈ argmin f + (ρ / 2) ‖A · + B z k - c + y k / ρ‖² + ⟪P (· - x k), · - x k⟫ / 2`,
* `z (k + 1) ∈ argmin g + (ρ / 2) ‖A x (k + 1) + B · - c + y k / ρ‖² + ⟪Q (· - z k), · - z k⟫ / 2`,
* `y (k + 1) = y k + ρ (A x (k + 1) + B z (k + 1) - c)`.

ADMM is the case `P = 0`, `Q = 0`; the choice `P = α id - ρ A† A`, `Q = β id - ρ B† B` turns the
subproblems into proximal steps (the linearized method, AD-LPMM). For convex `f : H → EReal`,
`g : G → EReal` on real Hilbert spaces, `ρ > 0` and positive semidefinite `P`, `Q`, the values and
the residuals at the averages of the iterates `1, …, N + 1` converge with the rate `O(1 / N)` if
there is a Kuhn–Tucker point.

## Main definitions

* `ConvexAnalysis.IsProxADMMRun f g A B c ρ P Q x z y`: the sequences `x`, `z`, `y` are a run.
* `ConvexAnalysis.proxADMMDist`: the squared distance
  `‖u - x‖²_P + ‖v - z‖²_Q + ρ ‖B (v - z)‖² + ‖η - y‖² / ρ` of the analysis.
* `ConvexAnalysis.linearizedProx A ρ α`: the operator `α id - ρ A† A`.

## Main statements

* `ConvexAnalysis.IsProxADMMRun.step_le`: one step against an arbitrary point `(u, v)` and an
  arbitrary multiplier `η`, for symmetric `P`, `Q`;
  `ConvexAnalysis.IsProxADMMRun.proxADMMDist_succ_add_le`: the distance to a Kuhn–Tucker point
  decreases.
* `ConvexAnalysis.IsProxADMMRun.average_add_inner_sub_inner_le`: **the ergodic bound for an
  arbitrary comparison point**, from which all rates follow:
  `ConvexAnalysis.IsProxADMMRun.average_add_mul_norm_le` with the penalty `γ ‖A x̄ + B z̄ - c‖`, for
  a feasible `(u, v)` and `γ ≥ 0`, without any multiplier, and its case `γ = 0`,
  `ConvexAnalysis.IsProxADMMRun.average_le_of_feasible`, a bound for the value alone;
  `ConvexAnalysis.IsProxADMMRun.sub_mul_norm_average_le`, a bound for the residual at a Kuhn–Tucker
  point for every `γ > ‖ys‖`.
* `ConvexAnalysis.IsProxADMMRun.average_le_and_le_and_mul_norm_le`: **the rate**
  [Beck, Theorem 15.4][Beck] at a Kuhn–Tucker point, with a lower bound for the value as well;
  `ConvexAnalysis.IsProxADMMRun.average_le_and_le_and_mul_norm_le_of_intrinsicInterior` under
  Beck's assumptions, `ConvexAnalysis.admm_average_le_and_le_and_mul_norm_le` for ADMM and
  `ConvexAnalysis.IsProxADMMRun.average_le_and_le_and_mul_norm_le_of_linearizedProx` for the
  linearized method.
* `ConvexAnalysis.IsProxADMMRun.average_comp_le_of_lipschitz`: for `min f x + g (A x - c)` with a
  Lipschitz `g`, a rate at the feasible points `x̄`, against every `u`.
  `ConvexAnalysis.average_le_and_le_and_mul_norm_le_of_eq`: the rate for `min f x` subject to
  `A x = b`, a method without a second block.
* `ConvexAnalysis.exists_isProxADMMRun`: **runs exist** if the subproblems are solvable;
  `ConvexAnalysis.exists_isProxADMMRun_of_mul_norm_sq_le` if the quadratic parts are coercive
  (`ConvexAnalysis.ConvexFun.existsUnique_isMinOn_add_norm_sq_add_inner`; in finite dimension
  `ConvexAnalysis.exists_pos_mul_norm_sq_le_of_forall_eq_zero` gives the constant), and
  `ConvexAnalysis.exists_isProxADMMRun_linearizedProx` for the linearized method.
* `ConvexAnalysis.isProxADMMRun_linearizedProx_iff`: **the explicit steps of the linearized
  method**, from `ConvexAnalysis.isMinOn_add_linearizedProx_iff_isProxAt`;
  `ConvexAnalysis.isProxADMMRun_neg_id_iff`: for `B = -id` and `Q = 0` the `z`-step is a proximal
  step (`ConvexAnalysis.isMinOn_add_norm_sq_neg_id_iff_isProxAt`).
* `ConvexAnalysis.exists_kkt_of_zero_mem_strongRelativeInterior`,
  `ConvexAnalysis.exists_kkt_of_intrinsicInterior`: **a primal solution has a multiplier** under a
  qualification condition; `ConvexAnalysis.exists_isMaxOn_admmDual_of_intrinsicInterior`: **strong
  duality** [Beck, Theorem 15.3][Beck].
* `ConvexAnalysis.ConvexFun.apply_sum_smul_le`: **Jensen's inequality** for functions with values in
  `EReal`.

`ConvexAnalysis/ADMMErgodicExamples.lean` has applications with explicit steps and constants.

## Implementation notes

**Notation.** Beck's `G` is `P` here, since `G` is the second space, and Beck's
`C = ρ Bᵀ B + Q` is not named: `‖v - z‖²_C = ‖v - z‖²_Q + ρ ‖B (v - z)‖²`.

**The source.** [Beck, Theorem 15.4][Beck] is correct as printed, including both constants. With
`δ = (‖x⋆ - x 0‖²_P + ‖z⋆ - z 0‖²_C + (γ + ‖y 0‖)² / ρ) / (2 (N + 1))` the bounds are `δ` for the
value and `2 δ / γ` for the residual. The averages start with the first computed iterates `x 1`,
`z 1` and have `N + 1` terms; the starting point is not in them. Which assumption the proof uses:
* positive semidefinite `P` and `Q`: to drop their terms, and symmetry for the optimality
  conditions of the steps;
* closed `f`, `g` and a feasible point in the relative interiors of the domains: only for the
  existence of a multiplier;
* solvable subproblems: only for the existence of the run;
* finite dimension: only for the form of the qualification condition.

Here a Kuhn–Tucker point is the hypothesis, in Hilbert spaces. It is needed for the residual and for
the lower bound of the value, which has the same constant and follows from
`ConvexAnalysis.add_le_add_mul_norm_of_kkt`. The upper bound of the value holds with `γ = 0` and
without a multiplier. The residual bound is stated as `γ ‖A x̄ + B z̄ - c‖ ≤ 2 δ`, which
needs no `γ > 0`. The linearized method needs `α > 0` for its proximal steps; `α ≥ ρ ‖A‖²` gives
this only for `A ≠ 0`.

**Iterates.** As in `ConvexAnalysis/ADMM.lean`, the iterates are given as minimizers. Here they are
collected in a structure, since the run has two further parameters and occurs in many statements.

**Not formalized:** the convergence of the iterates of the proximal method (Fejér monotonicity is
`ConvexAnalysis.IsProxADMMRun.proxADMMDist_succ_add_le`; the limit argument of
`ConvexAnalysis/ADMMStep.lean` would have to be redone with the seminorms of `P` and `Q`), a dual
step `τ ρ` in the ergodic rate, over-relaxed variants, and a rate for the last iterate.

**Other work.** According to Beck's bibliographic notes the method with proximal terms is due to
[Eckstein][Eckstein1994], [Shefi–Teboulle][ShefiTeboulle2014] analyse a class of methods that
contains it, and the proof of [Beck, Theorem 15.4][Beck] combines arguments of He–Yuan and
Gao–Zhang. [He–Yuan, Theorem 4.1][HeYuan2012a] have a semidefinite proximal term in the first step
and none in the second, so that ADMM and its linearized form in the first block are both covered,
for real-valued convex functions on closed convex sets; the ergodic `O(1 / t)` bound is one for a
variational inequality, against every point of the feasible set of that inequality.
[Gao–Zhang, Theorem 2.2][GaoZhang2017] have two proximal terms and a smooth part of the objective
that couples the blocks, for a strongly convex second function and a sufficiently large second
proximal term, and bound the value plus a multiple of the residual; they then derive separate
bounds, for the residual with the factor of `ConvexAnalysis.IsProxADMMRun.sub_mul_norm_average_le`.
The proof here follows Beck, who also has an arbitrary comparison point up to his (15.22).

ReasBook (branch `v4.30.0`, Chapter 15 of its formalization of Beck's book) proves strong duality
[Beck, Theorem 15.3][Beck], with the equality of the values and a dual solution, and the upper value
bound and the residual bound in finite dimension, for a primal and a dual solution under a bundle of
Beck's assumptions, and has the recursions of Beck's examples. optlib proves the convergence of ADMM
with a dual step `τ ρ` (see `ConvexAnalysis/ADMMStep.lean`) and has no file on a rate. Nothing was
adapted from either. Mathlib has no ADMM, and no open Mathlib pull request proposes one (searched
for ADMM, alternating direction, method of multipliers, augmented Lagrangian, ergodic).

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapter 15.
* [B. He, X. Yuan, *On the O(1/n) convergence rate of the Douglas–Rachford alternating direction
  method*][HeYuan2012a], SIAM J. Numer. Anal. 50 (2012), 700–709; Theorem 4.1 is cited in the
  numbering of the public preprint.
* [X. Gao, S.-Z. Zhang, *First-order algorithms for convex optimization with nonseparable objective
  and coupled constraints*][GaoZhang2017], J. Oper. Res. Soc. China 5 (2017), 131–159; Theorem 2.2
  is cited in the numbering of the public preprint.
* [J. Eckstein, *Some saddle-function splitting methods for convex programming*][Eckstein1994],
  Optim. Methods Softw. 4 (1994), 75–83.
* [R. Shefi, M. Teboulle, *Rate of convergence analysis of decomposition methods based on the
  proximal method of multipliers for convex minimization*][ShefiTeboulle2014], SIAM J. Optim. 24
  (2014), 269–297.

## Tags

alternating direction method of multipliers, ADMM, proximal ADMM, linearized ADMM, ergodic
convergence, convergence rate, Lagrange multiplier, Kuhn–Tucker point
-/

@[expose] public section

open Set Filter Topology Finset
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

variable {H G K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {f : H → EReal} {g : G → EReal} {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c : K} {ρ : ℝ}
  {P : H →L[ℝ] H} {Q : G →L[ℝ] G} {x : ℕ → H} {z : ℕ → G} {y : ℕ → K}

/-! ### Jensen's inequality -/

section Jensen

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] {φ : E → EReal}

/-- **Jensen's inequality** for a convex function with values in `EReal`: if `φ (x i) ≤ a i` with
real `a i`, then `φ (∑ w i x i) ≤ ∑ w i a i` for weights `w i ≥ 0` with the sum `1`. For real-valued
functions this is Mathlib's `ConvexOn.map_sum_le`. -/
theorem ConvexFun.apply_sum_smul_le (hφ : ConvexFun φ) {s : Finset ι} {w : ι → ℝ} {x : ι → E}
    {a : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (h : ∀ i ∈ s, φ (x i) ≤ a i) :
    φ (∑ i ∈ s, w i • x i) ≤ ((∑ i ∈ s, w i * a i : ℝ) : EReal) := by
  have hm := Convex.sum_mem (z := fun i ↦ (x i, a i)) hφ hw hw1
    fun i hi ↦ show (x i, a i) ∈ epigraph φ from h i hi
  simpa [mem_epigraph, Prod.fst_sum, Prod.snd_sum] using hm

/-- **Jensen's inequality for an average** and a convex function with values in `EReal`: if
`φ (x k) ≤ a k` with real `a k` for `k ≤ N`, then the value of `φ` at the average of `x 0, …, x N`
is at most the average of `a 0, …, a N`. -/
theorem ConvexFun.apply_average_le (hφ : ConvexFun φ) {x : ℕ → E} {a : ℕ → ℝ} {N : ℕ}
    (h : ∀ k ∈ range (N + 1), φ (x k) ≤ a k) :
    φ ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x k) ≤
      (((N + 1 : ℝ)⁻¹ * ∑ k ∈ range (N + 1), a k : ℝ) : EReal) := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [Finset.smul_sum, Finset.mul_sum]
  exact hφ.apply_sum_smul_le (fun _ _ ↦ by positivity) (by simp [hN.ne']) h

end Jensen

/-! ### The method -/

/-- A run of the **proximal alternating direction method of multipliers** (AD-PMM,
[Beck, Section 15.2.1][Beck]) for `min f x + g z` subject to `A x + B z = c` with the penalty `ρ`
and the proximal operators `P`, `Q` (Beck's `G`, `Q`): `x (k + 1)` minimizes
`f + (ρ / 2) ‖A · + B z k - c + y k / ρ‖² + ⟪P (· - x k), · - x k⟫ / 2`, `z (k + 1)` minimizes
`g + (ρ / 2) ‖A x (k + 1) + B · - c + y k / ρ‖² + ⟪Q (· - z k), · - z k⟫ / 2`, and
`y (k + 1) = y k + ρ (A x (k + 1) + B z (k + 1) - c)`. For `P = 0`, `Q = 0` this is ADMM
(`ConvexAnalysis.isProxADMMRun_zero_iff`). -/
structure IsProxADMMRun (f : H → EReal) (g : G → EReal) (A : H →L[ℝ] K) (B : G →L[ℝ] K) (c : K)
    (ρ : ℝ) (P : H →L[ℝ] H) (Q : G →L[ℝ] G) (x : ℕ → H) (z : ℕ → G) (y : ℕ → K) : Prop where
  /-- The `x`-step. -/
  isMinOn_fst : ∀ k, IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 +
    ⟪P (u - x k), u - x k⟫_ℝ / 2 : ℝ) : EReal)) univ (x (k + 1))
  /-- The `z`-step. -/
  isMinOn_snd : ∀ k, IsMinOn (fun v ↦ g v +
    ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 +
      ⟪Q (v - z k), v - z k⟫_ℝ / 2 : ℝ) : EReal)) univ (z (k + 1))
  /-- The multiplier step. -/
  multiplier_succ : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)

/-- For `P = 0` and `Q = 0` the proximal method is ADMM, with the steps in the form of
`ConvexAnalysis.admm_exists_tendsto_toWeakSpace`. -/
theorem isProxADMMRun_zero_iff : IsProxADMMRun f g A B c ρ 0 0 x z y ↔
    (∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1))) ∧
    (∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1))) ∧
    ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only [zero_apply, inner_zero_left, zero_div, add_zero] at h1 h2
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, h3⟩ <;> simpa only [zero_apply, inner_zero_left, zero_div, add_zero]

/-- The squared distance `‖(u, v, η) - (x, z, y)‖²` in the seminorm of the convergence analysis of
the proximal ADMM, the block diagonal form with the blocks `P`, `ρ B† B + Q` and `ρ⁻¹`:
`⟪P (u - x), u - x⟫ + ⟪Q (v - z), v - z⟫ + ρ ‖B (v - z)‖² + ρ⁻¹ ‖η - y‖²`. In the notation of
[Beck, Theorem 15.4][Beck], `‖u - x‖²_G + ‖v - z‖²_C + ‖η - y‖² / ρ` with `C = ρ Bᵀ B + Q`. -/
noncomputable def proxADMMDist (B : G →L[ℝ] K) (ρ : ℝ) (P : H →L[ℝ] H) (Q : G →L[ℝ] G)
    (u : H) (v : G) (η : K) (x : H) (z : G) (y : K) : ℝ :=
  ⟪P (u - x), u - x⟫_ℝ + ⟪Q (v - z), v - z⟫_ℝ + ρ * ‖B (v - z)‖ ^ 2 + ρ⁻¹ * ‖η - y‖ ^ 2

/-- The squared distance is nonnegative for positive semidefinite `P` and `Q`. -/
theorem proxADMMDist_nonneg (hP : P.IsPositive) (hQ : Q.IsPositive) (hρ : 0 ≤ ρ) (u : H) (v : G)
    (η : K) (x : H) (z : G) (y : K) : 0 ≤ proxADMMDist B ρ P Q u v η x z y := by
  have := hP.inner_nonneg_left (u - x)
  have := hQ.inner_nonneg_left (v - z)
  unfold proxADMMDist
  positivity

/-! ### One step -/

/-- For a symmetric `P`, the function `u ↦ (ρ / 2) ‖A u + w‖² + ⟪P (u - a), u - a⟫ / 2` has the
gradient `ρ A† (A p + w) + P (p - a)` at `p`. -/
theorem hasGradientAt_norm_sq_add_inner [CompleteSpace H] [CompleteSpace K]
    (hP : (P : H →ₗ[ℝ] H).IsSymmetric) (A : H →L[ℝ] K) (ρ : ℝ) (w : K) (a p : H) :
    HasGradientAt (fun u ↦ ρ / 2 * ‖A u + w‖ ^ 2 + ⟪P (u - a), u - a⟫_ℝ / 2)
      (ρ • (A†) (A p + w) + P (p - a)) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (((A.hasFDerivAt (x := p)).add_const w).norm_sq).const_mul (ρ / 2)
  have h2 : HasFDerivAt (fun u ↦ u - a) (ContinuousLinearMap.id ℝ H) p :=
    (hasFDerivAt_id p).sub_const a
  have h3 := ((P.hasFDerivAt.comp p h2).inner ℝ h2).mul_const (2⁻¹ : ℝ)
  refine ((h1.add h3).congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).congr_fderiv ?_
  · simp [div_eq_mul_inv]
  ext v
  have hs : ⟪P v, p - a⟫_ℝ = ⟪P (p - a), v⟫_ℝ := by
    rw [real_inner_comm]
    exact (hP (p - a) v).symm
  simp [ContinuousLinearMap.adjoint_inner_left, hs, -map_sub]
  ring

namespace IsProxADMMRun

/-- The optimality condition of the `x`-step, [Beck, (15.15)][Beck]:
`-(A† (y k + ρ (A x (k + 1) + B z k - c)) + P (x (k + 1) - x k)) ∈ ∂f (x (k + 1))`. -/
theorem hasSubgradientAt_fst [CompleteSpace H] [CompleteSpace K]
    (h : IsProxADMMRun f g A B c ρ P Q x z y) (hf : ConvexFun f) (hfp : IsProper f) (hρ : 0 < ρ)
    (hP : (P : H →ₗ[ℝ] H).IsSymmetric) (k : ℕ) :
    HasSubgradientAt f (-((A†) (y k + ρ • (A (x (k + 1)) + B (z k) - c)) +
      P (x (k + 1) - x k))) (x (k + 1)) := by
  have hm := h.isMinOn_fst k
  simp only [add_sub_assoc, add_assoc] at hm
  have h1 := hf.hasSubgradientAt_neg_of_isMinOn_add hfp
    (hasGradientAt_norm_sq_add_inner hP A ρ (B (z k) + (-c + ρ⁻¹ • y k)) (x k) (x (k + 1)))
    (by simpa only [sub_eq_add_neg, add_assoc] using hm)
  convert h1 using 3
  rw [← map_smul]
  congr 1
  rw [← add_assoc, ← add_assoc, smul_add _ _ (ρ⁻¹ • y k), smul_inv_smul₀ hρ.ne']
  module

/-- The optimality condition of the `z`-step, [Beck, (15.16)][Beck]:
`-(B† y (k + 1) + Q (z (k + 1) - z k)) ∈ ∂g (z (k + 1))`. -/
theorem hasSubgradientAt_snd [CompleteSpace G] [CompleteSpace K]
    (h : IsProxADMMRun f g A B c ρ P Q x z y) (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ)
    (hQ : (Q : G →ₗ[ℝ] G).IsSymmetric) (k : ℕ) :
    HasSubgradientAt g (-((B†) (y (k + 1)) + Q (z (k + 1) - z k))) (z (k + 1)) := by
  have hm := h.isMinOn_snd k
  have e : ∀ v, A (x (k + 1)) + B v - c + ρ⁻¹ • y k =
      B v + (A (x (k + 1)) - c + ρ⁻¹ • y k) := fun v ↦ by abel
  simp only [e] at hm
  have h1 := hg.hasSubgradientAt_neg_of_isMinOn_add hgp
    (hasGradientAt_norm_sq_add_inner hQ B ρ (A (x (k + 1)) - c + ρ⁻¹ • y k) (z k) (z (k + 1))) hm
  convert h1 using 3
  rw [← map_smul, h.multiplier_succ k]
  congr 1
  rw [← add_assoc, smul_add _ _ (ρ⁻¹ • y k), smul_inv_smul₀ hρ.ne']
  module

end IsProxADMMRun

/-- The algebra of one step in `K`, with `r` the residual of the iterates, `R` the residual of the
comparison point, `b = B (v - z (k + 1))`, `d = B (z (k + 1) - z k)`, `e = η - y k`. -/
private theorem proxADMM_aux (hρ : 0 < ρ) (r R b d η y : K) :
    -⟪R - r - b, y + ρ • (r - d)⟫_ℝ - ⟪b, y + ρ • r⟫_ℝ =
      ⟪r, η⟫_ℝ - ⟪R, y + ρ • (r - d)⟫_ℝ + (ρ * ‖b‖ ^ 2 + ρ⁻¹ * ‖η - (y + ρ • r)‖ ^ 2 -
        (ρ * ‖b + d‖ ^ 2 + ρ⁻¹ * ‖η - y‖ ^ 2)) / 2 + ρ * ‖r - d‖ ^ 2 / 2 := by
  have e : η - (y + ρ • r) = (η - y) - ρ • r := by abel
  rw [e, norm_sub_sq_real (η - y) (ρ • r), norm_smul, Real.norm_of_nonneg hρ.le, mul_pow,
    norm_add_sq_real b d, norm_sub_sq_real r d]
  simp only [inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm r η, real_inner_comm r y, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The algebra of a proximal term: the three-point identity for a symmetric `P`. -/
private theorem inner_three_point (hP : (P : H →ₗ[ℝ] H).IsSymmetric) (u p a : H) :
    -⟪u - p, P (p - a)⟫_ℝ = (⟪P (u - p), u - p⟫_ℝ - ⟪P (u - a), u - a⟫_ℝ) / 2 +
      ⟪P (p - a), p - a⟫_ℝ / 2 := by
  have e : u - a = (u - p) + (p - a) := by abel
  have hs : ⟪P (u - p), p - a⟫_ℝ = ⟪u - p, P (p - a)⟫_ℝ := hP _ _
  have hs' : ⟪P (p - a), u - p⟫_ℝ = ⟪u - p, P (p - a)⟫_ℝ := real_inner_comm _ _
  rw [e, map_add, inner_add_left, inner_add_right, inner_add_right, hs, hs']
  ring

section Rates

variable [CompleteSpace H] [CompleteSpace G] [CompleteSpace K]

namespace IsProxADMMRun

/-- **One step of the proximal ADMM** against an arbitrary point `(u, v)` and an arbitrary
multiplier `η`, sharper than the inequality (15.21) in the proof of [Beck, Theorem 15.4][Beck],
which drops the last three terms: with `q = y k + ρ (A x (k + 1) + B z k - c)` and
`D k = ConvexAnalysis.proxADMMDist B ρ P Q u v η (x k) (z k) (y k)`,
`f (x (k + 1)) + g (z (k + 1)) + ⟪A x (k + 1) + B z (k + 1) - c, η⟫ - ⟪A u + B v - c, q⟫ +
(D (k + 1) - D k) / 2 + (‖x (k + 1) - x k‖²_P + ‖z (k + 1) - z k‖²_Q +
ρ ‖A x (k + 1) + B z k - c‖²) / 2 ≤ f u + g v`. Here `P` and `Q` need only be symmetric. -/
theorem step_le (h : IsProxADMMRun f g A B c ρ P Q x z y) (hf : ConvexFun f) (hfp : IsProper f)
    (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ) (hP : (P : H →ₗ[ℝ] H).IsSymmetric)
    (hQ : (Q : G →ₗ[ℝ] G).IsSymmetric) (u : H) (v : G) (η : K) (k : ℕ) :
    f (x (k + 1)) + g (z (k + 1)) + ((⟪A (x (k + 1)) + B (z (k + 1)) - c, η⟫_ℝ -
        ⟪A u + B v - c, y k + ρ • (A (x (k + 1)) + B (z k) - c)⟫_ℝ +
        (proxADMMDist B ρ P Q u v η (x (k + 1)) (z (k + 1)) (y (k + 1)) -
          proxADMMDist B ρ P Q u v η (x k) (z k) (y k)) / 2 +
        (⟪P (x (k + 1) - x k), x (k + 1) - x k⟫_ℝ + ⟪Q (z (k + 1) - z k), z (k + 1) - z k⟫_ℝ +
          ρ * ‖A (x (k + 1)) + B (z k) - c‖ ^ 2) / 2 : ℝ) : EReal) ≤ f u + g v := by
  have h1 := h.hasSubgradientAt_fst hf hfp hρ hP k
  have h2 := h.hasSubgradientAt_snd hg hgp hρ hQ k
  obtain ⟨s, hs⟩ := h1.exists_coe
  obtain ⟨t, ht⟩ := h2.exists_coe
  have i1 := (hasSubgradientAt_iff_of_eq_coe hs).1 h1 u
  have i2 := (hasSubgradientAt_iff_of_eq_coe ht).1 h2 v
  refine le_trans (le_of_eq ?_) (add_le_add i1 i2)
  rw [hs, ht, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  have aux := proxADMM_aux hρ (A (x (k + 1)) + B (z (k + 1)) - c) (A u + B v - c)
    (B (v - z (k + 1))) (B (z (k + 1) - z k)) η (y k)
  have e1 : A u + B v - c - (A (x (k + 1)) + B (z (k + 1)) - c) - B (v - z (k + 1)) =
      A (u - x (k + 1)) := by
    rw [map_sub, map_sub]
    abel
  have e2 : A (x (k + 1)) + B (z (k + 1)) - c - B (z (k + 1) - z k) =
      A (x (k + 1)) + B (z k) - c := by
    rw [map_sub]
    abel
  have e3 : B (v - z (k + 1)) + B (z (k + 1) - z k) = B (v - z k) := by
    rw [← map_add]
    congr 1
    abel
  rw [e1, e2, e3, ← h.multiplier_succ k] at aux
  have p1 := inner_three_point hP u (x (k + 1)) (x k)
  have p2 := inner_three_point hQ v (z (k + 1)) (z k)
  simp only [inner_neg_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    proxADMMDist]
  rw [inner_add_right] at aux
  simp only [inner_add_right] at aux ⊢
  linarith

/-- **The distance to a Kuhn–Tucker point decreases** (Fejér monotonicity for
`ConvexAnalysis.proxADMMDist`): for a Kuhn–Tucker point `(xs, zs, ys)` and
`D k = ConvexAnalysis.proxADMMDist B ρ P Q xs zs ys (x k) (z k) (y k)`,
`D (k + 1) + ‖x (k + 1) - x k‖²_P + ‖z (k + 1) - z k‖²_Q + ρ ‖A x (k + 1) + B z k - c‖² ≤ D k`. The
case `η = ys` of `ConvexAnalysis.IsProxADMMRun.step_le`. The inequality needs only symmetric `P` and
`Q`; `D (k + 1) ≤ D k` follows from it if they are positive semidefinite. -/
theorem proxADMMDist_succ_add_le (h : IsProxADMMRun f g A B c ρ P Q x z y) (hf : ConvexFun f)
    (hg : ConvexFun g) (hρ : 0 < ρ) (hP : (P : H →ₗ[ℝ] H).IsSymmetric)
    (hQ : (Q : G →ₗ[ℝ] G).IsSymmetric) {xs : H} {zs : G} {ys : K}
    (hxs : HasSubgradientAt f (-((A†) ys)) xs) (hzs : HasSubgradientAt g (-((B†) ys)) zs)
    (hcs : A xs + B zs = c) (k : ℕ) :
    proxADMMDist B ρ P Q xs zs ys (x (k + 1)) (z (k + 1)) (y (k + 1)) +
      (⟪P (x (k + 1) - x k), x (k + 1) - x k⟫_ℝ + ⟪Q (z (k + 1) - z k), z (k + 1) - z k⟫_ℝ +
        ρ * ‖A (x (k + 1)) + B (z k) - c‖ ^ 2) ≤
      proxADMMDist B ρ P Q xs zs ys (x k) (z k) (y k) := by
  have h1 := h.step_le hf hxs.isProper hg hzs.isProper hρ hP hQ xs zs ys k
  have h2 := add_sub_inner_le_of_kkt hxs hzs hcs (x (k + 1)) (z (k + 1))
  obtain ⟨a, ha⟩ := (h.hasSubgradientAt_fst hf hxs.isProper hρ hP k).exists_coe
  obtain ⟨b, hb⟩ := (h.hasSubgradientAt_snd hg hzs.isProper hρ hQ k).exists_coe
  obtain ⟨s, hs⟩ := hxs.exists_coe
  obtain ⟨t, ht⟩ := hzs.exists_coe
  rw [hcs, sub_self, inner_zero_left, sub_zero, ha, hb, hs, ht] at h1
  rw [ha, hb, hs, ht] at h2
  norm_cast at h1 h2
  linarith

end IsProxADMMRun

/-- At a Kuhn–Tucker point `(xs, zs, ys)` the optimal value is bounded by the value and the residual
at any point: `f xs + g zs ≤ f u + g v + ‖ys‖ ‖A u + B v - c‖`. -/
theorem add_le_add_mul_norm_of_kkt {xs : H} {zs : G} {ys : K}
    (hxs : HasSubgradientAt f (-((A†) ys)) xs) (hzs : HasSubgradientAt g (-((B†) ys)) zs)
    (hcs : A xs + B zs = c) (u : H) (v : G) :
    f xs + g zs ≤ f u + g v + ((‖ys‖ * ‖A u + B v - c‖ : ℝ) : EReal) := by
  have h := add_le_add (add_sub_inner_le_of_kkt hxs hzs hcs u v)
    (EReal.coe_le_coe_iff.2 (abs_le.1 (abs_real_inner_le_norm (A u + B v - c) ys)).2)
  rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at h
  rwa [mul_comm ‖ys‖]

/-- Moving a real summand to the other side. -/
private theorem le_add_of_add_coe_le {a : EReal} {r s : ℝ} {t : ℝ} {q : ℝ}
    (h : a + ((r : ℝ) : EReal) ≤ (s : EReal) + t + ((q : ℝ) : EReal)) :
    a ≤ ((s + t + q - r : ℝ) : EReal) := by
  induction a with
  | bot => exact bot_le
  | top =>
    rw [EReal.top_add_coe] at h
    exact absurd (top_le_iff.1 h) (by norm_cast)
  | coe a =>
    norm_cast at h ⊢
    linarith

/-! ### The averages -/

namespace IsProxADMMRun

/-- **The ergodic bound of the proximal ADMM for an arbitrary comparison point**, a form of
[Beck, (15.22)][Beck]: let `x̄`, `z̄` be the averages of the iterates `1, …, N + 1` and `q̄` the
average of `q k = y k + ρ (A x (k + 1) + B z k - c)`, `k ≤ N`. For all `u`, `v`, `η`,
`f x̄ + g z̄ + ⟪A x̄ + B z̄ - c, η⟫ - ⟪A u + B v - c, q̄⟫ ≤ f u + g v + D / (2 (N + 1))` with
`D = ‖u - x 0‖²_P + ‖v - z 0‖²_Q + ρ ‖B (v - z 0)‖² + ‖η - y 0‖² / ρ`
(`ConvexAnalysis.proxADMMDist`): the difference of the Lagrangian at `(x̄, z̄, η)` and at
`(u, v, q̄)`. Neither a solution nor a multiplier is assumed to exist. -/
theorem average_add_inner_sub_inner_le (h : IsProxADMMRun f g A B c ρ P Q x z y)
    (hf : ConvexFun f) (hfp : IsProper f) (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ)
    (hP : P.IsPositive) (hQ : Q.IsPositive) (u : H) (v : G) (η : K) (N : ℕ) :
    f ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) +
        g ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)) +
        ((⟪A ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) +
            B ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)) - c, η⟫_ℝ -
          ⟪A u + B v - c, (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1),
            (y k + ρ • (A (x (k + 1)) + B (z k) - c))⟫_ℝ : ℝ) : EReal) ≤
      f u + g v + ((proxADMMDist B ρ P Q u v η (x 0) (z 0) (y 0) / (2 * (N + 1)) : ℝ) :
        EReal) := by
  rcases eq_or_ne (f u) ⊤ with hu | hu
  · rw [hu, EReal.top_add_of_ne_bot (hgp.ne_bot v), EReal.top_add_coe]
    exact le_top
  rcases eq_or_ne (g v) ⊤ with hv | hv
  · rw [hv, EReal.add_top_of_ne_bot (hfp.ne_bot u), EReal.top_add_coe]
    exact le_top
  obtain ⟨s, hs⟩ : ∃ s : ℝ, f u = s := ⟨_, (EReal.coe_toReal hu (hfp.ne_bot u)).symm⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, g v = t := ⟨_, (EReal.coe_toReal hv (hgp.ne_bot v)).symm⟩
  choose a ha using fun k ↦ (h.hasSubgradientAt_fst hf hfp hρ hP.isSymmetric k).exists_coe
  choose b hb using fun k ↦ (h.hasSubgradientAt_snd hg hgp hρ hQ.isSymmetric k).exists_coe
  have hN : (0 : ℝ) < N + 1 := by positivity
  set r : ℕ → K := fun k ↦ A (x (k + 1)) + B (z (k + 1)) - c with hr
  set q : ℕ → K := fun k ↦ y k + ρ • (A (x (k + 1)) + B (z k) - c) with hq
  set D : ℕ → ℝ := fun k ↦ proxADMMDist B ρ P Q u v η (x k) (z k) (y k) with hD
  have hstep : ∀ k, a k + b k + (⟪r k, η⟫_ℝ - ⟪A u + B v - c, q k⟫_ℝ) ≤
      s + t + (D k - D (k + 1)) / 2 := fun k ↦ by
    have h1 := h.step_le hf hfp hg hgp hρ hP.isSymmetric hQ.isSymmetric u v η k
    rw [ha, hb, hs, ht, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
    have p1 := hP.inner_nonneg_left (x (k + 1) - x k)
    have p2 := hQ.inner_nonneg_left (z (k + 1) - z k)
    have p3 : 0 ≤ ρ * ‖A (x (k + 1)) + B (z k) - c‖ ^ 2 := by positivity
    simp only [hr, hq, hD]
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range (N + 1)) ↦ hstep k
  have htel : ∑ k ∈ range (N + 1), (D k - D (k + 1)) / 2 = (D 0 - D (N + 1)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_range_sub']
  have hDN : 0 ≤ D (N + 1) := proxADMMDist_nonneg hP hQ hρ.le _ _ _ _ _ _
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← sum_inner, ← inner_sum] at hsum
  rw [htel] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one] at hsum
  have hf1 := hf.apply_average_le (x := fun k ↦ x (k + 1)) (N := N) fun k _ ↦ (ha k).le
  have hg1 := hg.apply_average_le (x := fun k ↦ z (k + 1)) (N := N) fun k _ ↦ (hb k).le
  have hres : A ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) +
      B ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)) - c =
        (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), r k := by
    simp only [hr, Finset.sum_sub_distrib, Finset.sum_add_distrib, map_smul, map_sum,
      Finset.sum_const, Finset.card_range, smul_sub, smul_add]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add_one, inv_mul_cancel₀ hN.ne', one_smul]
  rw [hres, hs, ht]
  refine (add_le_add (add_le_add hf1 hg1) le_rfl).trans ?_
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    real_inner_smul_left, real_inner_smul_right]
  have key := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN.le)
  have e1 : (N + 1 : ℝ)⁻¹ * ((N + 1) * s + (N + 1) * t + (D 0 - D (N + 1)) / 2) =
      s + t + (N + 1 : ℝ)⁻¹ * ((D 0 - D (N + 1)) / 2) := by
    field_simp
  have e2 : D 0 / (2 * (N + 1)) = (N + 1 : ℝ)⁻¹ * (D 0 / 2) := by
    field_simp
  have e3 : (N + 1 : ℝ)⁻¹ * ((D 0 - D (N + 1)) / 2) ≤ (N + 1 : ℝ)⁻¹ * (D 0 / 2) := by
    gcongr
    linarith
  change _ ≤ s + t + D 0 / (2 * (N + 1))
  rw [e1] at key
  rw [e2]
  linarith

/-- **The ergodic bound for a feasible comparison point** (`A u + B v = c`) and an arbitrary `η`:
`f x̄ + g z̄ + ⟪A x̄ + B z̄ - c, η⟫ ≤ f u + g v + D / (2 (N + 1))`, the inequality in the proof of
[Beck, Theorem 15.4][Beck] before the maximum over `η` is taken. -/
theorem average_add_inner_le (h : IsProxADMMRun f g A B c ρ P Q x z y)
    (hf : ConvexFun f) (hfp : IsProper f) (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ)
    (hP : P.IsPositive) (hQ : Q.IsPositive) {u : H} {v : G} (huv : A u + B v = c) (η : K) (N : ℕ) :
    f ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) +
        g ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)) +
        ((⟪A ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) +
            B ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)) - c, η⟫_ℝ : ℝ) : EReal) ≤
      f u + g v + ((proxADMMDist B ρ P Q u v η (x 0) (z 0) (y 0) / (2 * (N + 1)) : ℝ) :
        EReal) := by
  have h1 := h.average_add_inner_sub_inner_le hf hfp hg hgp hρ hP hQ u v η N
  rwa [huv, sub_self, inner_zero_left, sub_zero] at h1

/-- **The ergodic bound with the residual as a penalty**: for a feasible `(u, v)` and `γ ≥ 0`,
`f x̄ + g z̄ + γ ‖A x̄ + B z̄ - c‖ ≤ f u + g v + (‖u - x 0‖²_P + ‖v - z 0‖²_Q + ρ ‖B (v - z 0)‖² +
(γ + ‖y 0‖)² / ρ) / (2 (N + 1))`, the last inequality in the proof of
[Beck, Theorem 15.4][Beck]. No multiplier is assumed to exist. -/
theorem average_add_mul_norm_le (h : IsProxADMMRun f g A B c ρ P Q x z y)
    (hf : ConvexFun f) (hfp : IsProper f) (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ)
    (hP : P.IsPositive) (hQ : Q.IsPositive) {u : H} {v : G} (huv : A u + B v = c) {γ : ℝ}
    (hγ : 0 ≤ γ) (N : ℕ) :
    f ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) +
        g ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)) +
        ((γ * ‖A ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) +
            B ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)) - c‖ : ℝ) : EReal) ≤
      f u + g v + (((⟪P (u - x 0), u - x 0⟫_ℝ + ⟪Q (v - z 0), v - z 0⟫_ℝ +
        ρ * ‖B (v - z 0)‖ ^ 2 + ρ⁻¹ * (γ + ‖y 0‖) ^ 2) / (2 * (N + 1)) : ℝ) : EReal) := by
  set r := A ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) +
    B ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)) - c with hr
  have h1 := h.average_add_inner_le hf hfp hg hgp hρ hP hQ huv ((γ * ‖r‖⁻¹) • r) N
  rw [← hr] at h1
  have e : ⟪r, (γ * ‖r‖⁻¹) • r⟫_ℝ = γ * ‖r‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖r‖ 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [e] at h1
  refine h1.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_))
  have hn : ‖(γ * ‖r‖⁻¹) • r‖ ≤ γ := by
    rw [norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg hγ, mul_assoc]
    exact mul_le_of_le_one_right hγ (inv_mul_le_one (a := ‖r‖))
  have hn' : ‖(γ * ‖r‖⁻¹) • r - y 0‖ ≤ γ + ‖y 0‖ := (norm_sub_le _ _).trans (by gcongr)
  unfold proxADMMDist
  gcongr

/-- **The value bound against every feasible point**: for `A u + B v = c`,
`f x̄ + g z̄ ≤ f u + g v +
(‖u - x 0‖²_P + ‖v - z 0‖²_Q + ρ ‖B (v - z 0)‖² + ‖y 0‖² / ρ) / (2 (N + 1))`.
Neither a multiplier nor a solution is assumed to exist, and the constant has no `γ`: it is that of
(15.13) in [Beck, Theorem 15.4][Beck] with `γ = 0`. -/
theorem average_le_of_feasible (h : IsProxADMMRun f g A B c ρ P Q x z y)
    (hf : ConvexFun f) (hfp : IsProper f) (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ)
    (hP : P.IsPositive) (hQ : Q.IsPositive) {u : H} {v : G} (huv : A u + B v = c) (N : ℕ) :
    f ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) +
        g ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)) ≤
      f u + g v + (((⟪P (u - x 0), u - x 0⟫_ℝ + ⟪Q (v - z 0), v - z 0⟫_ℝ +
        ρ * ‖B (v - z 0)‖ ^ 2 + ρ⁻¹ * ‖y 0‖ ^ 2) / (2 * (N + 1)) : ℝ) : EReal) := by
  simpa using h.average_add_mul_norm_le hf hfp hg hgp hρ hP hQ huv le_rfl N

/-- **The residual bound at a Kuhn–Tucker point** `(xs, zs, ys)`: for every `γ ≥ 0`,
`(γ - ‖ys‖) ‖A x̄ + B z̄ - c‖ ≤ (‖xs - x 0‖²_P + ‖zs - z 0‖²_Q + ρ ‖B (zs - z 0)‖² +
(γ + ‖y 0‖)² / ρ) / (2 (N + 1))`. It bounds the residual as soon as `γ > ‖ys‖`; for `γ ≥ 2 ‖ys‖`
it gives (15.14) in [Beck, Theorem 15.4][Beck]. -/
theorem sub_mul_norm_average_le (h : IsProxADMMRun f g A B c ρ P Q x z y)
    (hf : ConvexFun f) (hg : ConvexFun g) (hρ : 0 < ρ) (hP : P.IsPositive) (hQ : Q.IsPositive)
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) {γ : ℝ} (hγ : 0 ≤ γ)
    (N : ℕ) :
    (γ - ‖ys‖) * ‖A ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) +
        B ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)) - c‖ ≤
      (⟪P (xs - x 0), xs - x 0⟫_ℝ + ⟪Q (zs - z 0), zs - z 0⟫_ℝ +
        ρ * ‖B (zs - z 0)‖ ^ 2 + ρ⁻¹ * (γ + ‖y 0‖) ^ 2) / (2 * (N + 1)) := by
  have h1 := h.average_add_mul_norm_le hf hxs.isProper hg hzs.isProper hρ hP hQ hcs hγ N
  have h2 := add_le_add_mul_norm_of_kkt hxs hzs hcs
    ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1))
    ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1))
  obtain ⟨s, hs⟩ := hxs.exists_coe
  obtain ⟨t, ht⟩ := hzs.exists_coe
  rw [hs, ht] at h1 h2
  have h3 := h2.trans (add_le_add (le_add_of_add_coe_le h1) le_rfl)
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h3
  linarith

/-- **The `O(1 / N)` rate of the proximal ADMM**, sharper than [Beck, Theorem 15.4][Beck]: if
`(xs, zs, ys)` is a Kuhn–Tucker point of `min f x + g z` subject to `A x + B z = c` and
`γ ≥ 2 ‖ys‖`, then the averages `x̄`, `z̄` of the iterates `1, …, N + 1` satisfy, with
`δ = (‖xs - x 0‖²_P + ‖zs - z 0‖²_Q + ρ ‖B (zs - z 0)‖² + (γ + ‖y 0‖)² / ρ) / (2 (N + 1))`,
`f x̄ + g z̄ ≤ f xs + g zs + δ`, `f xs + g zs ≤ f x̄ + g z̄ + δ` and
`γ ‖A x̄ + B z̄ - c‖ ≤ 2 δ`. Beck states the first and the third bound. The first one holds with
`γ = 0` and without a multiplier (`ConvexAnalysis.IsProxADMMRun.average_le_of_feasible`), and the
third one follows from `ConvexAnalysis.IsProxADMMRun.sub_mul_norm_average_le`. The Kuhn–Tucker
point replaces lower semicontinuity, the qualification condition and the solvability of all
subproblems; `ConvexAnalysis.exists_kkt_of_intrinsicInterior` gives one under Beck's assumptions. -/
theorem average_le_and_le_and_mul_norm_le (h : IsProxADMMRun f g A B c ρ P Q x z y)
    (hf : ConvexFun f) (hg : ConvexFun g) (hρ : 0 < ρ) (hP : P.IsPositive) (hQ : Q.IsPositive)
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) {γ : ℝ}
    (hγ : 2 * ‖ys‖ ≤ γ) (N : ℕ) :
    let xa := (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)
    let za := (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)
    let δ : ℝ := (⟪P (xs - x 0), xs - x 0⟫_ℝ + ⟪Q (zs - z 0), zs - z 0⟫_ℝ +
      ρ * ‖B (zs - z 0)‖ ^ 2 + ρ⁻¹ * (γ + ‖y 0‖) ^ 2) / (2 * (N + 1))
    f xa + g za ≤ f xs + g zs + ((δ : ℝ) : EReal) ∧ f xs + g zs ≤ f xa + g za + ((δ : ℝ) : EReal) ∧
      γ * ‖A xa + B za - c‖ ≤ 2 * δ := by
  intro xa za δ
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
  have h1 := h.sub_mul_norm_average_le hf hg hρ hP hQ hxs hzs hcs hγ0 N
  have h2 : ‖ys‖ * ‖A xa + B za - c‖ ≤ (γ - ‖ys‖) * ‖A xa + B za - c‖ := by
    gcongr
    linarith
  refine ⟨(h.average_le_of_feasible hf hxs.isProper hg hzs.isProper hρ hP hQ hcs N).trans
    (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)),
    (add_le_add_mul_norm_of_kkt hxs hzs hcs xa za).trans
      (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (h2.trans h1))), ?_⟩
  · simp only [δ]
    gcongr
    linarith
  · change (γ - ‖ys‖) * ‖A xa + B za - c‖ ≤ δ at h1
    linarith

/-- **The ergodic rate for `min f x + g (A x - c)` at feasible points**: let `z` be split off by the
constraint `A x - z = c` (`B = -id`), and let `g` be real valued, convex and `ℓ`-Lipschitz. For
every `u`, the average `x̄` of `x 1, …, x (N + 1)` satisfies
`f x̄ + g (A x̄ - c) ≤ f u + g (A u - c) + (‖u - x 0‖²_P + ‖A u - c - z 0‖²_Q +
ρ ‖A u - c - z 0‖² + (ℓ + ‖y 0‖)² / ρ) / (2 (N + 1))`. The bound needs no solution and no
multiplier: the penalty `ℓ ‖A x̄ - z̄ - c‖` pays for the passage from `z̄` to `A x̄ - c`. -/
theorem average_comp_le_of_lipschitz {g : K → ℝ} {Q : K →L[ℝ] K} {z : ℕ → K}
    (h : IsProxADMMRun f (fun w ↦ (g w : EReal)) A (-ContinuousLinearMap.id ℝ K) c ρ P Q x z y)
    (hf : ConvexFun f) (hfp : IsProper f) (hg : ConvexOn ℝ univ g) (hρ : 0 < ρ)
    (hP : P.IsPositive) (hQ : Q.IsPositive) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hgℓ : ∀ v w, g v - g w ≤ ℓ * ‖v - w‖) (u : H) (N : ℕ) :
    f ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) +
        (g (A ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) - c) : EReal) ≤
      f u + (g (A u - c) : EReal) + (((⟪P (u - x 0), u - x 0⟫_ℝ +
        ⟪Q (A u - c - z 0), A u - c - z 0⟫_ℝ + ρ * ‖A u - c - z 0‖ ^ 2 +
          ρ⁻¹ * (ℓ + ‖y 0‖) ^ 2) / (2 * (N + 1)) : ℝ) : EReal) := by
  have h1 := h.average_add_mul_norm_le hf hfp (convexFun_coe_iff.2 hg) (isProper_coe g) hρ hP hQ
    (u := u) (v := A u - c) (by simp) hℓ N
  simp only [neg_apply, norm_neg, ContinuousLinearMap.id_apply] at h1
  refine le_trans ?_ h1
  rw [add_assoc (f _), ← EReal.coe_add]
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
  have h2 := hgℓ (A ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) - c)
    ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1))
  rw [← sub_eq_add_neg, sub_right_comm]
  linarith

end IsProxADMMRun

/-- **The `O(1 / N)` rate of ADMM**, the case `G = 0`, `Q = 0` of [Beck, Theorem 15.4][Beck], for
the iterates of `ConvexAnalysis.admm_exists_tendsto_toWeakSpace` and a Kuhn–Tucker point
`(xs, zs, ys)`: the averages of the iterates `1, …, N + 1` satisfy the bounds of
`ConvexAnalysis.IsProxADMMRun.average_le_and_le_and_mul_norm_le` with
`δ = (ρ ‖B (zs - z 0)‖² + (γ + ‖y 0‖)² / ρ) / (2 (N + 1))`, `γ ≥ 2 ‖ys‖`. The starting point `x 0`
does not enter. -/
theorem admm_average_le_and_le_and_mul_norm_le (hf : ConvexFun f) (hg : ConvexFun g) (hρ : 0 < ρ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c))
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) {γ : ℝ}
    (hγ : 2 * ‖ys‖ ≤ γ) (N : ℕ) :
    let xa := (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)
    let za := (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)
    let δ : ℝ := (ρ * ‖B (zs - z 0)‖ ^ 2 + ρ⁻¹ * (γ + ‖y 0‖) ^ 2) / (2 * (N + 1))
    f xa + g za ≤ f xs + g zs + ((δ : ℝ) : EReal) ∧ f xs + g zs ≤ f xa + g za + ((δ : ℝ) : EReal) ∧
      γ * ‖A xa + B za - c‖ ≤ 2 * δ := by
  have h := (isProxADMMRun_zero_iff.2 ⟨hx, hz, hy⟩).average_le_and_le_and_mul_norm_le hf hg hρ
    ContinuousLinearMap.isPositive_zero ContinuousLinearMap.isPositive_zero hxs hzs hcs hγ N
  simpa only [zero_apply, inner_zero_left, zero_add] using h

end Rates

/-! ### Existence of runs -/

section Existence

/-- **Runs exist** from every starting point if the subproblems are solvable for all data. This is
implied by the assumption (D) of [Beck, Assumption 15.2][Beck], which adds an arbitrary linear term;
here only those occur that come from `w` and `a`. Conditions to check are in
`ConvexAnalysis.ConvexFun.existsUnique_isMinOn_add_norm_sq_add_inner`. -/
theorem exists_isProxADMMRun
    (hf : ∀ w a, ∃ p, IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u + w‖ ^ 2 +
      ⟪P (u - a), u - a⟫_ℝ / 2 : ℝ) : EReal)) univ p)
    (hg : ∀ w a, ∃ p, IsMinOn (fun v ↦ g v + ((ρ / 2 * ‖B v + w‖ ^ 2 +
      ⟪Q (v - a), v - a⟫_ℝ / 2 : ℝ) : EReal)) univ p) (c : K) (x₀ : H) (z₀ : G) (y₀ : K) :
    ∃ x z y, x 0 = x₀ ∧ z 0 = z₀ ∧ y 0 = y₀ ∧ IsProxADMMRun f g A B c ρ P Q x z y := by
  choose S hS using hf
  choose T hT using hg
  let X : H × G × K → H := fun s ↦ S (B s.2.1 - c + ρ⁻¹ • s.2.2) s.1
  let Z : H × G × K → G := fun s ↦ T (A (X s) - c + ρ⁻¹ • s.2.2) s.2.1
  let F : H × G × K → H × G × K := fun s ↦ (X s, Z s, s.2.2 + ρ • (A (X s) + B (Z s) - c))
  let σ : ℕ → H × G × K := fun k ↦ F^[k] (x₀, z₀, y₀)
  have hσ : ∀ k, σ (k + 1) = F (σ k) := fun k ↦ Function.iterate_succ_apply' F k _
  refine ⟨fun k ↦ (σ k).1, fun k ↦ (σ k).2.1, fun k ↦ (σ k).2.2, rfl, rfl, rfl, fun k ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_⟩
  · have e : ∀ u, A u + B (σ k).2.1 - c + ρ⁻¹ • (σ k).2.2 =
        A u + (B (σ k).2.1 - c + ρ⁻¹ • (σ k).2.2) := fun u ↦ by abel
    simp only [hσ, e]
    exact hS _ _
  · have e : ∀ v, A (F (σ k)).1 + B v - c + ρ⁻¹ • (σ k).2.2 =
        B v + (A (F (σ k)).1 - c + ρ⁻¹ • (σ k).2.2) := fun v ↦ by abel
    simp only [hσ, e]
    exact hT _ _
  · simp only [hσ]
    rfl

variable [CompleteSpace H] [CompleteSpace G] [CompleteSpace K]

/-- **The subproblems are uniquely solvable** if the quadratic part is coercive: for a proper lower
semicontinuous convex `f`, a symmetric `P` and `m > 0` with `m ‖u‖² ≤ ρ ‖A u‖² + ⟪P u, u⟫`, the
function `f + (ρ / 2) ‖A · + w‖² + ⟪P (· - a), · - a⟫ / 2` has exactly one minimizer, for all `w`
and `a`. In finite dimension `m` exists if `A` and `P` have no common zero
(`ConvexAnalysis.exists_pos_mul_norm_sq_le_of_forall_eq_zero`), for example if `A` is injective or
`P` is positive definite. -/
theorem ConvexFun.existsUnique_isMinOn_add_norm_sq_add_inner (hf : ConvexFun f) (hfp : IsProper f)
    (hflsc : LowerSemicontinuous f) (hP : (P : H →ₗ[ℝ] H).IsSymmetric) {m : ℝ} (hm : 0 < m)
    (hAP : ∀ u, m * ‖u‖ ^ 2 ≤ ρ * ‖A u‖ ^ 2 + ⟪P u, u⟫_ℝ) (w : K) (a : H) :
    ∃! p, IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u + w‖ ^ 2 +
      ⟪P (u - a), u - a⟫_ℝ / 2 : ℝ) : EReal)) univ p := by
  have hgrad := hasGradientAt_norm_sq_add_inner hP A ρ w a
  have hs : StrongConvexOn univ m fun u ↦ ρ / 2 * ‖A u + w‖ ^ 2 + ⟪P (u - a), u - a⟫_ℝ / 2 := by
    refine strongConvexOn_of_mul_norm_sub_sq_le_inner convex_univ
      (fun p _ ↦ HasGradientAt.hasGradientWithinAt (hgrad p))
      fun p _ q _ ↦ (hAP (p - q)).trans_eq ?_
    have e1 : ρ • (A†) (A p + w) + P (p - a) - (ρ • (A†) (A q + w) + P (q - a)) =
        ρ • (A†) (A (p - q)) + P (p - q) := by
      simp only [map_add, map_sub]
      module
    rw [e1]
    simp only [inner_add_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, real_inner_comm (p - q) (P (p - q))]
  have hcont : Continuous fun u ↦ ρ / 2 * ‖A u + w‖ ^ 2 + ⟪P (u - a), u - a⟫_ℝ / 2 :=
    continuous_iff_continuousAt.2 fun p ↦ (hgrad p).hasFDerivAt.continuousAt
  have h := ((strongConvexFun_coe_iff.2 hs).add_convexFun hf (fun _ ↦ EReal.bot_lt_coe _)
    hfp.bot_lt).existsUnique_isMinOn hm ?_ ⟨fun u ↦ EReal.bot_lt_add_iff.2
      ⟨EReal.bot_lt_coe _, hfp.bot_lt u⟩, ?_⟩
  · simpa only [add_comm (f _)] using h
  · exact LowerSemicontinuous.add_ereal (Continuous.lowerSemicontinuous_coe hcont) hflsc
  · obtain ⟨u, hu⟩ := hfp.nonempty_effectiveDomain
    exact ⟨u, EReal.add_lt_top (EReal.coe_ne_top _) hu.ne⟩

omit [CompleteSpace H] in
/-- A positive semidefinite operator vanishes where its quadratic form does. -/
theorem apply_eq_zero_of_inner_eq_zero (hP : P.IsPositive) {u : H} (h : ⟪P u, u⟫_ℝ = 0) :
    P u = 0 := by
  have h1 := hP.inner_nonneg_left (P u)
  set b := ⟪P (P u), P u⟫_ℝ
  have h2 := hP.inner_nonneg_left (u - (‖P u‖ ^ 2 / (b + 1)) • P u)
  have hs : ⟪P (P u), u⟫_ℝ = ‖P u‖ ^ 2 :=
    (hP.isSymmetric (P u) u).trans (real_inner_self_eq_norm_sq _)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, h, hs, real_inner_self_eq_norm_sq] at h2
  have hb : 0 < b + 1 := by linarith
  have e : 0 - ‖P u‖ ^ 2 / (b + 1) * ‖P u‖ ^ 2 - (‖P u‖ ^ 2 / (b + 1) * ‖P u‖ ^ 2 -
      ‖P u‖ ^ 2 / (b + 1) * (‖P u‖ ^ 2 / (b + 1) * b)) =
      -((‖P u‖ ^ 2) ^ 2 * (b + 2) / (b + 1) ^ 2) := by
    field_simp
    ring
  change 0 ≤ 0 - ‖P u‖ ^ 2 / (b + 1) * ‖P u‖ ^ 2 - (‖P u‖ ^ 2 / (b + 1) * ‖P u‖ ^ 2 -
    ‖P u‖ ^ 2 / (b + 1) * (‖P u‖ ^ 2 / (b + 1) * b)) at h2
  rw [e] at h2
  by_contra h0
  have : 0 < ‖P u‖ := norm_pos_iff.2 h0
  have : 0 < (‖P u‖ ^ 2) ^ 2 * (b + 2) / (b + 1) ^ 2 := by positivity
  linarith

omit [CompleteSpace H] [CompleteSpace K] in
/-- In finite dimension, `ρ ‖A u‖² + ⟪P u, u⟫` with `ρ > 0` and a positive semidefinite `P` is
coercive if `A` and `P` have no common zero except `0`. -/
theorem exists_pos_mul_norm_sq_le_of_forall_eq_zero [ProperSpace H] (hρ : 0 < ρ)
    (hP : P.IsPositive) (h0 : ∀ u, A u = 0 → P u = 0 → u = 0) :
    ∃ m > 0, ∀ u, m * ‖u‖ ^ 2 ≤ ρ * ‖A u‖ ^ 2 + ⟪P u, u⟫_ℝ := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact ⟨1, one_pos, fun u ↦ by simp [Subsingleton.elim u 0]⟩
  have hc : Continuous fun u ↦ ρ * ‖A u‖ ^ 2 + ⟪P u, u⟫_ℝ :=
    (continuous_const.mul (A.continuous.norm.pow 2)).add (P.continuous.inner continuous_id)
  obtain ⟨p, hp, hmin⟩ := (isCompact_sphere (0 : H) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hc.continuousOn
  have hp1 : ‖p‖ = 1 := by simpa using hp
  have q1 : 0 ≤ ρ * ‖A p‖ ^ 2 := by positivity
  have q2 := hP.inner_nonneg_left p
  refine ⟨ρ * ‖A p‖ ^ 2 + ⟪P p, p⟫_ℝ, lt_of_le_of_ne (by positivity) fun h ↦ ?_, fun u ↦ ?_⟩
  · have h1 : ρ * ‖A p‖ ^ 2 = 0 := by linarith
    have h2 : A p = 0 := by simpa [hρ.ne'] using h1
    simp [h0 p h2 (apply_eq_zero_of_inner_eq_zero hP (by linarith))] at hp1
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    have h1 := hmin (show ‖u‖⁻¹ • u ∈ Metric.sphere (0 : H) 1 by simp [norm_smul, hu'])
    simp only [mem_ofPred_eq, map_smul, norm_smul, norm_inv, norm_norm, real_inner_smul_left,
      real_inner_smul_right, mul_pow] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u‖)
    refine h2.trans_eq ?_
    field_simp

/-- **Runs of the proximal ADMM exist** from every starting point for proper lower semicontinuous
convex `f`, `g` if both quadratic parts are coercive:
`m ‖u‖² ≤ ρ ‖A u‖² + ⟪P u, u⟫` and `m' ‖v‖² ≤ ρ ‖B v‖² + ⟪Q v, v⟫` with `m, m' > 0`. -/
theorem exists_isProxADMMRun_of_mul_norm_sq_le (hf : ConvexFun f) (hfp : IsProper f)
    (hflsc : LowerSemicontinuous f) (hg : ConvexFun g) (hgp : IsProper g)
    (hglsc : LowerSemicontinuous g) (hP : (P : H →ₗ[ℝ] H).IsSymmetric)
    (hQ : (Q : G →ₗ[ℝ] G).IsSymmetric) {m m' : ℝ} (hm : 0 < m)
    (hAP : ∀ u, m * ‖u‖ ^ 2 ≤ ρ * ‖A u‖ ^ 2 + ⟪P u, u⟫_ℝ) (hm' : 0 < m')
    (hBQ : ∀ v, m' * ‖v‖ ^ 2 ≤ ρ * ‖B v‖ ^ 2 + ⟪Q v, v⟫_ℝ) (c : K) (x₀ : H) (z₀ : G) (y₀ : K) :
    ∃ x z y, x 0 = x₀ ∧ z 0 = z₀ ∧ y 0 = y₀ ∧ IsProxADMMRun f g A B c ρ P Q x z y :=
  exists_isProxADMMRun
    (fun w a ↦ (hf.existsUnique_isMinOn_add_norm_sq_add_inner hfp hflsc hP hm hAP w a).exists)
    (fun w a ↦ (hg.existsUnique_isMinOn_add_norm_sq_add_inner hgp hglsc hQ hm' hBQ w a).exists)
    c x₀ z₀ y₀

end Existence

/-! ### The linearized method -/

section Linearized

variable [CompleteSpace H] [CompleteSpace G] [CompleteSpace K] {α β : ℝ}

/-- The proximal operator `α id - ρ A† A` of the **linearized ADMM** (AD-LPMM,
[Beck, Section 15.2.1][Beck]). It cancels the quadratic part of `(ρ / 2) ‖A · + w‖²`, so that the
subproblem becomes a proximal step
(`ConvexAnalysis.isMinOn_add_linearizedProx_iff_isProxAt`). -/
noncomputable def linearizedProx (A : H →L[ℝ] K) (ρ α : ℝ) : H →L[ℝ] H :=
  α • ContinuousLinearMap.id ℝ H - ρ • ((A†) ∘L A)

/-- `⟪(α id - ρ A† A) u, u⟫ = α ‖u‖² - ρ ‖A u‖²`. -/
theorem inner_linearizedProx_self (A : H →L[ℝ] K) (ρ α : ℝ) (u : H) :
    ⟪linearizedProx A ρ α u, u⟫_ℝ = α * ‖u‖ ^ 2 - ρ * ‖A u‖ ^ 2 := by
  simp [linearizedProx, inner_sub_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- `α id - ρ A† A` is symmetric. -/
theorem isSymmetric_linearizedProx (A : H →L[ℝ] K) (ρ α : ℝ) :
    (linearizedProx A ρ α : H →ₗ[ℝ] H).IsSymmetric := fun u v ↦ by
  simp [linearizedProx, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]

/-- `α id - ρ A† A` is positive semidefinite for `ρ ≥ 0` and `α ≥ ρ ‖A‖²`; for a matrix, `‖A‖²` is
the largest eigenvalue of `Aᵀ A`. -/
theorem isPositive_linearizedProx (hρ : 0 ≤ ρ) (hα : ρ * ‖A‖ ^ 2 ≤ α) :
    (linearizedProx A ρ α).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).2 ⟨isSymmetric_linearizedProx A ρ α, fun u ↦ ?_⟩
  rw [inner_linearizedProx_self]
  have h1 : ‖A u‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]
    gcongr
    exact A.le_opNorm u
  nlinarith [mul_le_mul_of_nonneg_left h1 hρ, mul_le_mul_of_nonneg_right hα (sq_nonneg ‖u‖)]

/-- For `B = -id` the choice `β = ρ` gives the proximal operator `0`: the `z`-step of ADMM for
`min f x + g (A x - c)` is a proximal step without any proximal term. -/
theorem linearizedProx_neg_id (ρ : ℝ) : linearizedProx (-ContinuousLinearMap.id ℝ K) ρ ρ = 0 := by
  ext v
  simp [linearizedProx]

/-- For `A = id` the choice `α = ρ` gives the proximal operator `0`. -/
theorem linearizedProx_id (ρ : ℝ) : linearizedProx (ContinuousLinearMap.id ℝ K) ρ ρ = 0 := by
  ext v
  simp [linearizedProx]

/-- Completing the square in the subproblem of the linearized ADMM. -/
private theorem linearized_square (hα : α ≠ 0) (w : K) (a u : H) :
    ρ / 2 * ‖A u + w‖ ^ 2 + ⟪linearizedProx A ρ α (u - a), u - a⟫_ℝ / 2 =
      ‖u - (a - (ρ / α) • (A†) (A a + w))‖ ^ 2 / (2 * α⁻¹) +
        (ρ / 2 * ‖A a + w‖ ^ 2 - ρ ^ 2 / (2 * α) * ‖(A†) (A a + w)‖ ^ 2) := by
  have e1 : A u + w = (A a + w) + A (u - a) := by
    rw [map_sub]
    abel
  have e2 : u - (a - (ρ / α) • (A†) (A a + w)) = (u - a) + (ρ / α) • (A†) (A a + w) := by abel
  rw [e1, e2, inner_linearizedProx_self, norm_add_sq_real (A a + w), norm_add_sq_real (u - a),
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm (A (u - a))]
  field_simp
  ring

/-- **The subproblem of the linearized ADMM is a proximal step** ([Beck, (15.11)][Beck] in terms of
proximal points): for `α > 0`, `p` minimizes
`f + (ρ / 2) ‖A · + w‖² + ⟪(α id - ρ A† A) (· - a), · - a⟫ / 2` iff `p` is a proximal point of
`α⁻¹ f` at `a - (ρ / α) A† (A a + w)`. This holds for every `f` and every `ρ`. -/
theorem isMinOn_add_linearizedProx_iff_isProxAt (hα : 0 < α) {w : K} {a p : H} :
    IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u + w‖ ^ 2 +
      ⟪linearizedProx A ρ α (u - a), u - a⟫_ℝ / 2 : ℝ) : EReal)) univ p ↔
    IsProxAt (fun u ↦ ((α⁻¹ : ℝ) : EReal) * f u) p (a - (ρ / α) • (A†) (A a + w)) := by
  rw [isProxAt_const_mul_iff_forall (inv_pos.2 hα), isMinOn_iff]
  simp only [linearized_square hα.ne', mem_univ, forall_const, EReal.coe_add, ← add_assoc]
  refine forall_congr' fun u ↦ ?_
  exact (addOrderIso _).le_iff_le (x := f p + _) (y := f u + _)

/-- For `B = -id` and without a proximal term **the `z`-step of ADMM is a proximal step**: for
`ρ > 0`, `p` minimizes `g + (ρ / 2) ‖-· + w‖²` iff `p` is a proximal point of `ρ⁻¹ g` at `w`. -/
theorem isMinOn_add_norm_sq_neg_id_iff_isProxAt {g : K → EReal} (hρ : 0 < ρ) {w p : K} :
    IsMinOn (fun v ↦ g v + ((ρ / 2 * ‖-v + w‖ ^ 2 : ℝ) : EReal)) univ p ↔
      IsProxAt (fun v ↦ ((ρ⁻¹ : ℝ) : EReal) * g v) p w := by
  have h := isMinOn_add_linearizedProx_iff_isProxAt (f := g)
    (A := -ContinuousLinearMap.id ℝ K) (ρ := ρ) hρ (w := w) (a := p) (p := p)
  simpa [linearizedProx_neg_id, div_self hρ.ne'] using h

omit [CompleteSpace H] in
/-- **The proximal ADMM for `min f x + g (A x - c)`** (`B = -id`, `Q = 0`): for a proper lower
semicontinuous convex `g` and `ρ > 0` the `z`-step is
`z (k + 1) = prox_{g / ρ} (A x (k + 1) - c + y k / ρ)`. For `P = 0` this is ADMM. -/
theorem isProxADMMRun_neg_id_iff {g : K → EReal} {z : ℕ → K} (hg : ConvexFun g) (hgp : IsProper g)
    (hglsc : LowerSemicontinuous g) (hρ : 0 < ρ) :
    IsProxADMMRun f g A (-ContinuousLinearMap.id ℝ K) c ρ P 0 x z y ↔
      (∀ k, IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u - z k - c + ρ⁻¹ • y k‖ ^ 2 +
        ⟪P (u - x k), u - x k⟫_ℝ / 2 : ℝ) : EReal)) univ (x (k + 1))) ∧
      (∀ k, z (k + 1) = prox (fun v ↦ ((ρ⁻¹ : ℝ) : EReal) * g v)
        (A (x (k + 1)) - c + ρ⁻¹ • y k)) ∧
      ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) - z (k + 1) - c) := by
  have hg' := hg.const_mul (inv_pos.2 hρ).le
  have hgl := lowerSemicontinuous_const_mul hglsc (inv_pos.2 hρ).le
  have hp : ∀ p a, IsProxAt (fun v ↦ ((ρ⁻¹ : ℝ) : EReal) * g v) p a ↔
      p = prox (fun v ↦ ((ρ⁻¹ : ℝ) : EReal) * g v) a := fun p a ↦
    ⟨fun h ↦ h.eq hg' (hgp.const_mul (inv_pos.2 hρ)) (hg'.isProxAt_prox hgl a),
      fun h ↦ h ▸ hg'.isProxAt_prox hgl a⟩
  have e : ∀ k v, A (x (k + 1)) + (-ContinuousLinearMap.id ℝ K) v - c + ρ⁻¹ • y k =
      -v + (A (x (k + 1)) - c + ρ⁻¹ • y k) := fun k v ↦ by
    simp only [neg_apply, ContinuousLinearMap.id_apply]
    abel
  have e' : ∀ u v, A u + (-ContinuousLinearMap.id ℝ K) v = A u - v := fun u v ↦ by
    simp [sub_eq_add_neg]
  have hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + (-ContinuousLinearMap.id ℝ K) v - c + ρ⁻¹ • y k‖ ^ 2 +
        ⟪(0 : K →L[ℝ] K) (v - z k), v - z k⟫_ℝ / 2 : ℝ) : EReal)) univ (z (k + 1)) ↔
      z (k + 1) = prox (fun v ↦ ((ρ⁻¹ : ℝ) : EReal) * g v) (A (x (k + 1)) - c + ρ⁻¹ • y k) :=
    fun k ↦ by
      rw [← hp, ← isMinOn_add_norm_sq_neg_id_iff_isProxAt hρ]
      simp only [e, zero_apply, inner_zero_left, zero_div, add_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only [e'] at h1 h3
    exact ⟨h1, fun k ↦ (hz k).1 (h2 k), h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, fun k ↦ (hz k).2 (h2 k), ?_⟩ <;> simpa only [e']

/-- **The linearized ADMM** (AD-LPMM, [Beck, Section 15.2.1][Beck]) for proper lower semicontinuous
convex `f`, `g` and `α, β > 0` is the proximal ADMM with `P = α id - ρ A† A` and
`Q = β id - ρ B† B`, and its steps are explicit up to the proximal operators:
`x (k + 1) = prox_{f / α} (x k - (ρ / α) A† (A x k + B z k - c + y k / ρ))`,
`z (k + 1) = prox_{g / β} (z k - (ρ / β) B† (A x (k + 1) + B z k - c + y k / ρ))`,
`y (k + 1) = y k + ρ (A x (k + 1) + B z (k + 1) - c)`. The rates need
`ρ > 0`, `α ≥ ρ ‖A‖²` and `β ≥ ρ ‖B‖²`. The equivalence holds for every `ρ ≠ 0`, and for `ρ = 0`
with Lean's `0⁻¹ = 0` on both sides. -/
theorem isProxADMMRun_linearizedProx_iff (hf : ConvexFun f) (hfp : IsProper f)
    (hflsc : LowerSemicontinuous f) (hg : ConvexFun g) (hgp : IsProper g)
    (hglsc : LowerSemicontinuous g) (hα : 0 < α) (hβ : 0 < β) :
    IsProxADMMRun f g A B c ρ (linearizedProx A ρ α) (linearizedProx B ρ β) x z y ↔
      (∀ k, x (k + 1) = prox (fun u ↦ ((α⁻¹ : ℝ) : EReal) * f u)
        (x k - (ρ / α) • (A†) (A (x k) + B (z k) - c + ρ⁻¹ • y k))) ∧
      (∀ k, z (k + 1) = prox (fun v ↦ ((β⁻¹ : ℝ) : EReal) * g v)
        (z k - (ρ / β) • (B†) (A (x (k + 1)) + B (z k) - c + ρ⁻¹ • y k))) ∧
      ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) := by
  have e1 : ∀ k u, A u + B (z k) - c + ρ⁻¹ • y k = A u + (B (z k) - c + ρ⁻¹ • y k) :=
    fun k u ↦ by abel
  have e2 : ∀ k v, A (x (k + 1)) + B v - c + ρ⁻¹ • y k =
      B v + (A (x (k + 1)) - c + ρ⁻¹ • y k) := fun k v ↦ by abel
  have hf' := hf.const_mul (inv_pos.2 hα).le
  have hg' := hg.const_mul (inv_pos.2 hβ).le
  have hfl := lowerSemicontinuous_const_mul hflsc (inv_pos.2 hα).le
  have hgl := lowerSemicontinuous_const_mul hglsc (inv_pos.2 hβ).le
  have p1 : ∀ p a, IsProxAt (fun u ↦ ((α⁻¹ : ℝ) : EReal) * f u) p a ↔
      p = prox (fun u ↦ ((α⁻¹ : ℝ) : EReal) * f u) a := fun p a ↦
    ⟨fun h ↦ h.eq hf' (hfp.const_mul (inv_pos.2 hα)) (hf'.isProxAt_prox hfl a),
      fun h ↦ h ▸ hf'.isProxAt_prox hfl a⟩
  have p2 : ∀ p a, IsProxAt (fun v ↦ ((β⁻¹ : ℝ) : EReal) * g v) p a ↔
      p = prox (fun v ↦ ((β⁻¹ : ℝ) : EReal) * g v) a := fun p a ↦
    ⟨fun h ↦ h.eq hg' (hgp.const_mul (inv_pos.2 hβ)) (hg'.isProxAt_prox hgl a),
      fun h ↦ h ▸ hg'.isProxAt_prox hgl a⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, h3⟩
    · have h := h1 k
      simp only [e1] at h
      rw [e1, ← p1]
      exact (isMinOn_add_linearizedProx_iff_isProxAt hα).1 h
    · have h := h2 k
      simp only [e2] at h
      rw [e2, ← p2]
      exact (isMinOn_add_linearizedProx_iff_isProxAt hβ).1 h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, h3⟩
    · have h := h1 k
      rw [e1, ← p1] at h
      simp only [e1]
      exact (isMinOn_add_linearizedProx_iff_isProxAt hα).2 h
    · have h := h2 k
      rw [e2, ← p2] at h
      simp only [e2]
      exact (isMinOn_add_linearizedProx_iff_isProxAt hβ).2 h

/-- **Runs of the linearized ADMM exist** from every starting point, for proper lower semicontinuous
convex `f`, `g` and `α, β > 0`, without any condition on `A`, `B` and `ρ`. -/
theorem exists_isProxADMMRun_linearizedProx (hf : ConvexFun f) (hfp : IsProper f)
    (hflsc : LowerSemicontinuous f) (hg : ConvexFun g) (hgp : IsProper g)
    (hglsc : LowerSemicontinuous g) (A : H →L[ℝ] K) (B : G →L[ℝ] K) (ρ : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (c : K) (x₀ : H) (z₀ : G) (y₀ : K) :
    ∃ x z y, x 0 = x₀ ∧ z 0 = z₀ ∧ y 0 = y₀ ∧
      IsProxADMMRun f g A B c ρ (linearizedProx A ρ α) (linearizedProx B ρ β) x z y :=
  exists_isProxADMMRun_of_mul_norm_sq_le hf hfp hflsc hg hgp hglsc
    (isSymmetric_linearizedProx A ρ α) (isSymmetric_linearizedProx B ρ β) hα
    (fun u ↦ by rw [inner_linearizedProx_self]; linarith) hβ
    (fun v ↦ by rw [inner_linearizedProx_self]; linarith) c x₀ z₀ y₀

/-- **The `O(1 / N)` rate of the linearized ADMM**, a special case of [Beck, Theorem 15.4][Beck]:
for `α ≥ ρ ‖A‖²` and `β ≥ ρ ‖B‖²`, a Kuhn–Tucker point `(xs, zs, ys)` and `γ ≥ 2 ‖ys‖`, the bounds
of `ConvexAnalysis.IsProxADMMRun.average_le_and_le_and_mul_norm_le` hold with the explicit constant
`δ = (α ‖xs - x 0‖² - ρ ‖A (xs - x 0)‖² + β ‖zs - z 0‖² + (γ + ‖y 0‖)² / ρ) / (2 (N + 1))`. The
theorem `ConvexAnalysis.isProxADMMRun_linearizedProx_iff` gives the steps of the run. -/
theorem IsProxADMMRun.average_le_and_le_and_mul_norm_le_of_linearizedProx
    (h : IsProxADMMRun f g A B c ρ (linearizedProx A ρ α) (linearizedProx B ρ β) x z y)
    (hf : ConvexFun f) (hg : ConvexFun g) (hρ : 0 < ρ) (hα : ρ * ‖A‖ ^ 2 ≤ α)
    (hβ : ρ * ‖B‖ ^ 2 ≤ β) {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) {γ : ℝ}
    (hγ : 2 * ‖ys‖ ≤ γ) (N : ℕ) :
    let xa := (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)
    let za := (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)
    let δ : ℝ := (α * ‖xs - x 0‖ ^ 2 - ρ * ‖A (xs - x 0)‖ ^ 2 + β * ‖zs - z 0‖ ^ 2 +
      ρ⁻¹ * (γ + ‖y 0‖) ^ 2) / (2 * (N + 1))
    f xa + g za ≤ f xs + g zs + ((δ : ℝ) : EReal) ∧ f xs + g zs ≤ f xa + g za + ((δ : ℝ) : EReal) ∧
      γ * ‖A xa + B za - c‖ ≤ 2 * δ := by
  have h1 := h.average_le_and_le_and_mul_norm_le hf hg hρ (isPositive_linearizedProx hρ.le hα)
    (isPositive_linearizedProx hρ.le hβ) hxs hzs hcs hγ N
  have e : α * ‖xs - x 0‖ ^ 2 - ρ * ‖A (xs - x 0)‖ ^ 2 +
      (β * ‖zs - z 0‖ ^ 2 - ρ * ‖B (zs - z 0)‖ ^ 2) + ρ * ‖B (zs - z 0)‖ ^ 2 =
      α * ‖xs - x 0‖ ^ 2 - ρ * ‖A (xs - x 0)‖ ^ 2 + β * ‖zs - z 0‖ ^ 2 := by ring
  simpa only [inner_linearizedProx_self, e] using h1

end Linearized

/-! ### Linear equality constraints -/

section EqualityConstraint

variable [CompleteSpace H] [CompleteSpace K] {b : K}

omit [CompleteSpace H] [CompleteSpace K] in
/-- For `min f x` subject to `A x = b` the proximal ADMM needs no second block: with `g = 0` and
`B = 0` it is the method `x (k + 1) ∈ argmin f + (ρ / 2) ‖A · - b + y k / ρ‖² +
⟪P (· - x k), · - x k⟫ / 2`, `y (k + 1) = y k + ρ (A x (k + 1) - b)`, the augmented Lagrangian
method with a proximal term. -/
theorem isProxADMMRun_zero_right_iff : IsProxADMMRun f (fun _ : K ↦ 0) A 0 b ρ P 0 x 0 y ↔
    (∀ k, IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u - b + ρ⁻¹ • y k‖ ^ 2 +
      ⟪P (u - x k), u - x k⟫_ℝ / 2 : ℝ) : EReal)) univ (x (k + 1))) ∧
    ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) - b) := by
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨by simpa using h1, by simpa using h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨by simpa using h1, fun k ↦ isMinOn_iff.2 fun v _ ↦ by simp, by simpa using h3⟩

/-- **The ergodic rate for `min f x` subject to `A x = b`**, a special case of
[Beck, Theorem 15.4][Beck]: for a multiplier `ys` of a solution `xs`, that is `-A† ys ∈ ∂f xs`,
`A xs = b`, and `γ ≥ 2 ‖ys‖`, the average `x̄` of `x 1, …, x (N + 1)` satisfies
`f x̄ ≤ f xs + δ`, `f xs ≤ f x̄ + δ` and `γ ‖A x̄ - b‖ ≤ 2 δ` with
`δ = (‖xs - x 0‖²_P + (γ + ‖y 0‖)² / ρ) / (2 (N + 1))`. -/
theorem average_le_and_le_and_mul_norm_le_of_eq (hf : ConvexFun f) (hρ : 0 < ρ)
    (hP : P.IsPositive)
    (hx : ∀ k, IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u - b + ρ⁻¹ • y k‖ ^ 2 +
      ⟪P (u - x k), u - x k⟫_ℝ / 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) - b)) {xs : H} {ys : K}
    (hxs : HasSubgradientAt f (-((A†) ys)) xs) (hcs : A xs = b) {γ : ℝ} (hγ : 2 * ‖ys‖ ≤ γ)
    (N : ℕ) :
    let xa := (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)
    let δ : ℝ := (⟪P (xs - x 0), xs - x 0⟫_ℝ + ρ⁻¹ * (γ + ‖y 0‖) ^ 2) / (2 * (N + 1))
    f xa ≤ f xs + ((δ : ℝ) : EReal) ∧ f xs ≤ f xa + ((δ : ℝ) : EReal) ∧
      γ * ‖A xa - b‖ ≤ 2 * δ := by
  have h0 : HasSubgradientAt (fun _ : K ↦ (0 : EReal)) (-(((0 : K →L[ℝ] K)†) ys)) 0 := by
    have h := hasSubgradientAt_coe_iff (f := fun _ : K ↦ (0 : ℝ)) (x := 0)
      (u := -(((0 : K →L[ℝ] K)†) ys))
    exact h.2 fun v ↦ by simp
  have h := (isProxADMMRun_zero_right_iff.2 ⟨hx, hy⟩).average_le_and_le_and_mul_norm_le hf
    (convexFun_coe_iff.2 (convexOn_const (0 : ℝ) convex_univ)) hρ hP
    ContinuousLinearMap.isPositive_zero hxs h0 (by simpa using hcs) hγ N
  simpa using h

end EqualityConstraint

/-! ### Kuhn–Tucker points -/

section KuhnTucker

variable [CompleteSpace H] [CompleteSpace G] [CompleteSpace K]

/-- **Existence of a Lagrange multiplier**, more general than [Beck, Theorem 15.3][Beck] (the
Attouch–Brézis form in Hilbert spaces): if `(xs, zs)` minimizes `f x + g z` subject to
`A x + B z = c`, `f` and `g` are proper, convex and lower semicontinuous, and
`0 ∈ sri ({c} - (A (dom f) + B (dom g)))`, then there is a `ys` for which `(xs, zs, ys)` is a
Kuhn–Tucker point; by `ConvexAnalysis.isMaxOn_admmDual_of_kkt` it solves the dual problem with zero
duality gap. -/
theorem exists_kkt_of_zero_mem_strongRelativeInterior (hf : ConvexFun f) (hfp : IsProper f)
    (hflsc : LowerSemicontinuous f) (hg : ConvexFun g) (hgp : IsProper g)
    (hglsc : LowerSemicontinuous g)
    (hq : (0 : K) ∈ strongRelativeInterior
      ({c} - (A '' effectiveDomain f + B '' effectiveDomain g)))
    {xs : H} {zs : G} (hcs : A xs + B zs = c)
    (hmin : IsMinOn (fun p : H × G ↦ f p.1 + g p.2) {p | A p.1 + B p.2 = c} (xs, zs)) :
    ∃ ys : K, HasSubgradientAt f (-((A†) ys)) xs ∧ HasSubgradientAt g (-((B†) ys)) zs := by
  let F : WithLp 2 (H × G) → EReal := fun p ↦ f p.fst + g p.snd
  let M : WithLp 2 (H × G) →L[ℝ] K := A ∘L WithLp.fstL 2 ℝ H G + B ∘L WithLp.sndL 2 ℝ H G
  have hM : ∀ p, M p = A p.fst + B p.snd := fun _ ↦ rfl
  have hF : ConvexFun F := (hf.comp_linearMap (WithLp.fstL 2 ℝ H G).toLinearMap).add
    (hg.comp_linearMap (WithLp.sndL 2 ℝ H G).toLinearMap) fun p ↦ hfp.bot_lt _
  have hFlsc : LowerSemicontinuous F := LowerSemicontinuous.add_ereal
    (hflsc.comp (WithLp.fstL 2 ℝ H G).continuous) (hglsc.comp (WithLp.sndL 2 ℝ H G).continuous)
  have hFbot : ∀ p, ⊥ < F p := fun p ↦ EReal.bot_lt_add_iff.2 ⟨hfp.bot_lt _, hgp.bot_lt _⟩
  have hdom : M '' effectiveDomain F = A '' effectiveDomain f + B '' effectiveDomain g := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : f p.fst + g p.snd < ⊤ := hp
      refine ⟨A p.fst, ⟨p.fst, show f p.fst < ⊤ from ?_, rfl⟩, B p.snd,
        ⟨p.snd, show g p.snd < ⊤ from ?_, rfl⟩, rfl⟩
      · refine Ne.lt_top fun h0 ↦ hp'.ne ?_
        rw [h0, EReal.top_add_of_ne_bot (hgp.ne_bot _)]
      · refine Ne.lt_top fun h0 ↦ hp'.ne ?_
        rw [h0, EReal.add_top_of_ne_bot (hfp.ne_bot _)]
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 (u, v), EReal.add_lt_top hu.ne hv.ne, rfl⟩
  have hcp : M (WithLp.toLp 2 (xs, zs)) = c := hcs
  have hmin' : IsMinOn (F + convexIndicator {c} ∘ M) univ (WithLp.toLp 2 (xs, zs)) := by
    intro p _
    show F _ + convexIndicator {c} (M _) ≤ F p + convexIndicator {c} (M p)
    rw [hcp, convexIndicator_of_mem (Set.mem_singleton_self c), add_zero]
    by_cases hp : M p = c
    · rw [hp, convexIndicator_of_mem (Set.mem_singleton_self c), add_zero]
      exact hmin (show (p.fst, p.snd) ∈ {p : H × G | A p.1 + B p.2 = c} from hp)
    · rw [convexIndicator_of_notMem (by simpa using hp),
        EReal.add_top_of_ne_bot (hFbot p).ne']
      exact le_top
  obtain ⟨w, -, hw⟩ := (isMinOn_add_comp_iff_of_zero_mem_strongRelativeInterior hF
    (convexFun_convexIndicator_iff.2 (convex_singleton c)) hFlsc
    (lowerSemicontinuous_convexIndicator_iff.2 isClosed_singleton) M
    (by rwa [effectiveDomain_convexIndicator, hdom])
    (by rw [hcp, convexIndicator_of_mem (Set.mem_singleton_self c), add_zero]; exact hFbot _)).1
      hmin'
  have hw' : HasSubgradientAt F (-((M†) w)) (WithLp.toLp 2 (xs, zs)) := hw
  obtain ⟨r, hr⟩ := hw'.exists_coe
  have hr' : f xs + g zs = r := hr
  refine ⟨w, hasSubgradientAt_and_hasSubgradientAt_of_le_lagrangian hfp hgp (fun h0 ↦ ?_)
    (fun h0 ↦ ?_) hcs fun u v ↦ ?_⟩
  · rw [h0, EReal.top_add_of_ne_bot (hgp.ne_bot _)] at hr'
    exact EReal.coe_ne_top _ hr'.symm
  · rw [h0, EReal.add_top_of_ne_bot (hfp.ne_bot _)] at hr'
    exact EReal.coe_ne_top _ hr'.symm
  · have h1 := (hasSubgradientAt_iff_of_eq_coe hr).1 hw' (WithLp.toLp 2 (u, v))
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub, hcp, EReal.coe_add] at h1
    rw [hr']
    exact h1

end KuhnTucker

section FiniteDimensional

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ G] [FiniteDimensional ℝ K]

/-- **Existence of a Lagrange multiplier in finite dimension**: if `(xs, zs)` minimizes `f x + g z`
subject to `A x + B z = c`, `f` and `g` are proper, convex and lower semicontinuous, and the
constraint has a solution `(u, v)` with `u ∈ ri (dom f)` and `v ∈ ri (dom g)`, then there is a `ys`
for which `(xs, zs, ys)` is a Kuhn–Tucker point. The form with the dual problem is
`ConvexAnalysis.exists_isMaxOn_admmDual_of_intrinsicInterior`. -/
theorem exists_kkt_of_intrinsicInterior (hf : ConvexFun f) (hfp : IsProper f)
    (hflsc : LowerSemicontinuous f) (hg : ConvexFun g) (hgp : IsProper g)
    (hglsc : LowerSemicontinuous g) {u : H} {v : G}
    (hu : u ∈ intrinsicInterior ℝ (effectiveDomain f))
    (hv : v ∈ intrinsicInterior ℝ (effectiveDomain g)) (huv : A u + B v = c)
    {xs : H} {zs : G} (hcs : A xs + B zs = c)
    (hmin : IsMinOn (fun p : H × G ↦ f p.1 + g p.2) {p | A p.1 + B p.2 = c} (xs, zs)) :
    ∃ ys : K, HasSubgradientAt f (-((A†) ys)) xs ∧ HasSubgradientAt g (-((B†) ys)) zs := by
  refine exists_kkt_of_zero_mem_strongRelativeInterior hf hfp hflsc hg hgp hglsc ?_ hcs hmin
  have hC := hf.convex_effectiveDomain
  have hD := hg.convex_effectiveDomain
  have hAC : Convex ℝ (A '' effectiveDomain f) := hC.linear_image (A : H →ₗ[ℝ] K)
  have hBD : Convex ℝ (B '' effectiveDomain g) := hD.linear_image (B : G →ₗ[ℝ] K)
  have h1 := Convex.intrinsicInterior_image_linearMap hC (A : H →ₗ[ℝ] K)
  have h2 := Convex.intrinsicInterior_image_linearMap hD (B : G →ₗ[ℝ] K)
  rw [ContinuousLinearMap.coe_coe] at h1 h2
  rw [Convex.strongRelativeInterior_eq_intrinsicInterior ((convex_singleton c).sub
    (hAC.add hBD)), Convex.intrinsicInterior_sub (convex_singleton c) (hAC.add hBD),
    Convex.intrinsicInterior_add hAC hBD, intrinsicInterior_singleton, h1, h2]
  exact ⟨c, rfl, c, ⟨A u, ⟨u, hu, rfl⟩, B v, ⟨v, hv, rfl⟩, huv⟩, sub_self c⟩

/-- **Strong duality** [Beck, Theorem 15.3][Beck]: if `(xs, zs)` solves
`min f x + g z` subject to `A x + B z = c` with proper convex lower semicontinuous `f`, `g`, and the
constraint has a solution `(u, v)` with `u ∈ ri (dom f)` and `v ∈ ri (dom g)`, then the dual problem
`max ConvexAnalysis.admmDual f g A B c` has a solution, and its value is the optimal value
`f xs + g zs`. The solvability of the subproblems, which Beck assumes as well, is not needed. -/
theorem exists_isMaxOn_admmDual_of_intrinsicInterior (hf : ConvexFun f) (hfp : IsProper f)
    (hflsc : LowerSemicontinuous f) (hg : ConvexFun g) (hgp : IsProper g)
    (hglsc : LowerSemicontinuous g) {u : H} {v : G}
    (hu : u ∈ intrinsicInterior ℝ (effectiveDomain f))
    (hv : v ∈ intrinsicInterior ℝ (effectiveDomain g)) (huv : A u + B v = c)
    {xs : H} {zs : G} (hcs : A xs + B zs = c)
    (hmin : IsMinOn (fun p : H × G ↦ f p.1 + g p.2) {p | A p.1 + B p.2 = c} (xs, zs)) :
    ∃ ys : K, IsMaxOn (admmDual f g A B c) univ ys ∧ admmDual f g A B c ys = f xs + g zs := by
  obtain ⟨ys, h1, h2⟩ := exists_kkt_of_intrinsicInterior hf hfp hflsc hg hgp hglsc hu hv huv hcs
    hmin
  exact ⟨ys, isMaxOn_admmDual_of_kkt h1 h2 hcs⟩

/-- **The rate of the proximal ADMM under the assumptions of the source**,
[Beck, Theorem 15.4][Beck]: finite dimension, proper convex lower semicontinuous `f`, `g`, positive
semidefinite `P`, `Q`, a feasible point in `ri (dom f) × ri (dom g)`, a solution `(xs, zs)`, a
solution `ys` of the dual problem and `γ ≥ 2 ‖ys‖`. The conclusion is that of
`ConvexAnalysis.IsProxADMMRun.average_le_and_le_and_mul_norm_le`; for `γ > 0` the bounds (15.13),
(15.14) are the first and the last one. The run is given, so the solvability of the subproblems,
Beck's assumption (D), is not a hypothesis. -/
theorem IsProxADMMRun.average_le_and_le_and_mul_norm_le_of_intrinsicInterior
    (h : IsProxADMMRun f g A B c ρ P Q x z y) (hf : ConvexFun f) (hfp : IsProper f)
    (hflsc : LowerSemicontinuous f) (hg : ConvexFun g) (hgp : IsProper g)
    (hglsc : LowerSemicontinuous g) (hρ : 0 < ρ) (hP : P.IsPositive) (hQ : Q.IsPositive)
    {u : H} {v : G} (hu : u ∈ intrinsicInterior ℝ (effectiveDomain f))
    (hv : v ∈ intrinsicInterior ℝ (effectiveDomain g)) (huv : A u + B v = c)
    {xs : H} {zs : G} (hcs : A xs + B zs = c)
    (hmin : IsMinOn (fun p : H × G ↦ f p.1 + g p.2) {p | A p.1 + B p.2 = c} (xs, zs))
    {ys : K} (hys : IsMaxOn (admmDual f g A B c) univ ys) {γ : ℝ} (hγ : 2 * ‖ys‖ ≤ γ) (N : ℕ) :
    let xa := (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)
    let za := (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)
    let δ : ℝ := (⟪P (xs - x 0), xs - x 0⟫_ℝ + ⟪Q (zs - z 0), zs - z 0⟫_ℝ +
      ρ * ‖B (zs - z 0)‖ ^ 2 + ρ⁻¹ * (γ + ‖y 0‖) ^ 2) / (2 * (N + 1))
    f xa + g za ≤ f xs + g zs + ((δ : ℝ) : EReal) ∧ f xs + g zs ≤ f xa + g za + ((δ : ℝ) : EReal) ∧
      γ * ‖A xa + B za - c‖ ≤ 2 * δ := by
  obtain ⟨y', h1, h2⟩ := exists_kkt_of_intrinsicInterior hf hfp hflsc hg hgp hglsc hu hv huv
    hcs hmin
  have h3 := (isMaxOn_admmDual_of_kkt h1 h2 hcs).2
  obtain ⟨h4, h5⟩ := hasSubgradientAt_and_hasSubgradientAt_of_le_admmDual hfp hgp hcs
    (h3.symm.le.trans (hys (mem_univ y')))
  exact h.average_le_and_le_and_mul_norm_le hf hg hρ hP hQ h4 h5 hcs hγ N

end FiniteDimensional

end ConvexAnalysis
