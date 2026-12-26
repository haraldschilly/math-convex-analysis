/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.AcceleratedVariants
public import ConvexAnalysis.LineSearchRates
public import ConvexAnalysis.MeritFunctions
public import ConvexAnalysis.QuadraticProgramming

/-!
# Line search SQP with the `ℓ₁` merit function

The line search SQP method for `min f` subject to `c i = 0` (`i ∈ E`), `c i ≥ 0` (`i ∉ E`),
following [NW, Sections 18.3, 18.4 and 18.7][NW]: each step solves the quadratic program (18.11)
with the linearized constraints, and a backtracking line search from the unit step decreases the
`ℓ₁` merit function `φ₁(·; μ)`. The file treats the decrease of the piecewise quadratic model `q_μ`
and the directional derivative of `φ₁` along the step with inequality constraints, and proves the
global convergence theorem [NW, Theorem 18.3][NW], which NW state without proof (from
[Powell][Powell1983]).

## Main definitions

* `ConvexAnalysis.IsSQPStep E g B cx a p l`: `(p, l)` satisfies the KKT conditions of the subproblem
  (18.11).
* `ConvexAnalysis.l1PenaltyModel E f f' c c' μ B x`: the model `q_μ` of `φ₁(·; μ)` at `x`
  [NW, (18.49)][NW].
* `ConvexAnalysis.SQPSufficientDecrease`: the acceptance test of [NW, Section 18.7][NW].
* `ConvexAnalysis.IsLineSearchSQPRun`: runs of the method, with backtracking.

## Main statements

* `ConvexAnalysis.IsSQPStep.isMinOn`, `ConvexAnalysis.exists_isSQPStep_of_isLocalMinOn`: for
  symmetric positive semidefinite `B` the steps are the solutions of (18.11);
  `ConvexAnalysis.isSQPStep_univ_iff`: for equality constraints the system (18.9).
* `ConvexAnalysis.IsSQPStep.le_l1PenaltyModel_sub`: **the decrease of the model**,
  `q_μ(0) - q_μ(p) ≥ ⟪B p, p⟫ / 2 + (μ - ‖l‖∞) h(x)`.
* `ConvexAnalysis.IsSQPStep.hasDerivWithinAt_l1Penalty`,
  `ConvexAnalysis.IsSQPStep.inner_sub_mul_sum_violationDecreaseRate_le_neg`: **the directional
  derivative of `φ₁` along the step and the bound (18.30)** with inequality constraints.
* `ConvexAnalysis.IsLineSearchSQPRun.tendsto_l1PenaltyModel_sub`: the model decrease tends to `0`;
  `ConvexAnalysis.IsLineSearchSQPRun.tendsto_l1Infeasibility`: the iterates become feasible,
  `B k p k → 0` and `l k i c i (x k) → 0`.
* `ConvexAnalysis.IsLineSearchSQPRun.exists_isKKTPoint_of_mapClusterPt`: **global convergence of
  line search SQP** [NW, Theorem 18.3][NW]: every limit point is a KKT point.
* `ConvexAnalysis.exists_isLineSearchSQPRun_of_state`, `ConvexAnalysis.exists_isLineSearchSQPRun`:
  runs exist if the subproblems along the way have KKT points with `‖l‖∞ ≤ μ` and `⟪B p, p⟫ > 0`
  for `p ≠ 0`; in the first the Hessians may depend on the history.
* `ConvexAnalysis.isSQPStep_iff_isQPKKTPoint`, `ConvexAnalysis.isSQPStep_iff_isKKTPoint`: the
  subproblem as a quadratic program and as a nonlinear program.
* `ConvexAnalysis.exists_sqp_tendsto_forall_not_isKKTPoint`: the conclusion of Theorem 18.3 fails if
  the contraction factors of the line search have no lower bound, as in the rule printed in
  Algorithm 18.3.

## Implementation notes

* **Hypotheses of Theorem 18.3.** NW ask for `B k` positive definite and bounded, bounded
  multipliers, `μ ≥ ‖λ k‖∞ + ρ`, and `x k`, `x k + p k` in a compact convex region where `f` and the
  `c i` are continuously differentiable. The proof here needs only positive semidefinite `B k`; the
  bound on the multipliers follows from `‖λ k‖∞ + ρ ≤ μ`. `λ k` is read as the multiplier of the
  subproblem at `x k`. The region may lie in any complete inner product space.
* **The backtracking factors.** NW define backtracking in [NW, Algorithm 3.1][NW], with a fixed
  factor `ρ ∈ (0, 1)`, and require of varying factors `ρ ∈ [ρ_lo, ρ_hi]` with fixed
  `0 < ρ_lo < ρ_hi < 1`. With this definition Theorem 18.3 is true as stated, and
  `ConvexAnalysis.IsLineSearchSQPRun` covers it: `α k` is the unit step or at least `τ` times a
  rejected trial step for a fixed `τ > 0`. The rule printed in Algorithm 18.3, `α ← τ_α α` "for some
  `τ_α ∈ (0, τ]`", lacks the lower bound; with it the conclusion fails
  (`ConvexAnalysis.exists_sqp_tendsto_forall_not_isKKTPoint`): the steps after a rejected unit step
  can be summable.
* **Proof.** With `Δ k = q_μ(0) - q_μ(p k)`, the merit function decreases by at least `η α k Δ k`
  and is bounded below on the region, so `α k Δ k → 0`. By the uniform continuity of the gradients
  the test holds for all steps below some `δ` as long as `Δ k ≥ ε`, so `α k` is bounded below on
  such `k` and `Δ k → 0`. By complementary slackness in the subproblem,
  `Δ k = ⟪B k p k, p k⟫ / 2 + ∑ i, (μ |v i| + l k i c i (x k))` with the violations `v i`, and each
  term is `≥ 0` and `≥ ρ |v i|`. So each term tends to `0`: the infeasibility, `l k i c i (x k)`
  (which gives the complementary slackness in the limit) and `⟪B k p k, p k⟫`, hence `B k p k → 0`
  since `‖B v‖² ≤ ‖B‖ ⟪B v, v⟫`. The steps `p k` need not tend to `0`.
* With inequality constraints, (18.29) is only an upper bound for the directional derivative: a
  violated constraint `i ∉ E` decreases its violation at the rate `⟪∇c i x, p⟫ ≥ [c i x]⁻`, which
  may be larger than `[c i x]⁻` (`ConvexAnalysis.violationDecreaseRate`). The bound (18.30) holds
  unchanged. The derivative is one-sided.
* Not treated: the acceptance test of [NW, Algorithm 18.3][NW] with the directional derivative `D`
  of `φ₁` in place of the model decrease. For positive semidefinite `B k` it implies the test used
  here (`ConvexAnalysis.IsSQPStep.sqpSufficientDecrease_of_le`), but the convergence proof does not
  carry over: with a violated inequality constraint `-D` can be much larger than the model
  decrease, and a trial step that fails the test with `D` may pass the one with the model. Also not
  treated: the choice of `μ` during the iteration [NW, (18.36)][NW], infeasible subproblems (the
  elastic mode), the watchdog strategy, and quasi-Newton updates of `B k` ([NW, Theorem 18.6][NW]).
* Mathlib search (December 2026): no SQP methods, merit functions or line searches; searches of its
  pull requests for "sequential quadratic", "merit function" and "line search" found nothing
  related. ReasBook (branch `book/optimization-lean432`, searched on 2026-12-26) proves the global
  convergence of the Wilson–Han–Powell method for equality constraints
  ([Sun–Yuan, Theorem 12.2.3][SunYuan2006]) and has the watchdog technique with one example
  (Exercise 12.6). Nothing is adapted.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006,
  Sections 3.1, 18.3, 18.4, 18.5 and 18.7.
* [M. J. D. Powell, *Variable metric methods for constrained optimization*][Powell1983], in:
  Mathematical Programming: The State of the Art, Bonn 1982, Springer, 1983, pp. 288–311.

## Tags

sequential quadratic programming, SQP, line search, backtracking, merit function, exact penalty,
global convergence, KKT point
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### The subproblem with inequality constraints -/

section Subproblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {E : Set ι} {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {μ η : ℝ}
  {B : H →L[ℝ] H} {g p x : H} {a : ι → H} {cx l : ι → ℝ} {fk : ℝ}

/-- `(p, l)` satisfies the **KKT conditions of the SQP subproblem** [NW, (18.11)][NW]
`min ⟪g, p⟫ + ⟪B p, p⟫ / 2` subject to `⟪a i, p⟫ + cx i = 0` for `i ∈ E` and
`⟪a i, p⟫ + cx i ≥ 0` for `i ∉ E`. For symmetric positive semidefinite `B` this says that `p`
solves the subproblem and `l` is a multiplier (`ConvexAnalysis.IsSQPStep.isMinOn`,
`ConvexAnalysis.exists_isSQPStep_of_isLocalMinOn`). -/
structure IsSQPStep (E : Set ι) (g : H) (B : H →L[ℝ] H) (cx : ι → ℝ) (a : ι → H) (p : H)
    (l : ι → ℝ) : Prop where
  /-- The linearized equality constraints hold. -/
  eq_zero : ∀ i ∈ E, cx i + ⟪a i, p⟫_ℝ = 0
  /-- The linearized inequality constraints hold. -/
  nonneg : ∀ i ∉ E, 0 ≤ cx i + ⟪a i, p⟫_ℝ
  /-- Stationarity: `g + B p = ∑ i, l i • a i`. -/
  stationary : g + B p = ∑ i, l i • a i
  /-- The multipliers of the inequality constraints are nonnegative. -/
  multiplier_nonneg : ∀ i ∉ E, 0 ≤ l i
  /-- Complementary slackness in the subproblem. -/
  complementary : ∀ i, l i * (cx i + ⟪a i, p⟫_ℝ) = 0

/-- Without inequality constraints the KKT conditions of the subproblem are the Newton–KKT system
[NW, (18.9)][NW]. -/
theorem isSQPStep_univ_iff :
    IsSQPStep univ g B cx a p l ↔ kktMatrix B a (p, l) = (-g, -cx) := by
  rw [kktMatrix_apply, Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨?_, funext fun i ↦ ?_⟩
    · rw [← h.stationary]
      abel
    · have := h.eq_zero i (mem_univ i)
      simp only [Pi.neg_apply]
      linarith
  · rintro ⟨h1, h2⟩
    have h3 : ∀ i, cx i + ⟪a i, p⟫_ℝ = 0 := fun i ↦ by
      have := congrFun h2 i
      simp only [Pi.neg_apply] at this
      linarith
    refine ⟨fun i _ ↦ h3 i, fun i hi ↦ absurd (mem_univ i) hi, ?_,
      fun i hi ↦ absurd (mem_univ i) hi, fun i ↦ by rw [h3 i, mul_zero]⟩
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    abel

omit [Fintype ι] in
/-- The feasible set of the subproblem (18.11) in the notation of
`ConvexAnalysis.QuadraticProgramming`. -/
theorem feasibleSet_linearized_eq_qpFeasibleSet :
    feasibleSet E (fun i q ↦ cx i + ⟪a i, q⟫_ℝ) = qpFeasibleSet E a (-cx) := by
  ext q
  simp only [feasibleSet, qpFeasibleSet, mem_ofPred_eq, Pi.neg_apply]
  refine and_congr (forall₂_congr fun i _ ↦ ?_) (forall₂_congr fun i _ ↦ ?_)
  · rw [add_comm, add_eq_zero_iff_eq_neg]
  · rw [neg_le_iff_add_nonneg']

/-- **The KKT conditions of the subproblem (18.11) are those of a quadratic program**
(`ConvexAnalysis.IsQPKKTPoint`, [NW, (16.37)][NW]) with the constraint values `b = -cx`. -/
theorem isSQPStep_iff_isQPKKTPoint :
    IsSQPStep E g B cx a p l ↔ IsQPKKTPoint E B g a (-cx) p l := by
  have hc : ∀ i, ⟪a i, p⟫_ℝ - (-cx) i = cx i + ⟪a i, p⟫_ℝ := fun i ↦ by
    rw [Pi.neg_apply]
    ring
  have hF : p ∈ qpFeasibleSet E a (-cx) ↔
      (∀ i ∈ E, cx i + ⟪a i, p⟫_ℝ = 0) ∧ ∀ i ∉ E, 0 ≤ cx i + ⟪a i, p⟫_ℝ := by
    rw [← feasibleSet_linearized_eq_qpFeasibleSet]
    rfl
  constructor
  · intro h
    exact ⟨hF.2 ⟨h.eq_zero, h.nonneg⟩, by rw [← h.stationary, add_comm], h.multiplier_nonneg,
      fun i ↦ by rw [hc]; exact h.complementary i⟩
  · intro h
    exact ⟨(hF.1 h.mem_qpFeasibleSet).1, (hF.1 h.mem_qpFeasibleSet).2, by rw [h.sum_eq, add_comm],
      h.nonneg, fun i ↦ by rw [← hc]; exact h.complementary i⟩

/-- **The KKT conditions of the subproblem (18.11) are those of nonlinear programming**
(`ConvexAnalysis.IsKKTPoint`) for the model `fk + ⟪g, q⟫ + ⟪B q, q⟫ / 2` and the linearized
constraints, for symmetric `B`. So active sets, LICQ and the second-order conditions of
`ConvexAnalysis.NonlinearProgramming` apply to the subproblem. -/
theorem isSQPStep_iff_isKKTPoint [CompleteSpace H] (hBs : (B : H →ₗ[ℝ] H).IsSymmetric) :
    IsSQPStep E g B cx a p l ↔
      IsKKTPoint E (quadraticModel fk g B) (fun i q ↦ cx i + ⟪a i, q⟫_ℝ) p l := by
  have hc : (fun i q ↦ cx i + ⟪a i, q⟫_ℝ) = fun i q ↦ ⟪a i, q⟫_ℝ - (-cx) i := by
    funext i q
    rw [Pi.neg_apply]
    ring
  have hg : gradient (quadraticModel fk g B) p = gradient (quadraticModel 0 g B) p := by
    rw [(hasGradientAt_quadraticModel hBs p).gradient,
      (hasGradientAt_quadraticModel hBs p).gradient]
  rw [isSQPStep_iff_isQPKKTPoint, isQPKKTPoint_iff_isKKTPoint hBs, hc]
  exact ⟨fun h ↦ ⟨h.1, hg.trans h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, hg.symm.trans h.2, h.3, h.4⟩⟩

/-- **A KKT point of the subproblem (18.11) solves it**, for symmetric positive semidefinite `B`. -/
theorem IsSQPStep.isMinOn (h : IsSQPStep E g B cx a p l) (hBs : (B : H →ₗ[ℝ] H).IsSymmetric)
    (hB : ∀ v, 0 ≤ ⟪B v, v⟫_ℝ) :
    IsMinOn (quadraticModel fk g B) (feasibleSet E fun i q ↦ cx i + ⟪a i, q⟫_ℝ) p := by
  have h1 := (isSQPStep_iff_isQPKKTPoint.1 h).isMinOn hBs hB
  rw [feasibleSet_linearized_eq_qpFeasibleSet]
  refine isMinOn_iff.2 fun q hq ↦ ?_
  have h2 := isMinOn_iff.1 h1 q hq
  simp only [quadraticModel] at h2 ⊢
  linarith

/-- **A solution of the subproblem (18.11) satisfies its KKT conditions**, for symmetric `B`: the
constraints are affine, so no constraint qualification is needed. Local solutions suffice, and `B`
may be indefinite. -/
theorem exists_isSQPStep_of_isLocalMinOn [CompleteSpace H]
    (hBs : (B : H →ₗ[ℝ] H).IsSymmetric)
    (hp : p ∈ feasibleSet E fun i q ↦ cx i + ⟪a i, q⟫_ℝ)
    (h : IsLocalMinOn (quadraticModel fk g B) (feasibleSet E fun i q ↦ cx i + ⟪a i, q⟫_ℝ) p) :
    ∃ l, IsSQPStep E g B cx a p l := by
  rw [feasibleSet_linearized_eq_qpFeasibleSet] at hp h
  have h1 : IsLocalMinOn (quadraticModel 0 g B) (qpFeasibleSet E a (-cx)) p :=
    Filter.Eventually.mono h fun q hq ↦ by
      simp only [quadraticModel] at hq ⊢
      linarith
  obtain ⟨l, hl⟩ := IsLocalMinOn.exists_isQPKKTPoint hBs h1 hp
  exact ⟨l, isSQPStep_iff_isQPKKTPoint.2 hl⟩

end Subproblem

/-! ### The model of the merit function -/

section Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {E : Set ι} {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {μ η : ℝ}
  {B : H →L[ℝ] H} {p x : H} {l : ι → ℝ} {i : ι}

/-- The **piecewise quadratic model** `q_μ` of the `ℓ₁` merit function at `x` [NW, (18.49)][NW]:
`q_μ(p) = f x + ⟪∇f x, p⟫ + ⟪B p, p⟫ / 2 + μ ∑_{i ∈ E} |c i x + ⟪∇c i x, p⟫| +
μ ∑_{i ∉ E} [c i x + ⟪∇c i x, p⟫]⁻`, that is, the `ℓ₁` penalty function of the subproblem
(18.11). -/
noncomputable def l1PenaltyModel (E : Set ι) (f : H → ℝ) (f' : H → H) (c : ι → H → ℝ)
    (c' : ι → H → H) (μ : ℝ) (B : H →L[ℝ] H) (x : H) : H → ℝ :=
  l1Penalty E (quadraticModel (f x) (f' x) B) (fun i p ↦ c i x + ⟪c' i x, p⟫_ℝ) μ

/-- `q_μ(0) = φ₁(x; μ)`. -/
theorem l1PenaltyModel_zero : l1PenaltyModel E f f' c c' μ B x 0 = l1Penalty E f c μ x := by
  simp [l1PenaltyModel, l1Penalty, l1Infeasibility, constraintViolation]

/-- The **decrease of the model along an SQP step**:
`q_μ(0) - q_μ(p) = μ h(x) - ⟪∇f x, p⟫ - ⟪B p, p⟫ / 2`, since the step satisfies the linearized
constraints. -/
theorem IsSQPStep.l1PenaltyModel_sub_eq
    (h : IsSQPStep E (f' x) B (fun i ↦ c i x) (fun i ↦ c' i x) p l) :
    l1PenaltyModel E f f' c c' μ B x 0 - l1PenaltyModel E f f' c c' μ B x p =
      μ * l1Infeasibility E c x - ⟪f' x, p⟫_ℝ - ⟪B p, p⟫_ℝ / 2 := by
  have hp : p ∈ feasibleSet E fun i q ↦ c i x + ⟪c' i x, q⟫_ℝ := ⟨h.eq_zero, h.nonneg⟩
  rw [l1PenaltyModel_zero, l1PenaltyModel, l1Penalty_eq_of_mem_feasibleSet hp, l1Penalty,
    quadraticModel]
  ring

/-- `⟪∇f x, p⟫ = -⟪B p, p⟫ - ∑ i, l i c i x` along an SQP step, also with inequality
constraints, by the complementary slackness of the subproblem. -/
theorem IsSQPStep.inner_eq
    (h : IsSQPStep E (f' x) B (fun i ↦ c i x) (fun i ↦ c' i x) p l) :
    ⟪f' x, p⟫_ℝ = -⟪B p, p⟫_ℝ - ∑ i, l i * c i x := by
  have h1 : f' x = ∑ i, l i • c' i x - B p := by rw [← h.stationary]; abel
  have h2 : ∀ i, l i * ⟪c' i x, p⟫_ℝ = -(l i * c i x) := fun i ↦ by
    have := h.complementary i
    linarith
  rw [h1, inner_sub_left, sum_inner]
  simp only [real_inner_smul_left, h2, Finset.sum_neg_distrib]
  ring

/-- The decrease of the model as a sum of terms that are nonnegative for `μ ≥ |l i|` and positive
semidefinite `B`: `q_μ(0) - q_μ(p) = ⟪B p, p⟫ / 2 + ∑ i, (μ |v i x| + l i c i x)`. -/
theorem IsSQPStep.l1PenaltyModel_sub_eq_sum
    (h : IsSQPStep E (f' x) B (fun i ↦ c i x) (fun i ↦ c' i x) p l) :
    l1PenaltyModel E f f' c c' μ B x 0 - l1PenaltyModel E f f' c c' μ B x p =
      ⟪B p, p⟫_ℝ / 2 + ∑ i, (μ * |constraintViolation E c i x| + l i * c i x) := by
  rw [h.l1PenaltyModel_sub_eq, h.inner_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← l1Infeasibility]
  ring

/-- **The decrease of the model** along an SQP step:
`q_μ(0) - q_μ(p) ≥ ⟪B p, p⟫ / 2 + (μ - ‖l‖∞) h(x)`. -/
theorem IsSQPStep.le_l1PenaltyModel_sub
    (h : IsSQPStep E (f' x) B (fun i ↦ c i x) (fun i ↦ c' i x) p l) :
    ⟪B p, p⟫_ℝ / 2 + (μ - ‖l‖) * l1Infeasibility E c x ≤
      l1PenaltyModel E f f' c c' μ B x 0 - l1PenaltyModel E f f' c c' μ B x p := by
  rw [h.l1PenaltyModel_sub_eq_sum, l1Infeasibility, Finset.mul_sum]
  gcongr with i
  have h1 := neg_abs_mul_abs_constraintViolation_le (c := c) (h.multiplier_nonneg i) x
  have h2 : |l i| ≤ ‖l‖ := norm_le_pi_norm l i
  nlinarith [abs_nonneg (constraintViolation E c i x)]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι] in
/-- If the step satisfies the linearized constraint `i`, the violation after a step `t ∈ [0, 1]`
is at most `(1 - t) |v i x|` plus the linearization error. -/
theorem abs_constraintViolation_le_of_linearized {y : H} {s t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hE : i ∈ E → c i x + s = 0) (hI : i ∉ E → 0 ≤ c i x + s) :
    |constraintViolation E c i y| ≤
      (1 - t) * |constraintViolation E c i x| + |c i y - c i x - t * s| := by
  by_cases hi : i ∈ E
  · rw [constraintViolation_of_mem hi, constraintViolation_of_mem hi]
    have h1 : c i y = (1 - t) * c i x + (c i y - c i x - t * s) := by
      have := hE hi
      rw [show s = -c i x by linarith]
      ring
    calc |c i y| = |(1 - t) * c i x + (c i y - c i x - t * s)| := by rw [← h1]
      _ ≤ |(1 - t) * c i x| + |c i y - c i x - t * s| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
  · rw [constraintViolation_of_notMem hi, constraintViolation_of_notMem hi,
      abs_of_nonpos (min_le_right _ _)]
    have h1 := hI hi
    have h2 := neg_abs_le (c i y - c i x - t * s)
    have h3 := neg_abs_le (min (c i x) 0)
    have h4 := min_le_left (c i x) 0
    have h5 : 0 ≤ (1 - t) * |min (c i x) 0| := mul_nonneg (by linarith) (abs_nonneg _)
    rcases le_total 0 (c i y) with h | h
    · rw [min_eq_right h, neg_zero]
      positivity
    · rw [min_eq_left h]
      nlinarith

/-- **The infeasibility along a step that satisfies the linearized constraints**, with the
linearization errors: for `t ∈ [0, 1]` and any `y` (`y = x + t p` in applications),
`h(y) ≤ (1 - t) h(x) + ∑ i, |c i y - c i x - t ⟪∇c i x, p⟫|`. The step `p` need not come from a
quadratic program. -/
theorem l1Infeasibility_le_of_linearized
    (hp : p ∈ feasibleSet E fun i q ↦ c i x + ⟪c' i x, q⟫_ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (y : H) : l1Infeasibility E c y ≤
      (1 - t) * l1Infeasibility E c x + ∑ i, |c i y - c i x - t * ⟪c' i x, p⟫_ℝ| := by
  rw [l1Infeasibility, l1Infeasibility, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    abs_constraintViolation_le_of_linearized ht0 ht1 (hp.1 i) (hp.2 i)

/-- **The merit function along an SQP step, with the linearization errors**: for `t ∈ [0, 1]`,
`μ ≥ 0` and `y = x + t p`,
`φ₁(y; μ) ≤ φ₁(x; μ) + t (⟪∇f x, p⟫ - μ h(x)) + |f y - f x - t ⟪∇f x, p⟫| +
μ ∑ i, |c i y - c i x - t ⟪∇c i x, p⟫|`. Purely algebraic: no differentiability is used. -/
theorem IsSQPStep.l1Penalty_le
    (h : IsSQPStep E (f' x) B (fun i ↦ c i x) (fun i ↦ c' i x) p l) (hμ : 0 ≤ μ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : H) :
    l1Penalty E f c μ y ≤ l1Penalty E f c μ x + t * (⟪f' x, p⟫_ℝ - μ * l1Infeasibility E c x) +
      (|f y - f x - t * ⟪f' x, p⟫_ℝ| + μ * ∑ i, |c i y - c i x - t * ⟪c' i x, p⟫_ℝ|) := by
  have h1 := l1Infeasibility_le_of_linearized (c := c) (c' := c') ⟨h.eq_zero, h.nonneg⟩ ht0 ht1 y
  have h2 := le_abs_self (f y - f x - t * ⟪f' x, p⟫_ℝ)
  have h3 := mul_le_mul_of_nonneg_left h1 hμ
  unfold l1Penalty
  linarith

end Model

/-! ### The directional derivative of the merit function -/

section DirectionalDerivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι]
  {E : Set ι} {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {μ η : ℝ}
  {B : H →L[ℝ] H} {p x : H} {l : ι → ℝ} {i : ι}

open Classical in
/-- The rate at which the violation of the constraint `i` decreases along an SQP step `p` from `x`:
`|c i x|` for `i ∈ E`, `⟪∇c i x, p⟫` for a violated inequality constraint and `0` for a satisfied
one (`ConvexAnalysis.IsSQPStep.hasDerivWithinAt_l1Penalty`). -/
noncomputable def violationDecreaseRate (E : Set ι) (c : ι → H → ℝ) (c' : ι → H → H) (x p : H)
    (i : ι) : ℝ :=
  if i ∈ E then |c i x| else if c i x < 0 then ⟪c' i x, p⟫_ℝ else 0

omit [CompleteSpace H] [Fintype ι] in
/-- Along a step that satisfies the linearized constraints, a violation decreases at least at the
rate `|v i x|`, and faster for a violated inequality constraint whose linearization becomes
positive. -/
theorem abs_constraintViolation_le_violationDecreaseRate
    (hI : i ∉ E → 0 ≤ c i x + ⟪c' i x, p⟫_ℝ) :
    |constraintViolation E c i x| ≤ violationDecreaseRate E c c' x p i := by
  unfold violationDecreaseRate
  split_ifs with hi h
  · rw [constraintViolation_of_mem hi]
  · rw [constraintViolation_of_notMem hi, min_eq_left h.le, abs_of_neg h]
    linarith [hI hi]
  · rw [constraintViolation_of_notMem hi, min_eq_right (not_lt.1 h), abs_zero]

omit [Fintype ι] in
/-- Along a step `p` that satisfies the linearized constraint `i`, the violation `|v i (x + t p)|`
has the one-sided derivative `-violationDecreaseRate` at `t = 0`. -/
theorem hasDerivWithinAt_abs_constraintViolation (hc : HasGradientAt (c i) (c' i x) x)
    (hE : i ∈ E → c i x + ⟪c' i x, p⟫_ℝ = 0) (hI : i ∉ E → 0 ≤ c i x + ⟪c' i x, p⟫_ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ |constraintViolation E c i (x + t • p)|)
      (-violationDecreaseRate E c c' x p i) (Ici 0) 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ c i (x + t • p)) ⟪c' i x, p⟫_ℝ 0 :=
    HasGradientAt.hasDerivAt_apply_add_smul (by simpa using hc)
  have hcont : ContinuousAt (fun t : ℝ ↦ c i (x + t • p)) 0 := hd.continuousAt
  unfold violationDecreaseRate
  split_ifs with hi h
  · simp only [constraintViolation_of_mem hi]
    have h0 := hE hi
    have hcp : ⟪c' i x, p⟫_ℝ = -c i x := by linarith
    rw [hcp] at hd
    refine HasDerivAt.hasDerivWithinAt ?_
    by_cases h1 : c i x = 0
    · rw [h1, neg_zero] at hd
      rw [h1, abs_zero, neg_zero]
      exact HasDerivAt.abs_of_eq_zero hd (by simpa using h1)
    · have h1' : c i (x + (0 : ℝ) • p) ≠ 0 := by simpa using h1
      have h2 := (hasDerivAt_abs h1').comp (0 : ℝ) hd
      convert h2 using 1
      · rfl
      · rw [zero_smul, add_zero, mul_neg, sign_mul_self]
  · refine HasDerivAt.hasDerivWithinAt (hd.neg.congr_of_eventuallyEq ?_)
    have h1 : c i (x + (0 : ℝ) • p) < 0 := by simpa using h
    filter_upwards [hcont.eventually (gt_mem_nhds h1)] with t ht
    rw [constraintViolation_of_notMem hi, min_eq_left ht.le, abs_of_neg ht]
    rfl
  · rw [neg_zero]
    rcases (not_lt.1 h).eq_or_lt with h0 | h0
    · have hs : 0 ≤ ⟪c' i x, p⟫_ℝ := by linarith [hI hi]
      rw [hasDerivWithinAt_iff_isLittleO]
      have h1 := (hasDerivAt_iff_isLittleO.1 hd).mono (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
      refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) h1
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
      simp only [zero_smul, add_zero, ← h0, sub_zero, smul_eq_mul, mul_zero, one_mul,
        constraintViolation_of_notMem hi, min_self, abs_zero, Real.norm_eq_abs, abs_abs]
      have h2 := mul_nonneg ht hs
      rcases le_total 0 (c i (x + t • p)) with h3 | h3
      · rw [min_eq_right h3, abs_zero]
        exact abs_nonneg _
      · rw [min_eq_left h3, abs_of_nonpos h3, abs_of_nonpos (by linarith)]
        linarith
    · refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_).hasDerivWithinAt
      have h1 : 0 < c i (x + (0 : ℝ) • p) := by simpa using h0
      filter_upwards [hcont.eventually (lt_mem_nhds h1)] with t ht
      rw [constraintViolation_of_notMem hi, min_eq_right ht.le, abs_zero]

/-- **The directional derivative of the `ℓ₁` merit function along an SQP step, with inequality
constraints**:
`D(φ₁(x; μ); p) = ⟪∇f x, p⟫ - μ (∑_{i ∈ E} |c i x| + ∑_{i ∉ E, c i x < 0} ⟪∇c i x, p⟫)`, as a
one-sided derivative; only differentiability at `x` is used. For equality constraints this is
(18.29) of [NW, Theorem 18.2][NW] (`ConvexAnalysis.sqp_hasDerivAt_l1Penalty`). -/
theorem IsSQPStep.hasDerivWithinAt_l1Penalty (hf : HasGradientAt f (f' x) x)
    (hc : ∀ i, HasGradientAt (c i) (c' i x) x)
    (h : IsSQPStep E (f' x) B (fun i ↦ c i x) (fun i ↦ c' i x) p l) :
    HasDerivWithinAt (fun t : ℝ ↦ l1Penalty E f c μ (x + t • p))
      (⟪f' x, p⟫_ℝ - μ * ∑ i, violationDecreaseRate E c c' x p i) (Ici 0) 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • p)) ⟪f' x, p⟫_ℝ 0 :=
    HasGradientAt.hasDerivAt_apply_add_smul (by simpa using hf)
  have := hd.hasDerivWithinAt.add ((HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
    hasDerivWithinAt_abs_constraintViolation (hc i) (h.eq_zero i) (h.nonneg i)).const_mul μ)
  refine this.congr_deriv ?_
  rw [Finset.sum_neg_distrib]
  ring

omit [CompleteSpace H] in
/-- With inequality constraints the right-hand side of (18.29) is an upper bound for the directional
derivative of `φ₁` along an SQP step: `D(φ₁(x; μ); p) ≤ ⟪∇f x, p⟫ - μ h(x)`, for `μ ≥ 0`. -/
theorem IsSQPStep.inner_sub_mul_sum_violationDecreaseRate_le
    (h : IsSQPStep E (f' x) B (fun i ↦ c i x) (fun i ↦ c' i x) p l) (hμ : 0 ≤ μ) :
    ⟪f' x, p⟫_ℝ - μ * ∑ i, violationDecreaseRate E c c' x p i ≤
      ⟪f' x, p⟫_ℝ - μ * l1Infeasibility E c x := by
  gcongr
  exact Finset.sum_le_sum fun i _ ↦ abs_constraintViolation_le_violationDecreaseRate (h.nonneg i)

omit [CompleteSpace H] in
/-- **The bound (18.30) of [NW, Theorem 18.2][NW] with inequality constraints**: along an SQP step
with multipliers `l`, for `μ ≥ 0`, `D(φ₁(x; μ); p) ≤ -⟪B p, p⟫ - (μ - ‖l‖∞) h(x)`. -/
theorem IsSQPStep.inner_sub_mul_sum_violationDecreaseRate_le_neg
    (h : IsSQPStep E (f' x) B (fun i ↦ c i x) (fun i ↦ c' i x) p l) (hμ : 0 ≤ μ) :
    ⟪f' x, p⟫_ℝ - μ * ∑ i, violationDecreaseRate E c c' x p i ≤
      -⟪B p, p⟫_ℝ - (μ - ‖l‖) * l1Infeasibility E c x := by
  have h1 := h.inner_sub_mul_sum_violationDecreaseRate_le hμ
  have h2 := h.le_l1PenaltyModel_sub (f := fun _ ↦ 0) (μ := μ)
  rw [h.l1PenaltyModel_sub_eq] at h2
  linarith

end DirectionalDerivative

/-! ### Line search SQP runs -/

section Run

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : Type*} [Fintype ι]
  {E : Set ι} {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {η τ μ : ℝ}

/-- The **sufficient decrease condition** of [NW, Section 18.7][NW] for the step `α` along `p`:
`φ₁(x + α p; μ) ≤ φ₁(x; μ) - η α (q_μ(0) - q_μ(p))`, with the model `q_μ` of (18.49)
(`ConvexAnalysis.l1PenaltyModel`). -/
def SQPSufficientDecrease (E : Set ι) (f : H → ℝ) (f' : H → H) (c : ι → H → ℝ) (c' : ι → H → H)
    (η μ : ℝ) (B : H →L[ℝ] H) (x p : H) (α : ℝ) : Prop :=
  l1Penalty E f c μ (x + α • p) ≤ l1Penalty E f c μ x -
    η * α * (l1PenaltyModel E f f' c c' μ B x 0 - l1PenaltyModel E f f' c c' μ B x p)

/-- **The acceptance test with the directional derivative implies the test with the model**, for
`⟪B p, p⟫ ≥ 0` and `η, α ≥ 0`: `D' = ⟪∇f x, p⟫ - μ h(x)` is at most `-(q_μ(0) - q_μ(p))`. For
equality constraints `D'` is the directional derivative of `φ₁(·; μ)` along `p`, used in [NW,
Algorithm 18.3][NW]; with inequality constraints and `μ ≥ 0` it is an upper bound for it
(`ConvexAnalysis.IsSQPStep.hasDerivWithinAt_l1Penalty`,
`ConvexAnalysis.abs_constraintViolation_le_violationDecreaseRate`), so the test with the derivative
implies the hypothesis. The converse fails in general. -/
theorem IsSQPStep.sqpSufficientDecrease_of_le {B : H →L[ℝ] H} {x p : H} {l : ι → ℝ} {α : ℝ}
    (h : IsSQPStep E (f' x) B (fun i ↦ c i x) (fun i ↦ c' i x) p l) (hB : 0 ≤ ⟪B p, p⟫_ℝ)
    (hη : 0 ≤ η) (hα : 0 ≤ α)
    (hD : l1Penalty E f c μ (x + α • p) ≤ l1Penalty E f c μ x +
      η * α * (⟪f' x, p⟫_ℝ - μ * l1Infeasibility E c x)) :
    SQPSufficientDecrease E f f' c c' η μ B x p α := by
  have h1 := h.l1PenaltyModel_sub_eq (f := f) (μ := μ)
  have h2 := mul_nonneg (mul_nonneg hη hα) hB
  unfold SQPSufficientDecrease
  rw [h1]
  linarith

/-- A **run of the line search SQP method** of [NW, Section 18.7][NW] with the `ℓ₁` merit function
and a fixed penalty parameter `μ`: `p k` satisfies the KKT conditions of the subproblem (18.11) at
`x k` with Hessian `B k` and multiplier `l k`, and `x (k + 1) = x k + α k p k`, with `α k` from
backtracking: `α k` satisfies the sufficient decrease condition, and it is the unit step or at
least `τ` times a rejected larger trial step `α' ≤ 1`. This covers backtracking with a fixed factor
`τ` and with factors that vary in `[τ, 1)`. -/
structure IsLineSearchSQPRun (E : Set ι) (f : H → ℝ) (f' : H → H) (c : ι → H → ℝ)
    (c' : ι → H → H) (η τ μ : ℝ) (B : ℕ → H →L[ℝ] H) (x p : ℕ → H) (l : ℕ → ι → ℝ)
    (α : ℕ → ℝ) : Prop where
  /-- `p k` is a KKT point of the subproblem (18.11), with multiplier `l k`. -/
  isSQPStep : ∀ k, IsSQPStep E (f' (x k)) (B k) (fun i ↦ c i (x k)) (fun i ↦ c' i (x k)) (p k) (l k)
  /-- The steps are positive. -/
  pos : ∀ k, 0 < α k
  /-- The steps are at most the unit step. -/
  le_one : ∀ k, α k ≤ 1
  /-- The steps satisfy the sufficient decrease condition. -/
  sufficientDecrease : ∀ k, SQPSufficientDecrease E f f' c c' η μ (B k) (x k) (p k) (α k)
  /-- `α k` is the unit step or at least `τ` times a rejected larger trial step. -/
  backtracking : ∀ k, α k = 1 ∨ ∃ α', α k < α' ∧ α' ≤ 1 ∧ τ * α' ≤ α k ∧
    ¬SQPSufficientDecrease E f f' c c' η μ (B k) (x k) (p k) α'
  /-- The next iterate. -/
  succ : ∀ k, x (k + 1) = x k + α k • p k

end Run

/-! ### Global convergence -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι]
  {E : Set ι} {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {η τ μ ρ β : ℝ}
  {B : ℕ → H →L[ℝ] H} {x p : ℕ → H} {l : ℕ → ι → ℝ} {α : ℕ → ℝ} {K : Set H}

/-- **The linearization error is uniformly `o(‖y - x‖)` on a compact convex set** on which `f` has a
continuous gradient. -/
theorem exists_forall_abs_sub_sub_inner_le (hK : IsCompact K) (hKc : Convex ℝ K)
    (hf : ∀ x ∈ K, HasGradientAt f (f' x) x) (hf' : ContinuousOn f' K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
      |f y - f x - ⟪f' x, y - x⟫_ℝ| ≤ ε * ‖y - x‖ := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.uniformContinuousOn_of_continuous hf') ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  have hseg : segment ℝ x y ⊆ K := hKc.segment_subset hx hy
  refine abs_sub_sub_inner_le_of_segment (fun z hz ↦ hf z (hseg hz)) fun z hz ↦ ?_
  rw [← dist_eq_norm]
  refine h z (hseg hz) x hx ?_
  rw [dist_eq_norm]
  exact (norm_sub_le_of_mem_segment hz).trans hxy.le

/-- **Small steps are accepted, uniformly on a compact convex set**: for every `ε > 0` there is
`δ > 0` such that from any `x`, `x + p ∈ K`, along any SQP step `p` with `⟪B p, p⟫ ≥ 0` and model
decrease at least `ε`, every step `α ∈ (0, 1]` with `α ‖p‖ < δ` satisfies the sufficient decrease
condition. -/
theorem exists_forall_sqpSufficientDecrease (hK : IsCompact K) (hKc : Convex ℝ K)
    (hf : ∀ x ∈ K, HasGradientAt f (f' x) x) (hf' : ContinuousOn f' K)
    (hc : ∀ i, ∀ x ∈ K, HasGradientAt (c i) (c' i x) x) (hc' : ∀ i, ContinuousOn (c' i) K)
    (hη : η < 1) (hμ : 0 ≤ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (B : H →L[ℝ] H) (x p : H) (l : ι → ℝ), x ∈ K → x + p ∈ K →
      IsSQPStep E (f' x) B (fun i ↦ c i x) (fun i ↦ c' i x) p l → 0 ≤ ⟪B p, p⟫_ℝ →
      ε ≤ l1PenaltyModel E f f' c c' μ B x 0 - l1PenaltyModel E f f' c c' μ B x p →
      ∀ t, 0 < t → t ≤ 1 → t * ‖p‖ < δ → SQPSufficientDecrease E f f' c c' η μ B x p t := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  set D := (1 + μ * m) * (2 * |R| + 1) with hD
  have hD0 : 0 < D := by positivity
  set ε₁ := (1 - η) * ε / D
  have hε₁ : 0 < ε₁ := div_pos (mul_pos (by linarith) hε) hD0
  obtain ⟨δf, hδf, h1⟩ := exists_forall_abs_sub_sub_inner_le hK hKc hf hf' hε₁
  choose δc hδc h2 using fun i ↦ exists_forall_abs_sub_sub_inner_le hK hKc (hc i) (hc' i) hε₁
  obtain ⟨δ', hδ', h3⟩ : ∃ δ' > 0, ∀ i, δ' ≤ δc i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
    · obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image δc Finset.univ_nonempty
      exact ⟨δc j, hδc j, fun i ↦ hj i (Finset.mem_univ i)⟩
  refine ⟨min δf δ', lt_min hδf hδ', fun B x p l hx hxp h hBp hΔ t ht0 ht1 htp ↦ ?_⟩
  have hy : x + t • p ∈ K := by
    have := hKc.add_smul_sub_mem hx hxp ⟨ht0.le, ht1⟩
    simpa using this
  have hn : ‖x + t • p - x‖ = t * ‖p‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
  have hp : ‖p‖ ≤ 2 * |R| + 1 := by
    have h4 : ‖p‖ ≤ ‖x + p‖ + ‖x‖ := by simpa using norm_sub_le (x + p) x
    linarith [hR _ hx, hR _ hxp, le_abs_self R]
  have e1 : |f (x + t • p) - f x - t * ⟪f' x, p⟫_ℝ| ≤ ε₁ * (t * ‖p‖) := by
    have := h1 x hx _ hy (by rw [hn]; exact htp.trans_le (min_le_left _ _))
    rwa [hn, add_sub_cancel_left, real_inner_smul_right] at this
  have e2 : ∀ i, |c i (x + t • p) - c i x - t * ⟪c' i x, p⟫_ℝ| ≤ ε₁ * (t * ‖p‖) := fun i ↦ by
    have := h2 i x hx _ hy (by rw [hn]; exact htp.trans_le ((min_le_right _ _).trans (h3 i)))
    rwa [hn, add_sub_cancel_left, real_inner_smul_right] at this
  have e3 : ∑ i, |c i (x + t • p) - c i x - t * ⟪c' i x, p⟫_ℝ| ≤ m * (ε₁ * (t * ‖p‖)) := by
    calc _ ≤ ∑ _i : ι, ε₁ * (t * ‖p‖) := Finset.sum_le_sum fun i _ ↦ e2 i
      _ = _ := by simp [m]
  have e4 : (1 + μ * m) * (ε₁ * (t * ‖p‖)) ≤ t * ((1 - η) * ε) := by
    calc (1 + μ * m) * (ε₁ * (t * ‖p‖)) ≤ (1 + μ * m) * (ε₁ * (t * (2 * |R| + 1))) := by gcongr
      _ = t * (ε₁ * D) := by rw [hD]; ring
      _ = _ := by rw [div_mul_cancel₀ _ hD0.ne']
  have e5 := h.l1Penalty_le (f := f) hμ ht0.le ht1 (x + t • p)
  have e6 := h.l1PenaltyModel_sub_eq (f := f) (μ := μ)
  unfold SQPSufficientDecrease
  set Δ := l1PenaltyModel E f f' c c' μ B x 0 - l1PenaltyModel E f f' c c' μ B x p
  have e7 : ⟪f' x, p⟫_ℝ - μ * l1Infeasibility E c x ≤ -Δ := by linarith
  have e8 := mul_le_mul_of_nonneg_left e7 ht0.le
  have e9 := mul_le_mul_of_nonneg_left e3 hμ
  have e10 : t * ((1 - η) * ε) ≤ t * ((1 - η) * Δ) := by
    have : 0 ≤ 1 - η := by linarith
    gcongr
  linarith

/-- **The model decrease tends to zero** along a run of the line search SQP method, if `x k` and
`x k + p k` stay in a compact convex set on which `f`, `c i` have continuous gradients,
`⟪B k p k, p k⟫ ≥ 0`, `‖l k‖∞ ≤ μ`, `η ∈ (0, 1)` and `τ > 0`. The `B k` need not be bounded. -/
theorem IsLineSearchSQPRun.tendsto_l1PenaltyModel_sub
    (h : IsLineSearchSQPRun E f f' c c' η τ μ B x p l α)
    (hK : IsCompact K) (hKc : Convex ℝ K)
    (hf : ∀ x ∈ K, HasGradientAt f (f' x) x) (hf' : ContinuousOn f' K)
    (hc : ∀ i, ∀ x ∈ K, HasGradientAt (c i) (c' i x) x) (hc' : ∀ i, ContinuousOn (c' i) K)
    (hx : ∀ k, x k ∈ K) (hxp : ∀ k, x k + p k ∈ K) (hη0 : 0 < η) (hη : η < 1) (hτ : 0 < τ)
    (hB : ∀ k, 0 ≤ ⟪B k (p k), p k⟫_ℝ) (hμ0 : 0 ≤ μ) (hμ : ∀ k, ‖l k‖ ≤ μ) :
    Tendsto (fun k ↦ l1PenaltyModel E f f' c c' μ (B k) (x k) 0 -
      l1PenaltyModel E f f' c c' μ (B k) (x k) (p k)) atTop (𝓝 0) := by
  set Δ : ℕ → ℝ := fun k ↦ l1PenaltyModel E f f' c c' μ (B k) (x k) 0 -
      l1PenaltyModel E f f' c c' μ (B k) (x k) (p k)
  set φ : ℕ → ℝ := fun k ↦ l1Penalty E f c μ (x k)
  have hΔ0 : ∀ k, 0 ≤ Δ k := fun k ↦ by
    have h1 := (h.isSQPStep k).le_l1PenaltyModel_sub (f := f) (μ := μ)
    have h2 : 0 ≤ (μ - ‖l k‖) * l1Infeasibility E c (x k) :=
      mul_nonneg (by linarith [hμ k]) l1Infeasibility_nonneg
    linarith [hB k]
  have hstep : ∀ k, φ (k + 1) ≤ φ k - η * α k * Δ k := fun k ↦ by
    have := h.sufficientDecrease k
    rwa [SQPSufficientDecrease, ← h.succ k] at this
  have hαΔ : ∀ k, 0 ≤ α k * Δ k := fun k ↦ mul_nonneg (h.pos k).le (hΔ0 k)
  have hanti : Antitone φ := antitone_nat_of_succ_le fun k ↦ by
    have := mul_nonneg hη0.le (hαΔ k)
    linarith [hstep k]
  have hbdd : BddBelow (range φ) := by
    have hcont : ContinuousOn (l1Penalty E f c μ) K := fun y hy ↦ by
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (l1Infeasibility E c) y :=
        continuousAt_l1Infeasibility fun i ↦ (hc i y hy).continuousAt
      exact (hf y hy).continuousAt.add (h1.const_mul μ)
    refine (hK.bddBelow_image hcont).mono ?_
    rintro - ⟨k, rfl⟩
    exact mem_image_of_mem _ (hx k)
  have hlim : Tendsto (fun k ↦ α k * Δ k) atTop (𝓝 0) := by
    have h1 := tendsto_atTop_ciInf hanti hbdd
    have h2 : Tendsto (fun k ↦ (φ k - φ (k + 1)) / η) atTop (𝓝 0) := by
      simpa using (h1.sub (h1.comp (tendsto_add_atTop_nat 1))).div_const η
    refine squeeze_zero hαΔ (fun k ↦ ?_) h2
    rw [le_div_iff₀ hη0]
    linarith [hstep k]
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hp : ∀ k, ‖p k‖ ≤ 2 * |R| + 1 := fun k ↦ by
    have h4 : ‖p k‖ ≤ ‖x k + p k‖ + ‖x k‖ := by simpa using norm_sub_le (x k + p k) (x k)
    linarith [hR _ (hx k), hR _ (hxp k), le_abs_self R]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hacc⟩ := exists_forall_sqpSufficientDecrease (E := E) hK hKc hf hf' hc hc' hη hμ0
    hε
  set a := min 1 (τ * (δ / (2 * |R| + 1)))
  have ha : 0 < a := lt_min one_pos (by positivity)
  filter_upwards [hlim.eventually (gt_mem_nhds (mul_pos ha hε))] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ0 k)]
  by_contra hcon
  rw [not_lt] at hcon
  have hak : a ≤ α k := by
    rcases h.backtracking k with h1 | ⟨α', h1, h2, h3, h4⟩
    · rw [h1]
      exact min_le_left _ _
    · refine (min_le_right _ _).trans (le_trans ?_ h3)
      have h5 : δ ≤ α' * ‖p k‖ := by
        by_contra h6
        exact h4 (hacc (B k) (x k) (p k) (l k) (hx k) (hxp k) (h.isSQPStep k) (hB k) hcon α'
          ((h.pos k).trans h1) h2 (not_le.1 h6))
      gcongr
      rw [div_le_iff₀ (by positivity)]
      exact h5.trans (mul_le_mul_of_nonneg_left (hp k) ((h.pos k).trans h1).le)
  exact absurd hk (not_lt.2 (mul_le_mul hak hcon hε.le (h.pos k).le))

omit [CompleteSpace H] in
/-- For a symmetric positive semidefinite `B` with `‖B‖ ≤ β`, `‖B v‖² ≤ β ⟪B v, v⟫`
(`ConvexAnalysis.norm_map_sq_le_mul_inner`). -/
theorem norm_apply_sq_le_mul_inner {B : H →L[ℝ] H} (hBs : (B : H →ₗ[ℝ] H).IsSymmetric)
    (hB : ∀ v, 0 ≤ ⟪B v, v⟫_ℝ) (hβ : ‖B‖ ≤ β) (v : H) : ‖B v‖ ^ 2 ≤ β * ⟪B v, v⟫_ℝ := by
  refine norm_map_sq_le_mul_inner hBs hB (fun z ↦ (real_inner_le_norm _ _).trans ?_) v
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (B.le_of_opNorm_le hβ z) (norm_nonneg z)

/-- **The iterates become feasible**: under the hypotheses of
`ConvexAnalysis.IsLineSearchSQPRun.exists_isKKTPoint_of_mapClusterPt` the whole sequence satisfies
`h(x k) → 0`, `B k p k → 0` and `l k i c i (x k) → 0`. -/
theorem IsLineSearchSQPRun.tendsto_l1Infeasibility
    (h : IsLineSearchSQPRun E f f' c c' η τ μ B x p l α)
    (hK : IsCompact K) (hKc : Convex ℝ K)
    (hf : ∀ x ∈ K, HasGradientAt f (f' x) x) (hf' : ContinuousOn f' K)
    (hc : ∀ i, ∀ x ∈ K, HasGradientAt (c i) (c' i x) x) (hc' : ∀ i, ContinuousOn (c' i) K)
    (hx : ∀ k, x k ∈ K) (hxp : ∀ k, x k + p k ∈ K) (hη0 : 0 < η) (hη : η < 1) (hτ : 0 < τ)
    (hBs : ∀ k, (B k : H →ₗ[ℝ] H).IsSymmetric) (hB : ∀ k v, 0 ≤ ⟪B k v, v⟫_ℝ)
    (hβ : ∀ k, ‖B k‖ ≤ β) (hρ : 0 < ρ) (hμ : ∀ k, ‖l k‖ + ρ ≤ μ) :
    Tendsto (fun k ↦ l1Infeasibility E c (x k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ B k (p k)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ l k i * c i (x k)) atTop (𝓝 0) := by
  have hμ0 : 0 ≤ μ := by linarith [hμ 0, norm_nonneg (l 0)]
  have hlim := h.tendsto_l1PenaltyModel_sub hK hKc hf hf' hc hc' hx hxp hη0 hη hτ
    (fun k ↦ hB k _) hμ0 fun k ↦ by linarith [hμ k]
  have hinf : Tendsto (fun k ↦ l1Infeasibility E c (x k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ l1Infeasibility_nonneg) (fun k ↦ ?_)
      (by simpa using hlim.div_const ρ)
    rw [le_div_iff₀ hρ]
    have h1 := (h.isSQPStep k).le_l1PenaltyModel_sub (f := f) (μ := μ)
    have h2 : ρ * l1Infeasibility E c (x k) ≤ (μ - ‖l k‖) * l1Infeasibility E c (x k) :=
      mul_le_mul_of_nonneg_right (by linarith [hμ k]) l1Infeasibility_nonneg
    linarith [hB k (p k)]
  have hterm : ∀ k i, 0 ≤ μ * |constraintViolation E c i (x k)| + l k i * c i (x k) := fun k i ↦ by
    have h1 := neg_abs_mul_abs_constraintViolation_le (c := c)
      ((h.isSQPStep k).multiplier_nonneg i) (x k)
    have h2 : |l k i| ≤ μ := (norm_le_pi_norm (l k) i).trans (by linarith [hμ k])
    nlinarith [abs_nonneg (constraintViolation E c i (x k))]
  have hBq : Tendsto (fun k ↦ ⟪B k (p k), p k⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ hB k _) (fun k ↦ ?_) (by simpa using hlim.const_mul 2)
    rw [(h.isSQPStep k).l1PenaltyModel_sub_eq_sum]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm k i]
  refine ⟨hinf, ?_, fun i ↦ ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun k ↦ √(β * ⟪B k (p k), p k⟫_ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp (hBq.const_mul β)
    exact squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ Real.le_sqrt_of_sq_le (norm_apply_sq_le_mul_inner (hBs k) (hB k) (hβ k) _)) h1
  · have h1 : Tendsto (fun k ↦ μ * |constraintViolation E c i (x k)|) atTop (𝓝 0) := by
      have : Tendsto (fun k ↦ |constraintViolation E c i (x k)|) atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ abs_nonneg _) (fun k ↦ Finset.single_le_sum
          (f := fun j ↦ |constraintViolation E c j (x k)|) (fun j _ ↦ abs_nonneg _)
          (Finset.mem_univ i)) hinf
      simpa using this.const_mul μ
    have h2 : Tendsto (fun k ↦ μ * |constraintViolation E c i (x k)| + l k i * c i (x k)) atTop
        (𝓝 0) := by
      refine squeeze_zero (fun k ↦ hterm k i) (fun k ↦ ?_) hlim
      rw [(h.isSQPStep k).l1PenaltyModel_sub_eq_sum]
      have := Finset.single_le_sum
        (f := fun j ↦ μ * |constraintViolation E c j (x k)| + l k j * c j (x k))
        (fun j _ ↦ hterm k j) (Finset.mem_univ i)
      linarith [hB k (p k)]
    simpa using h2.sub h1

/-- **Global convergence of line search SQP** [NW, Theorem 18.3][NW]: let a run of the method with
fixed `μ`, `η ∈ (0, 1)` and backtracking factors at least `τ > 0` have `x k` and `x k + p k` in a
compact convex set `K` on which `f` and the `c i` have continuous gradients; let the `B k` be
symmetric positive semidefinite with `‖B k‖ ≤ β`, and the multipliers of the subproblems satisfy
`‖l k‖∞ + ρ ≤ μ` for some `ρ > 0`. Then every limit point `x⋆` of the iterates is a KKT point of the
nonlinear program, with a multiplier `‖λ‖∞ + ρ ≤ μ`. NW assume positive definite `B k`. The lower
bound on the backtracking factors is part of their definition of backtracking (Section 3.1), but
missing in the rule of Algorithm 18.3, for which the conclusion fails
(`ConvexAnalysis.exists_sqp_tendsto_forall_not_isKKTPoint`). -/
theorem IsLineSearchSQPRun.exists_isKKTPoint_of_mapClusterPt
    (h : IsLineSearchSQPRun E f f' c c' η τ μ B x p l α)
    (hK : IsCompact K) (hKc : Convex ℝ K)
    (hf : ∀ x ∈ K, HasGradientAt f (f' x) x) (hf' : ContinuousOn f' K)
    (hc : ∀ i, ∀ x ∈ K, HasGradientAt (c i) (c' i x) x) (hc' : ∀ i, ContinuousOn (c' i) K)
    (hx : ∀ k, x k ∈ K) (hxp : ∀ k, x k + p k ∈ K) (hη0 : 0 < η) (hη : η < 1) (hτ : 0 < τ)
    (hBs : ∀ k, (B k : H →ₗ[ℝ] H).IsSymmetric) (hB : ∀ k v, 0 ≤ ⟪B k v, v⟫_ℝ)
    (hβ : ∀ k, ‖B k‖ ≤ β) (hρ : 0 < ρ) (hμ : ∀ k, ‖l k‖ + ρ ≤ μ)
    {xs : H} (hxs : MapClusterPt xs atTop x) :
    ∃ lam, IsKKTPoint E f c xs lam ∧ ‖lam‖ + ρ ≤ μ := by
  obtain ⟨hinf, hBp, hcompl⟩ := h.tendsto_l1Infeasibility hK hKc hf hf' hc hc' hx hxp hη0 hη hτ
    hBs hB hβ hρ hμ
  obtain ⟨ψ, hψ, hψx⟩ := hxs.tendsto_subseq
  obtain ⟨lam, hlam, θ, hθ, hθl⟩ := (isCompact_closedBall (0 : ι → ℝ) (μ - ρ)).tendsto_subseq
    (x := fun k ↦ l (ψ k)) fun k ↦ by
      rw [mem_closedBall_zero_iff]
      linarith [hμ (ψ k)]
  have hσ : Tendsto (fun k ↦ ψ (θ k)) atTop atTop := hψ.tendsto_atTop.comp hθ.tendsto_atTop
  have hσx : Tendsto (fun k ↦ x (ψ (θ k))) atTop (𝓝 xs) := hψx.comp hθ.tendsto_atTop
  have hσl : ∀ i, Tendsto (fun k ↦ l (ψ (θ k)) i) atTop (𝓝 (lam i)) := fun i ↦
    (tendsto_pi_nhds.1 hθl) i
  have hxsK : xs ∈ K := hK.isClosed.mem_of_tendsto hσx (Eventually.of_forall fun k ↦ hx _)
  have hσw : Tendsto (fun k ↦ x (ψ (θ k))) atTop (𝓝[K] xs) :=
    tendsto_nhdsWithin_iff.2 ⟨hσx, Eventually.of_forall fun k ↦ hx _⟩
  have hcσ : ∀ i, Tendsto (fun k ↦ c i (x (ψ (θ k)))) atTop (𝓝 (c i xs)) := fun i ↦
    (hc i xs hxsK).continuousAt.tendsto.comp hσx
  refine ⟨lam, ⟨?_, ?_, fun i hi ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · rw [← l1Infeasibility_eq_zero_iff]
    have h1 : ContinuousAt (l1Infeasibility E c) xs :=
      continuousAt_l1Infeasibility fun i ↦ (hc i xs hxsK).continuousAt
    exact tendsto_nhds_unique (h1.tendsto.comp hσx) (hinf.comp hσ)
  · rw [(hf xs hxsK).gradient]
    simp only [fun i ↦ (hc i xs hxsK).gradient]
    have h1 : Tendsto (fun k ↦ f' (x (ψ (θ k))) + B (ψ (θ k)) (p (ψ (θ k)))) atTop
        (𝓝 (f' xs + 0)) := ((hf' xs hxsK).tendsto.comp hσw).add (hBp.comp hσ)
    have h2 : Tendsto (fun k ↦ ∑ i, l (ψ (θ k)) i • c' i (x (ψ (θ k)))) atTop
        (𝓝 (∑ i, lam i • c' i xs)) := tendsto_finsetSum _ fun i _ ↦
      (hσl i).smul ((hc' i xs hxsK).tendsto.comp hσw)
    rw [add_zero] at h1
    exact tendsto_nhds_unique (h1.congr fun k ↦ (h.isSQPStep _).stationary) h2
  · exact ge_of_tendsto (hσl i) (Eventually.of_forall fun k ↦
      (h.isSQPStep _).multiplier_nonneg i hi)
  · exact tendsto_nhds_unique ((hσl i).mul (hcσ i)) ((hcompl i).comp hσ)
  · rw [mem_closedBall_zero_iff] at hlam
    linarith

end Convergence

/-! ### Existence of runs -/

section Existence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι]
  {E : Set ι} {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {η τ μ : ℝ}

/-- **The backtracking line search terminates**: if the model decrease along the SQP step `p` is
positive, `⟪B p, p⟫ ≥ 0`, `η < 1` and `f`, `c i` are differentiable at `x`, then all small steps
satisfy the sufficient decrease condition. -/
theorem IsSQPStep.exists_forall_sqpSufficientDecrease {B : H →L[ℝ] H} {x p : H} {l : ι → ℝ}
    (h : IsSQPStep E (f' x) B (fun i ↦ c i x) (fun i ↦ c' i x) p l)
    (hf : HasGradientAt f (f' x) x) (hc : ∀ i, HasGradientAt (c i) (c' i x) x)
    (hB : 0 ≤ ⟪B p, p⟫_ℝ) (hμ : 0 ≤ μ) (hη : η < 1)
    (hΔ : 0 < l1PenaltyModel E f f' c c' μ B x 0 - l1PenaltyModel E f f' c c' μ B x p) :
    ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → SQPSufficientDecrease E f f' c c' η μ B x p t := by
  have hline : ∀ {g : H → ℝ} {v : H}, HasGradientAt g v x →
      (fun t : ℝ ↦ |g (x + t • p) - g x - t * ⟪v, p⟫_ℝ|) =o[𝓝 0] fun t : ℝ ↦ t := fun hg ↦ by
    have := (hasDerivAt_iff_isLittleO.1 (HasGradientAt.hasDerivAt_apply_add_smul (p := p) (t := 0)
      (by simpa using hg))).norm_left
    simpa using this
  have herr : (fun t : ℝ ↦ |f (x + t • p) - f x - t * ⟪f' x, p⟫_ℝ| +
      μ * ∑ i, |c i (x + t • p) - c i x - t * ⟪c' i x, p⟫_ℝ|) =o[𝓝 0] fun t : ℝ ↦ t :=
    (hline hf).add ((IsLittleO.fun_sum fun i _ ↦ hline (hc i)).const_mul_left μ)
  set Δ := l1PenaltyModel E f f' c c' μ B x 0 - l1PenaltyModel E f f' c c' μ B x p with hΔdef
  have hε : 0 < (1 - η) * Δ := mul_pos (by linarith) hΔ
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (herr.def hε)
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, fun t ht0 htδ ↦ ?_⟩
  have h1 := hb (y := t) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    linarith [htδ.trans (min_le_left _ _)])
  rw [Real.norm_eq_abs, Real.norm_of_nonneg ht0.le] at h1
  have h2 := (le_abs_self _).trans h1
  have h3 := h.l1Penalty_le (f := f) hμ ht0.le (htδ.trans (min_le_right _ _)) (x + t • p)
  have h4 := h.l1PenaltyModel_sub_eq (f := f) (μ := μ)
  rw [← hΔdef] at h4
  have h5 : t * (⟪f' x, p⟫_ℝ - μ * l1Infeasibility E c x) ≤ t * -Δ :=
    mul_le_mul_of_nonneg_left (by linarith) ht0.le
  unfold SQPSufficientDecrease
  rw [← hΔdef]
  linarith

/-- **One step of the line search exists**: for an SQP step `p` with multiplier `l`,
`‖l‖∞ ≤ μ`, `⟪B p, p⟫ > 0` if `p ≠ 0`, `η < 1` and `f`, `c i` differentiable at `x`, backtracking
from the unit step by the factor `τ ∈ (0, 1)` ends with an `α` as in
`ConvexAnalysis.IsLineSearchSQPRun`. -/
theorem IsSQPStep.exists_backtracking {B : H →L[ℝ] H} {x p : H} {l : ι → ℝ}
    (h : IsSQPStep E (f' x) B (fun i ↦ c i x) (fun i ↦ c' i x) p l)
    (hf : HasGradientAt f (f' x) x) (hc : ∀ i, HasGradientAt (c i) (c' i x) x)
    (hB : p ≠ 0 → 0 < ⟪B p, p⟫_ℝ) (hμ : ‖l‖ ≤ μ) (hη : η < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ α, 0 < α ∧ α ≤ 1 ∧ SQPSufficientDecrease E f f' c c' η μ B x p α ∧
      (α = 1 ∨ ∃ α', α < α' ∧ α' ≤ 1 ∧ τ * α' ≤ α ∧
        ¬SQPSufficientDecrease E f f' c c' η μ B x p α') := by
  have hacc : ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → SQPSufficientDecrease E f f' c c' η μ B x p t := by
    by_cases hp : p = 0
    · exact ⟨1, one_pos, fun t _ _ ↦ by simp [SQPSufficientDecrease, hp]⟩
    · refine h.exists_forall_sqpSufficientDecrease hf hc (hB hp).le ((norm_nonneg _).trans hμ) hη ?_
      have h1 := h.le_l1PenaltyModel_sub (f := f) (μ := μ)
      have h2 : 0 ≤ (μ - ‖l‖) * l1Infeasibility E c x :=
        mul_nonneg (by linarith) l1Infeasibility_nonneg
      linarith [hB hp]
  obtain ⟨δ, hδ, hδ'⟩ := hacc
  obtain ⟨h1, h2, h3⟩ := backtrack_spec one_pos hτ0 hτ1 hδ hδ'
  refine ⟨_, (lt_min one_pos (mul_pos hτ0 hδ)).trans_le h2, h3, h1, ?_⟩
  exact (backtrack_eq_or_exists _ one_pos hτ0 hτ1).imp_right
    fun ⟨t, ht1, ht2, ht3, ht4⟩ ↦ ⟨t, ht1, ht2, ht3.le, ht4⟩

/-- **Runs of the line search SQP method exist**, with Hessians that may depend on the history: the
method carries a state `s` with the iterate `X s`, the Hessian `Bm s`, the step `P s` and the
multiplier `L s`, and `U s α` is the state after the step `α`. A state can hold a quasi-Newton
matrix or a multiplier estimate `λ k` for `∇²ₓₓL(x k, λ k)`. On a set `I` of states that the method
does not leave, let `(P s, L s)` be a KKT point of the subproblem (18.11) with `‖L s‖∞ ≤ μ` and
`⟪Bm s (P s), P s⟫ > 0` if `P s ≠ 0`, and let `f`, `c i` be differentiable at `X s`. Then for
`η < 1` and `τ ∈ (0, 1)` the method runs from every state in `I`, with backtracking by the factor
`τ`. The positivity makes the model decrease positive also at points with `h(x) = 0` or
`‖L s‖∞ = μ`. -/
theorem exists_isLineSearchSQPRun_of_state {S : Type*} {I : Set S} {X P : S → H}
    {Bm : S → H →L[ℝ] H} {L : S → ι → ℝ} {U : S → ℝ → S}
    (hU : ∀ s ∈ I, ∀ α, 0 < α → α ≤ 1 → U s α ∈ I ∧ X (U s α) = X s + α • P s)
    (hstep : ∀ s ∈ I,
      IsSQPStep E (f' (X s)) (Bm s) (fun i ↦ c i (X s)) (fun i ↦ c' i (X s)) (P s) (L s))
    (hf : ∀ s ∈ I, HasGradientAt f (f' (X s)) (X s))
    (hc : ∀ i, ∀ s ∈ I, HasGradientAt (c i) (c' i (X s)) (X s))
    (hB : ∀ s ∈ I, P s ≠ 0 → 0 < ⟪Bm s (P s), P s⟫_ℝ) (hμ : ∀ s ∈ I, ‖L s‖ ≤ μ) (hη : η < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {s₀ : S} (hs₀ : s₀ ∈ I) :
    ∃ (s : ℕ → S) (α : ℕ → ℝ), s 0 = s₀ ∧ (∀ k, s k ∈ I) ∧ (∀ k, s (k + 1) = U (s k) (α k)) ∧
      IsLineSearchSQPRun E f f' c c' η τ μ (fun k ↦ Bm (s k)) (fun k ↦ X (s k))
        (fun k ↦ P (s k)) (fun k ↦ L (s k)) α := by
  have hex : ∀ s : I, ∃ α, 0 < α ∧ α ≤ 1 ∧
      SQPSufficientDecrease E f f' c c' η μ (Bm s) (X s) (P s) α ∧
      (α = 1 ∨ ∃ α', α < α' ∧ α' ≤ 1 ∧ τ * α' ≤ α ∧
        ¬SQPSufficientDecrease E f f' c c' η μ (Bm s) (X s) (P s) α') := fun s ↦
    (hstep s s.2).exists_backtracking (hf s s.2) (fun i ↦ hc i s s.2) (hB s s.2) (hμ s s.2) hη
      hτ0 hτ1
  choose A hA0 hA1 hA hAb using hex
  set s : ℕ → I := fun k ↦ (fun s : I ↦ ⟨U s (A s), (hU s s.2 _ (hA0 s) (hA1 s)).1⟩)^[k] ⟨s₀, hs₀⟩
    with hs
  have hsucc : ∀ k, (s (k + 1) : S) = U (s k) (A (s k)) := fun k ↦ by
    simp only [hs, Function.iterate_succ_apply']
  exact ⟨fun k ↦ s k, fun k ↦ A (s k), rfl, fun k ↦ (s k).2, hsucc,
    fun k ↦ hstep _ (s k).2, fun k ↦ hA0 _, fun k ↦ hA1 _, fun k ↦ hA _, fun k ↦ hAb _,
    fun k ↦ (congrArg X (hsucc k)).trans (hU _ (s k).2 _ (hA0 _) (hA1 _)).2⟩

/-- **Runs of the line search SQP method exist** for Hessians `Bm y` that depend only on the current
iterate `y`: the special case of `ConvexAnalysis.exists_isLineSearchSQPRun_of_state` in which the
state is the iterate and the hypotheses hold on all of `H`: every subproblem (18.11) has a KKT point
`(P y, L y)` with `‖L y‖∞ ≤ μ`, `⟪Bm y (P y), P y⟫ > 0` if `P y ≠ 0`, and `f`, `c i` are
differentiable. -/
theorem exists_isLineSearchSQPRun {Bm : H → H →L[ℝ] H} {P : H → H} {L : H → ι → ℝ}
    (hstep : ∀ y, IsSQPStep E (f' y) (Bm y) (fun i ↦ c i y) (fun i ↦ c' i y) (P y) (L y))
    (hf : ∀ y, HasGradientAt f (f' y) y) (hc : ∀ i y, HasGradientAt (c i) (c' i y) y)
    (hB : ∀ y, P y ≠ 0 → 0 < ⟪Bm y (P y), P y⟫_ℝ) (hμ : ∀ y, ‖L y‖ ≤ μ) (hη : η < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (x₀ : H) :
    ∃ (x : ℕ → H) (α : ℕ → ℝ), x 0 = x₀ ∧
      IsLineSearchSQPRun E f f' c c' η τ μ (fun k ↦ Bm (x k)) x (fun k ↦ P (x k))
        (fun k ↦ L (x k)) α := by
  obtain ⟨x, α, h0, -, -, h⟩ := exists_isLineSearchSQPRun_of_state (I := univ) (X := id)
    (U := fun y α ↦ y + α • P y) (fun _ _ _ _ _ ↦ ⟨mem_univ _, rfl⟩) (fun y _ ↦ hstep y)
    (fun y _ ↦ hf y) (fun i y _ ↦ hc i y) (fun y _ ↦ hB y) (fun y _ ↦ hμ y) hη hτ0 hτ1
    (mem_univ x₀)
  exact ⟨x, α, h0, h⟩

end Existence

/-! ### Arbitrarily small contraction factors -/

section Counterexample

/-- **With the backtracking rule printed in [NW, Algorithm 18.3][NW] the conclusion of
[NW, Theorem 18.3][NW] fails**: the rule resets `α` to `τ_α α` for some `τ_α ∈ (0, τ]`, without the
lower bound on the factors that NW require in Section 3.1. For every `η, τ ∈ (0, 1)`: the
problem `min y² / 2` subject to `y + 7 ≥ 0` on `ℝ`, `B k = 1/4`, `μ = 1`, and iterates
`x k = 1 + τ / 2 ^ k`. The steps are `p k = -4 x k` with multiplier `0`, so `μ ≥ ‖λ k‖∞ + 1`;
`x k` and `x k + p k` lie in `[-6, 2]`; the unit step is rejected, and the first reduced trial step
`α k ∈ (0, τ]` is accepted. The iterates converge to `1`, which is not a KKT point (the solution is
`0`). -/
theorem exists_sqp_tendsto_forall_not_isKKTPoint {η τ : ℝ} (hη0 : 0 < η) (hη : η < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ x p α : ℕ → ℝ,
      (∀ k, IsSQPStep (∅ : Set Unit) (x k) ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
          (fun _ ↦ x k + 7) (fun _ ↦ 1) (p k) (fun _ ↦ 0) ∧
        ¬SQPSufficientDecrease (∅ : Set Unit) (fun y ↦ y ^ 2 / 2) (fun y ↦ y) (fun _ y ↦ y + 7)
          (fun _ _ ↦ 1) η 1 ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (x k) (p k) 1 ∧
        0 < α k ∧ α k ≤ τ ∧
        SQPSufficientDecrease (∅ : Set Unit) (fun y ↦ y ^ 2 / 2) (fun y ↦ y) (fun _ y ↦ y + 7)
          (fun _ _ ↦ 1) η 1 ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (x k) (p k) (α k) ∧
        x (k + 1) = x k + α k • p k ∧ x k ∈ Icc (-6) 2 ∧ x k + p k ∈ Icc (-6) 2) ∧
      Tendsto x atTop (𝓝 1) ∧
      ∀ lam, ¬IsKKTPoint (∅ : Set Unit) (fun y : ℝ ↦ y ^ 2 / 2) (fun _ y ↦ y + 7) 1 lam := by
  have hin : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by simp [mul_comm]
  set s : ℕ → ℝ := fun k ↦ τ * (1 / 2) ^ k with hs
  have hs0 : ∀ k, 0 < s k := fun k ↦ by positivity
  have hs1 : ∀ k, s k ≤ τ := fun k ↦
    mul_le_of_le_one_right hτ0.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hsucc : ∀ k, s (k + 1) = s k / 2 := fun k ↦ by simp only [hs, pow_succ]; ring
  set x : ℕ → ℝ := fun k ↦ 1 + s k with hx
  have hx0 : ∀ k, 0 < x k := fun k ↦ by linarith [hs0 k]
  set α : ℕ → ℝ := fun k ↦ s k / (8 * x k) with hα
  have hαx : ∀ k, α k * x k = s k / 8 := fun k ↦ by
    have := (hx0 k).ne'
    simp only [hα]
    field_simp
  have hα0 : ∀ k, 0 < α k := fun k ↦ div_pos (hs0 k) (by linarith [hx0 k])
  have hα1 : ∀ k, α k ≤ s k / 8 := fun k ↦ by nlinarith [hαx k, hα0 k, hs0 k]
  have hstep : ∀ k, IsSQPStep (∅ : Set Unit) (x k) ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (fun _ ↦ x k + 7) (fun _ ↦ 1) (-4 * x k) (fun _ ↦ 0) := fun k ↦ by
    refine ⟨by simp, fun i _ ↦ ?_, ?_, by simp, by simp⟩
    · simp only [hin, one_mul]
      linarith [hs1 k]
    · simp
  have hinf : ∀ y : ℝ, -7 ≤ y →
      l1Infeasibility (∅ : Set Unit) (fun (_ : Unit) (y : ℝ) ↦ y + 7) y = 0 := fun y hy ↦
    l1Infeasibility_eq_zero_iff.2 ⟨by simp, fun _ _ ↦ show 0 ≤ y + 7 by linarith⟩
  have hmod : ∀ k, l1PenaltyModel (∅ : Set Unit) (fun y : ℝ ↦ y ^ 2 / 2) (fun y ↦ y)
      (fun _ y ↦ y + 7) (fun _ _ ↦ 1) 1 ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (x k) 0 -
      l1PenaltyModel (∅ : Set Unit) (fun y : ℝ ↦ y ^ 2 / 2) (fun y ↦ y)
      (fun _ y ↦ y + 7) (fun _ _ ↦ 1) 1 ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (x k)
        (-4 * x k) = 2 * x k ^ 2 := fun k ↦ by
    have h1 : IsSQPStep (∅ : Set Unit) ((fun y : ℝ ↦ y) (x k))
      ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (fun i ↦ (fun (_ : Unit) (y : ℝ) ↦ y + 7) i (x k))
      (fun i ↦ (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℝ)) i (x k)) (-4 * x k) (fun _ ↦ 0) := hstep k
    rw [h1.l1PenaltyModel_sub_eq, hinf _ (by linarith [hx0 k])]
    simp only [hin, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  refine ⟨x, fun k ↦ -4 * x k, α, fun k ↦ ⟨hstep k, ?_, hα0 k, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold SQPSufficientDecrease
    have h1 : x k + (1 : ℝ) • (-4 * x k) = -3 * x k := by
      rw [smul_eq_mul]
      ring
    rw [hmod, h1, l1Penalty, l1Penalty, hinf (x k) (by linarith [hx0 k]),
      hinf (-3 * x k) (by linarith [hs1 k]), not_le]
    nlinarith [mul_pos hη0 (pow_pos (hx0 k) 2), pow_pos (hx0 k) 2]
  · linarith [hα1 k, hs1 k, hs0 k]
  · unfold SQPSufficientDecrease
    have h1 : x k + α k • (-4 * x k) = x k - s k / 2 := by
      rw [smul_eq_mul]
      linarith [hαx k]
    rw [hmod, h1, l1Penalty, l1Penalty, hinf (x k) (by linarith [hx0 k]),
      hinf (x k - s k / 2) (by linarith [hs1 k, hs0 k])]
    · have h2 : η * α k * (2 * x k ^ 2) = η * (s k * x k) / 4 := by
        calc η * α k * (2 * x k ^ 2) = 2 * η * x k * (α k * x k) := by ring
          _ = _ := by rw [hαx]; ring
      rw [h2]
      have h3 : η * (s k * x k) ≤ s k * x k :=
        mul_le_of_le_one_left (mul_pos (hs0 k) (hx0 k)).le hη.le
      have h4 : s k * s k ≤ s k * x k :=
        mul_le_mul_of_nonneg_left (by simp only [hx]; linarith) (hs0 k).le
      nlinarith
  · rw [smul_eq_mul]
    have := hαx k
    simp only [hx, hsucc] at this ⊢
    linarith
  · exact ⟨by linarith [hx0 k], by linarith [hs1 k]⟩
  · constructor <;> linarith [hs1 k, hx0 k]
  · have h1 : Tendsto s atTop (𝓝 (τ * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul τ
    simpa using h1.const_add 1
  · intro lam h
    have h1 := h.complementary ()
    have h2 : lam () = 0 := by
      norm_num at h1
      exact h1
    have h3 := h.gradient_eq
    have h4 : HasGradientAt (fun y : ℝ ↦ y ^ 2 / 2) 1 1 := by
      rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_hasDerivAt]
      convert (hasDerivAt_pow 2 (1 : ℝ)).div_const 2 using 1
      simp [InnerProductSpace.toDual_apply_apply]
    rw [h4.gradient] at h3
    simp [h2] at h3

end Counterexample

end ConvexAnalysis
