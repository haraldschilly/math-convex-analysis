/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.SQP

/-!
# Quadratic programming

The quadratic program [NW, (16.1)][NW]: minimize `q x = ⟪G x, x⟫ / 2 + ⟪c, x⟫` (the model
`ConvexAnalysis.quadraticModel 0 c G`) over `x` in a real inner product space `H`, subject to
`⟪a i, x⟫ = b i` for `i ∈ E` and `⟪a i, x⟫ ≥ b i` for the other indices `i : ι`. This file has
its optimality conditions and the pieces of the active-set method of [NW, Section 16.5][NW]: the
equality-constrained subproblem (16.39) for a working set `W`, the theorems on dropping a
constraint and on descent, and the step length (16.41) with blocking constraints. The method
itself is in `ConvexAnalysis.ActiveSetMethod`.

## Main definitions

* `ConvexAnalysis.qpFeasibleSet E a b`: the feasible set of [NW, (16.1)][NW].
* `ConvexAnalysis.IsQPKKTPoint E G c a b x λ`: the KKT conditions [NW, (16.37)][NW], with
  multipliers on all indices and complementarity in place of the active set.
* `ConvexAnalysis.workingNullSpace a W`: the vectors `p` with `⟪a i, p⟫ = 0` for `i ∈ W`.
* `ConvexAnalysis.IsEQPSolution G c a W x p`: `p` is a global solution of the subproblem
  [NW, (16.39)][NW], `min ⟪G p, p⟫ / 2 + ⟪G x + c, p⟫` s.t. `⟪a i, p⟫ = 0` for `i ∈ W`.
* `ConvexAnalysis.IsQPStepLength a b W x p α`: `α` is the step length [NW, (16.41)][NW];
  `ConvexAnalysis.IsBlockingConstraint a b W x p α i`: `i` is a blocking constraint.

## Main statements

* `ConvexAnalysis.IsQPKKTPoint.isMinOn`, `ConvexAnalysis.IsQPKKTPoint.eq_of_quadraticModel_le`:
  **[NW, Theorem 16.4][NW]**, for positive semidefinite symmetric `G` a KKT point is a global
  solution, the unique one for positive definite `G`.
* `ConvexAnalysis.quadraticModel_sub_le_sum_mul`: the **duality gap**, for positive
  semidefinite `G`, stationarity `G x + c = ∑ i, λ i • a i` and `λ i ≥ 0` on the inequality
  constraints, `q x - q y ≤ ∑ i, λ i (⟪a i, x⟫ - b i)` for every feasible `y`.
* `ConvexAnalysis.IsLocalMinOn.exists_isQPKKTPoint`: the KKT conditions are necessary for a local
  solution, for every symmetric `G`; `ConvexAnalysis.isMinOn_qpFeasibleSet_iff`: for positive
  semidefinite `G` the global solutions are the KKT points.
* `ConvexAnalysis.isEQPSolution_iff`: `p` solves (16.39) iff it is feasible, has multipliers
  `∑ i ∈ W, μ i • a i = G x + c + G p`, and `G` is positive semidefinite on the null space;
  `ConvexAnalysis.exists_isEQPSolution`: in finite dimension, for linearly independent working
  normals and `G` positive definite on the null space, (16.39) has a solution (through
  [NW, Lemma 16.1, Theorem 16.2][NW]), and it is unique (`ConvexAnalysis.IsEQPSolution.unique`).
* `ConvexAnalysis.isEQPSolution_zero_iff`: `0` solves (16.39) iff `x` minimizes `q` on the
  working affine set `x + workingNullSpace a W`.
* `ConvexAnalysis.inner_pos_of_isEQPSolution_erase`: **[NW, Theorem 16.5][NW] without the
  second-order sufficient condition**: if `x` has multipliers `λ` for the working set `W`
  (16.42), `G x + c = ∑ i ∈ W, λ i • a i`, the working normals are linearly independent,
  `λ j < 0`, and `p` is any solution of the subproblem (16.43) without `j`, then `⟪a j, p⟫ > 0`,
  `p` is a descent direction, and the model value of `p` is negative;
  `ConvexAnalysis.inner_nonneg_of_isEQPSolution_erase`: the first part of
  [NW, Theorem 16.5][NW], `⟪a j, p⟫ ≥ 0`, needs no linear independence.
* `ConvexAnalysis.IsEQPSolution.strictAntiOn`: **[NW, Theorem 16.6][NW]**, if `p` solves (16.39)
  and `0` does not, `q` decreases strictly along `x + t p` on all of `[0, 1]` (not only for small
  steps);
  `ConvexAnalysis.IsEQPSolution.strictAntiOn_of_pos`: [NW]'s form, for `p ≠ 0` and `G` positive
  definite on the null space.
* `ConvexAnalysis.exists_isQPStepLength`, `ConvexAnalysis.IsQPStepLength.add_smul_mem`,
  `ConvexAnalysis.IsQPStepLength.isGreatest`: the step length (16.41) exists, keeps `x + α p`
  feasible, and is the largest `t ∈ [0, 1]` with `x + t p` feasible.
* `ConvexAnalysis.IsBlockingConstraint.notMem_span`,
  `ConvexAnalysis.IsBlockingConstraint.linearIndepOn_insert`: **[NW, Exercise 16.18][NW]**, the
  normal of a blocking constraint is not in the span of the working normals, so adding it keeps
  them linearly independent.

## Implementation notes

`G : H →L[ℝ] H` is symmetric (`(G : H →ₗ[ℝ] H).IsSymmetric`); positive semidefiniteness and
definiteness are written out as hypotheses. `E` is a `Set ι` of equality constraints and every
other index is an inequality constraint; working sets are `Finset ι`, and linear independence of
the working normals is `LinearIndepOn ℝ a W`. Most results hold in any real inner product space;
existence of solutions of (16.39) uses finite dimension (`ProperSpace H`). [NW]'s KKT conditions
put multipliers only on the active set `A(x)`; `ConvexAnalysis.IsQPKKTPoint` puts them on all
indices with complementarity, and `ConvexAnalysis.isQPKKTPoint_iff_isKKTPoint` relates it to
`ConvexAnalysis.IsKKTPoint` of `ConvexAnalysis.NonlinearProgramming`. Necessity comes from the
linear constraint qualification there ([NW, Lemma 12.7][NW]).

[NW, Lemma 16.1][NW] and [NW, Theorem 16.2][NW] (nonsingularity of the KKT matrix and the
solution of the equality-constrained QP) are `ConvexAnalysis.isInvertible_kktMatrix` and
`ConvexAnalysis.isMinOn_quadraticModel_of_kktMatrix` in `ConvexAnalysis.SQP`;
`ConvexAnalysis.exists_isEQPSolution` applies them to the working constraints.

A solution of (16.39) is a global minimizer (`ConvexAnalysis.IsEQPSolution`). For positive
semidefinite `G` it need not be unique, so the test of the active-set method is "`0` solves
(16.39)", that is, `x` minimizes `q` on the working affine set, and not "`p = 0`": a solution
`p ≠ 0` may exist when `0` solves (16.39) as well. `ConvexAnalysis.exists_isEQPSolution` assumes
linearly independent working normals, as [NW, Lemma 16.1][NW] does; existence holds without
them, but the proof goes through the KKT matrix. `ConvexAnalysis.IsEQPSolution.unique` needs no
rank condition.

[NW, Theorem 16.5][NW] assumes that `p` satisfies the second-order sufficient conditions for
(16.43) to conclude `⟪a j, p⟫ > 0`; [NW]'s proof uses them only to get `⟪G p, p⟫ > 0`. Any
solution `p` of (16.43) works: by linear independence and `λ j ≠ 0`, `0` does not solve (16.43)
(`ConvexAnalysis.not_isEQPSolution_zero_erase`), so the model value
`-⟪G p, p⟫ / 2` of `p` (`ConvexAnalysis.IsEQPSolution.quadraticModel_eq`) is negative, and
(16.46) gives `⟪a j, p⟫ > 0`. In [NW, Theorem 16.6][NW] the second-order conditions serve to show
that the model value of `p` is negative, which is the hypothesis here; [NW] conclude descent for
small steps, `ConvexAnalysis.IsEQPSolution.strictAntiOn` on all of `[0, 1]`, which the
termination argument uses for the actual step length.

Search of 2026-12-04: Mathlib has no quadratic programming, active-set method or KKT theory, and
no open Mathlib PR covers them (searched for quadratic programming, active set, working set,
KKT, Karush, Lagrange multipliers, convex quadratic, inertia, Sylvester's law of inertia); the
only KKT-related PR is about subgradients of the absolute value and the `ℓ¹` norm. optlib has
no quadratic programming. ReasBook's formalization of the quadratic programming chapter of
Sun–Yuan contains `sorry` in the active-set algorithm and its termination on its branch v4.30.0 and
is complete on its later branch `book/optimization-lean432` (no `sorry` by a text search on
2026-12-26), for positive semidefinite Hessians and with linear independence as a hypothesis;
nothing is adapted.

Not formalized: the inertia of the KKT matrix ([NW, Theorem 16.3][NW]), the Schur-complement
and null-space methods of Section 16.2, the projected conjugate gradient method of Section 16.3,
the gradient projection method of Section 16.7, and interior-point methods for quadratic programs
(Section 16.6).

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Sections
  16.1, 16.4 and 16.5.

## Tags

quadratic programming, KKT conditions, convex quadratic program, active set, working set,
blocking constraint, equality-constrained subproblem
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### The quadratic program and its optimality conditions -/

section Optimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}

/-- The **feasible set** of the quadratic program [NW, (16.1)][NW]:
`⟪a i, x⟫ = b i` for `i ∈ E` and `⟪a i, x⟫ ≥ b i` for the other indices. -/
def qpFeasibleSet (E : Set ι) (a : ι → H) (b : ι → ℝ) : Set H :=
  {x | (∀ i ∈ E, ⟪a i, x⟫_ℝ = b i) ∧ ∀ i ∉ E, b i ≤ ⟪a i, x⟫_ℝ}

variable {E : Set ι} {G : H →L[ℝ] H} {c : H} {a : ι → H} {b : ι → ℝ} {x y : H}

/-- The feasible set of the quadratic program is that of `ConvexAnalysis.NonlinearProgramming`
for the constraints `c i y = ⟪a i, y⟫ - b i`. -/
theorem qpFeasibleSet_eq_feasibleSet :
    qpFeasibleSet E a b = feasibleSet E fun i y ↦ ⟪a i, y⟫_ℝ - b i := by
  ext y
  simp [qpFeasibleSet, feasibleSet, sub_eq_zero, sub_nonneg]

/-- The feasible set of the quadratic program is convex. -/
theorem convex_qpFeasibleSet : Convex ℝ (qpFeasibleSet E a b) := by
  intro y hy z hz s t hs ht hst
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [inner_add_right, inner_smul_right, inner_smul_right, hy.1 i hi, hz.1 i hi,
      ← add_mul, hst, one_mul]
  · rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hb : b i = s * b i + t * b i := by rw [← add_mul, hst, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hy.2 i hi) hs, mul_le_mul_of_nonneg_left (hz.2 i hi) ht]

/-- The objective `q x = ⟪G x, x⟫ / 2 + ⟪c, x⟫` of [NW, (16.1a)][NW] is the model
`ConvexAnalysis.quadraticModel 0 c G`; for symmetric `G` its expansion at `x` is
`q (x + v) = q x + ⟪G x + c, v⟫ + ⟪G v, v⟫ / 2`, the objective of the subproblem (16.39) with
`g = G x + c` [NW, Section 16.5][NW]. -/
theorem quadraticModel_add_eq (hGs : (G : H →ₗ[ℝ] H).IsSymmetric) (x v : H) :
    quadraticModel 0 c G (x + v) = quadraticModel 0 c G x + quadraticModel 0 (G x + c) G v := by
  rw [quadraticModel_add hGs]
  simp only [quadraticModel, add_comm c]
  ring

/-- The **KKT conditions of the quadratic program** [NW, (16.37)][NW]: `x` is feasible,
`G x + c = ∑ i, λ i • a i` (16.37a), `λ i ≥ 0` for the inequality constraints (16.37d), and
`λ i (⟪a i, x⟫ - b i) = 0` for all `i`, so that `λ` vanishes outside the active set as in
(16.37), where only the active indices carry multipliers. -/
structure IsQPKKTPoint [Fintype ι] (E : Set ι) (G : H →L[ℝ] H) (c : H) (a : ι → H)
    (b : ι → ℝ) (x : H) (lam : ι → ℝ) : Prop where
  /-- `x` is feasible. -/
  mem_qpFeasibleSet : x ∈ qpFeasibleSet E a b
  /-- Stationarity (16.37a). -/
  sum_eq : ∑ i, lam i • a i = G x + c
  /-- The multipliers of the inequality constraints are nonnegative (16.37d). -/
  nonneg : ∀ i ∉ E, 0 ≤ lam i
  /-- Complementary slackness. -/
  complementary : ∀ i, lam i * (⟪a i, x⟫_ℝ - b i) = 0

variable [Fintype ι] {lam : ι → ℝ}

/-- The KKT conditions of the quadratic program are those of
`ConvexAnalysis.NonlinearProgramming` for the objective `ConvexAnalysis.quadraticModel 0 c G`
and the constraints `⟪a i, y⟫ - b i`, for symmetric `G`. -/
theorem isQPKKTPoint_iff_isKKTPoint [CompleteSpace H] (hGs : (G : H →ₗ[ℝ] H).IsSymmetric) :
    IsQPKKTPoint E G c a b x lam ↔
      IsKKTPoint E (quadraticModel 0 c G) (fun i y ↦ ⟪a i, y⟫_ℝ - b i) x lam := by
  have hgr : ∀ i, gradient (fun y ↦ ⟪a i, y⟫_ℝ - b i) x = a i := fun i ↦
    (hasGradientAt_of_forall_eq_inner_add (g := fun y ↦ ⟪a i, y⟫_ℝ - b i) (a := a i)
      (b := -b i) (fun y ↦ sub_eq_add_neg _ _) x).gradient
  have hgf : gradient (quadraticModel 0 c G) x = G x + c := by
    rw [(hasGradientAt_quadraticModel hGs x).gradient, add_comm]
  constructor
  · intro h
    refine ⟨?_, by simp [hgf, hgr, h.sum_eq], h.nonneg, h.complementary⟩
    rw [← qpFeasibleSet_eq_feasibleSet]
    exact h.mem_qpFeasibleSet
  · intro h
    refine ⟨?_, ?_, h.nonneg, h.complementary⟩
    · rw [qpFeasibleSet_eq_feasibleSet]
      exact h.mem_feasibleSet
    have := h.gradient_eq
    simp only [hgf, hgr] at this
    exact this.symm

/-- The inequality (16.38) of [NW]: at a KKT point `x`, `⟪G x + c, y - x⟫ ≥ 0` for every
feasible `y`. -/
theorem IsQPKKTPoint.inner_nonneg (h : IsQPKKTPoint E G c a b x lam)
    (hy : y ∈ qpFeasibleSet E a b) : 0 ≤ ⟪G x + c, y - x⟫_ℝ := by
  rw [← h.sum_eq, sum_inner]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [inner_smul_left, inner_sub_right, RCLike.conj_to_real]
  by_cases hi : i ∈ E
  · rw [hy.1 i hi, h.mem_qpFeasibleSet.1 i hi, sub_self, mul_zero]
  rcases mul_eq_zero.1 (h.complementary i) with h0 | h0
  · rw [h0, zero_mul]
  · exact mul_nonneg (h.nonneg i hi) (by linarith [hy.2 i hi])

/-- The expansion `q y = q x + ⟪G x + c, y - x⟫ + ⟪G (y - x), y - x⟫ / 2` used in the proof of
[NW, Theorem 16.4][NW]. -/
theorem quadraticModel_eq_add_sub (hGs : (G : H →ₗ[ℝ] H).IsSymmetric) (x y : H) :
    quadraticModel 0 c G y =
      quadraticModel 0 c G x + ⟪G x + c, y - x⟫_ℝ + ⟪G (y - x), y - x⟫_ℝ / 2 := by
  have := quadraticModel_add_eq (c := c) hGs x (y - x)
  rw [add_sub_cancel] at this
  rw [this]
  simp only [quadraticModel]
  ring

/-- **The duality gap of a quadratic program**: for positive semidefinite symmetric `G`, if `x`
and `λ` satisfy stationarity `∑ i, λ i • a i = G x + c` (16.37a) and `λ i ≥ 0` for the inequality
constraints (16.37d), then `q x - q y ≤ ∑ i, λ i (⟪a i, x⟫ - b i)` for every feasible `y`; `x`
need not be feasible. Under complementary slackness the right side is `0`
([NW, Theorem 16.4][NW]). -/
theorem quadraticModel_sub_le_sum_mul (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (hG : ∀ w, 0 ≤ ⟪G w, w⟫_ℝ) (hsum : ∑ i, lam i • a i = G x + c) (hnn : ∀ i ∉ E, 0 ≤ lam i)
    (hy : y ∈ qpFeasibleSet E a b) :
    quadraticModel 0 c G x - quadraticModel 0 c G y ≤ ∑ i, lam i * (⟪a i, x⟫_ℝ - b i) := by
  have h1 : ∀ i, lam i * (⟪a i, x⟫_ℝ - b i) + ⟪lam i • a i, y - x⟫_ℝ =
      lam i * (⟪a i, y⟫_ℝ - b i) := fun i ↦ by
    rw [inner_smul_left, inner_sub_right, RCLike.conj_to_real]
    ring
  have h2 : 0 ≤ ∑ i, (lam i * (⟪a i, x⟫_ℝ - b i) + ⟪lam i • a i, y - x⟫_ℝ) := by
    simp_rw [h1]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hi : i ∈ E
    · rw [hy.1 i hi, sub_self, mul_zero]
    · exact mul_nonneg (hnn i hi) (by linarith [hy.2 i hi])
  rw [Finset.sum_add_distrib, ← sum_inner, hsum] at h2
  rw [quadraticModel_eq_add_sub hGs x y]
  linarith [hG (y - x)]

/-- **[NW, Theorem 16.4][NW]**: for positive semidefinite symmetric `G`, a KKT point of the
quadratic program is a global solution. -/
theorem IsQPKKTPoint.isMinOn (h : IsQPKKTPoint E G c a b x lam)
    (hGs : (G : H →ₗ[ℝ] H).IsSymmetric) (hG : ∀ w, 0 ≤ ⟪G w, w⟫_ℝ) :
    IsMinOn (quadraticModel 0 c G) (qpFeasibleSet E a b) x := by
  refine isMinOn_iff.2 fun y hy ↦ ?_
  have := quadraticModel_sub_le_sum_mul hGs hG h.sum_eq h.nonneg hy
  simp only [h.complementary, Finset.sum_const_zero] at this
  linarith

/-- **[NW, Theorem 16.4][NW], uniqueness**: for positive definite symmetric `G`, a KKT point is
the unique global solution: a feasible `y` with `q y ≤ q x` is `x`. -/
theorem IsQPKKTPoint.eq_of_quadraticModel_le (h : IsQPKKTPoint E G c a b x lam)
    (hGs : (G : H →ₗ[ℝ] H).IsSymmetric) (hG : ∀ w, w ≠ 0 → 0 < ⟪G w, w⟫_ℝ)
    (hy : y ∈ qpFeasibleSet E a b) (hle : quadraticModel 0 c G y ≤ quadraticModel 0 c G x) :
    y = x := by
  by_contra hne
  rw [quadraticModel_eq_add_sub hGs x y] at hle
  linarith [h.inner_nonneg hy, hG (y - x) (sub_ne_zero.2 hne)]

/-- **The KKT conditions are necessary** [NW, Section 16.4][NW]: a local solution of the
quadratic program, for any symmetric `G`, is a KKT point. The constraints are affine, so no
constraint qualification is needed ([NW, Lemma 12.7][NW],
`ConvexAnalysis.IsLocalMinOn.exists_isKKTPoint_of_linearCQAt`). -/
theorem IsLocalMinOn.exists_isQPKKTPoint [CompleteSpace H] (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (h : IsLocalMinOn (quadraticModel 0 c G) (qpFeasibleSet E a b) x)
    (hx : x ∈ qpFeasibleSet E a b) : ∃ lam, IsQPKKTPoint E G c a b x lam := by
  rw [qpFeasibleSet_eq_feasibleSet] at h hx
  obtain ⟨lam, hlam⟩ := IsLocalMinOn.exists_isKKTPoint_of_linearCQAt h hx
    (hasGradientAt_quadraticModel hGs x).differentiableAt
    (fun i _ ↦ ⟨a i, -b i, fun y ↦ sub_eq_add_neg _ _⟩) (fun i _ ↦ by fun_prop)
  exact ⟨lam, (isQPKKTPoint_iff_isKKTPoint hGs).2 hlam⟩

/-- **Global solutions of a convex quadratic program are the KKT points** [NW, Section 16.4][NW]:
for positive semidefinite symmetric `G` and feasible `x`, `x` solves the quadratic program iff
the KKT conditions (16.37) hold for some multipliers. -/
theorem isMinOn_qpFeasibleSet_iff [CompleteSpace H] (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (hG : ∀ w, 0 ≤ ⟪G w, w⟫_ℝ) (hx : x ∈ qpFeasibleSet E a b) :
    IsMinOn (quadraticModel 0 c G) (qpFeasibleSet E a b) x ↔
      ∃ lam, IsQPKKTPoint E G c a b x lam :=
  ⟨fun h ↦ IsLocalMinOn.exists_isQPKKTPoint hGs h.isLocalMinOn hx,
    fun ⟨_, h⟩ ↦ h.isMinOn hGs hG⟩

end Optimality

/-! ### The equality-constrained subproblem -/

section Subproblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
  {G : H →L[ℝ] H} {c g : H} {a : ι → H} {W : Finset ι} {x p : H}

/-- A quadratic `t A + t² B / 2` that is nonnegative for all `t` has `A = 0` and `B ≥ 0`. -/
theorem eq_zero_and_nonneg_of_forall_mul_add_sq_nonneg {A B : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * A + t ^ 2 * B / 2) : A = 0 ∧ 0 ≤ B := by
  have hd := discrim_le_zero (a := B / 2) (b := A) (c := 0) fun t ↦ by
    have := h t
    linarith [show t * A + t ^ 2 * B / 2 = B / 2 * (t * t) + A * t + 0 by ring]
  have hA : A = 0 := by
    rw [discrim] at hd
    nlinarith [sq_nonneg A]
  refine ⟨hA, ?_⟩
  have := h 1
  rw [hA] at this
  linarith

/-- **Minimizers of a quadratic on a subspace** [NW, Section 16.1][NW]: for symmetric `G` and
`p ∈ V`, `p` minimizes `⟪g, ·⟫ + ⟪G ·, ·⟫ / 2` on the subspace `V` iff `g + G p ⊥ V` and `G` is
positive semidefinite on `V`. -/
theorem isMinOn_quadraticModel_submodule_iff (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    {V : Submodule ℝ H} (hp : p ∈ V) :
    IsMinOn (quadraticModel 0 g G) V p ↔
      (∀ v ∈ V, ⟪g + G p, v⟫_ℝ = 0) ∧ ∀ v ∈ V, 0 ≤ ⟪G v, v⟫_ℝ := by
  constructor
  · intro h
    have key : ∀ v ∈ V, ⟪g + G p, v⟫_ℝ = 0 ∧ 0 ≤ ⟪G v, v⟫_ℝ := fun v hv ↦
      eq_zero_and_nonneg_of_forall_mul_add_sq_nonneg fun t ↦ by
        have h1 := isMinOn_iff.1 h (p + t • v) (V.add_mem hp (V.smul_mem t hv))
        rw [quadraticModel_add hGs] at h1
        simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
        nlinarith
    exact ⟨fun v hv ↦ (key v hv).1, fun v hv ↦ (key v hv).2⟩
  · rintro ⟨h1, h2⟩
    refine isMinOn_iff.2 fun y hy ↦ ?_
    have := quadraticModel_add (c := 0) (g := g) hGs p (y - p)
    rw [add_sub_cancel, h1 _ (V.sub_mem hy hp)] at this
    linarith [h2 _ (V.sub_mem hy hp)]

/-- The **null space of the working constraints** `{p | ⟪a i, p⟫ = 0 for i ∈ W}`, the feasible
set of the subproblem (16.39) of [NW], as the orthogonal complement of the span of the
`a i`, `i ∈ W`. -/
noncomputable def workingNullSpace (a : ι → H) (W : Finset ι) : Submodule ℝ H :=
  (Submodule.span ℝ (a '' (W : Set ι)))ᗮ

/-- `p` lies in the null space of the working constraints iff `⟪a i, p⟫ = 0` for `i ∈ W`. -/
theorem mem_workingNullSpace : p ∈ workingNullSpace a W ↔ ∀ i ∈ W, ⟪a i, p⟫_ℝ = 0 := by
  rw [workingNullSpace, Submodule.mem_orthogonal]
  refine ⟨fun h i hi ↦ h _ (Submodule.subset_span ⟨i, hi, rfl⟩), fun h u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    exact h i hi
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul t u _ hu => rw [inner_smul_left, hu, mul_zero]

/-- **Vectors orthogonal to the null space are combinations of the working normals**: if
`⟪u, v⟫ = 0` for every `v` with `⟪a i, v⟫ = 0` (`i ∈ W`), then `u = ∑ i ∈ W, μ i • a i` (the span
is finite-dimensional, so it is its own double orthogonal complement). -/
theorem exists_sum_eq_of_forall_inner_eq_zero {u : H}
    (h : ∀ v ∈ workingNullSpace a W, ⟪u, v⟫_ℝ = 0) : ∃ μ : ι → ℝ, ∑ i ∈ W, μ i • a i = u := by
  set K := Submodule.span ℝ (a '' (W : Set ι))
  have : FiniteDimensional ℝ K :=
    FiniteDimensional.span_of_finite ℝ ((W.finite_toSet).image a)
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ _
  have hu : u ∈ Kᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [real_inner_comm]
    exact h v hv
  rw [Submodule.orthogonal_orthogonal] at hu
  exact (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 hu

/-- The combinations of the working normals are orthogonal to the null space. -/
theorem inner_sum_eq_zero (μ : ι → ℝ) (hp : p ∈ workingNullSpace a W) :
    ⟪∑ i ∈ W, μ i • a i, p⟫_ℝ = 0 := by
  rw [sum_inner]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [inner_smul_left, mem_workingNullSpace.1 hp i hi, mul_zero]

/-- `p` **solves the equality-constrained subproblem** (16.39) of [NW, Section 16.5][NW] at the
iterate `x` with working set `W`: `p` lies in the null space of the working constraints and
minimizes `⟪G x + c, p⟫ + ⟪G p, p⟫ / 2` there. -/
def IsEQPSolution (G : H →L[ℝ] H) (c : H) (a : ι → H) (W : Finset ι) (x p : H) : Prop :=
  p ∈ workingNullSpace a W ∧ IsMinOn (quadraticModel 0 (G x + c) G) (workingNullSpace a W) p

/-- **The first-order conditions of the subproblem** [NW, (16.5), (16.42)][NW]: for symmetric
`G`, `p` solves (16.39) iff `⟪a i, p⟫ = 0` on `W`, `G x + c + G p = ∑ i ∈ W, μ i • a i` for some
multipliers `μ`, and `G` is positive semidefinite on the null space. -/
theorem isEQPSolution_iff (hGs : (G : H →ₗ[ℝ] H).IsSymmetric) :
    IsEQPSolution G c a W x p ↔ p ∈ workingNullSpace a W ∧
      (∃ μ : ι → ℝ, ∑ i ∈ W, μ i • a i = G x + c + G p) ∧
      ∀ v ∈ workingNullSpace a W, 0 ≤ ⟪G v, v⟫_ℝ := by
  constructor
  · rintro ⟨hp, h⟩
    obtain ⟨h1, h2⟩ := (isMinOn_quadraticModel_submodule_iff hGs hp).1 h
    exact ⟨hp, exists_sum_eq_of_forall_inner_eq_zero h1, h2⟩
  · rintro ⟨hp, ⟨μ, hμ⟩, h2⟩
    refine ⟨hp, (isMinOn_quadraticModel_submodule_iff hGs hp).2 ⟨fun v hv ↦ ?_, h2⟩⟩
    rw [← hμ]
    exact inner_sum_eq_zero μ hv

/-- A sufficient condition for (16.39), the form used for concrete data: `⟪a i, p⟫ = 0` on `W`,
multipliers with `G x + c + G p = ∑ i ∈ W, μ i • a i`, and `G` positive semidefinite on the null
space. -/
theorem isEQPSolution_of_sum_eq (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (hG : ∀ v ∈ workingNullSpace a W, 0 ≤ ⟪G v, v⟫_ℝ) (hp : ∀ i ∈ W, ⟪a i, p⟫_ℝ = 0)
    {μ : ι → ℝ} (hμ : ∑ i ∈ W, μ i • a i = G x + c + G p) : IsEQPSolution G c a W x p :=
  (isEQPSolution_iff hGs).2 ⟨mem_workingNullSpace.2 hp, ⟨μ, hμ⟩, hG⟩

/-- **Solutions of the subproblem minimize `q` on the working affine set**: for `p` in the null
space, `p` solves (16.39) at `x` iff `x + p` minimizes `q` on `{y | ⟪a i, y⟫ = ⟪a i, x⟫, i ∈ W}`.
-/
theorem isEQPSolution_iff_isMinOn_add (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (hp : p ∈ workingNullSpace a W) :
    IsEQPSolution G c a W x p ↔
      IsMinOn (quadraticModel 0 c G) {y | ∀ i ∈ W, ⟪a i, y⟫_ℝ = ⟪a i, x⟫_ℝ} (x + p) := by
  have hmem : ∀ y, y ∈ {y | ∀ i ∈ W, ⟪a i, y⟫_ℝ = ⟪a i, x⟫_ℝ} ↔
      y - x ∈ workingNullSpace a W := fun y ↦ by
    simp only [mem_workingNullSpace, inner_sub_right, sub_eq_zero]
    exact Iff.rfl
  refine ⟨fun ⟨_, h⟩ ↦ isMinOn_iff.2 fun y hy ↦ ?_, fun h ↦ ⟨hp, isMinOn_iff.2 fun v hv ↦ ?_⟩⟩
  · have := isMinOn_iff.1 h (y - x) ((hmem y).1 hy)
    rw [quadraticModel_add_eq hGs, ← add_sub_cancel x y, quadraticModel_add_eq hGs]
    linarith
  · have := isMinOn_iff.1 h (x + v) ((hmem _).2 (by rwa [add_sub_cancel_left]))
    rw [quadraticModel_add_eq hGs, quadraticModel_add_eq hGs] at this
    linarith

/-- **`0` solves the subproblem iff `x` minimizes `q` on the working affine set**
`{y | ⟪a i, y⟫ = ⟪a i, x⟫, i ∈ W}`, the test of [NW, Algorithm 16.3][NW]. -/
theorem isEQPSolution_zero_iff (hGs : (G : H →ₗ[ℝ] H).IsSymmetric) :
    IsEQPSolution G c a W x 0 ↔
      IsMinOn (quadraticModel 0 c G) {y | ∀ i ∈ W, ⟪a i, y⟫_ℝ = ⟪a i, x⟫_ℝ} x := by
  rw [isEQPSolution_iff_isMinOn_add hGs (workingNullSpace a W).zero_mem, add_zero]

/-- After the full step `x + p` along a solution of the subproblem, `0` solves the subproblem
for the same working set. -/
theorem IsEQPSolution.isEQPSolution_zero_add (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (h : IsEQPSolution G c a W x p) : IsEQPSolution G c a W (x + p) 0 := by
  rw [isEQPSolution_zero_iff hGs]
  have := (isEQPSolution_iff_isMinOn_add hGs h.1).1 h
  have hset : {y | ∀ i ∈ W, ⟪a i, y⟫_ℝ = ⟪a i, x + p⟫_ℝ} =
      {y | ∀ i ∈ W, ⟪a i, y⟫_ℝ = ⟪a i, x⟫_ℝ} := by
    ext y
    exact forall₂_congr fun i hi ↦ by
      rw [inner_add_right, mem_workingNullSpace.1 h.1 i hi, add_zero]
  rwa [hset]

/-- At a solution of the subproblem, `⟪G x + c, p⟫ = -⟪G p, p⟫` and the model value is
`-⟪G p, p⟫ / 2`. -/
theorem IsEQPSolution.inner_eq (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (h : IsEQPSolution G c a W x p) : ⟪G x + c, p⟫_ℝ = -⟪G p, p⟫_ℝ := by
  have := ((isMinOn_quadraticModel_submodule_iff hGs h.1).1 h.2).1 p h.1
  rw [inner_add_left] at this
  linarith

/-- At a solution of the subproblem the model value is `-⟪G p, p⟫ / 2`. -/
theorem IsEQPSolution.quadraticModel_eq (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (h : IsEQPSolution G c a W x p) :
    quadraticModel 0 (G x + c) G p = -(⟪G p, p⟫_ℝ / 2) := by
  rw [quadraticModel, h.inner_eq hGs]
  ring

/-- `G` is positive semidefinite on the null space at a solution of the subproblem. -/
theorem IsEQPSolution.inner_self_nonneg (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (h : IsEQPSolution G c a W x p) {v : H} (hv : v ∈ workingNullSpace a W) :
    0 ≤ ⟪G v, v⟫_ℝ :=
  ((isMinOn_quadraticModel_submodule_iff hGs h.1).1 h.2).2 v hv

/-- **`q` along a solution of the subproblem**: `q (x + t p) = q x - (t - t² / 2) ⟪G p, p⟫`. -/
theorem IsEQPSolution.quadraticModel_add_smul (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (h : IsEQPSolution G c a W x p) (t : ℝ) :
    quadraticModel 0 c G (x + t • p) =
      quadraticModel 0 c G x - (t - t ^ 2 / 2) * ⟪G p, p⟫_ℝ := by
  rw [quadraticModel_add_eq hGs]
  simp only [quadraticModel, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    h.inner_eq hGs]
  ring

/-- A solution of the subproblem with a negative model value has `⟪G p, p⟫ > 0`. -/
theorem IsEQPSolution.inner_self_pos (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (h : IsEQPSolution G c a W x p) (hlt : quadraticModel 0 (G x + c) G p < 0) :
    0 < ⟪G p, p⟫_ℝ := by
  rw [h.quadraticModel_eq hGs] at hlt
  linarith

/-- **The model value is negative iff `0` does not solve the subproblem**. -/
theorem IsEQPSolution.quadraticModel_neg_iff (h : IsEQPSolution G c a W x p) :
    quadraticModel 0 (G x + c) G p < 0 ↔ ¬IsEQPSolution G c a W x 0 := by
  constructor
  · rintro hlt ⟨_, h0⟩
    have := isMinOn_iff.1 h0 p h.1
    rw [quadraticModel_zero] at this
    linarith
  · intro h0
    by_contra hge
    push Not at hge
    refine h0 ⟨(workingNullSpace a W).zero_mem, isMinOn_iff.2 fun v hv ↦ ?_⟩
    rw [quadraticModel_zero]
    exact hge.trans (isMinOn_iff.1 h.2 v hv)

/-- **[NW, Theorem 16.6][NW], in the form used by the method**: if `p` solves the subproblem
(16.39) and `0` does not (its model value is negative), then `q` is strictly decreasing along
`p` on the whole step `[0, 1]`. Only the symmetry of `G` is used: its positive semidefiniteness
on the null space follows from the existence of a minimizer. -/
theorem IsEQPSolution.strictAntiOn (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (h : IsEQPSolution G c a W x p) (hlt : quadraticModel 0 (G x + c) G p < 0) :
    StrictAntiOn (fun t : ℝ ↦ quadraticModel 0 c G (x + t • p)) (Icc 0 1) := by
  have hpos := h.inner_self_pos hGs hlt
  intro s hs t ht hst
  simp only [h.quadraticModel_add_smul hGs]
  have : (s - s ^ 2 / 2) < (t - t ^ 2 / 2) := by nlinarith [hs.1, ht.2]
  nlinarith

/-- **[NW, Theorem 16.6][NW]**: if a nonzero solution `p` of the subproblem (16.39) satisfies the
second-order sufficient conditions (`G` positive definite on the null space of the working
constraints), then `q` is strictly decreasing along `p` on `[0, 1]`. Without them the conclusion
fails for positive semidefinite `G`: for `G = 0`, `c = 0` every `p` solves (16.39) and `q` is
constant. -/
theorem IsEQPSolution.strictAntiOn_of_pos (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (hG : ∀ v ∈ workingNullSpace a W, v ≠ 0 → 0 < ⟪G v, v⟫_ℝ)
    (h : IsEQPSolution G c a W x p) (hp : p ≠ 0) :
    StrictAntiOn (fun t : ℝ ↦ quadraticModel 0 c G (x + t • p)) (Icc 0 1) := by
  refine h.strictAntiOn hGs ?_
  rw [h.quadraticModel_eq hGs]
  linarith [hG p h.1 hp]

/-- **Uniqueness of the solution of the subproblem** [NW, Theorem 16.2][NW] (for (16.39)): if `G`
is positive definite on the null space, the subproblem has at most one solution. Unlike [NW], no
full rank of the working normals is assumed. -/
theorem IsEQPSolution.unique (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (hG : ∀ v ∈ workingNullSpace a W, v ≠ 0 → 0 < ⟪G v, v⟫_ℝ) {p' : H}
    (h : IsEQPSolution G c a W x p) (h' : IsEQPSolution G c a W x p') : p = p' := by
  by_contra hne
  have hv : p' - p ∈ workingNullSpace a W := (workingNullSpace a W).sub_mem h'.1 h.1
  have h1 := isMinOn_iff.1 h'.2 p h.1
  have h2 := quadraticModel_add (c := 0) (g := G x + c) hGs p (p' - p)
  rw [add_sub_cancel, ((isMinOn_quadraticModel_submodule_iff hGs h.1).1 h.2).1 _ hv] at h2
  linarith [hG _ hv (sub_ne_zero.2 (Ne.symm hne))]

/-- **Existence of the solution of the subproblem** [NW, Lemma 16.1, Theorem 16.2][NW]: in finite
dimension, if the working normals are linearly independent and `G` is positive definite on their
null space, the subproblem (16.39) has a solution; it is the first component of the solution of
the KKT system with the KKT matrix `ConvexAnalysis.kktMatrix` (nonsingular by
`ConvexAnalysis.isInvertible_kktMatrix`). Linear independence is needed for this proof, not for
existence itself. -/
theorem exists_isEQPSolution [ProperSpace H] (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (ha : LinearIndepOn ℝ a (W : Set ι))
    (hG : ∀ v ∈ workingNullSpace a W, v ≠ 0 → 0 < ⟪G v, v⟫_ℝ) (c x : H) :
    ∃ p, IsEQPSolution G c a W x p := by
  set aW : W → H := fun i ↦ a i
  have hset : {p' : H | ∀ i : W, ⟪aW i, p'⟫_ℝ + (0 : W → ℝ) i = 0} =
      (workingNullSpace a W : Set H) := by
    ext p'
    simp [aW, mem_workingNullSpace]
  have haW : LinearIndependent ℝ aW := ha
  have hGW : ∀ w, (∀ i : W, ⟪aW i, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪G w, w⟫_ℝ := fun w hw ↦
    hG w (mem_workingNullSpace.2 fun i hi ↦ hw ⟨i, hi⟩)
  obtain ⟨⟨q, l⟩, hz⟩ := (isInvertible_kktMatrix haW hGW).surjective (-(G x + c), -0)
  have hmin := isMinOn_quadraticModel_of_kktMatrix (fk := 0) hGs
    (fun w hw ↦ by
      by_cases h0 : w = 0
      · simp [h0]
      · exact (hGW w hw h0).le) hz
  rw [hset] at hmin
  have hz2 : ∀ i : W, ⟪aW i, q⟫_ℝ = 0 := fun i ↦ by
    simpa using congrArg (fun y : H × (W → ℝ) ↦ y.2 i) hz
  exact ⟨q, mem_workingNullSpace.2 fun i hi ↦ hz2 ⟨i, hi⟩, hmin⟩

end Subproblem

/-! ### Dropping a constraint: [NW, Theorem 16.5][NW] -/

section Drop

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [DecidableEq ι]
  {G : H →L[ℝ] H} {c : H} {a : ι → H} {W : Finset ι} {x p : H} {lam : ι → ℝ} {j : ι}

/-- The identity (16.46) of [NW]: if `G x + c = ∑ i ∈ W, λ i • a i` (16.42) and `p` solves the
subproblem (16.43) for `W \ {j}`, then `⟪G p, p⟫ = -λ j ⟪a j, p⟫`. -/
theorem inner_self_eq_of_isEQPSolution_erase (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (hx : ∑ i ∈ W, lam i • a i = G x + c) (hj : j ∈ W)
    (hp : IsEQPSolution G c a (W.erase j) x p) : ⟪G p, p⟫_ℝ = -(lam j * ⟪a j, p⟫_ℝ) := by
  have h1 := hp.inner_eq hGs
  rw [← hx, sum_inner, ← Finset.add_sum_erase _ _ hj,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [inner_smul_left, mem_workingNullSpace.1 hp.1 i hi, mul_zero], add_zero,
    inner_smul_left, RCLike.conj_to_real] at h1
  linarith

/-- **[NW, Theorem 16.5][NW], first part**: if `x` satisfies the first-order conditions (16.42)
for the working set `W` with `λ j < 0` for some `j ∈ W`, and `p` solves the subproblem (16.43)
with `j` dropped, then `p` is feasible for the constraint `j`: `⟪a j, p⟫ ≥ 0`. -/
theorem inner_nonneg_of_isEQPSolution_erase (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (hx : ∑ i ∈ W, lam i • a i = G x + c) (hj : j ∈ W) (hlam : lam j < 0)
    (hp : IsEQPSolution G c a (W.erase j) x p) : 0 ≤ ⟪a j, p⟫_ℝ := by
  have h1 := inner_self_eq_of_isEQPSolution_erase hGs hx hj hp
  have h2 := hp.inner_self_nonneg hGs hp.1
  nlinarith

/-- With linearly independent working normals and `λ j ≠ 0`, `0` does not solve the subproblem
with `j` dropped: `G x + c` is not a combination of the remaining normals. -/
theorem not_isEQPSolution_zero_erase (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (ha : LinearIndepOn ℝ a (W : Set ι)) (hx : ∑ i ∈ W, lam i • a i = G x + c) (hj : j ∈ W)
    (hlam : lam j ≠ 0) : ¬IsEQPSolution G c a (W.erase j) x 0 := by
  intro h0
  obtain ⟨-, ⟨μ, hμ⟩, -⟩ := (isEQPSolution_iff hGs).1 h0
  rw [map_zero, add_zero] at hμ
  set d : ι → ℝ := fun i ↦ (if i = j then 0 else μ i) - lam i
  have hd : ∑ i ∈ W, d i • a i = 0 := by
    simp only [d, sub_smul, Finset.sum_sub_distrib, hx, ite_smul, zero_smul]
    rw [← Finset.add_sum_erase _ _ hj, Finset.sum_congr rfl (g := fun i ↦ μ i • a i)
      fun i hi ↦ by simp [Finset.ne_of_mem_erase hi], hμ]
    simp
  have := linearIndepOn_finset_iff.1 ha d hd j hj
  simp only [d, ↓reduceIte, zero_sub, neg_eq_zero] at this
  exact hlam this

/-- **[NW, Theorem 16.5][NW]**: if `x` satisfies (16.42) for the working set `W` with linearly
independent normals and `λ j < 0`, and `p` solves the subproblem (16.43) with `j` dropped, then
`⟪a j, p⟫ > 0`, `p` is a descent direction (`⟪G x + c, p⟫ < 0`), and the model value is
negative, so `q` decreases strictly along `p` (`ConvexAnalysis.IsEQPSolution.strictAntiOn`).
[NW] assume moreover that `p` satisfies the second-order sufficient conditions for (16.43); this
is not needed: `p` is a global solution of (16.43), and linear independence alone rules out
`⟪a j, p⟫ = 0`. -/
theorem inner_pos_of_isEQPSolution_erase (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (ha : LinearIndepOn ℝ a (W : Set ι)) (hx : ∑ i ∈ W, lam i • a i = G x + c) (hj : j ∈ W)
    (hlam : lam j < 0) (hp : IsEQPSolution G c a (W.erase j) x p) :
    0 < ⟪a j, p⟫_ℝ ∧ ⟪G x + c, p⟫_ℝ < 0 ∧ quadraticModel 0 (G x + c) G p < 0 := by
  have hlt : quadraticModel 0 (G x + c) G p < 0 := hp.quadraticModel_neg_iff.2
    (not_isEQPSolution_zero_erase hGs ha hx hj hlam.ne)
  have hpos := hp.inner_self_pos hGs hlt
  have h1 := inner_self_eq_of_isEQPSolution_erase hGs hx hj hp
  have h2 := hp.inner_eq hGs
  exact ⟨by nlinarith, by linarith, hlt⟩

end Drop

/-! ### The step length and blocking constraints -/

section StepLength

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
  {E : Set ι} {a : ι → H} {b : ι → ℝ} {W : Finset ι} {x p : H} {α α' : ℝ} {i : ι}

/-- `i` is a **blocking constraint** for the step `α` along `p` from `x` [NW, Section 16.5][NW]:
`i ∉ W`, `⟪a i, p⟫ < 0`, and the constraint `i` is active at `x + α p`. -/
def IsBlockingConstraint (a : ι → H) (b : ι → ℝ) (W : Finset ι) (x p : H) (α : ℝ) (i : ι) :
    Prop :=
  i ∉ W ∧ ⟪a i, p⟫_ℝ < 0 ∧ ⟪a i, x⟫_ℝ + α * ⟪a i, p⟫_ℝ = b i

/-- `α` is the **step length** (16.41) of [NW] along `p` from `x` with working set `W`:
`α ∈ [0, 1]`, the constraints `i ∉ W` with `⟪a i, p⟫ < 0` hold at `x + α p`, and `α = 1` or some
constraint blocks. These conditions determine `α` (`ConvexAnalysis.IsQPStepLength.unique`); it is
`min (1, min {(b i - ⟪a i, x⟫) / ⟪a i, p⟫ | i ∉ W, ⟪a i, p⟫ < 0})`. -/
structure IsQPStepLength (a : ι → H) (b : ι → ℝ) (W : Finset ι) (x p : H) (α : ℝ) : Prop where
  /-- `α ≥ 0`. -/
  nonneg : 0 ≤ α
  /-- `α ≤ 1`. -/
  le_one : α ≤ 1
  /-- The constraints not in the working set that decrease along `p` hold at `x + α p`. -/
  le_add_mul : ∀ i ∉ W, ⟪a i, p⟫_ℝ < 0 → b i ≤ ⟪a i, x⟫_ℝ + α * ⟪a i, p⟫_ℝ
  /-- `α` is maximal: `α = 1`, or some constraint blocks. -/
  eq_one_or : α = 1 ∨ ∃ i, IsBlockingConstraint a b W x p α i

/-- **The step length is unique**. -/
theorem IsQPStepLength.unique (h : IsQPStepLength a b W x p α)
    (h' : IsQPStepLength a b W x p α') : α = α' := by
  have key : ∀ {α α'}, IsQPStepLength a b W x p α → IsQPStepLength a b W x p α' → α ≤ α' :=
    fun {α α'} h h' ↦ by
      rcases h'.eq_one_or with h1 | ⟨i, hi, hneg, heq⟩
      · exact h1 ▸ h.le_one
      · have := h.le_add_mul i hi hneg
        nlinarith
  exact le_antisymm (key h h') (key h' h)

/-- **The step length exists** if the constraints `i ∉ W` with `⟪a i, p⟫ < 0` hold at `x`. -/
theorem exists_isQPStepLength [Fintype ι]
    (hx : ∀ i ∉ W, ⟪a i, p⟫_ℝ < 0 → b i ≤ ⟪a i, x⟫_ℝ) : ∃ α, IsQPStepLength a b W x p α := by
  classical
  set T : Finset ℝ := insert 1 ((Finset.univ.filter fun i ↦ i ∉ W ∧ ⟪a i, p⟫_ℝ < 0).image
    fun i ↦ (b i - ⟪a i, x⟫_ℝ) / ⟪a i, p⟫_ℝ)
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hmem : ∀ i, i ∉ W → ⟪a i, p⟫_ℝ < 0 → (b i - ⟪a i, x⟫_ℝ) / ⟪a i, p⟫_ℝ ∈ T :=
    fun i hi hneg ↦ Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, by simp [hi, hneg], rfl⟩)
  refine ⟨T.min' hT, ?_, T.min'_le 1 (Finset.mem_insert_self _ _), fun i hi hneg ↦ ?_, ?_⟩
  · refine Finset.le_min' _ _ _ fun t ht ↦ ?_
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact zero_le_one
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact div_nonneg_of_nonpos (by linarith [hx i hi.1 hi.2]) hi.2.le
  · have h1 := T.min'_le _ (hmem i hi hneg)
    rw [le_div_iff_of_neg hneg] at h1
    linarith
  · rcases Finset.mem_insert.1 (T.min'_mem hT) with h1 | h1
    · exact Or.inl h1
    · obtain ⟨i, hi, hi'⟩ := Finset.mem_image.1 h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine Or.inr ⟨i, hi.1, hi.2, ?_⟩
      rw [← hi', div_mul_cancel₀ _ hi.2.ne]
      ring

/-- **The step keeps the iterate feasible**: if `x` is feasible, the equality constraints are in
the working set and `p` is in the null space of the working constraints, then `x + α p` is
feasible. -/
theorem IsQPStepLength.add_smul_mem (h : IsQPStepLength a b W x p α)
    (hx : x ∈ qpFeasibleSet E a b) (hE : ∀ i ∈ E, i ∈ W) (hp : ∀ i ∈ W, ⟪a i, p⟫_ℝ = 0) :
    x + α • p ∈ qpFeasibleSet E a b := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [inner_add_right, inner_smul_right, hp i (hE i hi), mul_zero, add_zero, hx.1 i hi]
  · rw [inner_add_right, inner_smul_right]
    by_cases hiW : i ∈ W
    · rw [hp i hiW, mul_zero, add_zero]
      exact hx.2 i hi
    rcases lt_or_ge ⟪a i, p⟫_ℝ 0 with hneg | hnn
    · exact h.le_add_mul i hiW hneg
    · nlinarith [hx.2 i hi, h.nonneg]

/-- **The step length is the largest feasible step in `[0, 1]`** [NW, Section 16.5][NW]: for
feasible `x` with the equality constraints in the working set and `p` in the null space, `α` is
the greatest `t ∈ [0, 1]` with `x + t p` feasible. -/
theorem IsQPStepLength.isGreatest (h : IsQPStepLength a b W x p α)
    (hx : x ∈ qpFeasibleSet E a b) (hE : ∀ i ∈ E, i ∈ W) (hp : ∀ i ∈ W, ⟪a i, p⟫_ℝ = 0) :
    IsGreatest {t | t ∈ Icc (0 : ℝ) 1 ∧ x + t • p ∈ qpFeasibleSet E a b} α := by
  refine ⟨⟨⟨h.nonneg, h.le_one⟩, h.add_smul_mem hx hE hp⟩, fun t ⟨ht, htx⟩ ↦ ?_⟩
  rcases h.eq_one_or with h1 | ⟨i, hi, hneg, heq⟩
  · exact h1 ▸ ht.2
  · have hle : b i ≤ ⟪a i, x + t • p⟫_ℝ := by
      by_cases hiE : i ∈ E
      · exact (htx.1 i hiE).ge
      · exact htx.2 i hiE
    rw [inner_add_right, inner_smul_right] at hle
    nlinarith

/-- **[NW, Exercise 16.18][NW]**: the normal of a blocking constraint is not a combination of the
working normals, since these are orthogonal to `p` while `⟪a i, p⟫ < 0`. -/
theorem IsBlockingConstraint.notMem_span (h : IsBlockingConstraint a b W x p α i)
    (hp : p ∈ workingNullSpace a W) : a i ∉ Submodule.span ℝ (a '' (W : Set ι)) := by
  intro hi
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 hi
  have := inner_sum_eq_zero μ hp
  rw [hμ] at this
  exact h.2.1.ne this

/-- **Adding a blocking constraint keeps the working normals linearly independent**
[NW, Section 16.5][NW]. -/
theorem IsBlockingConstraint.linearIndepOn_insert [DecidableEq ι]
    (h : IsBlockingConstraint a b W x p α i) (hp : p ∈ workingNullSpace a W)
    (ha : LinearIndepOn ℝ a (W : Set ι)) : LinearIndepOn ℝ a (insert i W : Finset ι) := by
  rw [Finset.coe_insert]
  exact ha.insert (h.notMem_span hp)

end StepLength

end ConvexAnalysis
