/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.LinearProgramming
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Primal–dual interior-point methods for linear programming

The feasible primal–dual path-following methods of [NW, Section 14.1][NW] for the linear program
`min c ⬝ᵥ x` s.t. `A x = b`, `x ≥ 0` (`A : Matrix m n ℝ`) and its dual `max b ⬝ᵥ λ` s.t.
`Aᵀ λ + s = c`, `s ≥ 0`, on triples `(x, λ, s)`: the duality measure, the central path and its
neighborhoods, the step equations, the long-step method (Algorithm 14.2) with its complexity
`O (n log (1 / ε))` (Theorems 14.3, 14.4), and the short-step method of [NW, Section 14.3][NW]
with `O (√n log (1 / ε))`.

## Main definitions

* `ConvexAnalysis.dualityMeasure x s`: the duality measure `μ = xᵀ s / n` [NW, (14.6)][NW], for
  any pair of vectors (so that the interior-point methods for quadratic programs can use it for
  their complementary pairs).
* `ConvexAnalysis.LPTriple m n`: triples `(x, λ, s)`, a product type with its vector space
  structure, so that a step is `p + α • d`.
* `ConvexAnalysis.lpPrimalDualSet A b c`, `ConvexAnalysis.lpStrictPrimalDualSet A b c`: the
  feasible and strictly feasible sets `F`, `F°` [NW, (14.12)][NW].
* `ConvexAnalysis.lpTwoNormNbhd A b c θ`, `ConvexAnalysis.lpWideNbhd A b c γ`: the neighborhoods
  `N₂(θ)` and `N₋∞(γ)` of the central path [NW, (14.17), (14.18)][NW].
* `ConvexAnalysis.IsPrimalDualDirection A σ p d`: `d` solves the step equations (14.16) at `p`
  with centering parameter `σ`.
* `ConvexAnalysis.IsLongStep A b c γ σmin σmax`: a step of the long-step path-following method
  with any admissible step length (at least the bound (14.27), staying in `N₋∞(γ)`);
  `ConvexAnalysis.IsLongStepMax`: [NW, Algorithm 14.2][NW] as stated, with the largest step
  length (14.20). `ConvexAnalysis.longStepBound` is the bound (14.27),
  `ConvexAnalysis.longStepDelta` the constant `δ` of Theorem 14.3.
* `ConvexAnalysis.IsShortStep A σ`: a full step of the short-step method.
* `ConvexAnalysis.IsCentralPathPoint A b c τ p`: `p` solves (14.13);
  `ConvexAnalysis.lpBarrier c τ`: the barrier function of (14.14).

## Main statements

* `ConvexAnalysis.lp_gap_eq_card_mul_dualityMeasure`,
  `ConvexAnalysis.lp_le_add_card_mul_dualityMeasure`,
  `ConvexAnalysis.lp_isMinOn_and_isMaxOn_of_dualityMeasure_eq_zero`: the duality gap of a feasible
  triple is `c ⬝ᵥ x - b ⬝ᵥ λ = xᵀ s = n μ`; it bounds the suboptimality of the primal and of the
  dual value, and a feasible triple with `μ = 0` is primal–dual optimal.
* `ConvexAnalysis.IsPrimalDualDirection.dotProduct_eq_zero` (`Δxᵀ Δs = 0`, (14.23)),
  `ConvexAnalysis.IsPrimalDualDirection.vecMul_add_smul`,
  `ConvexAnalysis.IsPrimalDualDirection.mulVec_add_smul` (steps stay feasible),
  `ConvexAnalysis.IsPrimalDualDirection.dualityMeasure_add_smul` (`μ(α) = (1 - α (1 - σ)) μ`).
* `ConvexAnalysis.exists_isPrimalDualDirection`: the step equations (14.16) are solvable at every
  triple with `x, s > 0`, for every `A`, uniquely in `(Δx, Δs)`
  (`ConvexAnalysis.IsPrimalDualDirection.fst_eq_and_snd_snd_eq`), and uniquely if `A` has full
  row rank (`ConvexAnalysis.IsPrimalDualDirection.eq`);
  `ConvexAnalysis.existsUnique_lpNewton`, `ConvexAnalysis.existsUnique_lpNewton_iff`: the matrix
  of the Newton equations (14.10) is nonsingular iff `A` has full row rank
  [NW, Exercise 14.8][NW].
* `ConvexAnalysis.sqrt_sum_mul_sq_le`: **[NW, Lemma 14.1][NW]**;
  `ConvexAnalysis.IsPrimalDualDirection.sqrt_sum_mul_sq_le_of_mem_lpWideNbhd`:
  **[NW, Lemma 14.2][NW]** (and the sharper bound with `1 - 2 σ + σ² / γ` in place of
  `1 + 1 / γ`), derived from the form for vectors with `uᵀ v ≥ 0`,
  `ConvexAnalysis.sqrt_sum_mul_sq_le_of_forall_le_mul`, which also covers quadratic programs.
* `ConvexAnalysis.IsPrimalDualDirection.add_smul_mem_lpWideNbhd`: **[NW, (14.26)][NW]**, steps up
  to the bound (14.27) stay in `N₋∞(γ)`, including the strict positivity that [NW] leave to the
  reader; `ConvexAnalysis.IsPrimalDualDirection.exists_isGreatest`: the largest step of (14.20)
  exists; `ConvexAnalysis.exists_isLongStepMax`, `ConvexAnalysis.exists_seq_isLongStepMax`:
  Algorithm 14.2 can always proceed and has infinite runs from every point of `N₋∞(γ)`;
  `ConvexAnalysis.IsLongStepMax.isLongStep`: its steps are admissible.
* `ConvexAnalysis.IsLongStep.dualityMeasure_le`, `ConvexAnalysis.IsLongStepMax.dualityMeasure_le`:
  **[NW, Theorem 14.3][NW]**, `μ⁺ ≤ (1 - δ / n) μ`;
  `ConvexAnalysis.longStep_dualityMeasure_le_pow`: `μ k ≤ (1 - δ / n)ᵏ μ 0` along a run;
  `ConvexAnalysis.longStepMax_isLongStep`: runs of NW's rule are runs of the long-step method.
* `ConvexAnalysis.longStep_dualityMeasure_le`, `ConvexAnalysis.longStepMax_dualityMeasure_le`:
  **[NW, Theorem 14.4][NW]**, `μ k ≤ ε μ 0` for all `k ≥ (n / δ) log (1 / ε)`;
  `ConvexAnalysis.longStep_tendsto_dualityMeasure`, `ConvexAnalysis.longStep_value_le`: `μ k → 0`,
  and the gap and the suboptimality of the primal and dual values are at most
  `n μ 0 (1 - δ / n)ᵏ`.
* `ConvexAnalysis.longStep_mem_Icc`, `ConvexAnalysis.longStep_exists_mapClusterPt`,
  `ConvexAnalysis.longStep_isMinOn_of_mapClusterPt_fst_snd`: **limit points**: the iterates
  `(x k, s k)` are bounded, so they have cluster points, and every cluster point `(x⋆, s⋆)` gives
  a primal solution `x⋆` and, with some `λ⋆`, a dual solution, for every `A`;
  `ConvexAnalysis.longStep_exists_mapClusterPt_of_rank_eq`,
  `ConvexAnalysis.longStep_isMinOn_of_mapClusterPt`: under full row rank the triples have cluster
  points, and each is a primal–dual solution.
* `ConvexAnalysis.exists_isCentralPathPoint_iff`, `ConvexAnalysis.existsUnique_isCentralPathPoint`,
  `ConvexAnalysis.IsCentralPathPoint.fst_eq_and_snd_snd_eq`: **the central path** [NW, (14.13)][NW]
  exists for `τ > 0` iff `F°` is nonempty, unique in `(x, s)` for every `A` and unique if `A` has
  full row rank (stated without proof in [NW, Section 14.1][NW]);
  `ConvexAnalysis.existsUnique_isCentralPathPoint_iff`: NW's "defined uniquely for each `τ > 0`
  iff `F°` is nonempty" under full row rank;
  `ConvexAnalysis.isMinOn_lpBarrier_iff`: (14.13) are the optimality conditions of the barrier
  problem (14.14); `ConvexAnalysis.exists_isMinOn_lpBarrier`,
  `ConvexAnalysis.eq_of_isMinOn_lpBarrier`: the barrier problem has a solution if `F°` is
  nonempty, and at most one.
* `ConvexAnalysis.lpTwoNormNbhd_mono`, `ConvexAnalysis.lpWideNbhd_anti`,
  `ConvexAnalysis.lpTwoNormNbhd_subset_lpWideNbhd`, `ConvexAnalysis.mem_lpWideNbhd_one_iff`,
  `ConvexAnalysis.mem_lpTwoNormNbhd_zero_iff`: [NW, Exercises 14.2, 14.5][NW].
* `ConvexAnalysis.IsPrimalDualDirection.add_mem_lpTwoNormNbhd`,
  `ConvexAnalysis.shortStep_dualityMeasure_eq`, `ConvexAnalysis.shortStep_dualityMeasure_le`,
  `ConvexAnalysis.exists_seq_isShortStep`, `ConvexAnalysis.shortStep_classical_cond`:
  **the short-step method**: full steps stay in `N₂(θ)` when
  `2^(-3/2) (θ² + n (1 - σ)²) ≤ σ θ (1 - θ)`, then `μ k = σᵏ μ 0`, and with `θ = 2/5`,
  `σ = 1 - 2 / (5 √n)` the bound `μ k ≤ ε μ 0` holds for `k ≥ (5 √n / 2) log (1 / ε)`
  ([NW, Section 14.3][NW] states the order `√n log (1 / ε)` without proof).

## Implementation notes

[NW] assume that `A` has full row rank (14.1) and remark that dependent rows can be removed
beforehand. The statements here are proved for every `A` directly; the rank condition enters only
for the uniqueness of `λ` (of the direction, of the central path and of limit points of the
triples) and for the nonsingularity of the matrix of (14.10) ([NW, Exercise 14.8][NW]). The step
equations (14.16) of the feasible methods are solvable for every `A`, since the null space of `A`
and the row space of `A`, scaled by `X` and `S`, are complementary.

A step of a method is a relation between triples: the search direction is any solution of the
step equations (zero residuals, since all iterates are feasible), and its solvability is a
separate statement, as in `ConvexAnalysis.SimplexMethod`. The long-step relation
`ConvexAnalysis.IsLongStep` allows every step length `α ∈ [ᾱ, 1]` that keeps the triple in
`N₋∞(γ)`, with `ᾱ` the bound (14.27); Theorem 14.3 is proved for it, and NW's rule (the largest
such `α`) is an instance. Theorem 14.3 needs only `γ ∈ [0, 1]` and `σmax ≤ 1`; the hypotheses
`γ ∈ (0, 1)` and `0 < σmin ≤ σmax < 1` of Algorithm 14.2 enter through `δ > 0`, and `σmin > 0` is
also needed for the largest step (14.20) to exist: for `σ = 0`, `n = 1`, no constraints, `c = 1`
and `(x, s) = (1, 1)`, the admissible steps form `[0, 1)`. The case `n = 0` is allowed (then
`μ = 0`) except where a positive duality measure is needed (`ConvexAnalysis.dualityMeasure_pos`,
`ConvexAnalysis.IsCentralPathPoint.dualityMeasure_eq`). Norms are written out: `‖v‖₂` is
`√(∑ i, v i ^ 2)`, and `2^(-3/2)` is `√2 / 4`.

The existence of the central path is proved, as [NW] suggest, through the barrier problem
(14.14): for a strictly feasible `(x̂, λ̂, ŝ)`, the barrier is `b ⬝ᵥ λ̂ + ∑ (ŝᵢ xᵢ - τ log xᵢ)` on
`{x > 0 | A x = b}`, a sum of coercive functions, so it attains its minimum on a compact box
inside the positive orthant; the first-order condition along the null space of `A` gives `λ`
(a vector orthogonal to the null space lies in the row space). The short-step analysis is the
standard one from Lemma 14.1 (with `‖X S e - μ e‖₂ ≤ θ μ` and `xᵢ sᵢ ≥ (1 - θ) μ`); [NW] give no
proof and no parameters, and the classical choice `θ = 0.4`, `σ = 1 - 0.4 / √n` is used.

Not formalized: Mehrotra's predictor–corrector algorithm (Algorithm 14.3, which has no
convergence theorem in [NW]), infeasible starting points and infeasible iterates, the step
lengths and starting points of Section 14.2, the Mizuno–Todd–Ye predictor–corrector method and
potential-reduction methods of Section 14.3, and the solution of the linear systems
(Section 14.2, normal equations).

Mathlib has no interior-point methods, central paths, barrier methods or linear programs, and no
open pull request covers them (searched 2026-12-04 for interior point, interior-point, central
path, barrier, barrier method, log barrier, logarithmic barrier, path following, duality gap,
primal-dual, centering, linear programming; the closed, unmerged pull requests #7386, #9693,
#10026, #10159 define linear programs). optlib has no interior-point methods. ReasBook (branch
v4.30.0) formalizes Nesterov's Chapter 5 on self-concordant barriers, a different method (in this
library: `SelfConcordantBarrier.lean`), and
Sun–Yuan's Section 9.7 (by Chenyi Li, Wanli Ma, Zichen Wang), with the existence and
uniqueness of the central path for injective `Aᵀ` by the same barrier argument and the framework
of Algorithm 9.7.1 without convergence theorems; the proofs here were written independently, and
nothing is adapted.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Sections
  14.1 and 14.3.

## Tags

linear programming, interior-point method, primal-dual method, central path, duality measure,
path-following method, long-step method, short-step method, logarithmic barrier, complexity
-/

@[expose] public section

open Set Matrix Filter Topology

namespace ConvexAnalysis

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### The duality measure -/

/-- The **duality measure** `μ = xᵀ s / n` of a pair `x, s : n → ℝ` [NW, (14.6)][NW], the
average of the products `x i * s i`. -/
noncomputable def dualityMeasure (x s : n → ℝ) : ℝ := x ⬝ᵥ s / Fintype.card n

/-- `n μ = xᵀ s`, also for `n = 0`. -/
theorem card_mul_dualityMeasure (x s : n → ℝ) :
    (Fintype.card n : ℝ) * dualityMeasure x s = x ⬝ᵥ s := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [dualityMeasure, dotProduct]
  · unfold dualityMeasure
    have : (Fintype.card n : ℝ) ≠ 0 := by positivity
    field_simp

/-- The duality measure of nonnegative vectors is nonnegative. -/
theorem dualityMeasure_nonneg {x s : n → ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    0 ≤ dualityMeasure x s :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (hs i)) (Nat.cast_nonneg _)

/-- The duality measure of positive vectors is positive (for `n ≥ 1`). -/
theorem dualityMeasure_pos [Nonempty n] {x s : n → ℝ} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) :
    0 < dualityMeasure x s :=
  div_pos (Finset.sum_pos (fun i _ ↦ mul_pos (hx i) (hs i)) Finset.univ_nonempty)
    (by positivity)

/-- Vectors with constant products `xᵢ sᵢ = τ` have duality measure `τ`. -/
theorem dualityMeasure_eq_of_forall_mul_eq [Nonempty n] {x s : n → ℝ} {τ : ℝ}
    (h : ∀ i, x i * s i = τ) : dualityMeasure x s = τ := by
  unfold dualityMeasure
  simp only [dotProduct, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card n : ℝ) ≠ 0 := by positivity
  field_simp

/-- If every product `xᵢ sᵢ` is at least the duality measure, all products are equal to it. -/
theorem mul_eq_dualityMeasure_of_forall_le {x s : n → ℝ}
    (h : ∀ i, dualityMeasure x s ≤ x i * s i) (i : n) : x i * s i = dualityMeasure x s := by
  have hsum : ∑ j, x j * s j = ∑ j : n, dualityMeasure x s := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (card_mul_dualityMeasure x s).symm
  exact ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ h j).1 hsum.symm i (Finset.mem_univ i)).symm

/-- `x s (log t - log x) ≤ t s - x s` for `x, s, t > 0` (from `log y ≤ y - 1`): the termwise
inequality behind the minimality of central path points for logarithmic barriers. -/
theorem mul_mul_log_sub_log_le {x s t : ℝ} (hx : 0 < x) (hs : 0 < s) (ht : 0 < t) :
    x * s * (Real.log t - Real.log x) ≤ t * s - x * s := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht hx)
  rw [Real.log_div ht.ne' hx.ne'] at hlog
  calc x * s * (Real.log t - Real.log x) ≤ x * s * (t / x - 1) :=
        mul_le_mul_of_nonneg_left hlog (mul_pos hx hs).le
    _ = t * s - x * s := by have := hx.ne'; field_simp

/-! ### Feasible sets and neighborhoods of the central path -/

/-- A primal–dual triple `(x, λ, s)` for the linear program `min c ⬝ᵥ x` s.t. `A x = b`, `x ≥ 0`
and its dual `max b ⬝ᵥ λ` s.t. `Aᵀ λ + s = c`, `s ≥ 0`. -/
abbrev LPTriple (m n : Type*) := (n → ℝ) × (m → ℝ) × (n → ℝ)

variable (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)

/-- The primal–dual **feasible set** `F` [NW, (14.12a)][NW]: `Aᵀ λ + s = c`, `A x = b`,
`x ≥ 0`, `s ≥ 0`. -/
def lpPrimalDualSet : Set (LPTriple m n) :=
  {p | p.2.1 ᵥ* A + p.2.2 = c ∧ A *ᵥ p.1 = b ∧ 0 ≤ p.1 ∧ 0 ≤ p.2.2}

/-- The primal–dual **strictly feasible set** `F°` [NW, (14.12b)][NW]: `Aᵀ λ + s = c`,
`A x = b`, `x > 0`, `s > 0`. -/
def lpStrictPrimalDualSet : Set (LPTriple m n) :=
  {p | p.2.1 ᵥ* A + p.2.2 = c ∧ A *ᵥ p.1 = b ∧ (∀ i, 0 < p.1 i) ∧ ∀ i, 0 < p.2.2 i}

/-- The **wide neighborhood** `N₋∞(γ)` of the central path [NW, (14.18)][NW]: the strictly
feasible triples with `x i * s i ≥ γ μ` for all `i`. -/
def lpWideNbhd (γ : ℝ) : Set (LPTriple m n) :=
  {p | p ∈ lpStrictPrimalDualSet A b c ∧ ∀ i, γ * dualityMeasure p.1 p.2.2 ≤ p.1 i * p.2.2 i}

/-- The **`2`-norm neighborhood** `N₂(θ)` of the central path [NW, (14.17)][NW]: the strictly
feasible triples with `‖X S e - μ e‖₂ ≤ θ μ`. -/
def lpTwoNormNbhd (θ : ℝ) : Set (LPTriple m n) :=
  {p | p ∈ lpStrictPrimalDualSet A b c ∧
    √(∑ i, (p.1 i * p.2.2 i - dualityMeasure p.1 p.2.2) ^ 2) ≤ θ * dualityMeasure p.1 p.2.2}

variable {A b c}

/-- `F° ⊆ F`. -/
theorem lpStrictPrimalDualSet_subset : lpStrictPrimalDualSet A b c ⊆ lpPrimalDualSet A b c :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, fun i ↦ (hp.2.2.1 i).le, fun i ↦ (hp.2.2.2 i).le⟩

/-- `N₋∞(γ) ⊆ F°`. -/
theorem lpWideNbhd_subset (γ : ℝ) : lpWideNbhd A b c γ ⊆ lpStrictPrimalDualSet A b c :=
  fun _ hp ↦ hp.1

/-- `N₂(θ) ⊆ F°`. -/
theorem lpTwoNormNbhd_subset (θ : ℝ) : lpTwoNormNbhd A b c θ ⊆ lpStrictPrimalDualSet A b c :=
  fun _ hp ↦ hp.1

/-- The feasible set `F` is closed. -/
theorem isClosed_lpPrimalDualSet : IsClosed (lpPrimalDualSet A b c) := by
  have h1 : IsClosed {p : LPTriple m n | p.2.1 ᵥ* A + p.2.2 = c} :=
    isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {p : LPTriple m n | A *ᵥ p.1 = b} := isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {p : LPTriple m n | 0 ≤ p.1} := isClosed_le continuous_const (by fun_prop)
  have h4 : IsClosed {p : LPTriple m n | 0 ≤ p.2.2} := isClosed_le continuous_const (by fun_prop)
  exact h1.inter (h2.inter (h3.inter h4))

/-- A feasible triple has a dual feasible `λ`: `Aᵀ λ ≤ c`. -/
theorem vecMul_le_of_mem_lpPrimalDualSet {p : LPTriple m n} (hp : p ∈ lpPrimalDualSet A b c) :
    p.2.1 ᵥ* A ≤ c := fun j ↦ by
  have := hp.2.2.2 j
  rw [← hp.1, Pi.add_apply]
  simp only [Pi.zero_apply] at this
  linarith

/-! ### The duality gap -/

/-- The duality gap of a triple satisfying the equality constraints is `xᵀ s`. -/
theorem lp_gap_eq_dotProduct {p : LPTriple m n} (hc : p.2.1 ᵥ* A + p.2.2 = c)
    (hb : A *ᵥ p.1 = b) : c ⬝ᵥ p.1 - b ⬝ᵥ p.2.1 = p.1 ⬝ᵥ p.2.2 := by
  rw [lp_gap_eq A b c hb, dotProduct_comm, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hc, Pi.add_apply, add_sub_cancel_left]

/-- **The duality gap is `n μ`**: for a triple satisfying the equality constraints,
`c ⬝ᵥ x - b ⬝ᵥ λ = xᵀ s = n μ`, with the duality measure `μ` of [NW, (14.6)][NW]. -/
theorem lp_gap_eq_card_mul_dualityMeasure {p : LPTriple m n} (hc : p.2.1 ᵥ* A + p.2.2 = c)
    (hb : A *ᵥ p.1 = b) :
    c ⬝ᵥ p.1 - b ⬝ᵥ p.2.1 = Fintype.card n * dualityMeasure p.1 p.2.2 := by
  rw [lp_gap_eq_dotProduct hc hb, card_mul_dualityMeasure]

/-- **The duality measure bounds the suboptimality**: for a feasible triple `(x, λ, s)`, every
primal feasible `x'` has `c ⬝ᵥ x ≤ c ⬝ᵥ x' + n μ`, and every dual feasible `y` has
`b ⬝ᵥ y ≤ b ⬝ᵥ λ + n μ`. -/
theorem lp_le_add_card_mul_dualityMeasure {p : LPTriple m n}
    (hp : p ∈ lpPrimalDualSet A b c) :
    (∀ x', 0 ≤ x' → A *ᵥ x' = b →
      c ⬝ᵥ p.1 ≤ c ⬝ᵥ x' + Fintype.card n * dualityMeasure p.1 p.2.2) ∧
    ∀ y, y ᵥ* A ≤ c → b ⬝ᵥ y ≤ b ⬝ᵥ p.2.1 + Fintype.card n * dualityMeasure p.1 p.2.2 := by
  have hgap := lp_gap_eq_card_mul_dualityMeasure hp.1 hp.2.1
  have hdual := vecMul_le_of_mem_lpPrimalDualSet hp
  refine ⟨fun x' hx' hAx' ↦ ?_, fun y hy ↦ ?_⟩
  · have := lp_weak_duality A b c hx' hAx' hdual
    linarith
  · have := lp_weak_duality A b c hp.2.2.1 hp.2.1 hy
    linarith

/-- A feasible triple with duality measure `0` is **primal–dual optimal**: `x` solves the primal
and `λ` the dual program. -/
theorem lp_isMinOn_and_isMaxOn_of_dualityMeasure_eq_zero {p : LPTriple m n}
    (hp : p ∈ lpPrimalDualSet A b c) (hμ : dualityMeasure p.1 p.2.2 = 0) :
    IsMinOn (fun x ↦ c ⬝ᵥ x) {x | 0 ≤ x ∧ A *ᵥ x = b} p.1 ∧
      IsMaxOn (fun y ↦ b ⬝ᵥ y) {y | y ᵥ* A ≤ c} p.2.1 := by
  have hgap := lp_gap_eq_card_mul_dualityMeasure hp.1 hp.2.1
  rw [hμ, mul_zero, sub_eq_zero] at hgap
  have hdual := vecMul_le_of_mem_lpPrimalDualSet hp
  exact lp_isMinOn_and_isMaxOn_of_eq A b c hp.2.2.1 hp.2.1 hdual hgap

/-! ### The step equations -/

/-- The null space of `A` is orthogonal to the row space: if `Aᵀ y + v = 0` and `A u = 0`, then
`uᵀ v = 0`. -/
theorem dotProduct_eq_zero_of_vecMul_add_eq_zero {y : m → ℝ} {u v : n → ℝ}
    (h₁ : y ᵥ* A + v = 0) (h₂ : A *ᵥ u = 0) : u ⬝ᵥ v = 0 := by
  rw [eq_neg_of_add_eq_zero_right h₁, dotProduct_neg, dotProduct_comm, ← dotProduct_mulVec, h₂,
    dotProduct_zero, neg_zero]

variable (A) in
/-- `d = (Δx, Δλ, Δs)` solves the **step equations** [NW, (14.16)][NW] at the triple
`p = (x, λ, s)` with centering parameter `σ`: `Aᵀ Δλ + Δs = 0`, `A Δx = 0` and
`S Δx + X Δs = -X S e + σ μ e`. This is [NW, (14.10)][NW] with zero residuals, the system of
every feasible triple. -/
def IsPrimalDualDirection (σ : ℝ) (p d : LPTriple m n) : Prop :=
  d.2.1 ᵥ* A + d.2.2 = 0 ∧ A *ᵥ d.1 = 0 ∧
    ∀ i, p.2.2 i * d.1 i + p.1 i * d.2.2 i = σ * dualityMeasure p.1 p.2.2 - p.1 i * p.2.2 i

namespace IsPrimalDualDirection

variable {σ : ℝ} {p d : LPTriple m n}

/-- **Orthogonality of the step** [NW, (14.23)][NW]: `Δxᵀ Δs = 0`. -/
theorem dotProduct_eq_zero (hd : IsPrimalDualDirection A σ p d) : d.1 ⬝ᵥ d.2.2 = 0 :=
  dotProduct_eq_zero_of_vecMul_add_eq_zero hd.1 hd.2.1

/-- Steps keep the dual equality constraint: `Aᵀ (λ + α Δλ) + (s + α Δs) = c`. -/
theorem vecMul_add_smul (hd : IsPrimalDualDirection A σ p d) (hc : p.2.1 ᵥ* A + p.2.2 = c)
    (α : ℝ) : (p + α • d).2.1 ᵥ* A + (p + α • d).2.2 = c := by
  simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, add_vecMul, smul_vecMul]
  calc _ = (p.2.1 ᵥ* A + p.2.2) + α • (d.2.1 ᵥ* A + d.2.2) := by rw [smul_add]; abel
    _ = c := by rw [hc, hd.1, smul_zero, add_zero]

/-- Steps keep the primal equality constraint: `A (x + α Δx) = b`. -/
theorem mulVec_add_smul (hd : IsPrimalDualDirection A σ p d) (hb : A *ᵥ p.1 = b) (α : ℝ) :
    A *ᵥ (p + α • d).1 = b := by
  rw [Prod.fst_add, Prod.smul_fst, mulVec_add, mulVec_smul, hd.2.1, smul_zero, add_zero, hb]

/-- The products along the step: `xᵢ(α) sᵢ(α) = (1 - α) xᵢ sᵢ + α σ μ + α² Δxᵢ Δsᵢ`. -/
theorem add_smul_mul (hd : IsPrimalDualDirection A σ p d) (α : ℝ) (i : n) :
    (p + α • d).1 i * (p + α • d).2.2 i = (1 - α) * (p.1 i * p.2.2 i) +
      α * σ * dualityMeasure p.1 p.2.2 + α ^ 2 * (d.1 i * d.2.2 i) := by
  have := hd.2.2 i
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination α * this

/-- **The duality measure along the step** (proof of [NW, Theorem 14.3][NW]):
`μ(α) = (1 - α (1 - σ)) μ`. -/
theorem dualityMeasure_add_smul (hd : IsPrimalDualDirection A σ p d) (α : ℝ) :
    dualityMeasure (p + α • d).1 (p + α • d).2.2 =
      (1 - α * (1 - σ)) * dualityMeasure p.1 p.2.2 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [dualityMeasure, dotProduct]
  have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hN
  have h1 := card_mul_dualityMeasure p.1 p.2.2
  have h2 := hd.dotProduct_eq_zero
  rw [card_mul_dualityMeasure, dotProduct]
  simp only [hd.add_smul_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [dotProduct] at h1 h2
  rw [← h1, h2]
  ring

end IsPrimalDualDirection

/-- The homogeneous step equations with `x, s > 0` have only the trivial solution in `(Δx, Δs)`:
if `uᵀ v ≥ 0` and `S u + X v = 0`, then `u = v = 0`. (For linear programs `uᵀ v = 0`; the
inequality covers the step equations of convex quadratic programs.) -/
theorem eq_zero_of_mul_add_mul_eq_zero {x s u v : n → ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∀ i, 0 < s i) (huv : 0 ≤ u ⬝ᵥ v) (h : ∀ i, s i * u i + x i * v i = 0) :
    u = 0 ∧ v = 0 := by
  have hle : ∀ i ∈ Finset.univ, u i * v i ≤ 0 := fun i _ ↦ by
    have h1 : x i * (u i * v i) = -(s i * u i ^ 2) := by linear_combination u i * h i
    have h2 : x i * (u i * v i) ≤ 0 := by rw [h1]; nlinarith [hs i, sq_nonneg (u i)]
    by_contra hc
    linarith [mul_pos (hx i) (not_le.1 hc)]
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).1 (le_antisymm (Finset.sum_nonpos hle) huv)
  have hu : u = 0 := funext fun i ↦ by
    have h1 : x i * (u i * v i) = -(s i * u i ^ 2) := by linear_combination u i * h i
    rw [hz i (Finset.mem_univ i), mul_zero] at h1
    have : s i * u i ^ 2 = 0 := by linarith
    simpa [(hs i).ne'] using this
  refine ⟨hu, funext fun i ↦ ?_⟩
  have := h i
  rw [hu, Pi.zero_apply, mul_zero, zero_add] at this
  simpa [(hx i).ne'] using this

/-- For `x, s > 0` and every right-hand side `r`, the equations `A u = 0`,
`S u + X (Aᵀ y) = r` have a solution: the null space of `A` and the row space of `A` are
complementary also after the scaling by `S` and `X`. No rank condition on `A` is needed. -/
private theorem exists_mulVec_eq_zero_and {x s : n → ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∀ i, 0 < s i) (r : n → ℝ) :
    ∃ (u : n → ℝ) (y : m → ℝ), A *ᵥ u = 0 ∧ ∀ i, s i * u i + x i * (y ᵥ* A) i = r i := by
  classical
  let K := LinearMap.ker A.mulVecLin
  let R := LinearMap.range A.vecMulLinear
  let L : (n → ℝ) × (n → ℝ) →ₗ[ℝ] (n → ℝ) :=
    (Matrix.diagonal s).mulVecLin.coprod (Matrix.diagonal x).mulVecLin
  have hL : ∀ u w i, L (u, w) i = s i * u i + x i * w i := fun u w i ↦ by
    simp [L, mulVec_diagonal]
  let f : K × R →ₗ[ℝ] (n → ℝ) := L ∘ₗ K.subtype.prodMap R.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ h0
    obtain ⟨y, rfl⟩ := hw
    have huw : u ⬝ᵥ (y ᵥ* A) = 0 :=
      dotProduct_eq_zero_of_vecMul_add_eq_zero (y := -y) (by rw [neg_vecMul, neg_add_cancel]) hu
    have h0' : ∀ i, s i * u i + x i * (y ᵥ* A) i = 0 := fun i ↦ by
      have := congrFun h0 i
      simpa [f, hL] using this
    obtain ⟨rfl, h2⟩ := eq_zero_of_mul_add_mul_eq_zero hx hs huw.ge h0'
    ext <;> simp [h2]
  have hdim : Module.finrank ℝ (K × R) = Module.finrank ℝ (n → ℝ) := by
    have h1 := A.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin] at h1
    have h2 : Module.finrank ℝ R = A.rank := by
      change Module.finrank ℝ (LinearMap.range A.vecMulLinear) = A.rank
      rw [range_vecMulLinear, finrank_span_range_row]
    rw [Module.finrank_prod, h2, add_comm, h1]
  obtain ⟨⟨⟨u, hu⟩, ⟨w, hw⟩⟩, hr⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hf r
  obtain ⟨y, rfl⟩ := hw
  refine ⟨u, y, hu, fun i ↦ ?_⟩
  have := congrFun hr i
  simpa [f, hL] using this

/-- **Existence of the search direction**: at a triple with `x, s > 0` the step equations
[NW, (14.16)][NW] have a solution for every `σ`. No rank condition on `A` is needed, unlike for
the nonsingularity of the matrix of [NW, (14.10)][NW] (`ConvexAnalysis.existsUnique_lpNewton`). -/
theorem exists_isPrimalDualDirection {p : LPTriple m n} (hx : ∀ i, 0 < p.1 i)
    (hs : ∀ i, 0 < p.2.2 i) (σ : ℝ) : ∃ d, IsPrimalDualDirection A σ p d := by
  obtain ⟨u, y, hu, h⟩ := exists_mulVec_eq_zero_and (A := A) hx hs
    (fun i ↦ σ * dualityMeasure p.1 p.2.2 - p.1 i * p.2.2 i)
  refine ⟨(u, -y, y ᵥ* A), by rw [neg_vecMul, neg_add_cancel], hu, h⟩

/-- **Uniqueness of the search direction in `(Δx, Δs)`**: for `x, s > 0`, two solutions of the
step equations have the same `Δx` and `Δs`, for every `A`. -/
theorem IsPrimalDualDirection.fst_eq_and_snd_snd_eq {σ : ℝ} {p d d' : LPTriple m n}
    (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2.2 i) (hd : IsPrimalDualDirection A σ p d)
    (hd' : IsPrimalDualDirection A σ p d') : d.1 = d'.1 ∧ d.2.2 = d'.2.2 := by
  have h1 : (d.2.1 - d'.2.1) ᵥ* A + (d.2.2 - d'.2.2) = 0 := by
    rw [sub_vecMul]
    calc _ = (d.2.1 ᵥ* A + d.2.2) - (d'.2.1 ᵥ* A + d'.2.2) := by abel
      _ = 0 := by rw [hd.1, hd'.1, sub_zero]
  have h2 : A *ᵥ (d.1 - d'.1) = 0 := by rw [mulVec_sub, hd.2.1, hd'.2.1, sub_zero]
  have huv := dotProduct_eq_zero_of_vecMul_add_eq_zero h1 h2
  obtain ⟨h3, h4⟩ := eq_zero_of_mul_add_mul_eq_zero hx hs huv.ge fun i ↦ by
    simp only [Pi.sub_apply]; linear_combination hd.2.2 i - hd'.2.2 i
  exact ⟨sub_eq_zero.1 h3, sub_eq_zero.1 h4⟩

/-- A matrix of full row rank has an injective transpose: `Aᵀ y = 0` only for `y = 0`. -/
theorem vecMul_injective_of_rank_eq (hA : A.rank = Fintype.card m) :
    Function.Injective fun y : m → ℝ ↦ y ᵥ* A := by
  have h := A.vecMulLinear.finrank_range_add_finrank_ker
  rw [range_vecMulLinear, finrank_span_range_row, hA, Module.finrank_fintype_fun_eq_card] at h
  have h0 : Module.finrank ℝ (LinearMap.ker A.vecMulLinear) = 0 := by omega
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h0)

/-- **Uniqueness of the search direction** if `A` has full row rank. -/
theorem IsPrimalDualDirection.eq {σ : ℝ} {p d d' : LPTriple m n}
    (hA : A.rank = Fintype.card m) (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2.2 i)
    (hd : IsPrimalDualDirection A σ p d) (hd' : IsPrimalDualDirection A σ p d') : d = d' := by
  obtain ⟨h1, h2⟩ := hd.fst_eq_and_snd_snd_eq hx hs hd'
  have h3 : d.2.1 ᵥ* A = d'.2.1 ᵥ* A := by
    rw [eq_neg_of_add_eq_zero_left hd.1, eq_neg_of_add_eq_zero_left hd'.1, h2]
  exact Prod.ext h1 (Prod.ext (vecMul_injective_of_rank_eq hA h3) h2)

/-- **The matrix of the Newton equations is nonsingular** [NW, Exercise 14.8][NW]: if `A` has
full row rank and `x, s > 0`, then the system (14.10) `Aᵀ Δλ + Δs = r₁`, `A Δx = r₂`,
`S Δx + X Δs = r₃` has exactly one solution for every right-hand side. -/
theorem existsUnique_lpNewton (hA : A.rank = Fintype.card m) {x s : n → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (r₁ : n → ℝ) (r₂ : m → ℝ) (r₃ : n → ℝ) :
    ∃! d : LPTriple m n, d.2.1 ᵥ* A + d.2.2 = r₁ ∧ A *ᵥ d.1 = r₂ ∧
      ∀ i, s i * d.1 i + x i * d.2.2 i = r₃ i := by
  have htop : LinearMap.range A.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_range_mulVecLin, hA,
      Module.finrank_fintype_fun_eq_card])
  obtain ⟨x₀, hx₀⟩ : r₂ ∈ LinearMap.range A.mulVecLin := htop ▸ Submodule.mem_top
  rw [mulVecLin_apply] at hx₀
  obtain ⟨u, y, hu, h⟩ := exists_mulVec_eq_zero_and (A := A) hx hs
    (fun i ↦ r₃ i - s i * x₀ i - x i * r₁ i)
  refine ⟨(x₀ + u, -y, r₁ + y ᵥ* A), ⟨?_, ?_, fun i ↦ ?_⟩, ?_⟩
  · simp [neg_vecMul]
  · simp [mulVec_add, hx₀, hu]
  · simp only [Pi.add_apply]; linear_combination h i
  · rintro ⟨d1, d2, d3⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    have e1 : (d2 + y) ᵥ* A + (d3 - (r₁ + y ᵥ* A)) = 0 := by
      rw [add_vecMul, ← h1]; abel
    have e2 : A *ᵥ (d1 - (x₀ + u)) = 0 := by rw [mulVec_sub, h2, mulVec_add, hx₀, hu]; simp
    have huv := dotProduct_eq_zero_of_vecMul_add_eq_zero e1 e2
    obtain ⟨h4, h5⟩ := eq_zero_of_mul_add_mul_eq_zero hx hs huv.ge fun i ↦ by
      simp only [Pi.sub_apply, Pi.add_apply]; linear_combination h3 i - h i
    rw [sub_eq_zero] at h4 h5
    have h6 : d2 ᵥ* A = (-y) ᵥ* A := by
      rw [h5] at h1
      rw [neg_vecMul]
      linear_combination h1
    rw [h4, h5, vecMul_injective_of_rank_eq hA h6]

/-- **[NW, Exercise 14.8][NW]**: for `x, s > 0`, the matrix of the Newton equations (14.10),
(14.16) is nonsingular iff `A` has full row rank. -/
theorem existsUnique_lpNewton_iff {x s : n → ℝ} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) :
    (∀ (r₁ : n → ℝ) (r₂ : m → ℝ) (r₃ : n → ℝ), ∃! d : LPTriple m n,
      d.2.1 ᵥ* A + d.2.2 = r₁ ∧ A *ᵥ d.1 = r₂ ∧ ∀ i, s i * d.1 i + x i * d.2.2 i = r₃ i) ↔
      A.rank = Fintype.card m := by
  refine ⟨fun h ↦ ?_, fun hA ↦ existsUnique_lpNewton hA hx hs⟩
  have hinj : Function.Injective A.vecMulLinear := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hy' : y ᵥ* A = 0 := hy
    obtain ⟨d, -, hd⟩ := h 0 0 0
    have h1 := hd (0, y, 0) ⟨by simp [hy'], by simp, by simp⟩
    have h2 := hd 0 ⟨by simp, by simp, by simp⟩
    exact congrArg (fun d : LPTriple m n ↦ d.2.1) (h1.trans h2.symm)
  have := LinearMap.finrank_range_of_inj hinj
  rw [range_vecMulLinear, finrank_span_range_row, Module.finrank_fintype_fun_eq_card] at this
  exact this

/-! ### Lemmas 14.1 and 14.2 -/

/-- A coordinate is bounded by the Euclidean norm: `|aᵢ| ≤ √(∑ aⱼ²)`. -/
theorem abs_le_sqrt_sum_sq (a : n → ℝ) (i : n) : |a i| ≤ √(∑ j, a j ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun j _ ↦ sq_nonneg _)
    (Finset.mem_univ i))

/-- **[NW, Lemma 14.1][NW]**: for `u, v : n → ℝ` with `uᵀ v ≥ 0`,
`‖U V e‖₂ ≤ 2^(-3/2) ‖u + v‖₂²`, written with `2^(-3/2) = √2 / 4`. -/
theorem sqrt_sum_mul_sq_le {u v : n → ℝ} (huv : 0 ≤ u ⬝ᵥ v) :
    √(∑ i, (u i * v i) ^ 2) ≤ √2 / 4 * ∑ i, (u i + v i) ^ 2 := by
  set w : n → ℝ := fun i ↦ u i * v i
  set P : n → ℝ := fun i ↦ max (w i) 0
  set M : n → ℝ := fun i ↦ max (-w i) 0
  have hP : ∀ i, 0 ≤ P i := fun i ↦ le_max_right _ _
  have hM : ∀ i, 0 ≤ M i := fun i ↦ le_max_right _ _
  have hw : ∀ i, w i = P i - M i := fun i ↦ by
    simp only [P, M]; rcases le_total (w i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hw2 : ∀ i, w i ^ 2 = P i ^ 2 + M i ^ 2 := fun i ↦ by
    simp only [P, M]; rcases le_total (w i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hPuv : ∀ i, P i ≤ (u i + v i) ^ 2 / 4 := fun i ↦
    max_le (by simp only [w]; nlinarith [sq_nonneg (u i - v i)]) (by positivity)
  have hsum : ∑ i, M i ≤ ∑ i, P i := by
    have : 0 ≤ ∑ i, w i := huv
    simp only [hw, Finset.sum_sub_distrib] at this
    linarith
  have hS : ∑ i, P i ≤ (∑ i, (u i + v i) ^ 2) / 4 := by
    rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ ↦ hPuv i
  have hP2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := P) fun i _ ↦ hP i
  have hM2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := M) fun i _ ↦ hM i
  have hPnn : 0 ≤ ∑ i, P i := Finset.sum_nonneg fun i _ ↦ hP i
  have hMnn : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ ↦ hM i
  have hT : 0 ≤ ∑ i, (u i + v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hsq : (√2 / 4 * ∑ i, (u i + v i) ^ 2) ^ 2 = (∑ i, (u i + v i) ^ 2) ^ 2 / 8 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hsplit : ∑ i, (u i * v i) ^ 2 = ∑ i, P i ^ 2 + ∑ i, M i ^ 2 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hw2 i
  rw [hsq, hsplit]
  have h1 := pow_le_pow_left₀ hMnn hsum 2
  have h2 := pow_le_pow_left₀ hPnn hS 2
  have h3 : ((∑ i, (u i + v i) ^ 2) / 4) ^ 2 = (∑ i, (u i + v i) ^ 2) ^ 2 / 16 := by ring
  linarith

/-- The scaled form of [NW, Lemma 14.1][NW] behind [NW, Lemma 14.2][NW]: for `x, s > 0` and
`uᵀ v ≥ 0`, `‖U V e‖₂ ≤ 2^(-3/2) ∑ (sᵢ uᵢ + xᵢ vᵢ)² / (xᵢ sᵢ)`; [NW] apply Lemma 14.1 to
`D⁻¹ u` and `D v` with `D = X^(1/2) S^(-1/2)`. -/
theorem sqrt_sum_mul_sq_le_of_pos {x s u v : n → ℝ} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (huv : 0 ≤ u ⬝ᵥ v) :
    √(∑ i, (u i * v i) ^ 2) ≤ √2 / 4 * ∑ i, (s i * u i + x i * v i) ^ 2 / (x i * s i) := by
  set a : n → ℝ := fun i ↦ √(s i / x i)
  set a' : n → ℝ := fun i ↦ √(x i / s i)
  have ha : ∀ i, a i * a' i = 1 := fun i ↦ by
    simp only [a, a']
    rw [← Real.sqrt_mul (div_nonneg (hs i).le (hx i).le), div_mul_div_comm, mul_comm (s i),
      div_self (mul_pos (hx i) (hs i)).ne', Real.sqrt_one]
  have ha2 : ∀ i, a i ^ 2 = s i / x i := fun i ↦ Real.sq_sqrt (div_nonneg (hs i).le (hx i).le)
  have ha2' : ∀ i, a' i ^ 2 = x i / s i := fun i ↦ Real.sq_sqrt (div_nonneg (hx i).le (hs i).le)
  have hprod : ∀ i, (u i * a i) * (v i * a' i) = u i * v i := fun i ↦ by
    rw [mul_mul_mul_comm, ha, mul_one]
  have hsum : ∀ i, (u i * a i + v i * a' i) ^ 2 = (s i * u i + x i * v i) ^ 2 / (x i * s i) :=
    fun i ↦ by
      have hxi := (hx i).ne'
      have hsi := (hs i).ne'
      calc (u i * a i + v i * a' i) ^ 2
          = u i ^ 2 * a i ^ 2 + 2 * ((u i * a i) * (v i * a' i)) + v i ^ 2 * a' i ^ 2 := by ring
        _ = _ := by rw [hprod, ha2, ha2']; field_simp; ring
  have h := sqrt_sum_mul_sq_le (u := fun i ↦ u i * a i) (v := fun i ↦ v i * a' i)
    (by simpa only [dotProduct, hprod] using huv)
  simpa only [hprod, hsum] using h

/-- The weighted sum in the proof of [NW, Lemma 14.2][NW]: if `x, s > 0`, `xᵢ sᵢ ≥ γ μ` for all
`i` with `μ = xᵀ s / n` and `γ > 0`, and `S u + X v = σ μ e - X S e`, then
`∑ (sᵢ uᵢ + xᵢ vᵢ)² / (xᵢ sᵢ) ≤ (1 - 2 σ + σ² / γ) n μ`. -/
theorem sum_sq_div_mul_le {x s u v : n → ℝ} {γ σ : ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∀ i, 0 < s i) (hcen : ∀ i, γ * dualityMeasure x s ≤ x i * s i) (hγ : 0 < γ)
    (h : ∀ i, s i * u i + x i * v i = σ * dualityMeasure x s - x i * s i) :
    ∑ i, (s i * u i + x i * v i) ^ 2 / (x i * s i) ≤
      (1 - 2 * σ + σ ^ 2 / γ) * (Fintype.card n * dualityMeasure x s) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [dualityMeasure, dotProduct]
  set μ := dualityMeasure x s
  have hμ : 0 < μ := dualityMeasure_pos hx hs
  have hterm : ∀ i, (s i * u i + x i * v i) ^ 2 / (x i * s i) ≤
      x i * s i - 2 * σ * μ + σ ^ 2 * μ / γ := fun i ↦ by
    have hw : 0 < x i * s i := mul_pos (hx i) (hs i)
    rw [h i, div_le_iff₀ hw]
    have h1 : σ ^ 2 * μ * μ ≤ σ ^ 2 * μ / γ * (x i * s i) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
      have := hcen i
      have h2 : 0 ≤ σ ^ 2 * μ := by positivity
      nlinarith
    nlinarith
  calc ∑ i, (s i * u i + x i * v i) ^ 2 / (x i * s i)
      ≤ ∑ i, (x i * s i - 2 * σ * μ + σ ^ 2 * μ / γ) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (1 - 2 * σ + σ ^ 2 / γ) * (Fintype.card n * μ) := by
        have hsum : ∑ i, x i * s i = Fintype.card n * μ := (card_mul_dualityMeasure x s).symm
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, hsum]
        field_simp

/-- **[NW, Lemma 14.2][NW] for vectors, sharp form**: if `x, s > 0`, `xᵢ sᵢ ≥ γ μ` for all `i`
with `μ = xᵀ s / n` and `γ > 0`, `uᵀ v ≥ 0` and `S u + X v = σ μ e - X S e`, then
`‖U V e‖₂ ≤ 2^(-3/2) (1 - 2 σ + σ² / γ) n μ`, the bound before the last step of [NW]'s proof.
For linear programs `u = Δx`, `v = Δs` and `uᵀ v = 0`; the inequality `uᵀ v ≥ 0` is the case of
convex quadratic programs [NW, Section 16.6][NW]. -/
theorem sqrt_sum_mul_sq_le_of_forall_le_mul' {x s u v : n → ℝ} {γ σ : ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∀ i, 0 < s i) (hcen : ∀ i, γ * dualityMeasure x s ≤ x i * s i) (hγ : 0 < γ)
    (huv : 0 ≤ u ⬝ᵥ v) (h : ∀ i, s i * u i + x i * v i = σ * dualityMeasure x s - x i * s i) :
    √(∑ i, (u i * v i) ^ 2) ≤
      √2 / 4 * ((1 - 2 * σ + σ ^ 2 / γ) * (Fintype.card n * dualityMeasure x s)) :=
  (sqrt_sum_mul_sq_le_of_pos hx hs huv).trans
    (mul_le_mul_of_nonneg_left (sum_sq_div_mul_le hx hs hcen hγ h) (by positivity))

/-- **[NW, Lemma 14.2][NW] for vectors**: under the hypotheses of
`ConvexAnalysis.sqrt_sum_mul_sq_le_of_forall_le_mul'` and `σ ∈ [0, 1]`,
`‖U V e‖₂ ≤ 2^(-3/2) (1 + 1/γ) n μ`. -/
theorem sqrt_sum_mul_sq_le_of_forall_le_mul {x s u v : n → ℝ} {γ σ : ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∀ i, 0 < s i) (hcen : ∀ i, γ * dualityMeasure x s ≤ x i * s i) (hγ : 0 < γ)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (huv : 0 ≤ u ⬝ᵥ v)
    (h : ∀ i, s i * u i + x i * v i = σ * dualityMeasure x s - x i * s i) :
    √(∑ i, (u i * v i) ^ 2) ≤ √2 / 4 * ((1 + 1 / γ) * (Fintype.card n * dualityMeasure x s)) := by
  refine (sqrt_sum_mul_sq_le_of_forall_le_mul' hx hs hcen hγ huv h).trans ?_
  have hμ : 0 ≤ Fintype.card n * dualityMeasure x s :=
    mul_nonneg (Nat.cast_nonneg _) (dualityMeasure_nonneg (fun i ↦ (hx i).le) fun i ↦ (hs i).le)
  have hc : 1 - 2 * σ + σ ^ 2 / γ ≤ 1 + 1 / γ := by
    have : σ ^ 2 / γ ≤ 1 / γ := by gcongr; nlinarith
    linarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hμ) (by positivity)

namespace IsPrimalDualDirection

variable {γ σ : ℝ} {p d : LPTriple m n}

/-- **[NW, Lemma 14.2][NW], sharp form**: for a triple in `N₋∞(γ)` and the search direction with
centering parameter `σ`, `‖ΔX ΔS e‖₂ ≤ 2^(-3/2) (1 - 2 σ + σ² / γ) n μ`, the bound before the
last step of [NW]'s proof. -/
theorem sqrt_sum_mul_sq_le_of_mem_lpWideNbhd' (hp : p ∈ lpWideNbhd A b c γ) (hγ : 0 < γ)
    (hd : IsPrimalDualDirection A σ p d) :
    √(∑ i, (d.1 i * d.2.2 i) ^ 2) ≤
      √2 / 4 * ((1 - 2 * σ + σ ^ 2 / γ) * (Fintype.card n * dualityMeasure p.1 p.2.2)) :=
  sqrt_sum_mul_sq_le_of_forall_le_mul' hp.1.2.2.1 hp.1.2.2.2 hp.2 hγ hd.dotProduct_eq_zero.ge
    hd.2.2

/-- **[NW, Lemma 14.2][NW]**: for a triple in `N₋∞(γ)` and the search direction with centering
parameter `σ ∈ [0, 1]`, `‖ΔX ΔS e‖₂ ≤ 2^(-3/2) (1 + 1/γ) n μ`. -/
theorem sqrt_sum_mul_sq_le_of_mem_lpWideNbhd (hp : p ∈ lpWideNbhd A b c γ) (hγ : 0 < γ)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hd : IsPrimalDualDirection A σ p d) :
    √(∑ i, (d.1 i * d.2.2 i) ^ 2) ≤
      √2 / 4 * ((1 + 1 / γ) * (Fintype.card n * dualityMeasure p.1 p.2.2)) :=
  sqrt_sum_mul_sq_le_of_forall_le_mul hp.1.2.2.1 hp.1.2.2.2 hp.2 hγ hσ hσ1
    hd.dotProduct_eq_zero.ge hd.2.2

end IsPrimalDualDirection

/-! ### The long-step path-following method -/

/-- The lower bound `2^(3/2) γ (1 - γ) / (1 + γ) · σ / n` of [NW, (14.27)][NW] on the step length
of the long-step method: steps up to this length stay in `N₋∞(γ)` [NW, (14.26)][NW]. -/
noncomputable def longStepBound (γ σ : ℝ) (N : ℕ) : ℝ :=
  2 * √2 * γ * (1 - γ) / (1 + γ) * σ / N

/-- The constant `δ = 2^(3/2) γ (1 - γ) / (1 + γ) · min (σmin (1 - σmin)) (σmax (1 - σmax))` of
[NW, Theorem 14.3][NW], independent of `n`. -/
noncomputable def longStepDelta (γ σmin σmax : ℝ) : ℝ :=
  2 * √2 * γ * (1 - γ) / (1 + γ) * min (σmin * (1 - σmin)) (σmax * (1 - σmax))

/-- `√2 ≤ 2`, used in the bounds on the step lengths. -/
theorem sqrt_two_le_two : √2 ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- The coefficient `2^(3/2) γ (1 - γ) / (1 + γ)` of (14.27) and of `δ` is at most `√2 / 2` for
`γ ∈ [0, 1]`. -/
private theorem coeff_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    2 * √2 * γ * (1 - γ) / (1 + γ) ≤ √2 / 2 := by
  have h1 : 0 ≤ 1 - γ := by linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.sqrt_nonneg 2, mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg hγ h1),
    sq_nonneg (γ - 1 / 2)]

/-- The bound (14.27) is nonnegative for `γ ∈ [0, 1]` and `σ ≥ 0`. -/
theorem longStepBound_nonneg {γ σ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ : 0 ≤ σ) (N : ℕ) :
    0 ≤ longStepBound γ σ N := by
  unfold longStepBound
  have : 0 ≤ 1 - γ := by linarith
  positivity

/-- The bound (14.27) is less than `1` (at most `√2 / 2`) for `γ ∈ [0, 1]`, `σ ∈ [0, 1]` and
`n ≥ 1`, so steps up to it lie in `[0, 1]`. -/
theorem longStepBound_lt_one {γ σ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {N : ℕ} (hN : N ≠ 0) : longStepBound γ σ N < 1 := by
  unfold longStepBound
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  have h1 : 0 ≤ 1 - γ := by linarith
  have h3 := coeff_le hγ hγ1
  have h4 : 0 ≤ 2 * √2 * γ * (1 - γ) / (1 + γ) := by positivity
  calc 2 * √2 * γ * (1 - γ) / (1 + γ) * σ / N ≤ 2 * √2 * γ * (1 - γ) / (1 + γ) * σ :=
        div_le_self (by positivity) hN1
    _ ≤ √2 / 2 * 1 := mul_le_mul h3 hσ1 hσ (by positivity)
    _ < 1 := by nlinarith [sqrt_two_le_two, Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2
        by norm_num)]

/-- A point that moves along a segment cannot leave the positive orthant of `ℝ²` without
passing through a point where the product of the coordinates vanishes: if `a, b > 0`, `α ≥ 0` and
`(a + t u) (b + t v) > 0` for all `t ∈ [0, α]`, then `a + α u > 0` and `b + α v > 0`. -/
theorem pos_of_forall_mul_pos {a b u v α : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ α)
    (h : ∀ t ∈ Icc 0 α, 0 < (a + t * u) * (b + t * v)) : 0 < a + α * u ∧ 0 < b + α * v := by
  have key : ∀ {a b u v : ℝ}, 0 < a → (∀ t ∈ Icc 0 α, 0 < (a + t * u) * (b + t * v)) →
      0 < a + α * u := by
    intro a b u v ha h
    by_contra hneg
    push Not at hneg
    have hu : u < 0 := by
      by_contra hu; push Not at hu; nlinarith [mul_nonneg hα hu]
    have ht : a / -u ∈ Icc 0 α := ⟨by
      have : 0 < -u := by linarith
      positivity, by rw [div_le_iff₀ (by linarith)]; linarith⟩
    have hu0 : u ≠ 0 := hu.ne
    have h0 : a + a / -u * u = 0 := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hu0, add_neg_cancel]
    have := h _ ht
    rw [h0, zero_mul] at this
    exact lt_irrefl _ this
  exact ⟨key ha h, key hb fun t ht ↦ by rw [mul_comm]; exact h t ht⟩

namespace IsPrimalDualDirection

variable {γ σ : ℝ} {p d : LPTriple m n}

/-- The products along the step stay above `γ μ(t)` for `t ∈ [0, ᾱ]`, `ᾱ` the bound (14.27). -/
private theorem le_add_smul_mul (hp : p ∈ lpWideNbhd A b c γ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hd : IsPrimalDualDirection A σ p d) {t : ℝ} (ht : 0 ≤ t)
    (htle : t ≤ longStepBound γ σ (Fintype.card n)) (i : n) :
    γ * ((1 - t * (1 - σ)) * dualityMeasure p.1 p.2.2) ≤
      (p + t • d).1 i * (p + t • d).2.2 i := by
  have : Nonempty n := ⟨i⟩
  have hN : 0 < (Fintype.card n : ℝ) := by positivity
  have hμ : 0 < dualityMeasure p.1 p.2.2 := dualityMeasure_pos hp.1.2.2.1 hp.1.2.2.2
  have ht1 : t ≤ 1 := htle.trans (longStepBound_lt_one hγ.le hγ1 hσ hσ1 Fintype.card_ne_zero).le
  have hB := hd.sqrt_sum_mul_sq_le_of_mem_lpWideNbhd hp hγ hσ hσ1
  have hi : |d.1 i * d.2.2 i| ≤ √(∑ j, (d.1 j * d.2.2 j) ^ 2) :=
    abs_le_sqrt_sum_sq (fun j ↦ d.1 j * d.2.2 j) i
  have hprod := abs_le.1 (hi.trans hB) |>.1
  have hcen := hp.2 i
  rw [hd.add_smul_mul]
  -- the condition `t B ≤ σ μ (1 - γ)` with `B` the bound of Lemma 14.2
  set B := √2 / 4 * ((1 + 1 / γ) * (Fintype.card n * dualityMeasure p.1 p.2.2)) with hBdef
  have hkey : t * B ≤ σ * dualityMeasure p.1 p.2.2 * (1 - γ) := by
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB0 : 0 ≤ B := by positivity
    calc t * B ≤ longStepBound γ σ (Fintype.card n) * B := mul_le_mul_of_nonneg_right htle hB0
      _ = σ * dualityMeasure p.1 p.2.2 * (1 - γ) := by
          rw [hBdef]
          unfold longStepBound
          field_simp
          rw [hsq]
          ring
  have h1 : (1 - t) * (γ * dualityMeasure p.1 p.2.2) ≤ (1 - t) * (p.1 i * p.2.2 i) :=
    mul_le_mul_of_nonneg_left hcen (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hprod (sq_nonneg t)]

/-- **[NW, (14.26)][NW]**: steps of length up to `ᾱ = 2^(3/2) γ (1 - γ) / (1 + γ) · σ / n` from
a triple in `N₋∞(γ)` stay in `N₋∞(γ)`, for `γ ∈ (0, 1]` and `σ ∈ [0, 1]`. This includes the
strict positivity of the new triple, which [NW] leave to the reader ("it is not difficult to
show"). -/
theorem add_smul_mem_lpWideNbhd (hp : p ∈ lpWideNbhd A b c γ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hd : IsPrimalDualDirection A σ p d) {α : ℝ} (hα : 0 ≤ α)
    (hαle : α ≤ longStepBound γ σ (Fintype.card n)) : p + α • d ∈ lpWideNbhd A b c γ := by
  refine ⟨⟨hd.vecMul_add_smul hp.1.1 α, hd.mulVec_add_smul hp.1.2.1 α, ?_, ?_⟩, fun i ↦ ?_⟩
  rotate_right
  · rw [hd.dualityMeasure_add_smul]
    exact hd.le_add_smul_mul hp hγ hγ1 hσ hσ1 hα hαle i
  all_goals
    intro i
    have : Nonempty n := ⟨i⟩
    have hμ : 0 < dualityMeasure p.1 p.2.2 := dualityMeasure_pos hp.1.2.2.1 hp.1.2.2.2
    have hpos := pos_of_forall_mul_pos (hp.1.2.2.1 i) (hp.1.2.2.2 i) hα
      (u := d.1 i) (v := d.2.2 i) fun t ht ↦ by
        have h := hd.le_add_smul_mul hp hγ hγ1 hσ hσ1 ht.1 (ht.2.trans hαle) i
        have ht1 : t < 1 := (ht.2.trans hαle).trans_lt
          (longStepBound_lt_one hγ.le hγ1 hσ hσ1 Fintype.card_ne_zero)
        have : t * (1 - σ) ≤ t := by nlinarith [ht.1]
        have : 0 < 1 - t * (1 - σ) := by linarith
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul] at h
        exact lt_of_lt_of_le (by positivity) h
  · simpa using hpos.1
  · simpa using hpos.2

/-- **[NW, (14.29)][NW]**: a step of length `α ≥ ᾱ` (the bound (14.27)) reduces the duality
measure to at most `(1 - 2^(3/2) γ (1 - γ) / (1 + γ) · σ (1 - σ) / n) μ`. -/
theorem dualityMeasure_add_smul_le (hd : IsPrimalDualDirection A σ p d)
    (hμ : 0 ≤ dualityMeasure p.1 p.2.2) (hσ1 : σ ≤ 1) {α : ℝ}
    (hα : longStepBound γ σ (Fintype.card n) ≤ α) :
    dualityMeasure (p + α • d).1 (p + α • d).2.2 ≤
      (1 - 2 * √2 * γ * (1 - γ) / (1 + γ) * (σ * (1 - σ)) / Fintype.card n) *
        dualityMeasure p.1 p.2.2 := by
  rw [hd.dualityMeasure_add_smul]
  have : 1 - α * (1 - σ) ≤ 1 - longStepBound γ σ (Fintype.card n) * (1 - σ) := by
    nlinarith
  calc _ ≤ (1 - longStepBound γ σ (Fintype.card n) * (1 - σ)) * dualityMeasure p.1 p.2.2 :=
        mul_le_mul_of_nonneg_right this hμ
    _ = _ := by unfold longStepBound; ring

end IsPrimalDualDirection

variable (A b c) in
/-- One step of the **long-step path-following method** [NW, Algorithm 14.2][NW], with any
admissible step: `σ ∈ [σmin, σmax]`, `d` solves the step equations (14.16), and the step length
`α ∈ [ᾱ, 1]` is at least the bound (14.27) and keeps the new triple in `N₋∞(γ)`. NW's rule, the
largest such `α`, is `ConvexAnalysis.IsLongStepMax`; its steps are steps of this relation
(`ConvexAnalysis.IsLongStepMax.isLongStep`). -/
def IsLongStep (γ σmin σmax : ℝ) (p q : LPTriple m n) : Prop :=
  ∃ σ ∈ Icc σmin σmax, ∃ d, IsPrimalDualDirection A σ p d ∧
    ∃ α ∈ Icc (longStepBound γ σ (Fintype.card n)) 1,
      p + α • d ∈ lpWideNbhd A b c γ ∧ q = p + α • d

variable (A b c) in
/-- One step of [NW, Algorithm 14.2][NW] as stated: `σ ∈ [σmin, σmax]`, `d` solves the step
equations (14.10) (with zero residuals), and `α` is the largest value in `[0, 1]` with
`p + α d ∈ N₋∞(γ)` (14.20). -/
def IsLongStepMax (γ σmin σmax : ℝ) (p q : LPTriple m n) : Prop :=
  ∃ σ ∈ Icc σmin σmax, ∃ d, IsPrimalDualDirection A σ p d ∧
    ∃ α, IsGreatest {α ∈ Icc (0 : ℝ) 1 | p + α • d ∈ lpWideNbhd A b c γ} α ∧ q = p + α • d

/-- The **largest step exists** in [NW, (14.20)][NW]: for `p ∈ N₋∞(γ)`, `γ > 0` and
`σ ∈ (0, 1]`, the set of `α ∈ [0, 1]` with `p + α d ∈ N₋∞(γ)` is closed (positivity cannot be
lost at a limit, since `xᵢ sᵢ ≥ γ μ(α) > 0` there), so it has a largest element. -/
theorem IsPrimalDualDirection.exists_isGreatest {γ σ : ℝ} {p d : LPTriple m n}
    (hp : p ∈ lpWideNbhd A b c γ) (hγ : 0 < γ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hd : IsPrimalDualDirection A σ p d) :
    ∃ α, IsGreatest {α ∈ Icc (0 : ℝ) 1 | p + α • d ∈ lpWideNbhd A b c γ} α := by
  set S := {α ∈ Icc (0 : ℝ) 1 | p + α • d ∈ lpWideNbhd A b c γ}
  set μ := dualityMeasure p.1 p.2.2
  have hS : S = Icc 0 1 ∩ ⋂ i, ({α | 0 ≤ p.1 i + α * d.1 i} ∩ {α | 0 ≤ p.2.2 i + α * d.2.2 i} ∩
      {α | γ * ((1 - α * (1 - σ)) * μ) ≤ (p.1 i + α * d.1 i) * (p.2.2 i + α * d.2.2 i)}) := by
    ext α
    simp only [S, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hα, ⟨-, -, hx, hs⟩, hcen⟩
      refine ⟨hα, fun i ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
      · simpa using (hx i).le
      · simpa using (hs i).le
      · have := hcen i
        rw [hd.dualityMeasure_add_smul] at this
        simpa using this
    · rintro ⟨hα, h⟩
      have hpos : ∀ i, 0 < (p.1 i + α * d.1 i) * (p.2.2 i + α * d.2.2 i) := fun i ↦ by
        have : Nonempty n := ⟨i⟩
        have hμ : 0 < μ := dualityMeasure_pos hp.1.2.2.1 hp.1.2.2.2
        have : 0 < 1 - α * (1 - σ) := by nlinarith [hα.1, hα.2]
        exact lt_of_lt_of_le (by positivity) (h i).2
      refine ⟨hα, ⟨hd.vecMul_add_smul hp.1.1 α, hd.mulVec_add_smul hp.1.2.1 α, fun i ↦ ?_,
        fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine lt_of_le_of_ne (h i).1.1 fun h0 ↦ ?_
        simpa [← h0] using hpos i
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine lt_of_le_of_ne (h i).1.2 fun h0 ↦ ?_
        simpa [← h0] using hpos i
      · rw [hd.dualityMeasure_add_smul]
        simpa using (h i).2
  have hclosed : IsClosed S := by
    rw [hS]
    refine isClosed_Icc.inter (isClosed_iInter fun i ↦ ?_)
    refine ((isClosed_le continuous_const ?_).inter (isClosed_le continuous_const ?_)).inter
      (isClosed_le ?_ ?_) <;> fun_prop
  have hcpt : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed fun α hα ↦ hα.1
  exact hcpt.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hp⟩

/-- **Algorithm 14.2 can always proceed**: from every `p ∈ N₋∞(γ)` there is a step of
[NW, Algorithm 14.2][NW], for every `A` (no rank condition), `γ > 0` and
`0 < σmin ≤ σmax ≤ 1`. -/
theorem exists_isLongStepMax {γ σmin σmax : ℝ} {p : LPTriple m n}
    (hp : p ∈ lpWideNbhd A b c γ) (hγ : 0 < γ) (hσmin : 0 < σmin) (hσ : σmin ≤ σmax)
    (hσmax : σmax ≤ 1) : ∃ q, IsLongStepMax A b c γ σmin σmax p q := by
  obtain ⟨d, hd⟩ := exists_isPrimalDualDirection (A := A) hp.1.2.2.1 hp.1.2.2.2 σmin
  obtain ⟨α, hα⟩ := hd.exists_isGreatest hp hγ hσmin (hσ.trans hσmax)
  exact ⟨_, σmin, ⟨le_rfl, hσ⟩, d, hd, α, hα, rfl⟩

/-- **NW's step is admissible**: a step of [NW, Algorithm 14.2][NW] from `p ∈ N₋∞(γ)` has
`α ≥ ᾱ` [NW, (14.27)][NW], so it is a step of `ConvexAnalysis.IsLongStep`. -/
theorem IsLongStepMax.isLongStep {γ σmin σmax : ℝ} {p q : LPTriple m n}
    (h : IsLongStepMax A b c γ σmin σmax p q) (hp : p ∈ lpWideNbhd A b c γ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hσmin : 0 ≤ σmin) (hσmax : σmax ≤ 1) : IsLongStep A b c γ σmin σmax p q := by
  obtain ⟨σ, hσ, d, hd, α, hα, rfl⟩ := h
  have hσ0 : 0 ≤ σ := hσmin.trans hσ.1
  have hσ1 : σ ≤ 1 := hσ.2.trans hσmax
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨σ, hσ, d, hd, α, ⟨?_, hα.1.1.2⟩, hα.1.2, rfl⟩
    simp [longStepBound, hα.1.1.1]
  have hbar := hd.add_smul_mem_lpWideNbhd hp hγ hγ1 hσ0 hσ1
    (longStepBound_nonneg hγ.le hγ1 hσ0 _) le_rfl
  have hle := hα.2 ⟨⟨longStepBound_nonneg hγ.le hγ1 hσ0 _,
    (longStepBound_lt_one hγ.le hγ1 hσ0 hσ1 Fintype.card_ne_zero).le⟩, hbar⟩
  exact ⟨σ, hσ, d, hd, α, ⟨hle, hα.1.1.2⟩, hα.1.2, rfl⟩

/-- Steps of [NW, Algorithm 14.2][NW] stay in `N₋∞(γ)`. -/
theorem IsLongStepMax.mem_lpWideNbhd {γ σmin σmax : ℝ} {p q : LPTriple m n}
    (h : IsLongStepMax A b c γ σmin σmax p q) : q ∈ lpWideNbhd A b c γ := by
  obtain ⟨σ, -, d, -, α, hα, rfl⟩ := h
  exact hα.1.2

/-- **Runs of a step relation**: if every point of `S` has an `R`-successor in `S`, then from
every `p₀ ∈ S` there is an infinite run of `R`. -/
theorem exists_seq_of_forall_exists {α : Type*} {S : Set α} {R : α → α → Prop}
    (h : ∀ p ∈ S, ∃ q ∈ S, R p q) {p₀ : α} (hp₀ : p₀ ∈ S) :
    ∃ p : ℕ → α, p 0 = p₀ ∧ ∀ k, R (p k) (p (k + 1)) := by
  have h' : ∀ q : S, ∃ q' : S, R q q' := fun q ↦
    let ⟨q', hq', hR⟩ := h q q.2
    ⟨⟨q', hq'⟩, hR⟩
  choose g hg using h'
  refine ⟨fun k ↦ (g^[k] ⟨p₀, hp₀⟩ : S), rfl, fun k ↦ ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hg _

/-- **Algorithm 14.2 runs forever**: from every `p₀ ∈ N₋∞(γ)` there is an infinite run of
[NW, Algorithm 14.2][NW], for every `A`, `γ > 0` and `0 < σmin ≤ σmax ≤ 1`. -/
theorem exists_seq_isLongStepMax {γ σmin σmax : ℝ} {p₀ : LPTriple m n}
    (hp : p₀ ∈ lpWideNbhd A b c γ) (hγ : 0 < γ) (hσmin : 0 < σmin) (hσ : σmin ≤ σmax)
    (hσmax : σmax ≤ 1) :
    ∃ p : ℕ → LPTriple m n, p 0 = p₀ ∧ ∀ k, IsLongStepMax A b c γ σmin σmax (p k) (p (k + 1)) :=
  exists_seq_of_forall_exists (fun _ hq ↦
    let ⟨q', hq'⟩ := exists_isLongStepMax hq hγ hσmin hσ hσmax
    ⟨q', hq'.mem_lpWideNbhd, hq'⟩) hp

/-! ### Theorems 14.3 and 14.4 -/

/-- `σ (1 - σ)` is concave, so on `[a, b]` it is at least its smaller value at an endpoint:
`min (a (1 - a)) (b (1 - b)) ≤ σ (1 - σ)` for `σ ∈ [a, b]`. -/
theorem min_le_mul_one_sub {a b σ : ℝ} (ha : a ≤ σ) (hb : σ ≤ b) :
    min (a * (1 - a)) (b * (1 - b)) ≤ σ * (1 - σ) := by
  rcases le_total (a + σ) 1 with h | h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

/-- `δ > 0` for `γ ∈ (0, 1)` and `0 < σmin ≤ σmax < 1`. -/
theorem longStepDelta_pos {γ σmin σmax : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hσmin : 0 < σmin)
    (hσ : σmin ≤ σmax) (hσmax : σmax < 1) : 0 < longStepDelta γ σmin σmax := by
  unfold longStepDelta
  have h1 : 0 < 1 - γ := by linarith
  have h2 : 0 < min (σmin * (1 - σmin)) (σmax * (1 - σmax)) :=
    lt_min (mul_pos hσmin (by linarith)) (mul_pos (by linarith) (by linarith))
  positivity

/-- `δ ≤ 1` for `γ ∈ [0, 1]`, so `1 - δ / n ≥ 0` for `n ≥ 1`. -/
theorem longStepDelta_le_one {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (σmin σmax : ℝ) :
    longStepDelta γ σmin σmax ≤ 1 := by
  unfold longStepDelta
  have h0 : 0 ≤ 2 * √2 * γ * (1 - γ) / (1 + γ) := by
    have : 0 ≤ 1 - γ := by linarith
    positivity
  have hmin : min (σmin * (1 - σmin)) (σmax * (1 - σmax)) ≤ 1 / 4 :=
    (min_le_left _ _).trans (by nlinarith [sq_nonneg (σmin - 1 / 2)])
  calc _ ≤ 2 * √2 * γ * (1 - γ) / (1 + γ) * (1 / 4) := mul_le_mul_of_nonneg_left hmin h0
    _ ≤ √2 / 2 * (1 / 4) := mul_le_mul_of_nonneg_right (coeff_le hγ hγ1) (by norm_num)
    _ ≤ 1 := by nlinarith [sqrt_two_le_two]

/-- `δ ≥ 0` for `γ ∈ [0, 1]` and `0 ≤ σmin ≤ σmax ≤ 1`. -/
theorem longStepDelta_nonneg {γ σmin σmax : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσmin : 0 ≤ σmin)
    (hσ : σmin ≤ σmax) (hσmax : σmax ≤ 1) : 0 ≤ longStepDelta γ σmin σmax := by
  unfold longStepDelta
  have h1 : 0 ≤ 1 - γ := by linarith
  have h2 : 0 ≤ min (σmin * (1 - σmin)) (σmax * (1 - σmax)) :=
    le_min (mul_nonneg hσmin (by linarith)) (mul_nonneg (by linarith) (by linarith))
  positivity

/-- `1 - δ / n ≥ 0` for `δ ≤ 1` (also for `n = 0`, where `δ / n = 0`). -/
theorem one_sub_div_card_nonneg {δ : ℝ} (hδ : δ ≤ 1) :
    0 ≤ 1 - δ / Fintype.card n := by
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hn | hn
  · simp [hn]
  · have : δ / Fintype.card n ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hn)]
      exact hδ.trans (by exact_mod_cast hn)
    linarith

/-- The iteration count of linear convergence: `(1 - q)ᵏ ≤ ε` for `0 < q ≤ 1`, `ε > 0` and
`k ≥ C log (1 / ε)` with `C q = 1`. -/
theorem one_sub_pow_le {q C ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hC : C * q = 1)
    (hε : 0 < ε) {k : ℕ} (hk : C * Real.log (1 / ε) ≤ k) : (1 - q) ^ k ≤ ε := by
  calc (1 - q) ^ k ≤ Real.exp (-q) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) k
    _ = Real.exp (k * -q) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (Real.log ε) := by
        refine Real.exp_le_exp.2 ?_
        rw [one_div, Real.log_inv] at hk
        have := mul_le_mul_of_nonneg_right hk hq.le
        rw [mul_right_comm, hC, one_mul] at this
        linarith
    _ = ε := Real.exp_log hε

/-- Steps of the long-step method stay in `N₋∞(γ)`. -/
theorem IsLongStep.mem_lpWideNbhd {γ σmin σmax : ℝ} {p q : LPTriple m n}
    (h : IsLongStep A b c γ σmin σmax p q) : q ∈ lpWideNbhd A b c γ := by
  obtain ⟨σ, -, d, -, α, -, hq, rfl⟩ := h
  exact hq

/-- **[NW, Theorem 14.3][NW]**: a step of the long-step path-following method reduces the duality
measure by the factor `1 - δ / n`, with `δ = 2^(3/2) γ (1 - γ) / (1 + γ) ·
min (σmin (1 - σmin)) (σmax (1 - σmax))` independent of `n` (`ConvexAnalysis.longStepDelta`;
`δ > 0` for `γ ∈ (0, 1)` and `0 < σmin ≤ σmax < 1` by `ConvexAnalysis.longStepDelta_pos`). The
step is any admissible step (`ConvexAnalysis.IsLongStep`); NW's largest step is
`ConvexAnalysis.IsLongStepMax.dualityMeasure_le`. Only `γ ∈ [0, 1]` and `σmax ≤ 1` are needed
here. -/
theorem IsLongStep.dualityMeasure_le {γ σmin σmax : ℝ} {p q : LPTriple m n}
    (h : IsLongStep A b c γ σmin σmax p q) (hp : p ∈ lpPrimalDualSet A b c) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hσmax : σmax ≤ 1) :
    dualityMeasure q.1 q.2.2 ≤
      (1 - longStepDelta γ σmin σmax / Fintype.card n) * dualityMeasure p.1 p.2.2 := by
  obtain ⟨σ, hσ, d, hd, α, hα, -, rfl⟩ := h
  have hμ := dualityMeasure_nonneg hp.2.2.1 hp.2.2.2
  refine (hd.dualityMeasure_add_smul_le hμ (hσ.2.trans hσmax) hα.1).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hμ
  have h0 : 0 ≤ 2 * √2 * γ * (1 - γ) / (1 + γ) := by
    have : 0 ≤ 1 - γ := by linarith
    positivity
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (min_le_mul_one_sub hσ.1 hσ.2) h0) (Nat.cast_nonneg (Fintype.card n))
  unfold longStepDelta
  linarith

/-- **[NW, Theorem 14.3][NW] for NW's rule**: a step of [NW, Algorithm 14.2][NW] with the largest
step length from `p ∈ N₋∞(γ)`, `γ ∈ (0, 1]`, `0 ≤ σmin`, `σmax ≤ 1`, has
`μ⁺ ≤ (1 - δ / n) μ`. -/
theorem IsLongStepMax.dualityMeasure_le {γ σmin σmax : ℝ} {p q : LPTriple m n}
    (h : IsLongStepMax A b c γ σmin σmax p q) (hp : p ∈ lpWideNbhd A b c γ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hσmin : 0 ≤ σmin) (hσmax : σmax ≤ 1) :
    dualityMeasure q.1 q.2.2 ≤
      (1 - longStepDelta γ σmin σmax / Fintype.card n) * dualityMeasure p.1 p.2.2 :=
  (h.isLongStep hp hγ hγ1 hσmin hσmax).dualityMeasure_le (lpStrictPrimalDualSet_subset hp.1)
    hγ.le hγ1 hσmax

variable {γ σmin σmax : ℝ} {p : ℕ → LPTriple m n}

/-- **Runs of NW's rule are runs of the long-step method**: a run of [NW, Algorithm 14.2][NW]
from `p 0 ∈ N₋∞(γ)`, `γ ∈ (0, 1]`, `0 ≤ σmin`, `σmax ≤ 1`, is a run of
`ConvexAnalysis.IsLongStep`. -/
theorem longStepMax_isLongStep (h0 : p 0 ∈ lpWideNbhd A b c γ)
    (h : ∀ k, IsLongStepMax A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hσmin : 0 ≤ σmin) (hσmax : σmax ≤ 1) (k : ℕ) :
    IsLongStep A b c γ σmin σmax (p k) (p (k + 1)) := by
  refine (h k).isLongStep ?_ hγ hγ1 hσmin hσmax
  cases k with
  | zero => exact h0
  | succ k => exact (h k).mem_lpWideNbhd

/-- **Linear convergence of the duality measure** ([NW, Theorem 14.3][NW] along a run): the
iterates of the long-step method from `p 0 ∈ N₋∞(γ)` stay in `N₋∞(γ)` and
`μ k ≤ (1 - δ / n)ᵏ μ 0`. -/
theorem longStep_dualityMeasure_le_pow (h0 : p 0 ∈ lpWideNbhd A b c γ)
    (h : ∀ k, IsLongStep A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hσmax : σmax ≤ 1) (k : ℕ) :
    p k ∈ lpWideNbhd A b c γ ∧ dualityMeasure (p k).1 (p k).2.2 ≤
      (1 - longStepDelta γ σmin σmax / Fintype.card n) ^ k *
        dualityMeasure (p 0).1 (p 0).2.2 := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    refine ⟨(h k).mem_lpWideNbhd, ?_⟩
    have hr := one_sub_div_card_nonneg (n := n) (longStepDelta_le_one hγ hγ1 σmin σmax)
    calc _ ≤ (1 - longStepDelta γ σmin σmax / Fintype.card n) * dualityMeasure (p k).1 (p k).2.2 :=
          (h k).dualityMeasure_le (lpStrictPrimalDualSet_subset ih.1.1) hγ hγ1 hσmax
      _ ≤ (1 - longStepDelta γ σmin σmax / Fintype.card n) *
          ((1 - longStepDelta γ σmin σmax / Fintype.card n) ^ k *
            dualityMeasure (p 0).1 (p 0).2.2) := mul_le_mul_of_nonneg_left ih.2 hr
      _ = _ := by ring

/-- **[NW, Theorem 14.4][NW]**: for `ε > 0`, the long-step method from `p 0 ∈ N₋∞(γ)` with
`γ ∈ (0, 1)` and `0 < σmin ≤ σmax < 1` has `μ k ≤ ε μ 0` for all
`k ≥ (n / δ) log (1 / ε)`, with `δ` of Theorem 14.3; so `O (n log (1 / ε))` iterations reduce the
duality measure by the factor `ε`. -/
theorem longStep_dualityMeasure_le (h0 : p 0 ∈ lpWideNbhd A b c γ)
    (h : ∀ k, IsLongStep A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hσmin : 0 < σmin) (hσ : σmin ≤ σmax) (hσmax : σmax < 1) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : Fintype.card n / longStepDelta γ σmin σmax * Real.log (1 / ε) ≤ k) :
    dualityMeasure (p k).1 (p k).2.2 ≤ ε * dualityMeasure (p 0).1 (p 0).2.2 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [dualityMeasure]
  have hδ := longStepDelta_pos hγ hγ1 hσmin hσ hσmax
  have hN : (0 : ℝ) < Fintype.card n := by positivity
  have hμ0 : 0 ≤ dualityMeasure (p 0).1 (p 0).2.2 :=
    dualityMeasure_nonneg (fun i ↦ (h0.1.2.2.1 i).le) fun i ↦ (h0.1.2.2.2 i).le
  have hq1 : longStepDelta γ σmin σmax / Fintype.card n ≤ 1 := by
    have := one_sub_div_card_nonneg (n := n) (longStepDelta_le_one hγ.le hγ1.le σmin σmax)
    linarith
  refine (longStep_dualityMeasure_le_pow h0 h hγ.le hγ1.le hσmax.le k).2.trans
    (mul_le_mul_of_nonneg_right (one_sub_pow_le (div_pos hδ hN) hq1 ?_ hε hk) hμ0)
  field_simp

/-- **[NW, Theorem 14.4][NW] for NW's rule**: the bound `μ k ≤ ε μ 0` for
`k ≥ (n / δ) log (1 / ε)` along every run of [NW, Algorithm 14.2][NW] with the largest step
lengths. -/
theorem longStepMax_dualityMeasure_le (h0 : p 0 ∈ lpWideNbhd A b c γ)
    (h : ∀ k, IsLongStepMax A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hσmin : 0 < σmin) (hσ : σmin ≤ σmax) (hσmax : σmax < 1) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : Fintype.card n / longStepDelta γ σmin σmax * Real.log (1 / ε) ≤ k) :
    dualityMeasure (p k).1 (p k).2.2 ≤ ε * dualityMeasure (p 0).1 (p 0).2.2 :=
  longStep_dualityMeasure_le h0 (longStepMax_isLongStep h0 h hγ hγ1.le hσmin.le hσmax.le) hγ
    hγ1 hσmin hσ hσmax hε hk

/-- **The duality measure tends to `0`** along every run of the long-step method from
`p 0 ∈ N₋∞(γ)` with `γ ∈ (0, 1)` and `0 < σmin ≤ σmax < 1`. -/
theorem longStep_tendsto_dualityMeasure (h0 : p 0 ∈ lpWideNbhd A b c γ)
    (h : ∀ k, IsLongStep A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hσmin : 0 < σmin) (hσ : σmin ≤ σmax) (hσmax : σmax < 1) :
    Tendsto (fun k ↦ dualityMeasure (p k).1 (p k).2.2) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [dualityMeasure]
  have hδ := longStepDelta_pos hγ hγ1 hσmin hσ hσmax
  have hN : (0 : ℝ) < Fintype.card n := by positivity
  have hr := one_sub_div_card_nonneg (n := n) (longStepDelta_le_one hγ.le hγ1.le σmin σmax)
  have hr1 : 1 - longStepDelta γ σmin σmax / Fintype.card n < 1 := by
    have := div_pos hδ hN; linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const
    (dualityMeasure (p 0).1 (p 0).2.2)
  rw [zero_mul] at hlim
  refine squeeze_zero (fun k ↦ ?_) (fun k ↦ (longStep_dualityMeasure_le_pow h0 h hγ.le hγ1.le
    hσmax.le k).2) hlim
  have := (longStep_dualityMeasure_le_pow h0 h hγ.le hγ1.le hσmax.le k).1
  exact dualityMeasure_nonneg (fun i ↦ (this.1.2.2.1 i).le) fun i ↦ (this.1.2.2.2 i).le

/-- **Convergence of the values**: along a run of the long-step method, the duality gap is
`c ⬝ᵥ x k - b ⬝ᵥ λ k = n μ k ≤ n μ 0 (1 - δ / n)ᵏ` (by `ConvexAnalysis.lp_gap_eq_dotProduct`, the
definition (14.6) of `μ` and [NW, Theorem 14.3][NW]), and this bounds the suboptimality of the
primal value `c ⬝ᵥ x k` and of the dual value `b ⬝ᵥ λ k`. -/
theorem longStep_value_le (h0 : p 0 ∈ lpWideNbhd A b c γ)
    (h : ∀ k, IsLongStep A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hσmax : σmax ≤ 1) (k : ℕ) :
    c ⬝ᵥ (p k).1 - b ⬝ᵥ (p k).2.1 ≤ Fintype.card n * dualityMeasure (p 0).1 (p 0).2.2 *
      (1 - longStepDelta γ σmin σmax / Fintype.card n) ^ k ∧
    (∀ x, 0 ≤ x → A *ᵥ x = b → c ⬝ᵥ (p k).1 ≤ c ⬝ᵥ x + Fintype.card n *
      dualityMeasure (p 0).1 (p 0).2.2 * (1 - longStepDelta γ σmin σmax / Fintype.card n) ^ k) ∧
    ∀ y, y ᵥ* A ≤ c → b ⬝ᵥ y ≤ b ⬝ᵥ (p k).2.1 + Fintype.card n *
      dualityMeasure (p 0).1 (p 0).2.2 * (1 - longStepDelta γ σmin σmax / Fintype.card n) ^ k := by
  obtain ⟨hk, hμ⟩ := longStep_dualityMeasure_le_pow h0 h hγ hγ1 hσmax k
  have hF := lpStrictPrimalDualSet_subset hk.1
  have hle : Fintype.card n * dualityMeasure (p k).1 (p k).2.2 ≤ Fintype.card n *
      dualityMeasure (p 0).1 (p 0).2.2 * (1 - longStepDelta γ σmin σmax / Fintype.card n) ^ k := by
    rw [mul_assoc, mul_comm (dualityMeasure _ _)]
    exact mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg _)
  obtain ⟨h1, h2⟩ := lp_le_add_card_mul_dualityMeasure hF
  refine ⟨?_, fun x hx hAx ↦ (h1 x hx hAx).trans (by linarith),
    fun y hy ↦ (h2 y hy).trans (by linarith)⟩
  rw [lp_gap_eq_card_mul_dualityMeasure hF.1 hF.2.1]
  exact hle

/-! ### Boundedness and limit points -/

/-- Two triples satisfying the equality constraints differ by orthogonal `Δx` and `Δs`:
`(x - x')ᵀ (s - s') = 0`. -/
theorem dotProduct_sub_sub_eq_zero {p p' : LPTriple m n} (hc : p.2.1 ᵥ* A + p.2.2 = c)
    (hb : A *ᵥ p.1 = b) (hc' : p'.2.1 ᵥ* A + p'.2.2 = c) (hb' : A *ᵥ p'.1 = b) :
    (p.1 - p'.1) ⬝ᵥ (p.2.2 - p'.2.2) = 0 := by
  refine dotProduct_eq_zero_of_vecMul_add_eq_zero (A := A) (y := p.2.1 - p'.2.1) ?_ ?_
  · rw [sub_vecMul]
    calc _ = (p.2.1 ᵥ* A + p.2.2) - (p'.2.1 ᵥ* A + p'.2.2) := by abel
      _ = 0 := by rw [hc, hc', sub_self]
  · rw [mulVec_sub, hb, hb', sub_self]

/-- **Feasible points are bounded by the gap**: for feasible triples `p = (x, λ, s)` and
`q = (x̂, λ̂, ŝ)`, `ŝᵢ xᵢ + x̂ᵢ sᵢ ≤ xᵀ s + x̂ᵀ ŝ` for all `i` (from `(x - x̂)ᵀ (s - ŝ) = 0`). For
`q ∈ F°` this bounds `x` and `s` by the duality gap `xᵀ s = n μ`. -/
theorem mul_add_mul_le_of_mem_lpPrimalDualSet {p q : LPTriple m n}
    (hp : p ∈ lpPrimalDualSet A b c) (hq : q ∈ lpPrimalDualSet A b c) (i : n) :
    q.2.2 i * p.1 i + q.1 i * p.2.2 i ≤ p.1 ⬝ᵥ p.2.2 + q.1 ⬝ᵥ q.2.2 := by
  have h0 := dotProduct_sub_sub_eq_zero hp.1 hp.2.1 hq.1 hq.2.1
  simp only [sub_dotProduct, dotProduct_sub] at h0
  have e : p.1 ⬝ᵥ p.2.2 + q.1 ⬝ᵥ q.2.2 = ∑ j, (q.2.2 j * p.1 j + q.1 j * p.2.2 j) := by
    rw [Finset.sum_add_distrib]
    have e1 : ∑ j, q.2.2 j * p.1 j = p.1 ⬝ᵥ q.2.2 :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have e2 : ∑ j, q.1 j * p.2.2 j = q.1 ⬝ᵥ p.2.2 := rfl
    linarith
  rw [e]
  exact Finset.single_le_sum (f := fun j ↦ q.2.2 j * p.1 j + q.1 j * p.2.2 j)
    (fun j _ ↦ add_nonneg (mul_nonneg (hq.2.2.2 j) (hp.2.2.1 j))
      (mul_nonneg (hq.2.2.1 j) (hp.2.2.2 j))) (Finset.mem_univ i)

/-- **The iterates of the long-step method are bounded** in `(x, s)`: along a run from
`p 0 ∈ N₋∞(γ)` with `γ ∈ [0, 1]` and `0 ≤ σmin ≤ σmax ≤ 1`, `μ k ≤ μ 0`, so `(x k, s k)` lies in
the box `0 ≤ x ≤ 2 x₀ᵀ s₀ / s₀`, `0 ≤ s ≤ 2 x₀ᵀ s₀ / x₀` (coordinatewise), by
`ConvexAnalysis.mul_add_mul_le_of_mem_lpPrimalDualSet` with `q = p 0`. The multipliers `λ k` are
bounded if `A` has full row rank, but need not be otherwise. -/
theorem longStep_mem_Icc (h0 : p 0 ∈ lpWideNbhd A b c γ)
    (h : ∀ k, IsLongStep A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hσmin : 0 ≤ σmin) (hσ : σmin ≤ σmax) (hσmax : σmax ≤ 1) (k : ℕ) :
    ((p k).1, (p k).2.2) ∈ Icc (0 : (n → ℝ) × (n → ℝ))
      (fun i ↦ 2 * ((p 0).1 ⬝ᵥ (p 0).2.2) / (p 0).2.2 i,
        fun i ↦ 2 * ((p 0).1 ⬝ᵥ (p 0).2.2) / (p 0).1 i) := by
  obtain ⟨hk, hμ⟩ := longStep_dualityMeasure_le_pow h0 h hγ hγ1 hσmax k
  have hF := lpStrictPrimalDualSet_subset hk.1
  have hF0 := lpStrictPrimalDualSet_subset h0.1
  have hδ := longStepDelta_nonneg hγ hγ1 hσmin hσ hσmax
  have hr := one_sub_div_card_nonneg (n := n) (longStepDelta_le_one hγ hγ1 σmin σmax)
  have hr1 : 1 - longStepDelta γ σmin σmax / Fintype.card n ≤ 1 := by
    have : 0 ≤ longStepDelta γ σmin σmax / Fintype.card n := div_nonneg hδ (Nat.cast_nonneg _)
    linarith
  have hμ0 := dualityMeasure_nonneg hF0.2.2.1 hF0.2.2.2
  have hgap : (p k).1 ⬝ᵥ (p k).2.2 ≤ (p 0).1 ⬝ᵥ (p 0).2.2 := by
    rw [← card_mul_dualityMeasure, ← card_mul_dualityMeasure]
    refine mul_le_mul_of_nonneg_left (hμ.trans ?_) (Nat.cast_nonneg _)
    exact mul_le_of_le_one_left hμ0 (pow_le_one₀ hr hr1)
  have hb := fun i ↦ mul_add_mul_le_of_mem_lpPrimalDualSet hF hF0 i
  refine ⟨⟨hF.2.2.1, hF.2.2.2⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [le_div_iff₀ (h0.1.2.2.2 i)]
    have := mul_nonneg (h0.1.2.2.1 i).le (hF.2.2.2 i)
    nlinarith [hb i]
  · rw [le_div_iff₀ (h0.1.2.2.1 i)]
    have := mul_nonneg (h0.1.2.2.2 i).le (hF.2.2.1 i)
    nlinarith [hb i]

/-- **Cluster points exist** in `(x, s)`: every run of the long-step method from
`p 0 ∈ N₋∞(γ)` with `γ ∈ [0, 1]` and `0 ≤ σmin ≤ σmax ≤ 1` has a cluster point of
`(x k, s k)`, for every `A`. -/
theorem longStep_exists_mapClusterPt (h0 : p 0 ∈ lpWideNbhd A b c γ)
    (h : ∀ k, IsLongStep A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hσmin : 0 ≤ σmin) (hσ : σmin ≤ σmax) (hσmax : σmax ≤ 1) :
    ∃ z : (n → ℝ) × (n → ℝ), MapClusterPt z atTop fun k ↦ ((p k).1, (p k).2.2) := by
  obtain ⟨z, -, ψ, hψ, hlim⟩ :=
    isCompact_Icc.tendsto_subseq (longStep_mem_Icc h0 h hγ hγ1 hσmin hσ hσmax)
  exact ⟨z, MapClusterPt.of_comp hψ.tendsto_atTop hlim.mapClusterPt⟩

/-- **Limit points are solutions**: for every cluster point `(x⋆, s⋆)` of `(x k, s k)` along a run
of the long-step method from `p 0 ∈ N₋∞(γ)` (`γ ∈ (0, 1)`, `0 < σmin ≤ σmax < 1`), `x⋆` solves the
primal program, and there is `λ⋆` with `(x⋆, λ⋆, s⋆)` feasible that solves the dual program, for
every `A`. Cluster points exist by `ConvexAnalysis.longStep_exists_mapClusterPt`. -/
theorem longStep_isMinOn_of_mapClusterPt_fst_snd (h0 : p 0 ∈ lpWideNbhd A b c γ)
    (h : ∀ k, IsLongStep A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hσmin : 0 < σmin) (hσ : σmin ≤ σmax) (hσmax : σmax < 1) {x' s' : n → ℝ}
    (hz : MapClusterPt (x', s') atTop fun k ↦ ((p k).1, (p k).2.2)) :
    ∃ y, (x', y, s') ∈ lpPrimalDualSet A b c ∧
      IsMinOn (fun x ↦ c ⬝ᵥ x) {x | 0 ≤ x ∧ A *ᵥ x = b} x' ∧
      IsMaxOn (fun y ↦ b ⬝ᵥ y) {y | y ᵥ* A ≤ c} y := by
  obtain ⟨ψ, hψ, hlim⟩ := hz.tendsto_subseq
  have hk : ∀ k, p k ∈ lpPrimalDualSet A b c := fun k ↦ lpStrictPrimalDualSet_subset
    (longStep_dualityMeasure_le_pow h0 h hγ.le hγ1.le hσmax.le k).1.1
  have hR : IsClosed (LinearMap.range A.vecMulLinear : Set (n → ℝ)) :=
    Submodule.isClosed_of_finiteDimensional _
  have h1 : IsClosed {z : (n → ℝ) × (n → ℝ) | 0 ≤ z.1} := isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {z : (n → ℝ) × (n → ℝ) | A *ᵥ z.1 = b} :=
    isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {z : (n → ℝ) × (n → ℝ) | 0 ≤ z.2} := isClosed_le continuous_const (by fun_prop)
  have h4 : IsClosed {z : (n → ℝ) × (n → ℝ) | c - z.2 ∈ LinearMap.range A.vecMulLinear} :=
    hR.preimage (by fun_prop)
  obtain ⟨hx', hAx', hs', y, hy⟩ := (h1.inter (h2.inter (h3.inter h4))).mem_of_tendsto hlim
    (Eventually.of_forall fun k ↦ ⟨(hk _).2.2.1, (hk _).2.1, (hk _).2.2.2, _,
      eq_sub_of_add_eq (hk _).1⟩)
  have hF : (x', y, s') ∈ lpPrimalDualSet A b c :=
    ⟨by rw [show y ᵥ* A = c - s' from hy, sub_add_cancel], hAx', hx', hs'⟩
  have hcont : Continuous fun z : (n → ℝ) × (n → ℝ) ↦ dualityMeasure z.1 z.2 := by
    unfold dualityMeasure dotProduct
    fun_prop
  have hμ : dualityMeasure x' s' = 0 := tendsto_nhds_unique ((hcont.tendsto _).comp hlim)
    ((longStep_tendsto_dualityMeasure h0 h hγ hγ1 hσmin hσ hσmax).comp hψ.tendsto_atTop)
  exact ⟨y, hF, lp_isMinOn_and_isMaxOn_of_dualityMeasure_eq_zero hF hμ⟩

/-- **Cluster points of the triples exist under full row rank**: if `A` has full row rank, the
multipliers `λ k = (Aᵀ)⁻¹ (c - s k)` are bounded as well, and every run of the long-step method
from `p 0 ∈ N₋∞(γ)` (`γ ∈ [0, 1]`, `0 ≤ σmin ≤ σmax ≤ 1`) has a cluster point. Without full row
rank, `λ k` can drift along the null space of `Aᵀ`. -/
theorem longStep_exists_mapClusterPt_of_rank_eq (hA : A.rank = Fintype.card m)
    (h0 : p 0 ∈ lpWideNbhd A b c γ) (h : ∀ k, IsLongStep A b c γ σmin σmax (p k) (p (k + 1)))
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσmin : 0 ≤ σmin) (hσ : σmin ≤ σmax) (hσmax : σmax ≤ 1) :
    ∃ p', MapClusterPt p' atTop p := by
  obtain ⟨z, -, ψ, hψ, hlim⟩ :=
    isCompact_Icc.tendsto_subseq (longStep_mem_Icc h0 h hγ hγ1 hσmin hσ hσmax)
  obtain ⟨g, hg⟩ := A.vecMulLinear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (vecMul_injective_of_rank_eq hA))
  have hgc : Continuous g := g.continuous_of_finiteDimensional
  let Φ : (n → ℝ) × (n → ℝ) → LPTriple m n := fun z ↦ (z.1, g (c - z.2), z.2)
  have hΦ : Continuous Φ :=
    continuous_fst.prodMk ((hgc.comp (continuous_const.sub continuous_snd)).prodMk continuous_snd)
  have hp : ∀ k, Φ ((p k).1, (p k).2.2) = p k := fun k ↦ by
    have hk := (longStep_dualityMeasure_le_pow h0 h hγ hγ1 hσmax k).1.1
    have e : g (c - (p k).2.2) = (p k).2.1 := by
      rw [← eq_sub_of_add_eq hk.1]
      exact LinearMap.congr_fun hg _
    exact Prod.ext rfl (Prod.ext e rfl)
  refine ⟨Φ z, MapClusterPt.of_comp hψ.tendsto_atTop (Tendsto.mapClusterPt ?_)⟩
  have := (hΦ.tendsto z).comp hlim
  simpa only [Function.comp_def, hp] using this

/-- **Limit points are solutions**: every cluster point `(x⋆, λ⋆, s⋆)` of a run of the long-step
method from `p 0 ∈ N₋∞(γ)` (`γ ∈ (0, 1)`, `0 < σmin ≤ σmax < 1`) is feasible, `x⋆` solves the
primal and `λ⋆` the dual program. Such cluster points exist if `A` has full row rank
(`ConvexAnalysis.longStep_exists_mapClusterPt_of_rank_eq`); in general, use the cluster points
of `(x k, s k)` (`ConvexAnalysis.longStep_isMinOn_of_mapClusterPt_fst_snd`). -/
theorem longStep_isMinOn_of_mapClusterPt (h0 : p 0 ∈ lpWideNbhd A b c γ)
    (h : ∀ k, IsLongStep A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hσmin : 0 < σmin) (hσ : σmin ≤ σmax) (hσmax : σmax < 1) {p' : LPTriple m n}
    (hp' : MapClusterPt p' atTop p) :
    p' ∈ lpPrimalDualSet A b c ∧ IsMinOn (fun x ↦ c ⬝ᵥ x) {x | 0 ≤ x ∧ A *ᵥ x = b} p'.1 ∧
      IsMaxOn (fun y ↦ b ⬝ᵥ y) {y | y ᵥ* A ≤ c} p'.2.1 := by
  obtain ⟨ψ, hψ, hlim⟩ := hp'.tendsto_subseq
  have hmem : p' ∈ lpPrimalDualSet A b c :=
    isClosed_lpPrimalDualSet.mem_of_tendsto hlim (Eventually.of_forall fun k ↦
      lpStrictPrimalDualSet_subset (longStep_dualityMeasure_le_pow h0 h hγ.le hγ1.le
        hσmax.le (ψ k)).1.1)
  have hcont : Continuous fun q : LPTriple m n ↦ dualityMeasure q.1 q.2.2 := by
    unfold dualityMeasure dotProduct
    fun_prop
  have h1 := (hcont.tendsto p').comp hlim
  have h2 := (longStep_tendsto_dualityMeasure h0 h hγ hγ1 hσmin hσ hσmax).comp
    hψ.tendsto_atTop
  have hμ : dualityMeasure p'.1 p'.2.2 = 0 := tendsto_nhds_unique h1 h2
  exact ⟨hmem, lp_isMinOn_and_isMaxOn_of_dualityMeasure_eq_zero hmem hμ⟩

/-! ### The central path -/

/-- Vectors orthogonal to the null space of `A` lie in the row space of `A`. -/
theorem exists_vecMul_eq_of_forall_dotProduct_eq_zero {g : n → ℝ}
    (h : ∀ d, A *ᵥ d = 0 → g ⬝ᵥ d = 0) : ∃ y : m → ℝ, y ᵥ* A = g := by
  classical
  let φ : Module.Dual ℝ (n → ℝ) :=
    { toFun := fun d ↦ g ⬝ᵥ d
      map_add' := dotProduct_add g
      map_smul' := fun r d ↦ dotProduct_smul r g d }
  have hφ : φ ∈ LinearMap.range A.mulVecLin.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun d hd ↦ h d hd
  obtain ⟨ψ, hψ⟩ := hφ
  refine ⟨fun i ↦ ψ fun j ↦ if i = j then 1 else 0, funext fun j ↦ ?_⟩
  have h1 := LinearMap.congr_fun hψ (Pi.single j 1)
  simp only [LinearMap.dualMap_apply, mulVecLin_apply] at h1
  rw [LinearMap.pi_apply_eq_sum_univ ψ] at h1
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_single, mul_one] at h1
  rw [← h1, vecMul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mulVec, dotProduct, Pi.single_apply, mul_comm]

variable (A b c) in
/-- `p` is the point of the **central path** with parameter `τ` [NW, (14.13)][NW]: `p` is
strictly feasible and `x i * s i = τ` for all `i`. -/
def IsCentralPathPoint (τ : ℝ) (p : LPTriple m n) : Prop :=
  p ∈ lpStrictPrimalDualSet A b c ∧ ∀ i, p.1 i * p.2.2 i = τ

variable (c) in
/-- The **logarithmic barrier function** `c ⬝ᵥ x - τ ∑ log xᵢ` of [NW, (14.14)][NW]. -/
noncomputable def lpBarrier (τ : ℝ) (x : n → ℝ) : ℝ := c ⬝ᵥ x - τ * ∑ i, Real.log (x i)

namespace IsCentralPathPoint

variable {τ : ℝ} {p p' : LPTriple m n}

/-- The duality measure of the central path point with parameter `τ` is `τ`. -/
theorem dualityMeasure_eq [Nonempty n] (h : IsCentralPathPoint A b c τ p) :
    dualityMeasure p.1 p.2.2 = τ :=
  dualityMeasure_eq_of_forall_mul_eq h.2

/-- The central path lies in every wide neighborhood `N₋∞(γ)` with `γ ≤ 1`. -/
theorem mem_lpWideNbhd {γ : ℝ} (h : IsCentralPathPoint A b c τ p) (hγ : γ ≤ 1) :
    p ∈ lpWideNbhd A b c γ := by
  refine ⟨h.1, fun i ↦ ?_⟩
  have : Nonempty n := ⟨i⟩
  rw [h.dualityMeasure_eq, h.2]
  have : 0 < τ := h.2 i ▸ mul_pos (h.1.2.2.1 i) (h.1.2.2.2 i)
  nlinarith

/-- The central path lies in every `2`-norm neighborhood `N₂(θ)` with `θ ≥ 0`. -/
theorem mem_lpTwoNormNbhd {θ : ℝ} (h : IsCentralPathPoint A b c τ p) (hθ : 0 ≤ θ) :
    p ∈ lpTwoNormNbhd A b c θ := by
  refine ⟨h.1, ?_⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [dualityMeasure]
  rw [h.dualityMeasure_eq]
  simp only [h.2, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, Real.sqrt_zero]
  have : 0 < τ := h.2 (Classical.arbitrary n) ▸
    mul_pos (h.1.2.2.1 _) (h.1.2.2.2 _)
  positivity

/-- **Uniqueness of the central path in `(x, s)`** [NW, Section 14.1][NW]: two points of the
central path with the same parameter have the same `x` and `s`, for every `A`. -/
theorem fst_eq_and_snd_snd_eq (h : IsCentralPathPoint A b c τ p)
    (h' : IsCentralPathPoint A b c τ p') : p.1 = p'.1 ∧ p.2.2 = p'.2.2 := by
  have huv := dotProduct_sub_sub_eq_zero h.1.1 h.1.2.1 h'.1.1 h'.1.2.1
  obtain ⟨h1, h2⟩ := eq_zero_of_mul_add_mul_eq_zero h.1.2.2.1 h'.1.2.2.2 huv.ge fun i ↦ by
    simp only [Pi.sub_apply]
    linear_combination h.2 i - h'.2 i
  exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩

/-- **Uniqueness of the central path** if `A` has full row rank. -/
theorem eq (hA : A.rank = Fintype.card m) (h : IsCentralPathPoint A b c τ p)
    (h' : IsCentralPathPoint A b c τ p') : p = p' := by
  obtain ⟨h1, h2⟩ := h.fst_eq_and_snd_snd_eq h'
  have h3 : p.2.1 ᵥ* A = p'.2.1 ᵥ* A := by
    rw [eq_sub_of_add_eq h.1.1, eq_sub_of_add_eq h'.1.1, h2]
  exact Prod.ext h1 (Prod.ext (vecMul_injective_of_rank_eq hA h3) h2)

/-- **Central path points minimize the barrier** (sufficiency of the KKT conditions of
[NW, (14.14)][NW]): the `x` of the central path point with parameter `τ` minimizes
`c ⬝ᵥ x - τ ∑ log xᵢ` on `{x > 0 | A x = b}`. -/
theorem isMinOn_lpBarrier (h : IsCentralPathPoint A b c τ p) :
    IsMinOn (lpBarrier c τ) {x | (∀ i, 0 < x i) ∧ A *ᵥ x = b} p.1 := by
  intro x' ⟨hx', hAx'⟩
  obtain ⟨⟨hc, hb, hx, hs⟩, hτ⟩ := h
  have g1 := lp_gap_eq_dotProduct (p := (x', p.2.1, p.2.2)) hc hAx'
  have g2 := lp_gap_eq_dotProduct hc hb
  simp only at g1
  have hterm : ∀ i, τ * Real.log (x' i) - τ * Real.log (p.1 i) ≤
      x' i * p.2.2 i - p.1 i * p.2.2 i := fun i ↦ by
    rw [← hτ i, ← mul_sub]
    exact mul_mul_log_sub_log_le (hx i) (hs i) (hx' i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  change c ⬝ᵥ p.1 - τ * ∑ i, Real.log (p.1 i) ≤ c ⬝ᵥ x' - τ * ∑ i, Real.log (x' i)
  have e1 : ∑ i, x' i * p.2.2 i = x' ⬝ᵥ p.2.2 := rfl
  have e2 : ∑ i, p.1 i * p.2.2 i = p.1 ⬝ᵥ p.2.2 := rfl
  linarith

end IsCentralPathPoint

/-- **The central path solves the barrier problem** (necessity of the KKT conditions of
[NW, (14.14)][NW]): if `x > 0` with `A x = b` minimizes `c ⬝ᵥ x - τ ∑ log xᵢ` on
`{x > 0 | A x = b}`, `τ > 0`, then `(x, λ, τ / x)` is the central path point with parameter `τ`
for some `λ`. -/
theorem exists_isCentralPathPoint_of_isMinOn {τ : ℝ} (hτ : 0 < τ) {x : n → ℝ}
    (hx : ∀ i, 0 < x i) (hAx : A *ᵥ x = b)
    (hmin : IsMinOn (lpBarrier c τ) {x | (∀ i, 0 < x i) ∧ A *ᵥ x = b} x) :
    ∃ y, IsCentralPathPoint A b c τ (x, y, fun i ↦ τ / x i) := by
  have hg : ∀ d, A *ᵥ d = 0 → (fun i ↦ c i - τ / x i) ⬝ᵥ d = 0 := by
    intro d hd
    have h1 : HasDerivAt (fun t : ℝ ↦ c ⬝ᵥ (x + t • d)) (c ⬝ᵥ d) 0 := by
      have : (fun t : ℝ ↦ c ⬝ᵥ (x + t • d)) = fun t ↦ c ⬝ᵥ x + t * (c ⬝ᵥ d) := by
        funext t; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [this]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c ⬝ᵥ d)).const_add (c ⬝ᵥ x)
    have h2 : ∀ i ∈ Finset.univ,
        HasDerivAt (fun t : ℝ ↦ Real.log ((x + t • d) i)) (d i / x i) 0 := by
      intro i _
      have : HasDerivAt (fun t : ℝ ↦ (x + t • d) i) (d i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d i)).const_add (x i)
      simpa using this.log (by simpa using (hx i).ne')
    have h3 := h1.sub ((HasDerivAt.fun_sum h2).const_mul τ)
    have hloc : IsLocalMin (fun t : ℝ ↦ lpBarrier c τ (x + t • d)) 0 := by
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < x i + t * d i := by
        rw [Filter.eventually_all]
        intro i
        have hc : Continuous fun t : ℝ ↦ x i + t * d i := by fun_prop
        exact (hc.tendsto 0).eventually (lt_mem_nhds (by simpa using hx i))
      refine hev.mono fun t ht ↦ ?_
      simp only [zero_smul, add_zero]
      refine hmin ⟨fun i ↦ by simpa using ht i, ?_⟩
      rw [mulVec_add, mulVec_smul, hd, smul_zero, add_zero, hAx]
    have := hloc.hasDerivAt_eq_zero h3
    rw [← this]
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨y, hy⟩ := exists_vecMul_eq_of_forall_dotProduct_eq_zero hg
  refine ⟨y, ⟨?_, hAx, hx, fun i ↦ div_pos hτ (hx i)⟩, fun i ↦ ?_⟩
  · ext i
    simp [hy]
  · have := (hx i).ne'
    field_simp

/-- A lower bound for the barrier term of one coordinate:
`σ t - τ log t ≥ (1 - k) σ t + τ + τ log (k σ / τ)` for `t, σ, τ, k > 0` (from
`log y ≤ y - 1`); with `k < 1` it shows that `σ t - τ log t` is coercive on `(0, ∞)`. -/
theorem sub_mul_log_ge {σ τ t k : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (ht : 0 < t)
    (hk : 0 < k) : (1 - k) * σ * t + τ + τ * Real.log (k * σ / τ) ≤ σ * t - τ * Real.log t := by
  have h := Real.log_le_sub_one_of_pos (show 0 < k * σ / τ * t by positivity)
  rw [Real.log_mul (by positivity) ht.ne'] at h
  have : τ * (Real.log (k * σ / τ) + Real.log t) ≤ τ * (k * σ / τ * t - 1) :=
    mul_le_mul_of_nonneg_left h hτ.le
  have e : τ * (k * σ / τ * t - 1) = k * σ * t - τ := by field_simp
  nlinarith

/-- **The barrier problem has a solution** if `F°` is nonempty: for `τ > 0`, the barrier
function attains its minimum on `{x > 0 | A x = b}`. On this set
`c ⬝ᵥ x = b ⬝ᵥ λ̂ + ŝ ⬝ᵥ x` for a strictly feasible `(x̂, λ̂, ŝ)`, so the barrier is a sum of the
coercive functions `ŝᵢ t - τ log t` of the coordinates. -/
theorem exists_isMinOn_lpBarrier (hF : (lpStrictPrimalDualSet A b c).Nonempty) {τ : ℝ}
    (hτ : 0 < τ) : ∃ x, ((∀ i, 0 < x i) ∧ A *ᵥ x = b) ∧
      IsMinOn (lpBarrier c τ) {x | (∀ i, 0 < x i) ∧ A *ᵥ x = b} x := by
  obtain ⟨⟨x₀, y₀, s₀⟩, hc, hb, hx₀, hs₀⟩ := hF
  simp only at hc hb hx₀ hs₀
  set P := {x : n → ℝ | (∀ i, 0 < x i) ∧ A *ᵥ x = b}
  set f := lpBarrier c τ
  have hform : ∀ x, A *ᵥ x = b →
      f x = b ⬝ᵥ y₀ + ∑ i, (s₀ i * x i - τ * Real.log (x i)) := fun x hx ↦ by
    have := lp_gap_eq_dotProduct (p := (x, y₀, s₀)) hc hx
    simp only [dotProduct] at this
    simp only [f, lpBarrier, dotProduct, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have e : ∑ i, x i * s₀ i = ∑ i, s₀ i * x i := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    linarith
  set mlow : n → ℝ := fun i ↦ τ + τ * Real.log (1 * s₀ i / τ)
  have hmlow : ∀ i, ∀ t, 0 < t → mlow i ≤ s₀ i * t - τ * Real.log t := fun i t ht ↦ by
    have := sub_mul_log_ge (hs₀ i) hτ ht one_pos
    simp only [sub_self, zero_mul, zero_add] at this
    exact this
  set M := ∑ i, (s₀ i * x₀ i - τ * Real.log (x₀ i))
  set C : n → ℝ := fun i ↦ M - ∑ j, mlow j + mlow i
  have hC : ∀ x ∈ P, f x ≤ f x₀ → ∀ i, s₀ i * x i - τ * Real.log (x i) ≤ C i := by
    intro x ⟨hx, hAx⟩ hle i
    rw [hform x hAx, hform x₀ hb] at hle
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ s₀ j * x j - τ * Real.log (x j) - mlow j :=
      fun j _ ↦ sub_nonneg.2 (hmlow j _ (hx j))
    have := Finset.single_le_sum hnn (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib] at this
    simp only [C]
    linarith
  set L : n → ℝ := fun i ↦ Real.exp (-(C i / τ))
  set U : n → ℝ := fun i ↦ 2 * (C i - τ - τ * Real.log (1 / 2 * s₀ i / τ)) / s₀ i
  have hbounds : ∀ i, ∀ t, 0 < t → s₀ i * t - τ * Real.log t ≤ C i → L i ≤ t ∧ t ≤ U i := by
    intro i t ht hle
    constructor
    · have : -(C i / τ) ≤ Real.log t := by
        rw [neg_le, le_div_iff₀ hτ]
        nlinarith [mul_pos (hs₀ i) ht]
      simpa [L] using (Real.le_log_iff_exp_le ht).1 this
    · have := sub_mul_log_ge (hs₀ i) hτ ht (show (0 : ℝ) < 1 / 2 by norm_num)
      simp only [U]
      rw [le_div_iff₀ (hs₀ i)]
      linarith
  set K := Icc L U ∩ {x | A *ᵥ x = b}
  have hKP : K ⊆ P := fun x hx ↦ ⟨fun i ↦ (Real.exp_pos _).trans_le (hx.1.1 i), hx.2⟩
  have hx₀K : x₀ ∈ K := by
    have h := hC x₀ ⟨hx₀, hb⟩ le_rfl
    exact ⟨⟨fun i ↦ (hbounds i _ (hx₀ i) (h i)).1, fun i ↦ (hbounds i _ (hx₀ i) (h i)).2⟩, hb⟩
  have hKc : IsCompact K := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hcont : ContinuousOn f K := by
    simp only [f]
    unfold lpBarrier
    refine ContinuousOn.sub (by unfold dotProduct; fun_prop)
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ ?_))
    exact (continuous_apply i).continuousOn.log fun x hx ↦ (hKP hx).1 i |>.ne'
  obtain ⟨x, hxK, hmin⟩ := hKc.exists_isMinOn ⟨x₀, hx₀K⟩ hcont
  refine ⟨x, hKP hxK, fun x' hx' ↦ ?_⟩
  by_cases hle : f x' ≤ f x₀
  · have h := hC x' hx' hle
    exact hmin ⟨⟨fun i ↦ (hbounds i _ (hx'.1 i) (h i)).1,
      fun i ↦ (hbounds i _ (hx'.1 i) (h i)).2⟩, hx'.2⟩
  · exact (hmin hx₀K).trans (not_le.1 hle).le

/-- **Existence of the central path** [NW, Section 14.1][NW]: if `F°` is nonempty, then for every
`τ > 0` the equations (14.13) have a solution. -/
theorem exists_isCentralPathPoint (hF : (lpStrictPrimalDualSet A b c).Nonempty) {τ : ℝ}
    (hτ : 0 < τ) : ∃ p, IsCentralPathPoint A b c τ p := by
  obtain ⟨x, ⟨hx, hAx⟩, hmin⟩ := exists_isMinOn_lpBarrier hF hτ
  obtain ⟨y, hy⟩ := exists_isCentralPathPoint_of_isMinOn hτ hx hAx hmin
  exact ⟨_, hy⟩

/-- **The central path exists iff `F°` is nonempty** [NW, Section 14.1][NW] ("defined uniquely for
each `τ > 0` if and only if `F°` is nonempty"; uniqueness:
`ConvexAnalysis.IsCentralPathPoint.eq` under full row rank and
`ConvexAnalysis.IsCentralPathPoint.fst_eq_and_snd_snd_eq` in `(x, s)` for every `A`;
`ConvexAnalysis.existsUnique_isCentralPathPoint_iff` is NW's statement). -/
theorem exists_isCentralPathPoint_iff {τ : ℝ} (hτ : 0 < τ) :
    (∃ p, IsCentralPathPoint A b c τ p) ↔ (lpStrictPrimalDualSet A b c).Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.1⟩, fun hF ↦ exists_isCentralPathPoint hF hτ⟩

/-- **Unique existence of the central path** if `A` has full row rank and `F°` is nonempty. -/
theorem existsUnique_isCentralPathPoint (hA : A.rank = Fintype.card m)
    (hF : (lpStrictPrimalDualSet A b c).Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    ∃! p, IsCentralPathPoint A b c τ p :=
  let ⟨p, hp⟩ := exists_isCentralPathPoint hF hτ
  ⟨p, hp, fun _ hp' ↦ hp'.eq hA hp⟩

/-- **The central path is defined uniquely iff `F°` is nonempty** [NW, Section 14.1][NW]: if `A`
has full row rank and `τ > 0`, (14.13) has exactly one solution iff `F°` is nonempty. -/
theorem existsUnique_isCentralPathPoint_iff (hA : A.rank = Fintype.card m) {τ : ℝ} (hτ : 0 < τ) :
    (∃! p, IsCentralPathPoint A b c τ p) ↔ (lpStrictPrimalDualSet A b c).Nonempty :=
  ⟨fun ⟨p, hp, _⟩ ↦ ⟨p, hp.1⟩, fun hF ↦ existsUnique_isCentralPathPoint hA hF hτ⟩

/-- **(14.13) are the optimality conditions of the barrier problem (14.14)** [NW, Section 14.1][NW]:
for `τ > 0` and `x > 0` with `A x = b`, `x` minimizes the barrier on `{x > 0 | A x = b}` iff
`(x, λ, τ / x)` is a central path point for some `λ`. -/
theorem isMinOn_lpBarrier_iff {τ : ℝ} (hτ : 0 < τ) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    (hAx : A *ᵥ x = b) :
    IsMinOn (lpBarrier c τ) {x | (∀ i, 0 < x i) ∧ A *ᵥ x = b} x ↔
      ∃ y, IsCentralPathPoint A b c τ (x, y, fun i ↦ τ / x i) :=
  ⟨exists_isCentralPathPoint_of_isMinOn hτ hx hAx, fun ⟨_, hy⟩ ↦ hy.isMinOn_lpBarrier⟩

/-- **The barrier problem has at most one solution** [NW, (14.14)][NW]: for `τ > 0`, two
minimizers of the barrier on `{x > 0 | A x = b}` coincide, for every `A`. -/
theorem eq_of_isMinOn_lpBarrier {τ : ℝ} (hτ : 0 < τ) {x x' : n → ℝ}
    (hx : (∀ i, 0 < x i) ∧ A *ᵥ x = b) (hx' : (∀ i, 0 < x' i) ∧ A *ᵥ x' = b)
    (hmin : IsMinOn (lpBarrier c τ) {x | (∀ i, 0 < x i) ∧ A *ᵥ x = b} x)
    (hmin' : IsMinOn (lpBarrier c τ) {x | (∀ i, 0 < x i) ∧ A *ᵥ x = b} x') : x = x' := by
  obtain ⟨y, hy⟩ := (isMinOn_lpBarrier_iff hτ hx.1 hx.2).1 hmin
  obtain ⟨y', hy'⟩ := (isMinOn_lpBarrier_iff hτ hx'.1 hx'.2).1 hmin'
  exact (hy.fst_eq_and_snd_snd_eq hy').1

/-! ### Neighborhoods and the short-step method -/

/-- In `N₂(θ)`, every product is at least `(1 - θ) μ`. -/
theorem mul_ge_of_mem_lpTwoNormNbhd {θ : ℝ} {p : LPTriple m n} (hp : p ∈ lpTwoNormNbhd A b c θ)
    (i : n) : (1 - θ) * dualityMeasure p.1 p.2.2 ≤ p.1 i * p.2.2 i := by
  have hi : |p.1 i * p.2.2 i - dualityMeasure p.1 p.2.2| ≤
      √(∑ j, (p.1 j * p.2.2 j - dualityMeasure p.1 p.2.2) ^ 2) :=
    abs_le_sqrt_sum_sq (fun j ↦ p.1 j * p.2.2 j - dualityMeasure p.1 p.2.2) i
  have := (abs_le.1 (hi.trans hp.2)).1
  linarith

/-- **[NW, Exercise 14.2 (i)][NW]**: `N₂(θ) ⊆ N₂(θ')` for `θ ≤ θ'`. -/
theorem lpTwoNormNbhd_mono {θ θ' : ℝ} (h : θ ≤ θ') :
    lpTwoNormNbhd A b c θ ⊆ lpTwoNormNbhd A b c θ' := fun _ hp ↦
  ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_right h
    (dualityMeasure_nonneg (fun j ↦ (hp.1.2.2.1 j).le) fun j ↦ (hp.1.2.2.2 j).le))⟩

/-- **[NW, Exercise 14.2 (i)][NW]**: `N₋∞(γ) ⊆ N₋∞(γ')` for `γ' ≤ γ`. -/
theorem lpWideNbhd_anti {γ γ' : ℝ} (h : γ' ≤ γ) : lpWideNbhd A b c γ ⊆ lpWideNbhd A b c γ' :=
  fun _ hp ↦ ⟨hp.1, fun i ↦ (mul_le_mul_of_nonneg_right h
    (dualityMeasure_nonneg (fun j ↦ (hp.1.2.2.1 j).le) fun j ↦ (hp.1.2.2.2 j).le)).trans (hp.2 i)⟩

/-- **[NW, Exercise 14.2 (ii)][NW]**: `N₂(θ) ⊆ N₋∞(γ)` for `γ ≤ 1 - θ`. -/
theorem lpTwoNormNbhd_subset_lpWideNbhd {θ γ : ℝ} (h : γ ≤ 1 - θ) :
    lpTwoNormNbhd A b c θ ⊆ lpWideNbhd A b c γ := fun p hp ↦ by
  refine ⟨hp.1, fun i ↦ (mul_le_mul_of_nonneg_right h ?_).trans
    (mul_ge_of_mem_lpTwoNormNbhd hp i)⟩
  exact dualityMeasure_nonneg (fun j ↦ (hp.1.2.2.1 j).le) fun j ↦ (hp.1.2.2.2 j).le

/-- **[NW, Exercise 14.5][NW]**: `N₋∞(1)` is the central path, the point with parameter `μ`. -/
theorem mem_lpWideNbhd_one_iff {p : LPTriple m n} :
    p ∈ lpWideNbhd A b c 1 ↔ IsCentralPathPoint A b c (dualityMeasure p.1 p.2.2) p :=
  ⟨fun hp ↦ ⟨hp.1, mul_eq_dualityMeasure_of_forall_le fun j ↦ by simpa using hp.2 j⟩,
    fun hp ↦ hp.mem_lpWideNbhd le_rfl⟩

/-- **[NW, Exercise 14.5][NW]**: `N₂(0)` is the central path, the point with parameter `μ`. -/
theorem mem_lpTwoNormNbhd_zero_iff {p : LPTriple m n} :
    p ∈ lpTwoNormNbhd A b c 0 ↔ IsCentralPathPoint A b c (dualityMeasure p.1 p.2.2) p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp.mem_lpTwoNormNbhd le_rfl⟩
  refine ⟨hp.1, fun i ↦ ?_⟩
  have := mul_ge_of_mem_lpTwoNormNbhd hp i
  have h2 : p.1 i * p.2.2 i ≤ dualityMeasure p.1 p.2.2 := by
    have hi : |p.1 i * p.2.2 i - dualityMeasure p.1 p.2.2| ≤
        √(∑ j, (p.1 j * p.2.2 j - dualityMeasure p.1 p.2.2) ^ 2) :=
      abs_le_sqrt_sum_sq (fun j ↦ p.1 j * p.2.2 j - dualityMeasure p.1 p.2.2) i
    have := (abs_le.1 (hi.trans hp.2)).2
    linarith
  linarith

namespace IsPrimalDualDirection

variable {θ σ : ℝ} {p d : LPTriple m n}

/-- The analogue of [NW, Lemma 14.2][NW] in `N₂(θ)`: for `θ < 1`,
`‖ΔX ΔS e‖₂ ≤ 2^(-3/2) (θ² + n (1 - σ)²) μ / (1 - θ)`. -/
theorem sqrt_sum_mul_sq_le_of_mem_lpTwoNormNbhd (hp : p ∈ lpTwoNormNbhd A b c θ) (hθ1 : θ < 1)
    (hd : IsPrimalDualDirection A σ p d) :
    √(∑ i, (d.1 i * d.2.2 i) ^ 2) ≤ √2 / 4 *
      ((θ ^ 2 + Fintype.card n * (1 - σ) ^ 2) * dualityMeasure p.1 p.2.2 / (1 - θ)) := by
  have hx := hp.1.2.2.1
  have hs := hp.1.2.2.2
  refine (sqrt_sum_mul_sq_le_of_pos hx hs hd.dotProduct_eq_zero.ge).trans ?_
  gcongr
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [dualityMeasure, dotProduct]
  set μ := dualityMeasure p.1 p.2.2
  have hμ : 0 < μ := dualityMeasure_pos hx hs
  have h1θ : 0 < 1 - θ := by linarith
  have hlow : ∀ i, (1 - θ) * μ ≤ p.1 i * p.2.2 i := mul_ge_of_mem_lpTwoNormNbhd hp
  -- the sum of squares of `X S e - μ e`
  have hθμ : 0 ≤ θ * μ := (Real.sqrt_nonneg _).trans hp.2
  have hsq : ∑ i, (p.1 i * p.2.2 i - μ) ^ 2 ≤ (θ * μ) ^ 2 :=
    (Real.sqrt_le_iff.1 hp.2).2
  have hzero : ∑ i, (p.1 i * p.2.2 i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : ∑ i, p.1 i * p.2.2 i = Fintype.card n * μ := (card_mul_dualityMeasure p.1 p.2.2).symm
    rw [this, sub_self]
  have hr : ∑ i, (σ * μ - p.1 i * p.2.2 i) ^ 2 =
      ∑ i, (p.1 i * p.2.2 i - μ) ^ 2 + Fintype.card n * ((1 - σ) * μ) ^ 2 := by
    have e : ∀ i, (σ * μ - p.1 i * p.2.2 i) ^ 2 = (p.1 i * p.2.2 i - μ) ^ 2 +
        2 * ((1 - σ) * μ) * (p.1 i * p.2.2 i - μ) + ((1 - σ) * μ) ^ 2 := fun i ↦ by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc ∑ i, (p.2.2 i * d.1 i + p.1 i * d.2.2 i) ^ 2 / (p.1 i * p.2.2 i)
      ≤ ∑ i, (σ * μ - p.1 i * p.2.2 i) ^ 2 / ((1 - θ) * μ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hd.2.2 i]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (hlow i)
    _ = (∑ i, (σ * μ - p.1 i * p.2.2 i) ^ 2) / ((1 - θ) * μ) := (Finset.sum_div ..).symm
    _ ≤ ((θ * μ) ^ 2 + Fintype.card n * ((1 - σ) * μ) ^ 2) / ((1 - θ) * μ) := by
        rw [hr]; gcongr
    _ = (θ ^ 2 + Fintype.card n * (1 - σ) ^ 2) * μ / (1 - θ) := by
        field_simp

/-- **One step of the short-step method** ([NW, Section 14.3][NW]): from `p ∈ N₂(θ)` with
`θ ∈ [0, 1)`, the full step `α = 1` along the direction with `σ ∈ (0, 1]` stays in `N₂(θ)` and
gives `μ⁺ = σ μ`, provided `2^(-3/2) (θ² + n (1 - σ)²) ≤ σ θ (1 - θ)`. The proof is the
standard one from [NW, Lemma 14.1][NW]; [NW] state the resulting complexity without proof. -/
theorem add_mem_lpTwoNormNbhd (hp : p ∈ lpTwoNormNbhd A b c θ) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hd : IsPrimalDualDirection A σ p d)
    (hcond : √2 / 4 * (θ ^ 2 + Fintype.card n * (1 - σ) ^ 2) ≤ σ * θ * (1 - θ)) :
    p + d ∈ lpTwoNormNbhd A b c θ ∧
      dualityMeasure (p + d).1 (p + d).2.2 = σ * dualityMeasure p.1 p.2.2 := by
  have hμ' : dualityMeasure (p + d).1 (p + d).2.2 = σ * dualityMeasure p.1 p.2.2 := by
    have := hd.dualityMeasure_add_smul 1
    rw [one_smul] at this
    rw [this]; ring
  refine ⟨?_, hμ'⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨⟨?_, ?_, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩, by simp [dualityMeasure]⟩
    · simpa using hd.vecMul_add_smul hp.1.1 1
    · simpa using hd.mulVec_add_smul hp.1.2.1 1
  set μ := dualityMeasure p.1 p.2.2
  have hx := hp.1.2.2.1
  have hs := hp.1.2.2.2
  have hμ : 0 < μ := dualityMeasure_pos hx hs
  have h1θ : 0 < 1 - θ := by linarith
  have hB : √(∑ i, (d.1 i * d.2.2 i) ^ 2) ≤ σ * θ * μ := by
    refine (hd.sqrt_sum_mul_sq_le_of_mem_lpTwoNormNbhd hp hθ1).trans ?_
    rw [mul_div_assoc', div_le_iff₀ h1θ]
    nlinarith
  have hi : ∀ i, |d.1 i * d.2.2 i| ≤ σ * θ * μ := fun i ↦
    (abs_le_sqrt_sum_sq (fun j ↦ d.1 j * d.2.2 j) i).trans hB
  have hprod : ∀ i, (p + d).1 i * (p + d).2.2 i = σ * μ + d.1 i * d.2.2 i := fun i ↦ by
    have := hd.add_smul_mul 1 i
    rw [one_smul] at this
    rw [this]; ring
  have hpos : ∀ i, 0 < (p + d).1 i ∧ 0 < (p + d).2.2 i := fun i ↦ by
    have := pos_of_forall_mul_pos (hx i) (hs i) zero_le_one (u := d.1 i) (v := d.2.2 i)
      fun t ht ↦ by
        have h := hd.add_smul_mul t i
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul] at h
        rw [h, show dualityMeasure p.1 p.2.2 = μ from rfl]
        have h1 := mul_ge_of_mem_lpTwoNormNbhd hp i
        have h2 := (abs_le.1 (hi i)).1
        have ht0 := ht.1
        have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
        have a1 := mul_nonneg ht1 (sub_nonneg.2 h1)
        have a2 := mul_nonneg (mul_nonneg ht1 h1θ.le) (mul_nonneg hμ.le (sub_nonneg.2 hσ1))
        have a3 := mul_nonneg (sq_nonneg t) (show 0 ≤ d.1 i * d.2.2 i + σ * θ * μ by linarith)
        have a4 := mul_nonneg (mul_nonneg ht0 ht1) (mul_nonneg (mul_nonneg hσ.le hθ) hμ.le)
        have : (1 - θ) * σ * μ ≤ (1 - t) * (p.1 i * p.2.2 i) + t * σ * μ +
            t ^ 2 * (d.1 i * d.2.2 i) := by
          nlinarith
        exact lt_of_lt_of_le (by positivity) this
    simpa using this
  have e1 : (p + d).2.1 ᵥ* A + (p + d).2.2 = c := by simpa using hd.vecMul_add_smul hp.1.1 1
  have e2 : A *ᵥ (p + d).1 = b := by simpa using hd.mulVec_add_smul hp.1.2.1 1
  refine ⟨⟨e1, e2, fun i ↦ (hpos i).1, fun i ↦ (hpos i).2⟩, ?_⟩
  rw [hμ']
  simp only [hprod, add_sub_cancel_left]
  linarith

end IsPrimalDualDirection

variable (A) in
/-- One step of the **short-step path-following method** ([NW, Section 14.3][NW]): the full step
`α = 1` along a solution of the step equations (14.16) with the fixed centering parameter `σ`. -/
def IsShortStep (σ : ℝ) (p q : LPTriple m n) : Prop :=
  ∃ d, IsPrimalDualDirection A σ p d ∧ q = p + d

/-- **The short-step method**: if `θ ∈ [0, 1)`, `σ ∈ (0, 1]` satisfy
`2^(-3/2) (θ² + n (1 - σ)²) ≤ σ θ (1 - θ)`, a run from `p 0 ∈ N₂(θ)` stays in `N₂(θ)` and
`μ k = σᵏ μ 0`. -/
theorem shortStep_dualityMeasure_eq {θ σ : ℝ} {p : ℕ → LPTriple m n}
    (h0 : p 0 ∈ lpTwoNormNbhd A b c θ) (h : ∀ k, IsShortStep A σ (p k) (p (k + 1)))
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hcond : √2 / 4 * (θ ^ 2 + Fintype.card n * (1 - σ) ^ 2) ≤ σ * θ * (1 - θ)) (k : ℕ) :
    p k ∈ lpTwoNormNbhd A b c θ ∧
      dualityMeasure (p k).1 (p k).2.2 = σ ^ k * dualityMeasure (p 0).1 (p 0).2.2 := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    obtain ⟨d, hd, hk⟩ := h k
    rw [hk]
    obtain ⟨h1, h2⟩ := hd.add_mem_lpTwoNormNbhd ih.1 hθ hθ1 hσ hσ1 hcond
    exact ⟨h1, by rw [h2, ih.2]; ring⟩

/-- **The short-step method runs forever**: under the conditions of
`ConvexAnalysis.shortStep_dualityMeasure_eq`, from every `p₀ ∈ N₂(θ)` there is an infinite run
of the short-step method. -/
theorem exists_seq_isShortStep {θ σ : ℝ} {p₀ : LPTriple m n}
    (hp : p₀ ∈ lpTwoNormNbhd A b c θ) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hcond : √2 / 4 * (θ ^ 2 + Fintype.card n * (1 - σ) ^ 2) ≤ σ * θ * (1 - θ)) :
    ∃ p : ℕ → LPTriple m n, p 0 = p₀ ∧ ∀ k, IsShortStep A σ (p k) (p (k + 1)) :=
  exists_seq_of_forall_exists (S := lpTwoNormNbhd A b c θ) (fun _ hq ↦
    let ⟨d, hd⟩ := exists_isPrimalDualDirection (A := A) hq.1.2.2.1 hq.1.2.2.2 σ
    ⟨_, (hd.add_mem_lpTwoNormNbhd hq hθ hθ1 hσ hσ1 hcond).1, d, hd, rfl⟩) hp

/-- The classical parameters `θ = 2/5` and `σ = 1 - 2 / (5 √n)` of the short-step method
satisfy the condition `2^(-3/2) (θ² + n (1 - σ)²) ≤ σ θ (1 - θ)` of
`ConvexAnalysis.IsPrimalDualDirection.add_mem_lpTwoNormNbhd`, and `σ ∈ [3/5, 1]`. -/
theorem shortStep_classical_cond (N : ℕ) (hN : N ≠ 0) :
    3 / 5 ≤ 1 - 2 / (5 * √(N : ℝ)) ∧ 1 - 2 / (5 * √(N : ℝ)) ≤ 1 ∧
    √2 / 4 * ((2 / 5) ^ 2 + N * (1 - (1 - 2 / (5 * √(N : ℝ)))) ^ 2) ≤
      (1 - 2 / (5 * √(N : ℝ))) * (2 / 5) * (1 - 2 / 5) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  have hsN : 1 ≤ √(N : ℝ) := by rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; gcongr
  have hsN2 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (by linarith)
  have hq : 2 / (5 * √(N : ℝ)) ≤ 2 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hq0 : 0 < 2 / (5 * √(N : ℝ)) := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  have e : (N : ℝ) * (1 - (1 - 2 / (5 * √(N : ℝ)))) ^ 2 = 4 / 25 := by
    rw [sub_sub_cancel]
    field_simp
    rw [hsN2]
    ring
  rw [e]
  nlinarith [sqrt_two_le_two, Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- **Complexity of the short-step method** ([NW, Section 14.3][NW]: "a result similar to
Theorem 14.4 holds with `n` replaced by `n^(1/2)`"): with the classical parameters `θ = 2/5` and
`σ = 1 - 2 / (5 √n)`, a run from `p 0 ∈ N₂(2/5)` has `μ k ≤ ε μ 0` for all
`k ≥ (5 √n / 2) log (1 / ε)`. [NW] state this without proof or parameters; the proof here is the
standard one from [NW, Lemma 14.1][NW]
(`ConvexAnalysis.IsPrimalDualDirection.add_mem_lpTwoNormNbhd`). -/
theorem shortStep_dualityMeasure_le {p : ℕ → LPTriple m n}
    (h0 : p 0 ∈ lpTwoNormNbhd A b c (2 / 5))
    (h : ∀ k, IsShortStep A (1 - 2 / (5 * √(Fintype.card n))) (p k) (p (k + 1))) {ε : ℝ}
    (hε : 0 < ε) {k : ℕ} (hk : 5 * √(Fintype.card n) / 2 * Real.log (1 / ε) ≤ k) :
    dualityMeasure (p k).1 (p k).2.2 ≤ ε * dualityMeasure (p 0).1 (p 0).2.2 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [dualityMeasure]
  obtain ⟨hσ, hσ1, hcond⟩ := shortStep_classical_cond (Fintype.card n) Fintype.card_ne_zero
  have hN : (0 : ℝ) < √(Fintype.card n) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  obtain ⟨-, hμ⟩ := shortStep_dualityMeasure_eq h0 h (by norm_num) (by norm_num)
    (by linarith) hσ1 hcond k
  rw [hμ]
  have hμ0 : 0 ≤ dualityMeasure (p 0).1 (p 0).2.2 :=
    dualityMeasure_nonneg (fun i ↦ (h0.1.2.2.1 i).le) fun i ↦ (h0.1.2.2.2 i).le
  refine mul_le_mul_of_nonneg_right (one_sub_pow_le (by positivity) (by linarith) ?_ hε hk) hμ0
  field_simp

end ConvexAnalysis
