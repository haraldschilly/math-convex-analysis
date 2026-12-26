/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.InteriorPointLP
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.Order.Star.Real

/-!
# Primal–dual interior-point methods for convex quadratic programming

The primal–dual interior-point methods of [NW, Section 16.6][NW] for the convex quadratic program
`min q x = ½ xᵀ G x + cᵀ x` s.t. `A x ≥ b` (16.54), with `G : Matrix n n ℝ` positive
semidefinite and `A : Matrix m n ℝ`, on triples `(x, y, λ)` of the primal variable, the slack
`y = A x - b` and the multiplier: the KKT form (16.55) and the duality gap, the Newton system
(16.58) with residuals and the residual relations (16.65) for separate step lengths (16.64),
the solvability and uniqueness of the direction, the feasible long-step path-following method
in `N₋∞(γ)` with its complexity `O (m log (1 / ε))` and its limit points, the
fraction-to-the-boundary rule (16.66) and the central path (existence and uniqueness). [NW]
state no theorem in Section 16.6 and say that the algorithms of Chapter 14 extend to convex
quadratic programs; the long-step analysis here is the library's own adaptation of
[NW, Theorems 14.3, 14.4][NW]. The rule (14.20) of Algorithm 14.2, transferred literally (the
largest `α` with the triple in `N₋∞(γ)`), can increase `μ`; (16.60) allows further conditions on
`α`, and the library adds a sufficient-decrease condition.

## Main definitions

* `ConvexAnalysis.QPTriple m n`: triples `(x, y, λ)`, a product type, so that a step is
  `p + α • d`.
* `ConvexAnalysis.qpObjective G c`, `ConvexAnalysis.qpWolfeDual G b`: the objective `q` and the
  objective `bᵀ λ - ½ xᵀ G x` of the Wolfe dual [NW, (12.95)][NW].
* `ConvexAnalysis.qpDualResidual G A c`, `ConvexAnalysis.qpPrimalResidual A b`: the residuals
  `r_d = G x - Aᵀ λ + c` and `r_p = A x - y - b` of (16.59).
* `ConvexAnalysis.qpPrimalDualSet G A b c`, `ConvexAnalysis.qpStrictPrimalDualSet G A b c`,
  `ConvexAnalysis.qpWideNbhd G A b c γ`: the feasible and strictly feasible triples and the wide
  neighborhood `N₋∞(γ)` of the central path, with `μ = yᵀ λ / m` (16.56) as
  `ConvexAnalysis.dualityMeasure`.
* `ConvexAnalysis.IsQPDirection G A r_d r_p σ p d`: `d` solves the Newton system (16.58) at `p`
  with the residuals `r_d`, `r_p` as data and centering parameter `σ`;
  `ConvexAnalysis.qpStep p d αp αd` is the step (16.64) with separate step lengths.
* `ConvexAnalysis.IsQPLongStep G A b c γ σmin σmax`: a step of the feasible long-step method with
  any step length that stays in `N₋∞(γ)` and decreases `μ` as much as the guaranteed step
  `ᾱ = ConvexAnalysis.qpLongStepBound γ σ m` does; `ConvexAnalysis.IsQPLongStepMax` (the largest
  `α` with `μ(α) ≤ (1 - α (1 - σ) / 2) μ`) and `ConvexAnalysis.IsQPLongStepMin` (the `α`
  minimizing `μ(α)` in `N₋∞(γ)`) are two rules giving such steps.
  `ConvexAnalysis.qpLongStepDelta` is the constant `δ'`.
* `ConvexAnalysis.fractionToBoundarySet τ y Δy`: the step lengths allowed by (16.66).
* `ConvexAnalysis.IsQPCentralPathPoint G A b c τ`, `ConvexAnalysis.qpBarrier G A b c τ`: the
  central path (the solutions of (16.57) with `σ μ = τ`) and the logarithmic barrier function;
  `ConvexAnalysis.qpPotential τ`: the primal–dual potential used to construct the central path.

## Main statements

* `ConvexAnalysis.qp_isMinOn_iff`, `ConvexAnalysis.IsLocalMinOn.exists_qp_kkt`: **the KKT form
  (16.55)** characterizes the solutions of (16.54) for positive semidefinite `G` (necessity for
  local minimizers and symmetric `G`).
* `ConvexAnalysis.qp_gap_eq_card_mul_dualityMeasure`,
  `ConvexAnalysis.qp_le_add_card_mul_dualityMeasure`,
  `ConvexAnalysis.qp_isMinOn_and_isMaxOn_of_dualityMeasure_eq_zero`: **the duality gap** of a
  feasible triple is `q x - (bᵀ λ - ½ xᵀ G x) = yᵀ λ = m μ`; `x` is `m μ`-optimal for the
  quadratic program and `(x, λ)` for the Wolfe dual; `μ = 0` gives optimality.
* `ConvexAnalysis.IsQPDirection.qpResidual_qpStep_eq`,
  `ConvexAnalysis.IsQPDirection.qpResidual_add_smul_eq`: **the residual relations (16.65)**
  `r_p⁺ = (1 - αp) r_p`, `r_d⁺ = (1 - αd) r_d + (αp - αd) G Δx`, and linear decrease of both
  for equal step lengths.
* `ConvexAnalysis.IsQPDirection.dualityMeasure_add_smul`,
  `ConvexAnalysis.IsQPDirection.dotProduct_eq`: `μ(α) = (1 - α (1 - σ)) μ + α² Δyᵀ Δλ / m`, and
  `Δyᵀ Δλ = Δxᵀ G Δx ≥ 0` for the feasible methods.
* `ConvexAnalysis.exists_qpNewton_iff`, `ConvexAnalysis.existsUnique_qpNewton_iff`,
  `ConvexAnalysis.exists_isQPDirection_iff`, `ConvexAnalysis.exists_isQPDirection`,
  `ConvexAnalysis.exists_isQPDirection_qpResidual_iff`, `ConvexAnalysis.qpNewton_unique`,
  `ConvexAnalysis.IsQPDirection.eq`: **solvability and uniqueness of the Newton system** for
  `y, λ > 0`: solvable iff the first right-hand side is orthogonal to `ker G ∩ ker A`, uniquely
  solvable for all right-hand sides iff `ker G ∩ ker A = 0`; `(Δy, Δλ)`, `G Δx` and `A Δx` are
  always unique. The system of the feasible methods is always solvable.
* `ConvexAnalysis.IsQPDirection.add_smul_mem_qpWideNbhd`,
  `ConvexAnalysis.IsQPDirection.dualityMeasure_add_smul_le`: **admissible step lengths**: for
  `α ≤ ᾱ` the step stays in `N₋∞(γ)` and decreases `μ` by the factor `1 - α (1 - σ) / 2`.
* `ConvexAnalysis.IsQPLongStep.dualityMeasure_le`, `ConvexAnalysis.qpLongStep_dualityMeasure_le`,
  `ConvexAnalysis.qpLongStepMax_dualityMeasure_le`,
  `ConvexAnalysis.qpLongStep_tendsto_dualityMeasure`, `ConvexAnalysis.qpLongStep_value_le`:
  **the long-step method for convex quadratic programs**: `μ⁺ ≤ (1 - δ' / m) μ` with
  `δ' = 2√2 γ (1 - γ) / (1 + γ) · σmin (1 - σmax)² / 4` independent of `m`, `μ k ≤ ε μ 0` for
  `k ≥ (m / δ') log (1 / ε)`, `μ k → 0`, and the gap of the iterates.
* `ConvexAnalysis.exists_seq_isQPLongStepMax`, `ConvexAnalysis.qpLongStepMax_isQPLongStep`,
  `ConvexAnalysis.exists_seq_isQPLongStepMin`, `ConvexAnalysis.qpLongStepMin_isQPLongStep`: the
  methods with the largest step and with the step minimizing `μ(α)` are defined and are
  instances.
* `ConvexAnalysis.exists_qpWideNbhd_dualityMeasure_lt`: **the rule (14.20), transferred
  literally, can increase `μ`**: the largest step with the triple in `N₋∞(γ)` is not always a
  step of the long-step method.
* `ConvexAnalysis.qpLongStep_mem_Icc`, `ConvexAnalysis.qpLongStep_exists_mapClusterPt`,
  `ConvexAnalysis.qpLongStep_isMinOn_of_mapClusterPt_snd`,
  `ConvexAnalysis.qpLongStep_exists_mapClusterPt_of_ker`,
  `ConvexAnalysis.qpLongStep_isMinOn_of_mapClusterPt`: **limit points**: `(y k, λ k)` is
  bounded and its cluster points belong to solutions of the quadratic program and of the Wolfe
  dual; the triples have cluster points if `ker G ∩ ker A = 0`, and these are solutions.
* `ConvexAnalysis.exists_isGreatest_fractionToBoundarySet`,
  `ConvexAnalysis.mem_fractionToBoundarySet_of_le`, `ConvexAnalysis.mem_fractionToBoundarySet`,
  `ConvexAnalysis.qpStep_pos_of_mem_fractionToBoundarySet`: **the fraction-to-the-boundary rule
  (16.66)**: the largest step lengths exist and are positive, with an explicit lower bound, and
  the new `y`, `λ` stay positive, also with the common step length `min αp αd`.
* `ConvexAnalysis.IsQPCentralPathPoint.snd_eq_and_mulVec_eq`,
  `ConvexAnalysis.IsQPCentralPathPoint.eq`, `ConvexAnalysis.IsQPCentralPathPoint.isMinOn_qpBarrier`,
  `ConvexAnalysis.mem_qpWideNbhd_one_iff`: **the central path** is unique in `(y, λ)`, `G x`,
  `A x` (and in `x` if `ker G ∩ ker A = 0`), its points minimize the barrier, and `N₋∞(1)` is
  the central path.
* `ConvexAnalysis.exists_isQPCentralPathPoint_iff`,
  `ConvexAnalysis.existsUnique_isQPCentralPathPoint_iff`, `ConvexAnalysis.exists_isMinOn_qpBarrier`,
  `ConvexAnalysis.isMinOn_qpBarrier_iff`: **existence of the central path**: for every `τ > 0`
  iff `F°` is nonempty (uniquely if `ker G ∩ ker A = 0`), and the central path solves the
  barrier problem; its minimizers are exactly the `x` of central path points.

## Implementation notes

The setting is the matrix form of [NW, Section 16.6][NW] and of `ConvexAnalysis.InteriorPointLP`,
not the inner-product form of `ConvexAnalysis.QuadraticProgramming`: the few facts needed (the
gap identity, sufficiency and necessity of (16.55)) are proved directly, the necessity by a
first-order condition and Farkas' lemma (`ConvexAnalysis.exists_nonneg_mulVec_eq_iff`), which is
shorter than a bridge through `EuclideanSpace` (so `ConvexAnalysis.IsLocalMinOn.exists_qp_kkt`
repeats the content of `ConvexAnalysis.IsLocalMinOn.exists_isQPKKTPoint` of package S in matrix
form). Only positive semidefiniteness of `G` is used (symmetry alone for
`ConvexAnalysis.qpObjective_sub_qpWolfeDual`, the necessity of the KKT conditions and the
first-order condition of the barrier; nothing for the gap identity); [NW] assume no
rank condition, and none is needed except for uniqueness of `x`, where `ker G ∩ ker A = 0`
replaces the full rank of `A` of the linear case. The Newton system is solved through
`S = G + Aᵀ Y⁻¹ Λ A` of (16.62), whose kernel is `ker G ∩ ker A` for positive semidefinite `G`.

The long-step analysis follows the proof of [NW, Theorem 14.3][NW], with one real difference:
for the feasible direction, `Δyᵀ Δλ = Δxᵀ G Δx ≥ 0` instead of `0`. The vector forms of
[NW, Lemmas 14.1, 14.2][NW] from `ConvexAnalysis.InteriorPointLP` (`0 ≤ Δyᵀ Δλ` is allowed there)
give `|Δyᵢ Δλᵢ| ≤ 2^(-3/2) (1 + 1/γ) m μ` and `Δyᵀ Δλ / m ≤ (1 + 1/γ) μ / 4`. Steps
`α ≤ longStepBound γ σ (m + 1)` keep the triple in `N₋∞(γ)` (the `+ 1` absorbs the quadratic
term of `μ(α)`), and steps `α ≤ 2 γ (1 - σ) / (1 + γ)` decrease `μ` by the factor
`1 - α (1 - σ) / 2`; `ᾱ = 2√2 γ (1 - γ) / (1 + γ) · σ (1 - σ) / (m + 1)` satisfies both. These
constants are derived here; no theorem number of a source is claimed for them. [NW] give no step
rule for quadratic programs: after (16.60) `α` "is chosen to retain `(y⁺, λ⁺) > 0` and possibly
to satisfy various other conditions". The rule (14.20) of Algorithm 14.2, transferred literally
(the largest step with the triple in `N₋∞(γ)`), can increase `μ`
(`ConvexAnalysis.exists_qpWideNbhd_dualityMeasure_lt`: `G = A = 1`, `b = c = 0`, `γ = 1/10`,
`σ = 3/4`, `μ` grows from `17/8` to `87737/32768`), unlike for linear programs, where `μ(α)` is
affine. The step relation `ConvexAnalysis.IsQPLongStep` therefore asks for the decrease of the
guaranteed step `ᾱ`. Two rules give such steps: `ConvexAnalysis.IsQPLongStepMax` adds the
sufficient-decrease condition `μ(α) ≤ (1 - α (1 - σ) / 2) μ` to (14.20); for `Δyᵀ Δλ > 0` it is
`α ≤ α* = (1 - σ) μ / (2 μ_d)` with `μ_d = Δyᵀ Δλ / m`, and for `G = 0` (where `Δyᵀ Δλ = 0`) it
always holds, so the rule is (14.20). `ConvexAnalysis.IsQPLongStepMin` minimizes `μ(α)` over the
steps in `N₋∞(γ)`; for linear programs this is again (14.20). A better `δ'` (from
`ᾱ = min (longStepBound γ σ (m + 1)) (2 γ (1 - σ) / (1 + γ))`, larger by a factor of about 11
for typical parameters) is possible but not used, to keep the constants in the closed form of
[NW].

The iterates `x k` need not be bounded: the directions are determined up to `ker G ∩ ker A`, and
`q` is constant on such lines for feasible data. The slacks and multipliers are bounded since
`(y - ŷ)ᵀ (λ - λ̂) = (x - x̂)ᵀ G (x - x̂) ≥ 0` for feasible triples, and `x` is recovered from
`(A x, G x) = (y + b, Aᵀ λ - c)` up to `ker G ∩ ker A`; the range of `x ↦ (A x, G x)` is
closed, so the cluster points of `(y k, λ k)` still come from feasible triples
(`ConvexAnalysis.isClosed_setOf_exists_mem_qpPrimalDualSet`).

The central path is constructed, as for monotone linear complementarity problems, by minimizing
the potential `∑ (yᵢ λᵢ - τ log (yᵢ λᵢ))` over the pairs `(y, λ)` of strictly feasible triples
(`ConvexAnalysis.qpPotential`): this avoids the barrier's lack of coercivity along
`ker G ∩ ker A`. On a sublevel set the products lie in a compact subinterval of `(0, ∞)`, the
bound `0 ≤ (y - ŷ)ᵀ (λ - λ̂)` bounds `y` and `λ`, and at a minimizer the derivative of the
potential along the Newton direction with `σ μ = τ` is `-∑ (yᵢ λᵢ - τ)² / (yᵢ λᵢ)`.

Not formalized: the short-step method in `N₂(θ)`, equality constraints, the
convergence of infeasible methods, Algorithm 16.4 (which has no convergence theorem in [NW]),
the starting-point heuristic, and the choice of the step length by minimizing the optimality
measure.

Mathlib has no interior-point methods, central paths, barrier methods or quadratic programs, and
no open pull request covers them (searched 2026-12-04 for interior point, interior-point,
quadratic program, quadratic programming, central path, barrier, complementarity, Wolfe dual,
linear complementarity, path following, duality gap, positive semidefinite quadratic; the only
hits are the unrelated #46209 on barrier potentials and #39168 on subgradients). optlib has no
interior-point methods. ReasBook's formalization of [Sun–Yuan][SunYuan2006] has the primal-dual
framework for linear programs (Section 9.7) and defines the one for convex quadratic programs
(Exercise 9.16); a text search (2026-12-26) found no convergence theorem for the latter. Nothing is
adapted.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006,
  Section 16.6 and Section 14.1.

## Tags

quadratic programming, interior-point method, primal-dual method, central path, complementarity
measure, path-following method, long-step method, fraction to the boundary, Wolfe dual,
logarithmic barrier, complexity
-/

@[expose] public section

open Set Matrix Filter Topology

namespace ConvexAnalysis

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### Positive semidefinite matrices -/

section PosSemidef

variable {G : Matrix n n ℝ}

/-- A real positive semidefinite matrix has `vᵀ G v ≥ 0`. -/
theorem Matrix.PosSemidef.dotProduct_mulVec_self_nonneg (hG : G.PosSemidef) (v : n → ℝ) :
    0 ≤ v ⬝ᵥ G *ᵥ v := by
  simpa using hG.dotProduct_mulVec_nonneg v

/-- For a real positive semidefinite matrix, `G v = 0` iff `vᵀ G v = 0`. -/
theorem Matrix.PosSemidef.mulVec_eq_zero_iff (hG : G.PosSemidef) {v : n → ℝ} :
    G *ᵥ v = 0 ↔ v ⬝ᵥ G *ᵥ v = 0 := by
  simpa using hG.dotProduct_mulVec_zero_iff (x := v) |>.symm

end PosSemidef

/-! ### The quadratic program and its primal–dual triples -/

/-- A primal–dual triple `(x, y, λ)` for the quadratic program `min ½ xᵀ G x + cᵀ x` s.t.
`A x ≥ b` [NW, (16.54)][NW]: the primal variable `x`, the slack `y = A x - b` and the
multiplier `λ` of the constraints. -/
abbrev QPTriple (m n : Type*) := (n → ℝ) × (m → ℝ) × (m → ℝ)

variable (G : Matrix n n ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)

/-- The objective `q x = ½ xᵀ G x + cᵀ x` of the quadratic program [NW, (16.54a)][NW]. -/
noncomputable def qpObjective (x : n → ℝ) : ℝ := x ⬝ᵥ G *ᵥ x / 2 + c ⬝ᵥ x

/-- The objective `bᵀ λ - ½ xᵀ G x` of the Wolfe dual of the quadratic program, which is
maximized over the pairs `(x, λ)` with `G x + c = Aᵀ λ` and `λ ≥ 0` [NW, (12.95)][NW]. -/
noncomputable def qpWolfeDual (x : n → ℝ) (lam : m → ℝ) : ℝ := b ⬝ᵥ lam - x ⬝ᵥ G *ᵥ x / 2

/-- The dual residual `r_d = G x - Aᵀ λ + c` of a triple [NW, (16.59)][NW]. -/
def qpDualResidual (p : QPTriple m n) : n → ℝ := G *ᵥ p.1 - p.2.2 ᵥ* A + c

/-- The primal residual `r_p = A x - y - b` of a triple [NW, (16.59)][NW]. -/
def qpPrimalResidual (p : QPTriple m n) : m → ℝ := A *ᵥ p.1 - p.2.1 - b

/-- The **feasible set** of triples: both residuals vanish and `(y, λ) ≥ 0`, the conditions
(16.55a), (16.55b), (16.55d) of [NW]. -/
def qpPrimalDualSet : Set (QPTriple m n) :=
  {p | qpDualResidual G A c p = 0 ∧ qpPrimalResidual A b p = 0 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}

/-- The **strictly feasible set** of triples: both residuals vanish and `(y, λ) > 0`. -/
def qpStrictPrimalDualSet : Set (QPTriple m n) :=
  {p | qpDualResidual G A c p = 0 ∧ qpPrimalResidual A b p = 0 ∧ (∀ i, 0 < p.2.1 i) ∧
    ∀ i, 0 < p.2.2 i}

/-- The **wide neighborhood** `N₋∞(γ)` of the central path of the quadratic program, the analogue
of [NW, (14.18)][NW]: strictly feasible triples with `yᵢ λᵢ ≥ γ μ` for all `i`, where
`μ = yᵀ λ / m` is the complementarity measure [NW, (16.56)][NW]. -/
def qpWideNbhd (γ : ℝ) : Set (QPTriple m n) :=
  {p | p ∈ qpStrictPrimalDualSet G A b c ∧ ∀ i, γ * dualityMeasure p.2.1 p.2.2 ≤ p.2.1 i * p.2.2 i}

variable {G A b c}

/-- The dual residual vanishes iff `G x + c = Aᵀ λ`. -/
theorem qpDualResidual_eq_zero_iff {p : QPTriple m n} :
    qpDualResidual G A c p = 0 ↔ G *ᵥ p.1 + c = p.2.2 ᵥ* A := by
  unfold qpDualResidual
  constructor <;> intro h
  · rw [← sub_eq_zero, ← h]; abel
  · rw [sub_add_eq_add_sub, h, sub_self]

omit [Fintype m] in
/-- The primal residual vanishes iff `y = A x - b`. -/
theorem qpPrimalResidual_eq_zero_iff {p : QPTriple m n} :
    qpPrimalResidual A b p = 0 ↔ p.2.1 = A *ᵥ p.1 - b := by
  unfold qpPrimalResidual
  constructor <;> intro h
  · linear_combination -h
  · rw [h]; abel

/-- `F° ⊆ F`. -/
theorem qpStrictPrimalDualSet_subset :
    qpStrictPrimalDualSet G A b c ⊆ qpPrimalDualSet G A b c :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, fun i ↦ (hp.2.2.1 i).le, fun i ↦ (hp.2.2.2 i).le⟩

/-- `N₋∞(γ) ⊆ F°`. -/
theorem qpWideNbhd_subset (γ : ℝ) : qpWideNbhd G A b c γ ⊆ qpStrictPrimalDualSet G A b c :=
  fun _ hp ↦ hp.1

/-- The feasible set of triples is closed. -/
theorem isClosed_qpPrimalDualSet : IsClosed (qpPrimalDualSet G A b c) := by
  have h1 : IsClosed {p : QPTriple m n | qpDualResidual G A c p = 0} :=
    isClosed_eq (by unfold qpDualResidual; fun_prop) continuous_const
  have h2 : IsClosed {p : QPTriple m n | qpPrimalResidual A b p = 0} :=
    isClosed_eq (by unfold qpPrimalResidual; fun_prop) continuous_const
  have h3 : IsClosed {p : QPTriple m n | 0 ≤ p.2.1} := isClosed_le continuous_const (by fun_prop)
  have h4 : IsClosed {p : QPTriple m n | 0 ≤ p.2.2} := isClosed_le continuous_const (by fun_prop)
  exact h1.inter (h2.inter (h3.inter h4))

/-- **The pairs `(y, λ)` of feasible triples form a closed set**: `(y, λ)` belongs to a feasible
triple iff `y, λ ≥ 0` and `(y + b, Aᵀ λ - c)` lies in the range of `x ↦ (A x, G x)`, a
subspace. (The triples themselves need not form a bounded set even when their `(y, λ)` do.) -/
theorem isClosed_setOf_exists_mem_qpPrimalDualSet :
    IsClosed {z : (m → ℝ) × (m → ℝ) | ∃ x, (x, z.1, z.2) ∈ qpPrimalDualSet G A b c} := by
  set L : (n → ℝ) →ₗ[ℝ] (m → ℝ) × (n → ℝ) := A.mulVecLin.prod G.mulVecLin
  have hL : ∀ x, L x = (A *ᵥ x, G *ᵥ x) := fun x ↦ rfl
  have e : {z : (m → ℝ) × (m → ℝ) | ∃ x, (x, z.1, z.2) ∈ qpPrimalDualSet G A b c} =
      {z | 0 ≤ z.1} ∩ ({z | 0 ≤ z.2} ∩ {z | (z.1 + b, z.2 ᵥ* A - c) ∈ LinearMap.range L}) := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, LinearMap.mem_range, hL, Prod.mk.injEq]
    constructor
    · rintro ⟨x, hd, hp, hy, hl⟩
      obtain h1 : z.1 = A *ᵥ x - b := qpPrimalResidual_eq_zero_iff.1 hp
      obtain h2 : G *ᵥ x + c = z.2 ᵥ* A := qpDualResidual_eq_zero_iff.1 hd
      exact ⟨hy, hl, x, by rw [h1, sub_add_cancel], by rw [← h2, add_sub_cancel_right]⟩
    · rintro ⟨hy, hl, x, h1, h2⟩
      refine ⟨x, qpDualResidual_eq_zero_iff.2 ?_, qpPrimalResidual_eq_zero_iff.2 ?_, hy, hl⟩
      · show G *ᵥ x + c = z.2 ᵥ* A
        rw [h2, sub_add_cancel]
      · show z.1 = A *ᵥ x - b
        rw [h1, add_sub_cancel_right]
  rw [e]
  exact (isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_le continuous_const (by fun_prop)).inter
      ((Submodule.isClosed_of_finiteDimensional _).preimage (by fun_prop)))

/-- `N₋∞(γ) ⊆ N₋∞(γ')` for `γ' ≤ γ`. -/
theorem qpWideNbhd_anti {γ γ' : ℝ} (h : γ' ≤ γ) : qpWideNbhd G A b c γ ⊆ qpWideNbhd G A b c γ' :=
  fun _ hp ↦ ⟨hp.1, fun i ↦ (mul_le_mul_of_nonneg_right h
    (dualityMeasure_nonneg (fun j ↦ (hp.1.2.2.1 j).le) fun j ↦ (hp.1.2.2.2 j).le)).trans (hp.2 i)⟩

/-- A feasible triple has a feasible `x`: `A x ≥ b`. -/
theorem le_mulVec_of_mem_qpPrimalDualSet {p : QPTriple m n} (hp : p ∈ qpPrimalDualSet G A b c) :
    b ≤ A *ᵥ p.1 := fun i ↦ by
  have h1 := congrFun hp.2.1 i
  have h2 := hp.2.2.1 i
  simp only [qpPrimalResidual, Pi.sub_apply, Pi.zero_apply] at h1 h2
  linarith

/-! ### The duality gap -/

/-- The expansion behind weak duality for the Wolfe dual: for symmetric `G`, if
`G x'' + c = Aᵀ λ`, then `q x' - (bᵀ λ - ½ x''ᵀ G x'') = ½ (x' - x'')ᵀ G (x' - x'') +
λᵀ (A x' - b)` for every `x'`. -/
theorem qpObjective_sub_qpWolfeDual (hGs : G.IsSymm) {x' x'' : n → ℝ} {lam : m → ℝ}
    (hd : G *ᵥ x'' + c = lam ᵥ* A) :
    qpObjective G c x' - qpWolfeDual G b x'' lam =
      (x' - x'') ⬝ᵥ G *ᵥ (x' - x'') / 2 + lam ⬝ᵥ (A *ᵥ x' - b) := by
  have hc : c = lam ᵥ* A - G *ᵥ x'' := by rw [← hd]; abel
  have h1 : (lam ᵥ* A) ⬝ᵥ x' = lam ⬝ᵥ A *ᵥ x' := (dotProduct_mulVec _ _ _).symm
  have h2 : (G *ᵥ x'') ⬝ᵥ x' = x' ⬝ᵥ G *ᵥ x'' := dotProduct_comm _ _
  have h3 : x'' ⬝ᵥ G *ᵥ x' = x' ⬝ᵥ G *ᵥ x'' := hGs.dotProduct_mulVec_comm
  simp only [qpObjective, qpWolfeDual, hc, sub_dotProduct, dotProduct_sub, mulVec_sub, h1, h2,
    h3]
  rw [dotProduct_comm b lam]
  ring

/-- **The duality gap is `m μ`**: for a triple with zero residuals,
`q x - (bᵀ λ - ½ xᵀ G x) = yᵀ λ = m μ`, with the complementarity measure `μ` of
[NW, (16.56)][NW]. No symmetry of `G` is needed. -/
theorem qp_gap_eq_card_mul_dualityMeasure {p : QPTriple m n} (hd : qpDualResidual G A c p = 0)
    (hp : qpPrimalResidual A b p = 0) :
    qpObjective G c p.1 - qpWolfeDual G b p.1 p.2.2 =
      Fintype.card m * dualityMeasure p.2.1 p.2.2 := by
  rw [card_mul_dualityMeasure, qpPrimalResidual_eq_zero_iff.1 hp]
  have hc : c = p.2.2 ᵥ* A - G *ᵥ p.1 := by rw [← qpDualResidual_eq_zero_iff.1 hd]; abel
  have h1 : (p.2.2 ᵥ* A) ⬝ᵥ p.1 = (A *ᵥ p.1) ⬝ᵥ p.2.2 := by
    rw [← dotProduct_mulVec, dotProduct_comm]
  simp only [qpObjective, qpWolfeDual, hc, sub_dotProduct, h1, dotProduct_comm (G *ᵥ p.1) p.1]
  rw [dotProduct_comm b]
  ring

/-- **Weak duality for the Wolfe dual**: for positive semidefinite `G`, every pair `(x'', λ)` with
`G x'' + c = Aᵀ λ`, `λ ≥ 0`, and every feasible `x'` have `bᵀ λ - ½ x''ᵀ G x'' ≤ q x'`. -/
theorem qpWolfeDual_le_qpObjective (hG : G.PosSemidef) {x' x'' : n → ℝ} {lam : m → ℝ}
    (hd : G *ᵥ x'' + c = lam ᵥ* A) (hlam : 0 ≤ lam) (hx' : b ≤ A *ᵥ x') :
    qpWolfeDual G b x'' lam ≤ qpObjective G c x' := by
  have h := qpObjective_sub_qpWolfeDual (b := b) (x' := x') hG.isHermitian.isSymm hd
  have h1 := Matrix.PosSemidef.dotProduct_mulVec_self_nonneg hG (x' - x'')
  have h2 : 0 ≤ lam ⬝ᵥ (A *ᵥ x' - b) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (sub_nonneg.2 (hx' i))
  linarith

/-- **The complementarity measure bounds the suboptimality**: for positive semidefinite `G` and a
feasible triple `(x, y, λ)`, every feasible `x'` has `q x ≤ q x' + m μ`, and every pair
`(x'', λ'')` feasible for the Wolfe dual has `bᵀ λ'' - ½ x''ᵀ G x'' ≤ bᵀ λ - ½ xᵀ G x + m μ`. -/
theorem qp_le_add_card_mul_dualityMeasure (hG : G.PosSemidef) {p : QPTriple m n}
    (hp : p ∈ qpPrimalDualSet G A b c) :
    (∀ x', b ≤ A *ᵥ x' →
      qpObjective G c p.1 ≤ qpObjective G c x' + Fintype.card m * dualityMeasure p.2.1 p.2.2) ∧
    ∀ x'' lam, G *ᵥ x'' + c = lam ᵥ* A → 0 ≤ lam →
      qpWolfeDual G b x'' lam ≤
        qpWolfeDual G b p.1 p.2.2 + Fintype.card m * dualityMeasure p.2.1 p.2.2 := by
  have hgap := qp_gap_eq_card_mul_dualityMeasure hp.1 hp.2.1
  refine ⟨fun x' hx' ↦ ?_, fun x'' lam hd hlam ↦ ?_⟩
  · have := qpWolfeDual_le_qpObjective hG (qpDualResidual_eq_zero_iff.1 hp.1) hp.2.2.2 hx'
    linarith
  · have := qpWolfeDual_le_qpObjective hG hd hlam (le_mulVec_of_mem_qpPrimalDualSet hp)
    linarith

/-- A feasible triple with complementarity measure `0` is **primal–dual optimal**: `x` solves the
quadratic program and `(x, λ)` the Wolfe dual (for positive semidefinite `G`). -/
theorem qp_isMinOn_and_isMaxOn_of_dualityMeasure_eq_zero (hG : G.PosSemidef) {p : QPTriple m n}
    (hp : p ∈ qpPrimalDualSet G A b c) (hμ : dualityMeasure p.2.1 p.2.2 = 0) :
    IsMinOn (qpObjective G c) {x | b ≤ A *ᵥ x} p.1 ∧
      IsMaxOn (fun z : (n → ℝ) × (m → ℝ) ↦ qpWolfeDual G b z.1 z.2)
        {z | G *ᵥ z.1 + c = z.2 ᵥ* A ∧ 0 ≤ z.2} (p.1, p.2.2) := by
  obtain ⟨h1, h2⟩ := qp_le_add_card_mul_dualityMeasure hG hp
  rw [hμ, mul_zero] at h1 h2
  refine ⟨fun x' hx' ↦ ?_, fun z hz ↦ ?_⟩
  · simpa using h1 x' hx'
  · simpa using h2 z.1 z.2 hz.1 hz.2

/-! ### The KKT conditions in slack form -/

/-- **The KKT conditions are necessary** [NW, Section 16.6][NW]: for symmetric `G`, a local
solution `x` of the quadratic program has multipliers `λ ≥ 0` with `G x + c = Aᵀ λ` and
`(A x - b)ᵢ λᵢ = 0`. The proof applies Farkas' lemma
(`ConvexAnalysis.exists_nonneg_mulVec_eq_iff`) to `Aᵀ` with the row `(A x - b)ᵀ` added. -/
theorem IsLocalMinOn.exists_qp_kkt (hGs : G.IsSymm) {x : n → ℝ}
    (h : IsLocalMinOn (qpObjective G c) {x | b ≤ A *ᵥ x} x) (hx : b ≤ A *ᵥ x) :
    ∃ lam, 0 ≤ lam ∧ G *ᵥ x + c = lam ᵥ* A ∧ ∀ i, (A *ᵥ x - b) i * lam i = 0 := by
  classical
  set g := G *ᵥ x + c
  set r := A *ᵥ x - b
  have hr : 0 ≤ r := fun i ↦ sub_nonneg.2 (hx i)
  -- first-order condition along directions that stay feasible for small steps
  have hfirst : ∀ d : n → ℝ, ∀ t : ℝ, (∀ i, 0 ≤ (A *ᵥ d) i + t * r i) → 0 ≤ g ⬝ᵥ d := by
    intro d t hd
    have hfeas : ∀ ε : ℝ, 0 < ε → ε * |t| < 1 → b ≤ A *ᵥ (x + ε • d) := by
      intro ε hε hεt i
      have h1 := hd i
      have h2 := hr i
      have h3 : ε * t ≤ ε * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) hε.le
      have h4 : 0 ≤ (1 - ε * t) * r i := mul_nonneg (by linarith) h2
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [r, Pi.sub_apply] at h1 h2 h4
      nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]
    have hexp : ∀ ε : ℝ, qpObjective G c (x + ε • d) =
        qpObjective G c x + ε * (g ⬝ᵥ d) + ε ^ 2 * (d ⬝ᵥ G *ᵥ d) / 2 := fun ε ↦ by
      have h3 : d ⬝ᵥ G *ᵥ x = x ⬝ᵥ G *ᵥ d := hGs.dotProduct_mulVec_comm
      simp only [qpObjective, g, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, h3, dotProduct_comm (G *ᵥ x) d,
        dotProduct_comm c d]
      ring
    have htend : Tendsto (fun ε : ℝ ↦ x + ε • d) (𝓝[>] 0) (𝓝[{x | b ≤ A *ᵥ x}] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ ↦ x + ε • d) (𝓝 0) (𝓝 (x + (0 : ℝ) • d)) :=
          (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * |t| < 1 := by
          have : Tendsto (fun ε : ℝ ↦ ε * |t|) (𝓝 0) (𝓝 (0 * |t|)) :=
            (continuous_id.mul continuous_const).tendsto 0
          rw [zero_mul] at this
          exact (this.eventually (gt_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds
        filter_upwards [hev, self_mem_nhdsWithin] with ε hε hpos
        exact hfeas ε hpos hε
    have hev := htend.eventually h
    have hev' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ g ⬝ᵥ d + ε * (d ⬝ᵥ G *ᵥ d) / 2 := by
      filter_upwards [hev, self_mem_nhdsWithin] with ε hε hpos
      have hpos : (0 : ℝ) < ε := hpos
      rw [hexp] at hε
      have : 0 ≤ ε * (g ⬝ᵥ d + ε * (d ⬝ᵥ G *ᵥ d) / 2) := by nlinarith
      exact nonneg_of_mul_nonneg_right (by linarith) hpos
    have hlim : Tendsto (fun ε : ℝ ↦ g ⬝ᵥ d + ε * (d ⬝ᵥ G *ᵥ d) / 2) (𝓝[>] 0)
        (𝓝 (g ⬝ᵥ d + 0 * (d ⬝ᵥ G *ᵥ d) / 2)) :=
      ((continuous_const.add ((continuous_id.mul continuous_const).div_const 2)).tendsto
        0).mono_left nhdsWithin_le_nhds
    rw [zero_mul, zero_div, add_zero] at hlim
    exact ge_of_tendsto hlim hev'
  -- Farkas' lemma for `Aᵀ` with the row `rᵀ`
  have hF := (exists_nonneg_mulVec_eq_iff (fromRows Aᵀ (replicateRow Unit r))
    (Sum.elim g 0)).2 fun w hw ↦ by
    have hw' : 0 ≤ (w ∘ Sum.inl) ᵥ* Aᵀ + (w ∘ Sum.inr) ᵥ* replicateRow Unit r := by
      rwa [← sumElim_vecMul_fromRows, Sum.elim_comp_inl_inr]
    rw [← Sum.elim_comp_inl_inr w, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]
    refine hfirst (w ∘ Sum.inl) (w (Sum.inr ())) fun i ↦ ?_
    have := hw' i
    simpa [vecMul_transpose, vecMul, dotProduct, replicateRow] using this
  obtain ⟨lam, hlam, hM⟩ := hF
  rw [fromRows_mulVec] at hM
  have hA : Aᵀ *ᵥ lam = g := by
    have := congrArg (fun v ↦ v ∘ Sum.inl) hM
    simpa using this
  have hr0 : r ⬝ᵥ lam = 0 := by
    have := congrFun hM (Sum.inr ())
    simpa [replicateRow_mulVec_eq_const] using this
  refine ⟨lam, hlam, by rw [← hA, mulVec_transpose], fun i ↦ ?_⟩
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ r j * lam j := fun j _ ↦ mul_nonneg (hr j) (hlam j)
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hr0 i (Finset.mem_univ i)

/-- **The KKT conditions (16.55) characterize the solutions** of the convex quadratic program
[NW, Section 16.6][NW]: for positive semidefinite `G` and feasible `x`, `x` solves
`min q x` s.t. `A x ≥ b` iff there are `y, λ` with `(x, y, λ)` feasible (16.55a), (16.55b),
(16.55d) and `yᵢ λᵢ = 0` (16.55c). -/
theorem qp_isMinOn_iff (hG : G.PosSemidef) {x : n → ℝ} (hx : b ≤ A *ᵥ x) :
    IsMinOn (qpObjective G c) {x | b ≤ A *ᵥ x} x ↔
      ∃ y lam, ((x, y, lam) : QPTriple m n) ∈ qpPrimalDualSet G A b c ∧
        ∀ i, y i * lam i = 0 := by
  constructor
  · intro h
    obtain ⟨lam, hlam, hd, hc⟩ := IsLocalMinOn.exists_qp_kkt hG.isHermitian.isSymm h.isLocalMinOn hx
    refine ⟨A *ᵥ x - b, lam, ⟨qpDualResidual_eq_zero_iff.2 hd,
      qpPrimalResidual_eq_zero_iff.2 rfl, fun i ↦ sub_nonneg.2 (hx i), hlam⟩, hc⟩
  · rintro ⟨y, lam, hp, hc⟩
    refine (qp_isMinOn_and_isMaxOn_of_dualityMeasure_eq_zero hG hp ?_).1
    simp [dualityMeasure, dotProduct, hc]

/-! ### The Newton system -/

/-- The triple after a step with separate primal and dual step lengths [NW, (16.64)][NW]:
`(x + α_pri Δx, y + α_pri Δy, λ + α_dual Δλ)`. -/
def qpStep (p d : QPTriple m n) (αp αd : ℝ) : QPTriple m n :=
  (p.1 + αp • d.1, p.2.1 + αp • d.2.1, p.2.2 + αd • d.2.2)

omit [Fintype m] [Fintype n] in
/-- With equal step lengths, the step (16.64) is the step (16.60) of [NW]. -/
theorem qpStep_self (p d : QPTriple m n) (α : ℝ) : qpStep p d α α = p + α • d := rfl

variable (G A) in
/-- `d = (Δx, Δy, Δλ)` solves the **Newton system** [NW, (16.58)][NW] at `p = (x, y, λ)` with
centering parameter `σ` and residuals `r_d`, `r_p` as data: `G Δx - Aᵀ Δλ = -r_d`,
`A Δx - Δy = -r_p` and `Λ Δy + Y Δλ = -Y Λ e + σ μ e`, with `μ = yᵀ λ / m`. The Newton step of
[NW] at `p` has the residuals (16.59) of `p`, `r_d = qpDualResidual G A c p` and
`r_p = qpPrimalResidual A b p`; at a feasible triple both are `0`, and
`IsQPDirection G A 0 0 σ p d` is the system of the feasible methods. -/
def IsQPDirection (rd : n → ℝ) (rp : m → ℝ) (σ : ℝ) (p d : QPTriple m n) : Prop :=
  G *ᵥ d.1 - d.2.2 ᵥ* A = -rd ∧ A *ᵥ d.1 - d.2.1 = -rp ∧
    ∀ i, p.2.2 i * d.2.1 i + p.2.1 i * d.2.2 i =
      σ * dualityMeasure p.2.1 p.2.2 - p.2.1 i * p.2.2 i

namespace IsQPDirection

variable {rd : n → ℝ} {rp : m → ℝ} {σ : ℝ} {p d : QPTriple m n}

/-- **The residuals after a step with separate step lengths** (16.64): for a solution `d` of the
Newton system with residuals `r_d'`, `r_p'`, the new residuals are
`r_p⁺ = r_p - α_pri r_p'` and `r_d⁺ = r_d - α_dual r_d' + (α_pri - α_dual) G Δx`. -/
theorem qpResidual_qpStep (hd : IsQPDirection G A rd rp σ p d) (αp αd : ℝ) :
    qpPrimalResidual A b (qpStep p d αp αd) = qpPrimalResidual A b p - αp • rp ∧
      qpDualResidual G A c (qpStep p d αp αd) =
        qpDualResidual G A c p - αd • rd + (αp - αd) • (G *ᵥ d.1) := by
  obtain ⟨h1, h2, -⟩ := hd
  constructor
  · simp only [qpPrimalResidual, qpStep, mulVec_add, mulVec_smul]
    linear_combination (norm := module) αp • h2
  · simp only [qpDualResidual, qpStep, mulVec_add, mulVec_smul, add_vecMul, smul_vecMul]
    linear_combination (norm := module) αd • h1

/-- **[NW, (16.65)][NW]**: for the Newton step at `p`, with the residuals of `p` in the system,
the residuals after the step (16.64) are `r_p⁺ = (1 - α_pri) r_p` and
`r_d⁺ = (1 - α_dual) r_d + (α_pri - α_dual) G Δx`. -/
theorem qpResidual_qpStep_eq
    (hd : IsQPDirection G A (qpDualResidual G A c p) (qpPrimalResidual A b p) σ p d)
    (αp αd : ℝ) :
    qpPrimalResidual A b (qpStep p d αp αd) = (1 - αp) • qpPrimalResidual A b p ∧
      qpDualResidual G A c (qpStep p d αp αd) =
        (1 - αd) • qpDualResidual G A c p + (αp - αd) • (G *ᵥ d.1) := by
  obtain ⟨h1, h2⟩ := hd.qpResidual_qpStep αp αd
  rw [h1, h2]
  constructor <;> module

/-- **Equal step lengths decrease both residuals linearly** [NW, Section 16.6][NW]: with the
residuals of `p` in the system, `r_p(p + α d) = (1 - α) r_p(p)` and
`r_d(p + α d) = (1 - α) r_d(p)`. -/
theorem qpResidual_add_smul_eq
    (hd : IsQPDirection G A (qpDualResidual G A c p) (qpPrimalResidual A b p) σ p d) (α : ℝ) :
    qpPrimalResidual A b (p + α • d) = (1 - α) • qpPrimalResidual A b p ∧
      qpDualResidual G A c (p + α • d) = (1 - α) • qpDualResidual G A c p := by
  obtain ⟨h1, h2⟩ := hd.qpResidual_qpStep_eq α α
  rw [qpStep_self] at h1 h2
  rw [h1, h2, sub_self, zero_smul, add_zero]
  exact ⟨rfl, rfl⟩

/-- Steps of the feasible methods keep the residuals zero. -/
theorem qpResidual_add_smul (hd : IsQPDirection G A 0 0 σ p d)
    (hrd : qpDualResidual G A c p = 0) (hrp : qpPrimalResidual A b p = 0) (α : ℝ) :
    qpDualResidual G A c (p + α • d) = 0 ∧ qpPrimalResidual A b (p + α • d) = 0 := by
  obtain ⟨h1, h2⟩ := hd.qpResidual_qpStep (b := b) (c := c) α α
  rw [qpStep_self] at h1 h2
  rw [h1, h2, hrd, hrp]
  simp

/-- The products along the step: `yᵢ(α) λᵢ(α) = (1 - α) yᵢ λᵢ + α σ μ + α² Δyᵢ Δλᵢ`. -/
theorem add_smul_mul (hd : IsQPDirection G A rd rp σ p d) (α : ℝ) (i : m) :
    (p + α • d).2.1 i * (p + α • d).2.2 i = (1 - α) * (p.2.1 i * p.2.2 i) +
      α * σ * dualityMeasure p.2.1 p.2.2 + α ^ 2 * (d.2.1 i * d.2.2 i) := by
  have := hd.2.2 i
  simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination α * this

/-- **The complementarity measure along the step**:
`μ(α) = (1 - α (1 - σ)) μ + α² Δyᵀ Δλ / m`. For linear programs the last term vanishes
([NW, (14.23)][NW]); for quadratic programs it is `α² Δxᵀ G Δx / m ≥ 0` at feasible triples
(`ConvexAnalysis.IsQPDirection.dotProduct_eq`). -/
theorem dualityMeasure_add_smul (hd : IsQPDirection G A rd rp σ p d) (α : ℝ) :
    dualityMeasure (p + α • d).2.1 (p + α • d).2.2 =
      (1 - α * (1 - σ)) * dualityMeasure p.2.1 p.2.2 + α ^ 2 * dualityMeasure d.2.1 d.2.2 := by
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [dualityMeasure, dotProduct]
  have hN : (Fintype.card m : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hN
  have h1 := card_mul_dualityMeasure p.2.1 p.2.2
  have h2 := card_mul_dualityMeasure d.2.1 d.2.2
  rw [dotProduct] at h1 h2
  rw [card_mul_dualityMeasure, dotProduct]
  simp only [hd.add_smul_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← h1, ← h2]
  ring

/-- **The quadratic term**: for the feasible Newton system (16.58) of [NW] (zero residuals),
`Δyᵀ Δλ = Δxᵀ G Δx`. -/
theorem dotProduct_eq (hd : IsQPDirection G A 0 0 σ p d) : d.2.1 ⬝ᵥ d.2.2 = d.1 ⬝ᵥ G *ᵥ d.1 := by
  obtain ⟨h1, h2, -⟩ := hd
  rw [neg_zero, sub_eq_zero] at h1 h2
  rw [← h2, h1, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

/-- For positive semidefinite `G`, the system of the feasible methods has `Δyᵀ Δλ ≥ 0`. -/
theorem dotProduct_nonneg (hG : G.PosSemidef) (hd : IsQPDirection G A 0 0 σ p d) :
    0 ≤ d.2.1 ⬝ᵥ d.2.2 := by
  rw [hd.dotProduct_eq]; exact Matrix.PosSemidef.dotProduct_mulVec_self_nonneg hG _

/-- For positive semidefinite `G`, the system of the feasible methods has `Δyᵀ Δλ / m ≥ 0`. -/
theorem dualityMeasure_nonneg (hG : G.PosSemidef) (hd : IsQPDirection G A 0 0 σ p d) :
    0 ≤ dualityMeasure d.2.1 d.2.2 :=
  div_nonneg (hd.dotProduct_nonneg hG) (Nat.cast_nonneg _)

end IsQPDirection

/-- **Uniqueness for the Newton matrix in `(Δy, Δλ)`**: for positive semidefinite `G` and
`y, λ > 0`, two solutions `d`, `d'` of the system `G Δx - Aᵀ Δλ = r₁`, `A Δx - Δy = r₂`,
`Λ Δy + Y Δλ = r₃` (the matrix of [NW, (16.58)][NW]) have the same `Δy`, `Δλ`, `G Δx` and
`A Δx`; their `Δx` differ by a vector of `ker G ∩ ker A`. -/
theorem qpNewton_unique (hG : G.PosSemidef) {y lam : m → ℝ} (hy : ∀ i, 0 < y i)
    (hl : ∀ i, 0 < lam i) {r₁ : n → ℝ} {r₂ r₃ : m → ℝ} {d d' : QPTriple m n}
    (hd : G *ᵥ d.1 - d.2.2 ᵥ* A = r₁ ∧ A *ᵥ d.1 - d.2.1 = r₂ ∧
      ∀ i, lam i * d.2.1 i + y i * d.2.2 i = r₃ i)
    (hd' : G *ᵥ d'.1 - d'.2.2 ᵥ* A = r₁ ∧ A *ᵥ d'.1 - d'.2.1 = r₂ ∧
      ∀ i, lam i * d'.2.1 i + y i * d'.2.2 i = r₃ i) :
    d.2 = d'.2 ∧ G *ᵥ d.1 = G *ᵥ d'.1 ∧ A *ᵥ d.1 = A *ᵥ d'.1 := by
  have e1 : G *ᵥ (d.1 - d'.1) = (d.2.2 - d'.2.2) ᵥ* A := by
    rw [mulVec_sub, sub_vecMul]; linear_combination hd.1 - hd'.1
  have e2 : A *ᵥ (d.1 - d'.1) = d.2.1 - d'.2.1 := by
    rw [mulVec_sub]; linear_combination hd.2.1 - hd'.2.1
  have huv : 0 ≤ (d.2.1 - d'.2.1) ⬝ᵥ (d.2.2 - d'.2.2) := by
    rw [← e2, dotProduct_comm, dotProduct_mulVec, ← e1, dotProduct_comm]
    exact Matrix.PosSemidef.dotProduct_mulVec_self_nonneg hG _
  obtain ⟨h3, h4⟩ := eq_zero_of_mul_add_mul_eq_zero hy hl huv fun i ↦ by
    simp only [Pi.sub_apply]; linear_combination hd.2.2 i - hd'.2.2 i
  rw [h3] at e2
  rw [h4, zero_vecMul] at e1
  rw [sub_eq_zero] at h3 h4
  rw [mulVec_sub, sub_eq_zero] at e1 e2
  exact ⟨Prod.ext h3 h4, e1, e2⟩

/-- **Solvability of the Newton system** [NW, (16.58)][NW]: for positive semidefinite `G` and
`y, λ > 0`, the system `G Δx - Aᵀ Δλ = r₁`, `A Δx - Δy = r₂`, `Λ Δy + Y Δλ = r₃` has a solution
iff `r₁` is orthogonal to `ker G ∩ ker A`. The proof solves the normal equations
[NW, (16.62)][NW], `(G + Aᵀ Y⁻¹ Λ A) Δx = r₁ + Aᵀ Y⁻¹ (r₃ + Λ r₂)`, whose matrix is symmetric
with null space `ker G ∩ ker A`. -/
theorem exists_qpNewton_iff (hG : G.PosSemidef) {y lam : m → ℝ} (hy : ∀ i, 0 < y i)
    (hl : ∀ i, 0 < lam i) (r₁ : n → ℝ) (r₂ r₃ : m → ℝ) :
    (∃ d : QPTriple m n, G *ᵥ d.1 - d.2.2 ᵥ* A = r₁ ∧ A *ᵥ d.1 - d.2.1 = r₂ ∧
      ∀ i, lam i * d.2.1 i + y i * d.2.2 i = r₃ i) ↔
      ∀ v, G *ᵥ v = 0 → A *ᵥ v = 0 → r₁ ⬝ᵥ v = 0 := by
  have hGs := hG.isHermitian.isSymm
  constructor
  · rintro ⟨d, h1, -, -⟩ v hGv hAv
    rw [← h1, sub_dotProduct, dotProduct_comm, hGs.dotProduct_mulVec_comm, hGv,
      dotProduct_zero, ← dotProduct_mulVec, hAv, dotProduct_zero, sub_zero]
  intro hK
  classical
  set D : m → ℝ := fun i ↦ lam i / y i
  set S : Matrix n n ℝ := G + Aᵀ * diagonal D * A
  set w : m → ℝ := fun i ↦ (r₃ i + lam i * r₂ i) / y i
  set g : n → ℝ := r₁ + w ᵥ* A
  have hS : ∀ v, S *ᵥ v = G *ᵥ v + (fun i ↦ D i * (A *ᵥ v) i) ᵥ* A := fun v ↦ by
    simp only [S, add_mulVec, ← mulVec_mulVec, mulVec_transpose]
    congr 2
    funext i
    exact mulVec_diagonal _ _ _
  have hSt : Sᵀ = S := by
    simp only [S, transpose_add, transpose_mul, diagonal_transpose, transpose_transpose,
      hGs.eq, Matrix.mul_assoc]
  have hg : ∀ v, S *ᵥ v = 0 → g ⬝ᵥ v = 0 := by
    intro v hv
    have hq : v ⬝ᵥ S *ᵥ v = v ⬝ᵥ G *ᵥ v + ∑ i, D i * (A *ᵥ v) i ^ 2 := by
      rw [hS, dotProduct_add]
      congr 1
      rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hv, dotProduct_zero] at hq
    have hD : ∀ i, 0 < D i := fun i ↦ div_pos (hl i) (hy i)
    have h1 := Matrix.PosSemidef.dotProduct_mulVec_self_nonneg hG v
    have h2 : ∀ i ∈ Finset.univ, 0 ≤ D i * (A *ᵥ v) i ^ 2 :=
      fun i _ ↦ mul_nonneg (hD i).le (sq_nonneg _)
    have h3 := Finset.sum_nonneg h2
    have hGv : G *ᵥ v = 0 := (Matrix.PosSemidef.mulVec_eq_zero_iff hG).2 (by linarith)
    have hAv : A *ᵥ v = 0 := funext fun i ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (by linarith) i (Finset.mem_univ i)
      simpa [(hD i).ne'] using this
    simp only [g, add_dotProduct, hK v hGv hAv, zero_add]
    rw [← dotProduct_mulVec, hAv, dotProduct_zero]
  obtain ⟨u, hu⟩ := exists_vecMul_eq_of_forall_dotProduct_eq_zero hg
  have hSu : S *ᵥ u = g := by rw [← hSt, mulVec_transpose, hu]
  rw [hS] at hSu
  refine ⟨(u, A *ᵥ u - r₂, w - fun i ↦ D i * (A *ᵥ u) i), ?_, ?_, fun i ↦ ?_⟩
  · simp only [sub_vecMul]
    linear_combination hSu
  · simp
  · simp only [Pi.sub_apply, w, D]
    have := (hy i).ne'
    field_simp
    ring

/-- **The matrix of the Newton system is nonsingular iff `ker G ∩ ker A = 0`**: for positive
semidefinite `G` and `y, λ > 0`, the system `G Δx - Aᵀ Δλ = r₁`, `A Δx - Δy = r₂`,
`Λ Δy + Y Δλ = r₃` of [NW, (16.58)][NW] has exactly one solution for every right-hand side iff
`G v = 0` and `A v = 0` only for `v = 0`; then the matrix `G + Aᵀ Y⁻¹ Λ A` of the normal
equations (16.62) is nonsingular. This is the analogue of [NW, Exercise 14.8][NW]. -/
theorem existsUnique_qpNewton_iff (hG : G.PosSemidef) {y lam : m → ℝ} (hy : ∀ i, 0 < y i)
    (hl : ∀ i, 0 < lam i) :
    (∀ (r₁ : n → ℝ) (r₂ r₃ : m → ℝ), ∃! d : QPTriple m n, G *ᵥ d.1 - d.2.2 ᵥ* A = r₁ ∧
      A *ᵥ d.1 - d.2.1 = r₂ ∧ ∀ i, lam i * d.2.1 i + y i * d.2.2 i = r₃ i) ↔
      ∀ v, G *ᵥ v = 0 → A *ᵥ v = 0 → v = 0 := by
  constructor
  · intro h v hGv hAv
    obtain ⟨d, -, hd⟩ := h 0 0 0
    have h1 := hd (v, 0, 0) ⟨by simp [hGv], by simp [hAv], by simp⟩
    have h2 := hd 0 ⟨by simp, by simp, by simp⟩
    exact congrArg Prod.fst (h1.trans h2.symm)
  · intro hK r₁ r₂ r₃
    obtain ⟨d, hd⟩ := (exists_qpNewton_iff hG hy hl r₁ r₂ r₃).2 fun v hGv hAv ↦ by
      rw [hK v hGv hAv, dotProduct_zero]
    refine ⟨d, hd, fun d' hd' ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := qpNewton_unique hG hy hl hd' hd
    have := hK (d'.1 - d.1) (by rw [mulVec_sub, h2, sub_self]) (by rw [mulVec_sub, h3, sub_self])
    exact Prod.ext (sub_eq_zero.1 this) h1

/-- **Existence of the search direction**: for positive semidefinite `G` and `y, λ > 0`, the
Newton system with residuals `r_d`, `r_p` has a solution iff `r_d` is orthogonal to
`ker G ∩ ker A`; in particular the system of the feasible methods (`r_d = 0`) is always
solvable (`ConvexAnalysis.exists_isQPDirection`). -/
theorem exists_isQPDirection_iff (hG : G.PosSemidef) {p : QPTriple m n} (hy : ∀ i, 0 < p.2.1 i)
    (hl : ∀ i, 0 < p.2.2 i) (rd : n → ℝ) (rp : m → ℝ) (σ : ℝ) :
    (∃ d, IsQPDirection G A rd rp σ p d) ↔ ∀ v, G *ᵥ v = 0 → A *ᵥ v = 0 → rd ⬝ᵥ v = 0 := by
  rw [show (∃ d, IsQPDirection G A rd rp σ p d) ↔ _ from exists_qpNewton_iff hG hy hl (-rd) (-rp)
    fun i ↦ σ * dualityMeasure p.2.1 p.2.2 - p.2.1 i * p.2.2 i]
  simp only [neg_dotProduct, neg_eq_zero]

/-- **The search direction of the feasible methods exists**: for positive semidefinite `G` and
`y, λ > 0`, the Newton system with `r_d = 0` has a solution for every `r_p` and `σ`, without
any condition on `G` and `A`. -/
theorem exists_isQPDirection (hG : G.PosSemidef) {p : QPTriple m n} (hy : ∀ i, 0 < p.2.1 i)
    (hl : ∀ i, 0 < p.2.2 i) (rp : m → ℝ) (σ : ℝ) : ∃ d, IsQPDirection G A 0 rp σ p d :=
  (exists_isQPDirection_iff hG hy hl 0 rp σ).2 fun v _ _ ↦ zero_dotProduct v

/-- **The Newton step of [NW] exists iff `c ⊥ ker G ∩ ker A`**: for positive semidefinite `G`
and a triple with `y, λ > 0`, the Newton system (16.58) with the residuals (16.59) of the
triple has a solution iff `cᵀ v = 0` for all `v` with `G v = 0` and `A v = 0`. (If this fails
and the quadratic program is feasible, its objective is unbounded below, since
`q (x + t v) = q x + t cᵀ v` and `A (x + t v) = A x` for symmetric `G`; this remark is not
formalized here.) -/
theorem exists_isQPDirection_qpResidual_iff (hG : G.PosSemidef) {p : QPTriple m n}
    (hy : ∀ i, 0 < p.2.1 i) (hl : ∀ i, 0 < p.2.2 i) (σ : ℝ) :
    (∃ d, IsQPDirection G A (qpDualResidual G A c p) (qpPrimalResidual A b p) σ p d) ↔
      ∀ v, G *ᵥ v = 0 → A *ᵥ v = 0 → c ⬝ᵥ v = 0 := by
  rw [exists_isQPDirection_iff hG hy hl]
  refine forall_congr' fun v ↦ imp_congr_right fun hGv ↦ imp_congr_right fun hAv ↦ ?_
  have hGs := hG.isHermitian.isSymm
  rw [qpDualResidual, add_dotProduct, sub_dotProduct, dotProduct_comm (G *ᵥ p.1),
    hGs.dotProduct_mulVec_comm, hGv, dotProduct_zero, ← dotProduct_mulVec, hAv, dotProduct_zero,
    sub_zero, zero_add]

/-- **Uniqueness of the search direction in `(Δy, Δλ)`**: two solutions of the Newton system at
a triple with `y, λ > 0` (positive semidefinite `G`) have the same `Δy`, `Δλ`, `G Δx` and
`A Δx`. -/
theorem IsQPDirection.snd_eq (hG : G.PosSemidef) {rd : n → ℝ} {rp : m → ℝ} {σ : ℝ}
    {p d d' : QPTriple m n} (hy : ∀ i, 0 < p.2.1 i) (hl : ∀ i, 0 < p.2.2 i)
    (hd : IsQPDirection G A rd rp σ p d) (hd' : IsQPDirection G A rd rp σ p d') :
    d.2 = d'.2 ∧ G *ᵥ d.1 = G *ᵥ d'.1 ∧ A *ᵥ d.1 = A *ᵥ d'.1 :=
  qpNewton_unique hG hy hl hd hd'

/-- **Uniqueness of the search direction** if `ker G ∩ ker A = 0`. -/
theorem IsQPDirection.eq (hG : G.PosSemidef) (hK : ∀ v, G *ᵥ v = 0 → A *ᵥ v = 0 → v = 0)
    {rd : n → ℝ} {rp : m → ℝ} {σ : ℝ} {p d d' : QPTriple m n} (hy : ∀ i, 0 < p.2.1 i)
    (hl : ∀ i, 0 < p.2.2 i) (hd : IsQPDirection G A rd rp σ p d)
    (hd' : IsQPDirection G A rd rp σ p d') : d = d' := by
  obtain ⟨h1, h2, h3⟩ := hd.snd_eq hG hy hl hd'
  have := hK (d.1 - d'.1) (by rw [mulVec_sub, h2, sub_self]) (by rw [mulVec_sub, h3, sub_self])
  exact Prod.ext (sub_eq_zero.1 this) h1

/-! ### The quadratic term of the complementarity measure -/

/-- For `x, s > 0`, `uᵀ v ≤ ¼ ∑ (sᵢ uᵢ + xᵢ vᵢ)² / (xᵢ sᵢ)` (termwise from
`(s u + x v)² - 4 x s u v = (s u - x v)²`); the companion of the scaled form of
[NW, Lemma 14.1][NW] (`ConvexAnalysis.sqrt_sum_mul_sq_le_of_pos`). -/
theorem dotProduct_le_sum_sq_div {x s u v : n → ℝ} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) :
    u ⬝ᵥ v ≤ (∑ i, (s i * u i + x i * v i) ^ 2 / (x i * s i)) / 4 := by
  rw [Finset.sum_div, dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw : 0 < x i * s i := mul_pos (hx i) (hs i)
  rw [div_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (s i * u i - x i * v i)]

/-- **The quadratic term, sharp form**: under the hypotheses of [NW, Lemma 14.2][NW] for vectors
(`ConvexAnalysis.sqrt_sum_mul_sq_le_of_forall_le_mul'`), for every `σ`,
`uᵀ v / n ≤ (1 - 2 σ + σ² / γ) μ / 4`. -/
theorem dualityMeasure_le_of_forall_le_mul' {x s u v : n → ℝ} {γ σ : ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∀ i, 0 < s i) (hcen : ∀ i, γ * dualityMeasure x s ≤ x i * s i) (hγ : 0 < γ)
    (h : ∀ i, s i * u i + x i * v i = σ * dualityMeasure x s - x i * s i) :
    dualityMeasure u v ≤ (1 - 2 * σ + σ ^ 2 / γ) / 4 * dualityMeasure x s := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [dualityMeasure]
  have hN : (0 : ℝ) < Fintype.card n := by positivity
  have h1 := dotProduct_le_sum_sq_div (u := u) (v := v) hx hs
  have h2 := sum_sq_div_mul_le hx hs hcen hγ h
  refine le_of_mul_le_mul_left ?_ hN
  rw [card_mul_dualityMeasure]
  have e : (Fintype.card n : ℝ) * ((1 - 2 * σ + σ ^ 2 / γ) / 4 * dualityMeasure x s) =
      (1 - 2 * σ + σ ^ 2 / γ) * (Fintype.card n * dualityMeasure x s) / 4 := by ring
  rw [e]
  linarith

/-- **The quadratic term is at most `(1 + 1/γ) μ / 4`**: under the hypotheses of
[NW, Lemma 14.2][NW] for vectors (`ConvexAnalysis.sqrt_sum_mul_sq_le_of_forall_le_mul`) with
`σ ∈ [0, 1]`, `uᵀ v / n ≤ (1 + 1/γ) μ / 4`. For the search directions of quadratic programs this
bounds the term `α² Δyᵀ Δλ / m` of `μ(α)` by a multiple of `μ` independent of `m`. -/
theorem dualityMeasure_le_of_forall_le_mul {x s u v : n → ℝ} {γ σ : ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∀ i, 0 < s i) (hcen : ∀ i, γ * dualityMeasure x s ≤ x i * s i) (hγ : 0 < γ)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (h : ∀ i, s i * u i + x i * v i = σ * dualityMeasure x s - x i * s i) :
    dualityMeasure u v ≤ (1 + 1 / γ) / 4 * dualityMeasure x s := by
  refine (dualityMeasure_le_of_forall_le_mul' hx hs hcen hγ h).trans
    (mul_le_mul_of_nonneg_right ?_ (dualityMeasure_nonneg (fun i ↦ (hx i).le)
      fun i ↦ (hs i).le))
  have : σ ^ 2 / γ ≤ 1 / γ := by gcongr; nlinarith
  linarith

/-! ### The long-step path-following method for convex quadratic programs -/

/-- The lower bound `2^(3/2) γ (1 - γ) / (1 + γ) · σ (1 - σ) / (m + 1)` on the step length of the
long-step method for quadratic programs: the bound (14.27) of [NW] with `σ (1 - σ)` in place of
`σ` and `m + 1` in place of `n`. Steps up to it stay in `N₋∞(γ)`
(`ConvexAnalysis.IsQPDirection.add_smul_mem_qpWideNbhd`) and decrease the complementarity
measure by at least half the linear rate
(`ConvexAnalysis.IsQPDirection.dualityMeasure_add_smul_le`). -/
noncomputable def qpLongStepBound (γ σ : ℝ) (N : ℕ) : ℝ :=
  2 * √2 * γ * (1 - γ) / (1 + γ) * (σ * (1 - σ)) / (N + 1)

/-- The constant `δ = 2^(3/2) γ (1 - γ) / (1 + γ) · σmin (1 - σmax)² / 4` of the long-step method
for quadratic programs, the analogue of `δ` in [NW, Theorem 14.3][NW]; it does not depend on
`m`. -/
noncomputable def qpLongStepDelta (γ σmin σmax : ℝ) : ℝ :=
  2 * √2 * γ * (1 - γ) / (1 + γ) * (σmin * (1 - σmax) ^ 2) / 4

private theorem coeff_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    0 ≤ 2 * √2 * γ * (1 - γ) / (1 + γ) := by
  have : 0 ≤ 1 - γ := by linarith
  positivity

/-- The bound `ᾱ` is nonnegative for `γ, σ ∈ [0, 1]`. -/
theorem qpLongStepBound_nonneg {γ σ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (N : ℕ) : 0 ≤ qpLongStepBound γ σ N := by
  unfold qpLongStepBound
  have := coeff_nonneg hγ hγ1
  have : 0 ≤ 1 - σ := by linarith
  positivity

/-- The bound `ᾱ` is at most NW's bound (14.27) with `m + 1` in place of `n`. -/
theorem qpLongStepBound_le_longStepBound {γ σ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (N : ℕ) :
    qpLongStepBound γ σ N ≤ longStepBound γ σ (N + 1) := by
  unfold qpLongStepBound longStepBound
  push_cast
  have := coeff_nonneg hγ hγ1
  gcongr
  nlinarith [sq_nonneg σ]

/-- The bound `ᾱ` is less than `1` for `γ, σ ∈ [0, 1]`. -/
theorem qpLongStepBound_lt_one {γ σ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (N : ℕ) : qpLongStepBound γ σ N < 1 :=
  (qpLongStepBound_le_longStepBound hγ hγ1 N).trans_lt
    (longStepBound_lt_one hγ hγ1 hσ hσ1 (Nat.succ_ne_zero N))

/-- For `m ≥ 1`, the bound `ᾱ` is at most `2 γ (1 - σ) / (1 + γ)`, the step length up to which the
complementarity measure decreases by half the linear rate. -/
theorem qpLongStepBound_le {γ σ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {N : ℕ} (hN : N ≠ 0) : qpLongStepBound γ σ N ≤ 2 * γ * (1 - σ) / (1 + γ) := by
  have hN1 : (2 : ℝ) ≤ N + 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    linarith
  have h1 : 0 ≤ 1 - σ := by linarith
  have h2 : 0 ≤ 1 - γ := by linarith
  have e : qpLongStepBound γ σ N =
      2 * γ * (1 - σ) / (1 + γ) * (√2 * ((1 - γ) * σ) / (N + 1)) := by
    unfold qpLongStepBound; ring
  rw [e]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_le_one (by positivity)]
  have : (1 - γ) * σ ≤ 1 := by nlinarith
  nlinarith [sqrt_two_le_two, Real.sqrt_nonneg 2, mul_nonneg h2 hσ]

/-- `δ > 0` for `γ ∈ (0, 1)` and `0 < σmin ≤ σmax < 1`. -/
theorem qpLongStepDelta_pos {γ σmin σmax : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hσmin : 0 < σmin)
    (hσmax : σmax < 1) : 0 < qpLongStepDelta γ σmin σmax := by
  unfold qpLongStepDelta
  have h1 : 0 < 1 - γ := by linarith
  have h2 : 0 < 1 - σmax := by linarith
  positivity

/-- `δ ≥ 0` for `γ ∈ [0, 1]` and `σmin ≥ 0`. -/
theorem qpLongStepDelta_nonneg {γ σmin σmax : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσmin : 0 ≤ σmin) :
    0 ≤ qpLongStepDelta γ σmin σmax := by
  unfold qpLongStepDelta
  have := coeff_nonneg hγ hγ1
  positivity

/-- `δ ≤ 1` for `γ, σmin, σmax ∈ [0, 1]`. -/
theorem qpLongStepDelta_le_one {γ σmin σmax : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσmin : 0 ≤ σmin)
    (hσmin1 : σmin ≤ 1) (hσmax0 : 0 ≤ σmax) (hσmax : σmax ≤ 1) :
    qpLongStepDelta γ σmin σmax ≤ 1 := by
  unfold qpLongStepDelta
  have h0 := coeff_nonneg hγ hγ1
  have hc : 2 * √2 * γ * (1 - γ) / (1 + γ) ≤ 2 * √2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.sqrt_nonneg 2, mul_nonneg (Real.sqrt_nonneg 2) hγ]
  have hs : σmin * (1 - σmax) ^ 2 ≤ 1 := by
    have h1 : (1 - σmax) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1 - σmax)]
  have := mul_le_mul hc hs (by nlinarith [sq_nonneg (1 - σmax)]) (by positivity)
  nlinarith [sqrt_two_le_two]

namespace IsQPDirection

variable {γ σ : ℝ} {p d : QPTriple m n}

/-- The quadratic term along a solution of the Newton system (16.58) at `p ∈ N₋∞(γ)` (any
residuals): `Δyᵀ Δλ / m ≤ (1 + 1/γ) μ / 4` for `γ > 0`, `σ ∈ [0, 1]`. -/
theorem dualityMeasure_le {rd : n → ℝ} {rp : m → ℝ} (hp : p ∈ qpWideNbhd G A b c γ)
    (hγ : 0 < γ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hd : IsQPDirection G A rd rp σ p d) :
    dualityMeasure d.2.1 d.2.2 ≤ (1 + 1 / γ) / 4 * dualityMeasure p.2.1 p.2.2 :=
  dualityMeasure_le_of_forall_le_mul hp.1.2.2.1 hp.1.2.2.2 hp.2 hγ hσ hσ1 hd.2.2

/-- The products along the step stay above `γ μ(t)` for `t ∈ [0, ᾱ']`, with `ᾱ'` NW's bound
(14.27) with `m + 1` in place of `n`. -/
private theorem le_add_smul_mul (hG : G.PosSemidef) (hp : p ∈ qpWideNbhd G A b c γ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hd : IsQPDirection G A 0 0 σ p d)
    {t : ℝ} (ht : 0 ≤ t) (htle : t ≤ longStepBound γ σ (Fintype.card m + 1)) (i : m) :
    γ * dualityMeasure (p + t • d).2.1 (p + t • d).2.2 ≤
      (p + t • d).2.1 i * (p + t • d).2.2 i := by
  have : Nonempty m := ⟨i⟩
  set μ := dualityMeasure p.2.1 p.2.2
  set μd := dualityMeasure d.2.1 d.2.2
  have hμ : 0 < μ := dualityMeasure_pos hp.1.2.2.1 hp.1.2.2.2
  have hN : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  have hB := sqrt_sum_mul_sq_le_of_forall_le_mul hp.1.2.2.1 hp.1.2.2.2 hp.2 hγ hσ hσ1
    (hd.dotProduct_nonneg hG) hd.2.2
  have hi := abs_le_sqrt_sum_sq (fun j ↦ d.2.1 j * d.2.2 j) i
  have hprod := abs_le.1 (hi.trans hB) |>.1
  have hT : μd ≤ (1 + 1 / γ) / 4 * μ := hd.dualityMeasure_le hp hγ hσ hσ1
  have hcen := hp.2 i
  rw [hd.dualityMeasure_add_smul, hd.add_smul_mul]
  set B := √2 / 4 * ((1 + 1 / γ) * (Fintype.card m * μ)) with hBdef
  set T₀ := (1 + 1 / γ) / 4 * μ with hT₀
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hkey : t * (B + γ * T₀) ≤ σ * μ * (1 - γ) := by
    have hX : 0 ≤ B + γ * T₀ := by positivity
    have h1γ : 0 ≤ 1 - γ := by linarith
    calc t * (B + γ * T₀) ≤ longStepBound γ σ (Fintype.card m + 1) * (B + γ * T₀) :=
          mul_le_mul_of_nonneg_right htle hX
      _ = σ * μ * (1 - γ) * ((2 * Fintype.card m + √2 * γ) / (2 * (Fintype.card m + 1))) := by
          rw [hBdef, hT₀]
          unfold longStepBound
          push_cast
          field_simp
          linear_combination (4 * (1 - γ) * σ * (1 + γ) * Fintype.card m) * hsq
      _ ≤ σ * μ * (1 - γ) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          nlinarith [sqrt_two_le_two]
      _ = σ * μ * (1 - γ) := mul_one _
  have ht1 : t ≤ 1 := htle.trans (longStepBound_lt_one hγ.le hγ1 hσ hσ1
    (Nat.succ_ne_zero _)).le
  have a1 : (1 - t) * (γ * μ) ≤ (1 - t) * (p.2.1 i * p.2.2 i) :=
    mul_le_mul_of_nonneg_left hcen (by linarith)
  have a2 := mul_le_mul_of_nonneg_left hprod (sq_nonneg t)
  have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (sq_nonneg t)) hγ.le
  have a4 := mul_le_mul_of_nonneg_left hkey ht
  nlinarith

/-- **Steps up to `ᾱ'` stay in `N₋∞(γ)`**, the analogue of [NW, (14.26)][NW]: for positive
semidefinite `G`, `p ∈ N₋∞(γ)` with `γ ∈ (0, 1]`, `σ ∈ [0, 1]` and the direction of the feasible
methods, `p + α d ∈ N₋∞(γ)` for `0 ≤ α ≤ 2^(3/2) γ (1 - γ) / (1 + γ) · σ / (m + 1)`, NW's bound
(14.27) with `m + 1` in place of `n` (the quadratic term of `μ(α)` costs the `+ 1`). -/
theorem add_smul_mem_qpWideNbhd (hG : G.PosSemidef) (hp : p ∈ qpWideNbhd G A b c γ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hd : IsQPDirection G A 0 0 σ p d)
    {α : ℝ} (hα : 0 ≤ α) (hαle : α ≤ longStepBound γ σ (Fintype.card m + 1)) :
    p + α • d ∈ qpWideNbhd G A b c γ := by
  obtain ⟨hr1, hr2⟩ := hd.qpResidual_add_smul hp.1.1 hp.1.2.1 α
  have hpos : ∀ i, 0 < p.2.1 i + α * d.2.1 i ∧ 0 < p.2.2 i + α * d.2.2 i := fun i ↦ by
    have : Nonempty m := ⟨i⟩
    have hμ : 0 < dualityMeasure p.2.1 p.2.2 := dualityMeasure_pos hp.1.2.2.1 hp.1.2.2.2
    have hμd := hd.dualityMeasure_nonneg hG
    refine pos_of_forall_mul_pos (hp.1.2.2.1 i) (hp.1.2.2.2 i) hα fun t ht ↦ ?_
    have h := hd.le_add_smul_mul hG hp hγ hγ1 hσ hσ1 ht.1 (ht.2.trans hαle) i
    have ht1 : t < 1 := (ht.2.trans hαle).trans_lt
      (longStepBound_lt_one hγ.le hγ1 hσ hσ1 (Nat.succ_ne_zero _))
    rw [hd.dualityMeasure_add_smul] at h
    have : t * (1 - σ) ≤ t := by nlinarith [ht.1]
    have : 0 < 1 - t * (1 - σ) := by linarith
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h
    exact lt_of_lt_of_le (by positivity) h
  refine ⟨⟨hr1, hr2, fun i ↦ by simpa using (hpos i).1, fun i ↦ by simpa using (hpos i).2⟩,
    fun i ↦ hd.le_add_smul_mul hG hp hγ hγ1 hσ hσ1 hα hαle i⟩

/-- **Sufficient decrease of the complementarity measure**: for `p ∈ N₋∞(γ)` with `γ > 0`,
`σ ∈ [0, 1]` and a solution of the Newton system (16.58) (any residuals, any `G`), steps
`0 ≤ α ≤ 2 γ (1 - σ) / (1 + γ)` have `μ(α) ≤ (1 - α (1 - σ) / 2) μ`: the quadratic term
`α² Δyᵀ Δλ / m` costs at most half of the linear decrease `α (1 - σ) μ`. -/
theorem dualityMeasure_add_smul_le {rd : n → ℝ} {rp : m → ℝ} (hp : p ∈ qpWideNbhd G A b c γ)
    (hγ : 0 < γ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hd : IsQPDirection G A rd rp σ p d) {α : ℝ}
    (hα : 0 ≤ α) (hαle : α ≤ 2 * γ * (1 - σ) / (1 + γ)) :
    dualityMeasure (p + α • d).2.1 (p + α • d).2.2 ≤
      (1 - α * (1 - σ) / 2) * dualityMeasure p.2.1 p.2.2 := by
  rw [hd.dualityMeasure_add_smul]
  have hμ : 0 ≤ dualityMeasure p.2.1 p.2.2 :=
    ConvexAnalysis.dualityMeasure_nonneg (fun i ↦ (hp.1.2.2.1 i).le) fun i ↦ (hp.1.2.2.2 i).le
  have hT := hd.dualityMeasure_le hp hγ hσ hσ1
  have h1σ : 0 ≤ 1 - σ := by linarith
  have h1 : α * dualityMeasure d.2.1 d.2.2 ≤ (1 - σ) * dualityMeasure p.2.1 p.2.2 / 2 :=
    calc α * dualityMeasure d.2.1 d.2.2
        ≤ α * ((1 + 1 / γ) / 4 * dualityMeasure p.2.1 p.2.2) := mul_le_mul_of_nonneg_left hT hα
      _ ≤ 2 * γ * (1 - σ) / (1 + γ) * ((1 + 1 / γ) / 4 * dualityMeasure p.2.1 p.2.2) :=
          mul_le_mul_of_nonneg_right hαle (by positivity)
      _ = (1 - σ) * dualityMeasure p.2.1 p.2.2 / 2 := by
          field_simp
          ring
  nlinarith [mul_le_mul_of_nonneg_left h1 hα]

/-- **The guaranteed step `ᾱ`**: for positive semidefinite `G`, `p ∈ N₋∞(γ)` with `γ ∈ (0, 1]`,
`σ ∈ [0, 1]` and the direction of the feasible methods, `ᾱ = ConvexAnalysis.qpLongStepBound γ σ m`
lies in `[0, 1]`, keeps the triple in `N₋∞(γ)` and gives `μ(ᾱ) ≤ (1 - ᾱ (1 - σ) / 2) μ`. -/
theorem qpLongStepBound_mem (hG : G.PosSemidef) (hp : p ∈ qpWideNbhd G A b c γ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hd : IsQPDirection G A 0 0 σ p d) :
    qpLongStepBound γ σ (Fintype.card m) ∈ Icc (0 : ℝ) 1 ∧
      p + qpLongStepBound γ σ (Fintype.card m) • d ∈ qpWideNbhd G A b c γ ∧
      dualityMeasure (p + qpLongStepBound γ σ (Fintype.card m) • d).2.1
          (p + qpLongStepBound γ σ (Fintype.card m) • d).2.2 ≤
        (1 - qpLongStepBound γ σ (Fintype.card m) * (1 - σ) / 2) * dualityMeasure p.2.1 p.2.2 := by
  have h0 : 0 ≤ qpLongStepBound γ σ (Fintype.card m) := qpLongStepBound_nonneg hγ.le hγ1 hσ hσ1 _
  refine ⟨⟨h0, (qpLongStepBound_lt_one hγ.le hγ1 hσ hσ1 _).le⟩,
    hd.add_smul_mem_qpWideNbhd hG hp hγ hγ1 hσ hσ1 h0
      (qpLongStepBound_le_longStepBound hγ.le hγ1 _), ?_⟩
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [dualityMeasure]
  exact hd.dualityMeasure_add_smul_le hp hγ hσ hσ1 h0
    (qpLongStepBound_le hγ.le hγ1 hσ hσ1 Fintype.card_ne_zero)

/-- `μ(α)` is a continuous (quadratic) function of the step length. -/
theorem continuous_dualityMeasure {rd : n → ℝ} {rp : m → ℝ}
    (hd : IsQPDirection G A rd rp σ p d) :
    Continuous fun α : ℝ ↦ dualityMeasure (p + α • d).2.1 (p + α • d).2.2 := by
  rw [show (fun α : ℝ ↦ dualityMeasure (p + α • d).2.1 (p + α • d).2.2) = fun α ↦
    (1 - α * (1 - σ)) * dualityMeasure p.2.1 p.2.2 + α ^ 2 * dualityMeasure d.2.1 d.2.2 from
    funext hd.dualityMeasure_add_smul]
  fun_prop

/-- **The neighborhood-feasible step lengths form a compact set**: for positive semidefinite
`G`, `p ∈ N₋∞(γ)`, `γ > 0`, `σ ∈ (0, 1]` and the direction of the feasible methods, the
`α ∈ [0, 1]` with `p + α d ∈ N₋∞(γ)` form a closed set (on it `yᵢ λᵢ ≥ γ μ(α) ≥ γ σ μ > 0`, so
the strict inequalities of `N₋∞(γ)` follow from the closed ones). -/
theorem isCompact_setOf_mem_qpWideNbhd (hG : G.PosSemidef) (hp : p ∈ qpWideNbhd G A b c γ)
    (hγ : 0 < γ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hd : IsQPDirection G A 0 0 σ p d) :
    IsCompact {α ∈ Icc (0 : ℝ) 1 | p + α • d ∈ qpWideNbhd G A b c γ} := by
  set μ := dualityMeasure p.2.1 p.2.2
  set μd := dualityMeasure d.2.1 d.2.2
  have hμd : 0 ≤ μd := hd.dualityMeasure_nonneg hG
  have hS : {α ∈ Icc (0 : ℝ) 1 | p + α • d ∈ qpWideNbhd G A b c γ} = Icc 0 1 ∩
      ⋂ i, ({α | 0 ≤ p.2.1 i + α * d.2.1 i} ∩ {α | 0 ≤ p.2.2 i + α * d.2.2 i} ∩
        {α | γ * ((1 - α * (1 - σ)) * μ + α ^ 2 * μd) ≤
          (p.2.1 i + α * d.2.1 i) * (p.2.2 i + α * d.2.2 i)}) := by
    ext α
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨hα, ⟨-, -, hy, hl⟩, hcen⟩
      refine ⟨hα, fun i ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
      · simpa using (hy i).le
      · simpa using (hl i).le
      · have := hcen i
        rw [hd.dualityMeasure_add_smul] at this
        simpa using this
    · rintro ⟨hα, h⟩
      have hpos : ∀ i, 0 < (p.2.1 i + α * d.2.1 i) * (p.2.2 i + α * d.2.2 i) := fun i ↦ by
        have : Nonempty m := ⟨i⟩
        have hμ : 0 < μ := dualityMeasure_pos hp.1.2.2.1 hp.1.2.2.2
        have : 0 < 1 - α * (1 - σ) := by nlinarith [hα.1, hα.2]
        exact lt_of_lt_of_le (by positivity) (h i).2
      obtain ⟨hr1, hr2⟩ := hd.qpResidual_add_smul hp.1.1 hp.1.2.1 α
      refine ⟨hα, ⟨hr1, hr2, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        refine lt_of_le_of_ne (h i).1.1 fun h0 ↦ ?_
        simpa [← h0] using hpos i
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine lt_of_le_of_ne (h i).1.2 fun h0 ↦ ?_
        simpa [← h0] using hpos i
      · rw [hd.dualityMeasure_add_smul]
        simpa using (h i).2
  rw [hS]
  refine isCompact_Icc.inter_right (isClosed_iInter fun i ↦ ?_)
  refine ((isClosed_le continuous_const ?_).inter (isClosed_le continuous_const ?_)).inter
    (isClosed_le ?_ ?_) <;> fun_prop

end IsQPDirection

variable (G A b c) in
/-- One step of the **long-step path-following method for convex quadratic programs**, the
analogue of [NW, Algorithm 14.2][NW] with a sufficient decrease condition: `σ ∈ [σmin, σmax]`,
`d` solves the Newton system of the feasible methods (zero residuals), and the step length
`α ∈ [0, 1]` keeps the triple in `N₋∞(γ)` and decreases the complementarity measure at least as
much as the guaranteed step `ᾱ = ConvexAnalysis.qpLongStepBound γ σ m` would by
`ConvexAnalysis.IsQPDirection.qpLongStepBound_mem`: `μ(α) ≤ (1 - ᾱ (1 - σ) / 2) μ`. The step
with the largest `α` (`ConvexAnalysis.IsQPLongStepMax`) and the step minimizing `μ(α)`
(`ConvexAnalysis.IsQPLongStepMin`) are instances. Unlike for linear programs, a decrease
condition does not follow from the neighborhood: `μ(α)` has the quadratic term
`α² Δyᵀ Δλ / m ≥ 0`, and the largest `α` with the triple in `N₋∞(γ)` can increase `μ`
(`ConvexAnalysis.exists_qpWideNbhd_dualityMeasure_lt`). -/
def IsQPLongStep (γ σmin σmax : ℝ) (p q : QPTriple m n) : Prop :=
  ∃ σ ∈ Icc σmin σmax, ∃ d, IsQPDirection G A 0 0 σ p d ∧
    ∃ α ∈ Icc (0 : ℝ) 1, p + α • d ∈ qpWideNbhd G A b c γ ∧
      dualityMeasure (p + α • d).2.1 (p + α • d).2.2 ≤
        (1 - qpLongStepBound γ σ (Fintype.card m) * (1 - σ) / 2) * dualityMeasure p.2.1 p.2.2 ∧
      q = p + α • d

variable (G A b c) in
/-- One step of the long-step method for convex quadratic programs with the largest step:
`σ ∈ [σmin, σmax]`, `d` solves the Newton system of the feasible methods, and `α` is the largest
value in `[0, 1]` with `p + α d ∈ N₋∞(γ)` and `μ(α) ≤ (1 - α (1 - σ) / 2) μ`: the rule (14.20)
of [NW, Algorithm 14.2][NW], transferred to quadratic programs, with a sufficient decrease
condition added ((16.60) of [NW] allows further conditions on `α`). -/
def IsQPLongStepMax (γ σmin σmax : ℝ) (p q : QPTriple m n) : Prop :=
  ∃ σ ∈ Icc σmin σmax, ∃ d, IsQPDirection G A 0 0 σ p d ∧
    ∃ α, IsGreatest {α ∈ Icc (0 : ℝ) 1 | p + α • d ∈ qpWideNbhd G A b c γ ∧
      dualityMeasure (p + α • d).2.1 (p + α • d).2.2 ≤
        (1 - α * (1 - σ) / 2) * dualityMeasure p.2.1 p.2.2} α ∧ q = p + α • d

variable (G A b c) in
/-- One step of the long-step method for convex quadratic programs that **minimizes `μ(α)`** over
the `α ∈ [0, 1]` with `p + α d ∈ N₋∞(γ)`, for `σ ∈ [σmin, σmax]` and a direction of the
feasible methods. For linear programs `μ(α)` is affine and decreasing, so this is the largest
step (14.20) of [NW, Algorithm 14.2][NW]; for quadratic programs it is the faithful analogue. -/
def IsQPLongStepMin (γ σmin σmax : ℝ) (p q : QPTriple m n) : Prop :=
  ∃ σ ∈ Icc σmin σmax, ∃ d, IsQPDirection G A 0 0 σ p d ∧
    ∃ α ∈ {α ∈ Icc (0 : ℝ) 1 | p + α • d ∈ qpWideNbhd G A b c γ},
      IsMinOn (fun α ↦ dualityMeasure (p + α • d).2.1 (p + α • d).2.2)
        {α ∈ Icc (0 : ℝ) 1 | p + α • d ∈ qpWideNbhd G A b c γ} α ∧ q = p + α • d

/-- **The largest step exists**: for positive semidefinite `G`, `p ∈ N₋∞(γ)`, `γ > 0`,
`σ ∈ (0, 1]` and the direction of the feasible methods, the set of `α ∈ [0, 1]` with
`p + α d ∈ N₋∞(γ)` and `μ(α) ≤ (1 - α (1 - σ) / 2) μ` is compact, so it has a largest
element. -/
theorem IsQPDirection.exists_isGreatest (hG : G.PosSemidef) {γ σ : ℝ} {p d : QPTriple m n}
    (hp : p ∈ qpWideNbhd G A b c γ) (hγ : 0 < γ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hd : IsQPDirection G A 0 0 σ p d) :
    ∃ α, IsGreatest {α ∈ Icc (0 : ℝ) 1 | p + α • d ∈ qpWideNbhd G A b c γ ∧
      dualityMeasure (p + α • d).2.1 (p + α • d).2.2 ≤
        (1 - α * (1 - σ) / 2) * dualityMeasure p.2.1 p.2.2} α := by
  have hc : IsClosed {α : ℝ | dualityMeasure (p + α • d).2.1 (p + α • d).2.2 ≤
      (1 - α * (1 - σ) / 2) * dualityMeasure p.2.1 p.2.2} :=
    isClosed_le hd.continuous_dualityMeasure (by fun_prop)
  have hK := (hd.isCompact_setOf_mem_qpWideNbhd hG hp hγ hσ hσ1).inter_right hc
  have e : {α ∈ Icc (0 : ℝ) 1 | p + α • d ∈ qpWideNbhd G A b c γ ∧
      dualityMeasure (p + α • d).2.1 (p + α • d).2.2 ≤
        (1 - α * (1 - σ) / 2) * dualityMeasure p.2.1 p.2.2} =
      {α ∈ Icc (0 : ℝ) 1 | p + α • d ∈ qpWideNbhd G A b c γ} ∩
        {α : ℝ | dualityMeasure (p + α • d).2.1 (p + α • d).2.2 ≤
          (1 - α * (1 - σ) / 2) * dualityMeasure p.2.1 p.2.2} := by
    ext α; simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [e]
  exact hK.exists_isGreatest ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simpa using hp⟩, by simp⟩

/-- **The method can always proceed**: from every `p ∈ N₋∞(γ)` there is a step of
`ConvexAnalysis.IsQPLongStepMax`, for positive semidefinite `G`, `γ > 0` and
`0 < σmin ≤ σmax ≤ 1`, without any condition on `G` and `A`. -/
theorem exists_isQPLongStepMax (hG : G.PosSemidef) {γ σmin σmax : ℝ} {p : QPTriple m n}
    (hp : p ∈ qpWideNbhd G A b c γ) (hγ : 0 < γ) (hσmin : 0 < σmin) (hσ : σmin ≤ σmax)
    (hσmax : σmax ≤ 1) : ∃ q, IsQPLongStepMax G A b c γ σmin σmax p q := by
  obtain ⟨d, hd⟩ := exists_isQPDirection (A := A) hG hp.1.2.2.1 hp.1.2.2.2 0 σmin
  obtain ⟨α, hα⟩ := hd.exists_isGreatest hG hp hγ hσmin (hσ.trans hσmax)
  exact ⟨_, σmin, ⟨le_rfl, hσ⟩, d, hd, α, hα, rfl⟩

/-- **The step minimizing `μ(α)` exists**: from every `p ∈ N₋∞(γ)` there is a step of
`ConvexAnalysis.IsQPLongStepMin`, for positive semidefinite `G`, `γ > 0` and
`0 < σmin ≤ σmax ≤ 1`. -/
theorem exists_isQPLongStepMin (hG : G.PosSemidef) {γ σmin σmax : ℝ} {p : QPTriple m n}
    (hp : p ∈ qpWideNbhd G A b c γ) (hγ : 0 < γ) (hσmin : 0 < σmin) (hσ : σmin ≤ σmax)
    (hσmax : σmax ≤ 1) : ∃ q, IsQPLongStepMin G A b c γ σmin σmax p q := by
  obtain ⟨d, hd⟩ := exists_isQPDirection (A := A) hG hp.1.2.2.1 hp.1.2.2.2 0 σmin
  obtain ⟨α, hα, hmin⟩ := (hd.isCompact_setOf_mem_qpWideNbhd hG hp hγ hσmin
    (hσ.trans hσmax)).exists_isMinOn ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hp⟩
    hd.continuous_dualityMeasure.continuousOn
  exact ⟨_, σmin, ⟨le_rfl, hσ⟩, d, hd, α, hα, hmin, rfl⟩

/-- Steps with the largest step length stay in `N₋∞(γ)`. -/
theorem IsQPLongStepMax.mem_qpWideNbhd {γ σmin σmax : ℝ} {p q : QPTriple m n}
    (h : IsQPLongStepMax G A b c γ σmin σmax p q) : q ∈ qpWideNbhd G A b c γ := by
  obtain ⟨σ, -, d, -, α, hα, rfl⟩ := h
  exact hα.1.2.1

/-- Steps minimizing `μ(α)` stay in `N₋∞(γ)`. -/
theorem IsQPLongStepMin.mem_qpWideNbhd {γ σmin σmax : ℝ} {p q : QPTriple m n}
    (h : IsQPLongStepMin G A b c γ σmin σmax p q) : q ∈ qpWideNbhd G A b c γ := by
  obtain ⟨σ, -, d, -, α, hα, -, rfl⟩ := h
  exact hα.2

/-- Steps of the long-step method stay in `N₋∞(γ)`. -/
theorem IsQPLongStep.mem_qpWideNbhd {γ σmin σmax : ℝ} {p q : QPTriple m n}
    (h : IsQPLongStep G A b c γ σmin σmax p q) : q ∈ qpWideNbhd G A b c γ := by
  obtain ⟨σ, -, d, -, α, -, hq, -, rfl⟩ := h
  exact hq

/-- **The largest step is admissible**: a step of `ConvexAnalysis.IsQPLongStepMax` from
`p ∈ N₋∞(γ)` has `α ≥ ᾱ`, so it is a step of `ConvexAnalysis.IsQPLongStep`. -/
theorem IsQPLongStepMax.isQPLongStep (hG : G.PosSemidef) {γ σmin σmax : ℝ} {p q : QPTriple m n}
    (h : IsQPLongStepMax G A b c γ σmin σmax p q) (hp : p ∈ qpWideNbhd G A b c γ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hσmin : 0 ≤ σmin) (hσmax : σmax ≤ 1) :
    IsQPLongStep G A b c γ σmin σmax p q := by
  obtain ⟨σ, hσ, d, hd, α, hα, rfl⟩ := h
  have hσ1 : σ ≤ 1 := hσ.2.trans hσmax
  obtain ⟨h0, hmem, hdec⟩ := hd.qpLongStepBound_mem hG hp hγ hγ1 (hσmin.trans hσ.1) hσ1
  have hle := hα.2 ⟨h0, hmem, hdec⟩
  have hμ := ConvexAnalysis.dualityMeasure_nonneg (fun i ↦ (hp.1.2.2.1 i).le)
    fun i ↦ (hp.1.2.2.2 i).le
  refine ⟨σ, hσ, d, hd, α, hα.1.1, hα.1.2.1,
    hα.1.2.2.trans (mul_le_mul_of_nonneg_right ?_ hμ), rfl⟩
  have := mul_le_mul_of_nonneg_right hle (sub_nonneg.2 hσ1)
  linarith

/-- **The step minimizing `μ(α)` is admissible**: a step of `ConvexAnalysis.IsQPLongStepMin`
from `p ∈ N₋∞(γ)` has `μ(α) ≤ μ(ᾱ)`, so it is a step of `ConvexAnalysis.IsQPLongStep`. -/
theorem IsQPLongStepMin.isQPLongStep (hG : G.PosSemidef) {γ σmin σmax : ℝ} {p q : QPTriple m n}
    (h : IsQPLongStepMin G A b c γ σmin σmax p q) (hp : p ∈ qpWideNbhd G A b c γ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hσmin : 0 ≤ σmin) (hσmax : σmax ≤ 1) :
    IsQPLongStep G A b c γ σmin σmax p q := by
  obtain ⟨σ, hσ, d, hd, α, hα, hmin, rfl⟩ := h
  obtain ⟨h0, hmem, hdec⟩ := hd.qpLongStepBound_mem hG hp hγ hγ1 (hσmin.trans hσ.1)
    (hσ.2.trans hσmax)
  exact ⟨σ, hσ, d, hd, α, hα.1, hα.2, (hmin ⟨h0, hmem⟩).trans hdec, rfl⟩

/-- **The method runs forever**: from every `p₀ ∈ N₋∞(γ)` there is an infinite run of
`ConvexAnalysis.IsQPLongStepMax`, for positive semidefinite `G`, `γ > 0` and
`0 < σmin ≤ σmax ≤ 1`. -/
theorem exists_seq_isQPLongStepMax (hG : G.PosSemidef) {γ σmin σmax : ℝ} {p₀ : QPTriple m n}
    (hp : p₀ ∈ qpWideNbhd G A b c γ) (hγ : 0 < γ) (hσmin : 0 < σmin) (hσ : σmin ≤ σmax)
    (hσmax : σmax ≤ 1) :
    ∃ p : ℕ → QPTriple m n, p 0 = p₀ ∧
      ∀ k, IsQPLongStepMax G A b c γ σmin σmax (p k) (p (k + 1)) :=
  exists_seq_of_forall_exists (fun _ hq ↦
    let ⟨q', hq'⟩ := exists_isQPLongStepMax hG hq hγ hσmin hσ hσmax
    ⟨q', hq'.mem_qpWideNbhd, hq'⟩) hp

/-- From every `p₀ ∈ N₋∞(γ)` there is an infinite run of `ConvexAnalysis.IsQPLongStepMin`, for
positive semidefinite `G`, `γ > 0` and `0 < σmin ≤ σmax ≤ 1`. -/
theorem exists_seq_isQPLongStepMin (hG : G.PosSemidef) {γ σmin σmax : ℝ} {p₀ : QPTriple m n}
    (hp : p₀ ∈ qpWideNbhd G A b c γ) (hγ : 0 < γ) (hσmin : 0 < σmin) (hσ : σmin ≤ σmax)
    (hσmax : σmax ≤ 1) :
    ∃ p : ℕ → QPTriple m n, p 0 = p₀ ∧
      ∀ k, IsQPLongStepMin G A b c γ σmin σmax (p k) (p (k + 1)) :=
  exists_seq_of_forall_exists (fun _ hq ↦
    let ⟨q', hq'⟩ := exists_isQPLongStepMin hG hq hγ hσmin hσ hσmax
    ⟨q', hq'.mem_qpWideNbhd, hq'⟩) hp

/-- **The analogue of [NW, Theorem 14.3][NW] for convex quadratic programs**: a step of the
long-step method reduces the complementarity measure by the factor `1 - δ / m`, with
`δ = 2^(3/2) γ (1 - γ) / (1 + γ) · σmin (1 - σmax)² / 4` independent of `m`
(`ConvexAnalysis.qpLongStepDelta`; `δ > 0` for `γ ∈ (0, 1)` and `0 < σmin ≤ σmax < 1`). The
step relation `ConvexAnalysis.IsQPLongStep` contains the decrease by the factor
`1 - ᾱ (1 - σ) / 2`, and this theorem only compares that factor with `1 - δ / m`; the content of
the analysis is that the rules of the method give such steps:
`ConvexAnalysis.IsQPLongStepMax.isQPLongStep` and `ConvexAnalysis.IsQPLongStepMin.isQPLongStep`,
through `ConvexAnalysis.IsQPDirection.add_smul_mem_qpWideNbhd` (the step `ᾱ` stays in the
neighborhood) and `ConvexAnalysis.IsQPDirection.dualityMeasure_add_smul_le` (it decreases `μ`).
The analysis is the library's adaptation of [NW]'s proof for linear programs: the step bound
gets `σ (1 - σ) / (m + 1)` in place of `σ / n`, and the decrease is half the linear rate. -/
theorem IsQPLongStep.dualityMeasure_le {γ σmin σmax : ℝ} {p q : QPTriple m n}
    (h : IsQPLongStep G A b c γ σmin σmax p q) (hp : p ∈ qpPrimalDualSet G A b c) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hσmin : 0 ≤ σmin) (hσmax : σmax ≤ 1) :
    dualityMeasure q.2.1 q.2.2 ≤
      (1 - qpLongStepDelta γ σmin σmax / Fintype.card m) * dualityMeasure p.2.1 p.2.2 := by
  obtain ⟨σ, hσ, d, hd, α, -, -, hdec, rfl⟩ := h
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [dualityMeasure]
  have hμ := dualityMeasure_nonneg hp.2.2.1 hp.2.2.2
  have hσ0 : 0 ≤ σ := hσmin.trans hσ.1
  have hσ1 : σ ≤ 1 := hσ.2.trans hσmax
  refine hdec.trans (mul_le_mul_of_nonneg_right ?_ hμ)
  have hN : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hc := coeff_nonneg hγ hγ1
  have hs : σmin * (1 - σmax) ^ 2 ≤ σ * (1 - σ) ^ 2 :=
    mul_le_mul hσ.1 (pow_le_pow_left₀ (by linarith) (by linarith [hσ.2]) 2) (sq_nonneg _) hσ0
  have h1 : qpLongStepDelta γ σmin σmax / Fintype.card m ≤
      qpLongStepBound γ σ (Fintype.card m) * (1 - σ) / 2 := by
    unfold qpLongStepDelta qpLongStepBound
    set M : ℝ := (Fintype.card m : ℝ)
    set κ := 2 * √2 * γ * (1 - γ) / (1 + γ)
    have e1 : κ * (σ * (1 - σ)) / (M + 1) * (1 - σ) / 2 =
        κ * (σ * (1 - σ) ^ 2) / (M + 1) / 2 := by ring
    have e2 : κ * (σmin * (1 - σmax) ^ 2) / 4 / M = κ * (σmin * (1 - σmax) ^ 2) / (4 * M) := by
      ring
    rw [e1, e2, div_div]
    calc κ * (σmin * (1 - σmax) ^ 2) / (4 * M) ≤ κ * (σ * (1 - σ) ^ 2) / (4 * M) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc) (by positivity)
      _ ≤ κ * (σ * (1 - σ) ^ 2) / ((M + 1) * 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith

/-- **The analogue of [NW, Theorem 14.3][NW] for the largest step**: a step of
`ConvexAnalysis.IsQPLongStepMax` from `p ∈ N₋∞(γ)`, `γ ∈ (0, 1]`, `0 ≤ σmin`, `σmax ≤ 1`, has
`μ⁺ ≤ (1 - δ / m) μ`. -/
theorem IsQPLongStepMax.dualityMeasure_le (hG : G.PosSemidef) {γ σmin σmax : ℝ}
    {p q : QPTriple m n} (h : IsQPLongStepMax G A b c γ σmin σmax p q)
    (hp : p ∈ qpWideNbhd G A b c γ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hσmin : 0 ≤ σmin)
    (hσmax : σmax ≤ 1) :
    dualityMeasure q.2.1 q.2.2 ≤
      (1 - qpLongStepDelta γ σmin σmax / Fintype.card m) * dualityMeasure p.2.1 p.2.2 :=
  (h.isQPLongStep hG hp hγ hγ1 hσmin hσmax).dualityMeasure_le
    (qpStrictPrimalDualSet_subset hp.1) hγ.le hγ1 hσmin hσmax

section Runs

variable {γ σmin σmax : ℝ} {p : ℕ → QPTriple m n}

/-- **Runs with the largest step are runs of the long-step method**. -/
theorem qpLongStepMax_isQPLongStep (hG : G.PosSemidef) (h0 : p 0 ∈ qpWideNbhd G A b c γ)
    (h : ∀ k, IsQPLongStepMax G A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hσmin : 0 ≤ σmin) (hσmax : σmax ≤ 1) (k : ℕ) :
    IsQPLongStep G A b c γ σmin σmax (p k) (p (k + 1)) := by
  refine (h k).isQPLongStep hG ?_ hγ hγ1 hσmin hσmax
  cases k with
  | zero => exact h0
  | succ k => exact (h k).mem_qpWideNbhd

/-- **Runs minimizing `μ(α)` are runs of the long-step method**. -/
theorem qpLongStepMin_isQPLongStep (hG : G.PosSemidef) (h0 : p 0 ∈ qpWideNbhd G A b c γ)
    (h : ∀ k, IsQPLongStepMin G A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hσmin : 0 ≤ σmin) (hσmax : σmax ≤ 1) (k : ℕ) :
    IsQPLongStep G A b c γ σmin σmax (p k) (p (k + 1)) := by
  refine (h k).isQPLongStep hG ?_ hγ hγ1 hσmin hσmax
  cases k with
  | zero => exact h0
  | succ k => exact (h k).mem_qpWideNbhd

/-- **Linear convergence of the complementarity measure**: the iterates of the long-step method
from `p 0 ∈ N₋∞(γ)` stay in `N₋∞(γ)` and `μ k ≤ (1 - δ / m)ᵏ μ 0`. -/
theorem qpLongStep_dualityMeasure_le_pow (h0 : p 0 ∈ qpWideNbhd G A b c γ)
    (h : ∀ k, IsQPLongStep G A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hσmin : 0 ≤ σmin) (hσ : σmin ≤ σmax) (hσmax : σmax ≤ 1) (k : ℕ) :
    p k ∈ qpWideNbhd G A b c γ ∧ dualityMeasure (p k).2.1 (p k).2.2 ≤
      (1 - qpLongStepDelta γ σmin σmax / Fintype.card m) ^ k *
        dualityMeasure (p 0).2.1 (p 0).2.2 := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    refine ⟨(h k).mem_qpWideNbhd, ?_⟩
    have hr := one_sub_div_card_nonneg (n := m)
      (qpLongStepDelta_le_one hγ hγ1 hσmin (hσ.trans hσmax) (hσmin.trans hσ) hσmax)
    calc _ ≤ (1 - qpLongStepDelta γ σmin σmax / Fintype.card m) *
          dualityMeasure (p k).2.1 (p k).2.2 :=
          (h k).dualityMeasure_le (qpStrictPrimalDualSet_subset ih.1.1) hγ hγ1 hσmin hσmax
      _ ≤ (1 - qpLongStepDelta γ σmin σmax / Fintype.card m) *
          ((1 - qpLongStepDelta γ σmin σmax / Fintype.card m) ^ k *
            dualityMeasure (p 0).2.1 (p 0).2.2) := mul_le_mul_of_nonneg_left ih.2 hr
      _ = _ := by ring

/-- **The analogue of [NW, Theorem 14.4][NW] for convex quadratic programs**: for `ε > 0`, the
long-step method from `p 0 ∈ N₋∞(γ)` with `γ ∈ (0, 1)` and `0 < σmin ≤ σmax < 1` has
`μ k ≤ ε μ 0` for all `k ≥ (m / δ) log (1 / ε)`; so `O (m log (1 / ε))` iterations reduce the
complementarity measure by the factor `ε`. -/
theorem qpLongStep_dualityMeasure_le (h0 : p 0 ∈ qpWideNbhd G A b c γ)
    (h : ∀ k, IsQPLongStep G A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hσmin : 0 < σmin) (hσ : σmin ≤ σmax) (hσmax : σmax < 1) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : Fintype.card m / qpLongStepDelta γ σmin σmax * Real.log (1 / ε) ≤ k) :
    dualityMeasure (p k).2.1 (p k).2.2 ≤ ε * dualityMeasure (p 0).2.1 (p 0).2.2 := by
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [dualityMeasure]
  have hδ := qpLongStepDelta_pos hγ hγ1 hσmin hσmax
  have hN : (0 : ℝ) < Fintype.card m := by positivity
  have hμ0 : 0 ≤ dualityMeasure (p 0).2.1 (p 0).2.2 :=
    dualityMeasure_nonneg (fun i ↦ (h0.1.2.2.1 i).le) fun i ↦ (h0.1.2.2.2 i).le
  have hq1 : qpLongStepDelta γ σmin σmax / Fintype.card m ≤ 1 := by
    have := one_sub_div_card_nonneg (n := m)
      (qpLongStepDelta_le_one hγ.le hγ1.le hσmin.le (hσ.trans hσmax.le)
        (hσmin.le.trans hσ) hσmax.le)
    linarith
  refine (qpLongStep_dualityMeasure_le_pow h0 h hγ.le hγ1.le hσmin.le hσ hσmax.le k).2.trans
    (mul_le_mul_of_nonneg_right (one_sub_pow_le (div_pos hδ hN) hq1 ?_ hε hk) hμ0)
  field_simp

/-- **The analogue of [NW, Theorem 14.4][NW] for the largest step**: the bound `μ k ≤ ε μ 0` for
`k ≥ (m / δ) log (1 / ε)` along every run of `ConvexAnalysis.IsQPLongStepMax`. -/
theorem qpLongStepMax_dualityMeasure_le (hG : G.PosSemidef) (h0 : p 0 ∈ qpWideNbhd G A b c γ)
    (h : ∀ k, IsQPLongStepMax G A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hσmin : 0 < σmin) (hσ : σmin ≤ σmax) (hσmax : σmax < 1) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : Fintype.card m / qpLongStepDelta γ σmin σmax * Real.log (1 / ε) ≤ k) :
    dualityMeasure (p k).2.1 (p k).2.2 ≤ ε * dualityMeasure (p 0).2.1 (p 0).2.2 :=
  qpLongStep_dualityMeasure_le h0
    (qpLongStepMax_isQPLongStep hG h0 h hγ hγ1.le hσmin.le hσmax.le) hγ hγ1 hσmin hσ hσmax hε hk

/-- **The complementarity measure tends to `0`** along every run of the long-step method from
`p 0 ∈ N₋∞(γ)` with `γ ∈ (0, 1)` and `0 < σmin ≤ σmax < 1`. -/
theorem qpLongStep_tendsto_dualityMeasure (h0 : p 0 ∈ qpWideNbhd G A b c γ)
    (h : ∀ k, IsQPLongStep G A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hσmin : 0 < σmin) (hσ : σmin ≤ σmax) (hσmax : σmax < 1) :
    Tendsto (fun k ↦ dualityMeasure (p k).2.1 (p k).2.2) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [dualityMeasure]
  have hδ := qpLongStepDelta_pos hγ hγ1 hσmin hσmax
  have hN : (0 : ℝ) < Fintype.card m := by positivity
  have hr := one_sub_div_card_nonneg (n := m)
    (qpLongStepDelta_le_one hγ.le hγ1.le hσmin.le (hσ.trans hσmax.le)
        (hσmin.le.trans hσ) hσmax.le)
  have hr1 : 1 - qpLongStepDelta γ σmin σmax / Fintype.card m < 1 := by
    have := div_pos hδ hN; linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const
    (dualityMeasure (p 0).2.1 (p 0).2.2)
  rw [zero_mul] at hlim
  have hpow := qpLongStep_dualityMeasure_le_pow h0 h hγ.le hγ1.le hσmin.le hσ hσmax.le
  refine squeeze_zero (fun k ↦ ?_) (fun k ↦ (hpow k).2) hlim
  have := (hpow k).1
  exact dualityMeasure_nonneg (fun i ↦ (this.1.2.2.1 i).le) fun i ↦ (this.1.2.2.2 i).le

/-- **Convergence of the values**: along a run of the long-step method for positive
semidefinite `G`, the gap between the objective and the Wolfe dual objective is
`q (x k) - (bᵀ λ k - ½ x kᵀ G x k) = m μ k ≤ m μ 0 (1 - δ / m)ᵏ`, and this bounds the
suboptimality of `x k` and of `(x k, λ k)` for the Wolfe dual. -/
theorem qpLongStep_value_le (hG : G.PosSemidef) (h0 : p 0 ∈ qpWideNbhd G A b c γ)
    (h : ∀ k, IsQPLongStep G A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hσmin : 0 ≤ σmin) (hσ : σmin ≤ σmax) (hσmax : σmax ≤ 1) (k : ℕ) :
    qpObjective G c (p k).1 - qpWolfeDual G b (p k).1 (p k).2.2 ≤
      Fintype.card m * dualityMeasure (p 0).2.1 (p 0).2.2 *
        (1 - qpLongStepDelta γ σmin σmax / Fintype.card m) ^ k ∧
    (∀ x, b ≤ A *ᵥ x → qpObjective G c (p k).1 ≤ qpObjective G c x +
      Fintype.card m * dualityMeasure (p 0).2.1 (p 0).2.2 *
        (1 - qpLongStepDelta γ σmin σmax / Fintype.card m) ^ k) ∧
    ∀ x lam, G *ᵥ x + c = lam ᵥ* A → 0 ≤ lam → qpWolfeDual G b x lam ≤
      qpWolfeDual G b (p k).1 (p k).2.2 + Fintype.card m * dualityMeasure (p 0).2.1 (p 0).2.2 *
        (1 - qpLongStepDelta γ σmin σmax / Fintype.card m) ^ k := by
  obtain ⟨hk, hμ⟩ := qpLongStep_dualityMeasure_le_pow h0 h hγ hγ1 hσmin hσ hσmax k
  have hF := qpStrictPrimalDualSet_subset hk.1
  have hle : Fintype.card m * dualityMeasure (p k).2.1 (p k).2.2 ≤
      Fintype.card m * dualityMeasure (p 0).2.1 (p 0).2.2 *
        (1 - qpLongStepDelta γ σmin σmax / Fintype.card m) ^ k := by
    rw [mul_assoc, mul_comm (dualityMeasure _ _)]
    exact mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg _)
  obtain ⟨h1, h2⟩ := qp_le_add_card_mul_dualityMeasure hG hF
  refine ⟨?_, fun x hx ↦ (h1 x hx).trans (by linarith),
    fun x lam hd hlam ↦ (h2 x lam hd hlam).trans (by linarith)⟩
  rw [qp_gap_eq_card_mul_dualityMeasure hF.1 hF.2.1]
  exact hle

end Runs

/-! ### Boundedness and limit points -/

/-- Two triples with zero residuals have `(y - y')ᵀ (λ - λ') = (x - x')ᵀ G (x - x')`; for linear
programs the left side is `0`. -/
theorem dotProduct_sub_sub_eq {p p' : QPTriple m n} (hd : qpDualResidual G A c p = 0)
    (hp : qpPrimalResidual A b p = 0) (hd' : qpDualResidual G A c p' = 0)
    (hp' : qpPrimalResidual A b p' = 0) :
    (p.2.1 - p'.2.1) ⬝ᵥ (p.2.2 - p'.2.2) = (p.1 - p'.1) ⬝ᵥ G *ᵥ (p.1 - p'.1) := by
  have e1 : p.2.1 - p'.2.1 = A *ᵥ (p.1 - p'.1) := by
    rw [qpPrimalResidual_eq_zero_iff.1 hp, qpPrimalResidual_eq_zero_iff.1 hp', mulVec_sub]
    abel
  have e2 : G *ᵥ (p.1 - p'.1) = (p.2.2 - p'.2.2) ᵥ* A := by
    rw [mulVec_sub, sub_vecMul, ← qpDualResidual_eq_zero_iff.1 hd,
      ← qpDualResidual_eq_zero_iff.1 hd']
    abel
  rw [e1, e2]
  exact (dotProduct_comm _ _).trans ((dotProduct_mulVec _ _ _).trans (dotProduct_comm _ _))

/-- **Feasible points are bounded by the gap**: for positive semidefinite `G` and feasible triples
`p = (x, y, λ)` and `q = (x̂, ŷ, λ̂)`, `λ̂ᵢ yᵢ + ŷᵢ λᵢ ≤ yᵀ λ + ŷᵀ λ̂` for all `i` (from
`(y - ŷ)ᵀ (λ - λ̂) = (x - x̂)ᵀ G (x - x̂) ≥ 0`). For `q ∈ F°` this bounds `y` and `λ` by the gap
`yᵀ λ = m μ`. -/
theorem mul_add_mul_le_of_mem_qpPrimalDualSet (hG : G.PosSemidef) {p q : QPTriple m n}
    (hp : p ∈ qpPrimalDualSet G A b c) (hq : q ∈ qpPrimalDualSet G A b c) (i : m) :
    q.2.2 i * p.2.1 i + q.2.1 i * p.2.2 i ≤ p.2.1 ⬝ᵥ p.2.2 + q.2.1 ⬝ᵥ q.2.2 := by
  have h0 := dotProduct_sub_sub_eq hp.1 hp.2.1 hq.1 hq.2.1
  have h1 := Matrix.PosSemidef.dotProduct_mulVec_self_nonneg hG (p.1 - q.1)
  rw [← h0] at h1
  simp only [sub_dotProduct, dotProduct_sub] at h1
  have e : ∑ j, (q.2.2 j * p.2.1 j + q.2.1 j * p.2.2 j) = p.2.1 ⬝ᵥ q.2.2 + q.2.1 ⬝ᵥ p.2.2 := by
    rw [Finset.sum_add_distrib]
    have e1 : ∑ j, q.2.2 j * p.2.1 j = p.2.1 ⬝ᵥ q.2.2 :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have e2 : ∑ j, q.2.1 j * p.2.2 j = q.2.1 ⬝ᵥ p.2.2 := rfl
    rw [e1, e2]
  have := Finset.single_le_sum (f := fun j ↦ q.2.2 j * p.2.1 j + q.2.1 j * p.2.2 j)
    (fun j _ ↦ add_nonneg (mul_nonneg (hq.2.2.2 j) (hp.2.2.1 j))
      (mul_nonneg (hq.2.2.1 j) (hp.2.2.2 j))) (Finset.mem_univ i)
  linarith

section Runs

variable {γ σmin σmax : ℝ} {p : ℕ → QPTriple m n}

/-- **The slacks and multipliers are bounded**: along a run of the long-step method for positive
semidefinite `G` from `p 0 ∈ N₋∞(γ)` with `γ ∈ [0, 1]` and `0 ≤ σmin ≤ σmax ≤ 1`, `μ k ≤ μ 0`,
so `(y k, λ k)` lies in the box `0 ≤ y ≤ 2 y₀ᵀ λ₀ / λ₀`, `0 ≤ λ ≤ 2 y₀ᵀ λ₀ / y₀`
(coordinatewise), by `ConvexAnalysis.mul_add_mul_le_of_mem_qpPrimalDualSet` with `q = p 0`. The
primal iterates `x k` are bounded if `ker G ∩ ker A = 0`, but need not be otherwise: the
directions are determined only up to `ker G ∩ ker A`. -/
theorem qpLongStep_mem_Icc (hG : G.PosSemidef) (h0 : p 0 ∈ qpWideNbhd G A b c γ)
    (h : ∀ k, IsQPLongStep G A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hσmin : 0 ≤ σmin) (hσ : σmin ≤ σmax) (hσmax : σmax ≤ 1) (k : ℕ) :
    ((p k).2.1, (p k).2.2) ∈ Icc (0 : (m → ℝ) × (m → ℝ))
      (fun i ↦ 2 * ((p 0).2.1 ⬝ᵥ (p 0).2.2) / (p 0).2.2 i,
        fun i ↦ 2 * ((p 0).2.1 ⬝ᵥ (p 0).2.2) / (p 0).2.1 i) := by
  obtain ⟨hk, hμ⟩ := qpLongStep_dualityMeasure_le_pow h0 h hγ hγ1 hσmin hσ hσmax k
  have hF := qpStrictPrimalDualSet_subset hk.1
  have hF0 := qpStrictPrimalDualSet_subset h0.1
  have hδ := qpLongStepDelta_nonneg (σmax := σmax) hγ hγ1 hσmin
  have hr := one_sub_div_card_nonneg (n := m)
    (qpLongStepDelta_le_one hγ hγ1 hσmin (hσ.trans hσmax) (hσmin.trans hσ) hσmax)
  have hr1 : 1 - qpLongStepDelta γ σmin σmax / Fintype.card m ≤ 1 := by
    have : 0 ≤ qpLongStepDelta γ σmin σmax / Fintype.card m := div_nonneg hδ (Nat.cast_nonneg _)
    linarith
  have hμ0 := dualityMeasure_nonneg hF0.2.2.1 hF0.2.2.2
  have hgap : (p k).2.1 ⬝ᵥ (p k).2.2 ≤ (p 0).2.1 ⬝ᵥ (p 0).2.2 := by
    rw [← card_mul_dualityMeasure, ← card_mul_dualityMeasure]
    refine mul_le_mul_of_nonneg_left (hμ.trans ?_) (Nat.cast_nonneg _)
    exact mul_le_of_le_one_left hμ0 (pow_le_one₀ hr hr1)
  have hb := fun i ↦ mul_add_mul_le_of_mem_qpPrimalDualSet hG hF hF0 i
  refine ⟨⟨hF.2.2.1, hF.2.2.2⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [le_div_iff₀ (h0.1.2.2.2 i)]
    have := mul_nonneg (h0.1.2.2.1 i).le (hF.2.2.2 i)
    nlinarith [hb i]
  · rw [le_div_iff₀ (h0.1.2.2.1 i)]
    have := mul_nonneg (h0.1.2.2.2 i).le (hF.2.2.1 i)
    nlinarith [hb i]

/-- **Cluster points exist** in `(y, λ)`: every run of the long-step method for positive
semidefinite `G` from `p 0 ∈ N₋∞(γ)` with `γ ∈ [0, 1]` and `0 ≤ σmin ≤ σmax ≤ 1` has a cluster
point of `(y k, λ k)`. -/
theorem qpLongStep_exists_mapClusterPt (hG : G.PosSemidef) (h0 : p 0 ∈ qpWideNbhd G A b c γ)
    (h : ∀ k, IsQPLongStep G A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hσmin : 0 ≤ σmin) (hσ : σmin ≤ σmax) (hσmax : σmax ≤ 1) :
    ∃ z : (m → ℝ) × (m → ℝ), MapClusterPt z atTop fun k ↦ ((p k).2.1, (p k).2.2) := by
  obtain ⟨z, -, ψ, hψ, hlim⟩ :=
    isCompact_Icc.tendsto_subseq (qpLongStep_mem_Icc hG h0 h hγ hγ1 hσmin hσ hσmax)
  exact ⟨z, MapClusterPt.of_comp hψ.tendsto_atTop hlim.mapClusterPt⟩

/-- **Limit points are solutions**: for positive semidefinite `G` and every cluster point
`(y⋆, λ⋆)` of `(y k, λ k)` along a run of the long-step method from `p 0 ∈ N₋∞(γ)`
(`γ ∈ (0, 1)`, `0 < σmin ≤ σmax < 1`), there is `x⋆` with `(x⋆, y⋆, λ⋆)` feasible such that
`x⋆` solves the quadratic program and `(x⋆, λ⋆)` the Wolfe dual. Cluster points exist by
`ConvexAnalysis.qpLongStep_exists_mapClusterPt`; `x⋆` is unique up to `ker G ∩ ker A`. -/
theorem qpLongStep_isMinOn_of_mapClusterPt_snd (hG : G.PosSemidef)
    (h0 : p 0 ∈ qpWideNbhd G A b c γ)
    (h : ∀ k, IsQPLongStep G A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hσmin : 0 < σmin) (hσ : σmin ≤ σmax) (hσmax : σmax < 1) {y' l' : m → ℝ}
    (hz : MapClusterPt (y', l') atTop fun k ↦ ((p k).2.1, (p k).2.2)) :
    ∃ x', (x', y', l') ∈ qpPrimalDualSet G A b c ∧
      IsMinOn (qpObjective G c) {x | b ≤ A *ᵥ x} x' ∧
      IsMaxOn (fun z : (n → ℝ) × (m → ℝ) ↦ qpWolfeDual G b z.1 z.2)
        {z | G *ᵥ z.1 + c = z.2 ᵥ* A ∧ 0 ≤ z.2} (x', l') := by
  obtain ⟨ψ, hψ, hlim⟩ := hz.tendsto_subseq
  have hk : ∀ k, p k ∈ qpPrimalDualSet G A b c := fun k ↦ qpStrictPrimalDualSet_subset
    (qpLongStep_dualityMeasure_le_pow h0 h hγ.le hγ1.le hσmin.le hσ hσmax.le k).1.1
  obtain ⟨x', hF⟩ := isClosed_setOf_exists_mem_qpPrimalDualSet.mem_of_tendsto hlim
    (Eventually.of_forall fun k ↦ ⟨(p (ψ k)).1, hk _⟩)
  have hcont : Continuous fun z : (m → ℝ) × (m → ℝ) ↦ dualityMeasure z.1 z.2 := by
    unfold dualityMeasure dotProduct
    fun_prop
  have hμ : dualityMeasure y' l' = 0 := tendsto_nhds_unique ((hcont.tendsto _).comp hlim)
    ((qpLongStep_tendsto_dualityMeasure h0 h hγ hγ1 hσmin hσ hσmax).comp hψ.tendsto_atTop)
  exact ⟨x', hF, qp_isMinOn_and_isMaxOn_of_dualityMeasure_eq_zero hG hF hμ⟩

/-- **Cluster points of the triples exist if `ker G ∩ ker A = 0`**: then `x ↦ (A x, G x)` is
injective, so `x k` is a continuous function of `(A x k, G x k) = (y k + b, Aᵀ λ k - c)`, and
every run of the long-step method for positive semidefinite `G` from `p 0 ∈ N₋∞(γ)`
(`γ ∈ [0, 1]`, `0 ≤ σmin ≤ σmax ≤ 1`) has a cluster point. Otherwise `x k` can drift along
`ker G ∩ ker A`. -/
theorem qpLongStep_exists_mapClusterPt_of_ker (hG : G.PosSemidef)
    (hK : ∀ v, G *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) (h0 : p 0 ∈ qpWideNbhd G A b c γ)
    (h : ∀ k, IsQPLongStep G A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hσmin : 0 ≤ σmin) (hσ : σmin ≤ σmax) (hσmax : σmax ≤ 1) :
    ∃ p', MapClusterPt p' atTop p := by
  obtain ⟨z, -, ψ, hψ, hlim⟩ :=
    isCompact_Icc.tendsto_subseq (qpLongStep_mem_Icc hG h0 h hγ hγ1 hσmin hσ hσmax)
  set L : (n → ℝ) →ₗ[ℝ] (m → ℝ) × (n → ℝ) := A.mulVecLin.prod G.mulVecLin
  have hLx : ∀ x, L x = (A *ᵥ x, G *ᵥ x) := fun x ↦ rfl
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    rw [hLx, Prod.mk_eq_zero] at hv
    exact hK v hv.2 hv.1
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective hL
  have hgc : Continuous g := g.continuous_of_finiteDimensional
  let Φ : (m → ℝ) × (m → ℝ) → QPTriple m n := fun z ↦ (g (z.1 + b, z.2 ᵥ* A - c), z.1, z.2)
  have hΦ : Continuous Φ := by
    refine (hgc.comp ?_).prodMk (continuous_fst.prodMk continuous_snd)
    fun_prop
  have hp : ∀ k, Φ ((p k).2.1, (p k).2.2) = p k := fun k ↦ by
    have hk := (qpLongStep_dualityMeasure_le_pow h0 h hγ hγ1 hσmin hσ hσmax k).1.1
    have e : g ((p k).2.1 + b, (p k).2.2 ᵥ* A - c) = (p k).1 := by
      have : ((p k).2.1 + b, (p k).2.2 ᵥ* A - c) = L (p k).1 := by
        rw [hLx, qpPrimalResidual_eq_zero_iff.1 hk.2.1, ← qpDualResidual_eq_zero_iff.1 hk.1]
        simp
      rw [this]
      exact LinearMap.congr_fun hg _
    exact Prod.ext e rfl
  refine ⟨Φ z, MapClusterPt.of_comp hψ.tendsto_atTop (Tendsto.mapClusterPt ?_)⟩
  have := (hΦ.tendsto z).comp hlim
  simpa only [Function.comp_def, hp] using this

/-- **Limit points are solutions**: for positive semidefinite `G`, every cluster point
`(x⋆, y⋆, λ⋆)` of a run of the long-step method from `p 0 ∈ N₋∞(γ)` (`γ ∈ (0, 1)`,
`0 < σmin ≤ σmax < 1`) is feasible, `x⋆` solves the quadratic program and `(x⋆, λ⋆)` the Wolfe
dual. Such cluster points exist if `ker G ∩ ker A = 0`
(`ConvexAnalysis.qpLongStep_exists_mapClusterPt_of_ker`); in general, use the cluster points of
`(y k, λ k)` (`ConvexAnalysis.qpLongStep_isMinOn_of_mapClusterPt_snd`). -/
theorem qpLongStep_isMinOn_of_mapClusterPt (hG : G.PosSemidef)
    (h0 : p 0 ∈ qpWideNbhd G A b c γ)
    (h : ∀ k, IsQPLongStep G A b c γ σmin σmax (p k) (p (k + 1))) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hσmin : 0 < σmin) (hσ : σmin ≤ σmax) (hσmax : σmax < 1) {p' : QPTriple m n}
    (hp' : MapClusterPt p' atTop p) :
    p' ∈ qpPrimalDualSet G A b c ∧ IsMinOn (qpObjective G c) {x | b ≤ A *ᵥ x} p'.1 ∧
      IsMaxOn (fun z : (n → ℝ) × (m → ℝ) ↦ qpWolfeDual G b z.1 z.2)
        {z | G *ᵥ z.1 + c = z.2 ᵥ* A ∧ 0 ≤ z.2} (p'.1, p'.2.2) := by
  obtain ⟨ψ, hψ, hlim⟩ := hp'.tendsto_subseq
  have hmem : p' ∈ qpPrimalDualSet G A b c :=
    isClosed_qpPrimalDualSet.mem_of_tendsto hlim (Eventually.of_forall fun k ↦
      qpStrictPrimalDualSet_subset (qpLongStep_dualityMeasure_le_pow h0 h hγ.le hγ1.le
        hσmin.le hσ hσmax.le (ψ k)).1.1)
  have hcont : Continuous fun q : QPTriple m n ↦ dualityMeasure q.2.1 q.2.2 := by
    unfold dualityMeasure dotProduct
    fun_prop
  have h1 := (hcont.tendsto p').comp hlim
  have h2 := (qpLongStep_tendsto_dualityMeasure h0 h hγ hγ1 hσmin hσ hσmax).comp
    hψ.tendsto_atTop
  have hμ : dualityMeasure p'.2.1 p'.2.2 = 0 := tendsto_nhds_unique h1 h2
  exact ⟨hmem, qp_isMinOn_and_isMaxOn_of_dualityMeasure_eq_zero hG hmem hμ⟩

end Runs

/-! ### The largest step in the neighborhood alone does not decrease `μ` -/

/-- **The rule (14.20), transferred literally, can increase `μ` for quadratic programs**: for
`min ½ ‖x‖²` s.t. `x ≥ 0` on `ℝ²` (`G = A = 1`, `b = c = 0`), the triple
`p = ((1/2, 2), (1/2, 2), (1/2, 2)) ∈ N₋∞(1/10)` with `μ = 17/8` and `σ = 3/4`, the direction of
the feasible methods is `d = (v, v, v)` with `v = (43/32, -77/128)`, the full step `α = 1` is the
largest `α ∈ [0, 1]` with `p + α d ∈ N₋∞(1/10)`, and `μ(p + d) = 87737/32768 > μ`. The step
relations of the library add a sufficient-decrease condition (`ConvexAnalysis.IsQPLongStep`). -/
theorem exists_qpWideNbhd_dualityMeasure_lt :
    ∃ p d : QPTriple (Fin 2) (Fin 2),
      p ∈ qpWideNbhd (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0 (1 / 10) ∧
      IsQPDirection (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0 (3 / 4) p d ∧
      IsGreatest {α ∈ Icc (0 : ℝ) 1 |
        p + α • d ∈ qpWideNbhd (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0 (1 / 10)} 1 ∧
      dualityMeasure p.2.1 p.2.2 = 17 / 8 ∧
      dualityMeasure (p + d).2.1 (p + d).2.2 = 87737 / 32768 := by
  set v₀ : Fin 2 → ℝ := ![1 / 2, 2]
  set v : Fin 2 → ℝ := ![43 / 32, -77 / 128]
  have hμ : dualityMeasure v₀ v₀ = 17 / 8 := by
    simp [v₀, dualityMeasure, dotProduct, Fin.sum_univ_two]; norm_num
  have hres : ∀ w : Fin 2 → ℝ, qpDualResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 (w, w, w) = 0 ∧
      qpPrimalResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (w, w, w) = 0 := fun w ↦ by
    simp [qpDualResidual, qpPrimalResidual]
  have hd : IsQPDirection (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0 (3 / 4) (v₀, v₀, v₀) (v, v, v) := by
    refine ⟨by simp, by simp, fun i ↦ ?_⟩
    simp only [hμ]
    fin_cases i <;> simp [v₀, v] <;> norm_num
  have hadd : ((v₀, v₀, v₀) : QPTriple (Fin 2) (Fin 2)) + (1 : ℝ) • (v, v, v) =
      (v₀ + v, v₀ + v, v₀ + v) := by simp
  have hμ1 : dualityMeasure (v₀ + v) (v₀ + v) = 87737 / 32768 := by
    simp [v₀, v, dualityMeasure, dotProduct, Fin.sum_univ_two]; norm_num
  have hmem : ((v₀ + v, v₀ + v, v₀ + v) : QPTriple (Fin 2) (Fin 2)) ∈
      qpWideNbhd (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0 (1 / 10) := by
    refine ⟨⟨(hres _).1, (hres _).2, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · fin_cases i <;> simp [v₀, v] <;> norm_num
    · fin_cases i <;> simp [v₀, v] <;> norm_num
    · simp only [hμ1]
      fin_cases i <;> simp [v₀, v] <;> norm_num
  refine ⟨(v₀, v₀, v₀), (v, v, v), ⟨⟨(hres _).1, (hres _).2, fun i ↦ ?_, fun i ↦ ?_⟩,
    fun i ↦ ?_⟩, hd, ⟨⟨⟨zero_le_one, le_rfl⟩, by rw [hadd]; exact hmem⟩, fun α hα ↦ hα.1.2⟩,
    hμ, ?_⟩
  · fin_cases i <;> simp [v₀]
  · fin_cases i <;> simp [v₀]
  · simp only [hμ]
    fin_cases i <;> simp [v₀] <;> norm_num
  · exact hμ1

/-! ### The fraction-to-the-boundary rule -/

/-- The step lengths allowed by the **fraction-to-the-boundary rule** [NW, (16.66)][NW] for a
positive vector `y` and a direction `Δy`: the `α ∈ (0, 1]` with `y + α Δy ≥ (1 - τ) y`. NW take
the largest element, separately for the slacks (`α_τ^pri`) and the multipliers (`α_τ^dual`). -/
def fractionToBoundarySet (τ : ℝ) (y dy : m → ℝ) : Set ℝ :=
  {α ∈ Ioc (0 : ℝ) 1 | ∀ i, (1 - τ) * y i ≤ y i + α * dy i}

/-- **The fraction-to-the-boundary step exists** [NW, (16.66)][NW]: for `τ > 0` and `y > 0`, the
set of allowed step lengths has a largest element (which is positive, being in `(0, 1]`). -/
theorem exists_isGreatest_fractionToBoundarySet {τ : ℝ} (hτ : 0 < τ) {y : m → ℝ}
    (hy : ∀ i, 0 < y i) (dy : m → ℝ) : ∃ α, IsGreatest (fractionToBoundarySet τ y dy) α := by
  set S := {α ∈ Icc (0 : ℝ) 1 | ∀ i, (1 - τ) * y i ≤ y i + α * dy i}
  have hcl : IsClosed {α : ℝ | ∀ i, (1 - τ) * y i ≤ y i + α * dy i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (by fun_prop)
  have hS : IsCompact S := isCompact_Icc.inter_right hcl
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Ioo 0 1 ∧ ∀ i, (1 - τ) * y i < y i + α * dy i := by
    refine Filter.Eventually.and (Ioo_mem_nhdsGT one_pos) (Filter.eventually_all.2 fun i ↦ ?_)
    have hc : Continuous fun α : ℝ ↦ y i + α * dy i := by fun_prop
    refine nhdsWithin_le_nhds ((hc.tendsto 0).eventually (lt_mem_nhds ?_))
    simp only [zero_mul, add_zero]
    nlinarith [hy i]
  obtain ⟨α₀, ⟨h0, h1⟩, hα₀⟩ := hev.exists
  obtain ⟨α, hαS, hα⟩ := hS.exists_isGreatest ⟨α₀, ⟨h0.le, h1.le⟩, fun i ↦ (hα₀ i).le⟩
  have hpos : 0 < α := h0.trans_le (hα ⟨⟨h0.le, h1.le⟩, fun i ↦ (hα₀ i).le⟩)
  exact ⟨α, ⟨⟨hpos, hαS.1.2⟩, hαS.2⟩, fun α' hα' ↦ hα ⟨⟨hα'.1.1.le, hα'.1.2⟩, hα'.2⟩⟩

omit [Fintype m] in
/-- The allowed step lengths form an interval `(0, α_τ]`: for `τ ≥ 0`, every `α' ∈ (0, α]` is
allowed if `α` is; so the minimum of the primal and the dual step lengths is allowed for both. -/
theorem mem_fractionToBoundarySet_of_le {τ : ℝ} (hτ : 0 ≤ τ) {y dy : m → ℝ}
    (hy : ∀ i, 0 ≤ y i) {α α' : ℝ} (hα : α ∈ fractionToBoundarySet τ y dy) (hα' : 0 < α')
    (hle : α' ≤ α) : α' ∈ fractionToBoundarySet τ y dy := by
  refine ⟨⟨hα', hle.trans hα.1.2⟩, fun i ↦ ?_⟩
  have h := hα.2 i
  have ht := mul_nonneg hτ (hy i)
  rcases le_or_gt 0 (dy i) with h0 | h0
  · nlinarith [mul_nonneg hα'.le h0]
  · nlinarith [mul_le_mul_of_nonpos_right hle h0.le]

omit [Fintype m] in
/-- **A lower bound for the fraction-to-the-boundary step**: every `α₀ ∈ (0, 1]` with
`α₀ (-Δyᵢ) ≤ τ yᵢ` for all `i` is allowed. -/
theorem mem_fractionToBoundarySet {τ : ℝ} {y dy : m → ℝ} {α₀ : ℝ} (h0 : 0 < α₀) (h1 : α₀ ≤ 1)
    (h : ∀ i, α₀ * -dy i ≤ τ * y i) : α₀ ∈ fractionToBoundarySet τ y dy :=
  ⟨⟨h0, h1⟩, fun i ↦ by linarith [h i]⟩

omit [Fintype m] in
/-- The full step `1` is allowed by the fraction-to-the-boundary rule if `Δy ≥ 0`, for `τ ≥ 0`
and `y ≥ 0`. -/
theorem one_mem_fractionToBoundarySet {τ : ℝ} {y dy : m → ℝ} (hτ : 0 ≤ τ) (hy : 0 ≤ y)
    (hdy : 0 ≤ dy) : 1 ∈ fractionToBoundarySet τ y dy :=
  mem_fractionToBoundarySet one_pos le_rfl fun i ↦ by
    have h1 : 0 ≤ y i := hy i
    have h2 : 0 ≤ dy i := hdy i
    nlinarith [mul_nonneg hτ h1]

omit [Fintype m] in
/-- **The fraction-to-the-boundary rule keeps the iterates positive** [NW, (16.66)][NW]: for
`τ < 1`, `y > 0` and an allowed `α`, `y + α Δy ≥ (1 - τ) y > 0`. -/
theorem pos_of_mem_fractionToBoundarySet {τ : ℝ} (hτ : τ < 1) {y dy : m → ℝ}
    (hy : ∀ i, 0 < y i) {α : ℝ} (hα : α ∈ fractionToBoundarySet τ y dy) (i : m) :
    0 < y i + α * dy i :=
  (mul_pos (sub_pos.2 hτ) (hy i)).trans_le (hα.2 i)

omit [Fintype m] [Fintype n] in
/-- **The step (16.64) with the fraction-to-the-boundary rule** [NW, (16.64), (16.66)][NW]: for
`τ ∈ [0, 1)`, `y, λ > 0` and allowed `αp` for `(y, Δy)` and `αd` for `(λ, Δλ)`, the new slacks
and multipliers are positive, also with the common step length `min αp αd`. -/
theorem qpStep_pos_of_mem_fractionToBoundarySet {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ < 1)
    {p d : QPTriple m n} (hy : ∀ i, 0 < p.2.1 i) (hl : ∀ i, 0 < p.2.2 i) {αp αd : ℝ}
    (hαp : αp ∈ fractionToBoundarySet τ p.2.1 d.2.1)
    (hαd : αd ∈ fractionToBoundarySet τ p.2.2 d.2.2) :
    ((∀ i, 0 < (qpStep p d αp αd).2.1 i) ∧ ∀ i, 0 < (qpStep p d αp αd).2.2 i) ∧
      (∀ i, 0 < (p + min αp αd • d).2.1 i) ∧ ∀ i, 0 < (p + min αp αd • d).2.2 i := by
  have hm := lt_min hαp.1.1 hαd.1.1
  have h1 := mem_fractionToBoundarySet_of_le hτ (fun i ↦ (hy i).le) hαp hm (min_le_left _ _)
  have h2 := mem_fractionToBoundarySet_of_le hτ (fun i ↦ (hl i).le) hαd hm (min_le_right _ _)
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa [qpStep] using pos_of_mem_fractionToBoundarySet hτ1 hy hαp i
  · simpa [qpStep] using pos_of_mem_fractionToBoundarySet hτ1 hl hαd i
  · simpa using pos_of_mem_fractionToBoundarySet hτ1 hy h1 i
  · simpa using pos_of_mem_fractionToBoundarySet hτ1 hl h2 i

/-! ### The central path -/

variable (G A b c) in
/-- `p` is the point of the **central path** of the quadratic program with parameter `τ`: `p` is
strictly feasible and `yᵢ λᵢ = τ` for all `i`, the solution of the perturbed KKT system (16.57)
of [NW] with `σ μ = τ`. -/
def IsQPCentralPathPoint (τ : ℝ) (p : QPTriple m n) : Prop :=
  p ∈ qpStrictPrimalDualSet G A b c ∧ ∀ i, p.2.1 i * p.2.2 i = τ

variable (G A b c) in
/-- The **logarithmic barrier function** `q x - τ ∑ log (A x - b)ᵢ` of the quadratic program,
defined (with junk values of `Real.log`) for all `x`; it is meant on `{x | A x > b}`. -/
noncomputable def qpBarrier (τ : ℝ) (x : n → ℝ) : ℝ :=
  qpObjective G c x - τ * ∑ i, Real.log ((A *ᵥ x - b) i)

namespace IsQPCentralPathPoint

variable {τ : ℝ} {p p' : QPTriple m n}

/-- The complementarity measure of the central path point with parameter `τ` is `τ`. -/
theorem dualityMeasure_eq [Nonempty m] (h : IsQPCentralPathPoint G A b c τ p) :
    dualityMeasure p.2.1 p.2.2 = τ :=
  dualityMeasure_eq_of_forall_mul_eq h.2

/-- The central path lies in every wide neighborhood `N₋∞(γ)` with `γ ≤ 1`. -/
theorem mem_qpWideNbhd {γ : ℝ} (h : IsQPCentralPathPoint G A b c τ p) (hγ : γ ≤ 1) :
    p ∈ qpWideNbhd G A b c γ := by
  refine ⟨h.1, fun i ↦ ?_⟩
  have : Nonempty m := ⟨i⟩
  rw [h.dualityMeasure_eq, h.2]
  have : 0 < τ := h.2 i ▸ mul_pos (h.1.2.2.1 i) (h.1.2.2.2 i)
  nlinarith

/-- **Uniqueness of the central path in `(y, λ)`, `G x` and `A x`**: for positive semidefinite
`G`, two points of the central path with the same parameter have the same slacks and
multipliers, and their `x` differ by an element of `ker G ∩ ker A`. -/
theorem snd_eq_and_mulVec_eq (hG : G.PosSemidef) (h : IsQPCentralPathPoint G A b c τ p)
    (h' : IsQPCentralPathPoint G A b c τ p') :
    p.2 = p'.2 ∧ G *ᵥ p.1 = G *ᵥ p'.1 ∧ A *ᵥ p.1 = A *ᵥ p'.1 := by
  have huv := dotProduct_sub_sub_eq h.1.1 h.1.2.1 h'.1.1 h'.1.2.1
  obtain ⟨h1, h2⟩ := eq_zero_of_mul_add_mul_eq_zero h.1.2.2.1 h'.1.2.2.2
    (huv ▸ Matrix.PosSemidef.dotProduct_mulVec_self_nonneg hG _) fun i ↦ by
      simp only [Pi.sub_apply]
      linear_combination h.2 i - h'.2 i
  have hy := sub_eq_zero.1 h1
  have hl := sub_eq_zero.1 h2
  refine ⟨Prod.ext hy hl, ?_, ?_⟩
  · have e1 := qpDualResidual_eq_zero_iff.1 h.1.1
    have e2 := qpDualResidual_eq_zero_iff.1 h'.1.1
    rw [hl] at e1
    exact add_right_cancel (e1.trans e2.symm)
  · have e1 := qpPrimalResidual_eq_zero_iff.1 h.1.2.1
    have e2 := qpPrimalResidual_eq_zero_iff.1 h'.1.2.1
    rw [hy] at e1
    exact sub_left_injective (e1.symm.trans e2)

/-- **Uniqueness of the central path** if `ker G ∩ ker A = 0` (for positive semidefinite `G`). -/
theorem eq (hG : G.PosSemidef) (hK : ∀ v, G *ᵥ v = 0 → A *ᵥ v = 0 → v = 0)
    (h : IsQPCentralPathPoint G A b c τ p) (h' : IsQPCentralPathPoint G A b c τ p') :
    p = p' := by
  obtain ⟨h1, h2, h3⟩ := h.snd_eq_and_mulVec_eq hG h'
  refine Prod.ext (sub_eq_zero.1 (hK _ ?_ ?_)) h1
  · rw [mulVec_sub, h2, sub_self]
  · rw [mulVec_sub, h3, sub_self]

/-- **Central path points minimize the barrier**: for positive semidefinite `G`, the `x` of the
central path point with parameter `τ` minimizes `q x - τ ∑ log (A x - b)ᵢ` on `{x | A x > b}`. -/
theorem isMinOn_qpBarrier (hG : G.PosSemidef) (h : IsQPCentralPathPoint G A b c τ p) :
    IsMinOn (qpBarrier G A b c τ) {x | ∀ i, b i < (A *ᵥ x) i} p.1 := by
  intro x' hx'
  simp only [mem_ofPred_eq] at hx'
  obtain ⟨⟨hc, hb, hy, hl⟩, hτ⟩ := h
  have hd := qpDualResidual_eq_zero_iff.1 hc
  have hyb := qpPrimalResidual_eq_zero_iff.1 hb
  have g1 := qpObjective_sub_qpWolfeDual (b := b) hG.1.isSymm (x' := x') hd
  have g2 := qpObjective_sub_qpWolfeDual (b := b) hG.1.isSymm (x' := p.1) hd
  rw [sub_self, zero_dotProduct, zero_div, zero_add, ← hyb] at g2
  have hq := Matrix.PosSemidef.dotProduct_mulVec_self_nonneg hG (x' - p.1)
  set t := A *ᵥ x' - b
  have ht : ∀ i, 0 < t i := fun i ↦ by simp [t, hx' i]
  have hterm : ∀ i, τ * Real.log (t i) - τ * Real.log (p.2.1 i) ≤
      p.2.2 i * t i - p.2.2 i * p.2.1 i := fun i ↦ by
    have := mul_mul_log_sub_log_le (hy i) (hl i) (ht i)
    rw [← hτ i, ← mul_sub]
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  change qpObjective G c p.1 - τ * ∑ i, Real.log ((A *ᵥ p.1 - b) i) ≤
    qpObjective G c x' - τ * ∑ i, Real.log (t i)
  rw [← hyb]
  have e1 : ∑ i, p.2.2 i * t i = p.2.2 ⬝ᵥ t := rfl
  have e2 : ∑ i, p.2.2 i * p.2.1 i = p.2.2 ⬝ᵥ p.2.1 := rfl
  linarith

end IsQPCentralPathPoint

/-- **[NW, Exercise 14.5][NW] for quadratic programs**: `N₋∞(1)` is the central path, the point
with parameter `μ`. -/
theorem mem_qpWideNbhd_one_iff {p : QPTriple m n} :
    p ∈ qpWideNbhd G A b c 1 ↔
      IsQPCentralPathPoint G A b c (dualityMeasure p.2.1 p.2.2) p :=
  ⟨fun hp ↦ ⟨hp.1, mul_eq_dualityMeasure_of_forall_le fun j ↦ by simpa using hp.2 j⟩,
    fun hp ↦ hp.mem_qpWideNbhd le_rfl⟩

/-! ### Existence of the central path -/

/-- The **primal–dual potential** `Ψ(y, λ) = ∑ (yᵢ λᵢ - τ log (yᵢ λᵢ))`. Its minimizer over the
pairs `(y, λ)` of strictly feasible triples is the central path point with parameter `τ`
(`ConvexAnalysis.exists_isQPCentralPathPoint`), as for monotone linear complementarity
problems. -/
noncomputable def qpPotential (τ : ℝ) (z : (m → ℝ) × (m → ℝ)) : ℝ :=
  ∑ i, (z.1 i * z.2 i - τ * Real.log (z.1 i * z.2 i))

/-- **The potential attains its minimum** on the strictly feasible triples, for positive
semidefinite `G`, `F°` nonempty and `τ > 0`: on a sublevel set the products `yᵢ λᵢ` lie in a
compact subinterval of `(0, ∞)`, and `0 ≤ (y - ŷ)ᵀ (λ - λ̂)` with a strictly feasible `(ŷ, λ̂)`
bounds `y` and `λ`; the pairs of feasible triples form a closed set
(`ConvexAnalysis.isClosed_setOf_exists_mem_qpPrimalDualSet`). -/
theorem exists_isMinOn_qpPotential (hG : G.PosSemidef)
    (hF : (qpStrictPrimalDualSet G A b c).Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    ∃ p ∈ qpStrictPrimalDualSet G A b c, ∀ q ∈ qpStrictPrimalDualSet G A b c,
      qpPotential τ (p.2.1, p.2.2) ≤ qpPotential τ (q.2.1, q.2.2) := by
  obtain ⟨q₀, hq₀⟩ := hF
  rcases isEmpty_or_nonempty m with hm | hm
  · exact ⟨q₀, hq₀, fun q _ ↦ by simp [qpPotential]⟩
  set Z := {z : (m → ℝ) × (m → ℝ) | ∃ x, (x, z.1, z.2) ∈ qpPrimalDualSet G A b c}
  set Ψ : (m → ℝ) × (m → ℝ) → ℝ := qpPotential τ
  set f₀ := τ - τ * Real.log τ
  have hlo : ∀ w : ℝ, 0 < w → f₀ ≤ w - τ * Real.log w := fun w hw ↦ by
    have := sub_mul_log_ge one_pos hτ hw one_pos
    rw [show (1 : ℝ) * 1 / τ = τ⁻¹ by ring, Real.log_inv] at this
    simp only [f₀]
    linarith
  set K₀ := Ψ (q₀.2.1, q₀.2.2)
  set M : ℝ := (Fintype.card m : ℝ)
  set C := K₀ - (M - 1) * f₀
  have hC : ∀ z : (m → ℝ) × (m → ℝ), (∀ i, 0 < z.1 i * z.2 i) → Ψ z ≤ K₀ →
      ∀ i, z.1 i * z.2 i - τ * Real.log (z.1 i * z.2 i) ≤ C := by
    intro z hz hle i
    have hnn : ∀ j ∈ Finset.univ,
        0 ≤ z.1 j * z.2 j - τ * Real.log (z.1 j * z.2 j) - f₀ := fun j _ ↦
      sub_nonneg.2 (hlo _ (hz j))
    have h := Finset.single_le_sum hnn (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    simp only [Ψ, qpPotential] at hle
    simp only [C, M]
    linarith
  set Lw := Real.exp (-(C / τ))
  set Uw := 2 * (C - τ - τ * Real.log (1 / 2 * 1 / τ))
  have hw : ∀ w : ℝ, 0 < w → w - τ * Real.log w ≤ C → Lw ≤ w ∧ w ≤ Uw := by
    intro w hw hle
    constructor
    · have : -(C / τ) ≤ Real.log w := by
        rw [neg_le, le_div_iff₀ hτ]
        linarith
      simpa [Lw] using (Real.le_log_iff_exp_le hw).1 this
    · have := sub_mul_log_ge one_pos hτ hw (show (0 : ℝ) < 1 / 2 by norm_num)
      simp only [Uw]
      linarith
  have hq₀F := qpStrictPrimalDualSet_subset hq₀
  set R := M * Uw + q₀.2.1 ⬝ᵥ q₀.2.2
  have hgap₀ : 0 < q₀.2.1 ⬝ᵥ q₀.2.2 :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hq₀.2.2.1 i) (hq₀.2.2.2 i)) Finset.univ_nonempty
  have hLw : 0 < Lw := Real.exp_pos _
  -- the bounds on a sublevel set
  have hbd : ∀ q ∈ qpStrictPrimalDualSet G A b c, Ψ (q.2.1, q.2.2) ≤ K₀ →
      ∀ i, (Lw * q₀.2.1 i / R ≤ q.2.1 i ∧ q.2.1 i ≤ R / q₀.2.2 i) ∧
        (Lw * q₀.2.2 i / R ≤ q.2.2 i ∧ q.2.2 i ≤ R / q₀.2.1 i) := by
    intro q hq hle i
    have hprod : ∀ j, 0 < q.2.1 j * q.2.2 j := fun j ↦ mul_pos (hq.2.2.1 j) (hq.2.2.2 j)
    have hwj := fun j ↦ hw _ (hprod j) (hC (q.2.1, q.2.2) hprod hle j)
    have hgap : q.2.1 ⬝ᵥ q.2.2 ≤ M * Uw := by
      calc q.2.1 ⬝ᵥ q.2.2 = ∑ j, q.2.1 j * q.2.2 j := rfl
        _ ≤ ∑ _j : m, Uw := Finset.sum_le_sum fun j _ ↦ (hwj j).2
        _ = M * Uw := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hb := mul_add_mul_le_of_mem_qpPrimalDualSet hG (qpStrictPrimalDualSet_subset hq) hq₀F i
    have hR : 0 < R := by
      have : 0 ≤ M * Uw := (dotProduct_nonneg_of_nonneg (fun j ↦ (hq.2.2.1 j).le)
        fun j ↦ (hq.2.2.2 j).le).trans hgap
      positivity
    have hy := hq.2.2.1 i
    have hl := hq.2.2.2 i
    have hy₀ := hq₀.2.2.1 i
    have hl₀ := hq₀.2.2.2 i
    have h1 : q₀.2.2 i * q.2.1 i ≤ R := by nlinarith [mul_pos hy₀ hl]
    have h2 : q₀.2.1 i * q.2.2 i ≤ R := by nlinarith [mul_pos hl₀ hy]
    have hwi := (hwj i).1
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hR]
      nlinarith [mul_le_mul_of_nonneg_left h2 hy.le, mul_le_mul_of_nonneg_left hwi hy₀.le]
    · rw [le_div_iff₀ hl₀]; linarith
    · rw [div_le_iff₀ hR]
      nlinarith [mul_le_mul_of_nonneg_left h1 hl.le, mul_le_mul_of_nonneg_left hwi hl₀.le]
    · rw [le_div_iff₀ hy₀]; linarith
  set lo : (m → ℝ) × (m → ℝ) := (fun i ↦ Lw * q₀.2.1 i / R, fun i ↦ Lw * q₀.2.2 i / R)
  set hi : (m → ℝ) × (m → ℝ) := (fun i ↦ R / q₀.2.2 i, fun i ↦ R / q₀.2.1 i)
  set K := Icc lo hi ∩ Z
  have hR : 0 < R := by
    have : 0 ≤ Uw := by
      have h := hw _ (mul_pos (hq₀.2.2.1 (Classical.arbitrary m)) (hq₀.2.2.2 _))
        (hC (q₀.2.1, q₀.2.2) (fun j ↦ mul_pos (hq₀.2.2.1 j) (hq₀.2.2.2 j)) le_rfl _)
      linarith [h.1]
    positivity
  have hKpos : ∀ z ∈ K, ∀ i, 0 < z.1 i ∧ 0 < z.2 i := fun z hz i ↦
    ⟨(div_pos (mul_pos hLw (hq₀.2.2.1 i)) hR).trans_le (hz.1.1.1 i),
      (div_pos (mul_pos hLw (hq₀.2.2.2 i)) hR).trans_le (hz.1.1.2 i)⟩
  have hmemK : ∀ q ∈ qpStrictPrimalDualSet G A b c, Ψ (q.2.1, q.2.2) ≤ K₀ →
      ((q.2.1, q.2.2) : (m → ℝ) × (m → ℝ)) ∈ K := fun q hq hle ↦
    ⟨⟨⟨fun i ↦ (hbd q hq hle i).1.1, fun i ↦ (hbd q hq hle i).2.1⟩,
      ⟨fun i ↦ (hbd q hq hle i).1.2, fun i ↦ (hbd q hq hle i).2.2⟩⟩,
      q.1, qpStrictPrimalDualSet_subset hq⟩
  have hKc : IsCompact K := isCompact_Icc.inter_right isClosed_setOf_exists_mem_qpPrimalDualSet
  have hcont : ContinuousOn Ψ K := by
    refine continuousOn_finsetSum _ fun i _ ↦ ContinuousOn.sub (by fun_prop)
      (continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun z hz ↦ ?_))
    exact (mul_pos (hKpos z hz i).1 (hKpos z hz i).2).ne'
  obtain ⟨z, hzK, hmin⟩ := hKc.exists_isMinOn ⟨_, hmemK q₀ hq₀ le_rfl⟩ hcont
  obtain ⟨x, hx⟩ := hzK.2
  refine ⟨(x, z.1, z.2), ⟨hx.1, hx.2.1, fun i ↦ (hKpos z hzK i).1, fun i ↦ (hKpos z hzK i).2⟩,
    fun q hq ↦ ?_⟩
  by_cases hle : Ψ (q.2.1, q.2.2) ≤ K₀
  · exact hmin (hmemK q hq hle)
  · exact (hmin (hmemK q₀ hq₀ le_rfl)).trans (not_le.1 hle).le

/-- **Existence of the central path** for convex quadratic programs: for positive semidefinite
`G`, `F°` nonempty and `τ > 0`, the perturbed KKT system (16.57) of [NW] with `σ μ = τ` has a
strictly feasible solution. At a minimizer of the potential `ConvexAnalysis.qpPotential` over
`F°`, the direction of the feasible methods with `σ μ = τ` gives products
`wᵢ(t) = wᵢ + t (τ - wᵢ) + t² Δyᵢ Δλᵢ`, and the derivative `-∑ (wᵢ - τ)² / wᵢ` of the potential
along it must vanish. -/
theorem exists_isQPCentralPathPoint (hG : G.PosSemidef)
    (hF : (qpStrictPrimalDualSet G A b c).Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    ∃ p, IsQPCentralPathPoint G A b c τ p := by
  obtain ⟨p, hp, hmin⟩ := exists_isMinOn_qpPotential hG hF hτ
  refine ⟨p, hp, ?_⟩
  rcases isEmpty_or_nonempty m with hm | hm
  · exact fun i ↦ isEmptyElim i
  set μ := dualityMeasure p.2.1 p.2.2
  have hμ : 0 < μ := dualityMeasure_pos hp.2.2.1 hp.2.2.2
  obtain ⟨d, hd⟩ := exists_isQPDirection (A := A) hG hp.2.2.1 hp.2.2.2 0 (τ / μ)
  have hcomp : ∀ i, d.2.1 i * p.2.2 i + p.2.1 i * d.2.2 i = τ - p.2.1 i * p.2.2 i := fun i ↦ by
    have h := hd.2.2 i
    rw [div_mul_cancel₀ τ hμ.ne'] at h
    linarith
  have hw : ∀ i, 0 < p.2.1 i * p.2.2 i := fun i ↦ mul_pos (hp.2.2.1 i) (hp.2.2.2 i)
  -- the potential along the direction
  have hderiv : HasDerivAt (fun t : ℝ ↦ ∑ i, ((p.2.1 i + t * d.2.1 i) * (p.2.2 i + t * d.2.2 i) -
      τ * Real.log ((p.2.1 i + t * d.2.1 i) * (p.2.2 i + t * d.2.2 i))))
      (∑ i, ((τ - p.2.1 i * p.2.2 i) -
        τ * ((τ - p.2.1 i * p.2.2 i) / (p.2.1 i * p.2.2 i)))) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ p.2.1 i + t * d.2.1 i) (d.2.1 i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d.2.1 i)).const_add (p.2.1 i)
    have h2 : HasDerivAt (fun t : ℝ ↦ p.2.2 i + t * d.2.2 i) (d.2.2 i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d.2.2 i)).const_add (p.2.2 i)
    have h3 : HasDerivAt (fun t : ℝ ↦ (p.2.1 i + t * d.2.1 i) * (p.2.2 i + t * d.2.2 i))
        (τ - p.2.1 i * p.2.2 i) 0 := by
      have := h1.mul h2
      simp only [zero_mul, add_zero] at this
      rw [← hcomp i]
      exact this
    have h4 := (h3.log (by simpa using (hw i).ne')).const_mul τ
    simp only [zero_mul, add_zero] at h4
    exact h3.sub h4
  have hloc : IsLocalMin (fun t : ℝ ↦ ∑ i, ((p.2.1 i + t * d.2.1 i) * (p.2.2 i + t * d.2.2 i) -
      τ * Real.log ((p.2.1 i + t * d.2.1 i) * (p.2.2 i + t * d.2.2 i)))) 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < p.2.1 i + t * d.2.1 i ∧ 0 < p.2.2 i + t * d.2.2 i := by
      rw [Filter.eventually_all]
      intro i
      have c1 : Continuous fun t : ℝ ↦ p.2.1 i + t * d.2.1 i := by fun_prop
      have c2 : Continuous fun t : ℝ ↦ p.2.2 i + t * d.2.2 i := by fun_prop
      exact ((c1.tendsto 0).eventually (lt_mem_nhds (by simpa using hp.2.2.1 i))).and
        ((c2.tendsto 0).eventually (lt_mem_nhds (by simpa using hp.2.2.2 i)))
    refine hev.mono fun t ht ↦ ?_
    obtain ⟨hr1, hr2⟩ := hd.qpResidual_add_smul hp.1 hp.2.1 t
    have hq : p + t • d ∈ qpStrictPrimalDualSet G A b c :=
      ⟨hr1, hr2, fun i ↦ by simpa using (ht i).1, fun i ↦ by simpa using (ht i).2⟩
    have := hmin _ hq
    simp only [qpPotential, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    simpa using this
  have h0 := hloc.hasDerivAt_eq_zero hderiv
  have hterm : ∀ i, (τ - p.2.1 i * p.2.2 i) - τ * ((τ - p.2.1 i * p.2.2 i) / (p.2.1 i * p.2.2 i))
      = -((τ - p.2.1 i * p.2.2 i) ^ 2 / (p.2.1 i * p.2.2 i)) := fun i ↦ by
    have := (hw i).ne'
    generalize p.2.1 i * p.2.2 i = w at this ⊢
    field_simp
    ring
  simp only [hterm] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦
    neg_nonpos.2 (div_nonneg (sq_nonneg _) (hw i).le)).1 h0
  intro i
  have h := hall i (Finset.mem_univ i)
  rw [neg_eq_zero, div_eq_zero_iff, or_iff_left (hw i).ne', sq_eq_zero_iff, sub_eq_zero] at h
  exact h.symm

/-- **The central path exists iff `F°` is nonempty**, for positive semidefinite `G` and
`τ > 0`. -/
theorem exists_isQPCentralPathPoint_iff (hG : G.PosSemidef) {τ : ℝ} (hτ : 0 < τ) :
    (∃ p, IsQPCentralPathPoint G A b c τ p) ↔ (qpStrictPrimalDualSet G A b c).Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.1⟩, fun hF ↦ exists_isQPCentralPathPoint hG hF hτ⟩

/-- **The central path is defined uniquely iff `F°` is nonempty**, for positive semidefinite `G`
with `ker G ∩ ker A = 0` and `τ > 0`. -/
theorem existsUnique_isQPCentralPathPoint_iff (hG : G.PosSemidef)
    (hK : ∀ v, G *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) {τ : ℝ} (hτ : 0 < τ) :
    (∃! p, IsQPCentralPathPoint G A b c τ p) ↔ (qpStrictPrimalDualSet G A b c).Nonempty := by
  refine ⟨fun ⟨p, hp, _⟩ ↦ ⟨p, hp.1⟩, fun hF ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_isQPCentralPathPoint hG hF hτ
  exact ⟨p, hp, fun _ hp' ↦ hp'.eq hG hK hp⟩

/-- **The barrier problem has a solution** if `F°` is nonempty: for positive semidefinite `G`
and `τ > 0`, the `x` of the central path point minimizes the barrier on `{x | A x > b}`. -/
theorem exists_isMinOn_qpBarrier (hG : G.PosSemidef)
    (hF : (qpStrictPrimalDualSet G A b c).Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    ∃ x, (∀ i, b i < (A *ᵥ x) i) ∧
      IsMinOn (qpBarrier G A b c τ) {x | ∀ i, b i < (A *ᵥ x) i} x := by
  obtain ⟨p, hp⟩ := exists_isQPCentralPathPoint hG hF hτ
  refine ⟨p.1, fun i ↦ ?_, hp.isMinOn_qpBarrier hG⟩
  have h := congrFun (qpPrimalResidual_eq_zero_iff.1 hp.1.2.1) i
  have := hp.1.2.2.1 i
  simp only [Pi.sub_apply] at h
  linarith

/-- **Minimizers of the barrier are central path points** (necessity of the KKT conditions of
the barrier problem): for symmetric `G`, `τ > 0` and `x` with `A x > b` minimizing
`q x - τ ∑ log (A x - b)ᵢ` on `{x | A x > b}`, the triple `(x, A x - b, τ / (A x - b))` is the
central path point with parameter `τ`. -/
theorem isQPCentralPathPoint_of_isMinOn_qpBarrier (hGs : G.IsSymm) {τ : ℝ} (hτ : 0 < τ)
    {x : n → ℝ} (hx : ∀ i, b i < (A *ᵥ x) i)
    (hmin : IsMinOn (qpBarrier G A b c τ) {x | ∀ i, b i < (A *ᵥ x) i} x) :
    IsQPCentralPathPoint G A b c τ (x, A *ᵥ x - b, fun i ↦ τ / (A *ᵥ x - b) i) := by
  set y := A *ᵥ x - b
  have hy : ∀ i, 0 < y i := fun i ↦ by simp [y, hx i]
  set w := G *ᵥ x + c - (fun i ↦ τ / y i) ᵥ* A
  have hg : ∀ v, w ⬝ᵥ v = 0 := by
    intro v
    have hexp : ∀ t : ℝ, qpObjective G c (x + t • v) =
        qpObjective G c x + t * ((G *ᵥ x + c) ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ G *ᵥ v) / 2 := fun t ↦ by
      have h3 : v ⬝ᵥ G *ᵥ x = x ⬝ᵥ G *ᵥ v := hGs.dotProduct_mulVec_comm
      simp only [qpObjective, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, h3, dotProduct_comm (G *ᵥ x) v,
        dotProduct_comm c v]
      ring
    have h1 : HasDerivAt (fun t : ℝ ↦ qpObjective G c (x + t • v)) ((G *ᵥ x + c) ⬝ᵥ v) 0 := by
      rw [show (fun t : ℝ ↦ qpObjective G c (x + t • v)) = fun t ↦ qpObjective G c x +
        t * ((G *ᵥ x + c) ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ G *ᵥ v) / 2 from funext hexp]
      refine HasDerivAt.congr_deriv ((((hasDerivAt_id (0 : ℝ)).mul_const
        ((G *ᵥ x + c) ⬝ᵥ v)).const_add (qpObjective G c x)).add
          (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (v ⬝ᵥ G *ᵥ v)).div_const 2)) ?_
      simp
    have h2 : ∀ i ∈ Finset.univ, HasDerivAt (fun t : ℝ ↦ Real.log ((A *ᵥ (x + t • v) - b) i))
        ((A *ᵥ v) i / y i) 0 := by
      intro i _
      have : HasDerivAt (fun t : ℝ ↦ (A *ᵥ (x + t • v) - b) i) ((A *ᵥ v) i) 0 := by
        simp only [mulVec_add, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        simpa [add_sub_right_comm] using
          ((hasDerivAt_id (0 : ℝ)).mul_const ((A *ᵥ v) i)).const_add ((A *ᵥ x) i - b i)
      simpa [y] using this.log (by simpa [y] using (hy i).ne')
    have h3 := h1.sub ((HasDerivAt.fun_sum h2).const_mul τ)
    have hloc : IsLocalMin (fun t : ℝ ↦ qpBarrier G A b c τ (x + t • v)) 0 := by
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, b i < (A *ᵥ (x + t • v)) i := by
        rw [Filter.eventually_all]
        intro i
        have hc : Continuous fun t : ℝ ↦ (A *ᵥ (x + t • v)) i := by
          simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          fun_prop
        exact (hc.tendsto 0).eventually (lt_mem_nhds (by simpa using hx i))
      refine hev.mono fun t ht ↦ ?_
      simp only [zero_smul, add_zero]
      exact hmin ht
    have key : w ⬝ᵥ v = (G *ᵥ x + c) ⬝ᵥ v - τ * ∑ i ∈ Finset.univ, (A *ᵥ v) i / y i := by
      rw [sub_dotProduct, ← dotProduct_mulVec]
      congr 1
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [key]
    exact hloc.hasDerivAt_eq_zero h3
  have hw : w = 0 := dotProduct_self_eq_zero.1 (hg w)
  refine ⟨⟨?_, ?_, hy, fun i ↦ div_pos hτ (hy i)⟩, fun i ↦ ?_⟩
  · simp only [qpDualResidual]
    have : G *ᵥ x + c - (fun i ↦ τ / y i) ᵥ* A = 0 := hw
    rw [← this]
    abel
  · simp [qpPrimalResidual, y]
  · have := (hy i).ne'
    simp only
    field_simp

/-- **(16.57) with `σ μ = τ` are the optimality conditions of the barrier problem**: for positive
semidefinite `G`, `τ > 0` and `x` with `A x > b`, `x` minimizes the barrier on `{x | A x > b}`
iff `(x, A x - b, τ / (A x - b))` is the central path point with parameter `τ`. -/
theorem isMinOn_qpBarrier_iff (hG : G.PosSemidef) {τ : ℝ} (hτ : 0 < τ) {x : n → ℝ}
    (hx : ∀ i, b i < (A *ᵥ x) i) :
    IsMinOn (qpBarrier G A b c τ) {x | ∀ i, b i < (A *ᵥ x) i} x ↔
      IsQPCentralPathPoint G A b c τ (x, A *ᵥ x - b, fun i ↦ τ / (A *ᵥ x - b) i) :=
  ⟨isQPCentralPathPoint_of_isMinOn_qpBarrier hG.isHermitian.isSymm hτ hx,
    fun h ↦ h.isMinOn_qpBarrier hG⟩

end ConvexAnalysis
