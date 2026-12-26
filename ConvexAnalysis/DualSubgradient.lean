/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.LagrangeDual
public import ConvexAnalysis.Polar
public import ConvexAnalysis.ProjectedSubgradient
public import ConvexAnalysis.Simplex

/-!
# The dual projected subgradient method

For the convex program `min f y` subject to `y ∈ X`, `g i y ≤ 0`, the projected subgradient method
for the dual problem alternates between a minimization of the Lagrangian and an update of the
multipliers:

  `x k ∈ argmin_{y ∈ X} f y + ∑ λ k i g i y`, `λ (k + 1) = max (λ k + t k g (x k)) 0`.

The points `x k` themselves need not approach a solution, but their averages with the weights `t k`
do. This file proves bounds on the value and on the violation of the constraints for the averages
over all iterates and over the last half of them, and gives the method for linear programs over the
simplex and for network utility maximization.

## Main definitions

* `ConvexAnalysis.IsDualSubgradientRun f g X t x l`: a run with step sizes `t`, minimizers `x k` of
  the Lagrangian and multipliers `l k`.
* `ConvexAnalysis.normalizedDualStep L a r`: the step `a / r` for `‖g (x k)‖ = r ≠ 0`, and `a / L`
  for `r = 0`.

## Main statements

Let `p` be the infimum of `f` on the feasible set, `x̄ = ∑ t n x n / ∑ t n` over a range of `n`
(`Finset.centerMass`), and `‖(g y)₊‖ = infeasibility g y`.

* `ConvexAnalysis.IsDualSubgradientRun.sub_add_mul_infeasibility_le`: the basic bound
  `f x̄ - p + ρ ‖(g x̄)₊‖ ≤ (‖λ a‖² + ρ² + ∑ t n² ‖g (x n)‖²) / (2 ∑ t n)` over `a ≤ n < b`, for all
  steps and every `ρ ≥ 0`; with normalized steps
  `ConvexAnalysis.IsDualSubgradientRun.sub_add_mul_infeasibility_le_of_normalized`
  [Beck, Lemma 8.45][Beck].
* `ConvexAnalysis.IsDualSubgradientRun.average_le_of_slater_of_const`: constant steps, from the
  penalized bound `ConvexAnalysis.IsDualSubgradientRun.sub_add_mul_infeasibility_le_of_const`.
* `ConvexAnalysis.IsDualSubgradientRun.average_le_of_slater`: the `O(log N / √N)` rate of the
  averages over all iterates [Beck, Theorem 8.46][Beck]; without a Slater point, but with a
  multiplier, `ConvexAnalysis.IsDualSubgradientRun.average_le`.
* `ConvexAnalysis.IsDualSubgradientRun.norm_le_of_slater`: the multipliers stay bounded
  [Beck, Lemma 8.47][Beck].
* `ConvexAnalysis.IsDualSubgradientRun.partialAverage_le_of_slater`: the **`O(1 / √k)` rate** of the
  averages over the last half [Beck, Theorem 8.48][Beck], and as a number of iterations
  `ConvexAnalysis.IsDualSubgradientRun.partialAverage_le_of_le` [Beck, Corollary 8.49][Beck].
* `ConvexAnalysis.IsDualSubgradientRun.exists_sub_dualFunction_le`: the best dual value.
* `ConvexAnalysis.exists_isDualSubgradientRun`: runs exist if the Lagrangian has minimizers.
* `ConvexAnalysis.isDualSubgradientRun_simplexLP`, `ConvexAnalysis.isDualSubgradientRun_network`:
  the explicit steps for linear programs over the simplex [Beck, Example 8.50][Beck] and for network
  utility maximization [Beck, Section 8.5.4][Beck].

## Implementation notes

**Steps.** [Beck] takes `t k = γ k / ‖g (x k)‖` and stops when `g (x k) = 0`, where `x k` is a
solution (`ConvexAnalysis.isMinOn_of_isMinOn_lagrangian`). The weights of the averages are then the
steps `t k`, so the same bounds hold for all nonnegative steps. The results for normalized steps
assume `t n ‖g (x n)‖ ≤ η n ≤ L t n`. This holds for `t n = η n / ‖g (x n)‖` if
`0 < ‖g (x n)‖ ≤ L`, for `t n = η n / L`, and with `g (x n) = 0` for every `t n ≥ η n / L`, so that
a run need not stop (`ConvexAnalysis.normalizedDualStep_mul_le_and_le`).

**The optimal value.** The basic bounds hold for every `p` with
`f (x k) + ∑ i, l k i * g i (x k) ≤ p` for all `k`, that is for every upper bound of the dual values
of the run: the value at any feasible point
(`ConvexAnalysis.IsDualSubgradientRun.lagrangian_le_of_feasible`) and the infimum of `f` on the
feasible set (`ConvexAnalysis.IsDualSubgradientRun.lagrangian_le_of_isGLB`). In the theorems with a
Slater point `p` is this infimum. A primal solution need not exist, and the minimizers of the
Lagrangian are needed only along the run. `X` is a convex set in a real vector space without
topology.

**Two-sided bounds.** The averages need not be feasible, so `f x̄` can lie below `p`. A multiplier
bounds `p - f x̄` by the violation; the step from a bound on `f x̄ - p + 2 c ‖(g x̄)₊‖` to bounds on
`|f x̄ - p|` and `c ‖(g x̄)₊‖` is
`ConvexAnalysis.abs_sub_le_and_mul_infeasibility_le_of_norm_le` for all rates.

**Constants.** `‖λ a - μ‖² ≤ ‖λ a‖² + ‖μ‖²` for nonnegative vectors gives `‖λ a‖² + ρ²` where
[Beck] has `(‖λ a‖ + ρ)²`. The sums over the last half of the iterates are bounded by
`ConvexAnalysis.add_sum_Ico_half_div_le`, which saves nearly a factor `2` against
[Beck, Lemma 8.27][Beck].

**A Slater point that is a solution.** The bounds of [Beck, Theorems 8.46 and 8.48][Beck] on the
violation divide by `α = (f z - p) / β`, which is `0` if the Slater point `z` is itself a solution.
Here `c` is any number `≥ α` and the bound is for `c ‖(g x̄)₊‖`, so that every `c > 0` with `c ≥ α`
gives a bound on the violation. (ReasBook adds the hypothesis `α > 0`.)

**History.** [Beck] takes the results from Nedić and Ozdaglar [NedicOzdaglar2009], who treat
constant steps and average over all iterates; the numbers of their results cited below are those of
the report of March 2007 on Optimization Online.

**Mathlib** has no subgradient methods (searched on 2026-12-26, also in open pull requests, for
dual subgradient, subgradient method and Lagrangian dual). optlib has only the primal subgradient
method. ReasBook (branch `v4.30.0`) has [Beck, Theorem 8.42 to Corollary 8.49][Beck] on normed
spaces, with a primal solution, minimizers of the Lagrangian for all multipliers, normalized steps
and Beck's constants. No proof was adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Section 8.5.
* [A. Nedić, A. Ozdaglar, *Approximate Primal Solutions and Rate Analysis for Dual Subgradient
  Methods*][NedicOzdaglar2009], SIAM J. Optim. 19 (2009).

## Tags

dual subgradient method, Lagrangian relaxation, ergodic average, partial averaging, primal recovery,
Slater's condition, network utility maximization
-/

@[expose] public section

open Set Filter Topology Finset
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {ι : Type*} [Fintype ι] {E : Type*} {f : E → ℝ} {g : ι → E → ℝ} {X : Set E}
  {t : ℕ → ℝ} {x : ℕ → E} {l : ℕ → EuclideanSpace ℝ ι}

/-- A run of the **dual projected subgradient method** [Beck, Section 8.5.2][Beck] for `min f` on
`{y ∈ X | ∀ i, g i y ≤ 0}` with step sizes `t`: `x k` minimizes the Lagrangian
`f + ∑ i, l k i * g i` on `X`, and `l (k + 1)` is the projection of `l k + t k • g (x k)` onto the
nonnegative orthant. [Beck] takes `t k = γ k / ‖g (x k)‖`. -/
structure IsDualSubgradientRun (f : E → ℝ) (g : ι → E → ℝ) (X : Set E) (t : ℕ → ℝ) (x : ℕ → E)
    (l : ℕ → EuclideanSpace ℝ ι) : Prop where
  /-- The multipliers start in the nonnegative orthant. -/
  nonneg_zero : ∀ i, 0 ≤ l 0 i
  /-- The primal points lie in `X`. -/
  mem : ∀ k, x k ∈ X
  /-- `x k` minimizes the Lagrangian at `l k`. -/
  isMinOn : ∀ k, IsMinOn (fun y ↦ f y + ∑ i, l k i * g i y) X (x k)
  /-- The update of the multipliers. -/
  apply_succ : ∀ k i, l (k + 1) i = max (l k i + t k * g i (x k)) 0

namespace IsDualSubgradientRun

/-- The multipliers stay nonnegative. -/
theorem nonneg (h : IsDualSubgradientRun f g X t x l) (k : ℕ) (i : ι) : 0 ≤ l k i := by
  cases k with
  | zero => exact h.nonneg_zero i
  | succ k => exact h.apply_succ k i ▸ le_max_right _ _

/-! ### The method as a projected subgradient method -/

/-- The update is a step of the projected subgradient method on the nonnegative orthant with the
vector `-g (x k)`, which is a subgradient of `-q` at `l k` for the dual function `q`
(`ConvexAnalysis.IsDualSubgradientRun.hasSubgradientAt`). -/
theorem isProxAt (h : IsDualSubgradientRun f g X t x l) (k : ℕ) :
    IsProxAt (convexIndicator {y : EuclideanSpace ℝ ι | ∀ i, 0 ≤ y i}) (l (k + 1))
      (l k - t k • -constraintVec g (x k)) := by
  have h1 : {y : EuclideanSpace ℝ ι | ∀ i, 0 ≤ y i} = ⋂ i, {y | 0 ≤ y i} := by ext; simp
  have hC : Convex ℝ {y : EuclideanSpace ℝ ι | ∀ i, 0 ≤ y i} := h1 ▸ convex_iInter fun i ↦
    convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) i).isLinear 0
  have hCc : IsClosed {y : EuclideanSpace ℝ ι | ∀ i, 0 ≤ y i} := h1 ▸ isClosed_iInter fun i ↦
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  convert Convex.isProxAt_prox_convexIndicator hC hCc (l k - t k • -constraintVec g (x k)) using 1
  rw [prox_convexIndicator_nonnegOrthant]
  ext i
  simp [h.apply_succ]

/-- `-g (x k)` is a subgradient of `-q + ι` at `l k`, where `q` is the real valued dual function and
`ι` the indicator of the nonnegative orthant, if the Lagrangian is bounded below on `X` for all
multipliers `μ ≥ 0`. With `ConvexAnalysis.IsDualSubgradientRun.isProxAt` this makes the theorems of
`ProjectedSubgradient.lean` applicable to `-q`. -/
theorem hasSubgradientAt (h : IsDualSubgradientRun f g X t x l)
    (hq : ∀ μ : ι → ℝ, (∀ i, 0 ≤ μ i) → dualFunction f g X μ ≠ ⊥) (k : ℕ) :
    HasSubgradientAt
      ((fun μ : EuclideanSpace ℝ ι ↦ ((-(dualFunction f g X μ).toReal : ℝ) : EReal)) +
      convexIndicator {y | ∀ i, 0 ≤ y i}) (-constraintVec g (x k)) (l k) := by
  have hreal : ∀ μ : EuclideanSpace ℝ ι, (∀ i, 0 ≤ μ i) →
      ((-(dualFunction f g X μ).toReal : ℝ) : EReal) = -dualFunction f g X μ := fun μ hμ ↦ by
    rw [EReal.coe_neg, EReal.coe_toReal ?_ (hq μ hμ)]
    exact ((dualFunction_le (h.mem 0) μ).trans_lt (EReal.coe_lt_top _)).ne
  refine hasSubgradientAt_coe_add_convexIndicator_iff_forall.2 ⟨h.nonneg k, fun μ hμ ↦ ?_⟩
  have h1 := (hasSubgradientAt_iff_of_eq_coe
    (f := fun η : EuclideanSpace ℝ ι ↦ -dualFunction f g X η) (hreal _ (h.nonneg k)).symm).1
    (hasSubgradientAt_neg_dualFunction (h.mem k) (h.isMinOn k)) μ
  rw [← hreal μ hμ] at h1
  exact EReal.coe_le_coe_iff.1 h1

/-! ### The basic inequality -/

/-- **One step of the multipliers**: for every `μ ≥ 0`,
`‖l (k + 1) - μ‖² ≤ ‖l k - μ‖² + 2 t k ∑ i, (l k i - μ i) g i (x k) + t k² ‖g (x k)‖²`. -/
theorem norm_sub_sq_le (h : IsDualSubgradientRun f g X t x l) {μ : EuclideanSpace ℝ ι}
    (hμ : ∀ i, 0 ≤ μ i) (k : ℕ) :
    ‖l (k + 1) - μ‖ ^ 2 ≤ ‖l k - μ‖ ^ 2 +
      2 * t k * (∑ i, l k i * g i (x k) - ∑ i, μ i * g i (x k)) +
        t k ^ 2 * ‖constraintVec g (x k)‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, constraintVec_apply]
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [h.apply_succ]
  have h1 : (max (l k i + t k * g i (x k)) 0 - μ i) ^ 2 ≤ (l k i + t k * g i (x k) - μ i) ^ 2 := by
    rcases le_total 0 (l k i + t k * g i (x k)) with h0 | h0
    · rw [max_eq_left h0]
    · rw [max_eq_right h0]
      nlinarith [hμ i, mul_nonneg (neg_nonneg.2 h0) (hμ i)]
  linarith

/-- Weak duality for a feasible point: `f (x k) + ∑ i, l k i * g i (x k) ≤ f y` for every `y ∈ X`
with `g i y ≤ 0`. -/
theorem lagrangian_le_of_feasible (h : IsDualSubgradientRun f g X t x l) {y : E} (hy : y ∈ X)
    (hgy : ∀ i, g i y ≤ 0) (k : ℕ) : f (x k) + ∑ i, l k i * g i (x k) ≤ f y := by
  have h1 : f (x k) + ∑ i, l k i * g i (x k) ≤ f y + ∑ i, l k i * g i y := h.isMinOn k hy
  linarith [sum_nonpos fun i (_ : i ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (h.nonneg k i) (hgy i)]

/-- Weak duality for the infimum `p` of `f` on the feasible set:
`f (x k) + ∑ i, l k i * g i (x k) ≤ p`. -/
theorem lagrangian_le_of_isGLB (h : IsDualSubgradientRun f g X t x l) {p : ℝ}
    (hp : IsGLB (f '' {y ∈ X | ∀ i, g i y ≤ 0}) p) (k : ℕ) :
    f (x k) + ∑ i, l k i * g i (x k) ≤ p :=
  hp.2 (by rintro _ ⟨y, ⟨hy, hgy⟩, rfl⟩; exact h.lagrangian_le_of_feasible hy hgy k)

/-- **The summed inequality** (the proof of [Beck, Lemma 8.45][Beck]): for steps `t k ≥ 0`, every
`μ ≥ 0`, `a ≤ b` and every bound `p` of the values of the Lagrangian along the run, the weighted sum
of `f (x n) + ∑ i, μ i g i (x n) - p` over `a ≤ n < b` is at most
`(‖l a - μ‖² + ∑ t n² ‖g (x n)‖²) / 2`. -/
theorem two_mul_sum_le (h : IsDualSubgradientRun f g X t x l) (ht : ∀ k, 0 ≤ t k) {p : ℝ}
    (hp : ∀ k, f (x k) + ∑ i, l k i * g i (x k) ≤ p) {μ : EuclideanSpace ℝ ι} (hμ : ∀ i, 0 ≤ μ i)
    {a b : ℕ} (hab : a ≤ b) :
    2 * ∑ n ∈ Finset.Ico a b, t n * (f (x n) + ∑ i, μ i * g i (x n) - p) ≤
      ‖l a - μ‖ ^ 2 + ∑ n ∈ Finset.Ico a b, t n ^ 2 * ‖constraintVec g (x n)‖ ^ 2 := by
  have h1 : 2 * ∑ n ∈ Finset.Ico a b, t n * (f (x n) + ∑ i, μ i * g i (x n) - p) -
      ∑ n ∈ Finset.Ico a b, t n ^ 2 * ‖constraintVec g (x n)‖ ^ 2 ≤
        -(‖l b - μ‖ ^ 2 - ‖l a - μ‖ ^ 2) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_Ico_sub (fun n ↦ ‖l n - μ‖ ^ 2) hab, ← sum_neg_distrib]
    refine sum_le_sum fun n _ ↦ ?_
    linarith [h.norm_sub_sq_le hμ n, mul_le_mul_of_nonneg_left (hp n) (ht n)]
  linarith [sq_nonneg ‖l b - μ‖]

variable [AddCommGroup E] [Module ℝ E]

/-- **The basic bound for the averages of the dual subgradient method**, more general than
[Beck, Lemma 8.45][Beck]: for convex `f`, `g i` on `X`, every `p` that bounds the dual values
`f (x k) + ∑ i, l k i * g i (x k)` of the run from above, steps `t k ≥ 0`, every `ρ ≥ 0` and the
average `x̄` of `x a, …, x (b - 1)` with the weights `t n`,
`f x̄ - p + ρ ‖(g x̄)₊‖ ≤ (‖l a‖² + ρ² + ∑ t n² ‖g (x n)‖²) / (2 ∑ t n)`. Such a `p` is the value
`f y` at a feasible `y`
(`ConvexAnalysis.IsDualSubgradientRun.sub_add_mul_infeasibility_le_of_feasible`), the infimum of `f`
on the feasible set (`ConvexAnalysis.IsDualSubgradientRun.sub_add_mul_infeasibility_le_of_isGLB`)
and the supremum of the dual function. [Beck] has the optimal value, normalized steps, `a = 0` or
`a = ⌈k / 2⌉`, and `(‖l a‖ + ρ)²` for `‖l a‖² + ρ²`. -/
theorem sub_add_mul_infeasibility_le (h : IsDualSubgradientRun f g X t x l)
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i)) (ht : ∀ k, 0 ≤ t k) {p : ℝ}
    (hp : ∀ k, f (x k) + ∑ i, l k i * g i (x k) ≤ p) {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℕ}
    (hpos : 0 < ∑ n ∈ Finset.Ico a b, t n) :
    f ((Finset.Ico a b).centerMass t x) - p +
        ρ * infeasibility g ((Finset.Ico a b).centerMass t x) ≤
      (‖l a‖ ^ 2 + ρ ^ 2 + ∑ n ∈ Finset.Ico a b, t n ^ 2 * ‖constraintVec g (x n)‖ ^ 2) /
        (2 * ∑ n ∈ Finset.Ico a b, t n) := by
  set y := (Finset.Ico a b).centerMass t x
  have hab : a ≤ b := by
    by_contra hab
    rw [Finset.Ico_eq_empty_of_le (by omega), sum_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨μ, hμ, hμρ, hμy⟩ := exists_norm_le_and_sum_mul_eq g y hρ
  have h1 := h.two_mul_sum_le ht hp hμ hab
  -- Jensen's inequality for the Lagrangian at `μ`
  have h2 : (∑ n ∈ Finset.Ico a b, t n) * (f y + ∑ i, μ i * g i y - p) ≤
      ∑ n ∈ Finset.Ico a b, t n * (f (x n) + ∑ i, μ i * g i (x n) - p) := by
    have h3 := (ConvexOn.add_sum_mul hf hg hμ).map_centerMass_le (t := Finset.Ico a b)
      (fun n _ ↦ ht n) hpos fun n _ ↦ h.mem n
    replace h3 := h3.trans_eq (show _ = (∑ n ∈ Finset.Ico a b, t n)⁻¹ *
      ∑ n ∈ Finset.Ico a b, t n * (f (x n) + ∑ i, μ i * g i (x n)) from rfl)
    rw [← div_eq_inv_mul, le_div_iff₀ hpos] at h3
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    linarith
  have h4 : ‖l a - μ‖ ^ 2 ≤ ‖l a‖ ^ 2 + ρ ^ 2 := by
    have h5 : 0 ≤ ⟪l a, μ⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact sum_nonneg fun i _ ↦ by simpa using mul_nonneg (hμ i) (h.nonneg a i)
    rw [norm_sub_sq_real]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hμρ 2]
  rw [hμy] at h2
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- `ConvexAnalysis.IsDualSubgradientRun.sub_add_mul_infeasibility_le` for the value `p = f y` at a
feasible point `y`. -/
theorem sub_add_mul_infeasibility_le_of_feasible (h : IsDualSubgradientRun f g X t x l)
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i)) (ht : ∀ k, 0 ≤ t k) {y : E} (hy : y ∈ X)
    (hgy : ∀ i, g i y ≤ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℕ}
    (hpos : 0 < ∑ n ∈ Finset.Ico a b, t n) :
    f ((Finset.Ico a b).centerMass t x) - f y +
        ρ * infeasibility g ((Finset.Ico a b).centerMass t x) ≤
      (‖l a‖ ^ 2 + ρ ^ 2 + ∑ n ∈ Finset.Ico a b, t n ^ 2 * ‖constraintVec g (x n)‖ ^ 2) /
        (2 * ∑ n ∈ Finset.Ico a b, t n) :=
  h.sub_add_mul_infeasibility_le hf hg ht (h.lagrangian_le_of_feasible hy hgy) hρ hpos

/-- `ConvexAnalysis.IsDualSubgradientRun.sub_add_mul_infeasibility_le` for the infimum `p` of `f` on
the feasible set. -/
theorem sub_add_mul_infeasibility_le_of_isGLB (h : IsDualSubgradientRun f g X t x l)
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i)) (ht : ∀ k, 0 ≤ t k) {p : ℝ}
    (hp : IsGLB (f '' {y ∈ X | ∀ i, g i y ≤ 0}) p) {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℕ}
    (hpos : 0 < ∑ n ∈ Finset.Ico a b, t n) :
    f ((Finset.Ico a b).centerMass t x) - p +
        ρ * infeasibility g ((Finset.Ico a b).centerMass t x) ≤
      (‖l a‖ ^ 2 + ρ ^ 2 + ∑ n ∈ Finset.Ico a b, t n ^ 2 * ‖constraintVec g (x n)‖ ^ 2) /
        (2 * ∑ n ∈ Finset.Ico a b, t n) :=
  h.sub_add_mul_infeasibility_le hf hg ht (h.lagrangian_le_of_isGLB hp) hρ hpos

/-- **The violation of the constraints from the size of the multipliers**, more general than
[NedicOzdaglar2009, Proposition 1 (a)][NedicOzdaglar2009] (there for constant steps and `a = 0`):
the average `x̄` of `x a, …, x (b - 1)` with the weights `t n ≥ 0` satisfies
`‖(g x̄)₊‖ ≤ ‖l b‖ / ∑ t n`. -/
theorem infeasibility_centerMass_le (h : IsDualSubgradientRun f g X t x l)
    (hg : ∀ i, ConvexOn ℝ X (g i)) (ht : ∀ k, 0 ≤ t k) {a b : ℕ}
    (hpos : 0 < ∑ n ∈ Finset.Ico a b, t n) :
    infeasibility g ((Finset.Ico a b).centerMass t x) ≤ ‖l b‖ / ∑ n ∈ Finset.Ico a b, t n := by
  set y := (Finset.Ico a b).centerMass t x
  have hab : a ≤ b := by
    by_contra hab
    rw [Finset.Ico_eq_empty_of_le (by omega), sum_empty] at hpos
    exact lt_irrefl _ hpos
  have h1 : ∀ i, (∑ n ∈ Finset.Ico a b, t n) * max (g i y) 0 ≤ l b i := fun i ↦ by
    have h2 := (hg i).map_centerMass_le (t := Finset.Ico a b) (fun n _ ↦ ht n) hpos
      fun n _ ↦ h.mem n
    replace h2 := h2.trans_eq (show _ = (∑ n ∈ Finset.Ico a b, t n)⁻¹ *
      ∑ n ∈ Finset.Ico a b, t n * g i (x n) from rfl)
    rw [← div_eq_inv_mul, le_div_iff₀ hpos] at h2
    have h3 : ∑ n ∈ Finset.Ico a b, t n * g i (x n) ≤ l b i - l a i := by
      rw [← sum_Ico_sub (fun n ↦ l n i) hab]
      exact sum_le_sum fun n _ ↦ by
        rw [h.apply_succ]
        linarith [le_max_left (l n i + t n * g i (x n)) 0]
    rcases le_total (g i y) 0 with h0 | h0
    · rw [max_eq_right h0, mul_zero]
      exact h.nonneg b i
    · rw [max_eq_left h0]
      linarith [h.nonneg a i]
  rw [le_div_iff₀ hpos, mul_comm,
    ← pow_le_pow_iff_left₀ (mul_nonneg hpos.le (infeasibility_nonneg _ _)) (norm_nonneg _)
      two_ne_zero, mul_pow, infeasibility_sq, EuclideanSpace.real_norm_sq_eq, mul_sum]
  exact sum_le_sum fun i _ ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hpos.le (le_max_right _ _)) (h1 i) 2

/-- **Constant steps** `t k = τ > 0`, a variant of
[NedicOzdaglar2009, Proposition 1][NedicOzdaglar2009]: if `‖g (x n)‖ ≤ L` for `n < N`, `N > 0`, the
average `x̄` of `x 0, …, x (N - 1)` satisfies
`f x̄ - p + ρ ‖(g x̄)₊‖ ≤ (‖l 0‖² + ρ²) / (2 τ N) + L² τ / 2` for every `ρ ≥ 0` and every `p` as in
`ConvexAnalysis.IsDualSubgradientRun.sub_add_mul_infeasibility_le`. -/
theorem sub_add_mul_infeasibility_le_of_const (h : IsDualSubgradientRun f g X t x l)
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i)) {τ : ℝ} (hτ : 0 < τ) (ht : ∀ k, t k = τ)
    {p : ℝ} (hp : ∀ k, f (x k) + ∑ i, l k i * g i (x k) ≤ p) {ρ : ℝ} (hρ : 0 ≤ ρ) {N : ℕ}
    (hN : 0 < N) {L : ℝ} (hL : ∀ n < N, ‖constraintVec g (x n)‖ ≤ L) :
    f ((range N).centerMass t x) - p + ρ * infeasibility g ((range N).centerMass t x) ≤
      (‖l 0‖ ^ 2 + ρ ^ 2) / (2 * τ * N) + L ^ 2 * τ / 2 := by
  rw [Finset.range_eq_Ico]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : ∑ n ∈ Finset.Ico 0 N, t n = N * τ := by simp [ht]
  have h1 : ∑ n ∈ Finset.Ico 0 N, t n ^ 2 * ‖constraintVec g (x n)‖ ^ 2 ≤ N * (τ ^ 2 * L ^ 2) := by
    refine (sum_le_card_nsmul _ _ (τ ^ 2 * L ^ 2) fun n hn ↦ ?_).trans_eq (by simp)
    rw [ht]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hL n (Finset.mem_Ico.1 hn).2) 2) (sq_nonneg _)
  refine (h.sub_add_mul_infeasibility_le hf hg (fun k ↦ ht k ▸ hτ.le) hp hρ
    (by rw [hs]; positivity)).trans ?_
  rw [hs]
  calc _ ≤ (‖l 0‖ ^ 2 + ρ ^ 2 + N * (τ ^ 2 * L ^ 2)) / (2 * (N * τ)) := by gcongr
    _ = _ := by field_simp

/-- **Normalized steps**, sharper than [Beck, Lemma 8.45][Beck]: if `t n ≥ 0`,
`t n ‖g (x n)‖ ≤ η n ≤ L t n` for all `n`, as for `t n = η n / ‖g (x n)‖` with `0 < ‖g (x n)‖ ≤ L`,
the average `x̄` of `x a, …, x (b - 1)` with the weights `t n` satisfies
`f x̄ - p + ρ ‖(g x̄)₊‖ ≤ L (‖l a‖² + ρ² + ∑ η n²) / (2 ∑ η n)` for every `ρ ≥ 0` and every
`p` as in `ConvexAnalysis.IsDualSubgradientRun.sub_add_mul_infeasibility_le`. [Beck] has
`(‖l a‖ + ρ)²` for `‖l a‖² + ρ²`. -/
theorem sub_add_mul_infeasibility_le_of_normalized (h : IsDualSubgradientRun f g X t x l)
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i)) (ht : ∀ k, 0 ≤ t k) {η : ℕ → ℝ} {L : ℝ}
    (hη₁ : ∀ n, t n * ‖constraintVec g (x n)‖ ≤ η n) (hη₂ : ∀ n, η n ≤ L * t n) {p : ℝ}
    (hp : ∀ k, f (x k) + ∑ i, l k i * g i (x k) ≤ p) {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℕ}
    (hpos : 0 < ∑ n ∈ Finset.Ico a b, η n) :
    f ((Finset.Ico a b).centerMass t x) - p +
        ρ * infeasibility g ((Finset.Ico a b).centerMass t x) ≤
      L * (‖l a‖ ^ 2 + ρ ^ 2 + ∑ n ∈ Finset.Ico a b, η n ^ 2) /
        (2 * ∑ n ∈ Finset.Ico a b, η n) := by
  have h1 : ∑ n ∈ Finset.Ico a b, η n ≤ L * ∑ n ∈ Finset.Ico a b, t n := by
    rw [mul_sum]
    exact sum_le_sum fun n _ ↦ hη₂ n
  have h2 : 0 < ∑ n ∈ Finset.Ico a b, t n :=
    (sum_nonneg fun n _ ↦ ht n).lt_of_ne fun h0 ↦ by
      rw [← h0, mul_zero] at h1
      exact hpos.not_ge h1
  have h3 : ∑ n ∈ Finset.Ico a b, t n ^ 2 * ‖constraintVec g (x n)‖ ^ 2 ≤
      ∑ n ∈ Finset.Ico a b, η n ^ 2 := sum_le_sum fun n _ ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (ht n) (norm_nonneg _)) (hη₁ n) 2
  refine (h.sub_add_mul_infeasibility_le hf hg ht hp hρ h2).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : 0 ≤ ∑ n ∈ Finset.Ico a b, η n ^ 2 := sum_nonneg fun n _ ↦ sq_nonneg _
  calc _ ≤ (‖l a‖ ^ 2 + ρ ^ 2 + ∑ n ∈ Finset.Ico a b, η n ^ 2) *
        (2 * (L * ∑ n ∈ Finset.Ico a b, t n)) := by gcongr
    _ = _ := by ring

/-- With `1 / √(n + 1) ≤ L t n` and `t n ≥ 0`, all steps and `L` are positive. -/
private theorem pos_and_pos_of_inv_sqrt_le {L : ℝ} (ht : ∀ k, 0 ≤ t k)
    (hη₂ : ∀ n : ℕ, 1 / √((n : ℝ) + 1) ≤ L * t n) : 0 < L ∧ ∀ n, 0 < t n := by
  have h1 : ∀ n : ℕ, 0 < L * t n := fun n ↦
    (by positivity : 0 < 1 / √((n : ℝ) + 1)).trans_le (hη₂ n)
  have h2 : ∀ n, 0 < t n := fun n ↦ (ht n).lt_of_ne fun h0 ↦ by simpa [← h0] using h1 n
  exact ⟨pos_of_mul_pos_left (h1 0) (ht 0), h2⟩

/-! ### Averages over all iterates -/

/-- **Constant steps with a known multiplier**: let `t k = τ > 0`, `‖g (x n)‖ ≤ L` for `n < N`,
`N > 0`, and let `μ ≥ 0`, `‖μ‖ ≤ c`, satisfy `p ≤ f y + ∑ μ i g i y` on `X` for a `p` that bounds
the values of the Lagrangian along the run, such as the infimum of `f` on the feasible set
(`ConvexAnalysis.IsDualSubgradientRun.lagrangian_le_of_isGLB`). The average `x̄` of
`x 0, …, x (N - 1)` satisfies `|f x̄ - p| ≤ B` and `c ‖(g x̄)₊‖ ≤ B` with
`B = (‖l 0‖² + (2 c)²) / (2 τ N) + L² τ / 2`. -/
theorem average_le_of_const (h : IsDualSubgradientRun f g X t x l) (hf : ConvexOn ℝ X f)
    (hg : ∀ i, ConvexOn ℝ X (g i)) {τ : ℝ} (hτ : 0 < τ) (ht : ∀ k, t k = τ) {p : ℝ}
    (hp : ∀ k, f (x k) + ∑ i, l k i * g i (x k) ≤ p) {μ : EuclideanSpace ℝ ι} (hμ : ∀ i, 0 ≤ μ i)
    (hμp : ∀ y ∈ X, p ≤ f y + ∑ i, μ i * g i y) {c : ℝ} (hc : ‖μ‖ ≤ c) {N : ℕ} (hN : 0 < N) {L : ℝ}
    (hL : ∀ n < N, ‖constraintVec g (x n)‖ ≤ L) :
    |f ((range N).centerMass t x) - p| ≤
        (‖l 0‖ ^ 2 + (2 * c) ^ 2) / (2 * τ * N) + L ^ 2 * τ / 2 ∧
      c * infeasibility g ((range N).centerMass t x) ≤
        (‖l 0‖ ^ 2 + (2 * c) ^ 2) / (2 * τ * N) + L ^ 2 * τ / 2 :=
  abs_sub_le_and_mul_infeasibility_le_of_norm_le hμ
    (hμp _ (hf.1.centerMass_mem (fun k _ ↦ ht k ▸ hτ.le)
      (sum_pos (fun k _ ↦ ht k ▸ hτ) ⟨0, Finset.mem_range.2 hN⟩) fun n _ ↦ h.mem n)) hc
    (h.sub_add_mul_infeasibility_le_of_const hf hg hτ ht hp
      (mul_nonneg zero_le_two ((norm_nonneg _).trans hc)) hN hL)

/-- **Constant steps under Slater's condition**, a variant of
[NedicOzdaglar2009, Proposition 1][NedicOzdaglar2009]: let `t k = τ > 0`, `‖g (x n)‖ ≤ L` for
`n < N`, `N > 0`, let `z ∈ X` satisfy `g i z ≤ -β` for all `i` with `β > 0`, and let `c` be at least
`(f z - p) / β` for the infimum `p` of `f` on the feasible set. The average `x̄` of
`x 0, …, x (N - 1)` satisfies `|f x̄ - p| ≤ B` and `c ‖(g x̄)₊‖ ≤ B` with
`B = (‖l 0‖² + (2 c)²) / (2 τ N) + L² τ / 2`. -/
theorem average_le_of_slater_of_const (h : IsDualSubgradientRun f g X t x l) (hf : ConvexOn ℝ X f)
    (hg : ∀ i, ConvexOn ℝ X (g i)) {τ : ℝ} (hτ : 0 < τ) (ht : ∀ k, t k = τ) {p : ℝ}
    (hp : IsGLB (f '' {y ∈ X | ∀ i, g i y ≤ 0}) p) {z : E} (hz : z ∈ X) {β : ℝ} (hβ : 0 < β)
    (hzg : ∀ i, g i z ≤ -β) {c : ℝ} (hc : (f z - p) / β ≤ c) {N : ℕ} (hN : 0 < N) {L : ℝ}
    (hL : ∀ n < N, ‖constraintVec g (x n)‖ ≤ L) :
    |f ((range N).centerMass t x) - p| ≤
        (‖l 0‖ ^ 2 + (2 * c) ^ 2) / (2 * τ * N) + L ^ 2 * τ / 2 ∧
      c * infeasibility g ((range N).centerMass t x) ≤
        (‖l 0‖ ^ 2 + (2 * c) ^ 2) / (2 * τ * N) + L ^ 2 * τ / 2 :=
  let ⟨_, hμ, hμc, hμp⟩ := exists_multiplier_norm_le_of_slater hf hg hz hβ hzg
    fun _ hy hgy ↦ hp.1 (mem_image_of_mem f ⟨hy, hgy⟩)
  h.average_le_of_const hf hg hτ ht (h.lagrangian_le_of_isGLB hp) hμ hμp (hμc.trans hc) hN hL

/-- **The `O(log N / √N)` rate of the full averages with a known multiplier**, more general than
[Beck, Theorem 8.46][Beck]: let `μ ≥ 0`, `‖μ‖ ≤ c`, satisfy `p ≤ f y + ∑ μ i g i y` on `X` for a `p`
that bounds the values of the Lagrangian along the run, such as the infimum of `f` on the feasible
set, and let `t n ‖g (x n)‖ ≤ 1 / √(n + 1) ≤ L t n`. For `N > 0` the average `x̄` of
`x 0, …, x (N - 1)` with the weights `t n` satisfies `|f x̄ - p| ≤ B` and `c ‖(g x̄)₊‖ ≤ B` with
`B = L (‖l 0‖² + (2 c)² + 1 + log N) / (2 √N)`. No Slater point is needed, for example for linear
constraints. -/
theorem average_le (h : IsDualSubgradientRun f g X t x l) (hf : ConvexOn ℝ X f)
    (hg : ∀ i, ConvexOn ℝ X (g i)) (ht : ∀ k, 0 ≤ t k) {L : ℝ}
    (hη₁ : ∀ n : ℕ, t n * ‖constraintVec g (x n)‖ ≤ 1 / √((n : ℝ) + 1))
    (hη₂ : ∀ n : ℕ, 1 / √((n : ℝ) + 1) ≤ L * t n) {p : ℝ}
    (hp : ∀ k, f (x k) + ∑ i, l k i * g i (x k) ≤ p) {μ : EuclideanSpace ℝ ι} (hμ : ∀ i, 0 ≤ μ i)
    (hμp : ∀ y ∈ X, p ≤ f y + ∑ i, μ i * g i y) {c : ℝ} (hc : ‖μ‖ ≤ c) {N : ℕ} (hN : 0 < N) :
    |f ((range N).centerMass t x) - p| ≤
        L * (‖l 0‖ ^ 2 + (2 * c) ^ 2 + 1 + Real.log N) / (2 * √N) ∧
      c * infeasibility g ((range N).centerMass t x) ≤
        L * (‖l 0‖ ^ 2 + (2 * c) ^ 2 + 1 + Real.log N) / (2 * √N) := by
  obtain ⟨hL, htpos⟩ := pos_and_pos_of_inv_sqrt_le ht hη₂
  have hne : (range N).Nonempty := ⟨0, Finset.mem_range.2 hN⟩
  refine abs_sub_le_and_mul_infeasibility_le_of_norm_le hμ (hμp _ (hf.1.centerMass_mem
    (fun n _ ↦ ht n) (sum_pos (fun n _ ↦ htpos n) hne) fun n _ ↦ h.mem n)) hc ?_
  have h1 := h.sub_add_mul_infeasibility_le_of_normalized hf hg ht hη₁ hη₂ hp
    (mul_nonneg zero_le_two ((norm_nonneg _).trans hc)) (a := 0) (b := N)
    (sum_pos (fun n _ ↦ by positivity) (Finset.range_eq_Ico N ▸ hne))
  rw [← Finset.range_eq_Ico] at h1
  exact h1.trans (mul_add_sum_div_le_of_inv_sqrt (by positivity) hL.le hN)

/-- **The `O(log N / √N)` rate of the full averages under Slater's condition**, sharper than
[Beck, Theorem 8.46][Beck]: let `z ∈ X` satisfy `g i z ≤ -β` for all `i` with `β > 0`, let `c` be at
least `(f z - p) / β` for the infimum `p` of `f` on the feasible set, and let
`t n ‖g (x n)‖ ≤ 1 / √(n + 1) ≤ L t n`, as for Beck's steps `1 / (‖g (x n)‖ √(n + 1))` with
`0 < ‖g (x n)‖ ≤ L`. For `N > 0` the average `x̄` of `x 0, …, x (N - 1)` with the weights `t n`
satisfies `|f x̄ - p| ≤ B` and `c ‖(g x̄)₊‖ ≤ B` with
`B = L (‖l 0‖² + (2 c)² + 1 + log N) / (2 √N)`; [Beck] bounds `f x̄ - p` from above only and has
`(‖l 0‖ + 2 c)²` for `‖l 0‖² + (2 c)²`. -/
theorem average_le_of_slater (h : IsDualSubgradientRun f g X t x l) (hf : ConvexOn ℝ X f)
    (hg : ∀ i, ConvexOn ℝ X (g i)) (ht : ∀ k, 0 ≤ t k) {L : ℝ}
    (hη₁ : ∀ n : ℕ, t n * ‖constraintVec g (x n)‖ ≤ 1 / √((n : ℝ) + 1))
    (hη₂ : ∀ n : ℕ, 1 / √((n : ℝ) + 1) ≤ L * t n) {p : ℝ}
    (hp : IsGLB (f '' {y ∈ X | ∀ i, g i y ≤ 0}) p) {z : E} (hz : z ∈ X) {β : ℝ} (hβ : 0 < β)
    (hzg : ∀ i, g i z ≤ -β) {c : ℝ} (hc : (f z - p) / β ≤ c) {N : ℕ} (hN : 0 < N) :
    |f ((range N).centerMass t x) - p| ≤
        L * (‖l 0‖ ^ 2 + (2 * c) ^ 2 + 1 + Real.log N) / (2 * √N) ∧
      c * infeasibility g ((range N).centerMass t x) ≤
        L * (‖l 0‖ ^ 2 + (2 * c) ^ 2 + 1 + Real.log N) / (2 * √N) :=
  let ⟨_, hμ, hμc, hμp⟩ := exists_multiplier_norm_le_of_slater hf hg hz hβ hzg
    fun _ hy hgy ↦ hp.1 (mem_image_of_mem f ⟨hy, hgy⟩)
  h.average_le hf hg ht hη₁ hη₂ (h.lagrangian_le_of_isGLB hp) hμ hμp (hμc.trans hc) hN

/-! ### Averages over the last half of the iterates -/

/-- **The multipliers of the dual subgradient method stay bounded** [Beck, Lemma 8.47][Beck],
[NedicOzdaglar2009, Lemma 3][NedicOzdaglar2009]: let `z ∈ X` satisfy `g i z ≤ -β` with `β > 0`, `c`
be at least `(f z - p) / β`, and `t n ‖g (x n)‖ ≤ η n ≤ L t n` with `η n ≤ γ`. Then
`‖l n‖ ≤ max ‖l 0‖ (c + L γ / (2 β) + γ) + 2 c` for all `n`. [Beck] has `c = (f z - p) / β` and
decreasing steps with `γ = η 0`; for constant steps `τ` take `η n = γ = L τ`. -/
theorem norm_le_of_slater (h : IsDualSubgradientRun f g X t x l) (hf : ConvexOn ℝ X f)
    (hg : ∀ i, ConvexOn ℝ X (g i)) (ht : ∀ k, 0 ≤ t k) {η : ℕ → ℝ} {L γ : ℝ}
    (hη₁ : ∀ n, t n * ‖constraintVec g (x n)‖ ≤ η n) (hη₂ : ∀ n, η n ≤ L * t n)
    (hη₃ : ∀ n, η n ≤ γ) {p : ℝ} (hp : IsGLB (f '' {y ∈ X | ∀ i, g i y ≤ 0}) p) {z : E} (hz : z ∈ X)
    {β : ℝ} (hβ : 0 < β) (hzg : ∀ i, g i z ≤ -β) {c : ℝ} (hc : (f z - p) / β ≤ c) (n : ℕ) :
    ‖l n‖ ≤ max ‖l 0‖ (c + L * γ / (2 * β) + γ) + 2 * c := by
  obtain ⟨μ, hμ, hμc, hμp⟩ := exists_multiplier_norm_le_of_slater hf hg hz hβ hzg
    fun y hy hgy ↦ hp.1 (mem_image_of_mem f ⟨hy, hgy⟩)
  replace hμc := hμc.trans hc
  set M := max ‖l 0‖ (c + L * γ / (2 * β) + γ)
  have key : ∀ n, ‖l n - μ‖ ≤ M + c := fun n ↦ by
    induction n with
    | zero => exact (norm_sub_le _ _).trans (add_le_add (le_max_left _ _) hμc)
    | succ n ih =>
      have hη0 : 0 ≤ η n := (mul_nonneg (ht n) (norm_nonneg _)).trans (hη₁ n)
      set v := f (x n) + ∑ i, l n i * g i (x n) with hv
      rcases le_or_gt (p - L * γ / 2) v with h1 | h1
      · -- the multiplier lies in a bounded superlevel set of the dual function
        have h2 : ‖l n‖ ≤ (f z - (p - L * γ / 2)) / β :=
          norm_le_div_of_le_dualFunction hz hβ hzg (h.nonneg n) (by
            rw [dualFunction_eq_of_isMinOn (h.mem n) (h.isMinOn n)]
            exact EReal.coe_le_coe_iff.2 h1)
        have h3 : ‖l (n + 1)‖ ≤ ‖l n‖ + η n := by
          have h4 := h.norm_sub_sq_le (μ := 0) (fun _ ↦ le_rfl) n
          simp only [sub_zero, PiLp.zero_apply, zero_mul, sum_const_zero] at h4
          have h5 : ∑ i, l n i * g i (x n) ≤ ‖l n‖ * ‖constraintVec g (x n)‖ := by
            refine le_trans (le_of_eq ?_) (real_inner_le_norm (l n) (constraintVec g (x n)))
            rw [PiLp.inner_apply]
            exact sum_congr rfl fun i _ ↦ by simp [mul_comm]
          have h6 : ‖l (n + 1)‖ ^ 2 ≤ (‖l n‖ + t n * ‖constraintVec g (x n)‖) ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left h5 (ht n)]
          exact ((pow_le_pow_iff_left₀ (norm_nonneg _) (add_nonneg (norm_nonneg _)
            (mul_nonneg (ht n) (norm_nonneg _))) two_ne_zero).1 h6).trans
              (add_le_add le_rfl (hη₁ n))
        have h7 : (f z - (p - L * γ / 2)) / β = (f z - p) / β + L * γ / (2 * β) := by
          field_simp
          ring
        calc ‖l (n + 1) - μ‖ ≤ ‖l (n + 1)‖ + ‖μ‖ := norm_sub_le _ _
          _ ≤ (c + L * γ / (2 * β) + γ) + c := by linarith [hη₃ n]
          _ ≤ M + c := add_le_add (le_max_right _ _) le_rfl
      · -- the distance to the dual solution does not increase
        refine le_trans ?_ ih
        have h2 := h.norm_sub_sq_le hμ n
        have h3 := mul_le_mul_of_nonneg_left (hμp _ (h.mem n)) (ht n)
        have h4 := mul_le_mul_of_nonneg_left h1.le (ht n)
        have h5 : t n ^ 2 * ‖constraintVec g (x n)‖ ^ 2 ≤ L * t n * γ := by
          rw [← mul_pow, sq]
          exact mul_le_mul ((hη₁ n).trans (hη₂ n)) ((hη₁ n).trans (hη₃ n))
            (mul_nonneg (ht n) (norm_nonneg _)) (hη0.trans (hη₂ n))
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
        rw [hv] at h4
        linarith
  have h1 := norm_le_norm_sub_add (l n) μ
  linarith [key n]

/-- **The `O(1 / √k)` rate of the averages over the last half**, sharper than
[Beck, Theorem 8.48][Beck]: let `z ∈ X` satisfy `g i z ≤ -β` with `β > 0`, `c` be at least
`(f z - p) / β` for the infimum `p` of `f` on the feasible set, and
`t n ‖g (x n)‖ ≤ 1 / √(n + 1) ≤ L t n`, as for Beck's steps `1 / (‖g (x n)‖ √(n + 1))` with
`0 < ‖g (x n)‖ ≤ L`. For `k ≥ 1` the average `x̄` of `x n`, `⌈k / 2⌉ ≤ n ≤ k`, with the weights
`t n` satisfies `|f x̄ - p| ≤ B` and `c ‖(g x̄)₊‖ ≤ B` with
`B = L (M² + (2 c)² + log 3) / √(k + 1)`, `M = max ‖l 0‖ (c + L / (2 β) + 1) + 2 c`. [Beck] has
`2 L ((M + 2 c)² + log 3) / √(k + 2)` and `k ≥ 2`. -/
theorem partialAverage_le_of_slater (h : IsDualSubgradientRun f g X t x l) (hf : ConvexOn ℝ X f)
    (hg : ∀ i, ConvexOn ℝ X (g i)) (ht : ∀ k, 0 ≤ t k) {L : ℝ}
    (hη₁ : ∀ n : ℕ, t n * ‖constraintVec g (x n)‖ ≤ 1 / √((n : ℝ) + 1))
    (hη₂ : ∀ n : ℕ, 1 / √((n : ℝ) + 1) ≤ L * t n) {p : ℝ}
    (hp : IsGLB (f '' {y ∈ X | ∀ i, g i y ≤ 0}) p) {z : E} (hz : z ∈ X) {β : ℝ} (hβ : 0 < β)
    (hzg : ∀ i, g i z ≤ -β) {c M : ℝ} (hc : (f z - p) / β ≤ c)
    (hM : max ‖l 0‖ (c + L / (2 * β) + 1) + 2 * c ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    |f ((Finset.Ico ((k + 1) / 2) (k + 1)).centerMass t x) - p| ≤
        L * (M ^ 2 + (2 * c) ^ 2 + Real.log 3) / √((k : ℝ) + 1) ∧
      c * infeasibility g ((Finset.Ico ((k + 1) / 2) (k + 1)).centerMass t x) ≤
        L * (M ^ 2 + (2 * c) ^ 2 + Real.log 3) / √((k : ℝ) + 1) := by
  obtain ⟨μ, hμ, hμc, hμp⟩ := exists_multiplier_norm_le_of_slater hf hg hz hβ hzg
    fun y hy hgy ↦ hp.1 (mem_image_of_mem f ⟨hy, hgy⟩)
  replace hμc := hμc.trans hc
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hμc
  obtain ⟨hL, htpos⟩ := pos_and_pos_of_inv_sqrt_le ht hη₂
  have hne : (Finset.Ico ((k + 1) / 2) (k + 1)).Nonempty :=
    ⟨k, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
  have hpos : 0 < ∑ n ∈ Finset.Ico ((k + 1) / 2) (k + 1), 1 / √((n : ℝ) + 1) :=
    sum_pos (fun n _ ↦ by positivity) hne
  have hMn : ‖l ((k + 1) / 2)‖ ≤ M := by
    refine (h.norm_le_of_slater hf hg ht hη₁ hη₂ (γ := 1) (fun n ↦ ?_) hp hz hβ hzg hc _).trans
      (by rwa [mul_one])
    rw [div_le_one (by positivity)]
    exact Real.one_le_sqrt.2 (by linarith [n.cast_nonneg (α := ℝ)])
  refine abs_sub_le_and_mul_infeasibility_le_of_norm_le hμ (hμp _ (hf.1.centerMass_mem
    (fun n _ ↦ ht n) (sum_pos (fun n _ ↦ htpos n) hne) fun n _ ↦ h.mem n)) hμc ?_
  have h1 := h.sub_add_mul_infeasibility_le_of_normalized hf hg ht hη₁ hη₂
    (h.lagrangian_le_of_isGLB hp) (mul_nonneg zero_le_two hc0) hpos
  refine h1.trans ?_
  have h3 := add_sum_Ico_half_div_le (D := M ^ 2 + (2 * c) ^ 2)
    (by linarith [Real.log_pos (show (1 : ℝ) < 3 by norm_num), sq_nonneg M, sq_nonneg (2 * c)]) hk
  calc _ ≤ L * (M ^ 2 + (2 * c) ^ 2 +
      ∑ n ∈ Finset.Ico ((k + 1) / 2) (k + 1), (1 / √((n : ℝ) + 1)) ^ 2) /
        (2 * ∑ n ∈ Finset.Ico ((k + 1) / 2) (k + 1), 1 / √((n : ℝ) + 1)) := by gcongr
    _ = L / 2 * ((M ^ 2 + (2 * c) ^ 2 +
      ∑ n ∈ Finset.Ico ((k + 1) / 2) (k + 1), (1 / √((n : ℝ) + 1)) ^ 2) /
        ∑ n ∈ Finset.Ico ((k + 1) / 2) (k + 1), 1 / √((n : ℝ) + 1)) := by ring
    _ ≤ L / 2 * (2 * (M ^ 2 + (2 * c) ^ 2 + Real.log 3) / √((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- **The number of iterations for an accuracy `ε`**, sharper than [Beck, Corollary 8.49][Beck]:
under the hypotheses of `ConvexAnalysis.IsDualSubgradientRun.partialAverage_le_of_slater` with
`c > 0`, if `k + 1 ≥ (L (M² + (2 c)² + log 3))² / (min c 1 * ε)²`, then `|f x̄ - p| ≤ ε` and
`‖(g x̄)₊‖ ≤ ε` for the average `x̄` over the last half of the iterates. [Beck] has a larger number
of iterations. -/
theorem partialAverage_le_of_le (h : IsDualSubgradientRun f g X t x l) (hf : ConvexOn ℝ X f)
    (hg : ∀ i, ConvexOn ℝ X (g i)) (ht : ∀ k, 0 ≤ t k) {L : ℝ}
    (hη₁ : ∀ n : ℕ, t n * ‖constraintVec g (x n)‖ ≤ 1 / √((n : ℝ) + 1))
    (hη₂ : ∀ n : ℕ, 1 / √((n : ℝ) + 1) ≤ L * t n) {p : ℝ}
    (hp : IsGLB (f '' {y ∈ X | ∀ i, g i y ≤ 0}) p) {z : E} (hz : z ∈ X) {β : ℝ} (hβ : 0 < β)
    (hzg : ∀ i, g i z ≤ -β) {c M : ℝ} (hc : (f z - p) / β ≤ c) (hc0 : 0 < c)
    (hM : max ‖l 0‖ (c + L / (2 * β) + 1) + 2 * c ≤ M) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hkε : (L * (M ^ 2 + (2 * c) ^ 2 + Real.log 3)) ^ 2 / (min c 1 * ε) ^ 2 ≤ k + 1) :
    |f ((Finset.Ico ((k + 1) / 2) (k + 1)).centerMass t x) - p| ≤ ε ∧
      infeasibility g ((Finset.Ico ((k + 1) / 2) (k + 1)).centerMass t x) ≤ ε := by
  obtain ⟨h1, h2⟩ := h.partialAverage_le_of_slater hf hg ht hη₁ hη₂ hp hz hβ hzg hc hM hk
  have hm : 0 < min c 1 * ε := mul_pos (lt_min hc0 one_pos) hε
  have hk0 : 0 < √((k : ℝ) + 1) := by positivity
  have h3 : L * (M ^ 2 + (2 * c) ^ 2 + Real.log 3) / √((k : ℝ) + 1) ≤ min c 1 * ε := by
    rw [div_le_iff₀ hk0]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow (min c 1 * ε), Real.sq_sqrt (by positivity), mul_comm _ ((k : ℝ) + 1)]
    exact (div_le_iff₀ (by positivity)).1 hkε
  refine ⟨(h1.trans h3).trans ?_, le_of_mul_le_mul_left ((h2.trans h3).trans ?_) hc0⟩
  · exact mul_le_of_le_one_left hε.le (min_le_right _ _)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hε.le

end IsDualSubgradientRun

/-! ### The dual values -/

/-- **The best dual value**: for steps `t k ≥ 0` and every `μ ≥ 0` with `q μ ≥ p`, some `n < N` has
`p - (‖l 0 - μ‖² + ∑ t k² ‖g (x k)‖²) / (2 ∑ t k) ≤ q (l n)` (sums over `k < N`). For a dual
solution `μ` and `p = q μ` this is the bound of the projected subgradient method
[Beck, Lemma 8.24][Beck] for `-q`; the dual function need not be finite for other multipliers. -/
theorem IsDualSubgradientRun.exists_sub_dualFunction_le (h : IsDualSubgradientRun f g X t x l)
    (ht : ∀ k, 0 ≤ t k) {p : ℝ} {μ : EuclideanSpace ℝ ι} (hμ : ∀ i, 0 ≤ μ i)
    (hμp : p ≤ dualFunction f g X μ) {N : ℕ} (hpos : 0 < ∑ n ∈ range N, t n) :
    ∃ n < N, ((p - (‖l 0 - μ‖ ^ 2 + ∑ k ∈ range N, t k ^ 2 * ‖constraintVec g (x k)‖ ^ 2) /
      (2 * ∑ k ∈ range N, t k) : ℝ) : EReal) ≤ dualFunction f g X (l n) := by
  have h1 : 2 * ∑ n ∈ range N, t n * (p - (f (x n) + ∑ i, l n i * g i (x n))) ≤
      ‖l 0 - μ‖ ^ 2 + ∑ k ∈ range N, t k ^ 2 * ‖constraintVec g (x k)‖ ^ 2 := by
    have h2 : 2 * ∑ n ∈ range N, t n * (p - (f (x n) + ∑ i, l n i * g i (x n))) -
        ∑ k ∈ range N, t k ^ 2 * ‖constraintVec g (x k)‖ ^ 2 ≤
          ‖l 0 - μ‖ ^ 2 - ‖l N - μ‖ ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_range_sub' (fun n ↦ ‖l n - μ‖ ^ 2) N]
      refine sum_le_sum fun n _ ↦ ?_
      linarith [h.norm_sub_sq_le hμ n,
        mul_le_mul_of_nonneg_left (coe_le_dualFunction_iff.1 hμp _ (h.mem n)) (ht n)]
    linarith [sq_nonneg ‖l N - μ‖]
  obtain ⟨n, hn, h3⟩ := exists_le_div_of_two_mul_sum_mul_le ht hpos h1
  refine ⟨n, hn, ?_⟩
  rw [dualFunction_eq_of_isMinOn (h.mem n) (h.isMinOn n), EReal.coe_le_coe_iff]
  linarith

/-! ### Step sizes and existence of runs -/

/-- The normalized step for `‖g (x k)‖ = r`: `a / r`, and `a / L` if `r = 0`, where `L` is a bound
on `r`. [Beck] stops the method if `r = 0`. -/
noncomputable def normalizedDualStep (L a r : ℝ) : ℝ := if r = 0 then a / L else a / r

/-- The step `s = normalizedDualStep L a r` satisfies `0 ≤ s`, `s r ≤ a` and `a ≤ L s`, the
conditions of the rates above, if `0 ≤ r ≤ L`, `0 < L` and `0 ≤ a`. -/
theorem normalizedDualStep_mul_le_and_le {L a r : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hrL : r ≤ L) :
    0 ≤ normalizedDualStep L a r ∧ normalizedDualStep L a r * r ≤ a ∧
      a ≤ L * normalizedDualStep L a r := by
  rw [normalizedDualStep]
  split_ifs with h0
  · exact ⟨by positivity, by simpa [h0], (mul_div_cancel₀ a hL.ne').ge⟩
  · have hr' : 0 < r := hr.lt_of_ne' h0
    refine ⟨by positivity, (div_mul_cancel₀ a h0).le, ?_⟩
    rw [mul_div_assoc', le_div_iff₀ hr', mul_comm]
    exact mul_le_mul_of_nonneg_right hrL ha

/-- **Runs exist**: if the Lagrangian has a minimizer on `X` for every `μ ≥ 0`, there is a run of
the dual subgradient method from every `l₀ ≥ 0` for every rule `T k (x k)` for the steps, for
example `T k y = normalizedDualStep L (1 / √(k + 1)) ‖constraintVec g y‖`. -/
theorem exists_isDualSubgradientRun
    (hX : ∀ μ : ι → ℝ, (∀ i, 0 ≤ μ i) → ∃ y ∈ X, IsMinOn (fun y ↦ f y + ∑ i, μ i * g i y) X y)
    {l₀ : EuclideanSpace ℝ ι} (hl₀ : ∀ i, 0 ≤ l₀ i) (T : ℕ → E → ℝ) :
    ∃ x l, IsDualSubgradientRun f g X (fun k ↦ T k (x k)) x l ∧ l 0 = l₀ := by
  have : Nonempty E := ⟨(hX 0 fun _ ↦ le_rfl).choose⟩
  choose! y hyX hy using hX
  let l : ℕ → EuclideanSpace ℝ ι := fun k ↦ Nat.rec l₀
    (fun k μ ↦ WithLp.toLp 2 fun i ↦ max (μ i + T k (y μ) * g i (y μ)) 0) k
  have hl : ∀ k i, 0 ≤ l k i := fun k i ↦ by
    cases k with
    | zero => exact hl₀ i
    | succ k => exact le_max_right _ _
  exact ⟨fun k ↦ y (l k), l, ⟨hl₀, fun k ↦ hyX _ (hl k), fun k ↦ hy _ (hl k), fun _ _ ↦ rfl⟩, rfl⟩

/-- On a nonempty compact `X` with continuous `f`, `g i` the Lagrangian has minimizers for all
multipliers, as `ConvexAnalysis.exists_isDualSubgradientRun` needs. -/
theorem exists_isMinOn_lagrangian_of_isCompact [TopologicalSpace E] (hX : IsCompact X)
    (hne : X.Nonempty) (hf : ContinuousOn f X) (hg : ∀ i, ContinuousOn (g i) X) (μ : ι → ℝ) :
    ∃ y ∈ X, IsMinOn (fun y ↦ f y + ∑ i, μ i * g i y) X y :=
  hX.exists_isMinOn hne
    (hf.add (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (hg i)))

/-! ### Linear programs over the simplex -/

section SimplexLP

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A linear function is minimal on the probability simplex at a unit vector** `e_j` with the
smallest coefficient `v j`. -/
theorem isMinOn_dotProduct_probabilitySimplex {v : n → ℝ} {j : n} (hj : ∀ j', v j ≤ v j') :
    IsMinOn (fun y ↦ v ⬝ᵥ y) (probabilitySimplex n) (Pi.single j 1) := fun y hy ↦ by
  show v ⬝ᵥ Pi.single j 1 ≤ v ⬝ᵥ y
  rw [dotProduct_single, mul_one]
  calc v j = ∑ j', v j * y j' := by rw [← mul_sum, hy.2, mul_one]
    _ ≤ v ⬝ᵥ y := sum_le_sum fun j' _ ↦ mul_le_mul_of_nonneg_right (hj j') (hy.1 j')

omit [DecidableEq n] in
/-- Linear functions `y ↦ c ⬝ᵥ y` are convex on convex sets. -/
theorem convexOn_dotProduct {X : Set (n → ℝ)} (hX : Convex ℝ X) (c : n → ℝ) :
    ConvexOn ℝ X fun y ↦ c ⬝ᵥ y :=
  ⟨hX, fun a _ b _ s r _ _ _ ↦ by simp [dotProduct_add]⟩

omit [Fintype ι] [DecidableEq n] in
/-- Linear constraint functions `y ↦ (A *ᵥ y) i - b i` are convex on convex sets. -/
theorem convexOn_mulVec_sub {X : Set (n → ℝ)} (hX : Convex ℝ X) (A : Matrix ι n ℝ) (b : ι → ℝ)
    (i : ι) : ConvexOn ℝ X fun y ↦ (A *ᵥ y) i - b i :=
  (convexOn_dotProduct hX (A i)).sub (concaveOn_const (b i) hX)

/-- **The dual subgradient method for a linear program over the simplex**
[Beck, Example 8.50][Beck]: for `min c ⬝ᵥ y` subject to `A y ≤ b` on the probability simplex, let
`j k` be an index of the smallest entry of `c + Aᵀ l k` and
`l (k + 1) = max (l k + t k (A e_{j k} - b)) 0`. Then the unit vectors `e_{j k}` and `l k` are a run
of the dual subgradient method. The entries of `g e_j = A e_j - b` are `A i j - b i`. -/
theorem isDualSubgradientRun_simplexLP {c : n → ℝ} {A : Matrix ι n ℝ} {b : ι → ℝ} {j : ℕ → n}
    (hl₀ : ∀ i, 0 ≤ l 0 i)
    (hj : ∀ k j', c (j k) + ((l k).ofLp ᵥ* A) (j k) ≤ c j' + ((l k).ofLp ᵥ* A) j')
    (hl : ∀ k i, l (k + 1) i = max (l k i + t k * (A i (j k) - b i)) 0) :
    IsDualSubgradientRun (fun y ↦ c ⬝ᵥ y) (fun i y ↦ (A *ᵥ y) i - b i) (probabilitySimplex n) t
      (fun k ↦ Pi.single (j k) 1) l where
  nonneg_zero := hl₀
  mem k := single_mem_probabilitySimplex _
  isMinOn k := by
    have h1 := isMinOn_dotProduct_probabilitySimplex (v := c + (l k).ofLp ᵥ* A) (hj k)
    have h2 : ∀ y : n → ℝ, c ⬝ᵥ y + ∑ i, l k i * ((A *ᵥ y) i - b i) =
        (c + (l k).ofLp ᵥ* A) ⬝ᵥ y - (l k).ofLp ⬝ᵥ b := fun y ↦ by
      rw [add_dotProduct, ← dotProduct_mulVec]
      simp only [dotProduct, mul_sub, sum_sub_distrib]
      ring
    simp only [h2]
    exact fun y hy ↦ sub_le_sub_right (h1 hy) _
  apply_succ k i := by rw [hl, mulVec_single_one]; rfl

/-- **A run for every linear program over the simplex** and every step size rule: from every
`l₀ ≥ 0` there are indices `j k` of smallest entries of `c + Aᵀ l k` and multipliers `l k` as in
`ConvexAnalysis.isDualSubgradientRun_simplexLP`, with steps `T k (j k)`. -/
theorem exists_isDualSubgradientRun_simplexLP [Nonempty n] (c : n → ℝ) (A : Matrix ι n ℝ)
    (b : ι → ℝ) {l₀ : EuclideanSpace ℝ ι} (hl₀ : ∀ i, 0 ≤ l₀ i) (T : ℕ → n → ℝ) :
    ∃ (j : ℕ → n) (l : ℕ → EuclideanSpace ℝ ι), l 0 = l₀ ∧
      IsDualSubgradientRun (fun y ↦ c ⬝ᵥ y) (fun i y ↦ (A *ᵥ y) i - b i) (probabilitySimplex n)
        (fun k ↦ T k (j k)) (fun k ↦ Pi.single (j k) 1) l := by
  choose J hJ using fun μ : EuclideanSpace ℝ ι ↦
    Finite.exists_min fun j ↦ c j + (μ.ofLp ᵥ* A) j
  let l : ℕ → EuclideanSpace ℝ ι := fun k ↦ Nat.rec l₀
    (fun k μ ↦ WithLp.toLp 2 fun i ↦ max (μ i + T k (J μ) * (A i (J μ) - b i)) 0) k
  exact ⟨fun k ↦ J (l k), l, rfl, isDualSubgradientRun_simplexLP hl₀ (fun k ↦ hJ (l k))
    fun _ _ ↦ rfl⟩

end SimplexLP

/-! ### Network utility maximization -/

section Network

open Matrix

variable {S : Type*} [Fintype S]

/-- **The dual subgradient method for network utility maximization** [Beck, Section 8.5.4][Beck]:
sources `s` send at rates `y s ∈ I s` over links `i` with capacities `b i`, where `R i s` is the
share of `y s` on link `i` (`1` if `s` uses `i`, else `0`), and the program is `max ∑ s, u s (y s)`
subject to `R y ≤ b`. If every source maximizes its utility minus the price
`u s ξ - (∑ i, l k i * R i s) * ξ` on `I s` alone, and every link changes its price by
`l (k + 1) i = max (l k i + t k ((R x k) i - b i)) 0`, this is a run of the dual subgradient
method. No concavity is needed here. -/
theorem isDualSubgradientRun_network {u : S → ℝ → ℝ} {I : S → Set ℝ} {R : Matrix ι S ℝ} {b : ι → ℝ}
    {x : ℕ → S → ℝ} (hl₀ : ∀ i, 0 ≤ l 0 i) (hxI : ∀ k s, x k s ∈ I s)
    (hx : ∀ k s, IsMaxOn (fun ξ ↦ u s ξ - (∑ i, l k i * R i s) * ξ) (I s) (x k s))
    (hl : ∀ k i, l (k + 1) i = max (l k i + t k * ((R *ᵥ x k) i - b i)) 0) :
    IsDualSubgradientRun (fun y ↦ -∑ s, u s (y s)) (fun i y ↦ (R *ᵥ y) i - b i) (univ.pi I)
      t x l where
  nonneg_zero := hl₀
  mem k s _ := hxI k s
  isMinOn k := by
    have h2 : ∀ y : S → ℝ, -∑ s, u s (y s) + ∑ i, l k i * ((R *ᵥ y) i - b i) =
        -∑ s, (u s (y s) - (∑ i, l k i * R i s) * y s) - ∑ i, l k i * b i := fun y ↦ by
      have h3 : ∑ i, l k i * (R *ᵥ y) i = ∑ s, (∑ i, l k i * R i s) * y s := by
        simp only [mulVec, dotProduct, mul_sum, sum_mul]
        rw [sum_comm]
        simp only [mul_assoc]
      simp only [mul_sub, sum_sub_distrib, h3]
      ring
    simp only [h2]
    exact fun y hy ↦ sub_le_sub_right (neg_le_neg (sum_le_sum fun s _ ↦ hx k s (hy s trivial))) _
  apply_succ := hl

end Network

end ConvexAnalysis
