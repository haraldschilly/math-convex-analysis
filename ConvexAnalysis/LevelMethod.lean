/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Algorithms
public import ConvexAnalysis.CuttingPlaneModel
public import ConvexAnalysis.NonsmoothLowerBound

/-!
# The level method

The level method of Lemaréchal, Nemirovskii and Nesterov minimizes a convex function `f` on a
bounded convex set `Q` with the cutting plane model of `f`. Instead of the minimizer of the model,
as in Kelley's method, the next test point is the projection of the current one onto a level set of
the model, whose level lies between the minimal value of the model and the record value. This file
proves its complexity bound: the gap between these two values is at most `ε` after
`O(M² D² / ε²)` iterations, where `D` bounds the diameter of `Q` and `M` the subgradients. The
bound does not depend on the dimension, and as long as the number of test points is at most the
dimension, no method whose test points stay in the span of the subgradients has a better order
(`ConvexAnalysis.NonsmoothLowerBound.exists_forall_le_sub_of_orthonormal`).

## Main definitions

* `ConvexAnalysis.CuttingPlaneModel.level f x g Q α k`: the level `(1 - α) f̂ + α f_rec` with the
  minimal value `f̂` of the model of the first `k + 1` test points and the record value `f_rec`.
* `ConvexAnalysis.CuttingPlaneModel.levelSet f x g Q α k`: the points of `Q` at which this model is
  at most the level.
* `ConvexAnalysis.IsLevelRun f Q α x g`: a run of the **level method** [Nesterov,
  (3.3.3)][Nesterov], without the stopping test.

## Main statements

The runs are for a parameter `0 < α < 1` on a bounded convex set `Q`; `D` bounds the distances
between points of `Q` and `M` the norms of the subgradients up to the iteration in question. The gap
is `ConvexAnalysis.CuttingPlaneModel.gap`.

* `ConvexAnalysis.exists_isLevelRun`: runs exist from every starting point of a bounded complete
  convex set `Q`, if every point of `Q` has a subgradient of `f + ι_Q`.
* `ConvexAnalysis.CuttingPlaneModel.minValue_le_level`: **[Nesterov, Lemma 3.3.1][Nesterov]**.
* `ConvexAnalysis.IsLevelRun.mul_gap_le`: **[Nesterov, Lemma 3.3.2][Nesterov]**, the steps are long,
  `(1 - α) gap k ≤ M ‖x (k + 1) - x k‖`.
* `ConvexAnalysis.IsLevelRun.mul_sq_le_of_isMinOn`, `ConvexAnalysis.IsLevelRun.mul_sq_le_of_lt`:
  **[Nesterov, Lemma 3.3.3][Nesterov]**, a bound for the number of iterations in which the gap
  shrinks by at most the factor `1 - α`.
* `ConvexAnalysis.IsLevelRun.add_one_mul_sq_gap_le`: the rate
  `(k + 1) α (1 - α)² (2 - α) (gap k)² ≤ M² D²`.
* `ConvexAnalysis.IsLevelRun.gap_le_of_le`, `ConvexAnalysis.IsLevelRun.exists_gap_le`:
  **[Nesterov, Theorem 3.3.1][Nesterov]**, the gap is at most `ε` after `k + 1` test points, if
  `k + 1 ≥ M² D² / (ε² α (1 - α)² (2 - α))`, and then the record value is within `ε` of the infimum
  of `f` on `Q` (`ConvexAnalysis.IsLevelRun.bestValue_sub_le_of_le`).
* `ConvexAnalysis.IsLevelRun.tendsto_gap`, `ConvexAnalysis.IsLevelRun.tendsto_bestValue`,
  `ConvexAnalysis.IsLevelRun.tendsto_minValue`: **convergence** of the gap to `0` and of the record
  values and the minimal values of the models to the infimum of `f` on `Q`.
* `ConvexAnalysis.levelConstant_le`, `ConvexAnalysis.levelConstant_eq`: `α (1 - α)² (2 - α)` is at
  most `1 / 4`, with equality on `(0, 1)` at `α = 1 / (2 + √2)`;
  `ConvexAnalysis.IsLevelRun.gap_le_two_mul_div_sqrt`: for this `α` the gap is at most
  `2 M D / √(k + 1)`.
* `ConvexAnalysis.NonsmoothLowerBound.exists_forall_isLevelRun`: **the order is optimal**. With
  `k + 1` orthonormal vectors there is a function for which the record value of the level method on
  the ball `Q = B(x0, R)` after `k + 1` test points exceeds the minimum by at least
  `M R / (2 (2 + √(k + 1)))`, while for the best `α` the gap is at most `4 M R / √(k + 1)`, and at
  most `8 + 16 / √(k + 1) ≤ 24` times the error of the record value.

## Implementation notes

* `Q` need not be compact, nor the space complete, in the complexity bound: the minimal value of the
  model is an infimum, and the proof of the theorem needs only a point at which the model is
  slightly larger. A minimizer of the model is used in one form of Lemma 3.3.3,
  `ConvexAnalysis.IsLevelRun.mul_sq_le_of_isMinOn`; the other form has a strict inequality in the
  hypothesis instead. Completeness of `Q` is used for the existence of the projections.
* The level set is never empty for bounded `Q` and `0 < α`
  (`ConvexAnalysis.CuttingPlaneModel.levelSet_nonempty`), also when the gap is `0`: then it contains
  the best test point.
* The runs are infinite. The method of the book stops when the gap is at most `ε`. In a Hilbert
  space with bounded closed convex `Q` a stopped run can be continued, and the bounds after `k + 1`
  test points use the subgradients `g 0, …, g k` only.
* The proof of [Nesterov, Theorem 3.3.1][Nesterov] divides the iterations, from the last one
  backwards, into groups in which the gap changes by at most the factor `1 / (1 - α)`, and sums a
  geometric series. In the printed inequality between the groups the gap with index `k(j) + 1`
  has to be the one with index `k(j) - 1 = p(j + 1)`. Here the same argument is an induction on the
  last iteration. The sum of the group sizes is the number `N + 1` of indices, which
  the last display of the proof calls `N`; this does no harm.
* With `B = M² D² / (ε² α (1 - α)² (2 - α))`, the count of [Nesterov, Theorem 3.3.1][Nesterov] is
  `⌊B⌋ + 1` iterations, that is a stop at an index `k ≤ ⌊B⌋`.
  `ConvexAnalysis.IsLevelRun.exists_gap_le` has `k ≤ ⌈B⌉ - 1`, the same number except for positive
  integers `B`, where it is one less.
* The bound `M` is a bound of the subgradients of the run, in place of the maximum of the norms of
  all subgradients on `Q`. For the lower bound, `f` is `M`-Lipschitz on `B(x0, 2R)`, which bounds
  the subgradients of `f` on `B(x0, R)`.
* The level method keeps the test points in `x 0` plus the span of the subgradients when `Q` is a
  ball around `x 0` (`ConvexAnalysis.IsLevelRun.sub_mem_span`), so that
  [Nesterov, Theorem 3.2.1][Nesterov] applies.
* Constrained problems [Nesterov, Section 3.3.4][Nesterov] and bundle methods are not treated.
  **Mathlib** has no level method, nor has an open pull request (searched in December 2026 for
  Kelley, cutting plane, level method, bundle method). ReasBook (branch `v4.30.0`) has
  [Nesterov, Lemmas 3.3.1–3.3.3][Nesterov] and the iteration bound of
  [Nesterov, Theorem 3.3.1][Nesterov] with the length of the blocks of iterations as a hypothesis,
  and also lemmas on the constrained level method. Nothing is adapted.

## References

* [Y. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Section
  3.3.3.
* [C. Lemaréchal, A. Nemirovskii, Y. Nesterov, *New variants of bundle
  methods*][LemarechalNemirovskiiNesterov1995], Math. Program. 69 (1995), 111–147.

## Tags

level method, bundle method, cutting plane, nonsmooth optimization, complexity bound
-/

@[expose] public section

open Set Filter Topology Metric Finset Bornology
open scoped InnerProductSpace NNReal

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace CuttingPlaneModel

/-! ### Levels and level sets of the model -/

/-- The **level** `(1 - α) f̂ + α f_rec` between the minimal value `f̂` of the model on `Q` and the
record value `f_rec`. -/
noncomputable def level (f : E → ℝ) (x g : ℕ → E) (Q : Set E) (α : ℝ) (k : ℕ) : ℝ :=
  (1 - α) * minValue f x g Q k + α * bestValue f x k

/-- The **level set** of the model: the points of `Q` at which it is at most the level. -/
def levelSet (f : E → ℝ) (x g : ℕ → E) (Q : Set E) (α : ℝ) (k : ℕ) : Set E :=
  {z ∈ Q | model f x g k z ≤ level f x g Q α k}

variable {f : E → ℝ} {x g : ℕ → E} {Q : Set E} {α : ℝ} {k p i : ℕ}

/-- The level is the record value minus the part `1 - α` of the gap. -/
theorem level_eq_bestValue_sub :
    level f x g Q α k = bestValue f x k - (1 - α) * gap f x g Q k := by
  rw [level, gap]
  ring

/-- The level is the minimal value of the model plus the part `α` of the gap. -/
theorem level_eq_minValue_add :
    level f x g Q α k = minValue f x g Q k + α * gap f x g Q k := by
  rw [level, gap]
  ring

/-- The level set depends only on the first `k + 1` test points and subgradients. -/
theorem levelSet_congr {y h : ℕ → E} (hx : ∀ i ≤ k, x i = y i) (hg : ∀ i ≤ k, g i = h i) :
    levelSet f x g Q α k = levelSet f y h Q α k := by
  rw [levelSet, levelSet, level, level, model_congr hx hg, minValue_congr hx hg,
    bestValue_congr hx]

/-- The level set is convex for convex `Q`. -/
theorem convex_levelSet (hQ : Convex ℝ Q) : Convex ℝ (levelSet f x g Q α k) :=
  ((convexOn_model f x g k).subset (subset_univ _) hQ).convex_le _

/-- The level set is complete for complete `Q`. -/
theorem isComplete_levelSet (hQ : IsComplete Q) : IsComplete (levelSet f x g Q α k) :=
  hQ.of_isClosed_subset
    (hQ.isClosed.inter (isClosed_le (continuous_model f x g k) continuous_const)) fun _ h ↦ h.1

/-- **The level set is nonempty** if the model is bounded below on `Q` and `0 < α`. If the gap is
`0`, it contains the best test point. -/
theorem levelSet_nonempty (hb : BddBelow (model f x g k '' Q))
    (hg : ∀ i ≤ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (g i) (x i))
    (hα : 0 < α) : (levelSet f x g Q α k).Nonempty := by
  obtain ⟨i, hi, hrec⟩ := exists_le_and_apply_eq_bestValue f x k
  have hiQ : x i ∈ Q := (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hg i hi)).1
  rcases (gap_nonneg hb hg).eq_or_lt with h0 | hpos
  · refine ⟨x i, hiQ, ?_⟩
    rw [model_apply hg hi, level_eq_bestValue_sub, ← h0, ← hrec]
    simp
  · have hlt : sInf (model f x g k '' Q) < level f x g Q α k := by
      rw [level_eq_minValue_add]
      exact lt_add_of_pos_right _ (mul_pos hα hpos)
    obtain ⟨_, ⟨z, hz, rfl⟩, hzl⟩ := exists_lt_of_csInf_lt (⟨_, mem_image_of_mem _ hiQ⟩) hlt
    exact ⟨z, hz, hzl.le⟩

/-- The level set lies in the localization set of the test points, the part of `Q` that no cut
`⟪g i, z - x i⟫ ≤ 0` removes, if the gap is nonnegative and `α ≤ 1`. -/
theorem levelSet_subset_localizationSet (h0 : 0 ≤ gap f x g Q k) (hα : α ≤ 1) :
    levelSet f x g Q α k ⊆ localizationSet Q x g (Finset.range (k + 1)) := by
  refine fun z hz ↦ ⟨hz.1, fun i hi ↦ ?_⟩
  have hi : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 := (linearizationCut_le_model hi z).trans hz.2
  have h2 := bestValue_le (f := f) (x := x) hi
  have h3 := mul_nonneg (sub_nonneg.2 hα) h0
  rw [level_eq_bestValue_sub, linearizationCut] at h1
  rw [← neg_sub z (x i), inner_neg_right]
  linarith

/-- **[Nesterov, Lemma 3.3.1][Nesterov]**: if the gap at iteration `p` is still at least the part
`1 - α` of the gap at iteration `k ≤ p`, then the levels of the iterations `i` in between are at
least the minimal value of the last model. -/
theorem minValue_le_level (hne : Q.Nonempty) (hb : BddBelow (model f x g k '' Q)) (hα : α ≤ 1)
    (hgap : (1 - α) * gap f x g Q k ≤ gap f x g Q p) (hki : k ≤ i) (hip : i ≤ p) :
    minValue f x g Q p ≤ level f x g Q α i := by
  have h1 := mul_le_mul_of_nonneg_left (gap_le_gap hne hb hki) (sub_nonneg.2 hα)
  have h2 := antitone_bestValue f x hip
  have h3 : gap f x g Q p = bestValue f x p - minValue f x g Q p := rfl
  rw [level_eq_bestValue_sub]
  linarith

end CuttingPlaneModel

open CuttingPlaneModel

/-! ### The level method -/

/-- A run of the **level method** [Nesterov, (3.3.3)][Nesterov] for `f` on `Q` with parameter `α`,
without the stopping test: `g k` is a subgradient of `f + ι_Q` at `x k` (so `x k ∈ Q`), and
`x (k + 1)` is the nearest point to `x k` in the level set of the model of the first `k + 1` test
points. The predicate describes the method only if the models are bounded below on `Q`, for example
for bounded `Q`, and `0 < α`: then the level sets are nonempty
(`ConvexAnalysis.CuttingPlaneModel.levelSet_nonempty`), while for an empty level set `isProxAt` says
nothing. -/
structure IsLevelRun (f : E → ℝ) (Q : Set E) (α : ℝ) (x g : ℕ → E) : Prop where
  /-- `g k` is a subgradient of `f + ι_Q` at the test point `x k`. -/
  hasSubgradientAt (k : ℕ) :
    HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (g k) (x k)
  /-- The next test point is the projection of `x k` onto the level set. -/
  isProxAt (k : ℕ) : IsProxAt (convexIndicator (levelSet f x g Q α k)) (x (k + 1)) (x k)

variable {f : E → ℝ} {x g : ℕ → E} {Q : Set E} {α : ℝ} {k p i : ℕ} {z : E} {M D ε : ℝ}

/-- **The level method has a run** from every starting point of a bounded complete convex set `Q`
(in a Hilbert space, a bounded closed convex set), for every oracle `G` that returns a subgradient
of `f + ι_Q` at each point of `Q`. -/
theorem exists_isLevelRun (hQ : IsBounded Q) (hcomp : IsComplete Q) (hc : Convex ℝ Q) (hα : 0 < α)
    {G : E → E}
    (hG : ∀ y ∈ Q, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (G y) y)
    {x₀ : E} (hx₀ : x₀ ∈ Q) : ∃ x : ℕ → E, x 0 = x₀ ∧ IsLevelRun f Q α x (G ∘ x) := by
  obtain ⟨x, h0, hxQ, hx⟩ := exists_seq_of_forall_exists_of_congr (Q := Q)
    (R := fun k x p ↦ IsProxAt (convexIndicator (levelSet f x (G ∘ x) Q α k)) p (x k))
    (fun k x y p hxy h ↦ by
      rwa [← levelSet_congr (g := G ∘ x) (h := G ∘ y) hxy fun i hi ↦ congrArg G (hxy i hi),
        ← hxy k le_rfl])
    (fun k x hxQ ↦ by
      have hne := levelSet_nonempty (bddBelow_model_image hQ f x (G ∘ x) k)
        (fun i hi ↦ hG _ (hxQ i hi)) hα
      obtain ⟨p, hp⟩ := exists_isProxAt_convexIndicator hne (isComplete_levelSet hcomp)
        (convex_levelSet hc) (x k)
      exact ⟨p, ((isProxAt_convexIndicator_iff hne).1 hp).1.1, hp⟩) hx₀
  exact ⟨x, h0, fun k ↦ hG _ (hxQ k), hx⟩

omit [InnerProductSpace ℝ E] in
/-- A set with bounded distances is bounded. -/
private theorem isBounded_of_forall_norm_sub_le (hD : ∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D) :
    IsBounded Q :=
  Metric.isBounded_iff.2 ⟨D, fun y hy z hz ↦ (dist_eq_norm y z).trans_le (hD y hy z hz)⟩

namespace IsLevelRun

/-- The test points lie in `Q`. -/
theorem mem (h : IsLevelRun f Q α x g) (k : ℕ) : x k ∈ Q :=
  (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (h.hasSubgradientAt k)).1

/-- The gap is nonnegative if the model is bounded below on `Q`. -/
theorem gap_nonneg (h : IsLevelRun f Q α x g) (hb : BddBelow (model f x g k '' Q)) :
    0 ≤ gap f x g Q k :=
  CuttingPlaneModel.gap_nonneg hb fun i _ ↦ h.hasSubgradientAt i

/-- The next test point lies in the level set, if the model is bounded below on `Q`. -/
theorem succ_mem_levelSet (h : IsLevelRun f Q α x g) (hb : BddBelow (model f x g k '' Q))
    (hα : 0 < α) : x (k + 1) ∈ levelSet f x g Q α k :=
  ((isProxAt_convexIndicator_iff (levelSet_nonempty hb
    (fun i _ ↦ h.hasSubgradientAt i) hα)).1 (h.isProxAt k)).1

/-- **[Nesterov, Lemma 3.3.2][Nesterov]**: the steps are long as long as the gap is large,
`(1 - α) gap k ≤ M ‖x (k + 1) - x k‖` if `‖g k‖ ≤ M` and the model is bounded below on `Q`. -/
theorem mul_gap_le (h : IsLevelRun f Q α x g) (hb : BddBelow (model f x g k '' Q)) (hα : 0 < α)
    (hM : ‖g k‖ ≤ M) :
    (1 - α) * gap f x g Q k ≤ M * ‖x (k + 1) - x k‖ := by
  have h1 := (linearizationCut_le_model le_rfl _).trans (h.succ_mem_levelSet hb hα).2
  have h2 := bestValue_le (f := f) (x := x) (le_refl k)
  have h3 := neg_le_of_abs_le (abs_real_inner_le_norm (g k) (x (k + 1) - x k))
  have h4 := mul_le_mul_of_nonneg_right hM (norm_nonneg (x (k + 1) - x k))
  rw [level_eq_bestValue_sub, linearizationCut] at h1
  linarith

/-- The distances to a point `z` that belongs to all level sets of the iterations `k, …, k + n - 1`
decrease: `n ((1 - α) δ)² + M² ‖x (k + n) - z‖² ≤ M² ‖x k - z‖²`, if the gaps are at least `δ ≥ 0`
and the subgradients at most `M`, and the model of iteration `k` is bounded below on `Q`. -/
theorem mul_sq_add_le (h : IsLevelRun f Q α x g) (hb : BddBelow (model f x g k '' Q))
    (hc : Convex ℝ Q) (hα : 0 < α) (hα1 : α ≤ 1) {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ i, k ≤ i → i < k + n → δ ≤ gap f x g Q i)
    (hM : ∀ i, k ≤ i → i < k + n → ‖g i‖ ≤ M)
    (hz : ∀ i, k ≤ i → i < k + n → z ∈ levelSet f x g Q α i) :
    n * ((1 - α) * δ) ^ 2 + M ^ 2 * ‖x (k + n) - z‖ ^ 2 ≤ M ^ 2 * ‖x k - z‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (fun i h1 h2 ↦ hgap i h1 (by omega)) (fun i h1 h2 ↦ hM i h1 (by omega))
      fun i h1 h2 ↦ hz i h1 (by omega)
    have hkn : k + n < k + (n + 1) := by omega
    have h1 := (mul_le_mul_of_nonneg_left (hgap (k + n) (by omega) hkn) (sub_nonneg.2 hα1)).trans
      (h.mul_gap_le (bddBelow_model_image_mono hb (by omega)) hα (hM (k + n) (by omega) hkn))
    have h2 := IsProxAt.norm_sub_sq_add_norm_sub_sq_le_of_convex (convex_levelSet hc)
      (h.isProxAt (k + n)) (hz (k + n) (by omega) hkn)
    have h3 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hα1) hδ) h1 2
    rw [mul_pow M] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
    push_cast
    rw [← add_assoc k n 1]
    linarith

/-- The number of iterations `k, …, p` whose level sets have a common point `z`. -/
private theorem mul_sq_le_of_forall_mem (h : IsLevelRun f Q α x g)
    (hc : Convex ℝ Q) (hα : 0 < α) (hα1 : α ≤ 1) (hkp : k ≤ p)
    (hM : ∀ i, k ≤ i → i ≤ p → ‖g i‖ ≤ M) (hD : ∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D)
    (hz : ∀ i, k ≤ i → i ≤ p → z ∈ levelSet f x g Q α i) :
    ((p : ℝ) + 1 - k) * ((1 - α) * gap f x g Q p) ^ 2 ≤ (M * D) ^ 2 := by
  have hb := bddBelow_model_image (isBounded_of_forall_norm_sub_le hD) f x g
  have h1 := h.mul_sq_add_le (k := k) (n := p + 1 - k) (z := z) (M := M) (hb k) hc hα hα1
    (h.gap_nonneg (hb p))
    (fun i _ hi ↦ gap_le_gap ⟨_, h.mem 0⟩ (hb i) (by omega))
    (fun i h1 h2 ↦ hM i h1 (by omega)) fun i h1 h2 ↦ hz i h1 (by omega)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hD _ (h.mem k) z (hz k le_rfl hkp).1) 2
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
  have h4 : 0 ≤ M ^ 2 * ‖x (k + (p + 1 - k)) - z‖ ^ 2 := by positivity
  rw [Nat.cast_sub (by omega)] at h1
  push_cast at h1
  rw [mul_pow M]
  linarith

/-- **[Nesterov, Lemma 3.3.3][Nesterov]**, if the last model has a minimizer on `Q`: if the gap at
iteration `p` is still at least the part `1 - α` of the gap at iteration `k ≤ p`, then
`(p + 1 - k) (1 - α)² (gap p)² ≤ M² D²`. A minimizer exists if `Q` is compact, or closed in a
Hilbert space (`ConvexAnalysis.CuttingPlaneModel.exists_isMinOn_model`). -/
theorem mul_sq_le_of_isMinOn (h : IsLevelRun f Q α x g) (hc : Convex ℝ Q)
    (hα : 0 < α) (hα1 : α ≤ 1) (hkp : k ≤ p) (hM : ∀ i, k ≤ i → i ≤ p → ‖g i‖ ≤ M)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D) (hzQ : z ∈ Q) (hz : IsMinOn (model f x g p) Q z)
    (hgap : (1 - α) * gap f x g Q k ≤ gap f x g Q p) :
    ((p : ℝ) + 1 - k) * ((1 - α) * gap f x g Q p) ^ 2 ≤ (M * D) ^ 2 :=
  h.mul_sq_le_of_forall_mem hc hα hα1 hkp hM hD fun _ h1 h2 ↦ ⟨hzQ, (model_mono h2 z).trans
    ((minValue_eq hzQ hz).ge.trans
      (minValue_le_level ⟨z, hzQ⟩
        (bddBelow_model_image (isBounded_of_forall_norm_sub_le hD) f x g k) hα1 hgap h1 h2))⟩

/-- **[Nesterov, Lemma 3.3.3][Nesterov]** without a minimizer of the model: if the gap at iteration
`p` is larger than the part `1 - α` of the gap at iteration `k ≤ p`, then
`(p + 1 - k) (1 - α)² (gap p)² ≤ M² D²`. -/
theorem mul_sq_le_of_lt (h : IsLevelRun f Q α x g) (hc : Convex ℝ Q)
    (hα : 0 < α) (hα1 : α ≤ 1) (hkp : k ≤ p) (hM : ∀ i, k ≤ i → i ≤ p → ‖g i‖ ≤ M)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D)
    (hgap : (1 - α) * gap f x g Q k < gap f x g Q p) :
    ((p : ℝ) + 1 - k) * ((1 - α) * gap f x g Q p) ^ 2 ≤ (M * D) ^ 2 := by
  have hne : Q.Nonempty := ⟨_, h.mem 0⟩
  -- a point at which the last model exceeds its infimum by less than the slack in `hgap`
  have hlt : sInf (model f x g p '' Q) <
      bestValue f x p - (1 - α) * gap f x g Q k := by
    have : gap f x g Q p = bestValue f x p - sInf (model f x g p '' Q) := rfl
    linarith
  obtain ⟨_, ⟨z, hzQ, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (hne.image _) hlt
  refine h.mul_sq_le_of_forall_mem hc hα hα1 hkp hM hD fun i h1 h2 ↦
    ⟨hzQ, (model_mono h2 z).trans (hz.le.trans ?_)⟩
  rw [level_eq_bestValue_sub]
  exact sub_le_sub (antitone_bestValue f x h2) (mul_le_mul_of_nonneg_left
    (gap_le_gap hne (bddBelow_model_image (isBounded_of_forall_norm_sub_le hD) f x g k) h1)
    (sub_nonneg.2 hα1))

/-- **The rate of the level method**: `(k + 1) α (1 - α)² (2 - α) (gap k)² ≤ M² D²`, if the
subgradients up to iteration `k` are bounded by `M` and the distances in `Q` by `D`. -/
theorem add_one_mul_sq_gap_le (h : IsLevelRun f Q α x g) (hc : Convex ℝ Q)
    (hα : 0 < α) (hα1 : α < 1) (hM : ∀ i ≤ k, ‖g i‖ ≤ M) (hD : ∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D) :
    ((k : ℝ) + 1) * (α * (1 - α) ^ 2 * (2 - α)) * gap f x g Q k ^ 2 ≤ (M * D) ^ 2 := by
  classical
  induction k using Nat.strong_induction_on with
  | _ p ih =>
  have hq : 0 < 1 - α := sub_pos.2 hα1
  rcases (h.gap_nonneg (k := p)
    (bddBelow_model_image (isBounded_of_forall_norm_sub_le hD) f x g p)).eq_or_lt with h0 | hpos
  · rw [← h0]
    simpa using sq_nonneg (M * D)
  -- the first iteration `k` of the last group
  have hex : ∃ k, (1 - α) * gap f x g Q k < gap f x g Q p :=
    ⟨p, by nlinarith⟩
  have hkp : Nat.find hex ≤ p := Nat.find_min' hex (by nlinarith)
  have hlast := h.mul_sq_le_of_lt hc hα hα1.le hkp (fun i _ hi ↦ hM i hi) hD (Nat.find_spec hex)
  rcases hk : Nat.find hex with _ | k
  · rw [hk] at hlast
    have h1 : α * (2 - α) ≤ 1 := by nlinarith [sq_nonneg (1 - α)]
    have h2 : 0 ≤ ((p : ℝ) + 1) * ((1 - α) * gap f x g Q p) ^ 2 := by positivity
    push_cast at hlast
    nlinarith
  · have hkp' : k < p := by omega
    have hnot := not_lt.1 (Nat.find_min hex (m := k) (by omega))
    have hprev := ih k hkp' fun i hi ↦ hM i (by omega)
    rw [hk] at hlast
    push_cast at hlast
    -- the earlier groups contribute the part `(1 - α)²` of the bound
    have h1 : gap f x g Q p ^ 2 ≤ (1 - α) ^ 2 * gap f x g Q k ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hpos.le hnot 2
    have hc0 : 0 ≤ ((k : ℝ) + 1) * (α * (1 - α) ^ 2 * (2 - α)) := by
      have : 0 < 2 - α := by linarith
      positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hc0
    have h3 := mul_le_mul_of_nonneg_left hprev (sq_nonneg (1 - α))
    have h4 := mul_le_mul_of_nonneg_left hlast (show 0 ≤ α * (2 - α) by nlinarith)
    linarith [show (1 - α) ^ 2 * (M * D) ^ 2 + α * (2 - α) * (M * D) ^ 2 = (M * D) ^ 2 by ring,
      show ((p : ℝ) + 1) * (α * (1 - α) ^ 2 * (2 - α)) * gap f x g Q p ^ 2 =
        ((k : ℝ) + 1) * (α * (1 - α) ^ 2 * (2 - α)) * gap f x g Q p ^ 2 +
        α * (2 - α) * (((p : ℝ) + 1 - (k + 1)) * ((1 - α) * gap f x g Q p) ^ 2) by ring]

/-- **Complexity of the level method** [Nesterov, Theorem 3.3.1][Nesterov]: the gap is at most
`ε > 0` after `k + 1` test points, if `k + 1 ≥ M² D² / (ε² α (1 - α)² (2 - α))`. -/
theorem gap_le_of_le (h : IsLevelRun f Q α x g) (hc : Convex ℝ Q)
    (hα : 0 < α) (hα1 : α < 1) (hM : ∀ i ≤ k, ‖g i‖ ≤ M) (hD : ∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D)
    (hε : 0 < ε) (hk : M ^ 2 * D ^ 2 / (ε ^ 2 * α * (1 - α) ^ 2 * (2 - α)) ≤ k + 1) :
    gap f x g Q k ≤ ε := by
  have h1 := h.add_one_mul_sq_gap_le hc hα hα1 hM hD
  have hq : 0 < 1 - α := sub_pos.2 hα1
  have hq2 : 0 < 2 - α := by linarith
  rw [div_le_iff₀ (by positivity)] at hk
  by_contra! hlt
  have h2 := pow_lt_pow_left₀ hlt hε.le two_ne_zero
  have h3 := mul_lt_mul_of_pos_left h2
    (show 0 < ((k : ℝ) + 1) * (α * (1 - α) ^ 2 * (2 - α)) by positivity)
  nlinarith

/-- **[Nesterov, Theorem 3.3.1][Nesterov]**: with `B = M² D² / (ε² α (1 - α)² (2 - α))`, the
stopping test `gap k ≤ ε` of the level method holds for some `k ≤ ⌈B⌉ - 1`, that is after at most
`⌈B⌉` test points (one for `B = 0`). The count of the book is `⌊B⌋ + 1`, which is the same unless
`B` is a positive integer. -/
theorem exists_gap_le (h : IsLevelRun f Q α x g) (hc : Convex ℝ Q) (hα : 0 < α) (hα1 : α < 1)
    (hM : ∀ i ≤ ⌈M ^ 2 * D ^ 2 / (ε ^ 2 * α * (1 - α) ^ 2 * (2 - α))⌉₊ - 1, ‖g i‖ ≤ M)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D) (hε : 0 < ε) :
    ∃ k ≤ ⌈M ^ 2 * D ^ 2 / (ε ^ 2 * α * (1 - α) ^ 2 * (2 - α))⌉₊ - 1, gap f x g Q k ≤ ε :=
  ⟨_, le_rfl, h.gap_le_of_le hc hα hα1 hM hD hε
    ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_of_sub_le le_rfl))⟩

/-- **The record value is `ε`-optimal** after `k + 1 ≥ M² D² / (ε² α (1 - α)² (2 - α))` test points
of the level method: it exceeds `f z` by at most `ε`, for every `z ∈ Q`. -/
theorem bestValue_sub_le_of_le (h : IsLevelRun f Q α x g) (hc : Convex ℝ Q)
    (hα : 0 < α) (hα1 : α < 1) (hM : ∀ i ≤ k, ‖g i‖ ≤ M) (hD : ∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D)
    (hε : 0 < ε) (hk : M ^ 2 * D ^ 2 / (ε ^ 2 * α * (1 - α) ^ 2 * (2 - α)) ≤ k + 1)
    (hz : z ∈ Q) : bestValue f x k - f z ≤ ε :=
  (bestValue_sub_le_gap (bddBelow_model_image (isBounded_of_forall_norm_sub_le hD) f x g k)
    (fun i _ ↦ h.hasSubgradientAt i) hz).trans (h.gap_le_of_le hc hα hα1 hM hD hε hk)

/-- **Convergence of the level method**: on a bounded convex set the gap tends to `0`, if the
subgradients of the run are bounded. -/
theorem tendsto_gap (h : IsLevelRun f Q α x g) (hQ : IsBounded Q) (hc : Convex ℝ Q)
    (hα : 0 < α) (hα1 : α < 1) (hM : ∀ i, ‖g i‖ ≤ M) :
    Tendsto (gap f x g Q) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt
    (M ^ 2 * diam Q ^ 2 / ((ε / 2) ^ 2 * α * (1 - α) ^ 2 * (2 - α)))
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.gap_nonneg (bddBelow_model_image hQ f x g k))]
  have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
  refine (h.gap_le_of_le hc hα hα1 (fun i _ ↦ hM i) (D := diam Q)
    (fun y hy z hz ↦ ?_) (half_pos hε) (by linarith)).trans_lt (half_lt_self hε)
  rw [← dist_eq_norm]
  exact dist_le_diam_of_mem hQ hy hz

/-- **Convergence of the level method**: under the hypotheses of
`ConvexAnalysis.IsLevelRun.tendsto_gap`, the record values tend to the infimum of `f` on `Q`. -/
theorem tendsto_bestValue (h : IsLevelRun f Q α x g) (hQ : IsBounded Q) (hc : Convex ℝ Q)
    (hα : 0 < α) (hα1 : α < 1) (hM : ∀ i, ‖g i‖ ≤ M) :
    Tendsto (bestValue f x) atTop (𝓝 (sInf (f '' Q))) :=
  tendsto_bestValue_of_tendsto_gap (bddBelow_model_image hQ f x g) h.hasSubgradientAt
    (h.tendsto_gap hQ hc hα hα1 hM)

/-- Under the hypotheses of `ConvexAnalysis.IsLevelRun.tendsto_gap`, the minimal values of the
models tend to the infimum of `f` on `Q`. -/
theorem tendsto_minValue (h : IsLevelRun f Q α x g) (hQ : IsBounded Q) (hc : Convex ℝ Q)
    (hα : 0 < α) (hα1 : α < 1) (hM : ∀ i, ‖g i‖ ≤ M) :
    Tendsto (minValue f x g Q) atTop (𝓝 (sInf (f '' Q))) :=
  tendsto_minValue_of_tendsto_gap (bddBelow_model_image hQ f x g) h.hasSubgradientAt
    (h.tendsto_gap hQ hc hα hα1 hM)

end IsLevelRun

/-! ### The best parameter -/

/-- The constant `α (1 - α)² (2 - α)` of the level method is at most `1 / 4`, for every `α`. -/
theorem levelConstant_le (α : ℝ) : α * (1 - α) ^ 2 * (2 - α) ≤ 1 / 4 := by
  nlinarith [sq_nonneg ((1 - α) ^ 2 - 1 / 2)]

/-- For `α = 1 / (2 + √2)` the constant `α (1 - α)² (2 - α)` has its maximal value `1 / 4`. -/
theorem levelConstant_eq :
    (1 / (2 + √2)) * (1 - 1 / (2 + √2)) ^ 2 * (2 - 1 / (2 + √2)) = (1 / 4 : ℝ) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (1 : ℝ) / (2 + √2) = 1 - √2 / 2 := by
    rw [div_eq_iff (by positivity)]
    nlinarith
  rw [h3]
  linear_combination (1 / 4 - √2 ^ 2 / 16 - 1 / 8 : ℝ) * h2

/-- **The level method with the best parameter** `α = 1 / (2 + √2)`: the gap after `k + 1` test
points is at most `2 M D / √(k + 1)`, so at most `ε` for `k + 1 ≥ 4 M² D² / ε²`
(after [Nesterov, Theorem 3.3.1][Nesterov]). -/
theorem IsLevelRun.gap_le_two_mul_div_sqrt (h : IsLevelRun f Q (1 / (2 + √2)) x g)
    (hc : Convex ℝ Q) (hM : ∀ i ≤ k, ‖g i‖ ≤ M)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D) : gap f x g Q k ≤ 2 * (M * D) / √(k + 1) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 k.zero_le)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD _ (h.mem 0) _ (h.mem 0))
  have hs : 0 < √((k : ℝ) + 1) := by positivity
  have h1 := h.add_one_mul_sq_gap_le hc (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith [Real.sqrt_nonneg 2])) hM hD
  rw [levelConstant_eq] at h1
  rw [le_div_iff₀ hs]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

/-! ### Optimality of the order -/

/-- If `Q` is a ball around the starting point, **the level method stays in the span of the
subgradients**: `x k - x 0` lies in the span of `g 0, …, g (k - 1)`. -/
theorem IsLevelRun.sub_mem_span {c : E} {R : ℝ} (h : IsLevelRun f (closedBall c R) α x g)
    (hα : 0 < α) (hc : x 0 = c) (k : ℕ) :
    x k - c ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ g j) := by
  induction k with
  | zero => simp [hc]
  | succ k ih =>
    set S := Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ g j) with hS
    have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hgS : ∀ i ≤ k, g i ∈ S := fun i hi ↦
      Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
    have hkS : x k - c ∈ S := by
      refine Submodule.span_mono ?_ ih
      rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, rfl⟩
    have hmem := h.succ_mem_levelSet (bddBelow_model_image isBounded_closedBall f x g k) hα
    set w := x (k + 1) - c with hw
    -- the projection of the next test point onto the span is feasible and at most as far away
    set q := c + S.starProjection w with hq
    have hle : ∀ v : E, ‖S.starProjection v‖ ≤ ‖v‖ := fun v ↦ S.norm_starProjection_apply_le v
    have hne : (levelSet f x g (closedBall c R) α k).Nonempty := ⟨_, hmem⟩
    have hqmem : q ∈ levelSet f x g (closedBall c R) α k := by
      refine ⟨?_, model_le_iff.2 fun i hi ↦ ?_⟩
      · have h1 : ‖w‖ ≤ R := by simpa [dist_eq_norm, hw] using hmem.1
        simpa [dist_eq_norm, hq] using (hle w).trans h1
      · have h1 := (linearizationCut_le_model hi _).trans hmem.2
        have h2 : ⟪g i, S.starProjection w⟫_ℝ = ⟪g i, w⟫_ℝ := by
          rw [← Submodule.inner_starProjection_left_eq_right,
            Submodule.starProjection_eq_self_iff.2 (hgS i hi)]
        have h3 : ⟪g i, q - x i⟫_ℝ = ⟪g i, x (k + 1) - x i⟫_ℝ := by
          rw [show q - x i = S.starProjection w + (c - x i) by rw [hq]; abel,
            show x (k + 1) - x i = w + (c - x i) by rw [hw]; abel, inner_add_right, h2,
            ← inner_add_right]
        rw [linearizationCut] at h1 ⊢
        rwa [h3]
    have hprox : IsProxAt (convexIndicator (levelSet f x g (closedBall c R) α k)) q (x k) := by
      refine (isProxAt_convexIndicator_iff hne).2 ⟨hqmem, fun y hy ↦ ?_⟩
      refine le_trans ?_ (((isProxAt_convexIndicator_iff hne).1 (h.isProxAt k)).2 y hy)
      have h1 : q - x k = S.starProjection (x (k + 1) - x k) := by
        rw [show x (k + 1) - x k = w - (x k - c) by rw [hw]; abel, map_sub,
          Submodule.starProjection_eq_self_iff.2 hkS, hq]
        abel
      rw [h1]
      exact hle _
    have heq : x (k + 1) = q := (h.isProxAt k).eq
      (convexFun_convexIndicator_iff.2 (convex_levelSet (convex_closedBall c R)))
      (isProper_convexIndicator_iff.2 hne) hprox
    rw [hw, heq, hq, add_sub_cancel_left]
    exact S.starProjection_apply_mem w

/-- **The level method has the optimal order**, uniformly in the dimension: for `k + 1` orthonormal
vectors, `M, R > 0` and `x0` there are a convex function `f` with an oracle `G`, `M`-Lipschitz on
`B(x0, 2R)`, and a minimizer `xs` of `f` in `Q = B(x0, R)` such that for every run of the level
method on `Q` from `x0`

* the record value after `k + 1` test points exceeds `f xs` by at least `M R / (2 (2 + √(k + 1)))`
  ([Nesterov, Theorem 3.2.1][Nesterov]), and
* for `α = 1 / (2 + √2)` the gap is at most `4 M R / √(k + 1)`, and at most `8 + 16 / √(k + 1)`
  times the error of the record value. This factor is at most `24` and tends to `8`.

`f` and `G` depend on `k`, `M`, `R` and `x0`, but not on `α` and the run. -/
theorem NonsmoothLowerBound.exists_forall_isLevelRun {e : Fin (k + 1) → E} (he : Orthonormal ℝ e)
    {M : ℝ≥0} (hM : 0 < M) {R : ℝ} (hR : 0 < R) (x0 : E) :
    ∃ (f : E → ℝ) (G : E → E) (xs : E),
      (∀ x, HasSubgradientAt (fun z ↦ (f z : EReal)) (G x) x) ∧
      LipschitzOnWith M f (closedBall x0 (2 * R)) ∧ IsMinOn f univ xs ∧ xs ∈ closedBall x0 R ∧
      ∀ (α : ℝ) (x : ℕ → E), 0 < α → x 0 = x0 → IsLevelRun f (closedBall x0 R) α x (G ∘ x) →
        M * R / (2 * (2 + √(k + 1))) ≤ bestValue f x k - f xs ∧
        (α = 1 / (2 + √2) → gap f x (G ∘ x) (closedBall x0 R) k ≤ 4 * (M * R) / √(k + 1) ∧
          gap f x (G ∘ x) (closedBall x0 R) k ≤
            (8 + 16 / √(k + 1)) * (bestValue f x k - f xs)) := by
  obtain ⟨f, G, xs, h1, -, h3, h4, h5, h6⟩ :=
    NonsmoothLowerBound.exists_forall_le_sub_of_orthonormal he hM hR x0
  refine ⟨f, G, xs, h1, h3, h4, ?_, fun α x hα hx0 h ↦ ?_⟩
  · rw [mem_closedBall, dist_comm, dist_eq_norm, h5]
  have hlow : M * R / (2 * (2 + √(k + 1))) ≤ bestValue f x k - f xs := by
    obtain ⟨i, hi, hrec⟩ := exists_le_and_apply_eq_bestValue f x k
    rw [← hrec]
    exact h6 x (fun i _ ↦ h.sub_mem_span hα hx0 i) i hi
  refine ⟨hlow, ?_⟩
  rintro rfl
  have hup : gap f x (G ∘ x) (closedBall x0 R) k ≤ 4 * (M * R) / √(k + 1) := by
    have hG : ∀ i ≤ k, ‖(G ∘ x) i‖ ≤ M := fun i _ ↦
      LipschitzOnWith.norm_le_of_hasSubgradientAt (mem_of_superset
        (ball_mem_nhds (x i) hR) fun y hy ↦ by
          have h2 := h.mem i
          rw [mem_closedBall] at h2 ⊢
          linarith [dist_triangle y (x i) x0, mem_ball.1 hy]) h3 (h1 (x i))
    refine (h.gap_le_two_mul_div_sqrt (convex_closedBall _ _) hG
      (D := 2 * R) fun y hy z hz ↦ ?_).trans (le_of_eq (by ring))
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y z x0, mem_closedBall.1 hy, mem_closedBall.1 hz]
  refine ⟨hup, hup.trans ?_⟩
  have hs : 0 < √((k : ℝ) + 1) := by positivity
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hlow
    (by positivity : 0 ≤ 8 + 16 / √((k : ℝ) + 1)))
  field_simp
  ring

end ConvexAnalysis
