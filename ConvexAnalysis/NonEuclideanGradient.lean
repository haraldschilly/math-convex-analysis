/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.AcceleratedVariants
public import ConvexAnalysis.EntropicMirrorDescent
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The non-Euclidean gradient method

On a normed space the derivative `f' x` lies in the dual space, so it cannot be subtracted from `x`.
The non-Euclidean gradient method [Beck, Section 10.9.1][Beck] uses a unit vector `v` at which the
functional `f' x` is as large as its norm, and takes the step `x - (τ ‖f' x‖) v`. For the `ℓ₁` norm
this is coordinate descent along the coordinate with the largest partial derivative.

## Main definitions

* `ConvexAnalysis.IsPrimalCounterpart ρ a v`: `‖v‖ ≤ 1` and `ρ ‖a‖ ≤ a v`. For `ρ = 1` these are the
  primal counterparts of `a` in [Beck, (10.76)][Beck]; for `ρ < 1` they exist in every normed space.
* `ConvexAnalysis.IsNonEuclideanGradientRun f' ρ τ x v`: a run of the method with step sizes `τ k`.

## Main statements

* `ConvexAnalysis.IsPrimalCounterpart.mul_norm_sq_le_sub`: **sufficient decrease**
  `(ρ τ - L τ² / 2) ‖f' x‖² ≤ f x - f (x - (τ ‖f' x‖) v)` for an `L`-Lipschitz derivative
  [Beck, Lemma 10.65][Beck]. It gives the bound `M ‖f' (x k)‖² ≤ f (x k) - f (x (k + 1))` for
  constant steps, backtracking and exact line search [Beck, Lemma 10.66][Beck], see
  `ConvexAnalysis.IsNonEuclideanGradientRun.mul_norm_sq_le_sub_of_const`,
  `ConvexAnalysis.IsNonEuclideanGradientRun.mul_norm_sq_le_sub_of_backtrack` and
  `ConvexAnalysis.IsNonEuclideanGradientRun.mul_norm_sq_le_sub_of_exact`.
* Consequences of such a bound without convexity [Beck, Theorem 10.67][Beck]:
  `ConvexAnalysis.tendsto_norm_zero_of_descent` (the derivatives tend to `0`),
  `ConvexAnalysis.exists_norm_le_sqrt_of_descent` (the rate `O(1 / √k)` of the least norm) and
  `ConvexAnalysis.eq_zero_of_mapClusterPt_of_descent` (cluster points are stationary).
* `ConvexAnalysis.sub_le_div_of_descent`: **the rate for convex functions**,
  `f (x (k + 1)) - f u ≤ R² / (M (k + 4))`, if the sublevel set of `x 0` lies in the ball of radius
  `R` around `u` [Beck, Theorem 10.71][Beck]. The recursion behind it is
  `ConvexAnalysis.le_div_of_sq_le_mul_sub` [Beck, Lemma 10.70][Beck].
* `ConvexAnalysis.greedyCoordinateDescent_sub_le`: **greedy coordinate descent**, the method for the
  `ℓ₁` norm [Beck, Example 10.73][Beck]; for quadratic functions
  `ConvexAnalysis.greedyCoordinateDescent_quadratic_sub_le`, where the Lipschitz constant is the
  largest entry of the matrix, which is at most the constant for the Euclidean norm and at least
  its `n`-th part (`ConvexAnalysis.abs_apply_le_norm_toEuclideanCLM`,
  `ConvexAnalysis.norm_toEuclideanCLM_le_card_mul`) [Beck, Example 10.74][Beck];
  `ConvexAnalysis.card_add_le_norm_toEuclideanCLM`: the two constants for `J + d I`
  [Beck, Example 10.76][Beck].

## Implementation notes

**Step sizes.** `τ k` is `1 / L k` in [Beck], as for the other methods of the library. Beck's
procedure B4 with the parameters `s`, `η` is `ConvexAnalysis.backtrack` with the first trial step
`1 / s` and the factor `1 / η`.

**Existence of the direction.** A maximizer of `f' x` on the unit ball exists in finite dimension
(`ConvexAnalysis.exists_isPrimalCounterpart`), but not in every Banach space. With
`‖f' x‖ ρ ≤ f' x v` for some `ρ ∈ (0, 1)` a direction always exists
(`ConvexAnalysis.exists_isPrimalCounterpart_of_lt_one`), and the theorems hold with constants that
depend on `ρ`. Beck's results are the case `ρ = 1`.

**The conclusions need only the decrease.** The convergence theorems take the inequality
`M ‖f' (x k)‖² ≤ f (x k) - f (x (k + 1))` as hypothesis, and are thus independent of the rule for
the steps, and of the method.

**The constant of the rate.** [Beck, Theorem 10.71][Beck] has `C / k`, `C = R² / M`, for the `k`-th
iterate and a minimizer; the same recursion gives `C / (k + 3)` for `k ≥ 1`, and `u` can be any
point. The bound `R` is needed only for the sublevel set of `x 0` and the point `u`.

**Related work.** Mathlib has no gradient methods, and no pull request proposes them (searched on
2026-12-26 for coordinate descent, gradient descent, descent lemma; #43429 proposes the descent
lemma). optlib has block coordinate descent (`Optlib/Algorithm/BCD`), a different method, and no
greedy one. ReasBook (branch `v4.30.0`) proves [Beck, Lemmas 10.61–10.70, Theorems 10.67 and
10.71][Beck] in normed spaces with maximizing directions and with Beck's constant. Nothing is
adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], MOS-SIAM Series on Optimization, SIAM,
  2017, Section 10.9.1.

## Tags

gradient method, dual norm, coordinate descent, Gauss–Southwell rule, sufficient decrease, rate of
convergence
-/

@[expose] public section

open Set Filter Topology Finset

namespace ConvexAnalysis

section Counterpart

/-! ### Primal counterparts of a functional -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : StrongDual ℝ E} {v : E} {ρ : ℝ}

/-- `v` is a **primal counterpart** of the functional `a` with precision `ρ`: `‖v‖ ≤ 1` and
`ρ ‖a‖ ≤ a v`. For `ρ = 1`, `v` maximizes `a` over the unit ball [Beck, (10.76)][Beck]. -/
def IsPrimalCounterpart (ρ : ℝ) (a : StrongDual ℝ E) (v : E) : Prop :=
  ‖v‖ ≤ 1 ∧ ρ * ‖a‖ ≤ a v

/-- A primal counterpart with precision `1` attains the dual norm [Beck, Lemma 10.61][Beck], part
(c). -/
theorem IsPrimalCounterpart.apply_eq (h : IsPrimalCounterpart 1 a v) : a v = ‖a‖ := by
  refine le_antisymm ?_ (by simpa using h.2)
  exact (le_abs_self _).trans (a.unit_le_opNorm v h.1)

/-- A primal counterpart with precision `1` of a functional `a ≠ 0` is a unit vector
[Beck, Lemma 10.61][Beck], part (a). -/
theorem IsPrimalCounterpart.norm_eq (h : IsPrimalCounterpart 1 a v) (ha : a ≠ 0) : ‖v‖ = 1 := by
  refine le_antisymm h.1 ?_
  have h1 := (le_abs_self _).trans (a.le_opNorm v)
  rw [h.apply_eq] at h1
  exact le_of_mul_le_mul_left (by simpa using h1) (norm_pos_iff.2 ha)

/-- Every vector of the unit ball is a primal counterpart of `0` [Beck, Lemma 10.61][Beck], part
(b). -/
theorem isPrimalCounterpart_zero_iff : IsPrimalCounterpart ρ (0 : StrongDual ℝ E) v ↔ ‖v‖ ≤ 1 := by
  simp [IsPrimalCounterpart]

/-- In every normed space a functional has primal counterparts with each precision `ρ < 1`. -/
theorem exists_isPrimalCounterpart_of_lt_one (hρ : ρ < 1) (a : StrongDual ℝ E) :
    ∃ v, IsPrimalCounterpart ρ a v := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by simp [IsPrimalCounterpart]⟩
  have h0 : ρ * ‖a‖ < ‖a‖ := mul_lt_of_lt_one_left (norm_pos_iff.2 ha) hρ
  obtain ⟨v, hv, h⟩ := a.exists_lt_apply_of_lt_opNorm h0
  rw [Real.norm_eq_abs] at h
  rcases le_total 0 (a v) with h1 | h1
  · exact ⟨v, hv.le, by rw [abs_of_nonneg h1] at h; exact h.le⟩
  · exact ⟨-v, by simpa using hv.le, by rw [abs_of_nonpos h1] at h; simpa using h.le⟩

/-- In finite dimension a functional attains its norm on the unit ball, so it has a primal
counterpart with precision `1`. -/
theorem exists_isPrimalCounterpart [FiniteDimensional ℝ E] (a : StrongDual ℝ E) :
    ∃ v, IsPrimalCounterpart 1 a v := by
  have := FiniteDimensional.proper_real E
  obtain ⟨v, hv, hmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨0, by simp⟩ a.continuous.continuousOn
  have hv' : ‖v‖ ≤ 1 := by simpa using hv
  have h0 : 0 ≤ a v := by simpa using isMaxOn_iff.1 hmax 0 (by simp)
  refine ⟨v, hv', ?_⟩
  rw [one_mul]
  refine a.opNorm_le_of_unit_norm h0 fun w hw ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have h1 := isMaxOn_iff.1 hmax w (by simp [hw])
  have h2 := isMaxOn_iff.1 hmax (-w) (by simp [hw])
  rw [map_neg] at h2
  exact ⟨by linarith, h1⟩

/-- **The Euclidean case** [Beck, Example 10.62][Beck]: in an inner product space the only primal
counterpart of `⟪u, ·⟫`, `u ≠ 0`, with precision `1` is `u / ‖u‖`. So the step
`x - (τ ‖u‖) (u / ‖u‖)` is the gradient step `x - τ u`. -/
theorem isPrimalCounterpart_innerSL_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : H} (hu : u ≠ 0) : IsPrimalCounterpart 1 (innerSL ℝ u) v ↔ v = ‖u‖⁻¹ • u := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  constructor
  · intro h
    have h1 := h.apply_eq
    have h2 := h.norm_eq (by rw [← norm_pos_iff, innerSL_apply_norm]; exact hu0)
    rw [innerSL_apply_norm, innerSL_apply_apply] at h1
    have h3 := inner_eq_norm_mul_iff_real.1 (h1.trans (by rw [h2, mul_one]))
    rw [h2, one_smul] at h3
    rw [eq_inv_smul_iff₀ hu0.ne']
    exact h3.symm
  · rintro rfl
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne'], ?_⟩
    rw [innerSL_apply_norm, innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    exact le_rfl

end Counterpart

section Step

/-! ### Sufficient decrease and the rules for the steps -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
  {f' : E → StrongDual ℝ E} {L M ρ c β τ₀ : ℝ} {τ : ℕ → ℝ} {x v : ℕ → E}

/-- **Sufficient decrease of the non-Euclidean gradient step** [Beck, Lemma 10.65][Beck] (there for
`ρ = 1` and `τ = 1 / Lₖ`): if `f` has an `L`-Lipschitz derivative `f'` for the dual norm, `v` is a
primal counterpart of `f' x` with precision `ρ`, `L ≥ 0` and `τ ≥ 0`, then
`(ρ τ - L τ² / 2) ‖f' x‖² ≤ f x - f (x - (τ ‖f' x‖) v)`. -/
theorem IsPrimalCounterpart.mul_norm_sq_le_sub (hf' : ∀ z, HasFDerivAt f (f' z) z) (hL0 : 0 ≤ L)
    (hL : ∀ y z, ‖f' y - f' z‖ ≤ L * ‖y - z‖) {x v : E} (hv : IsPrimalCounterpart ρ (f' x) v)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (ρ * τ - L * τ ^ 2 / 2) * ‖f' x‖ ^ 2 ≤ f x - f (x - (τ * ‖f' x‖) • v) := by
  have h := descent_lemma_fderiv hf' hL x (x - (τ * ‖f' x‖) • v)
  rw [sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity)] at h
  have h1 := mul_le_mul_of_nonneg_left hv.2 (show 0 ≤ τ * ‖f' x‖ by positivity)
  have h2 : (τ * ‖f' x‖ * ‖v‖) ^ 2 ≤ (τ * ‖f' x‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) hv.1) 2
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ L / 2 by positivity)]

/-- A **run of the non-Euclidean gradient method** [Beck, Section 10.9.1][Beck] with step sizes
`τ k` (`1 / Lₖ` in [Beck]) and directions `v k` of precision `ρ`:
`x (k + 1) = x k - (τ k ‖f' (x k)‖) v k`, where `v k` is a primal counterpart of `f' (x k)`. -/
structure IsNonEuclideanGradientRun (f' : E → StrongDual ℝ E) (ρ : ℝ) (τ : ℕ → ℝ) (x v : ℕ → E) :
    Prop where
  /-- `v k` is a primal counterpart of `f' (x k)`. -/
  isPrimalCounterpart : ∀ k, IsPrimalCounterpart ρ (f' (x k)) (v k)
  /-- The step. -/
  step : ∀ k, x (k + 1) = x k - (τ k * ‖f' (x k)‖) • v k

/-- The non-Euclidean gradient method has a run from every point and with all step sizes, if each
`f' y` has a primal counterpart with precision `ρ`; see
`ConvexAnalysis.exists_isPrimalCounterpart_of_lt_one` and
`ConvexAnalysis.exists_isPrimalCounterpart`. -/
theorem exists_isNonEuclideanGradientRun (h : ∀ y, ∃ v, IsPrimalCounterpart ρ (f' y) v)
    (τ : ℕ → ℝ) (x₀ : E) : ∃ x v, x 0 = x₀ ∧ IsNonEuclideanGradientRun f' ρ τ x v := by
  choose V hV using h
  let x : ℕ → E := fun k ↦ Nat.rec x₀ (fun k y ↦ y - (τ k * ‖f' y‖) • V y) k
  exact ⟨x, fun k ↦ V (x k), rfl, fun k ↦ hV _, fun k ↦ rfl⟩

namespace IsNonEuclideanGradientRun

/-- **Decrease with a constant step** [Beck, Lemma 10.66][Beck], first case: with `τ k = c ≥ 0`,
`c (ρ - L c / 2) ‖f' (x k)‖² ≤ f (x k) - f (x (k + 1))`. The constant is positive for
`0 < c < 2 ρ / L`. -/
theorem mul_norm_sq_le_sub_of_const (hx : IsNonEuclideanGradientRun f' ρ (fun _ ↦ c) x v)
    (hf' : ∀ z, HasFDerivAt f (f' z) z) (hL0 : 0 ≤ L) (hL : ∀ y z, ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hc : 0 ≤ c) (k : ℕ) :
    c * (ρ - L * c / 2) * ‖f' (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
  have h := (hx.isPrimalCounterpart k).mul_norm_sq_le_sub hf' hL0 hL hc
  rw [hx.step k]
  exact (le_of_eq (by ring)).trans h

/-- **Decrease with an exact line search** [Beck, Lemma 10.66][Beck], third case (there for
`ρ = 1`): if `f (x (k + 1)) ≤ f (x k - (s ‖f' (x k)‖) v k)` for all `s > 0`, then
`ρ² / (2 L) ‖f' (x k)‖² ≤ f (x k) - f (x (k + 1))`. Only the step `s = ρ / L` is used. -/
theorem mul_norm_sq_le_sub_of_exact (hx : IsNonEuclideanGradientRun f' ρ τ x v)
    (hf' : ∀ z, HasFDerivAt f (f' z) z) (hL0 : 0 < L) (hL : ∀ y z, ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hρ : 0 < ρ) (k : ℕ)
    (hex : ∀ s, 0 < s → f (x (k + 1)) ≤ f (x k - (s * ‖f' (x k)‖) • v k)) :
    ρ ^ 2 / (2 * L) * ‖f' (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
  have h := (hx.isPrimalCounterpart k).mul_norm_sq_le_sub hf' hL0.le hL (div_pos hρ hL0).le
  have h1 := hex _ (div_pos hρ hL0)
  have e : ρ * (ρ / L) - L * (ρ / L) ^ 2 / 2 = ρ ^ 2 / (2 * L) := by
    field_simp
    ring
  rw [e] at h
  linarith

/-- **Decrease with backtracking** [Beck, Lemma 10.66][Beck], second case (there for `ρ = 1`): let
`τ k` be the first of the steps `τ₀, τ₀ β, τ₀ β², …` with
`c τ ‖f' (x k)‖² ≤ f (x k) - f (x k - (τ ‖f' (x k)‖) v k)`, where `0 < c < ρ` and `β ∈ (0, 1)`. Then
this condition holds for `τ k`, `min τ₀ (β (2 (ρ - c) / L)) ≤ τ k`, and
`c min τ₀ (β (2 (ρ - c) / L)) ‖f' (x k)‖² ≤ f (x k) - f (x (k + 1))`. In Beck's procedure B4, `c` is
`γ`, `τ₀ = 1 / s` and `β = 1 / η`, and the bound of the steps is his (10.78). -/
theorem mul_norm_sq_le_sub_of_backtrack (hx : IsNonEuclideanGradientRun f' ρ τ x v)
    (hf' : ∀ z, HasFDerivAt f (f' z) z) (hL0 : 0 < L) (hL : ∀ y z, ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hc : 0 < c) (hcρ : c < ρ) (hτ₀ : 0 < τ₀) (hβ0 : 0 < β) (hβ1 : β < 1) (k : ℕ)
    (hτ : τ k = backtrack (fun s ↦ c * s * ‖f' (x k)‖ ^ 2 ≤
      f (x k) - f (x k - (s * ‖f' (x k)‖) • v k)) τ₀ β) :
    min τ₀ (β * (2 * (ρ - c) / L)) ≤ τ k ∧
      c * min τ₀ (β * (2 * (ρ - c) / L)) * ‖f' (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
  have hδ : 0 < 2 * (ρ - c) / L := div_pos (by linarith) hL0
  obtain ⟨h1, h2, -⟩ := backtrack_spec (P := fun s ↦ c * s * ‖f' (x k)‖ ^ 2 ≤
    f (x k) - f (x k - (s * ‖f' (x k)‖) • v k)) hτ₀ hβ0 hβ1 hδ fun s hs hsδ ↦ by
      refine le_trans ?_ ((hx.isPrimalCounterpart k).mul_norm_sq_le_sub hf' hL0.le hL hs.le)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [le_div_iff₀ hL0] at hsδ
      nlinarith
  rw [← hτ] at h1 h2
  refine ⟨h2, ?_⟩
  rw [hx.step k]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc.le) (sq_nonneg _)).trans h1

/-- **The value decreases strictly unless the point is stationary**
[Beck, Theorem 10.67][Beck], part (a): if `M ‖f' (x k)‖² ≤ f (x k) - f (x (k + 1))` with `M > 0`,
then `f (x (k + 1)) < f (x k)` iff `f' (x k) ≠ 0`. -/
theorem lt_iff_of_descent (hx : IsNonEuclideanGradientRun f' ρ τ x v) (hM : 0 < M) {k : ℕ}
    (hdesc : M * ‖f' (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))) :
    f (x (k + 1)) < f (x k) ↔ f' (x k) ≠ 0 := by
  constructor
  · intro h h0
    rw [hx.step k, h0] at h
    simp at h
  · intro h
    have : 0 < M * ‖f' (x k)‖ ^ 2 := mul_pos hM (pow_pos (norm_pos_iff.2 h) 2)
    linarith

end IsNonEuclideanGradientRun

end Step

section Descent

/-! ### Consequences of sufficient decrease -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
  {f' : E → StrongDual ℝ E} {M R : ℝ} {x : ℕ → E}

/-- A sequence with `M ‖f' (x k)‖² ≤ f (x k) - f (x (k + 1))`, `M ≥ 0`, has nonincreasing values
[Beck, Theorem 10.67][Beck], part (a). -/
theorem antitone_of_mul_norm_sq_le_sub (hM : 0 ≤ M)
    (hdesc : ∀ k, M * ‖f' (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))) : Antitone fun k ↦ f (x k) :=
  antitone_nat_of_succ_le fun k ↦ by
    have := mul_nonneg hM (sq_nonneg ‖f' (x k)‖)
    linarith [hdesc k]

/-- **The derivatives tend to `0`** [Beck, Theorem 10.67][Beck], part (b): if
`M ‖f' (x k)‖² ≤ f (x k) - f (x (k + 1))` for all `k`, `M > 0`, and the values `f (x k)` are bounded
below, then `‖f' (x k)‖ → 0`. No convexity is assumed, and `f'` is any map. -/
theorem tendsto_norm_zero_of_descent (hM : 0 < M)
    (hdesc : ∀ k, M * ‖f' (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hb : BddBelow (range fun k ↦ f (x k))) : Tendsto (fun k ↦ ‖f' (x k)‖) atTop (𝓝 0) := by
  have h1 := tendsto_atTop_ciInf (antitone_of_mul_norm_sq_le_sub hM.le hdesc) hb
  have h2 : Tendsto (fun k ↦ (f (x k) - f (x (k + 1))) / M) atTop (𝓝 0) := by
    simpa using (h1.sub (h1.comp (tendsto_add_atTop_nat 1))).div_const M
  have h3 : Tendsto (fun k ↦ ‖f' (x k)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ (le_div_iff₀' hM).2 (hdesc k)) h2
  simpa using h3.sqrt

/-- **The rate of the least norm of the derivatives** [Beck, Theorem 10.67][Beck], part (c): if
`M ‖f' (x n)‖² ≤ f (x n) - f (x (n + 1))` for all `n`, `M > 0`, and `m ≤ f (x (k + 1))`, then
`‖f' (x n)‖ ≤ √((f (x 0) - m) / (M (k + 1)))` for some `n ≤ k`. -/
theorem exists_norm_le_sqrt_of_descent (hM : 0 < M)
    (hdesc : ∀ k, M * ‖f' (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))) {m : ℝ} {k : ℕ}
    (hm : m ≤ f (x (k + 1))) : ∃ n ≤ k, ‖f' (x n)‖ ≤ √((f (x 0) - m) / (M * (k + 1))) := by
  by_contra! h
  have h1 : ∀ n ∈ range (k + 1), (f (x 0) - m) / (k + 1) < f (x n) - f (x (n + 1)) := fun n hn ↦ by
    have h2 := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt
      (h n (Nat.lt_succ_iff.1 (mem_range.1 hn))))).1 (h n (Nat.lt_succ_iff.1 (mem_range.1 hn)))
    refine lt_of_lt_of_le ?_ (hdesc n)
    rw [div_lt_iff₀ (by positivity)] at h2 ⊢
    linarith
  have h3 := sum_lt_sum_of_nonempty nonempty_range_add_one h1
  rw [sum_range_sub' (fun n ↦ f (x n)), sum_const, card_range, nsmul_eq_mul] at h3
  push_cast at h3
  rw [mul_div_cancel₀ _ (by positivity)] at h3
  linarith

/-- **Cluster points are stationary** [Beck, Theorem 10.67][Beck], part (d): if
`M ‖f' (x k)‖² ≤ f (x k) - f (x (k + 1))` for all `k`, `M > 0`, then `f' z = 0` at every cluster
point `z` of the sequence at which `f` and `f'` are continuous. The values need not be bounded
below: this follows from the cluster point. -/
theorem eq_zero_of_mapClusterPt_of_descent (hM : 0 < M)
    (hdesc : ∀ k, M * ‖f' (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))) {z : E}
    (hz : MapClusterPt z atTop x) (hf : ContinuousAt f z) (hf' : ContinuousAt f' z) :
    f' z = 0 := by
  obtain ⟨φ, hφ, hlim⟩ := hz.tendsto_subseq
  have hanti := antitone_of_mul_norm_sq_le_sub hM.le hdesc
  have hb : BddBelow (range fun k ↦ f (x k)) := by
    refine ⟨f z, forall_mem_range.2 fun k ↦ ?_⟩
    refine le_of_tendsto (hf.tendsto.comp hlim) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hanti (hn.trans (hφ.id_le n))
  have h1 := (tendsto_norm_zero_of_descent hM hdesc hb).comp hφ.tendsto_atTop
  exact norm_eq_zero.1 (tendsto_nhds_unique (hf'.tendsto.comp hlim).norm h1)

/-- **A recursion with a quadratic term** [Beck, Lemma 10.70][Beck], with a better constant: if a
nonincreasing sequence satisfies `a k² ≤ γ (a k - a (k + 1))` whenever `a k ≥ 0`, `γ > 0`, then
`a (k + 1) ≤ γ / (k + 4)`. [Beck] assumes `a k ≥ 0` and states `a k ≤ γ / k` for `k ≥ 1`. -/
theorem le_div_of_sq_le_mul_sub {a : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ) (ha : Antitone a)
    (h : ∀ k, 0 ≤ a k → a k ^ 2 ≤ γ * (a k - a (k + 1))) (k : ℕ) : a (k + 1) ≤ γ / (k + 4) := by
  rcases le_or_gt (a (k + 1)) 0 with h0 | h0
  · exact h0.trans (by positivity)
  have key : ∀ n ≤ k, (n + 4) * a (n + 1) ≤ γ := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 := h 0 (h0.le.trans (ha (Nat.zero_le _)))
      refine le_of_mul_le_mul_left ?_ hγ
      norm_num at h1 ⊢
      nlinarith [sq_nonneg (γ - 2 * a 0)]
    | succ n ih =>
      intro hn
      have h1 := ih (Nat.le_of_succ_le hn)
      have hpos : 0 < a (n + 1) := h0.trans_le (ha (by omega))
      have h2 := h (n + 1) hpos.le
      have h3 : a (n + 1) ≤ γ := by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      refine le_of_mul_le_mul_left ?_ hγ
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), sq_nonneg (a (n + 1)),
        mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ n + 5 by positivity)]
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact key k le_rfl

/-- **The `O(1 / k)` rate for convex functions** [Beck, Theorem 10.71][Beck], with
[Beck, Lemma 10.69][Beck]: let `f` be convex with derivative `f'`,
`M ‖f' (x k)‖² ≤ f (x k) - f (x (k + 1))` for all `k`, `M > 0`, and let `R` bound the distance from
`u` to the points of the sublevel set of `x 0`. Then `f (x (k + 1)) - f u ≤ R² / (M (k + 4))`.
[Beck] has a minimizer `u`, a bound `R` for all minimizers, and `C / k` with `C = R² / M` for the
`k`-th iterate; the constants `M` for the rules of the steps are those of
`ConvexAnalysis.IsNonEuclideanGradientRun.mul_norm_sq_le_sub_of_const` and the statements after
it. -/
theorem sub_le_div_of_descent (hf : ConvexOn ℝ univ f) (hf' : ∀ z, HasFDerivAt f (f' z) z)
    (hM : 0 < M) (hdesc : ∀ k, M * ‖f' (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))) {u : E}
    (hR : ∀ z, f z ≤ f (x 0) → ‖z - u‖ ≤ R) (k : ℕ) :
    f (x (k + 1)) - f u ≤ R ^ 2 / (M * (k + 4)) := by
  have hanti := antitone_of_mul_norm_sq_le_sub hM.le hdesc
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR (x 0) le_rfl)
  rcases hR0.eq_or_lt with rfl | hR0
  · have h1 := hR (x (k + 1)) (hanti (Nat.zero_le _))
    rw [sub_eq_zero.1 (norm_le_zero_iff.1 h1)]
    simp
  have h := le_div_of_sq_le_mul_sub (a := fun k ↦ f (x k) - f u) (γ := R ^ 2 / M) (by positivity)
    (fun i j hij ↦ sub_le_sub_right (hanti hij) _) (fun n hn ↦ ?_) k
  · rwa [div_div] at h
  have h1 := ConvexOn.bregmanDist_nonneg (w' := f') hf (mem_univ u) (mem_univ (x n))
    (hf' (x n)).hasFDerivWithinAt
  have h2 : f (x n) - f u ≤ ‖f' (x n)‖ * R := by
    have h3 := (le_abs_self _).trans ((f' (x n)).le_opNorm (x n - u))
    have h4 := mul_le_mul_of_nonneg_left (hR _ (hanti (Nat.zero_le n))) (norm_nonneg (f' (x n)))
    rw [bregmanDist, ← neg_sub (x n) u, map_neg] at h1
    linarith
  have h5 := pow_le_pow_left₀ hn h2 2
  have h6 := mul_le_mul_of_nonneg_left (hdesc n) (show 0 ≤ R ^ 2 / M by positivity)
  have e : R ^ 2 / M * (M * ‖f' (x n)‖ ^ 2) = (‖f' (x n)‖ * R) ^ 2 := by
    field_simp
  rw [e] at h6
  simp only [sub_sub_sub_cancel_right]
  exact h5.trans h6

/-- **The rate with the step `1 / L`** [Beck, Remark 10.72][Beck], with the constant of
`ConvexAnalysis.sub_le_div_of_descent`: for a convex `f` with an `L`-Lipschitz derivative and
directions with precision `1`, `f (x (k + 1)) - f u ≤ 2 L R² / (k + 4)`. -/
theorem IsNonEuclideanGradientRun.sub_le {v : ℕ → E} {L : ℝ}
    (hx : IsNonEuclideanGradientRun f' 1 (fun _ ↦ L⁻¹) x v) (hf : ConvexOn ℝ univ f)
    (hf' : ∀ z, HasFDerivAt f (f' z) z) (hL0 : 0 < L) (hL : ∀ y z, ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    {u : E} (hR : ∀ z, f z ≤ f (x 0) → ‖z - u‖ ≤ R) (k : ℕ) :
    f (x (k + 1)) - f u ≤ 2 * L * R ^ 2 / (k + 4) := by
  have e : L⁻¹ * (1 - L * L⁻¹ / 2) = (2 * L)⁻¹ := by
    field_simp
    ring
  have h := sub_le_div_of_descent (M := (2 * L)⁻¹) hf hf' (by positivity) (fun k ↦ by
    have := hx.mul_norm_sq_le_sub_of_const hf' hL0.le hL (inv_pos.2 hL0).le k
    rwa [e] at this) hR k
  refine h.trans_eq ?_
  field_simp

end Descent

section Coordinate

/-! ### Greedy coordinate descent -/

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {i : ι}

/-- The dual norm of the `ℓ₁` norm is the largest absolute value of the entries. -/
theorem norm_l1Dual_eq (hi : ∀ j, |a j| ≤ |a i|) : ‖l1Dual a‖ = |a i| := by
  classical
  refine le_antisymm (norm_l1Dual_le (abs_nonneg _) hi) ?_
  have h := (l1Dual a).le_opNorm (WithLp.toLp 1 (Pi.single i 1))
  rw [l1Dual_apply] at h
  simpa [Pi.single_apply, PiLp.norm_eq_of_L1, apply_ite, sum_ite_eq'] using h

/-- **A primal counterpart for the `ℓ₁` norm** [Beck, Example 10.63][Beck]: if `|a i|` is the
largest of the `|a j|`, then `sgn (a i) e i` is a primal counterpart of `a` with precision `1`. The
others are the convex combinations of these vectors, for the maximizing `i`. -/
theorem isPrimalCounterpart_l1Dual [DecidableEq ι] (hi : ∀ j, |a j| ≤ |a i|) :
    IsPrimalCounterpart 1 (l1Dual a) (WithLp.toLp 1 (Pi.single i (SignType.sign (a i) : ℝ))) := by
  constructor
  · rw [PiLp.norm_eq_of_L1]
    have h : ∀ j, ‖(Pi.single i (SignType.sign (a i) : ℝ) : ι → ℝ) j‖ =
        if j = i then |(SignType.sign (a i) : ℝ)| else 0 := fun j ↦ by
      rw [Pi.single_apply, Real.norm_eq_abs]
      split_ifs <;> simp
    rw [sum_congr rfl fun j _ ↦ h j, sum_ite_eq' univ i, ite_eq_left (Finset.mem_univ i)]
    rcases lt_trichotomy (a i) 0 with h | h | h <;> simp [h]
  · rw [norm_l1Dual_eq hi, l1Dual_apply, one_mul]
    simp [Pi.single_apply]

/-- **Greedy coordinate descent** (the Gauss–Southwell rule) as the non-Euclidean gradient method
for the `ℓ₁` norm [Beck, Example 10.73][Beck]: let `f` be convex on `ℝ^ι` with the partial
derivatives `G x i`, and `|G x i - G y i| ≤ L ∑ j, |x j - y j|`. In each step the coordinate `i k`
with the largest `|G (x k) i|` is changed to `x k (i k) - G (x k) (i k) / L`. If
`∑ j, |z j - u j| ≤ R` for all `z` with `f z ≤ f (x 0)`, then
`f (x (k + 1)) - f u ≤ 2 L R² / (k + 4)`. -/
theorem greedyCoordinateDescent_sub_le [DecidableEq ι] {f : (ι → ℝ) → ℝ} {G : (ι → ℝ) → ι → ℝ}
    {L R : ℝ} (hf : ConvexOn ℝ univ f)
    (hG : ∀ x, HasFDerivAt f (∑ i, G x i • ContinuousLinearMap.proj (R := ℝ) i) x) (hL0 : 0 < L)
    (hL : ∀ x y i, |G x i - G y i| ≤ L * ∑ j, |x j - y j|) {x : ℕ → ι → ℝ} {i : ℕ → ι}
    (hi : ∀ k j, |G (x k) j| ≤ |G (x k) (i k)|)
    (hx : ∀ k, x (k + 1) = x k - Pi.single (i k) (G (x k) (i k) / L)) {u : ι → ℝ}
    (hR : ∀ z, f z ≤ f (x 0) → ∑ j, |z j - u j| ≤ R) (k : ℕ) :
    f (x (k + 1)) - f u ≤ 2 * L * R ^ 2 / (k + 4) := by
  let e := PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι ↦ ℝ)
  have hn : ∀ z : PiLp 1 fun _ : ι ↦ ℝ, ‖z‖ = ∑ j, |z j| := fun z ↦ by
    simp [PiLp.norm_eq_of_L1]
  have hrun : IsNonEuclideanGradientRun (fun z : PiLp 1 fun _ : ι ↦ ℝ ↦ l1Dual (G z.ofLp)) 1
      (fun _ ↦ L⁻¹) (fun k ↦ WithLp.toLp 1 (x k))
      (fun k ↦ WithLp.toLp 1 (Pi.single (i k) (SignType.sign (G (x k) (i k)) : ℝ))) := by
    refine ⟨fun k ↦ isPrimalCounterpart_l1Dual (hi k), fun k ↦ ?_⟩
    rw [norm_l1Dual_eq (hi k), hx k]
    ext j
    simp only [PiLp.sub_apply, PiLp.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
    split_ifs
    · rw [mul_assoc, abs_mul_sign]
      ring
    · simp
  refine hrun.sub_le (f := fun z ↦ f z.ofLp) (u := WithLp.toLp 1 u)
    (by exact hf.comp_linearMap e.toLinearEquiv.toLinearMap) (fun z ↦ ?_) hL0
    (fun y z ↦ ?_) (fun z hz ↦ ?_) k
  · have h := (hG z.ofLp).comp z e.hasFDerivAt
    refine h.congr_fderiv ?_
    ext w
    simp [e, sum_apply]
  · have h : l1Dual (G y.ofLp) - l1Dual (G z.ofLp) = l1Dual (G y.ofLp - G z.ofLp) := by
      ext w
      simp [sub_mul]
    rw [h, hn]
    exact norm_l1Dual_le (by positivity) fun j ↦ hL _ _ j
  · rw [hn]
    exact hR _ hz

open Matrix

/-- The gradient of `½ xᵀ A x + bᵀ x` is Lipschitz from the `ℓ₁` norm to the maximum norm with
the largest entry of `A` as constant [Beck, Example 10.74][Beck]. -/
theorem abs_mulVec_add_sub_le {A : Matrix ι ι ℝ} {c : ℝ} (hc : ∀ i j, |A i j| ≤ c) (b x y : ι → ℝ)
    (i : ι) : |(A *ᵥ x + b) i - (A *ᵥ y + b) i| ≤ c * ∑ j, |x j - y j| := by
  have e : (A *ᵥ x + b) i - (A *ᵥ y + b) i = ∑ j, A i j * (x j - y j) := by
    simp [mulVec, dotProduct, mul_sub]
  rw [e, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc i j) (abs_nonneg _)

/-- **Greedy coordinate descent for a convex quadratic function** [Beck, Example 10.74][Beck]
(algorithm G1): for `f x = ½ xᵀ A x + bᵀ x` with a positive semidefinite matrix `A` whose entries
are at most `c` in absolute value, each step changes the coordinate `i k` with the largest entry of
the residual `A x k + b` by `-(A x k + b) (i k) / c`, and
`f (x (k + 1)) - f u ≤ 2 c R² / (k + 4)`. -/
theorem greedyCoordinateDescent_quadratic_sub_le [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {b : ι → ℝ} {c R : ℝ} (hc0 : 0 < c) (hc : ∀ i j, |A i j| ≤ c)
    {x : ℕ → ι → ℝ} {i : ℕ → ι} (hi : ∀ k j, |(A *ᵥ x k + b) j| ≤ |(A *ᵥ x k + b) (i k)|)
    (hx : ∀ k, x (k + 1) = x k - Pi.single (i k) ((A *ᵥ x k + b) (i k) / c)) {u : ι → ℝ}
    (hR : ∀ z, z ⬝ᵥ A *ᵥ z / 2 + b ⬝ᵥ z ≤ x 0 ⬝ᵥ A *ᵥ x 0 / 2 + b ⬝ᵥ x 0 → ∑ j, |z j - u j| ≤ R)
    (k : ℕ) :
    x (k + 1) ⬝ᵥ A *ᵥ x (k + 1) / 2 + b ⬝ᵥ x (k + 1) - (u ⬝ᵥ A *ᵥ u / 2 + b ⬝ᵥ u) ≤
      2 * c * R ^ 2 / (k + 4) := by
  have hsym : ∀ y z : ι → ℝ, y ⬝ᵥ A *ᵥ z = z ⬝ᵥ A *ᵥ y := fun y z ↦ by
    have h : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]
  have hd : ∀ y w : ι → ℝ,
      (∑ i, (A *ᵥ y + b) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) w =
        (A *ᵥ y + b) ⬝ᵥ w := fun y w ↦ by
    simp [sum_apply, dotProduct]
  have hG : ∀ y : ι → ℝ, HasFDerivAt (fun z : ι → ℝ ↦ z ⬝ᵥ A *ᵥ z / 2 + b ⬝ᵥ z)
      (∑ i, (A *ᵥ y + b) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y :=
    fun y ↦ by
      have h1 : ∀ i, HasFDerivAt (fun z : ι → ℝ ↦ z i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y := fun i ↦
        hasFDerivAt_apply i y
      have h2 : ∀ i, HasFDerivAt (fun z : ι → ℝ ↦ (A *ᵥ z) i)
          (∑ j, A i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y := fun i ↦
        HasFDerivAt.fun_sum fun j _ ↦ (h1 j).const_mul (A i j)
      have h3 := ((HasFDerivAt.fun_sum (u := univ) fun i _ ↦ (h1 i).mul (h2 i)).mul_const
        (2⁻¹ : ℝ)).add (HasFDerivAt.fun_sum (u := univ) fun i _ ↦ (h1 i).const_mul (b i))
      refine h3.congr_fderiv ?_
      ext w
      rw [hd]
      have h4 := hsym y w
      simp only [dotProduct, mulVec, mul_sum] at h4
      simp only [dotProduct, mulVec, add_apply, smul_apply, sum_apply, smul_eq_mul,
        ContinuousLinearMap.proj_apply, sum_add_distrib, add_mul, mul_sum, sum_mul, mul_add,
        Pi.add_apply] at h4 ⊢
      have h5 : ∑ i, ∑ j, w i * (A i j * y j) = ∑ i, ∑ j, A i j * y j * w i :=
        sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
      simp only [← mul_sum] at h4 h5 ⊢
      linarith
  refine greedyCoordinateDescent_sub_le (f := fun z ↦ z ⬝ᵥ A *ᵥ z / 2 + b ⬝ᵥ z)
    (G := fun z ↦ A *ᵥ z + b) ?_ hG hc0 (abs_mulVec_add_sub_le hc b) hi hx hR k
  refine (convexOn_iff_forall_bregmanDist_nonneg convex_univ
    fun y _ ↦ (hG y).hasFDerivWithinAt).2 fun y _ z _ ↦ ?_
  have h1 : 0 ≤ (y - z) ⬝ᵥ A *ᵥ (y - z) := by simpa using hA.dotProduct_mulVec_nonneg (y - z)
  have h2 := hsym y z
  rw [bregmanDist, hd]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub] at h1
  rw [add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (A *ᵥ z) y,
    dotProduct_comm (A *ᵥ z) z]
  linarith

/-- The Lipschitz constant of `x ↦ A x + b` for the Euclidean norm is the operator norm `‖A‖`; it is
at least the constant for the `ℓ₁` norm, the largest entry of `A`
[Beck, Example 10.74][Beck]. -/
theorem abs_apply_le_norm_toEuclideanCLM [DecidableEq ι] (A : Matrix ι ι ℝ) (i j : ι) :
    |A i j| ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ := by
  have h := (toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm (EuclideanSpace.single j 1)
  have h1 := PiLp.norm_apply_le (toEuclideanCLM (n := ι) (𝕜 := ℝ) A (EuclideanSpace.single j 1)) i
  simp only [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) (h1.trans h)
  rw [Real.norm_eq_abs]
  simp [ofLp_toEuclideanCLM]

/-- The gain in the Lipschitz constant is at most a factor of the dimension: if all entries of the
`n × n` matrix `A` are at most `c` in absolute value, its Euclidean operator norm is at most
`n c`. -/
theorem norm_toEuclideanCLM_le_card_mul [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ i j, |A i j| ≤ c) : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ ≤ Fintype.card ι * c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  have hA : ∀ i, ∑ j, A i j ^ 2 ≤ Fintype.card ι * c ^ 2 := fun i ↦ by
    refine (sum_le_card_nsmul univ _ (c ^ 2) fun j _ ↦ sq_le_sq' ?_ ?_).trans_eq (by simp)
    exacts [(abs_le.1 (hc i j)).1, (abs_le.1 (hc i j)).2]
  have h : ∀ i, (∑ j, A i j * x j) ^ 2 ≤ Fintype.card ι * c ^ 2 * ‖x‖ ^ 2 := fun i ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact (sum_mul_sq_le_sq_mul_sq univ (A i) fun j ↦ x j).trans
      (mul_le_mul_of_nonneg_right (hA i) (sum_nonneg fun j _ ↦ sq_nonneg _))
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, (toEuclideanCLM (n := ι) (𝕜 := ℝ) A x) i ^ 2 = ∑ i, (∑ j, A i j * x j) ^ 2 := by
        simp [ofLp_toEuclideanCLM, mulVec, dotProduct]
    _ ≤ ∑ _i : ι, Fintype.card ι * c ^ 2 * ‖x‖ ^ 2 := sum_le_sum fun i _ ↦ h i
    _ = (Fintype.card ι * c * ‖x‖) ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- **Where greedy coordinate descent has the better constant** [Beck, Example 10.76][Beck]: for
`A = J + d I`, `J` the matrix of ones and `d ≥ 0`, the largest entry is `1 + d`, but the Euclidean
operator norm is at least `n + d`. -/
theorem card_add_le_norm_toEuclideanCLM [DecidableEq ι] [Nonempty ι] {d : ℝ} (hd : 0 ≤ d) :
    (∀ i j : ι, |(of (fun _ _ ↦ 1) + d • (1 : Matrix ι ι ℝ) : Matrix ι ι ℝ) i j| ≤ 1 + d) ∧
      Fintype.card ι + d ≤
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ)
          (of (fun _ _ ↦ 1) + d • (1 : Matrix ι ι ℝ) : Matrix ι ι ℝ)‖ := by
  constructor
  · intro i j
    rcases eq_or_ne i j with rfl | h
    · simp [abs_of_nonneg (show 0 ≤ 1 + d by linarith)]
    · simp [h, hd]
  · set A : Matrix ι ι ℝ := of (fun _ _ ↦ 1) + d • (1 : Matrix ι ι ℝ)
    set e : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ 1
    have he : 0 < ‖e‖ := norm_pos_iff.2 fun h ↦ by
      obtain ⟨i⟩ := ‹Nonempty ι›
      simpa [e] using congrArg (fun z : EuclideanSpace ℝ ι ↦ z i) h
    have h1 : toEuclideanCLM (n := ι) (𝕜 := ℝ) A e = (Fintype.card ι + d : ℝ) • e := by
      ext i
      simp [A, e, mulVec, dotProduct]
    have h2 := (toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm e
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
    exact le_of_mul_le_mul_right h2 he

end Coordinate

end ConvexAnalysis
