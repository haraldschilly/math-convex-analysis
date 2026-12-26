/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.CuttingPlaneModel
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A slow worst case of Kelley's method

The minimizers of the cutting plane model need not be unique, and with an unfavourable choice of
them Kelley's method needs a number of iterations that grows exponentially with the dimension. This
file formalizes the example of Nemirovskii and Yudin in the form of
[Nesterov, Example 3.3.1][Nesterov]: the function `f (y, x) = max (|y|) (‖x‖²)` on the unit ball of
`ℝ × E`, with the minimum `0` at the origin.

From the second model on, the minimal value of the model is `0`, and every point `(0, x)` of the
ball that satisfies the cuts `2 ⟪w, x⟫ ≤ ‖w‖²` of the earlier test points `(0, w)` is a minimizer.
If there are `N` unit vectors with pairwise inner products at most `1 / 2`, these can be the next
`N` test points, then their halves, and so on, and the value of `f` decreases by the factor `1 / 4`
only once in `N` iterations. In dimension `n` there are at least `(2 / √3) ^ n` such vectors.

## Main definitions

* `ConvexAnalysis.KelleyLowerBound.objective`: the function `f (y, x) = max (|y|) (‖x‖²)`.
* `ConvexAnalysis.KelleyLowerBound.testPoint w`: the test points `(1, 0), (-1, 0), (0, w 0),
  (0, w 1), …`, with the subgradients `ConvexAnalysis.KelleyLowerBound.testSubgradient w`.

## Main statements

* `ConvexAnalysis.KelleyLowerBound.isKelleyRun_testPoint`: these points are a run of Kelley's method
  on the unit ball, if `‖w i‖ ≤ 1` and `2 ⟪w i, w j⟫ ≤ ‖w i‖²` for `i < j`.
* `ConvexAnalysis.KelleyLowerBound.exists_isKelleyRun_of_inner_le`: with `N` unit vectors with
  pairwise inner products at most `1 / 2` there is a run with the record values
  `(1 / 4) ^ ⌊(k - 2) / N⌋` (with `k - 2 = 0` for `k ≤ 2`).
* `ConvexAnalysis.KelleyLowerBound.exists_inner_le_half`: in dimension `n ≥ 1` there are at least
  `(2 / √3) ^ n` such unit vectors.
* `ConvexAnalysis.KelleyLowerBound.exists_isKelleyRun_rpow_le`: **the slow worst case**
  [Nesterov, Example 3.3.1][Nesterov]: for `dim E = n ≥ 1` and one choice
  of the minimizers of the models there is a run whose record values are at
  least `(1 / 4) ^ (k (√3 / 2) ^ n)`, so that in this run a record value of at most `ε` needs
  `k ≥ (2 / √3) ^ n log (1 / ε) / (2 log 2)`.
* `ConvexAnalysis.KelleyLowerBound.exists_isKelleyRun_bestValue_eq_one`: if `E` has an infinite
  orthonormal family, there is a run with record value `1` for ever. So in the convergence theorem
  `ConvexAnalysis.IsKelleyRun.tendsto_gap`, total boundedness of `Q` cannot be replaced by
  boundedness.
* `ConvexAnalysis.KelleyLowerBound.exists_isKelleyRun_apply_two_eq_zero`: with another choice of the
  minimizers, the run from the same starting point reaches the minimum with its third test point.

## Implementation notes

* The statements are about **one choice** of the minimizers of the models, as in the book; they give
  no lower bound for a method that chooses among the minimizers by a rule.
* The book bounds the number of steps with test points on the unit sphere by comparing the surface
  of the sphere with the surface of a cap. Here volumes of balls take the place of surfaces: the
  part of the unit ball in the cone `⟪u, x⟫ ≥ ‖x‖ / 2` around a unit vector `u` lies in the ball of
  radius `√3 / 2` around `u / 2`. This gives `(2 / √3) ^ n` where the book has
  `(2 / √3) ^ (n - 1)`, so the bounds here imply the printed ones. The estimate of the book compares
  a cap with half of the sphere; used in full, it gives the larger number `2 (2 / √3) ^ (n - 1)`.
* The first two test points are not on the sphere of `E`, and the number `N` of steps with the same
  value is an integer. Both are accounted for in the exact record values `(1 / 4) ^ ⌊(k - 2) / N⌋`,
  and the printed exponent `k / N` is correct as a lower bound.
* The space `ℝ × E` has the Euclidean norm, that is `WithLp 2 (ℝ × E)`, of dimension `n + 1`.
* Mathlib has no result on the example or on the number of points of a sphere with large pairwise
  angles (December 2026, including open pull requests, searched for sphere packing and cap).
  ReasBook (branch `v4.30.0`) has the function of the example, its minimizer and the comparison of a
  cap with half of the sphere (its Propositions 3.48 and 3.49); its Theorem 3.56 gives the lower
  bound for some sequence of test points, not for a run of Kelley's method.

## References

* [Y. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Section
  3.3.2.
* [A. S. Nemirovsky, D. B. Yudin, *Problem Complexity and Method Efficiency in
  Optimization*][NemirovskiiYudin1983], Wiley, 1983, the source of the example according to
  Nesterov's bibliographical comments.

## Tags

Kelley's method, cutting plane, lower complexity bound, curse of dimensionality
-/

@[expose] public section

open Set Filter Topology Metric Finset MeasureTheory
open scoped InnerProductSpace NNReal

namespace ConvexAnalysis

namespace KelleyLowerBound

open CuttingPlaneModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The objective `f (y, x) = max (|y|) (‖x‖²)` of [Nesterov, Example 3.3.1][Nesterov]. -/
noncomputable def objective (z : WithLp 2 (ℝ × E)) : ℝ := max |z.fst| (‖z.snd‖ ^ 2)

/-- The test points `(1, 0), (-1, 0), (0, w 0), (0, w 1), …`. -/
def testPoint (w : ℕ → E) : ℕ → WithLp 2 (ℝ × E)
  | 0 => WithLp.toLp 2 (1, 0)
  | 1 => WithLp.toLp 2 (-1, 0)
  | i + 2 => WithLp.toLp 2 (0, w i)

/-- The subgradients `(1, 0), (-1, 0), (0, 2 w 0), (0, 2 w 1), …` of the objective at the test
points. -/
noncomputable def testSubgradient (w : ℕ → E) : ℕ → WithLp 2 (ℝ × E)
  | 0 => WithLp.toLp 2 (1, 0)
  | 1 => WithLp.toLp 2 (-1, 0)
  | i + 2 => WithLp.toLp 2 (0, (2 : ℝ) • w i)

variable {w : ℕ → E} {i k : ℕ}

omit [InnerProductSpace ℝ E] in
/-- The objective is nonnegative. -/
theorem objective_nonneg (z : WithLp 2 (ℝ × E)) : 0 ≤ objective z :=
  (abs_nonneg _).trans (le_max_left _ _)

omit [InnerProductSpace ℝ E] in
/-- The objective has the value `0` at the origin, its minimum. -/
@[simp]
theorem objective_zero : objective (0 : WithLp 2 (ℝ × E)) = 0 := by simp [objective]

/-- The objective is convex. -/
theorem convexOn_objective : ConvexOn ℝ univ (objective (E := E)) := by
  have h1 : ConvexOn ℝ univ fun z : WithLp 2 (ℝ × E) ↦ |z.fst| :=
    (convexOn_norm convex_univ).comp_linearMap (WithLp.fstₗ 2 ℝ ℝ E)
  have h2 : ConvexOn ℝ univ fun z : WithLp 2 (ℝ × E) ↦ ‖z.snd‖ ^ 2 :=
    ((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).comp_linearMap
      (WithLp.sndₗ 2 ℝ ℝ E)
  exact h1.sup h2

omit [InnerProductSpace ℝ E] in
/-- The value of the objective at the first two test points is `1`. -/
theorem objective_testPoint_of_lt (hi : i < 2) : objective (testPoint w i) = 1 := by
  interval_cases i <;> simp [objective, testPoint]

omit [InnerProductSpace ℝ E] in
/-- The value of the objective at the later test points. -/
@[simp]
theorem objective_testPoint_add_two : objective (testPoint w (i + 2)) = ‖w i‖ ^ 2 := by
  simp [objective, testPoint]

/-- The first cut is `(y, x) ↦ y`. -/
theorem linearizationCut_zero (z : WithLp 2 (ℝ × E)) :
    linearizationCut objective (testSubgradient w 0) (testPoint w 0) z = z.fst := by
  simp [linearizationCut, objective, testPoint, testSubgradient, WithLp.prod_inner_apply]

/-- The second cut is `(y, x) ↦ -y`. -/
theorem linearizationCut_one (z : WithLp 2 (ℝ × E)) :
    linearizationCut objective (testSubgradient w 1) (testPoint w 1) z = -z.fst := by
  simp [linearizationCut, objective, testPoint, testSubgradient, WithLp.prod_inner_apply]

/-- The later cuts are `(y, x) ↦ 2 ⟪w i, x⟫ - ‖w i‖²`. -/
theorem linearizationCut_add_two (z : WithLp 2 (ℝ × E)) :
    linearizationCut objective (testSubgradient w (i + 2)) (testPoint w (i + 2)) z =
      2 * ⟪w i, z.snd⟫_ℝ - ‖w i‖ ^ 2 := by
  rw [linearizationCut, objective_testPoint_add_two]
  simp only [testPoint, testSubgradient, WithLp.prod_inner_apply, inner_zero_left, zero_add,
    real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
  simp only [WithLp.snd]
  ring

/-- The cuts are at most the objective. -/
theorem linearizationCut_le_objective (w : ℕ → E) (i : ℕ) (z : WithLp 2 (ℝ × E)) :
    linearizationCut objective (testSubgradient w i) (testPoint w i) z ≤ objective z := by
  match i with
  | 0 => exact linearizationCut_zero z ▸ (le_abs_self _).trans (le_max_left _ _)
  | 1 => exact linearizationCut_one z ▸ (neg_le_abs _).trans (le_max_left _ _)
  | i + 2 =>
    rw [linearizationCut_add_two]
    refine le_trans ?_ (le_max_right _ _)
    have h := sq_nonneg ‖w i - z.snd‖
    rw [norm_sub_sq_real] at h
    linarith

/-- The vectors `testSubgradient w i` are subgradients of the objective at the test points. -/
theorem hasSubgradientAt_testSubgradient (w : ℕ → E) (i : ℕ) :
    HasSubgradientAt (fun z ↦ (objective z : EReal)) (testSubgradient w i) (testPoint w i) := by
  refine hasSubgradientAt_coe_iff.2 fun z ↦ ?_
  have h := linearizationCut_le_objective w i z
  rw [linearizationCut] at h
  rw [real_inner_comm]
  linarith

omit [InnerProductSpace ℝ E] in
/-- The test points lie in the unit ball if the `w i` do. -/
theorem testPoint_mem (hw : ∀ i, ‖w i‖ ≤ 1) (i : ℕ) : testPoint w i ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  match i with
  | 0 => simp [testPoint]
  | 1 => simp [testPoint]
  | i + 2 => simpa [testPoint] using hw i

/-- From the second model on, the model is nonnegative. -/
theorem model_nonneg (hk : 1 ≤ k) (z : WithLp 2 (ℝ × E)) :
    0 ≤ model objective (testPoint w) (testSubgradient w) k z := by
  have h1 := linearizationCut_le_model (f := objective) (x := testPoint w)
    (g := testSubgradient w) (zero_le_one.trans hk) z
  have h2 := linearizationCut_le_model (f := objective) (x := testPoint w)
    (g := testSubgradient w) hk z
  rw [linearizationCut_zero] at h1
  rw [linearizationCut_one] at h2
  linarith

/-- The model of the first `k + 2` test points vanishes at the next one, if the point satisfies the
earlier cuts. -/
theorem model_testPoint_add_two (hw : ∀ i j, i < j → 2 * ⟪w i, w j⟫_ℝ ≤ ‖w i‖ ^ 2) (k : ℕ) :
    model objective (testPoint w) (testSubgradient w) (k + 1) (testPoint w (k + 2)) = 0 := by
  refine le_antisymm (model_le_iff.2 fun i hi ↦ ?_) (model_nonneg (by omega) _)
  match i with
  | 0 => exact (linearizationCut_zero _).le
  | 1 => exact (linearizationCut_one _).le.trans (by simp [testPoint])
  | i + 2 =>
    rw [linearizationCut_add_two]
    simpa [testPoint] using hw i k (by omega)

/-- **Runs of Kelley's method** on the unit ball for `f (y, x) = max (|y|) (‖x‖²)`: the points
`(1, 0), (-1, 0), (0, w 0), (0, w 1), …` are a run, if `‖w i‖ ≤ 1` and every `w j` satisfies the
cuts `2 ⟪w i, w j⟫ ≤ ‖w i‖²` of the earlier `w i`. -/
theorem isKelleyRun_testPoint (hw1 : ∀ i, ‖w i‖ ≤ 1)
    (hw : ∀ i j, i < j → 2 * ⟪w i, w j⟫_ℝ ≤ ‖w i‖ ^ 2) :
    IsKelleyRun objective (closedBall 0 1) (testPoint w) (testSubgradient w) where
  hasSubgradientAt k :=
    (hasSubgradientAt_testSubgradient w k).coe_add_convexIndicator (testPoint_mem hw1 k)
  isMinOn k := by
    rcases k with _ | k
    · intro z hz
      show model _ _ _ 0 _ ≤ model _ _ _ 0 z
      refine (model_le_iff.2 fun i hi ↦ ?_).trans (linearizationCut_le_model le_rfl z)
      obtain rfl : i = 0 := by omega
      rw [linearizationCut_zero, linearizationCut_zero]
      have h1 : ‖z‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 hz)
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] at h1
      have h2 : z.fst ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z.snd‖]
      exact (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h2)).1
    · intro z _
      exact (model_testPoint_add_two hw k).le.trans (model_nonneg (by omega) z)

/-- From the second model on, its minimal value is the minimum `0` of the objective, so the gap is
the record value. -/
theorem gap_eq_bestValue (hw1 : ∀ i, ‖w i‖ ≤ 1)
    (hw : ∀ i j, i < j → 2 * ⟪w i, w j⟫_ℝ ≤ ‖w i‖ ^ 2) (hk : 1 ≤ k) :
    gap objective (testPoint w) (testSubgradient w) (closedBall 0 1) k =
      bestValue objective (testPoint w) k := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [gap, (isKelleyRun_testPoint hw1 hw).minValue_eq, model_testPoint_add_two hw, sub_zero]

/-! ### Slow runs -/

/-- The stages of a slow run: `N` unit vectors, then their halves, then their quarters, … -/
noncomputable def stage {N : ℕ} [NeZero N] (u : Fin N → E) (i : ℕ) : E :=
  (1 / 2 : ℝ) ^ (i / N) • u (Fin.ofNat N i)

variable {N : ℕ} [NeZero N] {u : Fin N → E}

/-- The norms of the stages. -/
theorem norm_stage (hu : ∀ i, ‖u i‖ = 1) (i : ℕ) : ‖stage u i‖ = (1 / 2 : ℝ) ^ (i / N) := by
  rw [stage, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]

/-- The vectors of the stages satisfy the cuts of the earlier ones. -/
theorem two_mul_inner_stage_le (hu : ∀ i, ‖u i‖ = 1)
    (huv : Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ ≤ 1 / 2) {i j : ℕ} (hij : i < j) :
    2 * ⟪stage u i, stage u j⟫_ℝ ≤ ‖stage u i‖ ^ 2 := by
  have hdiv : i / N ≤ j / N := Nat.div_le_div_right hij.le
  have ha : (0 : ℝ) < (1 / 2) ^ (i / N) := by positivity
  have hb : (0 : ℝ) < (1 / 2) ^ (j / N) := by positivity
  rw [norm_stage hu, stage, stage, real_inner_smul_left, real_inner_smul_right]
  rcases hdiv.eq_or_lt with heq | hlt
  · -- two different vectors of the same stage
    have hne : Fin.ofNat N i ≠ Fin.ofNat N j := fun h ↦ by
      have hmod : i % N = j % N := by simpa [Fin.ext_iff] using h
      have h1 := Nat.div_add_mod i N
      have h2 := Nat.div_add_mod j N
      rw [heq, hmod] at h1
      omega
    have h := mul_le_mul_of_nonneg_left (huv hne) (mul_pos ha hb).le
    rw [← heq] at h ⊢
    nlinarith
  · -- the later vector is at most half as long
    have h1 : ⟪u (Fin.ofNat N i), u (Fin.ofNat N j)⟫_ℝ ≤ 1 := by
      simpa [hu] using real_inner_le_norm (u (Fin.ofNat N i)) (u (Fin.ofNat N j))
    have h2 : (1 / 2 : ℝ) ^ (j / N) ≤ (1 / 2) ^ (i / N) * (1 / 2) := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_pos ha hb).le
    have h4 := mul_le_mul_of_nonneg_left h2 ha.le
    nlinarith

omit [InnerProductSpace ℝ E] in
/-- The record values for test points with decreasing norms `‖w i‖ ≤ 1`. -/
theorem bestValue_testPoint (hw1 : ∀ i, ‖w i‖ ≤ 1) (hw : Antitone fun i ↦ ‖w i‖)
    (hw0 : ‖w 0‖ = 1) (k : ℕ) : bestValue objective (testPoint w) k = ‖w (k - 2)‖ ^ 2 := by
  refine le_antisymm ?_ (le_bestValue_iff.2 fun i hi ↦ ?_)
  · rcases lt_or_ge k 2 with hk | hk
    · rw [show k - 2 = 0 by omega, hw0]
      exact (bestValue_le k.zero_le).trans (by rw [objective_testPoint_of_lt two_pos]; norm_num)
    · obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      exact (bestValue_le le_rfl).trans (by simp)
  · rcases lt_or_ge i 2 with hi2 | hi2
    · rw [objective_testPoint_of_lt hi2]
      exact pow_le_one₀ (norm_nonneg _) (hw1 _)
    · obtain ⟨i, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      rw [objective_testPoint_add_two]
      exact pow_le_pow_left₀ (norm_nonneg _) (hw (by omega)) 2

/-- **Slow runs of Kelley's method from separated unit vectors**: with `N` unit vectors of `E` whose
pairwise inner products are at most `1 / 2`, Kelley's method for `f (y, x) = max (|y|) (‖x‖²)` on
the unit ball of `ℝ × E` has a run from `(1, 0)` with the record values `(1 / 4) ^ ⌊(k - 2) / N⌋`,
where `k - 2` is `0` for `k ≤ 2`. For `k ≥ 1` this is also the gap. -/
theorem exists_isKelleyRun_of_inner_le (hu : ∀ i, ‖u i‖ = 1)
    (huv : Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ ≤ 1 / 2) :
    ∃ x g : ℕ → WithLp 2 (ℝ × E), x 0 = WithLp.toLp 2 (1, 0) ∧
      IsKelleyRun objective (closedBall 0 1) x g ∧
      (∀ k, bestValue objective x k = (1 / 4) ^ ((k - 2) / N)) ∧
      ∀ k, 1 ≤ k → gap objective x g (closedBall 0 1) k = (1 / 4) ^ ((k - 2) / N) := by
  have h1 : ∀ i, ‖stage u i‖ ≤ 1 := fun i ↦ by
    rw [norm_stage hu]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : ∀ i j, i < j → 2 * ⟪stage u i, stage u j⟫_ℝ ≤ ‖stage u i‖ ^ 2 := fun _ _ hij ↦
    two_mul_inner_stage_le hu huv hij
  have h3 : ∀ k, bestValue objective (testPoint (stage u)) k = (1 / 4) ^ ((k - 2) / N) := by
    intro k
    rw [bestValue_testPoint h1 (fun i j hij ↦ ?_) (by simp [norm_stage hu]), norm_stage hu,
      ← pow_mul, mul_comm, pow_mul]
    · norm_num
    · simp only [norm_stage hu]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right hij)
  exact ⟨testPoint (stage u), testSubgradient (stage u), rfl, isKelleyRun_testPoint h1 h2, h3,
    fun k hk ↦ (gap_eq_bestValue h1 h2 hk).trans (h3 k)⟩

/-- **Kelley's method need not converge on bounded sets of infinite dimension**: if `E` has an
infinite orthonormal family, the method for `f (y, x) = max (|y|) (‖x‖²)` on the unit ball of
`ℝ × E` has a run with subgradients of norm at most `2` whose record values are all `1`, while the
minimum is `0`. -/
theorem exists_isKelleyRun_bestValue_eq_one {e : ℕ → E} (he : Orthonormal ℝ e) :
    ∃ x g : ℕ → WithLp 2 (ℝ × E), IsKelleyRun objective (closedBall 0 1) x g ∧
      (∀ i, ‖g i‖ ≤ 2) ∧ ∀ k, bestValue objective x k = 1 := by
  have h1 : ∀ i, ‖e i‖ ≤ 1 := fun i ↦ (he.1 i).le
  refine ⟨testPoint e, testSubgradient e, isKelleyRun_testPoint h1 fun i j hij ↦ ?_, fun i ↦ ?_,
    fun k ↦ ?_⟩
  · rw [he.2 hij.ne]
    simp
  · refine le_of_sq_le_sq ?_ two_pos.le
    rw [WithLp.prod_norm_sq_eq_of_L2]
    match i with
    | 0 => norm_num [testSubgradient]
    | 1 => norm_num [testSubgradient]
    | i + 2 => norm_num [testSubgradient, norm_smul, he.1 i]
  · rw [bestValue_testPoint h1 (by simp [he.1, antitone_const]) (he.1 0), he.1, one_pow]

/-- **A lucky run**: with another choice of the minimizers, Kelley's method from the same starting
point `(1, 0)` reaches the minimizer `0` of `f (y, x) = max (|y|) (‖x‖²)` with its third test
point. -/
theorem exists_isKelleyRun_apply_two_eq_zero :
    ∃ x g : ℕ → WithLp 2 (ℝ × E), x 0 = WithLp.toLp 2 (1, 0) ∧
      IsKelleyRun objective (closedBall 0 1) x g ∧ x 2 = 0 :=
  ⟨testPoint 0, testSubgradient 0, rfl, isKelleyRun_testPoint (by simp) (by simp), rfl⟩

/-! ### Separated unit vectors -/

/-- The unit ball around `0` intersected with the cone `‖x‖ / 2 ≤ ⟪u, x⟫` around a unit vector `u`
lies in the ball of radius `√3 / 2` around `u / 2`. -/
theorem mem_closedBall_half_smul {u x : E} (hu : ‖u‖ = 1) (hx : ‖x‖ ≤ 1)
    (h : ‖x‖ / 2 ≤ ⟪u, x⟫_ℝ) : x ∈ closedBall ((1 / 2 : ℝ) • u) (√3 / 2) := by
  rw [mem_closedBall, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, real_inner_comm, div_pow,
    Real.sq_sqrt (by norm_num), Real.norm_of_nonneg (by norm_num)]
  nlinarith [norm_nonneg x]

variable [FiniteDimensional ℝ E]

/-- If fewer than `(2 / √3) ^ n` unit vectors are given in dimension `n ≥ 1`, there is a unit vector
that has inner products at most `1 / 2` with all of them. -/
theorem exists_norm_eq_one_forall_inner_le (hn : 0 < Module.finrank ℝ E) {U : Finset E}
    (hU : ∀ u ∈ U, ‖u‖ = 1) (hcard : (#U : ℝ) < (2 / √3) ^ Module.finrank ℝ E) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ u ∈ U, ⟪u, v⟫_ℝ ≤ 1 / 2 := by
  have : Nontrivial E := Module.finrank_pos_iff.1 hn
  by_contra! hcon
  borelize E
  let μ : Measure E := Measure.addHaar
  -- the balls of radius `√3 / 2` around the `u / 2` cover the unit ball
  have hcov : closedBall (0 : E) 1 ⊆ ⋃ u ∈ U, closedBall ((1 / 2 : ℝ) • u) (√3 / 2) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_iUnion₂]
    rcases eq_or_ne x 0 with rfl | hx0
    · obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
      obtain ⟨u, hu, -⟩ := hcon v hv
      exact ⟨u, hu, mem_closedBall_half_smul (hU u hu) hx (by simp)⟩
    · obtain ⟨u, hu, h⟩ := hcon (‖x‖⁻¹ • x) (norm_smul_inv_norm hx0)
      refine ⟨u, hu, mem_closedBall_half_smul (hU u hu) hx ?_⟩
      rw [real_inner_smul_right, inv_mul_eq_div, lt_div_iff₀ (norm_pos_iff.2 hx0)] at h
      linarith
  have hball : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  have h1 : μ.real (closedBall (0 : E) 1) ≤
      ∑ u ∈ U, μ.real (closedBall ((1 / 2 : ℝ) • u) (√3 / 2)) :=
    (measureReal_mono hcov ((measure_biUnion_lt_top U.finite_toSet
      fun _ _ ↦ measure_closedBall_lt_top).ne)).trans (measureReal_biUnion_finset_le _ _)
  have h2 : ∀ (c : E) {r : ℝ}, 0 ≤ r →
      μ.real (closedBall c r) = r ^ Module.finrank ℝ E * μ.real (ball (0 : E) 1) := fun c r hr ↦ by
    rw [measureReal_def, Measure.addHaar_closedBall μ c hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  rw [h2 _ zero_le_one, sum_congr rfl fun u _ ↦ h2 _ (by positivity : (0 : ℝ) ≤ √3 / 2),
    sum_const, nsmul_eq_mul, one_pow, ← mul_assoc] at h1
  have h3 := le_of_mul_le_mul_right h1 hball
  have h4 : (2 / √3 : ℝ) ^ Module.finrank ℝ E * (√3 / 2) ^ Module.finrank ℝ E = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ (by positivity), div_self two_ne_zero, one_pow]
  have h5 := mul_lt_mul_of_pos_right hcard
    (show 0 < (√3 / 2 : ℝ) ^ Module.finrank ℝ E by positivity)
  linarith

/-- **Many separated unit vectors**: in dimension `n ≥ 1` there are `⌈(2 / √3) ^ n⌉` unit vectors
with pairwise inner products at most `1 / 2`, that is with pairwise angles at least `60°`. -/
theorem exists_inner_le_half (hn : 0 < Module.finrank ℝ E) :
    ∃ u : Fin ⌈(2 / √3 : ℝ) ^ Module.finrank ℝ E⌉₊ → E,
      (∀ i, ‖u i‖ = 1) ∧ Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ ≤ 1 / 2 := by
  classical
  have key : ∀ m ≤ ⌈(2 / √3 : ℝ) ^ Module.finrank ℝ E⌉₊, ∃ U : Finset E, #U = m ∧
      (∀ u ∈ U, ‖u‖ = 1) ∧ ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ⟪u, v⟫_ℝ ≤ 1 / 2 := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨∅, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨U, hUm, hU1, hU⟩ := ih (by omega)
      obtain ⟨v, hv, hvU⟩ := exists_norm_eq_one_forall_inner_le hn hU1
        (by rw [hUm]; exact Nat.lt_ceil.1 hm)
      have hvn : v ∉ U := fun h ↦ by
        have := hvU v h
        rw [real_inner_self_eq_norm_sq, hv] at this
        norm_num at this
      refine ⟨insert v U, by rw [card_insert_of_notMem hvn, hUm], by simpa [hv] using hU1, ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with rfl | ha' <;>
        rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · rw [real_inner_comm]
        exact hvU b hb'
      · exact hvU a ha'
      · exact hU a ha' b hb' hab
  obtain ⟨U, hUm, hU1, hU⟩ := key _ le_rfl
  let e := (U.equivFinOfCardEq hUm).symm
  exact ⟨fun i ↦ e i, fun i ↦ hU1 _ (e i).2, fun i j hij ↦ hU _ (e i).2 _ (e j).2
    fun h ↦ hij (e.injective (Subtype.ext h))⟩

/-- **The slow worst case of Kelley's method** [Nesterov, Example 3.3.1][Nesterov]: let `E` have the
dimension `n ≥ 1`. Kelley's method for the convex function `f (y, x) = max (|y|) (‖x‖²)`, with the
minimum `0`, on the unit ball of `ℝ × E` has a run from `(1, 0)`, for one choice of the minimizers
of the models, such that

* the record value after `k + 1` test points is at least `(1 / 4) ^ (k (√3 / 2) ^ n)`, and
* a record value of at most `ε > 0` needs `k ≥ (2 / √3) ^ n log (1 / ε) / (2 log 2)`.

The book has the exponent `n - 1` in place of `n`, which is weaker. -/
theorem exists_isKelleyRun_rpow_le (hn : 0 < Module.finrank ℝ E) :
    ∃ x g : ℕ → WithLp 2 (ℝ × E), x 0 = WithLp.toLp 2 (1, 0) ∧
      IsKelleyRun objective (closedBall 0 1) x g ∧
      (∀ k : ℕ, (1 / 4 : ℝ) ^ (k * (√3 / 2) ^ Module.finrank ℝ E) ≤ bestValue objective x k) ∧
      ∀ (k : ℕ) (ε : ℝ), 0 < ε → bestValue objective x k ≤ ε →
        1 / (2 * Real.log 2) * (2 / √3) ^ Module.finrank ℝ E * Real.log (1 / ε) ≤ k := by
  obtain ⟨N, hN, hN0, u, hu, huv⟩ : ∃ N : ℕ, (2 / √3 : ℝ) ^ Module.finrank ℝ E ≤ N ∧ N ≠ 0 ∧
      ∃ u : Fin N → E, (∀ i, ‖u i‖ = 1) ∧ Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ ≤ 1 / 2 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_pos.2 (by positivity)).ne', exists_inner_le_half hn⟩
  have : NeZero N := ⟨hN0⟩
  set n := Module.finrank ℝ E
  have hpos : (0 : ℝ) < (2 / √3) ^ n := by positivity
  have hinv : (√3 / 2 : ℝ) ^ n = ((2 / √3) ^ n)⁻¹ := by rw [← inv_pow, inv_div]
  obtain ⟨x, g, hx0, hx, hrec, -⟩ := exists_isKelleyRun_of_inner_le hu huv
  have hle : ∀ k : ℕ, (1 / 4 : ℝ) ^ (k * (√3 / 2) ^ n) ≤ bestValue objective x k := fun k ↦ by
    rw [hrec, ← Real.rpow_natCast (1 / 4)]
    refine Real.rpow_le_rpow_of_exponent_ge (x := 1 / 4) (by norm_num) (by norm_num) ?_
    calc (((k - 2) / N : ℕ) : ℝ) ≤ ((k - 2 : ℕ) : ℝ) / N := Nat.cast_div_le
      _ ≤ k / (2 / √3) ^ n := div_le_div₀ (by positivity) (by exact_mod_cast k.sub_le 2) hpos
        hN
      _ = k * (√3 / 2) ^ n := by rw [hinv, div_eq_mul_inv]
  refine ⟨x, g, hx0, hx, hle, fun k ε hε hk ↦ ?_⟩
  have h1 := Real.log_le_log (by positivity) ((hle k).trans hk)
  have h4 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  rw [Real.log_rpow (by norm_num), h4, hinv] at h1
  rw [one_div ε, Real.log_inv, mul_right_comm, one_div_mul_eq_div, div_mul_eq_mul_div,
    div_le_iff₀ hlog]
  have h2 := mul_le_mul_of_nonneg_right (neg_le_neg h1) hpos.le
  have h3 : -(k * ((2 / √3 : ℝ) ^ n)⁻¹ * -(2 * Real.log 2)) * (2 / √3) ^ n =
      k * (2 * Real.log 2) := by
    field_simp
  linarith

end KelleyLowerBound

end ConvexAnalysis
