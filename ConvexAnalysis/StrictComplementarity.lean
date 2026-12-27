/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.LinearProgramming
public import ConvexAnalysis.RelativeInterior

/-!
# Strict complementarity in linear programming

If a linear program and its dual are feasible, they have solutions `x` and `y` for which, in each
coordinate, exactly one of `x j` and the dual slack `c j - (yᵀ A) j` is positive (Goldman and
Tucker). Complementary slackness alone says only that at most one of them is.

## Main statements

* `ConvexAnalysis.exists_lp_strictly_complementary`: **the theorem of Goldman and Tucker**;
  `ConvexAnalysis.exists_lp_strictly_complementary_iff`: such solutions exist iff both programs are
  feasible.
* `ConvexAnalysis.isMinOn_lp_iff_forall_eq_zero`, `ConvexAnalysis.isMaxOn_lp_dual_iff_forall_eq`:
  such a pair describes the optimal faces of both programs.
* `ConvexAnalysis.mem_intrinsicInterior_setOf_isMinOn_lp_iff`,
  `ConvexAnalysis.mem_intrinsicInterior_setOf_isMaxOn_lp_dual_iff`: the relative interiors of the
  optimal faces consist of the strictly complementary solutions.
* `ConvexAnalysis.exists_tucker_complementary`: **Tucker's complementarity theorem**
  [R, Theorem 22.7][R] for a matrix, with unique supports
  (`ConvexAnalysis.tucker_complementary_support_unique`).

## Implementation notes

For a fixed index `j` either some solution has `x j > 0`, or the largest `x j` over the solutions is
`0`; then the duality theorem for this linear program gives a direction in which the dual solution
can be moved so that the slack at `j` becomes positive. Such pairs for
the single indices are combined by induction, with the midpoint in each step.

PaperLib (`Optimization/LinearProgramming/StrictComplementarity.lean`) has the theorem over linearly
ordered fields, for programs in standard and in inequality form, by way of skew-symmetric systems,
and with it a description of the optimal faces. The proof here is independent and nothing is
adapted. ReasBook has [R, Theorem 22.7][R] for an arbitrary subspace of `Fin N → ℝ`, with the
uniqueness of the supports; here the subspace is the kernel of a matrix. Mathlib has no linear
programming duality (2026-12-27).

## References

* [A. J. Goldman, A. W. Tucker, *Theory of Linear Programming*][GoldmanTucker1956], in: H. W. Kuhn,
  A. W. Tucker (eds.), *Linear Inequalities and Related Systems*, Princeton University Press, 1956,
  53–98.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 22.

## Tags

linear programming, strict complementarity, Goldman–Tucker theorem, complementary slackness,
Tucker's complementarity theorem
-/

public section

open Set Matrix Filter Topology

namespace ConvexAnalysis

variable {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)

/-- For one index `j`: if a linear program and its dual have solutions, then they have solutions
`x`, `y` with `x j > 0` or `(yᵀ A) j < c j`. -/
private theorem exists_optimal_pos_apply {x₀ : n → ℝ} {y₀ : m → ℝ} (hx₀ : 0 ≤ x₀)
    (hAx₀ : A *ᵥ x₀ = b) (hy₀ : y₀ ᵥ* A ≤ c) (h₀ : c ⬝ᵥ x₀ = b ⬝ᵥ y₀) (j : n) :
    ∃ x y, 0 ≤ x ∧ A *ᵥ x = b ∧ y ᵥ* A ≤ c ∧ c ⬝ᵥ x = b ⬝ᵥ y ∧
      0 < x j + (c j - (y ᵥ* A) j) := by
  classical
  by_cases hj : ∃ x, 0 ≤ x ∧ A *ᵥ x = b ∧ c ⬝ᵥ x = b ⬝ᵥ y₀ ∧ 0 < x j
  · obtain ⟨x, hx, hAx, hcx, hxj⟩ := hj
    exact ⟨x, y₀, hx, hAx, hy₀, hcx, by linarith [hy₀ j]⟩
  push Not at hj
  -- the program `max x j` over the solutions has the value `0`
  set v := b ⬝ᵥ y₀
  have hfeas : ∀ x : n → ℝ, fromRows A (of fun _ : Unit ↦ c) *ᵥ x = Sum.elim b (fun _ ↦ v) ↔
      A *ᵥ x = b ∧ c ⬝ᵥ x = v := fun x ↦ by
    rw [fromRows_mulVec, Sum.elim_eq_iff]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ congrFun h (), fun h ↦ funext fun _ ↦ h⟩
  obtain ⟨x, w, hx, hAx, hw, hval⟩ := exists_lp_strong_duality
    (fromRows A (of fun _ : Unit ↦ c)) (Sum.elim b fun _ ↦ v) (-Pi.single j 1)
    ⟨x₀, hx₀, (hfeas x₀).2 ⟨hAx₀, h₀⟩⟩ ⟨0, by
      rintro _ ⟨x, ⟨hx, hAx⟩, rfl⟩
      obtain ⟨h1, h2⟩ := (hfeas x).1 hAx
      simpa using hj x hx h1 h2⟩
  obtain ⟨h1, h2⟩ := (hfeas x).1 hAx
  have hxj : x j = 0 := le_antisymm (hj x hx h1 h2) (hx j)
  -- the dual solution is `z` for `A x = b` and `σ` for `c ⬝ᵥ x = v`
  set z : m → ℝ := fun i ↦ w (.inl i)
  set σ : ℝ := w (.inr ())
  have hw' : ∀ k, (z ᵥ* A) k + σ * c k ≤ -(Pi.single j 1 : n → ℝ) k := fun k ↦ by
    have := hw k
    simpa [vecMul, dotProduct, Fintype.sum_sum_type, z, σ] using this
  have hval' : b ⬝ᵥ z + σ * v = 0 := by
    have : -(Pi.single j 1 : n → ℝ) ⬝ᵥ x = b ⬝ᵥ z + v * σ := by
      rw [hval]
      simp [dotProduct, Fintype.sum_sum_type, z, σ]
    rw [neg_dotProduct, single_dotProduct, one_mul, hxj, neg_zero] at this
    linarith
  have hσ : 0 ≤ σ + |σ| := by linarith [neg_abs_le σ]
  have hτ : 0 < 1 + |σ| := by positivity
  -- move from `y₀` in the direction `z + (σ + |σ|) y₀`
  refine ⟨x₀, (1 + |σ|)⁻¹ • (y₀ + z + (σ + |σ|) • y₀), hx₀, hAx₀, fun k ↦ ?_, ?_, ?_⟩
  · simp only [smul_vecMul, add_vecMul, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [inv_mul_le_iff₀ hτ]
    have h3 : 0 ≤ (Pi.single j 1 : n → ℝ) k := by
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    linarith [hw' k, hy₀ k, mul_le_mul_of_nonneg_left (hy₀ k) hσ]
  · rw [h₀, dotProduct_smul, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hτ.ne']
    linarith
  · have h3 : (1 + |σ|)⁻¹ * ((y₀ ᵥ* A) j + (z ᵥ* A) j + (σ + |σ|) * (y₀ ᵥ* A) j) < c j := by
      rw [inv_mul_lt_iff₀ hτ]
      have := hw' j
      rw [Pi.single_eq_same] at this
      linarith [hy₀ j, mul_le_mul_of_nonneg_left (hy₀ j) hσ]
    simp only [smul_vecMul, add_vecMul, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have : 0 ≤ x₀ j := hx₀ j
    linarith

/-- **Strict complementarity** ([Goldman–Tucker][GoldmanTucker1956]): if the linear program
`min c ⬝ᵥ x` subject to `A x = b`, `x ≥ 0` and its dual `max b ⬝ᵥ y` subject to `yᵀ A ≤ c` are
feasible, then they have solutions `x` and `y` such that for every `j` one of `x j` and the slack
`c j - (yᵀ A) j` is positive. By complementary slackness the other one is `0`
(`ConvexAnalysis.exists_lp_strictly_complementary_iff`). Not every pair of solutions has this
property if the solutions are not unique. -/
theorem exists_lp_strictly_complementary (hp : ∃ x, 0 ≤ x ∧ A *ᵥ x = b) (hd : ∃ y, y ᵥ* A ≤ c) :
    ∃ x y, 0 ≤ x ∧ A *ᵥ x = b ∧ y ᵥ* A ≤ c ∧ c ⬝ᵥ x = b ⬝ᵥ y ∧
      ∀ j, 0 < x j + (c j - (y ᵥ* A) j) := by
  classical
  obtain ⟨x₀, y₀, hx₀, hAx₀, hy₀, h₀⟩ := (lp_feasible_and_dual_feasible_iff A b c).1 ⟨hp, hd⟩
  suffices h : ∀ s : Finset n, ∃ x y, 0 ≤ x ∧ A *ᵥ x = b ∧ y ᵥ* A ≤ c ∧ c ⬝ᵥ x = b ⬝ᵥ y ∧
      ∀ j ∈ s, 0 < x j + (c j - (y ᵥ* A) j) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x₀, y₀, hx₀, hAx₀, hy₀, h₀, by simp⟩
  | insert i s _ ih =>
    -- the midpoint of a pair for `s` and a pair for `i`
    obtain ⟨x, y, hx, hAx, hy, hxy, hs⟩ := ih
    obtain ⟨x', y', hx', hAx', hy', hxy', hi⟩ := exists_optimal_pos_apply A b c hx₀ hAx₀ hy₀ h₀ i
    have hslack : ∀ j, x j + (c j - (y ᵥ* A) j) ≥ 0 := fun j ↦
      add_nonneg (hx j) (sub_nonneg.2 (hy j))
    have hslack' : ∀ j, x' j + (c j - (y' ᵥ* A) j) ≥ 0 := fun j ↦
      add_nonneg (hx' j) (sub_nonneg.2 (hy' j))
    refine ⟨(1 / 2 : ℝ) • (x + x'), (1 / 2 : ℝ) • (y + y'), smul_nonneg (by norm_num)
      (add_nonneg hx hx'), ?_, fun j ↦ ?_, ?_, fun j hj ↦ ?_⟩
    · rw [mulVec_smul, mulVec_add, hAx, hAx', ← two_smul ℝ b, smul_smul]
      norm_num
    · simp only [smul_vecMul, add_vecMul, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linarith [hy j, hy' j]
    · simp only [dotProduct_smul, dotProduct_add, hxy, hxy']
    · simp only [smul_vecMul, add_vecMul, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · linarith [hslack j]
      · linarith [hs j hj, hslack' j]

/-- **Strict complementarity, as an equivalence**: a linear program in standard form and its dual
are both feasible iff there are solutions `x`, `y` with `x j > 0` exactly where the dual constraint
`(yᵀ A) j ≤ c j` is active. -/
theorem exists_lp_strictly_complementary_iff :
    ((∃ x, 0 ≤ x ∧ A *ᵥ x = b) ∧ ∃ y, y ᵥ* A ≤ c) ↔
      ∃ x y, 0 ≤ x ∧ A *ᵥ x = b ∧ y ᵥ* A ≤ c ∧ c ⬝ᵥ x = b ⬝ᵥ y ∧
        ∀ j, 0 < x j ↔ (y ᵥ* A) j = c j := by
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨x, y, hx, hAx, hy, hxy, h⟩ := exists_lp_strictly_complementary A b c hp hd
    refine ⟨x, y, hx, hAx, hy, hxy, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩⟩
    · have := (mul_eq_zero.1 ((lp_complementary_slackness A b c hx hAx hy).1 hxy j)).resolve_right
        hj.ne'
      linarith
    · simpa [hj] using h j
  · rintro ⟨x, y, hx, hAx, hy, -⟩
    exact ⟨⟨x, hx, hAx⟩, y, hy⟩

variable {A b c}

/-- **The optimal face by strict complementarity**: let `x`, `y` be solutions of a linear program
and its dual with `x j > 0` exactly where the dual constraint `j` is active, as in
`ConvexAnalysis.exists_lp_strictly_complementary_iff`. Then a feasible `z` is optimal iff `z j = 0`
for all `j` with `x j = 0`. -/
theorem isMinOn_lp_iff_forall_eq_zero {x z : n → ℝ} {y : m → ℝ} (hx : 0 ≤ x) (hAx : A *ᵥ x = b)
    (hy : y ᵥ* A ≤ c) (hxy : c ⬝ᵥ x = b ⬝ᵥ y) (h : ∀ j, 0 < x j ↔ (y ᵥ* A) j = c j) (hz : 0 ≤ z)
    (hAz : A *ᵥ z = b) :
    IsMinOn (fun x ↦ c ⬝ᵥ x) {x | 0 ≤ x ∧ A *ᵥ x = b} z ↔ ∀ j, x j = 0 → z j = 0 := by
  have h1 : IsMinOn (fun x ↦ c ⬝ᵥ x) {x | 0 ≤ x ∧ A *ᵥ x = b} z ↔ c ⬝ᵥ z = b ⬝ᵥ y :=
    ⟨fun hz' ↦ ((hz' ⟨hx, hAx⟩).trans_eq hxy).antisymm (lp_weak_duality A b c hz hAz hy),
      fun e ↦ (lp_isMinOn_and_isMaxOn_of_eq A b c hz hAz hy e).1⟩
  rw [h1, lp_complementary_slackness A b c hz hAz hy]
  refine forall_congr' fun j ↦ ?_
  rw [mul_eq_zero, sub_eq_zero, eq_comm (a := c j), ← h j, or_iff_not_imp_left, not_lt]
  exact ⟨fun h2 h3 ↦ h2 h3.le, fun h2 h3 ↦ h2 (h3.antisymm (hx j))⟩

/-- **The dual optimal face by strict complementarity**: for `x`, `y` as in
`ConvexAnalysis.isMinOn_lp_iff_forall_eq_zero`, a dual feasible `w` is optimal iff the dual
constraint `j` is active at `w` for all `j` with `x j > 0`. -/
theorem isMaxOn_lp_dual_iff_forall_eq {x : n → ℝ} {y w : m → ℝ} (hx : 0 ≤ x) (hAx : A *ᵥ x = b)
    (hy : y ᵥ* A ≤ c) (hxy : c ⬝ᵥ x = b ⬝ᵥ y) (hw : w ᵥ* A ≤ c) :
    IsMaxOn (fun y ↦ b ⬝ᵥ y) {y | y ᵥ* A ≤ c} w ↔ ∀ j, 0 < x j → (w ᵥ* A) j = c j := by
  have h1 : IsMaxOn (fun y ↦ b ⬝ᵥ y) {y | y ᵥ* A ≤ c} w ↔ c ⬝ᵥ x = b ⬝ᵥ w :=
    ⟨fun hw' ↦ (hxy.trans_le (hw' hy)).antisymm (lp_weak_duality A b c hx hAx hw),
      fun e ↦ (lp_isMinOn_and_isMaxOn_of_eq A b c hx hAx hw e).2⟩
  rw [h1, lp_complementary_slackness A b c hx hAx hw]
  refine forall_congr' fun j ↦ ?_
  rw [mul_eq_zero, sub_eq_zero, eq_comm (a := c j), or_comm, or_iff_not_imp_left]
  exact ⟨fun h2 h3 ↦ h2 h3.ne', fun h2 h3 ↦ h2 (lt_of_le_of_ne (hx j) (Ne.symm h3))⟩

/-- **The relative interior of the optimal face**: for a strictly complementary pair `x`, `y` as in
`ConvexAnalysis.isMinOn_lp_iff_forall_eq_zero`, a point `z` lies in the relative interior of the
set of solutions iff it is feasible and strictly complementary to `y`: `z j > 0` exactly for the `j`
whose dual constraint is active at `y`. -/
theorem mem_intrinsicInterior_setOf_isMinOn_lp_iff {x z : n → ℝ} {y : m → ℝ} (hx : 0 ≤ x)
    (hAx : A *ᵥ x = b) (hy : y ᵥ* A ≤ c) (hxy : c ⬝ᵥ x = b ⬝ᵥ y)
    (h : ∀ j, 0 < x j ↔ (y ᵥ* A) j = c j) :
    z ∈ intrinsicInterior ℝ {z | (0 ≤ z ∧ A *ᵥ z = b) ∧
        IsMinOn (fun x ↦ c ⬝ᵥ x) {x | 0 ≤ x ∧ A *ᵥ x = b} z} ↔
      0 ≤ z ∧ A *ᵥ z = b ∧ ∀ j, 0 < z j ↔ (y ᵥ* A) j = c j := by
  have hset : {z | (0 ≤ z ∧ A *ᵥ z = b) ∧
      IsMinOn (fun x ↦ c ⬝ᵥ x) {x | 0 ≤ x ∧ A *ᵥ x = b} z} =
      {z | (0 ≤ z ∧ A *ᵥ z = b) ∧ ∀ j, x j = 0 → z j = 0} := by
    ext z
    exact and_congr_right fun hz ↦ isMinOn_lp_iff_forall_eq_zero hx hAx hy hxy h hz.1 hz.2
  have hconv : Convex ℝ {z | (0 ≤ z ∧ A *ᵥ z = b) ∧ ∀ j, x j = 0 → z j = 0} := by
    rintro u ⟨⟨hu, hAu⟩, hu'⟩ v ⟨⟨hv, hAv⟩, hv'⟩ p q hp hq hpq
    refine ⟨⟨add_nonneg (smul_nonneg hp hu) (smul_nonneg hq hv), ?_⟩, fun j hj ↦ ?_⟩
    · rw [mulVec_add, mulVec_smul, mulVec_smul, hAu, hAv, ← add_smul, hpq, one_smul]
    · simp [hu' j hj, hv' j hj]
  rw [hset, Convex.mem_intrinsicInterior_iff hconv]
  constructor
  · rintro ⟨⟨⟨hz, hAz⟩, hz'⟩, hpro⟩
    refine ⟨hz, hAz, fun j ↦ ?_⟩
    rw [← h j]
    refine ⟨fun hj ↦ (hx j).lt_of_ne fun h0 ↦ hj.ne' (hz' j h0.symm), fun hj ↦ ?_⟩
    obtain ⟨t, ht, hzt⟩ := hpro x ⟨⟨hx, hAx⟩, fun _ hj ↦ hj⟩
    refine (hz j).lt_of_ne fun h0 ↦ ?_
    have h1 := hzt.1.1 j
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h0 h1
    nlinarith [mul_pos ht hj]
  · rintro ⟨hz, hAz, hzj⟩
    have hz' : ∀ j, x j = 0 → z j = 0 := fun j hj ↦
      ((hz j).eq_of_not_lt fun h1 ↦ ((h j).2 ((hzj j).1 h1)).ne' hj).symm
    refine ⟨⟨⟨hz, hAz⟩, hz'⟩, fun u ⟨⟨_, hAu⟩, hu'⟩ ↦ ?_⟩
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 ≤ (z + t • (z - u)) j := by
      rw [eventually_all]
      intro j
      rcases (hz j).eq_or_lt with h0 | h0
      · have hxj : x j = 0 := ((hx j).eq_of_not_lt fun h1 ↦
          ((hzj j).2 ((h j).1 h1)).ne h0).symm
        exact .of_forall fun t ↦ by simp [hz' j hxj, hu' j hxj]
      · have hc : ContinuousAt (fun t : ℝ ↦ (z + t • (z - u)) j) 0 := by fun_prop
        exact (hc.eventually_const_lt (by simpa using h0)).mono fun t ht ↦ ht.le
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    refine ⟨t, ht0, ⟨ht, ?_⟩, fun j hj ↦ by simp [hz' j hj, hu' j hj]⟩
    rw [mulVec_add, mulVec_smul, mulVec_sub, hAz, hAu, sub_self, smul_zero, add_zero]

/-- **The relative interior of the dual optimal face**: for a strictly complementary pair `x`, `y`
as in `ConvexAnalysis.isMinOn_lp_iff_forall_eq_zero`, a point `w` lies in the relative interior of
the set of dual solutions iff it is dual feasible and strictly complementary to `x`. -/
theorem mem_intrinsicInterior_setOf_isMaxOn_lp_dual_iff {x : n → ℝ} {y w : m → ℝ} (hx : 0 ≤ x)
    (hAx : A *ᵥ x = b) (hy : y ᵥ* A ≤ c) (hxy : c ⬝ᵥ x = b ⬝ᵥ y)
    (h : ∀ j, 0 < x j ↔ (y ᵥ* A) j = c j) :
    w ∈ intrinsicInterior ℝ {w | w ᵥ* A ≤ c ∧
        IsMaxOn (fun y ↦ b ⬝ᵥ y) {y | y ᵥ* A ≤ c} w} ↔
      w ᵥ* A ≤ c ∧ ∀ j, 0 < x j ↔ (w ᵥ* A) j = c j := by
  have hset : {w | w ᵥ* A ≤ c ∧ IsMaxOn (fun y ↦ b ⬝ᵥ y) {y | y ᵥ* A ≤ c} w} =
      {w | w ᵥ* A ≤ c ∧ ∀ j, 0 < x j → (w ᵥ* A) j = c j} := by
    ext w
    exact and_congr_right fun hw ↦ isMaxOn_lp_dual_iff_forall_eq hx hAx hy hxy hw
  have hconv : Convex ℝ {w | w ᵥ* A ≤ c ∧ ∀ j, 0 < x j → (w ᵥ* A) j = c j} := by
    rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ p q hp hq hpq
    have e : ∀ j, ((p • u + q • v) ᵥ* A) j = p * (u ᵥ* A) j + q * (v ᵥ* A) j := fun j ↦ by
      simp [add_vecMul, smul_vecMul]
    have e' : ∀ j, p * c j + q * c j = c j := fun j ↦ by rw [← add_mul, hpq, one_mul]
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · rw [e, ← e' j]
      exact add_le_add (mul_le_mul_of_nonneg_left (hu j) hp) (mul_le_mul_of_nonneg_left (hv j) hq)
    · rw [e, hu' j hj, hv' j hj, e']
  have e : ∀ (w u : m → ℝ) (t : ℝ) (j : n), ((w + t • (w - u)) ᵥ* A) j =
      (w ᵥ* A) j + t * ((w ᵥ* A) j - (u ᵥ* A) j) := fun w u t j ↦ by
    simp [add_vecMul, smul_vecMul, sub_vecMul]
  rw [hset, Convex.mem_intrinsicInterior_iff hconv]
  constructor
  · rintro ⟨⟨hw, hw'⟩, hpro⟩
    refine ⟨hw, fun j ↦ ⟨hw' j, fun hj ↦ ?_⟩⟩
    rw [h j]
    obtain ⟨t, ht, hwt⟩ := hpro y ⟨hy, fun j ↦ (h j).1⟩
    refine (hy j).eq_of_not_lt fun hlt ↦ ?_
    have h1 := hwt.1 j
    rw [e, hj] at h1
    nlinarith [mul_pos ht (sub_pos.2 hlt)]
  · rintro ⟨hw, hwj⟩
    refine ⟨⟨hw, fun j ↦ (hwj j).1⟩, fun u ⟨_, hu'⟩ ↦ ?_⟩
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, ((w + t • (w - u)) ᵥ* A) j ≤ c j := by
      rw [eventually_all]
      intro j
      simp only [e]
      rcases (hw j).eq_or_lt with h0 | h0
      · exact .of_forall fun t ↦ by rw [h0, hu' j ((hwj j).2 h0)]; simp
      · have hc : ContinuousAt (fun t : ℝ ↦ (w ᵥ* A) j + t * ((w ᵥ* A) j - (u ᵥ* A) j)) 0 := by
          fun_prop
        exact (hc.eventually_lt_const (by simpa using h0)).mono fun t ht ↦ ht.le
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨t, ht0, ht, fun j hj ↦ by rw [e, (hwj j).1 hj, hu' j hj]; simp⟩

variable (A)

/-- **Tucker's complementarity theorem**, part of [R, Theorem 22.7][R] in matrix form: for every
matrix `A` there are a solution `x ≥ 0` of `A x = 0` and a nonnegative vector `yᵀ A` of the row
space whose supports are complementary: exactly one of `x j` and `(yᵀ A) j` is positive for
every `j`. In [R] the kernel and the row space are any subspace of `ℝⁿ` and its orthogonal
complement. The supports are unique (`ConvexAnalysis.tucker_complementary_support_unique`). -/
theorem exists_tucker_complementary :
    ∃ x y, 0 ≤ x ∧ A *ᵥ x = 0 ∧ 0 ≤ y ᵥ* A ∧ ∀ j, 0 < x j ↔ (y ᵥ* A) j = 0 := by
  obtain ⟨x, y, hx, hAx, hy, -, h⟩ := (exists_lp_strictly_complementary_iff A 0 0).1
    ⟨⟨0, le_rfl, mulVec_zero A⟩, 0, by rw [zero_vecMul]⟩
  exact ⟨x, -y, hx, hAx, by rw [neg_vecMul]; exact neg_nonneg.2 hy, fun j ↦ by
    rw [h j, neg_vecMul, Pi.neg_apply, neg_eq_zero, Pi.zero_apply]⟩

variable {A}

/-- **The supports in Tucker's complementarity theorem are unique**, part of [R, Theorem 22.7][R]:
two pairs `x`, `y` and `x'`, `y'` as in `ConvexAnalysis.exists_tucker_complementary` have
`x j > 0` for the same indices `j`. -/
theorem tucker_complementary_support_unique {x x' : n → ℝ} {y y' : m → ℝ} (hx : 0 ≤ x)
    (hAx : A *ᵥ x = 0) (hy : 0 ≤ y ᵥ* A) (h : ∀ j, 0 < x j ↔ (y ᵥ* A) j = 0) (hx' : 0 ≤ x')
    (hAx' : A *ᵥ x' = 0) (hy' : 0 ≤ y' ᵥ* A) (h' : ∀ j, 0 < x' j ↔ (y' ᵥ* A) j = 0) (j : n) :
    0 < x j ↔ 0 < x' j := by
  -- a nonnegative vector of the kernel is orthogonal to a nonnegative vector of the row space
  have key : ∀ {z : n → ℝ} {w : m → ℝ}, 0 ≤ z → A *ᵥ z = 0 → 0 ≤ w ᵥ* A → 0 < z j →
      (w ᵥ* A) j = 0 := by
    intro z w hz hAz hw hj
    have h0 : ∑ i, (w ᵥ* A) i * z i = 0 := by
      change (w ᵥ* A) ⬝ᵥ z = 0
      rw [← dotProduct_mulVec, hAz, dotProduct_zero]
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hw i) (hz i)).1 h0 j (Finset.mem_univ j))).resolve_right hj.ne'
  exact ⟨fun hj ↦ (h' j).2 (key hx hAx hy' hj), fun hj ↦ (h j).2 (key hx' hAx' hy hj)⟩

end ConvexAnalysis
