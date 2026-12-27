/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
import ConvexAnalysis

/-!
# Sparse least squares by iterative hard thresholding

We minimize `‖A x - b‖² / 2` over the `x ∈ ℝ²` with at most one nonzero entry, where

`A = [1 0; 1 1; 1 2]`, `b = (0, 1, 3)`.

The constraint set is the union of the two axes, so the problem is not convex. Iterative hard
thresholding repeats a gradient step and then keeps only the entry with the largest absolute value.
We prove that it converges linearly from every starting point, that only two limits are possible,
the least squares solutions on the two axes, and that one of them is not a solution of the problem:
the method can stop at a local minimizer.
-/

open Set Filter Topology ConvexAnalysis

namespace Examples.SparseLeastSquares

/-! ### 1. The problem -/

/-- The matrix. -/
def M : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 1, 2]

/-- The matrix as a bounded linear map between Euclidean spaces. -/
noncomputable def A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

/-- The right-hand side. -/
def b : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 3]

/-- The gradient `A† (A x - b)` of the objective. -/
theorem gradient_eq (x : EuclideanSpace ℝ (Fin 2)) :
    A.adjoint (A x - b) = !₂[3 * x 0 + 3 * x 1 - 4, 3 * x 0 + 5 * x 1 - 7] := by
  rw [A, adjoint_toEuclideanLin_apply]
  ext i
  fin_cases i <;>
    simp [M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.toLpLin_apply] <;> ring

/-- At most one nonzero entry. The library writes `nonzeroIndices x` for the set of the `i` with
`x i ≠ 0`. -/
theorem card_le_one_iff (x : EuclideanSpace ℝ (Fin 2)) :
    (nonzeroIndices x).card ≤ 1 ↔ x 0 = 0 ∨ x 1 = 0 := by
  by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;>
    simp [nonzeroIndices, Finset.card_filter, h0, h1]

/-! ### 2. The method

The step size `1/9` is allowed, as `‖A‖² ≤ 8`. The point after a gradient step has one or two
nearest points in the constraint set. The method may take any of them, so we describe a run by a
property. -/

/-- `x` is a run of iterative hard thresholding: `x (k + 1)` has at most one nonzero entry, and no
such point is nearer to `x k - (1/9) A† (A (x k) - b)`. -/
def IsRun (x : ℕ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ k, (nonzeroIndices (x (k + 1))).card ≤ 1 ∧ ∀ y, (nonzeroIndices y).card ≤ 1 →
    ‖x (k + 1) - (x k - (1 / 9 : ℝ) • A.adjoint (A (x k) - b))‖ ≤
      ‖y - (x k - (1 / 9 : ℝ) • A.adjoint (A (x k) - b))‖

/-- There is a run from every starting point. -/
theorem exists_isRun (x₀ : EuclideanSpace ℝ (Fin 2)) : ∃ x, x 0 = x₀ ∧ IsRun x :=
  exists_iterativeHardThresholding_seq 1 A b (fun _ ↦ 1 / 9) x₀

/-- **Every run converges linearly**, and its limit is `(4/3, 0)` or `(0, 7/5)`, the least squares
solution on one of the two axes. -/
theorem IsRun.exists_forall_le_pow {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsRun x) :
    ∃ w, (w = !₂[4 / 3, 0] ∨ w = !₂[0, 7 / 5]) ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k := by
  have hA : 1 / 9 * ‖A‖ ^ 2 < 1 := by
    have : ‖A‖ ^ 2 ≤ 8 :=
      (norm_toEuclideanLin_sq_le M).trans_eq (by norm_num [M, Fin.sum_univ_succ])
    linarith
  obtain ⟨w, hw, hgrad, -, C, q, hq, hrate⟩ :=
    iterativeHardThresholding_exists_forall_le_pow (γ₀ := 1 / 9) (by norm_num)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) hA hx
  refine ⟨w, ?_, C, q, hq, hrate⟩
  -- the limit is not `0`: near `0` the point `(0, 7/9)` is nearer to the gradient step
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hlim : Tendsto x atTop (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hrate ?_)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul C
    have hstep : Tendsto (fun k ↦ x k - (1 / 9 : ℝ) • A.adjoint (A (x k) - b)) atTop
        (𝓝 (0 - (1 / 9 : ℝ) • A.adjoint (A 0 - b))) :=
      (Continuous.tendsto (f := fun y ↦ y - (1 / 9 : ℝ) • A.adjoint (A y - b)) (by fun_prop) 0).comp
        hlim
    have h := le_of_tendsto_of_tendsto' ((hlim.comp (tendsto_add_atTop_nat 1)).sub hstep).norm
      (hstep.const_sub !₂[0, 7 / 9]).norm
      fun k ↦ (hx k).2 !₂[0, 7 / 9] ((card_le_one_iff _).2 (by simp))
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [gradient_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h'
    norm_num [Fin.sum_univ_two] at h'
  -- the gradient vanishes in the coordinate where `w` is not zero
  have h0 := hgrad 0
  have h1 := hgrad 1
  simp only [gradient_eq, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  have key (a c : ℝ) (ha : w 0 = a) (hc : w 1 = c) : w = !₂[a, c] := by
    ext i; fin_cases i <;> simp [ha, hc]
  rcases (card_le_one_iff w).1 hw with h | h
  · refine .inr (key _ _ h ?_)
    have h' : w 1 ≠ 0 := fun h' ↦ hw0 ((key _ _ h h').trans (by ext i; fin_cases i <;> simp))
    linarith [h1 h']
  · refine .inl (key _ _ ?_ h)
    have h' : w 0 ≠ 0 := fun h' ↦ hw0 ((key _ _ h' h).trans (by ext i; fin_cases i <;> simp))
    linarith [h0 h']

/-! ### 3. A run that stops at a point that is not a solution

At `(4/3, 0)` the gradient is `(0, -3)`. The gradient step leads to `(4/3, 1/3)`, and hard
thresholding removes the new entry again. The objective is `7/3` there and `1/10` at `(0, 7/5)`. -/

/-- **The constant sequence `(4/3, 0)` is a run.** -/
theorem isRun_const : IsRun fun _ ↦ !₂[4 / 3, 0] := by
  intro k
  refine ⟨(card_le_one_iff _).2 (by simp), fun y hy ↦ ?_⟩
  rw [gradient_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rcases (card_le_one_iff y).1 hy with h | h <;>
    simp [Fin.sum_univ_two, h] <;> norm_num <;> nlinarith [sq_nonneg (y 0 - 4 / 3),
      sq_nonneg (y 1 - 1 / 3)]

/-- The objective is larger at `(4/3, 0)` than at `(0, 7/5)`. -/
theorem objective_lt : ‖A !₂[0, 7 / 5] - b‖ ^ 2 / 2 < ‖A !₂[4 / 3, 0] - b‖ ^ 2 / 2 := by
  simp only [EuclideanSpace.norm_sq_eq, A, LinearMap.coe_toContinuousLinearMap']
  norm_num [M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.toLpLin_apply]

end Examples.SparseLeastSquares
