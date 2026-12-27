/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
import ConvexAnalysis

/-!
# Does a minimizer exist?

A continuous function on a closed and bounded set has a minimizer. Many convex problems have an
unbounded feasible set, and then a minimizer may be missing: `exp x` on `ℝ` has none. For linear
constraints it suffices to look at the directions `d` in which one can walk forever inside the
feasible set. If the objective never increases along such a direction, it must be constant along it.

Two families of problems, with any finite number of linear constraints:

* least squares, `‖A x - b‖²`: a solution always exists, since the objective has bounded sublevel
  sets as a function of `A x`;
* sums of exponentials, `∑ i, exp (aᵢ x + bᵢ)`: here we check the condition on the directions. A
  solution exists if no direction decreases one of the exponents without increasing another one.
-/

open Set ConvexAnalysis

namespace Examples.ExistenceOfSolutions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}

/-! ### 1. Least squares with linear constraints

The set `S` is given by finitely many linear inequalities, `IsPolyhedralSet S`. The objective is
`φ (A x)` with `φ y = ‖y - b‖²`, and the sublevel sets of `φ` are bounded. Then no condition on the
directions is left. -/

/-- **Least squares with linear constraints has a solution**, for every `A`, every `b` and every
nonempty feasible set. -/
theorem exists_isMinOn_leastSquares {m : ℕ} (A : X →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (hS : IsPolyhedralSet S) (hne : S.Nonempty) :
    ∃ x ∈ S, IsMinOn (fun x ↦ ‖A x - b‖ ^ 2) S x := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine hS.exists_isMinOn_comp_of_isBounded (φ := fun y ↦ ‖y - b‖ ^ 2) A
    (by fun_prop : Continuous fun y ↦ ‖y - b‖ ^ 2).continuousOn.lowerSemicontinuousOn hx₀
    ((Metric.isBounded_closedBall (x := b) (r := ‖A x₀ - b‖)).subset fun y hy ↦ ?_)
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hy.2

/-! ### 2. Sums of exponentials

Geometric programs have this form after a change of variables. The inner functions `aᵢ x + bᵢ` are
affine, so the objective is `φ (L x)` with `φ y = ∑ i, exp (yᵢ + bᵢ)` and `L x = (aᵢ x)ᵢ`. -/

/-- If `exp (u + t c)` is bounded for `t ≥ 0`, then `c ≤ 0`. -/
theorem nonpos_of_forall_exp_le {u c K : ℝ} (h : ∀ t : ℝ, 0 ≤ t → Real.exp (u + t * c) ≤ K) :
    c ≤ 0 := by
  by_contra! hc
  have h0 : Real.exp u ≤ K := by simpa using h 0 le_rfl
  have ht : 0 ≤ (K - u) / c := div_nonneg (by linarith [Real.add_one_le_exp u]) hc.le
  have h1 := h _ ht
  rw [div_mul_cancel₀ _ hc.ne', add_sub_cancel] at h1
  linarith [Real.add_one_le_exp K]

/-- **A sum of exponentials with linear constraints has a minimizer**, if every direction `d` of
the feasible set with `aᵢ d ≤ 0` for all `i` satisfies `aᵢ d = 0` for all `i`. -/
theorem exists_isMinOn_sum_exp {m : ℕ} (a : Fin m → X →ₗ[ℝ] ℝ) (b : Fin m → ℝ)
    (hS : IsPolyhedralSet S) (hne : S.Nonempty)
    (h : ∀ d ∈ recessionCone S, (∀ i, a i d ≤ 0) → ∀ i, a i d = 0) :
    ∃ x ∈ S, IsMinOn (fun x ↦ ∑ i, Real.exp (a i x + b i)) S x := by
  refine ConvexOn.exists_isMinOn_comp_of_isPolyhedralSet
    (φ := fun y : Fin m → ℝ ↦ ∑ i, Real.exp (y i + b i)) (LinearMap.pi a)
    (convexOn_finsetSum (hS.convex.linear_image _) fun i _ ↦ ?_)
    (by fun_prop : Continuous fun y : Fin m → ℝ ↦
      ∑ i, Real.exp (y i + b i)).continuousOn.lowerSemicontinuousOn hS hne fun d hd h1 x _ ↦ ?_
  · exact (convexOn_exp.comp_affineMap ((LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ).toAffineMap +
      AffineMap.const ℝ (Fin m → ℝ) (b i))).subset (subset_univ _) (hS.convex.linear_image _)
  · obtain ⟨x₀, hx₀⟩ := hne
    have h2 : ∀ i, a i d = 0 := h d hd fun i ↦
      nonpos_of_forall_exp_le (u := a i x₀ + b i) fun t ht ↦ by
        refine le_trans ?_ (h1 x₀ hx₀ t ht)
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum
          (f := fun j ↦ Real.exp ((LinearMap.pi a x₀ + t • LinearMap.pi a d) j + b j))
          (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i))
        simp only [Pi.add_apply, Pi.smul_apply, LinearMap.pi_apply, smul_eq_mul]
        ring_nf
    simp [h2]

/-! ### 3. Two concrete problems

Minimize `exp (x - y) + exp (y - x)` over `x + y ≥ 1`. The objective is constant along `(1, 1)`, so
its sublevel sets are unbounded. Along every other direction one of the exponents increases. -/

/-- The problem has a solution. -/
example : ∃ p ∈ {p : ℝ × ℝ | 1 ≤ p.1 + p.2},
    IsMinOn (fun p : ℝ × ℝ ↦ Real.exp (p.1 - p.2) + Real.exp (p.2 - p.1))
      {p | 1 ≤ p.1 + p.2} p := by
  have h := exists_isMinOn_sum_exp (S := {p : ℝ × ℝ | 1 ≤ p.1 + p.2})
    ![LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ] 0
    (isPolyhedralSet_setOf_ge (.fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ) 1) ⟨(1, 0), by simp⟩ fun d _ hd ↦ by
      have h1 : d.1 - d.2 ≤ 0 := hd 0
      have h2 : d.2 - d.1 ≤ 0 := hd 1
      rw [Fin.forall_fin_two]
      exact ⟨(by linarith : d.1 - d.2 = 0), (by linarith : d.2 - d.1 = 0)⟩
  simpa [Fin.sum_univ_two] using h

/-! Minimize `exp (x + y)` over `x + y ≥ 1`. Here the constraint is needed: without it the infimum
`0` is not attained. The direction `(-1, 0)` decreases the exponent, but it leaves the feasible set;
in the directions of recession of the feasible set the exponent does not decrease. -/

/-- The problem has a solution. -/
example : ∃ p ∈ {p : ℝ × ℝ | 1 ≤ p.1 + p.2},
    IsMinOn (fun p : ℝ × ℝ ↦ Real.exp (p.1 + p.2)) {p | 1 ≤ p.1 + p.2} p := by
  have h := exists_isMinOn_sum_exp (S := {p : ℝ × ℝ | 1 ≤ p.1 + p.2})
    ![LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ] 0
    (isPolyhedralSet_setOf_ge (.fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ) 1) ⟨(1, 0), by simp⟩ fun d hd hd' ↦ by
      have h1 : d.1 + d.2 ≤ 0 := hd' 0
      have h2 : 1 ≤ 1 + d.1 + (0 + d.2) := hd (1, 0) (by simp)
      rw [Fin.forall_fin_one]
      exact (by linarith : d.1 + d.2 = 0)
  simpa using h

end Examples.ExistenceOfSolutions
