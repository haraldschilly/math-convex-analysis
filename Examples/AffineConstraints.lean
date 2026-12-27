/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
import ConvexAnalysis

/-!
# Affine constraints without an interior point

Minimize a convex function `f` under finitely many constraints `⟪a k, y⟫ ≤ β k`. Multipliers certify
that a point is a minimizer. When do they exist? For general convex constraints one asks for a point
at which all constraints hold strictly. Affine constraints do not need this: it is enough that they
hold, possibly with equality, at one point in the relative interior of the domain of `f`. So
equations may be written as two inequalities.

The function `f` has values in `EReal`; the value `⊤` stands for further constraints, here a ball.
-/

open Set ConvexAnalysis
open scoped InnerProductSpace Pointwise

namespace Examples.AffineConstraints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Type*} [Fintype κ]

/-! ### 1. The optimality condition

The library states it with the algebraic relative interior, which needs no topology. You can use
Mathlib's `intrinsicInterior` instead; in finite dimension the two notions agree. -/

/-- `x` is optimal iff multipliers exist. -/
theorem optimal_iff {f : E → EReal} (hf : ConvexFun f) (a : κ → E) (β : κ → ℝ) {x₀ x : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ (effectiveDomain f)) (h₀ : ∀ k, ⟪a k, x₀⟫_ℝ ≤ β k)
    (hx : ∀ k, ⟪a k, x⟫_ℝ ≤ β k) (hbot : ⊥ < f x) :
    IsMinOn f {y | ∀ k, ⟪a k, y⟫_ℝ ≤ β k} x ↔ ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧
      (∀ k, lam k * (⟪a k, x⟫_ℝ - β k) = 0) ∧ -∑ k, lam k • a k ∈ subdifferential f x :=
  isMinOn_setOf_inner_le_iff_exists_multipliers hf a β
    (Convex.intrinsicInterior_subset_algebraicRelativeInterior hf.convex_effectiveDomain hx₀)
    h₀ hx hbot

/-! ### 2. The sum rule

The same condition makes the subdifferential of `f + ι_P` a sum, where `P` is the polyhedron of the
constraints. The normal cone of `P` is computed by `normalCone_polyhedron`. -/

/-- The sum rule for `f` and the constraints. -/
theorem sum_rule [CompleteSpace E] {f : E → EReal} (hf : ConvexFun f) (a : κ → E) (β : κ → ℝ)
    {x₀ : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ (effectiveDomain f)) (h₀ : ∀ k, ⟪a k, x₀⟫_ℝ ≤ β k) (x : E) :
    subdifferential (f + convexIndicator {y | ∀ k, ⟪a k, y⟫_ℝ ≤ β k}) x =
      subdifferential f x + normalCone {y | ∀ k, ⟪a k, y⟫_ℝ ≤ β k} x :=
  subdifferential_add_convexIndicator_setOf_inner_le hf a β
    (Convex.intrinsicInterior_subset_algebraicRelativeInterior hf.convex_effectiveDomain hx₀) h₀ x

/-! ### 3. A linear function on the unit ball and a cone

Minimize `⟪c, y⟫` over the points of the unit ball with `⟪a k, y⟫ ≤ 0`. The cone of these points may
be a line or a single point, so there may be no interior point. We write the ball as part of the
function, `f y = ⟪c, y⟫ + ι_B y`. Its domain is the ball, and the constraints hold at the center. No
hypothesis on the vectors `a k` is needed. -/

/-- The unit ball. -/
def ball (E : Type*) [NormedAddCommGroup E] : Set E := Metric.closedBall 0 1

/-- The linear function on the ball. -/
noncomputable def f (c : E) (y : E) : EReal := convexIndicator (ball E) y + ((⟪c, y⟫_ℝ : ℝ) : EReal)

/-- It is convex. -/
theorem convexFun_f (c : E) : ConvexFun (f c) :=
  (convexFun_convexIndicator_iff.2 (convex_closedBall 0 1)).add_inner c

/-- The center is an interior point of the domain. -/
theorem zero_mem (c : E) : (0 : E) ∈ intrinsicInterior ℝ (effectiveDomain (f c)) := by
  have h : effectiveDomain (f c) = ball E := by
    rw [← effectiveDomain_convexIndicator (ball E)]
    exact effectiveDomain_add_inner _ c
  rw [h]
  exact interior_subset_intrinsicInterior
    (mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 one_pos))

/-- **Every solution has multipliers**, and multipliers prove that a point is a solution. -/
theorem solution_iff (c : E) (a : κ → E) {x : E} (hx : ∀ k, ⟪a k, x⟫_ℝ ≤ 0) (hxB : x ∈ ball E) :
    IsMinOn (f c) {y | ∀ k, ⟪a k, y⟫_ℝ ≤ 0} x ↔ ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧
      (∀ k, lam k * ⟪a k, x⟫_ℝ = 0) ∧ -(c + ∑ k, lam k • a k) ∈ normalCone (ball E) x := by
  have hsub : ∀ u, u ∈ subdifferential (f c) x ↔ u - c ∈ normalCone (ball E) x := fun u ↦ by
    rw [← subdifferential_convexIndicator]
    exact hasSubgradientAt_add_inner_iff
  have hbot : ⊥ < f c x := by simp [f, hxB]
  rw [optimal_iff (convexFun_f c) a (fun _ ↦ 0) (zero_mem c) (by simp) hx hbot]
  simp only [sub_zero, hsub, neg_add_rev, ← sub_eq_add_neg]

end Examples.AffineConstraints
