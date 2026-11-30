/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Subgradient
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Subgradients of differentiable functions

The subdifferential of a convex function `f : H → ℝ` that is differentiable at `x` is the
singleton `{∇f x}`, and at a point of differentiability every subgradient of any function is the
gradient.

## Main statements

* `ConvexAnalysis.hasSubgradientAt_coe_of_hasGradientAt`: the gradient of a differentiable convex
  `f : H → ℝ` is a subgradient.
* `ConvexAnalysis.HasSubgradientAt.eq_of_hasGradientAt`: at a point of differentiability, every
  subgradient is the gradient; no convexity is needed.
* `ConvexAnalysis.subdifferential_coe_eq_singleton_of_hasGradientAt`: `∂f x = {∇f x}` for a convex
  `f` differentiable at `x`.

Mathlib has the one-dimensional case, `ConvexOn.le_slope_of_hasDerivAt`, which the proof applies
on the line through `x` and `y`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapter 17.

## Tags

subgradient, gradient, differentiable convex function, Fréchet derivative
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The gradient of a differentiable convex function is a subgradient
[BC, Proposition 17.31][BC]. -/
theorem hasSubgradientAt_coe_of_hasGradientAt {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    {x g : H} (hg : HasGradientAt f g x) : HasSubgradientAt (fun y ↦ (f y : EReal)) g x := by
  rw [hasSubgradientAt_coe_iff]
  intro y
  -- the convex function `φ t = f (x + t • (y - x))` on `ℝ`
  set φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hφ : ConvexOn ℝ univ φ := by
    have := hf.comp_affineMap (AffineMap.lineMap x y)
    simp only [preimage_univ] at this
    convert this using 1
    funext t
    simp [φ, AffineMap.lineMap_apply_module', add_comm]
  have hd : HasDerivAt φ ⟪g, y - x⟫_ℝ 0 := by
    have h := hg.hasFDerivAt.hasLineDerivAt (y - x)
    rwa [InnerProductSpace.toDual_apply_apply] at h
  have := hφ.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd
  simp only [slope_def_field, φ, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  rw [real_inner_comm]
  norm_num at this
  linarith

/-- At a point of differentiability, a subgradient is the gradient; no convexity is needed. -/
theorem HasSubgradientAt.eq_of_hasGradientAt {f : H → ℝ} {x g u : H}
    (hu : HasSubgradientAt (fun y ↦ (f y : EReal)) u x) (hg : HasGradientAt f g x) : u = g := by
  rw [hasSubgradientAt_coe_iff] at hu
  -- `⟪h, u⟫ ≤ ⟪h, g⟫` for every direction `h`, from the right derivative along `h`
  have key : ∀ h : H, ⟪h, u⟫_ℝ ≤ ⟪h, g⟫_ℝ := by
    intro h
    have hlim := (hg.hasFDerivAt.hasLineDerivAt h).tendsto_slope_zero_right
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hlim
    refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
    have := hu (x + t • h)
    rw [add_sub_cancel_left, real_inner_smul_left] at this
    rw [smul_eq_mul, le_inv_mul_iff₀ ht]
    linarith
  have := key (u - g)
  have h3 : ⟪u - g, u - g⟫_ℝ ≤ 0 := by
    rw [inner_sub_right]
    linarith
  rw [real_inner_self_nonpos, sub_eq_zero] at h3
  exact h3

/-- `∂f x = {∇f x}` for a convex function differentiable at `x` [BC, Proposition 17.31][BC] (there
for Gâteaux differentiable `f` with values in `]-∞, +∞]`). -/
theorem subdifferential_coe_eq_singleton_of_hasGradientAt {f : H → ℝ}
    (hf : ConvexOn ℝ univ f) {x g : H} (hg : HasGradientAt f g x) :
    subdifferential (fun y ↦ (f y : EReal)) x = {g} :=
  Set.eq_singleton_iff_unique_mem.2
    ⟨hasSubgradientAt_coe_of_hasGradientAt hf hg, fun _ hu ↦ hu.eq_of_hasGradientAt hg⟩

end ConvexAnalysis
