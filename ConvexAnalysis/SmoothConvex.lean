/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.MonotoneOperator
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv

/-!
# Differentiable convex functions

First-order characterizations of convexity for a real valued function `f : H → ℝ` on a convex
set `s` of a real inner product space, with the gradient paired by the inner product: the
gradient inequality `f x + ⟪∇f x, y - x⟫ ≤ f y`, monotonicity of the gradient, and the
optimality condition `-∇f x ∈ N_C x` for minimizing a differentiable convex function on a convex
set.

## Main statements

* `ConvexAnalysis.ConvexOn.add_inner_le_of_hasGradientWithinAt`: the **gradient inequality**
  `f x + ⟪∇f x, y - x⟫ ≤ f y` for `f` convex on `s`, `x, y ∈ s`, with the gradient within `s`.
* `ConvexAnalysis.convexOn_of_forall_add_inner_le`: the converse, for any map `f' : H → H` in
  place of the gradient; `ConvexAnalysis.convexOn_iff_forall_add_inner_le` is the equivalence.
* `ConvexAnalysis.ConvexOn.inner_sub_sub_nonneg_of_hasGradientWithinAt`: the gradient of a convex
  function is monotone, `0 ≤ ⟪x - y, ∇f x - ∇f y⟫`;
  `ConvexAnalysis.ConvexOn.isMonotoneOp_gradient` states it for the operator `x ↦ {∇f x}`.
* `ConvexAnalysis.convexOn_of_inner_sub_sub_nonneg`: a function whose gradient is monotone on a
  convex set is convex there; `ConvexAnalysis.convexOn_iff_inner_sub_sub_nonneg` is the
  equivalence.
* `ConvexAnalysis.IsMinOn.neg_mem_normalCone_of_hasGradientWithinAt`: the **first-order
  necessary condition** `-∇f x ∈ N_C x` at a minimizer on a convex set, without convexity of `f`.
* `ConvexAnalysis.ConvexOn.isMinOn_iff_neg_mem_normalCone_of_hasGradientWithinAt`: for `f` convex
  on a convex set `C`, `x` minimizes `f` on `C` iff `-∇f x ∈ N_C x`.

## Implementation notes

The gradient is a hypothesis `HasGradientWithinAt f g s x` (or `HasGradientAt`), as in
`ConvexAnalysis.Gradient` and `ConvexAnalysis.Cocoercive`. A derivative within `s` suffices for
the gradient inequality and the optimality condition, so `f` may be arbitrary outside `s`; the
converse of monotonicity uses the mean value theorem along segments and assumes the gradient at
each point of `s`. The proofs restrict `f` to the segment `t ↦ x + t • (y - x)` and use Mathlib's
one-dimensional results (`ConvexOn.le_slope_of_hasDerivWithinAt`, `exists_hasDerivAt_eq_slope`)
and the first-order condition at a local minimum (`IsLocalMinOn.hasFDerivWithinAt_nonneg`).

The open Mathlib PR #41494 (first-order convexity inequalities, open on 2026-12-01) proves the
gradient inequality and the converse for the Fréchet derivative on a normed space, as
`ConvexOn.add_hasFDerivAt_le` and `convexOn_iff_add_fderiv_le`; the statements here are their
forms with the gradient, within a set, plus monotonicity of the gradient and the optimality
condition.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Propositions 17.7 and 27.8.

## Tags

convex function, gradient, first-order condition, gradient inequality, monotone gradient,
normal cone, variational inequality, constrained optimization
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H} {s C : Set H} {g u v x y : H}

/-- A gradient is a gradient within every set. -/
private theorem hasGradientWithinAt_of (hg : HasGradientAt f g x) :
    HasGradientWithinAt f g s x :=
  hasGradientWithinAt_iff_hasFDerivWithinAt.2 (hasGradientAt_iff_hasFDerivAt.1 hg).hasFDerivWithinAt

/-- Along the segment from `x` to `y`, a gradient within `s` at `x` gives the derivative
`⟪g, y - x⟫` of `t ↦ f (lineMap x y t)` at `0`, within the preimage of `s`. -/
private theorem hasDerivWithinAt_comp_lineMap (hg : HasGradientWithinAt f g s x) (y : H) :
    HasDerivWithinAt (f ∘ AffineMap.lineMap (k := ℝ) x y) ⟪g, y - x⟫_ℝ
      (AffineMap.lineMap (k := ℝ) x y ⁻¹' s) 0 := by
  have h := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ)
    (hasGradientWithinAt_iff_hasFDerivWithinAt.1 hg)
    (AffineMap.hasDerivWithinAt_lineMap (a := x) (b := y)) (mapsTo_preimage _ s)
    (AffineMap.lineMap_apply_zero (k := ℝ) x y).symm
  rwa [InnerProductSpace.toDual_apply_apply] at h

/-- The **gradient inequality** [BC, Proposition 17.7][BC]: if `f` is convex on `s` and has the
gradient `g` within `s` at `x ∈ s`, then `f x + ⟪g, y - x⟫ ≤ f y` for every `y ∈ s`. [BC] assumes
`dom f` open and `f` Gâteaux differentiable on it; here `s` is any convex set and only the
derivative at `x` within `s` is needed ([BC, Proposition 17.6][BC] is the case of a single point
of Gâteaux differentiability). -/
theorem ConvexOn.add_inner_le_of_hasGradientWithinAt (hf : ConvexOn ℝ s f) (hx : x ∈ s)
    (hy : y ∈ s) (hg : HasGradientWithinAt f g s x) : f x + ⟪g, y - x⟫_ℝ ≤ f y := by
  have hφ := hf.comp_affineMap (AffineMap.lineMap (k := ℝ) x y)
  have h0 : (0 : ℝ) ∈ AffineMap.lineMap (k := ℝ) x y ⁻¹' s := by simpa using hx
  have h1 : (1 : ℝ) ∈ AffineMap.lineMap (k := ℝ) x y ⁻¹' s := by simpa using hy
  have := hφ.le_slope_of_hasDerivWithinAt h0 h1 zero_lt_one (hasDerivWithinAt_comp_lineMap hg y)
  simp only [slope_def_field, Function.comp_apply, AffineMap.lineMap_apply_one,
    AffineMap.lineMap_apply_zero, sub_zero, div_one] at this
  linarith

/-- The gradient inequality with the gradient at `x`. -/
theorem ConvexOn.add_inner_le_of_hasGradientAt (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hg : HasGradientAt f g x) : f x + ⟪g, y - x⟫_ℝ ≤ f y :=
  ConvexOn.add_inner_le_of_hasGradientWithinAt hf hx hy (hasGradientWithinAt_of hg)

/-- **Monotonicity of the gradient** [BC, Proposition 17.7][BC]: for `f` convex on `s` with
gradients `u` at `x ∈ s` and `v` at `y ∈ s` (within `s`), `0 ≤ ⟪x - y, u - v⟫`. -/
theorem ConvexOn.inner_sub_sub_nonneg_of_hasGradientWithinAt (hf : ConvexOn ℝ s f) (hx : x ∈ s)
    (hy : y ∈ s) (hu : HasGradientWithinAt f u s x) (hv : HasGradientWithinAt f v s y) :
    0 ≤ ⟪x - y, u - v⟫_ℝ := by
  have h1 := ConvexOn.add_inner_le_of_hasGradientWithinAt hf hx hy hu
  have h2 := ConvexOn.add_inner_le_of_hasGradientWithinAt hf hy hx hv
  have e : ⟪x - y, u - v⟫_ℝ = -⟪u, y - x⟫_ℝ - ⟪v, x - y⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm, real_inner_comm v, ← neg_sub y x, inner_neg_right]
  rw [e]
  linarith

/-- The gradient of a convex differentiable function `f : H → ℝ` is a monotone operator. -/
theorem ConvexOn.isMonotoneOp_gradient (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) : IsMonotoneOp fun x ↦ ({f' x} : Set H) := by
  rintro x y u v rfl rfl
  exact ConvexOn.inner_sub_sub_nonneg_of_hasGradientWithinAt hf (mem_univ x) (mem_univ y)
    (hasGradientWithinAt_of (hf' x)) (hasGradientWithinAt_of (hf' y))

omit [CompleteSpace H] in
/-- **Converse of the gradient inequality** [BC, Proposition 17.7][BC]: if
`f x + ⟪f' x, y - x⟫ ≤ f y` for all `x, y` in a convex set `s`, then `f` is convex on `s`. No
differentiability is needed: `f'` is any map, for example a selection of subgradients. -/
theorem convexOn_of_forall_add_inner_le (hs : Convex ℝ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x + ⟪f' x, y - x⟫_ℝ ≤ f y) : ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  set z := (1 - b) • x + b • y
  have hz : z ∈ s := hs hx hy ha hb hab
  have hzx : x - z = b • (x - y) := by
    simp only [z]
    module
  have hzy : y - z = -((1 - b) • (x - y)) := by
    simp only [z]
    module
  have h1 := h z hz x hx
  have h2 := h z hz y hy
  rw [hzx, real_inner_smul_right] at h1
  rw [hzy, inner_neg_right, real_inner_smul_right] at h2
  simp only [smul_eq_mul]
  calc f z = (1 - b) * (f z + b * ⟪f' z, x - y⟫_ℝ) +
        b * (f z + -((1 - b) * ⟪f' z, x - y⟫_ℝ)) := by ring
    _ ≤ (1 - b) * f x + b * f y :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- **First-order characterization of convexity** [BC, Proposition 17.7][BC]: a function with a
gradient within the convex set `s` at every point of `s` is convex on `s` iff it satisfies the
gradient inequality. [BC] assumes `dom f` open; here `s` is any convex set. -/
theorem convexOn_iff_forall_add_inner_le (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientWithinAt f (f' x) s x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + ⟪f' x, y - x⟫_ℝ ≤ f y :=
  ⟨fun hf x hx _ hy ↦ ConvexOn.add_inner_le_of_hasGradientWithinAt hf hx hy (hf' x hx),
    convexOn_of_forall_add_inner_le hs⟩

/-- **A function with a monotone gradient is convex** [BC, Proposition 17.7][BC]: if `f` has the
gradient `f' x` at every point `x` of the convex set `s` and `0 ≤ ⟪x - y, f' x - f' y⟫` for all
`x, y ∈ s`, then `f` is convex on `s`. The proof applies the mean value theorem on segments.
[BC] assumes `dom f` open and `f` Gâteaux differentiable on it. -/
theorem convexOn_of_inner_sub_sub_nonneg (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientAt f (f' x) x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪x - y, f' x - f' y⟫_ℝ) : ConvexOn ℝ s f := by
  refine convexOn_of_forall_add_inner_le (f' := f') hs fun x hx y hy ↦ ?_
  set l := AffineMap.lineMap (k := ℝ) x y
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, l t ∈ s := fun t ht ↦ hs.lineMap_mem hx hy ht
  -- the derivative of `f ∘ l` at `t ∈ [0, 1]` is `⟪f' (l t), y - x⟫`
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f ∘ l) ⟪f' (l t), y - x⟫_ℝ t := by
    intro t ht
    have h := (hf' (l t) (hl t ht)).hasFDerivAt.comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := x) (b := y))
    rwa [InnerProductSpace.toDual_apply_apply] at h
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (f ∘ l) (fun t ↦ ⟪f' (l t), y - x⟫_ℝ)
    zero_lt_one (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
  have hl1 : l 1 = y := AffineMap.lineMap_apply_one x y
  have hl0 : l 0 = x := AffineMap.lineMap_apply_zero x y
  simp only [Function.comp_apply, hl1, hl0, sub_zero, div_one] at hceq
  -- monotonicity between `l c` and `x = l 0`
  have hm := hmono (l c) (hl c (Ioo_subset_Icc_self hc)) x hx
  have hlc : l c - x = c • (y - x) := by
    simp only [l, AffineMap.lineMap_apply_module']
    abel
  rw [hlc, real_inner_smul_left, inner_sub_right] at hm
  have h0 : 0 ≤ ⟪y - x, f' (l c)⟫_ℝ - ⟪y - x, f' x⟫_ℝ := nonneg_of_mul_nonneg_right hm hc.1
  rw [real_inner_comm (f' (l c)) (y - x), real_inner_comm (f' x) (y - x)] at h0
  linarith

/-- **Monotone gradients characterize convexity** [BC, Proposition 17.7][BC]: a function with a
gradient at every point of the convex set `s` is convex on `s` iff its gradient is monotone
on `s`. -/
theorem convexOn_iff_inner_sub_sub_nonneg (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientAt f (f' x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪x - y, f' x - f' y⟫_ℝ :=
  ⟨fun hf x hx y hy ↦ ConvexOn.inner_sub_sub_nonneg_of_hasGradientWithinAt hf hx hy
    (hasGradientWithinAt_of (hf' x hx)) (hasGradientWithinAt_of (hf' y hy)),
    convexOn_of_inner_sub_sub_nonneg hs hf'⟩

/-- **First-order necessary condition** on a convex set: if `x` minimizes `f` on the convex set
`C` and `f` has the gradient `g` within `C` at `x`, then `-g ∈ N_C x`, that is,
`⟪g, y - x⟫ ≥ 0` for every `y ∈ C` (a variational inequality). No convexity of `f` is needed. -/
theorem IsMinOn.neg_mem_normalCone_of_hasGradientWithinAt (hmin : IsMinOn f C x)
    (hC : Convex ℝ C) (hx : x ∈ C) (hg : HasGradientWithinAt f g C x) :
    -g ∈ normalCone C x := by
  refine ⟨hx, fun y hy ↦ ?_⟩
  have h := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    (hasGradientWithinAt_iff_hasFDerivWithinAt.1 hg)
    (sub_mem_posTangentConeAt_of_segment_subset (hC.segment_subset hx hy))
  rw [InnerProductSpace.toDual_apply_apply] at h
  rw [inner_neg_right, real_inner_comm, neg_nonpos]
  exact h

/-- **Optimality condition for differentiable convex problems** [BC, Proposition 27.8][BC]: if
`f` is convex on `C` and has the gradient `g` within `C` at `x ∈ C`, then `x` minimizes `f` on
`C` iff `-g ∈ N_C x`, that is, iff `⟪g, y - x⟫ ≥ 0` for every `y ∈ C`. [BC] states this for
`f ∈ Γ₀(H)` Gâteaux differentiable at `x`, a closed convex set `C` and a qualification condition;
here `f` is real valued and convex on `C` only, `C` need not be closed, and no qualification is
needed. -/
theorem ConvexOn.isMinOn_iff_neg_mem_normalCone_of_hasGradientWithinAt (hf : ConvexOn ℝ C f)
    (hx : x ∈ C) (hg : HasGradientWithinAt f g C x) :
    IsMinOn f C x ↔ -g ∈ normalCone C x := by
  refine ⟨fun hmin ↦ IsMinOn.neg_mem_normalCone_of_hasGradientWithinAt hmin hf.1 hx hg,
    fun h ↦ isMinOn_iff.2 fun y hy ↦ ?_⟩
  have h1 := ConvexOn.add_inner_le_of_hasGradientWithinAt hf hx hy hg
  have h2 := h.2 y hy
  rw [inner_neg_right, real_inner_comm, neg_nonpos] at h2
  linarith

/-- The optimality condition with the gradient at `x`. -/
theorem ConvexOn.isMinOn_iff_neg_mem_normalCone_of_hasGradientAt (hf : ConvexOn ℝ C f)
    (hx : x ∈ C) (hg : HasGradientAt f g x) : IsMinOn f C x ↔ -g ∈ normalCone C x :=
  ConvexOn.isMinOn_iff_neg_mem_normalCone_of_hasGradientWithinAt hf hx (hasGradientWithinAt_of hg)

end ConvexAnalysis
