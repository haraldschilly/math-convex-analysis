/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Gradient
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
set `s` of a real Hilbert space, with the gradient paired by the inner product: the gradient
inequality `f x + ⟪∇f x, y - x⟫ ≤ f y` and monotonicity of the gradient, their forms for strongly
convex functions, and the optimality condition `-∇f x ∈ N_C x` for minimizing a differentiable
convex function on a convex set.

## Main statements

* `ConvexAnalysis.convexOn_of_forall_add_inner_le`: the converse of the gradient inequality
  `ConvexAnalysis.ConvexOn.add_hasGradientWithinAt_le` (in `ConvexAnalysis.Gradient`), for any
  map `f' : H → H` in place of the gradient; `ConvexAnalysis.convexOn_iff_forall_add_inner_le` is
  the equivalence.
* `ConvexAnalysis.ConvexOn.inner_sub_sub_nonneg_of_hasGradientWithinAt`: the gradient of a convex
  function is monotone, `0 ≤ ⟪x - y, ∇f x - ∇f y⟫`;
  `ConvexAnalysis.ConvexOn.isMonotoneOp_gradient` states it for the operator `x ↦ {∇f x}`.
* `ConvexAnalysis.convexOn_of_inner_sub_sub_nonneg`: a function whose gradient is monotone on a
  convex set is convex there; `ConvexAnalysis.convexOn_iff_inner_sub_sub_nonneg` is the
  equivalence.
* `ConvexAnalysis.strictConvexOn_iff_inner_sub_sub_pos`: `f` is **strictly convex** on a convex
  set iff its gradient is strictly monotone, `0 < ⟪x - y, ∇f x - ∇f y⟫` for `x ≠ y`, and
  `ConvexAnalysis.strictConvexOn_iff_forall_add_inner_lt` iff the strict gradient inequality
  `f x + ⟪∇f x, y - x⟫ < f y` holds for `x ≠ y` ([BC, Proposition 17.10][BC]).
* `ConvexAnalysis.strongConvexOn_iff_forall_add_inner_add_le` and
  `ConvexAnalysis.strongConvexOn_iff_mul_norm_sub_sq_le_inner`: `f` is `m`-strongly convex iff
  `f x + ⟪∇f x, y - x⟫ + (m / 2) ‖y - x‖² ≤ f y`, iff the gradient is `m`-strongly monotone,
  `m ‖x - y‖² ≤ ⟪x - y, ∇f x - ∇f y⟫`
  (`ConvexAnalysis.StrongConvexOn.mul_norm_sub_sq_le_inner_of_hasGradientWithinAt`).
* `ConvexAnalysis.IsMinOn.neg_mem_normalCone_of_hasGradientWithinAt`: the **first-order
  necessary condition** `-∇f x ∈ N_C x` at a minimizer on a convex set, without convexity of `f`.
* `ConvexAnalysis.ConvexOn.isMinOn_iff_neg_mem_normalCone_of_hasGradientWithinAt`: for `f` convex
  on a convex set `C`, `x` minimizes `f` on `C` iff `-∇f x ∈ N_C x`.

## Implementation notes

The gradient is a hypothesis `HasGradientWithinAt f g s x` (or `HasGradientAt`), as in
`ConvexAnalysis.Gradient` and `ConvexAnalysis.Cocoercive`: a Fréchet gradient, where [BC] uses
Gâteaux gradients on an open domain, so the results here and those of [BC] are incomparable. A
derivative within `s` suffices for all results here, so `f` may be arbitrary outside `s`: the
converses of (strict, strong) monotonicity use the mean value theorem along segments
(`ConvexAnalysis.exists_mem_Ioo_sub_eq_inner_of_hasGradientWithinAt`), which needs only the
derivatives along the segment. The gradient inequality itself,
`ConvexAnalysis.ConvexOn.add_hasGradientWithinAt_le`, is proved in `ConvexAnalysis.Gradient` from
a directional derivative (`ConvexAnalysis.ConvexOn.add_hasLineDerivWithinAt_le`), which contains
[BC, Proposition 17.6][BC]. Strong convexity reduces to convexity of `f - (m / 2) ‖·‖²`
(Mathlib's `strongConvexOn_iff_convex`, [BC, Proposition 10.8][BC]).

The open Mathlib PR #41494 (first-order convexity inequalities, open on 2026-12-02) proves, on a
real normed space and with the Fréchet derivative, `ConvexOn.add_hasLineDerivAt_le`,
`ConvexOn.add_hasFDerivAt_le`, `ConvexOn.add_fderiv_le`, the monotonicity
`ConvexOn.fderiv_sub_nonneg`, the optimality condition `ConvexOn.isMinOn_of_fderiv_eq_zero` for a
vanishing derivative, the converse `convexOn_iff_add_fderiv_le`, and the strict inequality
`StrictConvexOn.add_hasFDerivAt_lt`. The statements here are their forms with the gradient, within
a set, with the converse of monotonicity, strict and strong convexity and the optimality condition
on a convex set. The gradient inequalities follow the PR's pattern of names
(`add_hasGradientWithinAt_le`, `add_hasGradientWithinAt_lt`); the PR has no gradient forms to
align the other names with, and neither the PR nor Mathlib has the strict monotonicity of the
gradient or its converse beyond dimension one (`StrictMonoOn.strictConvexOn_of_deriv`). The strict
results follow optlib's `strict_convex_iff_monotone_gradient` in content; the proofs here are
those of the convex case.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Propositions 10.8, 17.6, 17.7, 17.10 and 27.8,
  Example 22.4.

## Tags

convex function, gradient, first-order condition, gradient inequality, monotone gradient,
strictly convex function, strictly monotone gradient, strongly convex function, strongly monotone
gradient, normal cone, variational inequality, constrained optimization
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H} {s C : Set H} {g u v x y : H} {m : ℝ}

/-- A gradient is a gradient within every set. -/
theorem HasGradientAt.hasGradientWithinAt (hg : HasGradientAt f g x) :
    HasGradientWithinAt f g s x :=
  hasGradientWithinAt_iff_hasFDerivWithinAt.2 (hasGradientAt_iff_hasFDerivAt.1 hg).hasFDerivWithinAt

/-- **Monotonicity of the gradient**, [BC, Proposition 17.7][BC] (i)⇒(iii) with a Fréchet gradient
within `s` in place of [BC]'s Gâteaux gradient on an open domain: for `f` convex on `s` with
gradients `u` at `x ∈ s` and `v` at `y ∈ s` (within `s`), `0 ≤ ⟪x - y, u - v⟫`. -/
theorem ConvexOn.inner_sub_sub_nonneg_of_hasGradientWithinAt (hf : ConvexOn ℝ s f) (hx : x ∈ s)
    (hy : y ∈ s) (hu : HasGradientWithinAt f u s x) (hv : HasGradientWithinAt f v s y) :
    0 ≤ ⟪x - y, u - v⟫_ℝ := by
  have h1 := ConvexOn.add_hasGradientWithinAt_le hf hx hy hu
  have h2 := ConvexOn.add_hasGradientWithinAt_le hf hy hx hv
  have e : ⟪x - y, u - v⟫_ℝ = -⟪u, y - x⟫_ℝ - ⟪v, x - y⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm, real_inner_comm v, ← neg_sub y x, inner_neg_right]
  rw [e]
  linarith

/-- The gradient of a convex differentiable function `f : H → ℝ` is a monotone operator,
[BC, Proposition 17.7][BC] (i)⇒(iii) with a Fréchet gradient in place of [BC]'s Gâteaux
gradient. -/
theorem ConvexOn.isMonotoneOp_gradient (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) : IsMonotoneOp fun x ↦ ({f' x} : Set H) := by
  rintro x y u v rfl rfl
  exact ConvexOn.inner_sub_sub_nonneg_of_hasGradientWithinAt hf (mem_univ x) (mem_univ y)
    (HasGradientAt.hasGradientWithinAt (hf' x)) (HasGradientAt.hasGradientWithinAt (hf' y))

omit [CompleteSpace H] in
/-- **Converse of the gradient inequality** [BC, Proposition 17.7][BC] (ii)⇒(i): if
`f x + ⟪f' x, y - x⟫ ≤ f y` for all `x, y` in a convex set `s`, then `f` is convex on `s`. No
differentiability is needed: `f'` is any map, for example a selection of subgradients, and `s` is
any convex set, where [BC] assumes an open domain and Gâteaux differentiability. -/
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

/-- **First-order characterization of convexity**, [BC, Proposition 17.7][BC] (i)⇔(ii) with a
Fréchet gradient within `s` in place of [BC]'s Gâteaux gradient: a function with a gradient
within the convex set `s` at every point of `s` is convex on `s` iff it satisfies the gradient
inequality. [BC] assumes `dom f` open; here `s` is any convex set. -/
theorem convexOn_iff_forall_add_inner_le (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientWithinAt f (f' x) s x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + ⟪f' x, y - x⟫_ℝ ≤ f y :=
  ⟨fun hf x hx _ hy ↦ ConvexOn.add_hasGradientWithinAt_le hf hx hy (hf' x hx),
    convexOn_of_forall_add_inner_le hs⟩

/-- **Mean value theorem on a segment** with gradients within a convex set `s`: for `x, y ∈ s`
there is `c ∈ (0, 1)` with `z = x + c (y - x) ∈ s` and `f y - f x = ⟪f' z, y - x⟫`. Only the
derivatives along the segment are used. -/
theorem exists_mem_Ioo_sub_eq_inner_of_hasGradientWithinAt (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientWithinAt f (f' x) s x) (hx : x ∈ s) (hy : y ∈ s) :
    ∃ c ∈ Ioo (0 : ℝ) 1, x + c • (y - x) ∈ s ∧ f y - f x = ⟪f' (x + c • (y - x)), y - x⟫_ℝ := by
  set l := AffineMap.lineMap (k := ℝ) x y
  have hl : MapsTo l (Icc (0 : ℝ) 1) s := fun t ht ↦ hs.lineMap_mem hx hy ht
  -- the derivative of `f ∘ l` within `[0, 1]` at `t` is `⟪f' (l t), y - x⟫`
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ l) ⟪f' (l t), y - x⟫_ℝ (Icc 0 1) t := by
    intro t ht
    have h := (hasGradientWithinAt_iff_hasFDerivWithinAt.1 (hf' (l t) (hl ht)))
      |>.comp_hasDerivWithinAt t
        (AffineMap.hasDerivAt_lineMap (a := x) (b := y)).hasDerivWithinAt hl
    rwa [InnerProductSpace.toDual_apply_apply] at h
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (f ∘ l) (fun t ↦ ⟪f' (l t), y - x⟫_ℝ)
    zero_lt_one (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hl1 : l 1 = y := AffineMap.lineMap_apply_one x y
  have hl0 : l 0 = x := AffineMap.lineMap_apply_zero x y
  have hlc : l c = x + c • (y - x) := by
    simp only [l, AffineMap.lineMap_apply_module']
    module
  simp only [Function.comp_apply, hl1, hl0, sub_zero, div_one] at hceq
  exact ⟨c, hc, hlc ▸ hl (Ioo_subset_Icc_self hc), by rw [← hlc, hceq]⟩

/-- **A function with a monotone gradient is convex**, [BC, Proposition 17.7][BC] (iii)⇒(i) with a
Fréchet gradient within `s` in place of [BC]'s Gâteaux gradient: if `f` has the gradient `f' x`
within the convex set `s` at every point `x ∈ s` and `0 ≤ ⟪x - y, f' x - f' y⟫` for all
`x, y ∈ s`, then `f` is convex on `s`. The proof applies the mean value theorem on segments. [BC]
assumes `dom f` open. -/
theorem convexOn_of_inner_sub_sub_nonneg (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientWithinAt f (f' x) s x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪x - y, f' x - f' y⟫_ℝ) : ConvexOn ℝ s f := by
  refine convexOn_of_forall_add_inner_le (f' := f') hs fun x hx y hy ↦ ?_
  obtain ⟨c, hc, hcs, hceq⟩ := exists_mem_Ioo_sub_eq_inner_of_hasGradientWithinAt hs hf' hx hy
  -- monotonicity between `x + c (y - x)` and `x`
  have hm := hmono _ hcs x hx
  rw [add_sub_cancel_left, real_inner_smul_left, inner_sub_right] at hm
  have h0 := nonneg_of_mul_nonneg_right hm hc.1
  rw [real_inner_comm (y - x) (f' (x + c • (y - x)))] at hceq
  rw [real_inner_comm (y - x) (f' x)]
  linarith

/-- **Monotone gradients characterize convexity**, [BC, Proposition 17.7][BC] (i)⇔(iii) with a
Fréchet gradient within `s` in place of [BC]'s Gâteaux gradient: a function with a gradient within
the convex set `s` at every point of `s` is convex on `s` iff its gradient is monotone on `s`. -/
theorem convexOn_iff_inner_sub_sub_nonneg (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientWithinAt f (f' x) s x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪x - y, f' x - f' y⟫_ℝ :=
  ⟨fun hf x hx y hy ↦ ConvexOn.inner_sub_sub_nonneg_of_hasGradientWithinAt hf hx hy
    (hf' x hx) (hf' y hy),
    convexOn_of_inner_sub_sub_nonneg hs hf'⟩

section Strict

/-- **Strict gradient inequality**, [BC, Proposition 17.10][BC] (i)⇒(ii) with a Fréchet gradient
within `s` in place of [BC]'s Gâteaux gradient: for `f` strictly convex on `s` with a gradient `g`
within `s` at `x ∈ s`, `f x + ⟪g, y - x⟫ < f y` for every `y ∈ s` other than `x`. -/
theorem StrictConvexOn.add_hasGradientWithinAt_lt (hf : StrictConvexOn ℝ s f) (hx : x ∈ s)
    (hy : y ∈ s) (hxy : x ≠ y) (hg : HasGradientWithinAt f g s x) :
    f x + ⟪g, y - x⟫_ℝ < f y := by
  set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz : z ∈ s := hf.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have h1 := hf.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have h2 := ConvexOn.add_hasGradientWithinAt_le hf.convexOn hx hz hg
  have e : z - x = (1 / 2 : ℝ) • (y - x) := by
    simp only [z]
    module
  rw [e, real_inner_smul_right] at h2
  simp only [smul_eq_mul] at h1
  linarith

/-- The gradient of a strictly convex function is **strictly monotone**,
[BC, Proposition 17.10][BC] (i)⇒(iii) with a Fréchet gradient within `s` in place of [BC]'s
Gâteaux gradient: for `f` strictly convex on `s` with gradients `u` at `x ∈ s` and `v` at `y ∈ s`
(within `s`) and `x ≠ y`, `0 < ⟪x - y, u - v⟫`. -/
theorem StrictConvexOn.inner_sub_sub_pos_of_hasGradientWithinAt (hf : StrictConvexOn ℝ s f)
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) (hu : HasGradientWithinAt f u s x)
    (hv : HasGradientWithinAt f v s y) : 0 < ⟪x - y, u - v⟫_ℝ := by
  have h1 := StrictConvexOn.add_hasGradientWithinAt_lt hf hx hy hxy hu
  have h2 := StrictConvexOn.add_hasGradientWithinAt_lt hf hy hx hxy.symm hv
  have e : ⟪x - y, u - v⟫_ℝ = -⟪u, y - x⟫_ℝ - ⟪v, x - y⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm, real_inner_comm v, ← neg_sub y x, inner_neg_right]
  rw [e]
  linarith

omit [CompleteSpace H] in
/-- **Converse of the strict gradient inequality** [BC, Proposition 17.10][BC] (ii)⇒(i): if
`f x + ⟪f' x, y - x⟫ < f y` for all `x ≠ y` in a convex set `s`, then `f` is strictly convex on
`s`. No differentiability is needed: `f'` is any map. -/
theorem strictConvexOn_of_forall_add_inner_lt (hs : Convex ℝ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x + ⟪f' x, y - x⟫_ℝ < f y) : StrictConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  set z := (1 - b) • x + b • y
  have hz : z ∈ s := hs hx hy ha.le hb.le hab
  have hzx : x - z = b • (x - y) := by
    simp only [z]
    module
  have hzy : y - z = -((1 - b) • (x - y)) := by
    simp only [z]
    module
  have hxy' : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hzx' : z ≠ x := fun h ↦ smul_ne_zero hb.ne' hxy' (by rw [← hzx, h, sub_self])
  have hzy' : z ≠ y := fun h ↦ (neg_ne_zero.2 (smul_ne_zero ha.ne' hxy'))
    (by rw [← hzy, h, sub_self])
  have h1 := h z hz x hx hzx'
  have h2 := h z hz y hy hzy'
  rw [hzx, real_inner_smul_right] at h1
  rw [hzy, inner_neg_right, real_inner_smul_right] at h2
  simp only [smul_eq_mul]
  calc f z = (1 - b) * (f z + b * ⟪f' z, x - y⟫_ℝ) +
        b * (f z + -((1 - b) * ⟪f' z, x - y⟫_ℝ)) := by ring
    _ < (1 - b) * f x + b * f y :=
        add_lt_add (mul_lt_mul_of_pos_left h1 ha) (mul_lt_mul_of_pos_left h2 hb)

/-- **First-order characterization of strict convexity**, [BC, Proposition 17.10][BC] (i)⇔(ii)
with a Fréchet gradient within `s` in place of [BC]'s Gâteaux gradient: a function with a
gradient within the convex set `s` at every point of `s` is strictly convex on `s` iff
`f x + ⟪f' x, y - x⟫ < f y` for all `x ≠ y` in `s`. [BC] assumes `dom f` open. -/
theorem strictConvexOn_iff_forall_add_inner_lt (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientWithinAt f (f' x) s x) :
    StrictConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x + ⟪f' x, y - x⟫_ℝ < f y :=
  ⟨fun hf x hx _ hy hxy ↦ StrictConvexOn.add_hasGradientWithinAt_lt hf hx hy hxy (hf' x hx),
    strictConvexOn_of_forall_add_inner_lt hs⟩

/-- **A function with a strictly monotone gradient is strictly convex**,
[BC, Proposition 17.10][BC] (iii)⇒(i) with a Fréchet gradient within `s` in place of [BC]'s
Gâteaux gradient: if `f` has the gradient `f' x` within the convex set `s` at every point
`x ∈ s` and `0 < ⟪x - y, f' x - f' y⟫` for all `x ≠ y` in `s`, then `f` is strictly convex on `s`.
The proof applies the mean value theorem on segments. -/
theorem strictConvexOn_of_inner_sub_sub_pos (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientWithinAt f (f' x) s x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < ⟪x - y, f' x - f' y⟫_ℝ) :
    StrictConvexOn ℝ s f := by
  refine strictConvexOn_of_forall_add_inner_lt (f' := f') hs fun x hx y hy hxy ↦ ?_
  obtain ⟨c, hc, hcs, hceq⟩ := exists_mem_Ioo_sub_eq_inner_of_hasGradientWithinAt hs hf' hx hy
  have hne : x + c • (y - x) ≠ x := fun h ↦ smul_ne_zero hc.1.ne' (sub_ne_zero.2 hxy.symm)
    (by rw [← add_sub_cancel_left x (c • (y - x)), h, sub_self])
  -- strict monotonicity between `x + c (y - x)` and `x`
  have hm := hmono _ hcs x hx hne
  rw [add_sub_cancel_left, real_inner_smul_left, inner_sub_right] at hm
  have h0 := pos_of_mul_pos_right hm hc.1.le
  rw [real_inner_comm (y - x) (f' (x + c • (y - x)))] at hceq
  rw [real_inner_comm (y - x) (f' x)]
  linarith

/-- **Strictly monotone gradients characterize strict convexity**, [BC, Proposition 17.10][BC]
(i)⇔(iii) with a Fréchet gradient within `s` in place of [BC]'s Gâteaux gradient: a function with
a gradient within the convex set `s` at every point of `s` is strictly convex on `s` iff its
gradient is strictly monotone on `s`, `0 < ⟪x - y, f' x - f' y⟫` for `x ≠ y`. [BC] assumes
`dom f` open. Mathlib has the one-dimensional sufficient condition
`StrictMonoOn.strictConvexOn_of_deriv`. -/
theorem strictConvexOn_iff_inner_sub_sub_pos (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientWithinAt f (f' x) s x) :
    StrictConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < ⟪x - y, f' x - f' y⟫_ℝ :=
  ⟨fun hf x hx y hy hxy ↦ StrictConvexOn.inner_sub_sub_pos_of_hasGradientWithinAt hf hx hy hxy
    (hf' x hx) (hf' y hy), strictConvexOn_of_inner_sub_sub_pos hs hf'⟩

end Strict

section Strong

/-- The gradient of an `m`-strongly convex function is **`m`-strongly monotone**: for `f`
`m`-strongly convex on `s` with gradients `u` at `x ∈ s` and `v` at `y ∈ s` (within `s`),
`m ‖x - y‖² ≤ ⟪x - y, u - v⟫` (compare [BC, Example 22.4 (iv)][BC], there for `∂f`). -/
theorem StrongConvexOn.mul_norm_sub_sq_le_inner_of_hasGradientWithinAt (hf : StrongConvexOn s m f)
    (hx : x ∈ s) (hy : y ∈ s) (hu : HasGradientWithinAt f u s x)
    (hv : HasGradientWithinAt f v s y) : m * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := by
  have h1 := StrongConvexOn.add_hasGradientWithinAt_add_le hf hx hy hu
  have h2 := StrongConvexOn.add_hasGradientWithinAt_add_le hf hy hx hv
  have e : ⟪x - y, u - v⟫_ℝ = -⟪u, y - x⟫_ℝ - ⟪v, x - y⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm, real_inner_comm v, ← neg_sub y x, inner_neg_right]
  rw [norm_sub_rev y x] at h1
  rw [e]
  linarith

omit [CompleteSpace H] in
/-- **Converse of the gradient inequality of a strongly convex function**: if
`f x + ⟪f' x, y - x⟫ + (m / 2) ‖y - x‖² ≤ f y` for all `x, y` in a convex set `s`, then `f` is
`m`-strongly convex on `s`; `f'` is any map. -/
theorem strongConvexOn_of_forall_add_inner_add_le (hs : Convex ℝ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x + ⟪f' x, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y) :
    StrongConvexOn s m f := by
  refine strongConvexOn_iff_convex.2
    (convexOn_of_forall_add_inner_le (f' := fun x ↦ f' x - m • x) hs fun x hx y hy ↦ ?_)
  have hxy := h x hx y hy
  rw [norm_sub_sq_real, inner_sub_right] at hxy
  rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm y x]
  linarith

/-- **First-order characterization of strong convexity**: a function with a gradient within the
convex set `s` at every point of `s` is `m`-strongly convex on `s` iff
`f x + ⟪f' x, y - x⟫ + (m / 2) ‖y - x‖² ≤ f y` for all `x, y ∈ s`. -/
theorem strongConvexOn_iff_forall_add_inner_add_le (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientWithinAt f (f' x) s x) :
    StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + ⟪f' x, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  ⟨fun hf x hx _ hy ↦ StrongConvexOn.add_hasGradientWithinAt_add_le hf hx hy (hf' x hx),
    strongConvexOn_of_forall_add_inner_add_le hs⟩

/-- **A function with a strongly monotone gradient is strongly convex**: if `f` has the gradient
`f' x` within the convex set `s` at every point `x ∈ s` and
`m ‖x - y‖² ≤ ⟪x - y, f' x - f' y⟫` for all `x, y ∈ s`, then `f` is `m`-strongly convex on
`s`. -/
theorem strongConvexOn_of_mul_norm_sub_sq_le_inner (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientWithinAt f (f' x) s x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, m * ‖x - y‖ ^ 2 ≤ ⟪x - y, f' x - f' y⟫_ℝ) :
    StrongConvexOn s m f := by
  refine strongConvexOn_iff_convex.2 (convexOn_of_inner_sub_sub_nonneg (f' := fun x ↦ f' x - m • x)
    hs (fun x hx ↦ HasGradientWithinAt.sub_const_mul_norm_sq (hf' x hx) m) fun x hx y hy ↦ ?_)
  have h := hmono x hx y hy
  rw [show f' x - m • x - (f' y - m • y) = (f' x - f' y) - m • (x - y) by module, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- **Strongly monotone gradients characterize strong convexity**: a function with a gradient
within the convex set `s` at every point of `s` is `m`-strongly convex on `s` iff its gradient is
`m`-strongly monotone on `s`. -/
theorem strongConvexOn_iff_mul_norm_sub_sq_le_inner (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientWithinAt f (f' x) s x) :
    StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s, m * ‖x - y‖ ^ 2 ≤ ⟪x - y, f' x - f' y⟫_ℝ :=
  ⟨fun hf x hx y hy ↦ StrongConvexOn.mul_norm_sub_sq_le_inner_of_hasGradientWithinAt hf hx hy
    (hf' x hx) (hf' y hy),
    strongConvexOn_of_mul_norm_sub_sq_le_inner hs hf'⟩

end Strong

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

/-- **Optimality condition for differentiable convex problems**, [BC, Proposition 27.8][BC]
(i)⇔(vi) with a Fréchet gradient within `C` in place of [BC]'s Gâteaux gradient at `x`: if `f` is
convex on `C` and has the gradient `g` within `C` at `x ∈ C`, then `x` minimizes `f` on `C` iff
`-g ∈ N_C x`, that is, iff `⟪g, y - x⟫ ≥ 0` for every `y ∈ C`. [BC] states this for
`f ∈ Γ₀(H)`, a closed convex set `C` and a qualification condition; here `f` is real valued and
convex on `C` only, `C` need not be closed, and no qualification is needed. -/
theorem ConvexOn.isMinOn_iff_neg_mem_normalCone_of_hasGradientWithinAt (hf : ConvexOn ℝ C f)
    (hx : x ∈ C) (hg : HasGradientWithinAt f g C x) :
    IsMinOn f C x ↔ -g ∈ normalCone C x := by
  refine ⟨fun hmin ↦ IsMinOn.neg_mem_normalCone_of_hasGradientWithinAt hmin hf.1 hx hg,
    fun h ↦ isMinOn_iff.2 fun y hy ↦ ?_⟩
  have h1 := ConvexOn.add_hasGradientWithinAt_le hf hx hy hg
  have h2 := h.2 y hy
  rw [inner_neg_right, real_inner_comm, neg_nonpos] at h2
  linarith

/-- The optimality condition with the gradient at `x`. -/
theorem ConvexOn.isMinOn_iff_neg_mem_normalCone_of_hasGradientAt (hf : ConvexOn ℝ C f)
    (hx : x ∈ C) (hg : HasGradientAt f g x) : IsMinOn f C x ↔ -g ∈ normalCone C x :=
  ConvexOn.isMinOn_iff_neg_mem_normalCone_of_hasGradientWithinAt hf hx
    (HasGradientAt.hasGradientWithinAt hg)

end ConvexAnalysis
