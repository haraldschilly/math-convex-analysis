/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Subgradient
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The gradient inequality and subgradients of differentiable functions

The **gradient inequality** `f x + ⟪∇f x, y - x⟫ ≤ f y` for a real valued convex function, from a
derivative of `f` at `x` along the segment towards `y`, its form `f x + ⟪∇f x, y - x⟫ +
(m / 2) ‖y - x‖² ≤ f y` for an `m`-strongly convex function, and the subdifferential of a convex
function `f : H → ℝ` that is differentiable at `x`: the singleton `{∇f x}`. At a point of
differentiability every subgradient of any function is the gradient.

## Main statements

* `ConvexAnalysis.ConvexOn.add_hasLineDerivWithinAt_le`: the **gradient inequality**
  `f x + f' ≤ f y` for `f` convex on `s`, `x, y ∈ s` and a derivative `f'` of `f` at `x` in the
  direction `y - x`, within `s`; `ConvexAnalysis.ConvexOn.add_hasLineDerivAt_le` with a two-sided
  directional derivative.
* `ConvexAnalysis.Convex.tendsto_slope_of_hasLineDerivWithinAt`: the difference quotients along a
  segment of a convex set converge to the directional derivative.
* `ConvexAnalysis.ConvexOn.le_add_of_isMinOn_add`: **Fermat's rule** for `f + φ` on a set with a
  convex `f` and a differentiable `φ`; the versions for `EReal`-valued functions are in
  `Cocoercive.lean`.
* `ConvexAnalysis.ConvexOn.add_hasGradientWithinAt_le`: the gradient inequality
  `f x + ⟪g, y - x⟫ ≤ f y` with a gradient `g` of `f` at `x` within `s`, and
  `ConvexAnalysis.ConvexOn.add_hasGradientAt_le`.
* `ConvexAnalysis.StrongConvexOn.add_hasGradientWithinAt_add_le`: the gradient inequality
  `f x + ⟪g, y - x⟫ + (m / 2) ‖y - x‖² ≤ f y` of an `m`-strongly convex function.
* `ConvexAnalysis.hasGradientAt_of_hasFDerivAt`: a derivative `v ↦ ⟪a, v⟫`, for example computed in
  coordinates, gives the gradient `a`.
* `ConvexAnalysis.HasGradientAt.add`, `ConvexAnalysis.HasGradientAt.neg`,
  `ConvexAnalysis.HasGradientAt.sub`, `ConvexAnalysis.hasGradientAt_comp_of_hasFDerivAt` (the
  chain rule `∇(ℓ ∘ N) x = J† ∇ℓ (N x)`) and
  `ConvexAnalysis.HasGradientAt.hasDerivAt_apply_add_smul` (the derivative along a ray): calculus
  rules for gradients, which Mathlib does not state.
* `ConvexAnalysis.norm_adjoint_apply_le`: `‖T† v‖ ≤ ‖T‖ ‖v‖`.
* `ConvexAnalysis.add_inner_add_norm_sub_sq_div_le_of_forall_le`: the gradient inequality
  strengthened by `‖f' y - f' x‖² / (2 L)` under the descent inequality with constant `L`.
* `ConvexAnalysis.hasSubgradientAt_coe_of_hasGradientAt`: the gradient of a differentiable convex
  `f : H → ℝ` is a subgradient.
* `ConvexAnalysis.HasSubgradientAt.eq_of_hasGradientAt`: at a point of differentiability, every
  subgradient is the gradient; no convexity is needed.
* `ConvexAnalysis.subdifferential_coe_eq_singleton_of_hasGradientAt`: `∂f x = {∇f x}` for a convex
  `f` differentiable at `x`.

## Implementation notes

The gradient inequality is proved on the line through `x` and `y` with Mathlib's
one-dimensional `ConvexOn.le_slope_of_hasDerivWithinAt`. It needs only a directional derivative
within `s` (Mathlib's `HasLineDerivWithinAt`, a derivative of `t ↦ f (x + t • (y - x))` at `0`
within the preimage of `s`), so `f` may be arbitrary outside `s`; a Fréchet derivative within `s`
(`HasGradientWithinAt`) or a Gâteaux derivative at `x` gives one. The forms with a directional
derivative need no inner product and hold on every real vector space.

The open Mathlib PR #41494 (first-order convexity inequalities, open on 2026-12-01) proves
`ConvexOn.add_hasLineDerivAt_le`, `ConvexOn.add_hasFDerivAt_le`, `ConvexOn.add_fderiv_le`,
`ConvexOn.fderiv_sub_nonneg`, `ConvexOn.isMinOn_of_fderiv_eq_zero` and
`convexOn_iff_add_fderiv_le` on a real normed space. `ConvexAnalysis.ConvexOn.add_hasLineDerivAt_le`
has the name and the statement of the PR's lemma (on a real vector space); the forms within a set
and with a gradient follow the PR's pattern of names.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Propositions 10.8, 17.6 and 17.31, Theorem 18.15.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Theorem 5.8.
* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Theorem 2.1.5.

## Tags

subgradient, gradient, gradient inequality, directional derivative, differentiable convex
function, strongly convex function, Fréchet derivative
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

section LineDeriv

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {s : Set E} {x y : E} {f' : ℝ}

/-- The **gradient inequality** with a directional derivative: if `f` is convex on `s`, `x, y ∈ s`,
and `f'` is the derivative of `f` at `x` in the direction `y - x` within `s`, then
`f x + f' ≤ f y`. This contains [BC, Proposition 17.6][BC] (there with a Gâteaux gradient at `x`
and `f : H → ]-∞, +∞]` convex, which is the case `s = dom f` here); only the derivative of
`t ↦ f (x + t • (y - x))` at `0` within the preimage of `s` is used. -/
theorem ConvexOn.add_hasLineDerivWithinAt_le (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hf' : HasLineDerivWithinAt ℝ f f' s x (y - x)) : f x + f' ≤ f y := by
  have hl : ⇑(AffineMap.lineMap (k := ℝ) x y) = fun t : ℝ ↦ x + t • (y - x) := by
    ext t
    rw [AffineMap.lineMap_apply_module', add_comm]
  have hφ := hf.comp_affineMap (AffineMap.lineMap (k := ℝ) x y)
  rw [hl] at hφ
  have h0 : (0 : ℝ) ∈ (fun t : ℝ ↦ x + t • (y - x)) ⁻¹' s := by simpa using hx
  have h1 : (1 : ℝ) ∈ (fun t : ℝ ↦ x + t • (y - x)) ⁻¹' s := by simpa using hy
  have h := hφ.le_slope_of_hasDerivWithinAt h0 h1 zero_lt_one hf'
  simp only [slope_def_field, Function.comp_def, zero_smul, add_zero, one_smul, add_sub_cancel,
    sub_zero, div_one] at h
  linarith

/-- The **gradient inequality** with a directional derivative at `x`: if `f` is convex on `s`,
`x, y ∈ s`, and `f'` is the derivative of `f` at `x` in the direction `y - x`, then
`f x + f' ≤ f y`. This is the statement of `ConvexOn.add_hasLineDerivAt_le` in the open Mathlib
PR #41494. -/
theorem ConvexOn.add_hasLineDerivAt_le (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hf' : HasLineDerivAt ℝ f f' x (y - x)) : f x + f' ≤ f y :=
  ConvexOn.add_hasLineDerivWithinAt_le hf hx hy (hf'.hasLineDerivWithinAt s)

/-- The difference quotients of `f` at `x ∈ s` along a segment of the convex set `s` converge to
the derivative of `f` at `x` in the direction `y - x` within `s`. -/
theorem Convex.tendsto_slope_of_hasLineDerivWithinAt (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hf' : HasLineDerivWithinAt ℝ f f' s x (y - x)) :
    Tendsto (fun t : ℝ ↦ (f (x + t • (y - x)) - f x) / t) (𝓝[>] 0) (𝓝 f') := by
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ f (x + t • (y - x))) f' (Ioo 0 1) 0 :=
    HasDerivWithinAt.mono hf' fun t ht ↦ hs.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2.le⟩
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), nhdsWithin_Ioo_eq_nhdsGT one_pos] at h1
  refine h1.congr fun t ↦ ?_
  simp [slope_def_field]

/-- **Fermat's rule for a convex plus a differentiable function**, on a set: if `f` is convex on
`s`, `x ∈ s` minimizes `f + φ` on `s` and `φ'` is the derivative of `φ` at `x` in the direction
`y - x` within `s`, where `y ∈ s`, then `f x ≤ f y + φ'`. The function `φ` need not be convex. -/
theorem ConvexOn.le_add_of_isMinOn_add {φ : E → ℝ} {φ' : ℝ} (hf : ConvexOn ℝ s f) (hx : x ∈ s)
    (hy : y ∈ s) (hφ : HasLineDerivWithinAt ℝ φ φ' s x (y - x))
    (hmin : IsMinOn (fun z ↦ f z + φ z) s x) : f x ≤ f y + φ' := by
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, x + t • (y - x) ∈ s := fun t ht ↦
    hf.1.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2.le⟩
  have h2 : f x - f y ≤ φ' := by
    refine ge_of_tendsto (Convex.tendsto_slope_of_hasLineDerivWithinAt hf.1 hx hy hφ) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have h3 := isMinOn_iff.1 hmin _ (hmem t ht)
    have h4 := hf.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by module] at h4
    simp only [smul_eq_mul] at h4
    rw [le_div_iff₀ ht.1]
    linarith
  linarith

end LineDeriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {s : Set H} {g x y : H}

/-- The **gradient inequality** [BC, Proposition 17.6][BC]: if `f` is convex on `s` and has the
gradient `g` within `s` at `x ∈ s`, then `f x + ⟪g, y - x⟫ ≤ f y` for every `y ∈ s`. [BC] assumes
a Gâteaux gradient at `x`; here the gradient is a Fréchet gradient, but only within `s`, so the
two statements are incomparable. Both are cases of
`ConvexAnalysis.ConvexOn.add_hasLineDerivWithinAt_le`. -/
theorem ConvexOn.add_hasGradientWithinAt_le (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hg : HasGradientWithinAt f g s x) : f x + ⟪g, y - x⟫_ℝ ≤ f y := by
  have h := (hasGradientWithinAt_iff_hasFDerivWithinAt.1 hg).hasLineDerivWithinAt (y - x)
  rw [InnerProductSpace.toDual_apply_apply] at h
  exact ConvexOn.add_hasLineDerivWithinAt_le hf hx hy h

/-- The **gradient inequality** [BC, Proposition 17.6][BC] with the gradient at `x` (a Fréchet
gradient, where [BC] assumes a Gâteaux gradient): if `f` is convex on `s` and `x, y ∈ s`, then
`f x + ⟪g, y - x⟫ ≤ f y`. -/
theorem ConvexOn.add_hasGradientAt_le (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hg : HasGradientAt f g x) : f x + ⟪g, y - x⟫_ℝ ≤ f y := by
  have h := (hasGradientAt_iff_hasFDerivAt.1 hg).hasLineDerivAt (y - x)
  rw [InnerProductSpace.toDual_apply_apply] at h
  exact ConvexOn.add_hasLineDerivAt_le hf hx hy h

/-! ### Calculus rules for gradients

Mathlib's `Mathlib/Analysis/Calculus/Gradient/Basic.lean` has no sum, negation or chain rule for
`HasGradientAt`; they follow from the rules for `HasFDerivAt`. -/

section Rules

variable {f₂ : H → ℝ} {g₂ : H}

/-- The gradient `a` of `g` at `x` as the derivative `⟪a, ·⟫`, with `innerSL` in place of
`InnerProductSpace.toDual`. -/
theorem hasGradientAt_iff_hasFDerivAt_innerSL {g : H → ℝ} {a x : H} :
    HasGradientAt g a x ↔ HasFDerivAt g (innerSL ℝ a) x :=
  Iff.rfl

/-- A derivative `L` of `g` at `x` with `L v = ⟪a, v⟫` gives the gradient `a`. With it a gradient on
`EuclideanSpace ℝ ι` follows from a derivative computed in coordinates. -/
theorem hasGradientAt_of_hasFDerivAt {g : H → ℝ} {L : StrongDual ℝ H} {a x : H}
    (hg : HasFDerivAt g L x) (hL : ∀ v, L v = ⟪a, v⟫_ℝ) : HasGradientAt g a x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 (hg.congr_fderiv (ContinuousLinearMap.ext hL))

/-- A gradient is a gradient within every set. -/
theorem HasGradientAt.hasGradientWithinAt (hg : HasGradientAt f g x) :
    HasGradientWithinAt f g s x :=
  hasGradientWithinAt_iff_hasFDerivWithinAt.2 (hasGradientAt_iff_hasFDerivAt.1 hg).hasFDerivWithinAt

/-- The gradient of a sum is the sum of the gradients. -/
theorem HasGradientAt.add (hf : HasGradientAt f g x) (hf₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun y ↦ f y + f₂ y) (g + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hf₂.hasFDerivAt

/-- The gradient of `-f` is `-g`. -/
theorem HasGradientAt.neg (hf : HasGradientAt f g x) : HasGradientAt (fun y ↦ -f y) (-g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact hf.hasFDerivAt.neg

/-- The gradient of a difference is the difference of the gradients. -/
theorem HasGradientAt.sub (hf : HasGradientAt f g x) (hf₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun y ↦ f y - f₂ y) (g - g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.sub hf₂.hasFDerivAt

/-- The adjoint has the norm bound of the operator: `‖T† v‖ ≤ ‖T‖ ‖v‖`. -/
theorem norm_adjoint_apply_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] H) (v : H) : ‖T.adjoint v‖ ≤ ‖T‖ * ‖v‖ :=
  (T.adjoint.le_opNorm v).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- **Chain rule with the adjoint** (reverse mode for a scalar function): if `N` has the
derivative `J` at `x` and `ℓ` has the gradient `g` at `N x`, then `ℓ ∘ N` has the gradient `J† g`
at `x`. -/
theorem hasGradientAt_comp_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : E → H} {J : E →L[ℝ] H} {ℓ : H → ℝ} {x : E}
    (hN : HasFDerivAt N J x) (hℓ : HasGradientAt ℓ g (N x)) :
    HasGradientAt (ℓ ∘ N) (ContinuousLinearMap.adjoint J g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasGradientAt_iff_hasFDerivAt.1 hℓ).comp x hN using 1
  ext h
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- The derivative of `f` along the ray `t ↦ x + t p` is `⟪g, p⟫` at a point where `f` has the
gradient `g`. -/
theorem HasGradientAt.hasDerivAt_apply_add_smul {p : H} {t : ℝ}
    (hf : HasGradientAt f g (x + t • p)) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • p)) ⟪g, p⟫_ℝ t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • p) p t := by
    simpa using ((hasDerivAt_id t).smul_const p).const_add x
  have h2 := hf.hasFDerivAt.comp_hasDerivAt t h1
  rwa [InnerProductSpace.toDual_apply_apply] at h2

end Rules

/-- `(m / 2) ‖·‖²` has the gradient `m • x` at `x`. -/
private theorem hasGradientAt_const_mul_norm_sq (m : ℝ) (x : H) :
    HasGradientAt (fun w : H ↦ m / (2 : ℝ) * ‖w‖ ^ 2) (m • x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (m / 2)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  ext w
  simp [innerSL_apply_apply]
  ring

/-- A gradient `g` of `f` at `x` gives the gradient `g - m • x` of `f - (m / 2) ‖·‖²`. -/
theorem HasGradientAt.sub_const_mul_norm_sq (hg : HasGradientAt f g x) (m : ℝ) :
    HasGradientAt (fun w ↦ f w - m / (2 : ℝ) * ‖w‖ ^ 2) (g - m • x) x :=
  HasGradientAt.sub hg (hasGradientAt_const_mul_norm_sq m x)

/-- A gradient `g` of `f` at `x` within `s` gives the gradient `g - m • x` of
`f - (m / 2) ‖·‖²` within `s`. -/
theorem HasGradientWithinAt.sub_const_mul_norm_sq (hg : HasGradientWithinAt f g s x) (m : ℝ) :
    HasGradientWithinAt (fun w ↦ f w - m / (2 : ℝ) * ‖w‖ ^ 2) (g - m • x) s x := by
  rw [hasGradientWithinAt_iff_hasFDerivWithinAt, map_sub]
  exact (hasGradientWithinAt_iff_hasFDerivWithinAt.1 hg).sub
    (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_const_mul_norm_sq m x)).hasFDerivWithinAt

/-- The **gradient inequality of a strongly convex function**: if `f` is `m`-strongly convex on
`s` and has the gradient `g` within `s` at `x ∈ s`, then
`f x + ⟪g, y - x⟫ + (m / 2) ‖y - x‖² ≤ f y` for every `y ∈ s`. The proof applies the gradient
inequality to the convex function `f - (m / 2) ‖·‖²` (Mathlib's `strongConvexOn_iff_convex`,
[BC, Proposition 10.8][BC]). -/
theorem StrongConvexOn.add_hasGradientWithinAt_add_le {m : ℝ} (hf : StrongConvexOn s m f)
    (hx : x ∈ s) (hy : y ∈ s) (hg : HasGradientWithinAt f g s x) :
    f x + ⟪g, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have h := ConvexOn.add_hasGradientWithinAt_le (strongConvexOn_iff_convex.1 hf) hx hy
    (HasGradientWithinAt.sub_const_mul_norm_sq hg m)
  rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm y x] at h
  rw [norm_sub_sq_real, inner_sub_right]
  linarith

omit [CompleteSpace H] in
/-- The **gradient inequality strengthened by the gradient difference**: if `f'` satisfies the
gradient inequality `f x + ⟪f' x, y - x⟫ ≤ f y` and the descent inequality
`f y ≤ f x + ⟪f' x, y - x⟫ + L / 2 ‖y - x‖²` with `L ≥ 0`, then
`f x + ⟪f' x, y - x⟫ + ‖f' y - f' x‖² / (2 L) ≤ f y` (the proof of [Beck, Theorem 5.8][Beck],
(ii) ⇒ (iii), of (2.1.10) in [Nesterov, Theorem 2.1.5][Nesterov], and the inequality behind the
Baillon–Haddad theorem [BC, Theorem 18.15][BC]): compare `x` and `y` through the gradient step
`y - (f' y - f' x) / L`. No differentiability is assumed; for `L = 0` the added term is `0`
(division by `0` is `0`). -/
theorem add_inner_add_norm_sub_sq_div_le_of_forall_le {f' : H → H} {L : ℝ}
    (hl : ∀ x y, f x + ⟪f' x, y - x⟫_ℝ ≤ f y) (hL0 : 0 ≤ L)
    (hD : ∀ x y, f y ≤ f x + ⟪f' x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) (x y : H) :
    f x + ⟪f' x, y - x⟫_ℝ + ‖f' y - f' x‖ ^ 2 / (2 * L) ≤ f y := by
  rcases hL0.eq_or_lt with rfl | hL0
  · simpa using hl x y
  set d := f' y - f' x
  have h1 := hl x (y - L⁻¹ • d)
  have h2 := hD y (y - L⁻¹ • d)
  rw [show y - L⁻¹ • d - x = (y - x) - L⁻¹ • d by abel, inner_sub_right,
    real_inner_smul_right] at h1
  rw [show y - L⁻¹ • d - y = -(L⁻¹ • d) by abel, inner_neg_right, real_inner_smul_right,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL0.le), mul_pow] at h2
  have e : L⁻¹ * ⟪f' y, d⟫_ℝ - L⁻¹ * ⟪f' x, d⟫_ℝ = L⁻¹ * ‖d‖ ^ 2 := by
    rw [← mul_sub, ← inner_sub_left]
    exact congrArg _ (real_inner_self_eq_norm_sq d)
  have e2 : ‖d‖ ^ 2 / (2 * L) = L⁻¹ * ‖d‖ ^ 2 - L / 2 * (L⁻¹ ^ 2 * ‖d‖ ^ 2) := by
    field_simp
    ring
  rw [e2]
  linarith

/-- The gradient of a differentiable convex function is a subgradient
[BC, Proposition 17.31 (i)][BC] (there with a Gâteaux gradient, for `f : H → ]-∞, +∞]`). -/
theorem hasSubgradientAt_coe_of_hasGradientAt (hf : ConvexOn ℝ univ f) (hg : HasGradientAt f g x) :
    HasSubgradientAt (fun y ↦ (f y : EReal)) g x := by
  refine hasSubgradientAt_coe_iff.2 fun y ↦ ?_
  rw [real_inner_comm]
  exact ConvexOn.add_hasGradientAt_le hf (mem_univ x) (mem_univ y) hg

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
