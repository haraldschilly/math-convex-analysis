/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly
-/
module

public import ConvexAnalysis.Prox
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The Moreau envelope

## Main definitions

* `ConvexAnalysis.moreauEnvelope γ f x = ⨅ y, f y + ‖y - x‖² / (2γ)`, the Moreau envelope (Moreau–
  Yosida regularization) of `f : H → EReal` with parameter `γ`.

## Main results

For proper lower semicontinuous convex `f`, `γ > 0` and complete `H`, with
`prox_{γf} = prox (fun y ↦ (γ : EReal) * f y)`:

* `ConvexAnalysis.ConvexFun.moreauEnvelope_eq`: the infimum is attained at `prox_{γf} x`, so the
  envelope is real valued.
* `ConvexAnalysis.ConvexFun.convexOn_moreauEnvelope`: the envelope is convex.
* `ConvexAnalysis.ConvexFun.hasGradientAt_moreauEnvelope`: the envelope is Fréchet differentiable,
  with gradient `(x - prox_{γf} x) / γ`.
* `ConvexAnalysis.ConvexFun.norm_gradient_moreauEnvelope_sub_le`: the gradient is
  `γ⁻¹`-Lipschitz.
* `ConvexAnalysis.moreauEnvelope_le` and `ConvexAnalysis.iInf_moreauEnvelope`: `e_γ f ≤ f`, with
  the same infimum, for every `f`.

## Implementation notes

Differentiability follows from two comparisons. With `p = prox_{γf} x` and `q = prox_{γf} (x + h)`,
`p` is a candidate at `x + h` and `q` one at `x`, so
`|e (x + h) - e x - ⟪(x - p) / γ, h⟫| ≤ ‖h‖² / (2γ)`, where the lower bound uses
`‖q - p‖ ≤ ‖h‖`. The gradient is `γ⁻¹`-Lipschitz because `id - prox_{γf}` is nonexpansive.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 12 and 24.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {γ : ℝ}

/-- The **Moreau envelope** `e_γ f x = ⨅ y, f y + ‖y - x‖² / (2γ)` [BC, Chapter 12]. -/
noncomputable def moreauEnvelope (γ : ℝ) (f : H → EReal) (x : H) : EReal :=
  ⨅ y, f y + ((‖y - x‖ ^ 2 / (2 * γ) : ℝ) : EReal)

omit [InnerProductSpace ℝ H] in
theorem moreauEnvelope_le_add (γ : ℝ) (f : H → EReal) (x y : H) :
    moreauEnvelope γ f x ≤ f y + ((‖y - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) :=
  iInf_le (fun y ↦ f y + ((‖y - x‖ ^ 2 / (2 * γ) : ℝ) : EReal)) y

omit [InnerProductSpace ℝ H] in
/-- The envelope lies below the function. -/
theorem moreauEnvelope_le (γ : ℝ) (f : H → EReal) (x : H) : moreauEnvelope γ f x ≤ f x := by
  simpa using moreauEnvelope_le_add γ f x x

omit [InnerProductSpace ℝ H] in
/-- The envelope has the same infimum as the function, for `γ > 0`. -/
theorem iInf_moreauEnvelope (hγ : 0 < γ) (f : H → EReal) :
    ⨅ x, moreauEnvelope γ f x = ⨅ x, f x := by
  refine le_antisymm (iInf_mono fun x ↦ moreauEnvelope_le γ f x)
    (le_iInf fun x ↦ le_iInf fun y ↦ ?_)
  exact (iInf_le f y).trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))

/-- The complement `id - prox f` of a proximal map is nonexpansive. -/
theorem ConvexFun.norm_sub_prox_sub_sub_prox_le [CompleteSpace H] (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (x y : H) :
    ‖(x - prox f x) - (y - prox f y)‖ ≤ ‖x - y‖ := by
  have h := hf.norm_prox_sub_prox_sq_le_inner hlsc hp x y
  have e : (x - prox f x) - (y - prox f y) = (x - y) - (prox f x - prox f y) := by abel
  have h2 : ‖(x - prox f x) - (y - prox f y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [e, norm_sub_sq_real, real_inner_comm]
    nlinarith [real_inner_le_norm (prox f x - prox f y) (x - y), sq_nonneg ‖prox f x - prox f y‖]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h2

section Envelope

variable [CompleteSpace H] (hf : ConvexFun f) (hlsc : LowerSemicontinuous f) (hp : IsProper f)
  (hγ : 0 < γ)
include hf hlsc hp hγ

omit hp in
private theorem isProxAt_prox_const_mul (x : H) :
    IsProxAt (fun y ↦ (γ : EReal) * f y) (prox (fun y ↦ (γ : EReal) * f y) x) x :=
  (hf.const_mul hγ.le).isProxAt_prox (lowerSemicontinuous_const_mul hlsc hγ.le) x

private theorem apply_prox_const_mul_eq_coe (x : H) :
    f (prox (fun y ↦ (γ : EReal) * f y) x) =
      ((f (prox (fun y ↦ (γ : EReal) * f y) x)).toReal : EReal) := by
  have h := (isProxAt_prox_const_mul hf hlsc hγ x).lt_top (hp.const_mul hγ)
  exact (EReal.coe_toReal ((coe_mul_lt_top_iff hγ).1 h).ne (hp.ne_bot _)).symm

omit hp in
/-- The infimum in the Moreau envelope is attained at `prox_{γf} x` [BC, Chapter 12]. -/
theorem ConvexFun.moreauEnvelope_eq (x : H) :
    moreauEnvelope γ f x = f (prox (fun y ↦ (γ : EReal) * f y) x) +
      ((‖prox (fun y ↦ (γ : EReal) * f y) x - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) :=
  le_antisymm (moreauEnvelope_le_add γ f x _)
    (le_iInf ((isProxAt_const_mul_iff_forall hγ).1 (isProxAt_prox_const_mul hf hlsc hγ x)))

/-- The Moreau envelope is real valued. -/
theorem ConvexFun.moreauEnvelope_eq_coe (x : H) :
    moreauEnvelope γ f x = (((moreauEnvelope γ f x).toReal : ℝ) : EReal) := by
  rw [hf.moreauEnvelope_eq hlsc hγ x, apply_prox_const_mul_eq_coe hf hlsc hp hγ x,
    ← EReal.coe_add, EReal.toReal_coe]

private theorem toReal_moreauEnvelope (x : H) :
    (moreauEnvelope γ f x).toReal = (f (prox (fun y ↦ (γ : EReal) * f y) x)).toReal +
      ‖prox (fun y ↦ (γ : EReal) * f y) x - x‖ ^ 2 / (2 * γ) := by
  rw [hf.moreauEnvelope_eq hlsc hγ x, apply_prox_const_mul_eq_coe hf hlsc hp hγ x,
    ← EReal.coe_add]
  simp only [EReal.toReal_coe]

/-- Any point `z` with `f z` finite bounds the envelope at `y`. -/
private theorem toReal_moreauEnvelope_le {z : H} {r : ℝ} (hz : f z = r) (y : H) :
    (moreauEnvelope γ f y).toReal ≤ r + ‖z - y‖ ^ 2 / (2 * γ) := by
  have h := moreauEnvelope_le_add γ f y z
  rw [hf.moreauEnvelope_eq_coe hlsc hp hγ y, hz, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  exact h

/-- The Moreau envelope is convex [BC, Chapter 12]. -/
theorem ConvexFun.convexOn_moreauEnvelope :
    ConvexOn ℝ univ (fun y ↦ (moreauEnvelope γ f y).toReal) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  set P := prox (fun y ↦ (γ : EReal) * f y)
  set r₁ := (f (P x₁)).toReal
  set r₂ := (f (P x₂)).toReal
  have h₁ := apply_prox_const_mul_eq_coe hf hlsc hp hγ x₁
  have h₂ := apply_prox_const_mul_eq_coe hf hlsc hp hγ x₂
  have hc := hf.apply_smul_add_smul_le h₁.le h₂.le ha hb hab
  -- the envelope at the combination is at most the value at the combination of the prox points
  have hle : (moreauEnvelope γ f (a • x₁ + b • x₂)).toReal ≤
      a * r₁ + b * r₂ + ‖(a • P x₁ + b • P x₂) - (a • x₁ + b • x₂)‖ ^ 2 / (2 * γ) := by
    have h := (moreauEnvelope_le_add γ f (a • x₁ + b • x₂) (a • P x₁ + b • P x₂)).trans
      (add_le_add hc le_rfl)
    rw [hf.moreauEnvelope_eq_coe hlsc hp hγ, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact h
  have e : (a • P x₁ + b • P x₂) - (a • x₁ + b • x₂) = a • (P x₁ - x₁) + b • (P x₂ - x₂) := by
    module
  rw [e] at hle
  -- convexity of `‖·‖²`
  set u := P x₁ - x₁
  set v := P x₂ - x₂
  have n1 : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := (norm_add_le _ _).trans (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have n2 : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) n1 2
  have n3 : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
    obtain rfl : b = 1 - a := by linarith
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), mul_nonneg ha hb]
  have n4 : ‖a • u + b • v‖ ^ 2 / (2 * γ) ≤ (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) / (2 * γ) :=
    div_le_div_of_nonneg_right (n2.trans n3) (by positivity)
  simp only [smul_eq_mul]
  rw [toReal_moreauEnvelope hf hlsc hp hγ x₁, toReal_moreauEnvelope hf hlsc hp hγ x₂]
  have e2 : (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) / (2 * γ) =
      a * (‖u‖ ^ 2 / (2 * γ)) + b * (‖v‖ ^ 2 / (2 * γ)) := by ring
  nlinarith

/-- The Moreau envelope is Fréchet differentiable with gradient `(x - prox_{γf} x) / γ`
[BC, Chapter 12]. -/
theorem ConvexFun.hasGradientAt_moreauEnvelope (x : H) :
    HasGradientAt (fun y ↦ (moreauEnvelope γ f y).toReal)
      (γ⁻¹ • (x - prox (fun y ↦ (γ : EReal) * f y) x)) x := by
  set P := prox (fun y ↦ (γ : EReal) * f y)
  have hne : ∀ y z, ‖P y - P z‖ ≤ ‖y - z‖ := (hf.const_mul hγ.le).norm_prox_sub_prox_le
    (lowerSemicontinuous_const_mul hlsc hγ.le) (hp.const_mul hγ)
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : H) (by positivity : 0 < 2 * γ * c)] with h hh
  rw [mem_ball_zero_iff] at hh
  set p := P x
  set q := P (x + h)
  have hp' := apply_prox_const_mul_eq_coe hf hlsc hp hγ x
  have hq' := apply_prox_const_mul_eq_coe hf hlsc hp hγ (x + h)
  -- `p` is a candidate at `x + h`, and `q` one at `x`
  have hU := toReal_moreauEnvelope_le hf hlsc hp hγ hp' (x + h)
  have hL := toReal_moreauEnvelope_le hf hlsc hp hγ hq' x
  have ex := toReal_moreauEnvelope hf hlsc hp hγ x
  have exh := toReal_moreauEnvelope hf hlsc hp hγ (x + h)
  set A := (moreauEnvelope γ f (x + h)).toReal - (moreauEnvelope γ f x).toReal
  have h2γ : 0 < 2 * γ := by positivity
  have hU' : A * (2 * γ) ≤ 2 * ⟪x - p, h⟫_ℝ + ‖h‖ ^ 2 := by
    have : A ≤ (‖p - (x + h)‖ ^ 2 - ‖p - x‖ ^ 2) / (2 * γ) := by
      rw [sub_div]
      simp only [A]
      linarith
    rw [le_div_iff₀ h2γ] at this
    have e : ‖p - (x + h)‖ ^ 2 = ‖p - x‖ ^ 2 - 2 * ⟪p - x, h⟫_ℝ + ‖h‖ ^ 2 := by
      rw [show p - (x + h) = (p - x) - h by abel, norm_sub_sq_real]
    have e2 : ⟪p - x, h⟫_ℝ = -⟪x - p, h⟫_ℝ := by rw [← neg_sub, inner_neg_left]
    linarith
  have hL' : -2 * ⟪q - x, h⟫_ℝ + ‖h‖ ^ 2 ≤ A * (2 * γ) := by
    have : (‖q - (x + h)‖ ^ 2 - ‖q - x‖ ^ 2) / (2 * γ) ≤ A := by
      rw [sub_div]
      simp only [A]
      linarith
    rw [div_le_iff₀ h2γ] at this
    have e : ‖q - (x + h)‖ ^ 2 = ‖q - x‖ ^ 2 - 2 * ⟪q - x, h⟫_ℝ + ‖h‖ ^ 2 := by
      rw [show q - (x + h) = (q - x) - h by abel, norm_sub_sq_real]
    linarith
  -- `⟪q - p, h⟫ ≤ ‖h‖²` by nonexpansiveness
  have hqp : ⟪q - x, h⟫_ℝ - ⟪p - x, h⟫_ℝ ≤ ‖h‖ ^ 2 := by
    rw [← inner_sub_left, show q - x - (p - x) = q - p by abel]
    have h1 := real_inner_le_norm (q - p) h
    have h2 : ‖q - p‖ ≤ ‖h‖ := by simpa using hne (x + h) x
    nlinarith [norm_nonneg h]
  have e2 : ⟪p - x, h⟫_ℝ = -⟪x - p, h⟫_ℝ := by rw [← neg_sub, inner_neg_left]
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, Real.norm_eq_abs, abs_le]
  have hB : γ⁻¹ * ⟪x - p, h⟫_ℝ * (2 * γ) = 2 * ⟪x - p, h⟫_ℝ := by
    field_simp
  have hbound : ‖h‖ ^ 2 / (2 * γ) ≤ c * ‖h‖ := by
    rw [div_le_iff₀ h2γ]
    nlinarith [norm_nonneg h]
  constructor
  · have : -(‖h‖ ^ 2) ≤ (A - γ⁻¹ * ⟪x - p, h⟫_ℝ) * (2 * γ) := by
      rw [sub_mul, hB]
      linarith
    have := (div_le_iff₀ h2γ).2 (by linarith : -(‖h‖ ^ 2) ≤ (A - γ⁻¹ * ⟪x - p, h⟫_ℝ) * (2 * γ))
    rw [neg_div] at this
    simp only [A] at this ⊢
    linarith
  · have : (A - γ⁻¹ * ⟪x - p, h⟫_ℝ) * (2 * γ) ≤ ‖h‖ ^ 2 := by
      rw [sub_mul, hB]
      linarith
    have := (le_div_iff₀ h2γ).2 this
    simp only [A] at this ⊢
    linarith

/-- The gradient of the Moreau envelope is `γ⁻¹`-Lipschitz [BC, Chapter 12]. -/
theorem ConvexFun.norm_gradient_moreauEnvelope_sub_le (x y : H) :
    ‖γ⁻¹ • (x - prox (fun y ↦ (γ : EReal) * f y) x) -
        γ⁻¹ • (y - prox (fun y ↦ (γ : EReal) * f y) y)‖ ≤ γ⁻¹ * ‖x - y‖ := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
  exact mul_le_mul_of_nonneg_left ((hf.const_mul hγ.le).norm_sub_prox_sub_sub_prox_le
    (lowerSemicontinuous_const_mul hlsc hγ.le) (hp.const_mul hγ) x y) (inv_nonneg.2 hγ.le)

end Envelope

end ConvexAnalysis
