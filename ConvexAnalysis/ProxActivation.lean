/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.FiniteSum
public import ConvexAnalysis.Prox
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Activation functions as proximity operators

Combettes and Pesquet observed that most activation functions of neural networks are proximity
operators of proper lower semicontinuous convex functions [CombettesPesquet2020a]. On the real line
these are exactly the increasing nonexpansive functions [BC, Proposition 24.31][BC], and the
activation functions that vanish at `0` are the proximity operators of such functions with a
minimum at `0` [CombettesPesquet2020a, Proposition 2.3][CombettesPesquet2020a]. This file proves
this characterization, the examples of [CombettesPesquet2020a, Section 2][CombettesPesquet2020a]
(ReLU, parametric ReLU, saturation, soft thresholding, the hyperbolic tangent, the shifted sigmoid,
the arctangent and the inverse hyperbolic sine), and the separable activation operators on
`EuclideanSpace ℝ ι`.

## Main definitions

* `ConvexAnalysis.proxPotential h R`: for maps `h : H → ℝ` and `R : H → H`, the supremum of the
  affine functions `y ↦ ⟪x, R x⟫ - h x - ‖R x‖² / 2 + ⟪y - R x, x - R x⟫`. If `R` is the gradient
  of `h` and `‖·‖² / 2 - h` is convex, its proximity operator is `R`.
* `ConvexAnalysis.IsProxActivation R`: `R = prox f` for a proper lower semicontinuous convex `f`
  with a minimum at `0`, the class `A(H)` of activation operators of
  [CombettesPesquet2020a, Definition 2.20][CombettesPesquet2020a].

## Main statements

* `ConvexAnalysis.prox_proxPotential`: if `h x + ⟪R x, z - x⟫ ≤ h z ≤ h x + ⟪R x, z - x⟫ +
  ‖z - x‖² / 2` for all `x` and `z`, then `prox (proxPotential h R) = R`, and `proxPotential h R`
  is proper, lower semicontinuous and convex: a gradient `R` of a convex `h` with convex
  `‖·‖² / 2 - h` is a proximity operator, the implication (vi) ⇒ (ix) of
  [BC, Theorem 18.15][BC] for `β = 1`, without differentiability or continuity assumptions.
* `ConvexAnalysis.exists_prox_eq_iff_real`: **[BC, Proposition 24.31][BC]**, `φ : ℝ → ℝ` is the
  proximity operator of a proper lower semicontinuous convex function iff `φ` is monotone and
  `1`-Lipschitz.
* `ConvexAnalysis.isProxActivation_iff_real`:
  **[CombettesPesquet2020a, Proposition 2.3][CombettesPesquet2020a]**, `φ : ℝ → ℝ` is in `A(ℝ)`
  iff `φ` is monotone, `1`-Lipschitz and `φ 0 = 0`; equivalently iff `φ` and `id - φ` are monotone
  and `φ 0 = 0` (`ConvexAnalysis.isProxActivation_iff_monotone_real`).
* Properties of `A(H)` [CombettesPesquet2020a, Propositions 2.21 and 2.22][CombettesPesquet2020a]:
  `R 0 = 0`, `R` is firmly nonexpansive, `‖R x‖ ≤ ‖x‖`, and `id - R ∈ A(H)`
  (`ConvexAnalysis.IsProxActivation.id_sub`, by Moreau's decomposition).
* Closure of `A(ℝ)` [CombettesPesquet2020a, Proposition 2.18][CombettesPesquet2020a]: under
  `φ ↦ a φ (b ·)` with `a b ≤ 1`, convex combinations, composition, `φ ↦ id - φ` and
  `(φ₁, φ₂) ↦ (φ₁ - φ₂ + id) / 2`.
* Examples [CombettesPesquet2020a, Section 2.1][CombettesPesquet2020a], [BC, Example 24.34][BC]:
  `ConvexAnalysis.prox_convexIndicator_Ici_zero` (ReLU is the projection onto `[0, ∞)`),
  `ConvexAnalysis.prox_convexIndicator_Icc` (saturation is the projection onto `[a, b]`),
  `ConvexAnalysis.prox_parametricReLU_potential` (parametric ReLU `max x (a x)`, `0 < a ≤ 1`),
  `ConvexAnalysis.prox_const_mul_abs` (soft thresholding is the proximity operator of `γ |·|`);
  `ConvexAnalysis.isProxActivation_tanh`, `ConvexAnalysis.isProxActivation_sigmoid_sub_half`,
  `ConvexAnalysis.isProxActivation_arctan`, `ConvexAnalysis.isProxActivation_arsinh`.
* `ConvexAnalysis.IsProxActivation.euclideanSpace`: **separable activation operators**
  [CombettesPesquet2020a, Proposition 2.24][CombettesPesquet2020a], applying activation functions
  `φ i` coordinatewise on `EuclideanSpace ℝ ι` gives an activation operator, the proximity
  operator of `x ↦ ∑ i, f i (x i)` (`ConvexAnalysis.prox_sum_apply_euclideanSpace`).

## Implementation notes

[BC] proves Proposition 24.31 through [BC, Corollary 23.9][BC] (firmly nonexpansive maps are
resolvents) and [BC, Corollary 22.23][BC] (maximally monotone operators on `ℝ` are
subdifferentials, by Rockafellar's theorem on cyclically monotone operators). The proof here
constructs the function: for an
increasing `φ` with increasing `id - φ`, the integral `h x = ∫₀ˣ φ` is convex with derivative `φ`
and `x² / 2 - h x` is convex, and `ConvexAnalysis.proxPotential h φ` has the proximity operator
`φ`. The construction works in every inner product space (`ConvexAnalysis.prox_proxPotential`),
where it is the implication (vi) ⇒ (ix) of [BC, Theorem 18.15][BC] for `β = 1` (`∇h = prox_g`
with `g = h* - ‖·‖² / 2`), and it needs neither completeness nor the convex conjugate:
`proxPotential h R` is a supremum of affine functions, it agrees with `h* - ‖·‖² / 2` at the
points `R x`, and `x - R x` is a subgradient at `R x` because of the inequality
`h x' ≥ h x + ⟪R x, x' - x⟫ + ‖R x' - R x‖² / 2`.

The explicit potentials of [CombettesPesquet2020a, Examples 2.11–2.13][CombettesPesquet2020a] for
the arctangent, `tanh` and the sigmoid involve `log cos` and entropies near the boundary of their
domains; the examples here prove that these activation functions (and `arsinh`,
[CombettesPesquet2020a, Example 2.16][CombettesPesquet2020a]) are increasing and `1`-Lipschitz
with value `0` at `0`, which by the characterization makes them proximity operators of functions
with a minimum at `0`. The bent identity, the inverse square root units, the Elliot and the
logarithmic activation [CombettesPesquet2020a, Examples 2.8–2.10, 2.15, 2.17][CombettesPesquet2020a]
are not formalized; each needs only monotonicity and the bound `0 ≤ φ' ≤ 1`
(`ConvexAnalysis.isProxActivation_of_hasDerivAt`). The softmax operator
[CombettesPesquet2020a, Example 2.23][CombettesPesquet2020a] is not covered: it is the proximity
operator of an entropy on the simplex, and the proof needs the conjugate of the entropy
(log-sum-exp) and the bound `log ∑ sₖ exp dₖ ≤ ∑ sₖ dₖ + ‖d‖² / 2` for probability weights `s` (a
Hoeffding-type inequality). The operator `L* ∘ R ∘ L` and convex combinations in `A(H)`
[CombettesPesquet2020a, Proposition 2.22 (i), (ii)][CombettesPesquet2020a] need the proximal
average and are not covered either, nor is [CombettesPesquet2020a, Proposition 2.18 (vi)]
[CombettesPesquet2020a].

Mathlib has no proximity operators, no activation functions besides `Real.sigmoid`, and no open
pull request on them (searched on 2026-12-02 for "proximal", "prox", "activation", "relu",
"averaged").

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 12, 14, 18 and 24.
* [P. L. Combettes, J.-C. Pesquet, *Deep neural network structures solving variational
  inequalities*][CombettesPesquet2020a], Set-Valued Var. Anal. 28 (2020), Section 2.
* [P. L. Combettes, V. R. Wajs, *Signal recovery by proximal forward-backward
  splitting*][CombettesWajs2005], Multiscale Model. Simul. 4 (2005).

## Tags

activation function, proximity operator, proximal operator, neural network, ReLU, sigmoid, tanh,
soft thresholding, separable activation
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

section Potential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {h : H → ℝ} {R : H → H}

/-- The function whose proximity operator is `R`, built from a potential `h` of `R`: the supremum
of the affine functions `y ↦ ⟪x, R x⟫ - h x - ‖R x‖² / 2 + ⟪y - R x, x - R x⟫`. If `R` is the
gradient of `h` and `‖·‖² / 2 - h` is convex, its value at `R x` is
`⟪x, R x⟫ - h x - ‖R x‖² / 2` (`ConvexAnalysis.proxPotential_apply`), the value of
`h* - ‖·‖² / 2` there (the function of [BC, Theorem 18.15 (ix)][BC] for `β = 1`). -/
noncomputable def proxPotential (h : H → ℝ) (R : H → H) (y : H) : EReal :=
  ⨆ x, ((⟪x, R x⟫_ℝ - h x - ‖R x‖ ^ 2 / 2 + ⟪y - R x, x - R x⟫_ℝ : ℝ) : EReal)

/-- `ConvexAnalysis.proxPotential h R` is convex, as a supremum of affine functions. -/
theorem convexFun_proxPotential (h : H → ℝ) (R : H → H) : ConvexFun (proxPotential h R) := by
  refine ConvexFun.iSup fun x ↦ ?_
  have e : (fun y ↦ ((⟪x, R x⟫_ℝ - h x - ‖R x‖ ^ 2 / 2 + ⟪y - R x, x - R x⟫_ℝ : ℝ) : EReal)) =
      fun y ↦ ((⟪x - R x, y⟫_ℝ : ℝ) : EReal) -
        ((⟪R x, x - R x⟫_ℝ - (⟪x, R x⟫_ℝ - h x - ‖R x‖ ^ 2 / 2) : ℝ) : EReal) := by
    funext y
    rw [← EReal.coe_sub, inner_sub_left, real_inner_comm (x - R x) y]
    congr 1
    ring
  rw [e]
  exact convexFun_inner_sub _ _

/-- `ConvexAnalysis.proxPotential h R` is lower semicontinuous, as a supremum of continuous
functions. -/
theorem lowerSemicontinuous_proxPotential (h : H → ℝ) (R : H → H) :
    LowerSemicontinuous (proxPotential h R) :=
  lowerSemicontinuous_iSup fun _ ↦
    (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous

/-- The inequality behind `ConvexAnalysis.prox_proxPotential`: if `R` is a gradient of `h` and
`‖·‖² / 2 - h` is convex, then `h x' ≥ h x + ⟪R x, x' - x⟫ + ‖R x' - R x‖² / 2`, the inequality
behind the Baillon–Haddad theorem [BC, Theorem 18.15][BC]. -/
theorem add_inner_add_norm_sub_sq_le (hl : ∀ x z, h x + ⟪R x, z - x⟫_ℝ ≤ h z)
    (hu : ∀ x z, h z ≤ h x + ⟪R x, z - x⟫_ℝ + ‖z - x‖ ^ 2 / 2) (x x' : H) :
    h x + ⟪R x, x' - x⟫_ℝ + ‖R x' - R x‖ ^ 2 / 2 ≤ h x' := by
  have h1 := hl x (x' - (R x' - R x))
  have h2 := hu x' (x' - (R x' - R x))
  rw [show x' - (R x' - R x) - x' = -(R x' - R x) by abel, norm_neg, inner_neg_right] at h2
  rw [show x' - (R x' - R x) - x = (x' - x) - (R x' - R x) by abel, inner_sub_right] at h1
  have : ⟪R x', R x' - R x⟫_ℝ - ⟪R x, R x' - R x⟫_ℝ = ‖R x' - R x‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- The affine functions of `ConvexAnalysis.proxPotential` at `x'` lie below its value at `R x`. -/
private theorem affine_le (hl : ∀ x z, h x + ⟪R x, z - x⟫_ℝ ≤ h z)
    (hu : ∀ x z, h z ≤ h x + ⟪R x, z - x⟫_ℝ + ‖z - x‖ ^ 2 / 2) (x x' : H) :
    ⟪x', R x'⟫_ℝ - h x' - ‖R x'‖ ^ 2 / 2 + ⟪R x - R x', x' - R x'⟫_ℝ ≤
      ⟪x, R x⟫_ℝ - h x - ‖R x‖ ^ 2 / 2 := by
  have key := add_inner_add_norm_sub_sq_le hl hu x x'
  rw [norm_sub_sq_real, inner_sub_right] at key
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith [real_inner_comm x' (R x'), real_inner_comm (R x) (R x'), real_inner_comm x (R x),
    real_inner_comm x' (R x)]

/-- The value of `ConvexAnalysis.proxPotential h R` at `R x`. -/
theorem proxPotential_apply (hl : ∀ x z, h x + ⟪R x, z - x⟫_ℝ ≤ h z)
    (hu : ∀ x z, h z ≤ h x + ⟪R x, z - x⟫_ℝ + ‖z - x‖ ^ 2 / 2) (x : H) :
    proxPotential h R (R x) = ((⟪x, R x⟫_ℝ - h x - ‖R x‖ ^ 2 / 2 : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun x' ↦ EReal.coe_le_coe_iff.2 (affine_le hl hu x x')) ?_
  refine le_iSup_of_le x (le_of_eq ?_)
  rw [sub_self, inner_zero_left, add_zero]

/-- If `R` is a gradient of `h` and `‖·‖² / 2 - h` is convex, then `x - R x` is a subgradient of
`ConvexAnalysis.proxPotential h R` at `R x`. -/
theorem hasSubgradientAt_proxPotential (hl : ∀ x z, h x + ⟪R x, z - x⟫_ℝ ≤ h z)
    (hu : ∀ x z, h z ≤ h x + ⟪R x, z - x⟫_ℝ + ‖z - x‖ ^ 2 / 2) (x : H) :
    HasSubgradientAt (proxPotential h R) (x - R x) (R x) := by
  rw [hasSubgradientAt_iff_of_eq_coe (proxPotential_apply hl hu x)]
  exact fun y ↦ le_iSup_of_le x le_rfl

/-- **Gradients as proximity operators**: if `h x + ⟪R x, z - x⟫ ≤ h z ≤ h x + ⟪R x, z - x⟫ +
‖z - x‖² / 2` for all `x` and `z` (so `R` is the gradient of the convex function `h`, and
`‖·‖² / 2 - h` is convex), then `R` is the proximity operator of the proper lower semicontinuous
convex function `ConvexAnalysis.proxPotential h R`: the implication (vi) ⇒ (ix) of
[BC, Theorem 18.15][BC] for `β = 1` (`∇h = prox_g`, `g = h* - ‖·‖² / 2`), here without
differentiability, continuity or completeness. -/
theorem prox_proxPotential (hl : ∀ x z, h x + ⟪R x, z - x⟫_ℝ ≤ h z)
    (hu : ∀ x z, h z ≤ h x + ⟪R x, z - x⟫_ℝ + ‖z - x‖ ^ 2 / 2) :
    prox (proxPotential h R) = R :=
  funext fun x ↦ (hasSubgradientAt_proxPotential hl hu x).prox_eq

/-- `ConvexAnalysis.proxPotential h R` is proper when `R` is a gradient of `h` and
`‖·‖² / 2 - h` is convex. -/
theorem isProper_proxPotential (hl : ∀ x z, h x + ⟪R x, z - x⟫_ℝ ≤ h z)
    (hu : ∀ x z, h z ≤ h x + ⟪R x, z - x⟫_ℝ + ‖z - x‖ ^ 2 / 2) : IsProper (proxPotential h R) :=
  (hasSubgradientAt_proxPotential hl hu 0).isProper

end Potential

section Real

/-- A differentiable function with a monotone derivative lies above its tangents. -/
private theorem add_mul_sub_le_of_hasDerivAt {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Monotone g') (x z : ℝ) : g x + g' x * (z - x) ≤ g z := by
  have hd : Differentiable ℝ g := fun x ↦ (hg x).differentiableAt
  have hc : Continuous g := hd.continuous
  rcases le_total x z with hxz | hzx
  · have := (convex_Ici x).mul_sub_le_image_sub_of_le_deriv hc.continuousOn hd.differentiableOn
      (C := g' x) (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hg t).deriv]
        exact hg' (le_of_lt ht)) x self_mem_Ici z hxz hxz
    linarith
  · have := (convex_Iic x).image_sub_le_mul_sub_of_deriv_le hc.continuousOn hd.differentiableOn
      (C := g' x) (fun t ht ↦ by
        rw [interior_Iic] at ht
        rw [(hg t).deriv]
        exact hg' (le_of_lt ht)) z hzx x self_mem_Iic hzx
    linarith

/-- The inner product on `ℝ` is the product. -/
private theorem real_inner_eq_mul' (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- For a monotone `φ : ℝ → ℝ`, `1`-Lipschitz continuity is monotonicity of `id - φ`. -/
theorem lipschitzWith_one_iff_monotone_sub {φ : ℝ → ℝ} (hφ : Monotone φ) :
    LipschitzWith 1 φ ↔ Monotone fun x ↦ x - φ x := by
  constructor
  · intro hL x y hxy
    have h := hL.dist_le_mul y x
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hφ hxy)),
      abs_of_nonneg (sub_nonneg.2 hxy)] at h
    simp only
    linarith
  · intro hψ
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · have := hψ hxy
      have := hφ hxy
      simp only at *
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have := hψ hxy
      have := hφ hxy
      simp only at *
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- **An increasing `φ : ℝ → ℝ` with increasing `id - φ` is a proximity operator**: with
`h x = ∫₀ˣ φ`, the function `ConvexAnalysis.proxPotential h φ` is proper, lower semicontinuous and
convex, `x - φ x` is a subgradient of it at `φ x`, and its proximity operator is `φ`
[BC, Proposition 24.31][BC]. -/
theorem exists_prox_eq_of_monotone {φ : ℝ → ℝ} (hφ : Monotone φ) (hψ : Monotone fun x ↦ x - φ x) :
    ∃ f : ℝ → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧
      (∀ x, HasSubgradientAt f (x - φ x) (φ x)) ∧ prox f = φ := by
  have hcont : Continuous φ := ((lipschitzWith_one_iff_monotone_sub hφ).2 hψ).continuous
  set h : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, φ t
  have hd : ∀ x, HasDerivAt h (φ x) x := fun x ↦ (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hl : ∀ x z, h x + ⟪φ x, z - x⟫_ℝ ≤ h z := fun x z ↦ by
    rw [real_inner_eq_mul']
    exact add_mul_sub_le_of_hasDerivAt hd hφ x z
  have hu : ∀ x z, h z ≤ h x + ⟪φ x, z - x⟫_ℝ + ‖z - x‖ ^ 2 / 2 := fun x z ↦ by
    have hd' : ∀ t, HasDerivAt (fun t ↦ t * t / 2 - h t) (t - φ t) t := fun t ↦ by
      exact ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2).sub (hd t)).congr_deriv
        (by ring)
    have := add_mul_sub_le_of_hasDerivAt hd' hψ x z
    rw [real_inner_eq_mul', Real.norm_eq_abs, sq_abs]
    nlinarith
  exact ⟨proxPotential h φ, convexFun_proxPotential h φ, lowerSemicontinuous_proxPotential h φ,
    isProper_proxPotential hl hu, hasSubgradientAt_proxPotential hl hu, prox_proxPotential hl hu⟩

/-- On `ℝ` the inequality of a firmly nonexpansive map makes it monotone. -/
private theorem IsFirmlyNonexpansive.monotone_real {φ : ℝ → ℝ} (hφ : IsFirmlyNonexpansive φ) :
    Monotone φ := by
  intro x y hxy
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have h := hφ y x
  rw [real_inner_eq_mul', Real.norm_eq_abs, sq_abs] at h
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hlt.le) (sub_nonneg.2 hxy)]

/-- **Proximity operators on `ℝ`** [BC, Proposition 24.31][BC]: `φ : ℝ → ℝ` is the proximity
operator of a proper lower semicontinuous convex function iff it is monotone and `1`-Lipschitz. -/
theorem exists_prox_eq_iff_real {φ : ℝ → ℝ} :
    (∃ f : ℝ → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧ prox f = φ) ↔
      Monotone φ ∧ LipschitzWith 1 φ := by
  constructor
  · rintro ⟨f, hf, hlsc, hp, rfl⟩
    have hF := hf.isFirmlyNonexpansive_prox hlsc hp
    exact ⟨hF.monotone_real, hF.lipschitzWith⟩
  · rintro ⟨hφ, hL⟩
    obtain ⟨f, hf, hlsc, hp, -, hprox⟩ :=
      exists_prox_eq_of_monotone hφ ((lipschitzWith_one_iff_monotone_sub hφ).1 hL)
    exact ⟨f, hf, hlsc, hp, hprox⟩

end Real

section Activation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : H → H}

/-- An **activation operator** in the sense of
[CombettesPesquet2020a, Definition 2.20][CombettesPesquet2020a]: `R = prox f` for a proper lower
semicontinuous convex `f` with a minimum at `0`. This is the class `A(H)` of
[CombettesPesquet2020a]; on `ℝ` it is the class of increasing `1`-Lipschitz functions vanishing
at `0` (`ConvexAnalysis.isProxActivation_iff_real`). -/
def IsProxActivation (R : H → H) : Prop :=
  ∃ f : H → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧ IsMinOn f univ 0 ∧
    prox f = R

variable [CompleteSpace H]

/-- An activation operator vanishes at `0` [CombettesPesquet2020a, Proposition 2.21 (i)]
[CombettesPesquet2020a], since the fixed points of `prox f` are the minimizers of `f`
[BC, Proposition 12.29][BC]. -/
theorem IsProxActivation.map_zero (hR : IsProxActivation R) : R 0 = 0 := by
  obtain ⟨f, hf, hlsc, hp, hmin, rfl⟩ := hR
  exact (hf.prox_eq_self_iff hlsc hp).2 hmin

/-- `R = prox f` is an activation operator iff `R 0 = 0`: by [BC, Proposition 12.29][BC], `0`
minimizes `f` iff it is a fixed point of `prox f`. -/
theorem isProxActivation_iff_exists_prox_eq :
    IsProxActivation R ↔ R 0 = 0 ∧
      ∃ f : H → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧ prox f = R := by
  constructor
  · intro hR
    refine ⟨hR.map_zero, ?_⟩
    obtain ⟨f, hf, hlsc, hp, -, hprox⟩ := hR
    exact ⟨f, hf, hlsc, hp, hprox⟩
  · rintro ⟨h0, f, hf, hlsc, hp, rfl⟩
    exact ⟨f, hf, hlsc, hp, (hf.prox_eq_self_iff hlsc hp).1 h0, rfl⟩

/-- An activation operator is firmly nonexpansive
[CombettesPesquet2020a, Proposition 2.21 (ii)][CombettesPesquet2020a]. -/
theorem IsProxActivation.isFirmlyNonexpansive (hR : IsProxActivation R) :
    IsFirmlyNonexpansive R := by
  obtain ⟨f, hf, hlsc, hp, -, rfl⟩ := hR
  exact hf.isFirmlyNonexpansive_prox hlsc hp

/-- An activation operator does not increase norms
[CombettesPesquet2020a, Proposition 2.21 (iii)][CombettesPesquet2020a]. -/
theorem IsProxActivation.norm_le (hR : IsProxActivation R) (x : H) : ‖R x‖ ≤ ‖x‖ := by
  have h := hR.isFirmlyNonexpansive.lipschitzWith.dist_le_mul x 0
  rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hR.map_zero, sub_zero, sub_zero] at h

/-- With `R`, also `id - R` is an activation operator
[CombettesPesquet2020a, Proposition 2.22 (iii)][CombettesPesquet2020a]: by Moreau's decomposition
[BC, Theorem 14.3][BC], `id - prox f = prox f*`. -/
theorem IsProxActivation.id_sub (hR : IsProxActivation R) : IsProxActivation fun x ↦ x - R x := by
  have h0 := hR.map_zero
  obtain ⟨f, hf, hlsc, hp, -, rfl⟩ := hR
  have e : prox (fenchelConjugate f) = fun x ↦ x - prox f x := by
    funext x
    rw [eq_sub_iff_add_eq, add_comm]
    exact hf.prox_add_prox_fenchelConjugate hlsc hp x
  rw [isProxActivation_iff_exists_prox_eq, ← e]
  refine ⟨by simp [h0], fenchelConjugate f, convexFun_fenchelConjugate f,
    lowerSemicontinuous_fenchelConjugate f, hp.isProper_fenchelConjugate hf hlsc, rfl⟩

end Activation

section ActivationReal

variable {φ φ₁ φ₂ : ℝ → ℝ}

/-- **Activation functions on `ℝ`** [CombettesPesquet2020a, Proposition 2.3][CombettesPesquet2020a]:
`φ : ℝ → ℝ` is the proximity operator of a proper lower semicontinuous convex function with a
minimum at `0` iff `φ` is increasing, `1`-Lipschitz and `φ 0 = 0` (the class `A(ℝ)` of
[CombettesPesquet2020a, Definition 2.2][CombettesPesquet2020a]). -/
theorem isProxActivation_iff_real :
    IsProxActivation φ ↔ Monotone φ ∧ LipschitzWith 1 φ ∧ φ 0 = 0 := by
  rw [isProxActivation_iff_exists_prox_eq, exists_prox_eq_iff_real]
  tauto

/-- `φ : ℝ → ℝ` is an activation function iff `φ` and `id - φ` are increasing and `φ 0 = 0`. -/
theorem isProxActivation_iff_monotone_real :
    IsProxActivation φ ↔ Monotone φ ∧ (Monotone fun x ↦ x - φ x) ∧ φ 0 = 0 := by
  rw [isProxActivation_iff_real]
  constructor
  · rintro ⟨hφ, hL, h0⟩
    exact ⟨hφ, (lipschitzWith_one_iff_monotone_sub hφ).1 hL, h0⟩
  · rintro ⟨hφ, hψ, h0⟩
    exact ⟨hφ, (lipschitzWith_one_iff_monotone_sub hφ).2 hψ, h0⟩

/-- A differentiable `φ : ℝ → ℝ` with `0 ≤ φ' ≤ 1` and `φ 0 = 0` is an activation function. -/
theorem isProxActivation_of_hasDerivAt {φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (h0 : ∀ x, 0 ≤ φ' x) (h1 : ∀ x, φ' x ≤ 1) (hz : φ 0 = 0) : IsProxActivation φ := by
  refine isProxActivation_iff_monotone_real.2 ⟨?_, ?_, hz⟩
  · exact monotone_of_deriv_nonneg (fun x ↦ (hφ x).differentiableAt) fun x ↦ by
      rw [(hφ x).deriv]
      exact h0 x
  · have hd : ∀ x, HasDerivAt (fun x ↦ x - φ x) (1 - φ' x) x := fun x ↦
      (hasDerivAt_id x).sub (hφ x)
    exact monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt) fun x ↦ by
      rw [(hd x).deriv]
      linarith [h1 x]

/-- `A(ℝ)` is closed under `φ ↦ a φ (b ·)` for `a, b > 0` with `a b ≤ 1`
[CombettesPesquet2020a, Proposition 2.18 (i)][CombettesPesquet2020a]. -/
theorem IsProxActivation.const_mul_comp_mul_real (hφ : IsProxActivation φ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a * b ≤ 1) : IsProxActivation fun x ↦ a * φ (b * x) := by
  obtain ⟨hm, hψ, h0⟩ := isProxActivation_iff_monotone_real.1 hφ
  refine isProxActivation_iff_monotone_real.2 ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_, by simp [h0]⟩
  · exact mul_le_mul_of_nonneg_left (hm (mul_le_mul_of_nonneg_left hxy hb.le)) ha.le
  · have h1 := hψ (mul_le_mul_of_nonneg_left hxy hb.le)
    have h2 := hm (mul_le_mul_of_nonneg_left hxy hb.le)
    simp only at h1 ⊢
    -- `a (φ (b y) - φ (b x)) ≤ a b (y - x) ≤ y - x`
    nlinarith [mul_le_mul_of_nonneg_left h1 ha.le,
      mul_le_mul_of_nonneg_right hab (sub_nonneg.2 hxy)]

/-- A convex combination of activation functions is an activation function
[CombettesPesquet2020a, Proposition 2.18 (ii)][CombettesPesquet2020a]. -/
theorem isProxActivation_sum_real {ι : Type*} (s : Finset ι) {ω : ι → ℝ} {φ : ι → ℝ → ℝ}
    (hω : ∀ i ∈ s, 0 ≤ ω i) (hω1 : ∑ i ∈ s, ω i = 1) (hφ : ∀ i ∈ s, IsProxActivation (φ i)) :
    IsProxActivation fun x ↦ ∑ i ∈ s, ω i * φ i x := by
  have h := fun i hi ↦ isProxActivation_iff_monotone_real.1 (hφ i hi)
  refine isProxActivation_iff_monotone_real.2 ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_, ?_⟩
  · exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ((h i hi).1 hxy) (hω i hi)
  · have e : ∀ z, z - ∑ i ∈ s, ω i * φ i z = ∑ i ∈ s, ω i * (z - φ i z) := fun z ↦ by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hω1, one_mul]
    simp only [e]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ((h i hi).2.1 hxy) (hω i hi)
  · show ∑ i ∈ s, ω i * φ i 0 = 0
    exact Finset.sum_eq_zero fun i hi ↦ by rw [(h i hi).2.2, mul_zero]

/-- The composition of activation functions is an activation function
[CombettesPesquet2020a, Proposition 2.18 (iii)][CombettesPesquet2020a]. -/
theorem IsProxActivation.comp_real (h₁ : IsProxActivation φ₁) (h₂ : IsProxActivation φ₂) :
    IsProxActivation (φ₁ ∘ φ₂) := by
  obtain ⟨m₁, L₁, z₁⟩ := isProxActivation_iff_real.1 h₁
  obtain ⟨m₂, L₂, z₂⟩ := isProxActivation_iff_real.1 h₂
  refine isProxActivation_iff_real.2 ⟨m₁.comp m₂, by simpa using L₁.comp L₂, by simp [z₁, z₂]⟩

/-- With `φ`, also `id - φ` is an activation function
[CombettesPesquet2020a, Proposition 2.18 (iv)][CombettesPesquet2020a]. -/
theorem IsProxActivation.id_sub_real (hφ : IsProxActivation φ) :
    IsProxActivation fun x ↦ x - φ x :=
  hφ.id_sub

/-- `(φ₁ - φ₂ + id) / 2` is an activation function
[CombettesPesquet2020a, Proposition 2.18 (v)][CombettesPesquet2020a]. -/
theorem IsProxActivation.sub_add_id_div_two_real (h₁ : IsProxActivation φ₁)
    (h₂ : IsProxActivation φ₂) : IsProxActivation fun x ↦ (φ₁ x - φ₂ x + x) / 2 := by
  obtain ⟨m₁, ψ₁, z₁⟩ := isProxActivation_iff_monotone_real.1 h₁
  obtain ⟨m₂, ψ₂, z₂⟩ := isProxActivation_iff_monotone_real.1 h₂
  refine isProxActivation_iff_monotone_real.2 ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_, by simp [z₁, z₂]⟩
  · have := m₁ hxy
    have := ψ₂ hxy
    simp only at *
    linarith
  · have := ψ₁ hxy
    have := m₂ hxy
    simp only at *
    linarith

/-- **ReLU** is the projection onto `[0, ∞)`, the proximity operator of its indicator function
[CombettesPesquet2020a, Example 2.6][CombettesPesquet2020a], [BC, Example 24.34 (i)][BC]. -/
theorem prox_convexIndicator_Ici_zero (x : ℝ) :
    prox (convexIndicator (Ici (0 : ℝ))) x = max x 0 := by
  refine prox_convexIndicator_eq_of_inner_le (mem_Ici.2 (le_max_right x 0)) fun y hy ↦ ?_
  rw [real_inner_eq_mul']
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
    simp
  · rw [max_eq_right hx]
    nlinarith [mem_Ici.1 hy]

/-- **Saturation** (the saturated linear activation, or clipping to `[a, b]`) is the projection onto
`[a, b]` [CombettesPesquet2020a, Example 2.5][CombettesPesquet2020a],
[BC, Example 24.34 (i)][BC]. -/
theorem prox_convexIndicator_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    prox (convexIndicator (Icc a b)) x = max a (min x b) := by
  refine prox_convexIndicator_eq_of_inner_le
    (mem_Icc.2 ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩) fun y hy ↦ ?_
  rw [real_inner_eq_mul']
  obtain ⟨hya, hyb⟩ := mem_Icc.1 hy
  rcases le_total x a with hxa | hax
  · rw [min_eq_left (hxa.trans hab), max_eq_left hxa]
    nlinarith
  rcases le_total x b with hxb | hbx
  · rw [min_eq_left hxb, max_eq_right hax]
    simp
  · rw [min_eq_right hbx, max_eq_right hab]
    nlinarith

/-- **Parametric ReLU** [CombettesPesquet2020a, Example 2.7][CombettesPesquet2020a]: for
`0 < a ≤ 1`, `x ↦ max x (a x)` (`x` for `x > 0`, `a x` for `x ≤ 0`) is the proximity operator of
`ξ ↦ (1 / a - 1) min ξ 0 ² / 2`. -/
theorem prox_parametricReLU_potential {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (x : ℝ) :
    prox (fun ξ ↦ (((a⁻¹ - 1) * min ξ 0 ^ 2 / 2 : ℝ) : EReal)) x = max x (a * x) := by
  refine HasSubgradientAt.prox_eq ?_
  rw [hasSubgradientAt_coe_iff]
  intro y
  have hk : 0 ≤ a⁻¹ - 1 := by rw [sub_nonneg]; exact one_le_inv_iff₀.2 ⟨ha, ha1⟩
  have hka : (a⁻¹ - 1) * a = 1 - a := by field_simp
  rw [real_inner_eq_mul']
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left (by nlinarith), min_eq_right hx, sub_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      zero_add]
    positivity
  · have hax : a * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hx
    have e : x - a * x = (a⁻¹ - 1) * (a * x) := by rw [← mul_assoc, hka]; ring
    rw [max_eq_right (by nlinarith), min_eq_left hax, e]
    rcases le_total y 0 with hy | hy
    · rw [min_eq_left hy]
      nlinarith [mul_nonneg hk (sq_nonneg (y - a * x))]
    · rw [min_eq_right hy]
      nlinarith [mul_nonneg hk (mul_nonneg hy (neg_nonneg.2 hax)),
        mul_nonneg hk (sq_nonneg (a * x))]

/-- **Soft thresholding** is the proximity operator of `γ |·|`, `γ ≥ 0`
[BC, Example 24.34 (iii)][BC]: `x ↦ x - max (-γ) (min x γ)`, which is `x - γ` for `x > γ`, `0` on
`[-γ, γ]` and `x + γ` for `x < -γ` [CombettesPesquet2020a, Remark 2.19][CombettesPesquet2020a]. -/
theorem prox_const_mul_abs {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) :
    prox (fun ξ ↦ ((γ * |ξ| : ℝ) : EReal)) x = x - max (-γ) (min x γ) := by
  refine HasSubgradientAt.prox_eq ?_
  rw [hasSubgradientAt_coe_iff]
  intro y
  rw [real_inner_eq_mul', sub_sub_cancel]
  have hy := le_abs_self y
  have hy' := neg_abs_le y
  rcases le_total x (-γ) with hx | hx
  · rw [min_eq_left (hx.trans (by linarith)), max_eq_left hx, abs_of_nonpos (by linarith)]
    nlinarith
  rcases le_total x γ with hx' | hx'
  · rw [min_eq_left hx', max_eq_right hx, sub_self, abs_zero, mul_zero, zero_add, sub_zero]
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith
    · rw [abs_of_nonpos h0]; nlinarith
  · rw [min_eq_right hx', max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith

/-- ReLU is an activation function [CombettesPesquet2020a, Example 2.6][CombettesPesquet2020a]. -/
theorem isProxActivation_relu : IsProxActivation fun x : ℝ ↦ max x 0 :=
  isProxActivation_iff_real.2 ⟨monotone_id.max monotone_const,
    by simpa using LipschitzWith.id.max_const (0 : ℝ), by simp⟩

/-- The sigmoid has derivative `σ (1 - σ) ∈ [0, 1 / 4]`. -/
private theorem sigmoid_deriv_bounds (x : ℝ) :
    0 ≤ Real.sigmoid x * (1 - Real.sigmoid x) ∧ Real.sigmoid x * (1 - Real.sigmoid x) ≤ 1 / 4 :=
  ⟨mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.2 (Real.sigmoid_le_one x)),
    by nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]⟩

/-- The **shifted sigmoid** `σ - 1 / 2` (the unimodal sigmoid of
[CombettesPesquet2020a, Example 2.13][CombettesPesquet2020a]) is an activation function. -/
theorem isProxActivation_sigmoid_sub_half : IsProxActivation fun x ↦ Real.sigmoid x - 1 / 2 :=
  isProxActivation_of_hasDerivAt (fun x ↦ (Real.hasDerivAt_sigmoid x).sub_const (1 / 2))
    (fun x ↦ (sigmoid_deriv_bounds x).1) (fun x ↦ (sigmoid_deriv_bounds x).2.trans (by norm_num))
    (by rw [Real.sigmoid_zero]; norm_num)

/-- `tanh x = 2 σ (2 x) - 1`. -/
theorem Real.tanh_eq_two_mul_sigmoid_sub_one (x : ℝ) :
    Real.tanh x = 2 * Real.sigmoid (2 * x) - 1 := by
  rw [Real.tanh_eq, Real.sigmoid_def]
  have ha := Real.exp_pos x
  have hb := Real.exp_pos (-x)
  have hab : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by rw [← Real.exp_natCast_mul]; ring_nf
  rw [e, div_eq_iff (by positivity)]
  field_simp
  linear_combination (2 * Real.exp (-x)) * hab

/-- The **hyperbolic tangent** is an activation function
[CombettesPesquet2020a, Example 2.12][CombettesPesquet2020a]. -/
theorem isProxActivation_tanh : IsProxActivation Real.tanh := by
  have hd : ∀ x, HasDerivAt Real.tanh
      (4 * (Real.sigmoid (2 * x) * (1 - Real.sigmoid (2 * x)))) x := fun x ↦ by
    have := (((Real.hasDerivAt_sigmoid (2 * x)).comp x ((hasDerivAt_id' x).const_mul 2)).const_mul
      2).sub_const 1
    have e : Real.tanh = fun x ↦ 2 * (Real.sigmoid ∘ fun y ↦ 2 * y) x - 1 :=
      funext fun x ↦ by simp [Real.tanh_eq_two_mul_sigmoid_sub_one]
    rw [e]
    exact this.congr_deriv (by ring)
  exact isProxActivation_of_hasDerivAt hd
    (fun x ↦ by nlinarith [(sigmoid_deriv_bounds (2 * x)).1])
    (fun x ↦ by nlinarith [(sigmoid_deriv_bounds (2 * x)).2]) Real.tanh_zero

/-- The **arctangent activation** `(2 / π) arctan` is an activation function
[CombettesPesquet2020a, Example 2.11][CombettesPesquet2020a]. -/
theorem isProxActivation_arctan : IsProxActivation fun x ↦ 2 / Real.pi * Real.arctan x := by
  have hπ := Real.two_le_pi
  refine isProxActivation_of_hasDerivAt (fun x ↦ (Real.hasDerivAt_arctan x).const_mul _)
    (fun x ↦ by positivity) (fun x ↦ ?_) (by simp)
  have h1 : 1 / (1 + x ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)
  have h2 : 2 / Real.pi ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc 2 / Real.pi * (1 / (1 + x ^ 2)) ≤ 1 * 1 :=
        mul_le_mul h2 h1 (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- The **inverse hyperbolic sine** is an activation function
[CombettesPesquet2020a, Example 2.16][CombettesPesquet2020a]. -/
theorem isProxActivation_arsinh : IsProxActivation Real.arsinh :=
  isProxActivation_of_hasDerivAt Real.hasDerivAt_arsinh (fun x ↦ by positivity)
    (fun x ↦ inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x])))
    Real.arsinh_zero

end ActivationReal

section Separable

variable {ι : Type*}

/-- The coercion `ℝ → EReal` commutes with finite sums. -/
private theorem coe_finset_sum_ereal (s : Finset ι) (a : ι → ℝ) :
    ((∑ i ∈ s, a i : ℝ) : EReal) = ∑ i ∈ s, (a i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

/-- A finite sum of lower semicontinuous functions into `EReal` that never take the value `⊥` is
lower semicontinuous. -/
private theorem lowerSemicontinuous_sum_of_bot_lt {α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → EReal} (hf : ∀ i, LowerSemicontinuous (f i))
    (hbot : ∀ i x, ⊥ < f i x) : LowerSemicontinuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine (hf i).add' ih fun x ↦ EReal.continuousAt_add (Or.inr ?_) (Or.inl (hbot i x).ne')
    have hs : ⊥ < ∑ j ∈ s, f j x := by
      simpa [Finset.sum_apply] using bot_lt_sum_apply (s := s) (f := f) (x := x) fun j _ ↦ hbot j x
    exact hs.ne'

/-- **The proximity operator of a separable sum** acts coordinatewise: for proper lower
semicontinuous convex `f i : ℝ → EReal`, the proximity operator of `x ↦ ∑ i, f i (x i)` on
`EuclideanSpace ℝ ι` is `x ↦ (prox (f i) (x i))_i`. This is the case of the standard basis of
the result on orthonormal bases that [CombettesPesquet2020a, Proposition 2.24]
[CombettesPesquet2020a] cites from [CombettesWajs2005]. The function is again
proper, lower semicontinuous and convex (`ConvexAnalysis.convexFun_sum_apply_euclideanSpace`,
`ConvexAnalysis.lowerSemicontinuous_sum_apply_euclideanSpace`). -/
theorem prox_sum_apply_euclideanSpace [Fintype ι] {f : ι → ℝ → EReal}
    (hf : ∀ i, ConvexFun (f i)) (hlsc : ∀ i, LowerSemicontinuous (f i)) (hp : ∀ i, IsProper (f i))
    (x : EuclideanSpace ℝ ι) :
    prox (fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i)) x =
      WithLp.toLp 2 fun i ↦ prox (f i) (x i) := by
  refine HasSubgradientAt.prox_eq ?_
  have hsub := fun i ↦ (hf i).hasSubgradientAt_prox (hlsc i) (hp i) (x i)
  choose r hr using fun i ↦ (hsub i).exists_coe
  have hF : (∑ i, f i ((WithLp.toLp 2 fun i ↦ prox (f i) (x i) : EuclideanSpace ℝ ι) i)) =
      ((∑ i, r i : ℝ) : EReal) := by
    simp only [hr, coe_finset_sum_ereal]
  rw [hasSubgradientAt_iff_of_eq_coe (f := fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i)) hF]
  intro y
  rw [PiLp.inner_apply, ← Finset.sum_add_distrib, coe_finset_sum_ereal]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := (hasSubgradientAt_iff_of_eq_coe (hr i)).1 (hsub i) (y i)
  simpa using this

/-- A separable sum `x ↦ ∑ i, f i (x i)` of convex functions that never take the value `⊥` is
convex. -/
theorem convexFun_sum_apply_euclideanSpace [Fintype ι] {f : ι → ℝ → EReal}
    (hf : ∀ i, ConvexFun (f i)) (hbot : ∀ i x, ⊥ < f i x) :
    ConvexFun fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i) := by
  have hc : ∀ i ∈ Finset.univ, ConvexFun fun x : EuclideanSpace ℝ ι ↦ f i (x i) := fun i _ ↦
    (hf i).comp_linearMap (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).toLinearMap
  have := ConvexFun.sum hc fun i _ x ↦ hbot i (x i)
  convert this using 1
  funext x
  simp [Finset.sum_apply]

/-- A separable sum `x ↦ ∑ i, f i (x i)` of lower semicontinuous functions that never take the
value `⊥` is lower semicontinuous. -/
theorem lowerSemicontinuous_sum_apply_euclideanSpace [Fintype ι] {f : ι → ℝ → EReal}
    (hlsc : ∀ i, LowerSemicontinuous (f i)) (hbot : ∀ i x, ⊥ < f i x) :
    LowerSemicontinuous fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i) :=
  lowerSemicontinuous_sum_of_bot_lt Finset.univ
    (fun i ↦ (hlsc i).comp (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous)
    fun i x ↦ hbot i (x i)

/-- **Separable activation operators**
[CombettesPesquet2020a, Proposition 2.24][CombettesPesquet2020a]: applying activation
functions `φ i` coordinatewise gives an activation operator on `EuclideanSpace ℝ ι`; if
`φ i = prox (f i)`, it is the proximity operator of `x ↦ ∑ i, f i (x i)`
(`ConvexAnalysis.prox_sum_apply_euclideanSpace`). [CombettesPesquet2020a] states this for an
orthonormal basis of a separable Hilbert space; the finite-dimensional case with the standard
basis is the one used in networks. -/
theorem IsProxActivation.euclideanSpace [Fintype ι] {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsProxActivation (φ i)) :
    IsProxActivation fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun i ↦ φ i (x i) := by
  choose f hf hlsc hp hmin hprox using hφ
  have hbot : ∀ i x, ⊥ < f i x := fun i x ↦ (hp i).bot_lt x
  refine ⟨fun x ↦ ∑ i, f i (x i), convexFun_sum_apply_euclideanSpace hf hbot,
    lowerSemicontinuous_sum_apply_euclideanSpace hlsc hbot, ⟨fun x ↦ ?_, 0, ?_⟩, ?_, ?_⟩
  · simpa [Finset.sum_apply] using bot_lt_sum_apply (s := Finset.univ)
      (f := fun i (x : EuclideanSpace ℝ ι) ↦ f i (x i)) fun i _ ↦ hbot i (x i)
  · refine sum_lt_top fun i _ ↦ ?_
    obtain ⟨z, hz⟩ := (hp i).nonempty_effectiveDomain
    exact (isMinOn_univ_iff.1 (hmin i) z).trans_lt hz
  · refine isMinOn_univ_iff.2 fun x ↦ Finset.sum_le_sum fun i _ ↦ ?_
    exact isMinOn_univ_iff.1 (hmin i) (x i)
  · funext x
    rw [prox_sum_apply_euclideanSpace hf hlsc hp]
    simp only [hprox]

end Separable

end ConvexAnalysis
