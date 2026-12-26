/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.FiniteSum
public import ConvexAnalysis.Gradient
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

* `ConvexAnalysis.IsProx R`: `R` is a proximity operator, `x - R x ∈ ∂f (R x)` for all `x` and a
  proper lower semicontinuous convex `f`; then `R = prox f`, and in complete spaces this is the
  same as `R = prox f` (`ConvexAnalysis.isProx_iff_exists_prox_eq`).
* `ConvexAnalysis.IsProxActivation R`: in addition `f` has a minimum at `0`, the class `A(H)` of
  activation operators of [CombettesPesquet2020a, Definition 2.20][CombettesPesquet2020a]
  (`ConvexAnalysis.isProxActivation_iff_exists_prox_eq` is the form `R = prox f` of
  [CombettesPesquet2020a]); `ConvexAnalysis.isProxActivation_iff`: `IsProx R ∧ R 0 = 0`.
* `ConvexAnalysis.proxPotential h R`: for maps `h : H → ℝ` and `R : H → H`, the supremum of the
  affine functions `y ↦ ⟪x, R x⟫ - h x - ‖R x‖² / 2 + ⟪y - R x, x - R x⟫`. If `R` is the gradient
  of `h` and `‖·‖² / 2 - h` is convex, its proximity operator is `R`.
* `ConvexAnalysis.separableActivation φ`: the map `x ↦ (φ i (x i))ᵢ` on `EuclideanSpace ℝ ι`.
* `ConvexAnalysis.softThreshold τ x = x - max (-τ) (min x τ)`: soft thresholding at level `τ`.

## Main statements

* `ConvexAnalysis.prox_proxPotential`: if `h x + ⟪R x, z - x⟫ ≤ h z ≤ h x + ⟪R x, z - x⟫ +
  ‖z - x‖² / 2` for all `x` and `z`, then `prox (proxPotential h R) = R`, and `proxPotential h R`
  is proper, lower semicontinuous and convex: a gradient `R` of a convex `h` with convex
  `‖·‖² / 2 - h` is a proximity operator. This is the implication (iii) or (vi) ⇒ (ix) of
  [BC, Theorem 18.15][BC] for `β = 1`; differentiability of `h` is not assumed (it follows from
  the two inequalities), and no completeness is needed.
* `ConvexAnalysis.isProx_iff_real` and `ConvexAnalysis.exists_prox_eq_iff_real`:
  **[BC, Proposition 24.31][BC]**, `φ : ℝ → ℝ` is the proximity operator of a proper lower
  semicontinuous convex function iff `φ` is monotone and `1`-Lipschitz.
* `ConvexAnalysis.isProxActivation_iff_real`:
  **[CombettesPesquet2020a, Proposition 2.3][CombettesPesquet2020a]**, `φ : ℝ → ℝ` is in `A(ℝ)`
  iff `φ` is monotone, `1`-Lipschitz and `φ 0 = 0`; equivalently iff `φ` and `id - φ` are monotone
  and `φ 0 = 0` (`ConvexAnalysis.isProxActivation_iff_monotone_real`).
* Properties of `A(H)` [CombettesPesquet2020a, Proposition 2.21 (i)–(iii)][CombettesPesquet2020a]:
  `R 0 = 0`, `R` is firmly nonexpansive, `‖R x‖ ≤ ‖x‖`; and `id - R ∈ A(H)`
  [CombettesPesquet2020a, Proposition 2.22 (iii)][CombettesPesquet2020a]
  (`ConvexAnalysis.IsProxActivation.id_sub`, by Moreau's decomposition). None of them needs
  completeness.
* Closure of `A(ℝ)` [CombettesPesquet2020a, Proposition 2.18 (i)–(v)][CombettesPesquet2020a]:
  under `φ ↦ a φ (b ·)` with `a b ≤ 1`, convex combinations, composition, `φ ↦ id - φ` and
  `(φ₁, φ₂) ↦ (φ₁ - φ₂ + id) / 2`.
* Examples [CombettesPesquet2020a, Section 2.1][CombettesPesquet2020a], [BC, Example 24.34][BC]:
  `ConvexAnalysis.prox_convexIndicator_Ici_zero` (ReLU is the projection onto `[0, ∞)`),
  `ConvexAnalysis.prox_convexIndicator_Icc` (saturation is the projection onto `[a, b]`),
  `ConvexAnalysis.prox_parametricReLU_potential` (parametric ReLU `max x (a x)`, `0 < a ≤ 1`),
  `ConvexAnalysis.prox_const_mul_abs` (soft thresholding `ConvexAnalysis.softThreshold` is the
  proximity operator of `γ |·|`);
  activation functions `ConvexAnalysis.isProxActivation_relu`,
  `ConvexAnalysis.isProxActivation_saturation`, `ConvexAnalysis.isProxActivation_parametricReLU`,
  `ConvexAnalysis.isProxActivation_softThreshold`, `ConvexAnalysis.isProxActivation_tanh`,
  `ConvexAnalysis.isProxActivation_sigmoid_sub_half`, `ConvexAnalysis.isProxActivation_arctan`,
  `ConvexAnalysis.isProxActivation_arsinh`. The identity `tanh x = 2 σ (2 x) - 1`
  (`ConvexAnalysis.Real.tanh_eq_two_mul_sigmoid_sub_one`,
  [CombettesPesquet2020a, Remark 2.14][CombettesPesquet2020a]) is a candidate for Mathlib, which
  has neither a relation between `tanh` and the sigmoid nor a derivative of the real `tanh`.
* `ConvexAnalysis.prox_sum_apply_euclideanSpace`: the proximity operator of a separable sum
  `x ↦ ∑ i, f i (x i)` on `EuclideanSpace ℝ ι` acts coordinatewise; **separable activation
  operators** `ConvexAnalysis.separableActivation φ`
  [CombettesPesquet2020a, Proposition 2.24][CombettesPesquet2020a]
  (`ConvexAnalysis.IsProxActivation.euclideanSpace`, `ConvexAnalysis.IsProx.euclideanSpace`).

## Implementation notes

[BC] proves Proposition 24.31 through [BC, Corollary 23.9][BC] (firmly nonexpansive maps are
resolvents) and [BC, Corollary 22.23][BC] (maximally monotone operators on `ℝ` are
subdifferentials, by Rockafellar's theorem on cyclically monotone operators; in this library
`ConvexAnalysis.IsMaximalMonotone.exists_eq_subdifferential_real` in `CyclicMonotone.lean`). The
proof here constructs the function directly: for an increasing `φ` with increasing `id - φ`, the
integral `h x = ∫₀ˣ φ` is convex with derivative `φ` and `x² / 2 - h x` is convex, and
`ConvexAnalysis.proxPotential h φ` has the proximity operator `φ`. The construction works in every
inner product space (`ConvexAnalysis.prox_proxPotential`) and needs neither completeness nor the
convex conjugate: `proxPotential h R` is a supremum of affine functions, it agrees with
`h* - ‖·‖² / 2` at the points `R x`, and `x - R x` is a subgradient at `R x` because of the
inequality `h x' ≥ h x + ⟪R x, x' - x⟫ + ‖R x' - R x‖² / 2`.

`ConvexAnalysis.IsProx` and `ConvexAnalysis.IsProxActivation` are stated with subgradients,
`x - R x ∈ ∂f (R x)`, instead of `R = prox f`: the two agree in complete spaces, and the
subgradient form makes the results of this file independent of completeness.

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
Hoeffding-type inequality). Softmax as the minimizer of a linear function plus the entropy on the
simplex is proved (`ConvexAnalysis.isMinOn_iff_eq_entropicStep` for the uniform vector `x`).
Also not covered: the boundedness criterion
[CombettesPesquet2020a, Proposition 2.21 (iv)][CombettesPesquet2020a];
[CombettesPesquet2020a, Proposition 2.22 (i), (ii), (iv)][CombettesPesquet2020a] (`L* ∘ R ∘ L`,
convex combinations and `(R₁ - R₂ + id) / 2` in `A(H)`, which need the proximal average; on `ℝ`,
(ii) and (iv) are [CombettesPesquet2020a, Proposition 2.18 (ii), (v)][CombettesPesquet2020a]
and are proved); and [CombettesPesquet2020a, Proposition 2.18 (vi)][CombettesPesquet2020a].

Mathlib has no proximity operators, no activation functions besides `Real.sigmoid`, and no open
pull request on them (searched on 2026-12-02 for "proximal", "prox", "activation", "relu",
"averaged").

## References

The numbers of results of [CombettesPesquet2020a] are those of its arXiv version 1808.07526.

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 12, 14, 18, 22–24.
* [P. L. Combettes, J.-C. Pesquet, *Deep neural network structures solving variational
  inequalities*][CombettesPesquet2020a], Set-Valued Var. Anal. 28 (2020), Section 2;
  arXiv:1808.07526.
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
behind the Baillon–Haddad theorem [BC, Theorem 18.15][BC]; the case `L = 1` of
`ConvexAnalysis.add_inner_add_norm_sub_sq_div_le_of_forall_le`. -/
theorem add_inner_add_norm_sub_sq_le (hl : ∀ x z, h x + ⟪R x, z - x⟫_ℝ ≤ h z)
    (hu : ∀ x z, h z ≤ h x + ⟪R x, z - x⟫_ℝ + ‖z - x‖ ^ 2 / 2) (x x' : H) :
    h x + ⟪R x, x' - x⟫_ℝ + ‖R x' - R x‖ ^ 2 / 2 ≤ h x' := by
  have := add_inner_add_norm_sub_sq_div_le_of_forall_le hl zero_le_one
    (fun x z ↦ by linarith [hu x z]) x x'
  rwa [mul_one] at this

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
convex function `ConvexAnalysis.proxPotential h R`. This is the implication (iii) or (vi) ⇒ (ix)
of [BC, Theorem 18.15][BC] for `β = 1` (`∇h = prox_g`, `g = h* - ‖·‖² / 2`); differentiability of
`h` is not assumed (it follows from the two inequalities, with gradient `R`), and no completeness
is needed. -/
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

section Prox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : H → H}

/-- `R` is a **proximity operator**: `x - R x ∈ ∂f (R x)` for every `x`, for a proper lower
semicontinuous convex `f`. Then `R = prox f` (`ConvexAnalysis.IsProx.exists_prox_eq`), and in a
complete space this is the same as `R = prox f` (`ConvexAnalysis.isProx_iff_exists_prox_eq`); the
subgradient form needs no completeness. -/
def IsProx (R : H → H) : Prop :=
  ∃ f : H → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧
    ∀ x, HasSubgradientAt f (x - R x) (R x)

/-- A proximity operator is `prox f` for a proper lower semicontinuous convex `f`. -/
theorem IsProx.exists_prox_eq (hR : IsProx R) :
    ∃ f : H → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧ prox f = R := by
  obtain ⟨f, hf, hlsc, hp, hsub⟩ := hR
  exact ⟨f, hf, hlsc, hp, funext fun x ↦ (hsub x).prox_eq⟩

/-- In a complete space, `R` is a proximity operator iff `R = prox f` for a proper lower
semicontinuous convex `f`. -/
theorem isProx_iff_exists_prox_eq [CompleteSpace H] :
    IsProx R ↔ ∃ f : H → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧ prox f = R := by
  refine ⟨IsProx.exists_prox_eq, ?_⟩
  rintro ⟨f, hf, hlsc, hp, rfl⟩
  exact ⟨f, hf, hlsc, hp, hf.hasSubgradientAt_prox hlsc hp⟩

/-- A proximity operator is firmly nonexpansive [BC, Proposition 12.28][BC]. -/
theorem IsProx.isFirmlyNonexpansive (hR : IsProx R) : IsFirmlyNonexpansive R := by
  obtain ⟨f, hf, -, hp, hsub⟩ := hR
  exact fun x y ↦ (hsub x).isProxAt.norm_sub_sq_le_inner hf hp (hsub y).isProxAt

/-- The gradient `R` of a convex `h` with convex `‖·‖² / 2 - h` is a proximity operator
(`ConvexAnalysis.prox_proxPotential`). -/
theorem isProx_of_le_of_le {h : H → ℝ} (hl : ∀ x z, h x + ⟪R x, z - x⟫_ℝ ≤ h z)
    (hu : ∀ x z, h z ≤ h x + ⟪R x, z - x⟫_ℝ + ‖z - x‖ ^ 2 / 2) : IsProx R :=
  ⟨proxPotential h R, convexFun_proxPotential h R, lowerSemicontinuous_proxPotential h R,
    isProper_proxPotential hl hu, hasSubgradientAt_proxPotential hl hu⟩

/-- With `R`, also `id - R` is a proximity operator, of the conjugate: `x - R x ∈ ∂f (R x)` gives
`R x ∈ ∂f* (x - R x)`, which is Moreau's decomposition `id - prox f = prox f*`
[BC, Theorem 14.3][BC]. -/
theorem IsProx.id_sub (hR : IsProx R) : IsProx fun x ↦ x - R x := by
  obtain ⟨f, hf, hlsc, hp, hsub⟩ := hR
  refine ⟨fenchelConjugate f, convexFun_fenchelConjugate f, lowerSemicontinuous_fenchelConjugate f,
    (hsub 0).isProper_fenchelConjugate, fun x ↦ ?_⟩
  show HasSubgradientAt _ (x - (x - R x)) (x - R x)
  rw [sub_sub_cancel]
  exact (hsub x).hasSubgradientAt_fenchelConjugate

/-- An **activation operator** in the sense of
[CombettesPesquet2020a, Definition 2.20][CombettesPesquet2020a]: `x - R x ∈ ∂f (R x)` for every
`x`, for a proper lower semicontinuous convex `f` with a minimum at `0`. This is the class `A(H)`
of [CombettesPesquet2020a], whose form `R = prox f` is
`ConvexAnalysis.isProxActivation_iff_exists_prox_eq` (complete `H`); on `ℝ` it is the class of
increasing `1`-Lipschitz functions vanishing at `0` (`ConvexAnalysis.isProxActivation_iff_real`). -/
def IsProxActivation (R : H → H) : Prop :=
  ∃ f : H → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧ IsMinOn f univ 0 ∧
    ∀ x, HasSubgradientAt f (x - R x) (R x)

/-- An activation operator is a proximity operator with `R 0 = 0`: `0` minimizes `f` iff it is a
fixed point of `prox f` [BC, Proposition 12.29][BC]. -/
theorem isProxActivation_iff : IsProxActivation R ↔ IsProx R ∧ R 0 = 0 := by
  constructor
  · rintro ⟨f, hf, hlsc, hp, hmin, hsub⟩
    refine ⟨⟨f, hf, hlsc, hp, hsub⟩, ?_⟩
    obtain ⟨z, hz⟩ := hp.nonempty_effectiveDomain
    have h0 : HasSubgradientAt f (0 - 0) 0 := by
      rw [sub_zero]
      exact hasSubgradientAt_zero_iff.2 ⟨mem_effectiveDomain.2
        ((isMinOn_univ_iff.1 hmin z).trans_lt (mem_effectiveDomain.1 hz)), hp.bot_lt 0, hmin⟩
    exact (hsub 0).prox_eq.symm.trans h0.prox_eq
  · rintro ⟨⟨f, hf, hlsc, hp, hsub⟩, h0⟩
    have := hsub 0
    rw [h0, sub_zero] at this
    exact ⟨f, hf, hlsc, hp, (hasSubgradientAt_zero_iff.1 this).2.2, hsub⟩

/-- The form of [CombettesPesquet2020a, Definition 2.20][CombettesPesquet2020a] in a complete
space: `R = prox f` for a proper lower semicontinuous convex `f` with a minimum at `0`. -/
theorem isProxActivation_iff_exists_prox_eq [CompleteSpace H] :
    IsProxActivation R ↔ ∃ f : H → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧
      IsMinOn f univ 0 ∧ prox f = R := by
  constructor
  · rintro ⟨f, hf, hlsc, hp, hmin, hsub⟩
    exact ⟨f, hf, hlsc, hp, hmin, funext fun x ↦ (hsub x).prox_eq⟩
  · rintro ⟨f, hf, hlsc, hp, hmin, rfl⟩
    exact ⟨f, hf, hlsc, hp, hmin, hf.hasSubgradientAt_prox hlsc hp⟩

/-- An activation operator is a proximity operator. -/
theorem IsProxActivation.isProx (hR : IsProxActivation R) : IsProx R :=
  (isProxActivation_iff.1 hR).1

/-- An activation operator vanishes at `0`
[CombettesPesquet2020a, Proposition 2.21 (i)][CombettesPesquet2020a]. -/
theorem IsProxActivation.map_zero (hR : IsProxActivation R) : R 0 = 0 :=
  (isProxActivation_iff.1 hR).2

/-- An activation operator is firmly nonexpansive
[CombettesPesquet2020a, Proposition 2.21 (ii)][CombettesPesquet2020a]. -/
theorem IsProxActivation.isFirmlyNonexpansive (hR : IsProxActivation R) :
    IsFirmlyNonexpansive R :=
  hR.isProx.isFirmlyNonexpansive

/-- An activation operator does not increase norms
[CombettesPesquet2020a, Proposition 2.21 (iii)][CombettesPesquet2020a]. -/
theorem IsProxActivation.norm_le (hR : IsProxActivation R) (x : H) : ‖R x‖ ≤ ‖x‖ := by
  have h := hR.isFirmlyNonexpansive.lipschitzWith.dist_le_mul x 0
  rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hR.map_zero, sub_zero, sub_zero] at h

/-- With `R`, also `id - R` is an activation operator
[CombettesPesquet2020a, Proposition 2.22 (iii)][CombettesPesquet2020a]: by Moreau's decomposition
[BC, Theorem 14.3][BC], `id - prox f = prox f*`. -/
theorem IsProxActivation.id_sub (hR : IsProxActivation R) : IsProxActivation fun x ↦ x - R x :=
  isProxActivation_iff.2 ⟨hR.isProx.id_sub, by simp [hR.map_zero]⟩

end Prox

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
`h x = ∫₀ˣ φ`, `x - φ x` is a subgradient of `ConvexAnalysis.proxPotential h φ` at `φ x`
[BC, Proposition 24.31][BC]. -/
theorem isProx_of_monotone {φ : ℝ → ℝ} (hφ : Monotone φ) (hψ : Monotone fun x ↦ x - φ x) :
    IsProx φ := by
  have hcont : Continuous φ := ((lipschitzWith_one_iff_monotone_sub hφ).2 hψ).continuous
  set h : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, φ t
  have hd : ∀ x, HasDerivAt h (φ x) x := fun x ↦ (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
  refine isProx_of_le_of_le (h := h) (fun x z ↦ ?_) fun x z ↦ ?_
  · rw [Real.inner_apply]
    exact add_mul_sub_le_of_hasDerivAt hd hφ x z
  · have hd' : ∀ t, HasDerivAt (fun t ↦ t * t / 2 - h t) (t - φ t) t := fun t ↦
      ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2).sub (hd t)).congr_deriv
        (by ring)
    have := add_mul_sub_le_of_hasDerivAt hd' hψ x z
    rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]
    nlinarith

/-- On `ℝ` the inequality of a firmly nonexpansive map makes it monotone. -/
private theorem IsFirmlyNonexpansive.monotone_real {φ : ℝ → ℝ} (hφ : IsFirmlyNonexpansive φ) :
    Monotone φ := by
  intro x y hxy
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have h := hφ y x
  rw [Real.inner_apply, Real.norm_eq_abs, sq_abs] at h
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hlt.le) (sub_nonneg.2 hxy)]

/-- **Proximity operators on `ℝ`** [BC, Proposition 24.31][BC]: `φ : ℝ → ℝ` is a proximity
operator iff it is monotone and `1`-Lipschitz. -/
theorem isProx_iff_real {φ : ℝ → ℝ} : IsProx φ ↔ Monotone φ ∧ LipschitzWith 1 φ := by
  refine ⟨fun hR ↦ ⟨hR.isFirmlyNonexpansive.monotone_real, hR.isFirmlyNonexpansive.lipschitzWith⟩,
    fun ⟨hφ, hL⟩ ↦ isProx_of_monotone hφ ((lipschitzWith_one_iff_monotone_sub hφ).1 hL)⟩

/-- **Proximity operators on `ℝ`** [BC, Proposition 24.31][BC], in the form of [BC]: `φ : ℝ → ℝ`
is the proximity operator of a proper lower semicontinuous convex function iff it is monotone and
`1`-Lipschitz. -/
theorem exists_prox_eq_iff_real {φ : ℝ → ℝ} :
    (∃ f : ℝ → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧ prox f = φ) ↔
      Monotone φ ∧ LipschitzWith 1 φ := by
  rw [← isProx_iff_exists_prox_eq, isProx_iff_real]

end Real

section ActivationReal

variable {φ φ₁ φ₂ : ℝ → ℝ}

/-- **Activation functions on `ℝ`** [CombettesPesquet2020a, Proposition 2.3][CombettesPesquet2020a]:
`φ : ℝ → ℝ` is the proximity operator of a proper lower semicontinuous convex function with a
minimum at `0` iff `φ` is increasing, `1`-Lipschitz and `φ 0 = 0` (the class `A(ℝ)` of
[CombettesPesquet2020a, Definition 2.2][CombettesPesquet2020a]). -/
theorem isProxActivation_iff_real :
    IsProxActivation φ ↔ Monotone φ ∧ LipschitzWith 1 φ ∧ φ 0 = 0 := by
  rw [isProxActivation_iff, isProx_iff_real]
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
[CombettesPesquet2020a, Proposition 2.18 (ii)][CombettesPesquet2020a] (there with weights in
`(0, 1]`; here weights `ω i ≥ 0`). -/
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
  rw [Real.inner_apply]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
    simp
  · rw [max_eq_right hx]
    nlinarith [mem_Ici.1 hy]

/-- **Saturation** (the saturated linear activation, or clipping to `[a, b]`) is the projection onto
`[a, b]` [BC, Example 24.34 (i)][BC], for any `a ≤ b`;
[CombettesPesquet2020a, Example 2.5][CombettesPesquet2020a] is the case `[-1, 1]`. -/
theorem prox_convexIndicator_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    prox (convexIndicator (Icc a b)) x = max a (min x b) := by
  refine prox_convexIndicator_eq_of_inner_le
    (mem_Icc.2 ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩) fun y hy ↦ ?_
  rw [Real.inner_apply]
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
  rw [Real.inner_apply]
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

/-- **Soft thresholding** at level `τ`: `x - max (-τ) (min x τ)`; for `τ ≥ 0` this is `x - τ` for
`x > τ`, `0` on `[-τ, τ]` and `x + τ` for `x < -τ`, the proximity operator of `τ |·|`
(`ConvexAnalysis.prox_const_mul_abs`). -/
def softThreshold (τ x : ℝ) : ℝ :=
  x - max (-τ) (min x τ)

/-- **Soft thresholding** is the proximity operator of `γ |·|`, `γ ≥ 0`
[BC, Example 24.34 (iii)][BC] (there `γ > 0`): `x ↦ x - max (-γ) (min x γ)`, which is `x - γ` for
`x > γ`, `0` on `[-γ, γ]` and `x + γ` for `x < -γ`
[CombettesPesquet2020a, Remark 2.19][CombettesPesquet2020a]. -/
theorem prox_const_mul_abs {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) :
    prox (fun ξ ↦ ((γ * |ξ| : ℝ) : EReal)) x = softThreshold γ x := by
  rw [softThreshold]
  refine HasSubgradientAt.prox_eq ?_
  rw [hasSubgradientAt_coe_iff]
  intro y
  rw [Real.inner_apply, sub_sub_cancel]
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

/-- **Saturation**, clipping to `[a, b]` with `a ≤ 0 ≤ b`, is an activation function
[CombettesPesquet2020a, Example 2.5][CombettesPesquet2020a] (there `[-1, 1]`). -/
theorem isProxActivation_saturation {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    IsProxActivation fun x ↦ max a (min x b) :=
  isProxActivation_iff_real.2 ⟨monotone_const.max (monotone_id.min monotone_const),
    by simpa using (LipschitzWith.id.min_const b).const_max a,
    by simp [min_eq_left hb, max_eq_right ha]⟩

/-- **Parametric ReLU** `x ↦ max x (a x)`, `0 < a ≤ 1`, is an activation function
[CombettesPesquet2020a, Example 2.7][CombettesPesquet2020a]. -/
theorem isProxActivation_parametricReLU {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IsProxActivation fun x ↦ max x (a * x) := by
  refine isProxActivation_iff_real.2 ⟨monotone_id.max (monotone_id.const_mul ha.le),
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_, by simp⟩
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le le_rfl ?_)
  rw [← mul_sub, abs_mul, abs_of_pos ha]
  exact mul_le_of_le_one_left (abs_nonneg _) ha1

/-- **Soft thresholding** `x ↦ x - max (-γ) (min x γ)`, `γ ≥ 0`, is an activation function
[CombettesPesquet2020a, Remark 2.19][CombettesPesquet2020a]: it is `id` minus saturation. -/
theorem isProxActivation_softThreshold {γ : ℝ} (hγ : 0 ≤ γ) :
    IsProxActivation (softThreshold γ) :=
  (isProxActivation_saturation (neg_nonpos.2 hγ) hγ).id_sub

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

/-- `tanh x = 2 σ (2 x) - 1` [CombettesPesquet2020a, Remark 2.14][CombettesPesquet2020a]. -/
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

/-- The **separable activation** `x ↦ (φ i (x i))ᵢ` on `EuclideanSpace ℝ ι`: the scalar function
`φ i` acts on the coordinate `i`. -/
def separableActivation {ι : Type*} (φ : ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ φ i (x i)

/-- The coordinates of a separable activation. -/
@[simp]
theorem separableActivation_apply {ι : Type*} (φ : ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    separableActivation φ x i = φ i (x i) :=
  rfl

variable {ι : Type*} [Fintype ι] {f : ι → ℝ → EReal}

/-- Coordinatewise subgradients `u i ∈ ∂(f i) (p i)` give a subgradient of the separable sum
`y ↦ ∑ i, f i (y i)` on `EuclideanSpace ℝ ι`. -/
theorem hasSubgradientAt_sum_apply_euclideanSpace {u p : ι → ℝ}
    (h : ∀ i, HasSubgradientAt (f i) (u i) (p i)) :
    HasSubgradientAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i)) (WithLp.toLp 2 u)
      (WithLp.toLp 2 p) := by
  choose r hr using fun i ↦ (h i).exists_coe
  have hF : (∑ i, f i ((WithLp.toLp 2 p : EuclideanSpace ℝ ι) i)) = ((∑ i, r i : ℝ) : EReal) := by
    simp only [hr, EReal.coe_finsetSum]
  rw [hasSubgradientAt_iff_of_eq_coe (f := fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i)) hF]
  intro y
  rw [PiLp.inner_apply, ← Finset.sum_add_distrib, EReal.coe_finsetSum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := (hasSubgradientAt_iff_of_eq_coe (hr i)).1 (h i) (y i)
  simpa using this

/-- A separable sum `x ↦ ∑ i, f i (x i)` of convex functions that never take the value `⊥` is
convex. -/
theorem convexFun_sum_apply_euclideanSpace (hf : ∀ i, ConvexFun (f i)) (hbot : ∀ i x, ⊥ < f i x) :
    ConvexFun fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i) := by
  have hc : ∀ i ∈ Finset.univ, ConvexFun fun x : EuclideanSpace ℝ ι ↦ f i (x i) := fun i _ ↦
    (hf i).comp_linearMap (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).toLinearMap
  have := ConvexFun.sum hc fun i _ x ↦ hbot i (x i)
  convert this using 1
  funext x
  simp [Finset.sum_apply]

/-- A separable sum `x ↦ ∑ i, f i (x i)` of lower semicontinuous functions is lower
semicontinuous. -/
theorem lowerSemicontinuous_sum_apply_euclideanSpace (hlsc : ∀ i, LowerSemicontinuous (f i)) :
    LowerSemicontinuous fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i) :=
  lowerSemicontinuous_sum_ereal
    fun i _ ↦ (hlsc i).comp (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous

/-- **The proximity operator of a separable sum** acts coordinatewise: for proper lower
semicontinuous convex `f i : ℝ → EReal`, the proximity operator of `x ↦ ∑ i, f i (x i)` on
`EuclideanSpace ℝ ι` is `x ↦ (prox (f i) (x i))_i`, the case of the standard basis of
[CombettesWajs2005, Example 2.19][CombettesWajs2005] (for an orthonormal basis of a separable
Hilbert space), which [CombettesPesquet2020a, Proposition 2.24][CombettesPesquet2020a] uses. -/
theorem prox_sum_apply_euclideanSpace (hf : ∀ i, ConvexFun (f i))
    (hlsc : ∀ i, LowerSemicontinuous (f i)) (hp : ∀ i, IsProper (f i)) (x : EuclideanSpace ℝ ι) :
    prox (fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i)) x =
      separableActivation (fun i ↦ prox (f i)) x := by
  refine HasSubgradientAt.prox_eq ?_
  have e : x - separableActivation (fun i ↦ prox (f i)) x =
      WithLp.toLp 2 fun i ↦ x i - prox (f i) (x i) := by
    ext i
    simp
  rw [e]
  exact hasSubgradientAt_sum_apply_euclideanSpace fun i ↦
    (hf i).hasSubgradientAt_prox (hlsc i) (hp i) (x i)

/-- Applying proximity operators `φ i` of functions on `ℝ` coordinatewise gives a proximity
operator on `EuclideanSpace ℝ ι`, of the separable sum. -/
theorem IsProx.euclideanSpace {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsProx (φ i)) :
    IsProx (separableActivation φ) := by
  choose f hf hlsc hp hsub using hφ
  have hbot : ∀ i x, ⊥ < f i x := fun i x ↦ (hp i).bot_lt x
  have key : ∀ x : EuclideanSpace ℝ ι, HasSubgradientAt (fun y : EuclideanSpace ℝ ι ↦
      ∑ i, f i (y i)) (x - separableActivation φ x) (separableActivation φ x) :=
    fun x ↦ by
      have e : x - separableActivation φ x = WithLp.toLp 2 fun i ↦ x i - φ i (x i) := by
        ext i
        simp
      rw [e]
      exact hasSubgradientAt_sum_apply_euclideanSpace fun i ↦ hsub i (x i)
  exact ⟨_, convexFun_sum_apply_euclideanSpace hf hbot,
    lowerSemicontinuous_sum_apply_euclideanSpace hlsc, (key 0).isProper, key⟩

/-- **Separable activation operators**
[CombettesPesquet2020a, Proposition 2.24][CombettesPesquet2020a]: applying activation
functions `φ i` coordinatewise gives an activation operator on `EuclideanSpace ℝ ι`; if
`φ i = prox (f i)`, it is the proximity operator of `x ↦ ∑ i, f i (x i)`
(`ConvexAnalysis.prox_sum_apply_euclideanSpace`). [CombettesPesquet2020a] states this for an
orthonormal basis of a separable Hilbert space; the finite-dimensional case with the standard
basis is the one used in networks. -/
theorem IsProxActivation.euclideanSpace {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsProxActivation (φ i)) :
    IsProxActivation (separableActivation φ) := by
  refine isProxActivation_iff.2 ⟨IsProx.euclideanSpace fun i ↦ (hφ i).isProx, ?_⟩
  ext i
  simp [(hφ i).map_zero]

end Separable

end ConvexAnalysis
