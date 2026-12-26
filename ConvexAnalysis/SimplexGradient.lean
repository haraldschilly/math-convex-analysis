/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Algorithms
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The simplex gradient

Linear interpolation of a function at the vertices `x`, `x + s i` of a simplex
[NW, Section 9.2][NW]: the linear model exists and is unique if and only if the simplex is
nondegenerate, and its gradient approximates `∇f x` with an error of the order of the diameter, for
simplices of a fixed shape. Forward differences are the special case `s i = h eᵢ`.

## Main definitions

* `ConvexAnalysis.interpolationEquiv s`, `ConvexAnalysis.interpolationInverse s`: the linear map
  `v ↦ (⟪s i, v⟫)ᵢ` for a basis `s`, and its inverse.
* `ConvexAnalysis.simplexGradient s f x`: the gradient of the linear model that agrees with `f` at
  `x` and at the points `x + s i`.
* `ConvexAnalysis.forwardDiffGradient b f h x`: the forward difference gradient for an orthonormal
  basis.

## Main statements

* `ConvexAnalysis.existsUnique_interpolation_iff`, `ConvexAnalysis.eq_simplexGradient_iff`: the
  interpolation conditions for `n = dim H` vectors have exactly one solution if and only if the
  vectors are linearly independent.
* `ConvexAnalysis.norm_simplexGradient_sub_le`: **the error of the simplex gradient**,
  `‖simplexGradient s f x - f' x‖ ≤ √n / 2 · (Δ ‖S⁻¹‖) · L Δ` for `‖s i‖ ≤ Δ` and a gradient that is
  `L`-Lipschitz on the closed ball around `x` with radius `Δ`.
* `ConvexAnalysis.forwardDiffGradient_eq_simplexGradient`,
  `ConvexAnalysis.norm_forwardDiffGradient_sub_le`: forward differences and their error
  `√n L |h| / 2`.

## Implementation notes

The `n` linearly independent vectors are a basis `s : Module.Basis ι ℝ H`, and the matrix of the
interpolation conditions (9.12) is the linear map `v ↦ (⟪s i, v⟫)ᵢ` into `EuclideanSpace ℝ ι`. The
error bound is not in NW, who only say that the points have to be well placed; it is a standard
estimate, proved here from the descent lemma for `f` and `-f`
(`ConvexAnalysis.abs_sub_sub_inner_le_of_lipschitz`). Quadratic models and the derivative-free trust
region method (Algorithm 9.1) are left out.

Mathlib has no simplex gradient and no finite difference gradient, and no open Mathlib PR proposes
them (searched on 2026-12-26 for simplex gradient, finite difference gradient, derivative-free).

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 9.2
  ((9.11)–(9.13)) and Section 8.1 ((8.1), (8.4)).

## Tags

simplex gradient, linear interpolation, forward difference, derivative-free optimization
-/

@[expose] public section

open Set Module
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]

/-! ### Linear interpolation -/

/-- The linear system of the interpolation conditions [NW, (9.12)][NW]: for a basis `s` of `H`, the
linear equivalence `v ↦ (⟪s i, v⟫)ᵢ` from `H` to `EuclideanSpace ℝ ι`. In coordinates its matrix has
the rows `s i`. -/
noncomputable def interpolationEquiv (s : Basis ι ℝ H) : H ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
  have := s.finiteDimensional_of_finite
  LinearMap.linearEquivOfInjective
    ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun i ↦ (innerₗ H (s i)))
    (by
      rw [injective_iff_map_eq_zero]
      intro v hv
      refine InnerProductSpace.ext_inner_left_basis (𝕜 := ℝ) s fun i ↦ ?_
      simpa using congrArg (fun w : EuclideanSpace ℝ ι ↦ w i) hv)
    (by rw [finrank_eq_card_basis s, finrank_euclideanSpace])

/-- The entries of `ConvexAnalysis.interpolationEquiv` are the inner products with the `s i`. -/
@[simp]
theorem interpolationEquiv_apply (s : Basis ι ℝ H) (v : H) (i : ι) :
    interpolationEquiv s v i = ⟪s i, v⟫_ℝ := rfl

/-- The inverse of `ConvexAnalysis.interpolationEquiv` as a continuous linear map; its norm measures
how well the points `x + s i` are placed. -/
noncomputable def interpolationInverse (s : Basis ι ℝ H) : EuclideanSpace ℝ ι →L[ℝ] H :=
  LinearMap.toContinuousLinearMap (interpolationEquiv s).symm.toLinearMap

/-- `ConvexAnalysis.interpolationInverse` recovers a vector from its inner products with the `s i`.
-/
theorem interpolationInverse_apply (s : Basis ι ℝ H) (v : H) :
    interpolationInverse s (WithLp.toLp 2 fun i ↦ ⟪s i, v⟫_ℝ) = v :=
  (interpolationEquiv s).symm_apply_apply v

/-- Scaling the points by `c ≠ 0` scales the inverse by `c⁻¹`. So `Δ ‖interpolationInverse s‖` is
the norm of the inverse for the scaled vectors `s i / Δ`, the constant in the error bound
`ConvexAnalysis.norm_simplexGradient_sub_le`. -/
theorem interpolationInverse_isUnitSMul (s : Basis ι ℝ H) {c : ℝ} (hc : c ≠ 0) :
    interpolationInverse (s.isUnitSMul fun _ ↦ hc.isUnit) = c⁻¹ • interpolationInverse s := by
  ext w
  obtain ⟨v, rfl⟩ := (interpolationEquiv s).surjective w
  have h1 : interpolationEquiv s v =
      c⁻¹ • interpolationEquiv (s.isUnitSMul fun _ ↦ hc.isUnit) v := by
    ext i
    rw [PiLp.smul_apply, interpolationEquiv_apply, interpolationEquiv_apply, Basis.isUnitSMul_apply,
      real_inner_smul_left, smul_eq_mul, inv_mul_cancel_left₀ hc]
  have h2 : ∀ (s' : Basis ι ℝ H) (y : H), interpolationInverse s' (interpolationEquiv s' y) = y :=
    fun s' ↦ (interpolationEquiv s').symm_apply_apply
  change _ = c⁻¹ • interpolationInverse s (interpolationEquiv s v)
  rw [h2 s v, h1, map_smul, h2]

/-- The **simplex gradient** of `f` at `x` for a basis `s` of `H`: the gradient `g` of the linear
model `p ↦ f x + ⟪g, p⟫` that agrees with `f` at the points `x + s i` [NW, (9.11)–(9.13)][NW]; see
`ConvexAnalysis.eq_simplexGradient_iff`. The points `x`, `x + s i` are the vertices of a
nondegenerate simplex. -/
noncomputable def simplexGradient (s : Basis ι ℝ H) (f : H → ℝ) (x : H) : H :=
  interpolationInverse s (WithLp.toLp 2 fun i ↦ f (x + s i) - f x)

/-- **The interpolation conditions** [NW, (9.12)][NW] have exactly one solution, the simplex
gradient. -/
theorem eq_simplexGradient_iff (s : Basis ι ℝ H) (f : H → ℝ) (x g : H) :
    g = simplexGradient s f x ↔ ∀ i, ⟪s i, g⟫_ℝ = f (x + s i) - f x := by
  have h : g = simplexGradient s f x ↔
      interpolationEquiv s g = WithLp.toLp 2 fun i ↦ f (x + s i) - f x :=
    (interpolationEquiv s).eq_symm_apply
  rw [h]
  exact ⟨fun h i ↦ congrArg (fun w : EuclideanSpace ℝ ι ↦ w i) h, fun h ↦ by ext i; exact h i⟩

/-- The linear model with the simplex gradient interpolates `f` at the points `x + s i`. -/
theorem inner_simplexGradient (s : Basis ι ℝ H) (f : H → ℝ) (x : H) (i : ι) :
    ⟪s i, simplexGradient s f x⟫_ℝ = f (x + s i) - f x :=
  (eq_simplexGradient_iff s f x _).1 rfl i

/-- **The linear interpolation model is unique if and only if the simplex is nondegenerate**
[NW, Section 9.2][NW]: for `n = dim H` vectors `s i`, exactly one `g` satisfies the interpolation
conditions `⟪s i, g⟫ = f (x + s i) - f x` if and only if the `s i` are linearly independent. -/
theorem existsUnique_interpolation_iff [FiniteDimensional ℝ H] {s : ι → H}
    (hcard : Fintype.card ι = finrank ℝ H) (f : H → ℝ) (x : H) :
    (∃! g, ∀ i, ⟪s i, g⟫_ℝ = f (x + s i) - f x) ↔ LinearIndependent ℝ s := by
  constructor
  · rintro ⟨g, hg, huniq⟩
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ hcard
    rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro v hv
    have h1 : g + v = g := huniq _ fun i ↦ by
      rw [inner_add_right, hg i, hv _ (Submodule.subset_span ⟨i, rfl⟩), add_zero]
    simpa using h1
  · intro hs
    by_cases hι : Nonempty ι
    · have hb := coe_basisOfLinearIndependentOfCardEqFinrank hs hcard
      set b := basisOfLinearIndependentOfCardEqFinrank hs hcard
      refine ⟨simplexGradient b f x, fun i ↦ ?_, fun g hg ↦ ?_⟩
      · simpa [hb] using inner_simplexGradient b f x i
      · exact (eq_simplexGradient_iff b f x g).2 fun i ↦ by simpa [hb] using hg i
    · rw [not_nonempty_iff] at hι
      have : Subsingleton H := finrank_zero_iff.1 (by rw [← hcard, Fintype.card_eq_zero])
      exact ⟨0, fun i ↦ hι.elim i, fun g _ ↦ Subsingleton.elim _ _⟩

/-! ### The error -/

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H} {L : ℝ} {x : H}

/-- **The error of the linearization**: if `f` has the gradient `f'` within the convex set `C` and
`f'` is `L`-Lipschitz on `C`, then `|f y - f x - ⟪f' x, y - x⟫| ≤ L / 2 ‖y - x‖²` for `x, y ∈ C`:
the descent lemma for `f` and `-f`. -/
theorem abs_sub_sub_inner_le_of_lipschitz {C : Set H} (hC : Convex ℝ C)
    (hf' : ∀ y ∈ C, HasGradientWithinAt f (f' y) C y)
    (hL : ∀ y ∈ C, ∀ z ∈ C, ‖f' y - f' z‖ ≤ L * ‖y - z‖) {y : H} (hx : x ∈ C) (hy : y ∈ C) :
    |f y - f x - ⟪f' x, y - x⟫_ℝ| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  have h1 := Convex.descent_lemma hC hf' hL hx hy
  have h2 := Convex.descent_lemma (f := fun y ↦ -f y) (f' := fun y ↦ -f' y) (L := L) hC
    (fun y hy ↦ hasGradientWithinAt_iff_hasFDerivWithinAt.2 (by
      rw [map_neg]
      exact (hasGradientWithinAt_iff_hasFDerivWithinAt.1 (hf' y hy)).neg))
    (fun y hy z hz ↦ by rw [← neg_sub', norm_neg]; exact hL y hy z hz) hx hy
  rw [inner_neg_left] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The error of the simplex gradient**: let `‖s i‖ ≤ Δ` for the `n` vectors of a basis `s`, and
let the gradient `f'` be `L`-Lipschitz on the closed ball around `x` with radius `Δ`. Then
`‖simplexGradient s f x - f' x‖ ≤ √n / 2 · (Δ ‖S⁻¹‖) · L Δ`, where `S⁻¹` is
`ConvexAnalysis.interpolationInverse s`. The factor `Δ ‖S⁻¹‖` is the norm of the inverse for the
scaled vectors `s i / Δ` (`ConvexAnalysis.interpolationInverse_isUnitSMul`) and does not change if
all `s i` and `Δ` are scaled, so for simplices of a fixed shape the error is `O(Δ)`. -/
theorem norm_simplexGradient_sub_le (s : Basis ι ℝ H) {Δ : ℝ} (hΔ : ∀ i, ‖s i‖ ≤ Δ)
    (hf' : ∀ y ∈ Metric.closedBall x Δ, HasGradientWithinAt f (f' y) (Metric.closedBall x Δ) y)
    (hL : ∀ y ∈ Metric.closedBall x Δ, ∀ z ∈ Metric.closedBall x Δ,
      ‖f' y - f' z‖ ≤ L * ‖y - z‖) :
    ‖simplexGradient s f x - f' x‖ ≤
      √(Fintype.card ι) / 2 * (Δ * ‖interpolationInverse s‖) * (L * Δ) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have := s.finiteDimensional_of_finite
    have : Subsingleton H := finrank_zero_iff.1 (by
      rw [finrank_eq_card_basis s, Fintype.card_eq_zero])
    simp [Subsingleton.elim (simplexGradient s f x - f' x) 0]
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hΔ i₀)
  have hx : x ∈ Metric.closedBall x Δ := Metric.mem_closedBall_self hΔ0
  have hmem : ∀ i, x + s i ∈ Metric.closedBall x Δ := fun i ↦ by
    simpa [mem_closedBall_iff_norm] using hΔ i
  have hL0 : 0 ≤ L := by
    have h1 := (norm_nonneg _).trans (hL _ (hmem i₀) _ hx)
    rw [add_sub_cancel_left] at h1
    exact nonneg_of_mul_nonneg_left h1 (norm_pos_iff.2 (s.ne_zero i₀))
  set r : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ f (x + s i) - f x - ⟪s i, f' x⟫_ℝ
  have hr : simplexGradient s f x - f' x = interpolationInverse s r := by
    conv_lhs => rw [← interpolationInverse_apply s (f' x)]
    rw [simplexGradient, ← map_sub]
    rfl
  have hr' : ‖r‖ ≤ √(Fintype.card ι) * (L / 2 * Δ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc ∑ i, ‖r i‖ ^ 2 ≤ ∑ _i : ι, (L / 2 * Δ ^ 2) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 := abs_sub_sub_inner_le_of_lipschitz (convex_closedBall x Δ) hf' hL hx (hmem i)
          rw [add_sub_cancel_left, real_inner_comm] at h1
          have h2 : ‖r i‖ ≤ L / 2 * Δ ^ 2 := h1.trans (by gcongr; exact hΔ i)
          gcongr
      _ = _ := by simp
  rw [hr]
  calc _ ≤ ‖interpolationInverse s‖ * ‖r‖ := (interpolationInverse s).le_opNorm r
    _ ≤ ‖interpolationInverse s‖ * (√(Fintype.card ι) * (L / 2 * Δ ^ 2)) := by gcongr
    _ = _ := by ring

/-! ### Forward differences -/

/-- The **forward difference gradient** `∑ᵢ (f (x + h eᵢ) - f x) / h • eᵢ` for an orthonormal basis
`e` and `h ≠ 0`; for `h = 0` it is `0` in Lean. -/
noncomputable def forwardDiffGradient (b : OrthonormalBasis ι ℝ H) (f : H → ℝ) (h : ℝ) (x : H) :
    H :=
  ∑ i, ((f (x + h • b i) - f x) / h) • b i

omit [CompleteSpace H] in
/-- The coordinates of the forward difference gradient are the difference quotients. -/
theorem inner_forwardDiffGradient (b : OrthonormalBasis ι ℝ H) (f : H → ℝ) (h : ℝ) (x : H)
    (i : ι) : ⟪b i, forwardDiffGradient b f h x⟫_ℝ = (f (x + h • b i) - f x) / h := by
  classical
  simp [forwardDiffGradient, inner_sum, inner_smul_right, b.inner_eq_ite]

omit [CompleteSpace H] in
/-- **Forward differences are the simplex gradient** for the vectors `s i = h eᵢ`, `h ≠ 0`. -/
theorem forwardDiffGradient_eq_simplexGradient (b : OrthonormalBasis ι ℝ H) (f : H → ℝ) {h : ℝ}
    (hh : h ≠ 0) (x : H) : forwardDiffGradient b f h x =
      simplexGradient (b.toBasis.isUnitSMul fun _ ↦ hh.isUnit) f x := by
  rw [eq_simplexGradient_iff]
  intro i
  rw [Basis.isUnitSMul_apply, OrthonormalBasis.coe_toBasis, real_inner_smul_left,
    inner_forwardDiffGradient, mul_div_cancel₀ _ hh]

/-- **The error of forward differences**: `‖forwardDiffGradient b f h x - f' x‖ ≤ √n L |h| / 2` for
an `L`-Lipschitz gradient on the closed ball around `x` with radius `|h|`, `h ≠ 0`; the case
`s i = h eᵢ` of `ConvexAnalysis.norm_simplexGradient_sub_le`. -/
theorem norm_forwardDiffGradient_sub_le (b : OrthonormalBasis ι ℝ H) {h : ℝ} (hh : h ≠ 0)
    (hf' : ∀ y ∈ Metric.closedBall x |h|,
      HasGradientWithinAt f (f' y) (Metric.closedBall x |h|) y)
    (hL : ∀ y ∈ Metric.closedBall x |h|, ∀ z ∈ Metric.closedBall x |h|,
      ‖f' y - f' z‖ ≤ L * ‖y - z‖) :
    ‖forwardDiffGradient b f h x - f' x‖ ≤ √(Fintype.card ι) * (L * |h|) / 2 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have := b.toBasis.finiteDimensional_of_finite
    have : Subsingleton H := finrank_zero_iff.1 (by
      rw [finrank_eq_card_basis b.toBasis, Fintype.card_eq_zero])
    simp [Subsingleton.elim (forwardDiffGradient b f h x - f' x) 0]
  have hh0 : 0 < |h| := abs_pos.2 hh
  have hx : x ∈ Metric.closedBall x |h| := Metric.mem_closedBall_self hh0.le
  have hL0 : 0 ≤ L := by
    have h1 := (norm_nonneg _).trans (hL (x + h • b i₀)
      (by simp [norm_smul]) _ hx)
    rw [add_sub_cancel_left, norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs] at h1
    exact nonneg_of_mul_nonneg_left h1 hh0
  have hinv : ‖interpolationInverse b.toBasis‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    obtain ⟨v, rfl⟩ := (interpolationEquiv b.toBasis).surjective w
    have h1 : interpolationInverse b.toBasis (interpolationEquiv b.toBasis v) = v :=
      (interpolationEquiv b.toBasis).symm_apply_apply v
    have h2 : ‖interpolationEquiv b.toBasis v‖ = ‖v‖ := by
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg v), ← b.sum_sq_inner_right v]
      simp
    rw [h1, h2, one_mul]
  have key := norm_simplexGradient_sub_le (b.toBasis.isUnitSMul fun _ ↦ hh.isUnit) (Δ := |h|)
    (fun i ↦ by rw [Basis.isUnitSMul_apply]; simp [norm_smul]) hf' hL
  rw [forwardDiffGradient_eq_simplexGradient b f hh]
  refine key.trans ?_
  rw [interpolationInverse_isUnitSMul _ hh, norm_smul, norm_inv, Real.norm_eq_abs,
    mul_inv_cancel_left₀ hh0.ne']
  calc _ ≤ √(Fintype.card ι) / 2 * 1 * (L * |h|) := by gcongr
    _ = _ := by ring

end ConvexAnalysis
