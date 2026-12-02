/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Algorithms
public import ConvexAnalysis.ProxActivation
public import ConvexAnalysis.SmoothConvex
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# LASSO

The LASSO problem `min ‖A x - b‖² / 2 + μ ‖x‖₁` on `EuclideanSpace ℝ ι`, with a bounded linear map
`A` into a real Hilbert space `K` and `μ ≥ 0`, as an example of the proximal gradient method
(ISTA) and of FISTA [Beck, Example 10.38][Beck], [BeckTeboulle2009]: the smooth
part has the gradient `A† (A x - b)`, which is `‖A‖²`-Lipschitz, and the proximal operator of the
`ℓ¹` term is soft thresholding in each coordinate, so both methods have explicit iterations and
the rates of `Algorithms.lean`.

## Main definitions

* `ConvexAnalysis.softThreshold τ x = x - max (-τ) (min x τ)`: soft thresholding at level `τ`,
  `x - τ` for `x > τ`, `0` on `[-τ, τ]` and `x + τ` for `x < -τ`.

## Main statements

* `ConvexAnalysis.hasGradientAt_norm_sub_sq_div_two`: the gradient of `x ↦ ‖A x - b‖² / 2` is
  `A† (A x - b)`; it is `‖A‖²`-Lipschitz (`ConvexAnalysis.norm_adjoint_sub_le`, with
  `‖A† A‖ = ‖A‖²`, Mathlib's `ContinuousLinearMap.norm_adjoint_comp_self`), and the function is
  convex (`ConvexAnalysis.convexOn_norm_sub_sq_div_two`).
* `ConvexAnalysis.prox_mul_sum_abs`: the proximal operator of `τ ‖·‖₁`, `τ ≥ 0`, on
  `EuclideanSpace ℝ ι` is soft thresholding in each coordinate (from
  `ConvexAnalysis.prox_sum_apply_euclideanSpace` and `ConvexAnalysis.prox_const_mul_abs`);
  `ConvexAnalysis.proxGradStep_mul_sum_abs` is the proximal gradient step for `μ ‖·‖₁`.
* `ConvexAnalysis.ista_rate_lasso`: **ISTA for LASSO**,
  `x (k + 1) = S_{γ μ} (x k - γ A† (A x k - b))` with `0 < γ ≤ 1 / ‖A‖²`, satisfies
  `F (x (N + 1)) - F y ≤ ‖x 0 - y‖² / (2 γ (N + 1))` for every `y`,
  `F x = ‖A x - b‖² / 2 + μ ‖x‖₁`.
* `ConvexAnalysis.fista_rate_lasso`: **FISTA for LASSO** with the step `1 / ‖A‖²` and the
  Beck–Teboulle weights, `F (x (N + 1)) - F z ≤ 2 ‖A‖² ‖x 0 - z‖² / (N + 2)²` for every `z`.

## Implementation notes

The rates are the corollaries `ConvexAnalysis.ista_rate_coe` and
`ConvexAnalysis.fista_rate_beckTeboulle_of_mem_dom` of the general rates; the iterations are
stated with soft thresholding, and the lemma `ConvexAnalysis.proxGradStep_mul_sum_abs` identifies
them with the proximal gradient steps. The data are a bounded linear map `A` from
`EuclideanSpace ℝ ι` into any real Hilbert space `K`; for a matrix this is
`Matrix.toEuclideanCLM`. optlib's `Optlib/Algorithm/LASSO.lean` (matrices on `Fin n`, `μ > 0`,
`A ≠ 0`, the rate of the proximal gradient method with the step `1 / ‖Aᵀ A‖`) is covered; no
proof was adapted from it. Mathlib has no LASSO and no soft thresholding; the open Mathlib PR
#39168 characterizes the subgradients of `|·|` and of the `ℓ¹` norm on `Fin n → ℝ`, for the LASSO
optimality conditions, which are not stated here (searched for LASSO, soft thresholding, least
squares gradient).

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Examples 5.2, 6.8 and
  10.38, Theorems 10.21 and 10.34.
* [A. Beck, M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*][BeckTeboulle2009], SIAM J. Imaging Sci. 2 (2009), 183–202.

## Tags

LASSO, soft thresholding, ISTA, FISTA, least squares, ℓ¹ regularization, proximal gradient method
-/

@[expose] public section

open Set Filter Finset
open scoped InnerProductSpace

namespace ConvexAnalysis

/-- **Soft thresholding** at level `τ`: `x - max (-τ) (min x τ)`, that is `x - τ` for `x > τ`,
`0` on `[-τ, τ]` and `x + τ` for `x < -τ`; for `τ ≥ 0` the proximal operator of `τ |·|`
(`ConvexAnalysis.prox_const_mul_abs`). -/
def softThreshold (τ x : ℝ) : ℝ :=
  x - max (-τ) (min x τ)

section LeastSquares

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] (A : H →L[ℝ] K) (b : K)

/-- The gradient of the least squares function `x ↦ ‖A x - b‖² / 2` is `A† (A x - b)`. -/
theorem hasGradientAt_norm_sub_sq_div_two (x : H) :
    HasGradientAt (fun y ↦ ‖A y - b‖ ^ 2 / 2) (A.adjoint (A x - b)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (((A.hasFDerivAt (x := x)).sub_const b).norm_sq).mul_const (2⁻¹ : ℝ)
  convert h using 1
  · funext y
    ring
  ext v
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- The gradient `A† (A x - b)` of `x ↦ ‖A x - b‖² / 2` is `‖A‖²`-Lipschitz, with
`‖A‖² = ‖A† A‖` (Mathlib's `ContinuousLinearMap.norm_adjoint_comp_self`),
[Beck, Example 5.2][Beck]. -/
theorem norm_adjoint_sub_le (x y : H) :
    ‖A.adjoint (A x - b) - A.adjoint (A y - b)‖ ≤ ‖A‖ ^ 2 * ‖x - y‖ := by
  have e : A.adjoint (A x - b) - A.adjoint (A y - b) = (A.adjoint ∘L A) (x - y) := by
    simp [map_sub]
  rw [e, sq, ← ContinuousLinearMap.norm_adjoint_comp_self]
  exact (A.adjoint ∘L A).le_opNorm (x - y)

/-- The least squares function `x ↦ ‖A x - b‖² / 2` is convex. -/
theorem convexOn_norm_sub_sq_div_two : ConvexOn ℝ univ fun y ↦ ‖A y - b‖ ^ 2 / 2 := by
  refine convexOn_of_inner_sub_sub_nonneg convex_univ
    (fun x _ ↦ hasGradientAt_norm_sub_sq_div_two A b x) fun x _ y _ ↦ ?_
  have e : A.adjoint (A x - b) - A.adjoint (A y - b) = A.adjoint (A (x - y)) := by
    simp [map_sub]
  rw [e, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  positivity

end LeastSquares

section L1

variable {ι : Type*} [Fintype ι]

/-- `τ |·|` as an `EReal`-valued function on `ℝ`, `τ ≥ 0`, is proper, lower semicontinuous and
convex. -/
private theorem const_mul_abs_props {τ : ℝ} (hτ : 0 ≤ τ) :
    ConvexFun (fun ξ : ℝ ↦ ((τ * |ξ| : ℝ) : EReal)) ∧
      LowerSemicontinuous (fun ξ : ℝ ↦ ((τ * |ξ| : ℝ) : EReal)) ∧
      IsProper (fun ξ : ℝ ↦ ((τ * |ξ| : ℝ) : EReal)) := by
  refine ⟨convexFun_coe_iff.2 ?_, (continuous_coe_real_ereal.comp
    (continuous_const.mul continuous_abs)).lowerSemicontinuous,
    ⟨fun _ ↦ EReal.bot_lt_coe _, 0, EReal.coe_lt_top _⟩⟩
  simpa [Real.norm_eq_abs, smul_eq_mul] using
    (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).smul hτ

/-- The **proximal operator of `τ ‖·‖₁`**, `τ ≥ 0`, on `EuclideanSpace ℝ ι` is soft thresholding
in each coordinate [Beck, Example 6.8][Beck]: `prox_{τ ‖·‖₁} x = (S_τ (x i))_i`. -/
theorem prox_mul_sum_abs {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ ι) :
    prox (fun y : EuclideanSpace ℝ ι ↦ ((τ * ∑ i, |y i| : ℝ) : EReal)) x =
      WithLp.toLp 2 fun i ↦ softThreshold τ (x i) := by
  have e : (fun y : EuclideanSpace ℝ ι ↦ ((τ * ∑ i, |y i| : ℝ) : EReal)) =
      fun y ↦ ∑ i, (fun ξ : ℝ ↦ ((τ * |ξ| : ℝ) : EReal)) (y i) := by
    funext y
    rw [mul_sum, EReal.coe_finsetSum]
  obtain ⟨hc, hl, hp⟩ := const_mul_abs_props hτ
  rw [e, prox_sum_apply_euclideanSpace (fun _ ↦ hc) (fun _ ↦ hl) (fun _ ↦ hp)]
  simp only [separableActivation, prox_const_mul_abs hτ, softThreshold]

/-- The **proximal gradient step for `μ ‖·‖₁`**, `γ, μ ≥ 0`: `prox_{γ μ ‖·‖₁} (x - γ f' x)` is soft
thresholding at level `γ μ` in each coordinate. -/
theorem proxGradStep_mul_sum_abs {γ μ : ℝ} (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (f' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    proxGradStep f' (fun y ↦ ((μ * ∑ i, |y i| : ℝ) : EReal)) γ x =
      WithLp.toLp 2 fun i ↦ softThreshold (γ * μ) ((x - γ • f' x) i) := by
  have e : (fun y : EuclideanSpace ℝ ι ↦ (γ : EReal) * ((μ * ∑ i, |y i| : ℝ) : EReal)) =
      fun y ↦ ((γ * μ * ∑ i, |y i| : ℝ) : EReal) := by
    funext y
    rw [← EReal.coe_mul, mul_assoc]
  rw [proxGradStep, e, prox_mul_sum_abs (mul_nonneg hγ hμ)]

/-- `μ ‖·‖₁`, `μ ≥ 0`, is convex on `EuclideanSpace ℝ ι`. -/
theorem convexOn_mul_sum_abs {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ univ fun y : EuclideanSpace ℝ ι ↦ μ * ∑ i, |y i| := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  calc μ * ∑ i, |a * x i + b * y i| ≤ μ * ∑ i, (a * |x i| + b * |y i|) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (abs_add_le _ _).trans_eq
          (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])) hμ
    _ = a * (μ * ∑ i, |x i|) + b * (μ * ∑ i, |y i|) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        ring

/-- `μ ‖·‖₁` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_mul_sum_abs (μ : ℝ) :
    Continuous fun y : EuclideanSpace ℝ ι ↦ μ * ∑ i, |y i| :=
  continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    continuous_abs.comp (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous)

end L1

section Rates

variable {ι K : Type*} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K] (A : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {μ : ℝ}

/-- **ISTA for LASSO** [Beck, Theorem 10.21][Beck] for `F x = ‖A x - b‖² / 2 + μ ‖x‖₁`, `μ ≥ 0`:
the iteration `x (k + 1) = S_{γ μ} (x k - γ A† (A x k - b))` (soft thresholding in each
coordinate) with a step `0 < γ ≤ 1 / ‖A‖²` satisfies
`F (x (N + 1)) - F y ≤ ‖x 0 - y‖² / (2 γ (N + 1))` for every `y`. -/
theorem ista_rate_lasso (hμ : 0 ≤ μ) {γ : ℝ} (hγ : 0 < γ) (hγA : γ * ‖A‖ ^ 2 ≤ 1)
    {x : ℕ → EuclideanSpace ℝ ι}
    (hx : ∀ k, x (k + 1) = WithLp.toLp 2 fun i ↦
      softThreshold (γ * μ) ((x k - γ • A.adjoint (A (x k) - b)) i))
    (y : EuclideanSpace ℝ ι) (N : ℕ) :
    ‖A (x (N + 1)) - b‖ ^ 2 / 2 + μ * ∑ i, |x (N + 1) i| -
        (‖A y - b‖ ^ 2 / 2 + μ * ∑ i, |y i|) ≤ ‖x 0 - y‖ ^ 2 / (2 * γ * (N + 1)) := by
  have hx' : ∀ k, x (k + 1) = proxGradStep (fun y ↦ A.adjoint (A y - b))
      (fun z ↦ ((μ * ∑ i, |z i| : ℝ) : EReal)) γ (x k) := fun k ↦ by
    rw [proxGradStep_mul_sum_abs hγ.le hμ]
    exact hx k
  exact ista_rate_coe (convexOn_norm_sub_sq_div_two A b) (hasGradientAt_norm_sub_sq_div_two A b)
    (norm_adjoint_sub_le A b) (convexOn_mul_sum_abs hμ)
    (continuous_mul_sum_abs μ).lowerSemicontinuous hγ hγA hx' y N

/-- **FISTA for LASSO** [Beck, Theorem 10.34][Beck], [BeckTeboulle2009] for
`F x = ‖A x - b‖² / 2 + μ ‖x‖₁`, `μ ≥ 0`, `A ≠ 0`: with `L = ‖A‖²`, `y 0 = x 0`,
`x (k + 1) = S_{μ / L} (y k - A† (A y k - b) / L)` and
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) (x (k + 1) - x k)` with the Beck–Teboulle
weights, `F (x (N + 1)) - F z ≤ 2 ‖A‖² ‖x 0 - z‖² / (N + 2)²` for every `z`. -/
theorem fista_rate_lasso (hA : A ≠ 0) (hμ : 0 ≤ μ) {x y : ℕ → EuclideanSpace ℝ ι} {t : ℕ → ℝ}
    (ht0 : t 0 = 1) (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = WithLp.toLp 2 fun i ↦
      softThreshold ((‖A‖ ^ 2)⁻¹ * μ) ((y k - (‖A‖ ^ 2)⁻¹ • A.adjoint (A (y k) - b)) i))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    (z : EuclideanSpace ℝ ι) (N : ℕ) :
    ‖A (x (N + 1)) - b‖ ^ 2 / 2 + μ * ∑ i, |x (N + 1) i| -
        (‖A z - b‖ ^ 2 / 2 + μ * ∑ i, |z i|) ≤
      2 * ‖A‖ ^ 2 * ‖x 0 - z‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  have hL0 : 0 < ‖A‖ ^ 2 := pow_pos (norm_pos_iff.2 hA) 2
  have hg := convexOn_mul_sum_abs (ι := ι) hμ
  have hgc := continuous_mul_sum_abs (ι := ι) μ
  have hglsc : LowerSemicontinuous fun y : EuclideanSpace ℝ ι ↦ ((μ * ∑ i, |y i| : ℝ) : EReal) :=
    (continuous_coe_real_ereal.comp hgc).lowerSemicontinuous
  have hgp : IsProper fun y : EuclideanSpace ℝ ι ↦ ((μ * ∑ i, |y i| : ℝ) : EReal) :=
    ⟨fun _ ↦ EReal.bot_lt_coe _, z, EReal.coe_lt_top _⟩
  have hx' : ∀ k, x (k + 1) = proxGradStep (fun y ↦ A.adjoint (A y - b))
      (fun z ↦ ((μ * ∑ i, |z i| : ℝ) : EReal)) (‖A‖ ^ 2)⁻¹ (y k) := fun k ↦ by
    rw [proxGradStep_mul_sum_abs (inv_nonneg.2 hL0.le) hμ]
    exact hx k
  obtain ⟨r, hr, h⟩ := fista_rate_beckTeboulle_of_mem_dom (convexOn_norm_sub_sq_div_two A b)
    (hasGradientAt_norm_sub_sq_div_two A b) hL0 (norm_adjoint_sub_le A b)
    (convexFun_coe_iff.2 hg) hglsc hgp ht0 ht hy0 hx' hy (z := z) rfl N
  rw [EReal.coe_eq_coe_iff.1 hr]
  exact h

end Rates

end ConvexAnalysis
