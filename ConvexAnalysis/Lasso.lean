/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Cocoercive
public import ConvexAnalysis.ProxActivation
public import ConvexAnalysis.SmoothConvex
public import ConvexAnalysis.StronglyConvexFista
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# LASSO

The LASSO problem `min ‖A x - b‖² / 2 + μ ‖x‖₁` on `EuclideanSpace ℝ ι`, with a bounded linear map
`A` into a real Hilbert space `K` and `μ ≥ 0`, as an example of the proximal gradient method
(ISTA) and of FISTA [Beck, Example 10.38][Beck], [BeckTeboulle2009]: the smooth
part has the gradient `A† (A x - b)`, which is `‖A‖²`-Lipschitz, and the proximal operator of the
`ℓ¹` term is soft thresholding in each coordinate, so both methods have explicit iterations and
the rates of `Algorithms.lean`.

## Main statements

* `ConvexAnalysis.hasGradientAt_norm_sub_sq_div_two`: the gradient of `x ↦ ‖A x - b‖² / 2` is
  `A† (A x - b)`; it is `‖A‖²`-Lipschitz (`ConvexAnalysis.norm_adjoint_apply_sub_sub_le`, with
  `‖A† A‖ = ‖A‖²`, Mathlib's `ContinuousLinearMap.norm_adjoint_comp_self`), and the function is
  convex (`ConvexAnalysis.convexOn_norm_sub_sq_div_two`), and `m`-strongly convex if
  `m ‖v‖² ≤ ‖A v‖²` (`ConvexAnalysis.strongConvexOn_norm_sub_sq_div_two`).
* `ConvexAnalysis.prox_mul_sum_abs`: the proximal operator of `τ ‖·‖₁`, `τ ≥ 0`, on
  `EuclideanSpace ℝ ι` is soft thresholding `ConvexAnalysis.softThreshold` (defined in
  `ProxActivation.lean`) in each coordinate (from
  `ConvexAnalysis.prox_sum_apply_euclideanSpace` and `ConvexAnalysis.prox_const_mul_abs`), with a
  step size `ConvexAnalysis.prox_const_mul_mul_sum_abs`;
  `ConvexAnalysis.proxGradStep_mul_sum_abs` is the proximal gradient step for `μ ‖·‖₁`, and
  `ConvexAnalysis.mul_sum_abs_sub_le` its Lipschitz constant `μ √(card ι)`.
* `ConvexAnalysis.hasSubgradientAt_mul_sum_abs_iff`: the subgradients of `μ ‖·‖₁`, and
  `ConvexAnalysis.isMinOn_lasso_iff`: the **optimality condition** `|u i| ≤ μ`,
  `u i * x i = μ |x i|` for `u = A† (b - A x)`.
* `ConvexAnalysis.adjoint_toEuclideanLin_apply`, `ConvexAnalysis.norm_toEuclideanLin_sq_le`: for a
  matrix `A` the adjoint is `Aᵀ`, and `‖A‖²` is at most the sum of the squares of the entries.
* `ConvexAnalysis.ista_rate_lasso`: **ISTA for LASSO**,
  `x (k + 1) = S_{γ μ} (x k - γ A† (A x k - b))` with `0 < γ ≤ 1 / ‖A‖²`, satisfies
  `F (x (N + 1)) - F y ≤ ‖x 0 - y‖² / (2 γ (N + 1))` for every `y`,
  `F x = ‖A x - b‖² / 2 + μ ‖x‖₁`.
* `ConvexAnalysis.fista_rate_lasso`: **FISTA for LASSO** with a step `1 / L`, `L ≥ ‖A‖²`, `L > 0`,
  and the Beck–Teboulle weights, `F (x (N + 1)) - F z ≤ 2 L ‖x 0 - z‖² / (N + 2)²` for every
  `z`.
* `ConvexAnalysis.vfista_rate_lasso`: **V-FISTA for LASSO**, if `m ‖v‖² ≤ ‖A v‖²` for all `v`,
  `m > 0`: the linear rate with the factor `1 - √(m / L)`.

## Implementation notes

The rates are the corollaries `ConvexAnalysis.ista_rate_coe` and
`ConvexAnalysis.fista_rate_beckTeboulle_of_mem_dom` of the general rates, and
`ConvexAnalysis.vfista_sub_le`; the iterations are stated with soft thresholding, and the lemma
`ConvexAnalysis.proxGradStep_mul_sum_abs` identifies them with the proximal gradient steps. The data
are a bounded linear map `A` from `EuclideanSpace ℝ ι` into any real Hilbert space `K`; for an
`m × n` matrix `M` this is `LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)`. optlib's
`Optlib/Algorithm/LASSO.lean` (matrices on `Fin n`, `μ > 0`, `A ≠ 0`, the rate of the proximal
gradient method with the step `1 / ‖Aᵀ A‖`) is covered; no proof was adapted from it. Mathlib has no
LASSO and no soft thresholding; the open Mathlib PR #39168 characterizes the subgradients of `|·|`
and of the `ℓ¹` norm on `Fin n → ℝ`, for the LASSO optimality conditions (searched for LASSO, soft
thresholding, least squares gradient). The bound of the `ℓ²` operator norm of a matrix by its
Frobenius norm is Mathlib's.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Examples 5.2, 6.8 and
  10.38, Theorems 10.21, 10.34 and 10.42.
* [A. Beck, M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*][BeckTeboulle2009], SIAM J. Imaging Sci. 2 (2009), 183–202.

## Tags

LASSO, soft thresholding, ISTA, FISTA, least squares, ℓ¹ regularization, proximal gradient method
-/

@[expose] public section

open Set Filter Finset Matrix
open scoped InnerProductSpace

namespace ConvexAnalysis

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
theorem norm_adjoint_apply_sub_sub_le (x y : H) :
    ‖A.adjoint (A x - b) - A.adjoint (A y - b)‖ ≤ ‖A‖ ^ 2 * ‖x - y‖ := by
  have e : A.adjoint (A x - b) - A.adjoint (A y - b) = (A.adjoint ∘L A) (x - y) := by
    simp [map_sub]
  rw [e, sq, ← ContinuousLinearMap.norm_adjoint_comp_self]
  exact (A.adjoint ∘L A).le_opNorm (x - y)

/-- `x ↦ ‖A x - b‖² / 2` is `m`-strongly convex if `m ‖v‖² ≤ ‖A v‖²` for all `v`. For a matrix `A`,
the best `m` is the least eigenvalue of `Aᵀ A`. -/
theorem strongConvexOn_norm_sub_sq_div_two {m : ℝ} (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2) :
    StrongConvexOn univ m fun y ↦ ‖A y - b‖ ^ 2 / 2 := by
  refine strongConvexOn_of_mul_norm_sub_sq_le_inner convex_univ
    (fun x _ ↦ HasGradientAt.hasGradientWithinAt (hasGradientAt_norm_sub_sq_div_two A b x))
    fun x _ y _ ↦ ?_
  have e : A.adjoint (A x - b) - A.adjoint (A y - b) = A.adjoint (A (x - y)) := by
    simp [map_sub]
  rw [e, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  exact hm _

/-- The least squares function `x ↦ ‖A x - b‖² / 2` is convex. -/
theorem convexOn_norm_sub_sq_div_two : ConvexOn ℝ univ fun y ↦ ‖A y - b‖ ^ 2 / 2 :=
  strongConvexOn_zero.1 (strongConvexOn_norm_sub_sq_div_two A b fun v ↦ by simp)

end LeastSquares

section L1

variable {ι : Type*} [Fintype ι]

/-- `τ |·|` as an `EReal`-valued function on `ℝ`, `τ ≥ 0`, is proper, lower semicontinuous and
convex. -/
private theorem const_mul_abs_props {τ : ℝ} (hτ : 0 ≤ τ) :
    ConvexFun (fun ξ : ℝ ↦ ((τ * |ξ| : ℝ) : EReal)) ∧
      LowerSemicontinuous (fun ξ : ℝ ↦ ((τ * |ξ| : ℝ) : EReal)) ∧
      IsProper (fun ξ : ℝ ↦ ((τ * |ξ| : ℝ) : EReal)) := by
  refine ⟨convexFun_coe_iff.2 ?_, Continuous.lowerSemicontinuous_coe
    (continuous_const.mul continuous_abs), isProper_coe _⟩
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
  simp only [separableActivation, prox_const_mul_abs hτ]

/-- `ConvexAnalysis.prox_mul_sum_abs` with a step size: `prox_{γ (μ ‖·‖₁)}` is soft thresholding at
level `γ μ` in each coordinate, `γ, μ ≥ 0`. -/
theorem prox_const_mul_mul_sum_abs {γ μ : ℝ} (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ ι) :
    prox (fun y : EuclideanSpace ℝ ι ↦ (γ : EReal) * ((μ * ∑ i, |y i| : ℝ) : EReal)) x =
      WithLp.toLp 2 fun i ↦ softThreshold (γ * μ) (x i) := by
  simp only [← prox_mul_sum_abs (mul_nonneg hγ hμ), ← EReal.coe_mul, mul_assoc]

/-- The **proximal gradient step for `μ ‖·‖₁`**, `γ, μ ≥ 0`: `prox_{γ μ ‖·‖₁} (x - γ f' x)` is soft
thresholding at level `γ μ` in each coordinate. -/
theorem proxGradStep_mul_sum_abs {γ μ : ℝ} (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (f' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    proxGradStep f' (fun y ↦ ((μ * ∑ i, |y i| : ℝ) : EReal)) γ x =
      WithLp.toLp 2 fun i ↦ softThreshold (γ * μ) ((x - γ • f' x) i) := by
  rw [proxGradStep, prox_const_mul_mul_sum_abs hγ hμ]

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

/-- `μ ‖·‖₁`, `μ ≥ 0`, is Lipschitz for the Euclidean norm with the constant `μ √(card ι)`. -/
theorem mul_sum_abs_sub_le {μ : ℝ} (hμ : 0 ≤ μ) (x y : EuclideanSpace ℝ ι) :
    μ * ∑ i, |x i| - μ * ∑ i, |y i| ≤ μ * √(Fintype.card ι) * ‖x - y‖ := by
  rw [← mul_sub, ← sum_sub_distrib, mul_assoc, EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ ↦ abs_sub_abs_le_abs_sub (x i) (y i)).trans
    (Real.le_sqrt_of_sq_le ?_)) hμ
  simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ |x i - y i|)

/-- `μ ‖·‖₁` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_mul_sum_abs (μ : ℝ) :
    Continuous fun y : EuclideanSpace ℝ ι ↦ μ * ∑ i, |y i| :=
  continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    continuous_abs.comp (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous)

/-- The **subgradients of `μ ‖·‖₁`** on `EuclideanSpace ℝ ι` at `x` are the `u` with `|u i| ≤ μ` and
`u i * x i = μ |x i|` for every `i`: `u i = μ` where `x i > 0`, `u i = -μ` where `x i < 0`, and
`u i ∈ [-μ, μ]` where `x i = 0`. -/
theorem hasSubgradientAt_mul_sum_abs_iff {μ : ℝ} {u x : EuclideanSpace ℝ ι} :
    HasSubgradientAt (fun y : EuclideanSpace ℝ ι ↦ ((μ * ∑ i, |y i| : ℝ) : EReal)) u x ↔
      ∀ i, |u i| ≤ μ ∧ u i * x i = μ * |x i| := by
  classical
  have key : ∀ y : EuclideanSpace ℝ ι, μ * ∑ i, |y i| - (μ * ∑ i, |x i| + ⟪y - x, u⟫_ℝ) =
      ∑ i, (μ * |y i| - (μ * |x i| + (y i - x i) * u i)) := fun y ↦ by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, PiLp.inner_apply]
    congr 2
    exact sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [hasSubgradientAt_coe_iff]
  constructor
  · intro h i
    have h1 : ∀ s : ℝ, μ * |x i| + (s - x i) * u i ≤ μ * |s| := fun s ↦ by
      have h2 := sub_nonneg.2 (h (WithLp.toLp 2 (Function.update x.ofLp i s)))
      rw [key, sum_eq_single i (fun j _ hj ↦ by simp [Function.update_of_ne hj]) (by simp)] at h2
      simpa using h2
    have h0 := h1 0
    have h2 := h1 (2 * x i)
    rw [abs_mul, abs_two] at h2
    rw [abs_zero] at h0
    have he : u i * x i = μ * |x i| := by linarith
    have hp := h1 1
    have hm := h1 (-1)
    rw [abs_one] at hp
    rw [abs_neg, abs_one] at hm
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, he⟩
  · intro h y
    rw [← sub_nonneg, key]
    refine sum_nonneg fun i _ ↦ ?_
    have h1 : y i * u i ≤ μ * |y i| := by
      calc y i * u i ≤ |y i| * |u i| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ |y i| * μ := mul_le_mul_of_nonneg_left (h i).1 (abs_nonneg _)
        _ = μ * |y i| := mul_comm _ _
    linarith [(h i).2]

end L1

section Optimality

variable {ι K : Type*} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K] (A : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {μ : ℝ}

/-- The **optimality condition for LASSO**: for `μ ≥ 0`, `x` minimizes
`‖A y - b‖² / 2 + μ ‖y‖₁` iff the correlations `u = A† (b - A x)` with the residual satisfy
`|u i| ≤ μ` and `u i * x i = μ |x i|` for every `i`. -/
theorem isMinOn_lasso_iff (hμ : 0 ≤ μ) {x : EuclideanSpace ℝ ι} :
    IsMinOn (fun y ↦ ‖A y - b‖ ^ 2 / 2 + μ * ∑ i, |y i|) univ x ↔
      ∀ i, |A.adjoint (b - A x) i| ≤ μ ∧ A.adjoint (b - A x) i * x i = μ * |x i| := by
  rw [← hasSubgradientAt_mul_sum_abs_iff, ← neg_sub (A x) b, map_neg,
    hasSubgradientAt_neg_iff_isMinOn (f' := fun y ↦ A.adjoint (A y - b))
      (convexOn_norm_sub_sq_div_two A b) (hasGradientAt_norm_sub_sq_div_two A b x)
      (convexFun_coe_iff.2 (convexOn_mul_sum_abs hμ))
      (isProper_coe _)]
  simp only [isMinOn_iff, ← EReal.coe_add, EReal.coe_le_coe_iff]

end Optimality

section MatrixData

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The adjoint of the map `x ↦ A x` of a real matrix `A` between Euclidean spaces is
`y ↦ Aᵀ y`. -/
theorem adjoint_toEuclideanLin_apply [DecidableEq m] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    (LinearMap.toContinuousLinearMap (toEuclideanLin A)).adjoint y =
      WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp) := by
  rw [← LinearMap.adjoint_toContinuousLinearMap, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial]
  rfl

/-- The square of the operator norm of a real matrix between Euclidean spaces is at most the sum of
the squares of its entries (its squared Frobenius norm). This is Mathlib's
`Matrix.l2_opNorm_le_frobenius_norm` without its scoped matrix norms. It gives a step size for
`ConvexAnalysis.ista_rate_lasso` and `ConvexAnalysis.fista_rate_lasso`. -/
theorem norm_toEuclideanLin_sq_le (A : Matrix m n ℝ) :
    ‖LinearMap.toContinuousLinearMap (toEuclideanLin A)‖ ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
  have h0 : 0 ≤ ∑ i, ∑ j, A i j ^ 2 := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have h : ‖LinearMap.toContinuousLinearMap (toEuclideanLin A)‖ ≤ _ := A.l2_opNorm_le_frobenius_norm
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow] at h
  rw [← Real.le_sqrt (norm_nonneg _) h0]
  simpa using h

end MatrixData

section Rates

variable {ι K : Type*} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K] (A : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {μ : ℝ}

/-- **ISTA for LASSO** [Beck, Theorem 10.21][Beck] for `F x = ‖A x - b‖² / 2 + μ ‖x‖₁`, `μ ≥ 0`:
the iteration `x (k + 1) = S_{γ μ} (x k - γ A† (A x k - b))` (soft thresholding in each
coordinate) with a step `γ > 0`, `γ ‖A‖² ≤ 1`, satisfies
`F (x (N + 1)) - F y ≤ ‖x 0 - y‖² / (2 γ (N + 1))` for every `y`. The step condition allows
`A = 0`, where every `γ > 0` is admissible. -/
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
    (norm_adjoint_apply_sub_sub_le A b) (convexOn_mul_sum_abs hμ)
    (continuous_mul_sum_abs μ).lowerSemicontinuous hγ hγA hx' y N

/-- **FISTA for LASSO** [Beck, Theorem 10.34][Beck], [BeckTeboulle2009] for
`F x = ‖A x - b‖² / 2 + μ ‖x‖₁`, `μ ≥ 0`: with a constant `L > 0`, `L ≥ ‖A‖²` (Beck:
`L = ‖A‖²`), `y 0 = x 0`, `x (k + 1) = S_{μ / L} (y k - A† (A y k - b) / L)` and
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) (x (k + 1) - x k)` with the Beck–Teboulle
weights, `F (x (N + 1)) - F z ≤ 2 L ‖x 0 - z‖² / (N + 2)²` for every `z`. -/
theorem fista_rate_lasso (hμ : 0 ≤ μ) {L : ℝ} (hL0 : 0 < L) (hAL : ‖A‖ ^ 2 ≤ L)
    {x y : ℕ → EuclideanSpace ℝ ι} {t : ℕ → ℝ}
    (ht0 : t 0 = 1) (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = WithLp.toLp 2 fun i ↦
      softThreshold (L⁻¹ * μ) ((y k - L⁻¹ • A.adjoint (A (y k) - b)) i))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    (z : EuclideanSpace ℝ ι) (N : ℕ) :
    ‖A (x (N + 1)) - b‖ ^ 2 / 2 + μ * ∑ i, |x (N + 1) i| -
        (‖A z - b‖ ^ 2 / 2 + μ * ∑ i, |z i|) ≤
      2 * L * ‖x 0 - z‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  have hg := convexOn_mul_sum_abs (ι := ι) hμ
  have hgc := continuous_mul_sum_abs (ι := ι) μ
  have hglsc : LowerSemicontinuous fun y : EuclideanSpace ℝ ι ↦ ((μ * ∑ i, |y i| : ℝ) : EReal) :=
    (Continuous.lowerSemicontinuous_coe hgc)
  have hgp : IsProper fun y : EuclideanSpace ℝ ι ↦ ((μ * ∑ i, |y i| : ℝ) : EReal) :=
    (isProper_coe _)
  have hx' : ∀ k, x (k + 1) = proxGradStep (fun y ↦ A.adjoint (A y - b))
      (fun z ↦ ((μ * ∑ i, |z i| : ℝ) : EReal)) L⁻¹ (y k) := fun k ↦ by
    rw [proxGradStep_mul_sum_abs (inv_nonneg.2 hL0.le) hμ]
    exact hx k
  have hLip : ∀ u v, ‖A.adjoint (A u - b) - A.adjoint (A v - b)‖ ≤ L * ‖u - v‖ := fun u v ↦
    (norm_adjoint_apply_sub_sub_le A b u v).trans
      (mul_le_mul_of_nonneg_right hAL (norm_nonneg _))
  obtain ⟨r, hr, h⟩ := fista_rate_beckTeboulle_of_mem_dom (convexOn_norm_sub_sq_div_two A b)
    (hasGradientAt_norm_sub_sq_div_two A b) hL0 hLip
    (convexFun_coe_iff.2 hg) hglsc hgp ht0 ht hy0 hx' hy (z := z) rfl N
  rw [EReal.coe_eq_coe_iff.1 hr]
  exact h

/-- **V-FISTA for LASSO**, a special case of [Beck, Theorem 10.42][Beck], for
`F x = ‖A x - b‖² / 2 + μ ‖x‖₁`, `μ ≥ 0`: if `m ‖v‖² ≤ ‖A v‖²` for all `v`, `0 < m ≤ L` and
`‖A‖² ≤ L`, then `y 0 = x 0`, `x (k + 1) = S_{μ / L} (y k - A† (A y k - b) / L)` and
`y (k + 1) = x (k + 1) + β (x (k + 1) - x k)` with `β = (1 - √(m / L)) / (1 + √(m / L))` give
`F (x k) - F z ≤ (1 - √(m / L))ᵏ (F (x 0) - F z + m / 2 ‖x 0 - z‖²)` for every `z`. -/
theorem vfista_rate_lasso (hμ : 0 ≤ μ) {m L : ℝ} (hm0 : 0 < m) (hmL : m ≤ L) (hAL : ‖A‖ ^ 2 ≤ L)
    (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2) {x y : ℕ → EuclideanSpace ℝ ι} (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = WithLp.toLp 2 fun i ↦
      softThreshold (L⁻¹ * μ) ((y k - L⁻¹ • A.adjoint (A (y k) - b)) i))
    (hy : ∀ k, y (k + 1) = x (k + 1) +
      ((1 - √(m / L)) / (1 + √(m / L))) • (x (k + 1) - x k))
    (z : EuclideanSpace ℝ ι) (k : ℕ) :
    ‖A (x k) - b‖ ^ 2 / 2 + μ * ∑ i, |x k i| - (‖A z - b‖ ^ 2 / 2 + μ * ∑ i, |z i|) ≤
      (1 - √(m / L)) ^ k * (‖A (x 0) - b‖ ^ 2 / 2 + μ * ∑ i, |x 0 i| -
        (‖A z - b‖ ^ 2 / 2 + μ * ∑ i, |z i|) + m / 2 * ‖x 0 - z‖ ^ 2) := by
  have hx' : ∀ k, x (k + 1) = proxGradStep (fun y ↦ A.adjoint (A y - b))
      (fun z ↦ ((μ * ∑ i, |z i| : ℝ) : EReal)) L⁻¹ (y k) := fun k ↦ by
    rw [proxGradStep_mul_sum_abs (inv_nonneg.2 (hm0.le.trans hmL)) hμ]
    exact hx k
  have hLip : ∀ u v, ‖A.adjoint (A u - b) - A.adjoint (A v - b)‖ ≤ L * ‖u - v‖ := fun u v ↦
    (norm_adjoint_apply_sub_sub_le A b u v).trans
      (mul_le_mul_of_nonneg_right hAL (norm_nonneg _))
  obtain ⟨r, hr, h⟩ := vfista_sub_le (f := fun y ↦ ‖A y - b‖ ^ 2 / 2)
    (f' := fun y ↦ A.adjoint (A y - b)) (r₀ := μ * ∑ i, |x 0 i|) (s := μ * ∑ i, |z i|)
    (strongConvexOn_norm_sub_sq_div_two A b hm) (hasGradientAt_norm_sub_sq_div_two A b) hLip
    (convexFun_coe_iff.2 (convexOn_mul_sum_abs hμ))
    (Continuous.lowerSemicontinuous_coe (continuous_mul_sum_abs μ)) (isProper_coe _) hm0 hmL hy0
    hx' hy rfl (z := z) rfl k
  rw [EReal.coe_eq_coe_iff.1 hr]
  exact h

end Rates

end ConvexAnalysis
