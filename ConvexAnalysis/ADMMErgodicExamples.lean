/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ADMMErgodic
public import ConvexAnalysis.Lasso
public import ConvexAnalysis.SingularValueFunctionExamples

/-!
# Applications of the ergodic rate of the proximal ADMM

Two problems of the form `min f x + g (A x - c)` with a Lipschitz `g`, for which the proximal ADMM
of `ConvexAnalysis/ADMMErgodic.lean` has explicit steps and
`ConvexAnalysis.IsProxADMMRun.average_comp_le_of_lipschitz` gives an explicit rate at feasible
points, against every comparison point and without a multiplier.

## Main definitions

* `ConvexAnalysis.leastSquaresProx T D ρ α`: the operator `α id - T† T - ρ D† D`.

## Main statements

* `ConvexAnalysis.isProxADMMRun_leastSquares_add_l1`: for `min ‖T x - b‖² / 2 + τ ‖D x‖₁`, an
  iteration with one gradient-like step, one soft thresholding and one multiplier step is a run of
  the proximal ADMM with `P = α id - T† T - ρ D† D`, `Q = 0`.
  `ConvexAnalysis.leastSquares_add_l1_average_sub_le`: **its rate** for `α ≥ ‖T‖² + ρ ‖D‖²`;
  `ConvexAnalysis.leastSquares_add_l1_average_sub_le_of_start`: the short form
  `(α ‖u - x 0‖² + κ τ² / ρ) / (2 (N + 1))` for `z 0 = D x 0`, `y 0 = 0`.
* `ConvexAnalysis.nuclearNorm_add_l1_average_sub_le`: **the rate of ADMM for a low-rank plus sparse
  decomposition**, `min ‖X‖_* + τ ∑ |X i j - M i j|`, on real matrices with the Frobenius norm.
* `ConvexAnalysis.prox_mul_sum_abs_entries`: the proximal operator of the entrywise `ℓ¹` norm of
  matrices thresholds the entries.

## Implementation notes

[Beck, Example 15.5][Beck] treats `D = id` with two forms of ADMM, one of which solves a linear
system in each step, and with linearized forms. The operator `P = α id - T† T - ρ D† D` cancels both
quadratic terms of the first step at once, so no linear system occurs for any `D`. The Lipschitz
constant of `τ ‖·‖₁` for the Euclidean norm is `τ √κ`, where `κ` is the number of rows.

The low-rank plus sparse problem is the principal component pursuit of
[Candès–Li–Ma–Wright][CandesLiMaWright2011]. The second block is `Z = X - M`, the negative of the
sparse part, and the splitting has `A = id`, `B = -id`, so both steps are proximal without extra
terms.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapter 15.
* [E. J. Candès, X. Li, Y. Ma, J. Wright, *Robust principal component
  analysis?*][CandesLiMaWright2011], J. ACM 58 (2011), no. 3, Article 11.

## Tags

ADMM, proximal ADMM, ergodic convergence, generalized LASSO, total variation, soft thresholding,
nuclear norm, robust principal component analysis
-/

@[expose] public section

open Set Finset
open scoped InnerProductSpace InnerProduct

namespace ConvexAnalysis

/-- The sum of the absolute values of finitely many numbers is Lipschitz for the Euclidean norm with
the constant `√(card ι)`. -/
private theorem mul_sum_abs_sub_le {ι : Type*} [Fintype ι] {τ : ℝ} (hτ : 0 ≤ τ) (a b : ι → ℝ) :
    τ * ∑ i, |a i| - τ * ∑ i, |b i| ≤ τ * √(Fintype.card ι) * √(∑ i, (a i - b i) ^ 2) := by
  rw [← mul_sub, ← sum_sub_distrib, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ ↦ abs_sub_abs_le_abs_sub (a i) (b i)).trans
    (Real.le_sqrt_of_sq_le ?_)) hτ
  simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ |a i - b i|)

/-! ### Least squares with an `ℓ¹` term composed with a linear map -/

section AnalysisLasso

variable {H E κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype κ]
  {T : H →L[ℝ] E} {b : E} {D : H →L[ℝ] EuclideanSpace ℝ κ} {τ ρ α : ℝ}
  {x : ℕ → H} {z y : ℕ → EuclideanSpace ℝ κ}

/-- The proximal operator `α id - T† T - ρ D† D` that makes the `x`-step for
`‖T x - b‖² / 2 + τ ‖D x‖₁` explicit. -/
noncomputable def leastSquaresProx (T : H →L[ℝ] E) (D : H →L[ℝ] EuclideanSpace ℝ κ) (ρ α : ℝ) :
    H →L[ℝ] H :=
  linearizedProx D ρ α - (T†) ∘L T

/-- `⟪(α id - T† T - ρ D† D) u, u⟫ = α ‖u‖² - ρ ‖D u‖² - ‖T u‖²`. -/
theorem inner_leastSquaresProx_self (u : H) :
    ⟪leastSquaresProx T D ρ α u, u⟫_ℝ = α * ‖u‖ ^ 2 - ρ * ‖D u‖ ^ 2 - ‖T u‖ ^ 2 := by
  simp [leastSquaresProx, inner_sub_left, inner_linearizedProx_self,
    ContinuousLinearMap.adjoint_inner_left]

/-- `α id - T† T - ρ D† D` is positive semidefinite for `ρ ≥ 0` and `α ≥ ‖T‖² + ρ ‖D‖²`. -/
theorem isPositive_leastSquaresProx (hρ : 0 ≤ ρ) (hα : ‖T‖ ^ 2 + ρ * ‖D‖ ^ 2 ≤ α) :
    (leastSquaresProx T D ρ α).IsPositive := by
  have e : leastSquaresProx T D ρ α = linearizedProx D ρ (α - ‖T‖ ^ 2) +
      linearizedProx T 1 (‖T‖ ^ 2) := by
    ext u
    simp only [leastSquaresProx, linearizedProx, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    module
  rw [e]
  exact (isPositive_linearizedProx hρ (by linarith)).add
    (isPositive_linearizedProx zero_le_one (by linarith))

/-- **An explicit proximal ADMM for `min ‖T x - b‖² / 2 + τ ‖D x‖₁`**, the splitting `D x - z = 0`:
the iteration
`x (k + 1) = x k - α⁻¹ (T† (T x k - b) + D† (y k + ρ (D x k - z k)))`,
`z (k + 1) = S_{τ / ρ} (D x (k + 1) + y k / ρ)`, `y (k + 1) = y k + ρ (D x (k + 1) - z (k + 1))`
with soft thresholding `S` in each coordinate is a run of the proximal ADMM with
`P = α id - T† T - ρ D† D` and `Q = 0`. No linear system is solved. -/
theorem isProxADMMRun_leastSquares_add_l1 (hτ : 0 ≤ τ) (hρ : 0 < ρ) (hα : 0 < α)
    (hx : ∀ k, x (k + 1) = x k - α⁻¹ • ((T†) (T (x k) - b) + (D†) (y k + ρ • (D (x k) - z k))))
    (hz : ∀ k, z (k + 1) =
      WithLp.toLp 2 fun i ↦ softThreshold (τ / ρ) (D (x (k + 1)) i + y k i / ρ))
    (hy : ∀ k, y (k + 1) = y k + ρ • (D (x (k + 1)) - z (k + 1))) :
    IsProxADMMRun (fun u ↦ ((‖T u - b‖ ^ 2 / 2 : ℝ) : EReal))
      (fun v : EuclideanSpace ℝ κ ↦ ((τ * ∑ i, |v i| : ℝ) : EReal)) D
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) 0 ρ (leastSquaresProx T D ρ α) 0 x z y := by
  refine ⟨fun k ↦ isMinOn_iff.2 fun u _ ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · set w : EuclideanSpace ℝ κ := (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) (z k) - 0 +
      ρ⁻¹ • y k with hw
    set s : H := (T†) (T (x k) - b) + ρ • (D†) (D (x k) + w) with hs
    have hs' : s = (T†) (T (x k) - b) + (D†) (y k + ρ • (D (x k) - z k)) := by
      rw [hs, ← map_smul]
      congr 2
      simp only [hw, neg_apply, ContinuousLinearMap.id_apply, sub_zero, smul_add, smul_sub,
        smul_neg, smul_inv_smul₀ hρ.ne']
      abel
    have key : ∀ v, ‖T v - b‖ ^ 2 / 2 + (ρ / 2 * ‖D v +
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) (z k) - 0 + ρ⁻¹ • y k‖ ^ 2 +
        ⟪leastSquaresProx T D ρ α (v - x k), v - x k⟫_ℝ / 2) =
        α / 2 * ‖v - (x k - α⁻¹ • s)‖ ^ 2 + (‖T (x k) - b‖ ^ 2 / 2 + ρ / 2 * ‖D (x k) + w‖ ^ 2 -
          α⁻¹ / 2 * ‖s‖ ^ 2) := by
      intro v
      have e1 : D v + (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) (z k) - 0 + ρ⁻¹ • y k =
          (D (x k) + w) + D (v - x k) := by
        rw [hw, map_sub]
        abel
      have e2 : T v - b = (T (x k) - b) + T (v - x k) := by
        rw [map_sub]
        abel
      have e3 : v - (x k - α⁻¹ • s) = (v - x k) + α⁻¹ • s := by abel
      have e4 : ⟪v - x k, s⟫_ℝ = ⟪T (x k) - b, T (v - x k)⟫_ℝ +
          ρ * ⟪D (x k) + w, D (v - x k)⟫_ℝ := by
        rw [hs, inner_add_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_right, real_inner_comm, real_inner_comm (D (x k) + w)]
      rw [e1, e2, e3, inner_leastSquaresProx_self, norm_add_sq_real (T (x k) - b),
        norm_add_sq_real (D (x k) + w), norm_add_sq_real (v - x k), norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, real_inner_smul_right, e4]
      field_simp
      ring
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, key, key, hx k, ← hs', sub_self,
      norm_zero]
    have : 0 ≤ α / 2 * ‖u - (x k - α⁻¹ • s)‖ ^ 2 := by positivity
    linarith
  · have h := (isMinOn_add_linearizedProx_iff_isProxAt (f := fun v : EuclideanSpace ℝ κ ↦
      ((τ * ∑ i, |v i| : ℝ) : EReal)) (A := -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))
      (ρ := ρ) hρ (w := D (x (k + 1)) + ρ⁻¹ • y k) (a := z k) (p := z (k + 1))).2 ?_
    · rw [linearizedProx_neg_id] at h
      have e : ∀ v, D (x (k + 1)) + (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) v - 0 +
          ρ⁻¹ • y k = (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) v +
            (D (x (k + 1)) + ρ⁻¹ • y k) := fun v ↦ by abel
      simpa only [e] using h
    · have e1 : (fun v : EuclideanSpace ℝ κ ↦
          ((ρ⁻¹ : ℝ) : EReal) * ((τ * ∑ i, |v i| : ℝ) : EReal)) =
          fun v ↦ ((τ / ρ * ∑ i, |v i| : ℝ) : EReal) := by
        funext v
        rw [← EReal.coe_mul]
        congr 1
        ring
      have e2 : z k - (ρ / ρ) • ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))†)
          ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) (z k) + (D (x (k + 1)) + ρ⁻¹ • y k)) =
          D (x (k + 1)) + ρ⁻¹ • y k := by
        simp [div_self hρ.ne']
      have hτρ : 0 ≤ τ / ρ := by positivity
      rw [e1, e2]
      have h3 := (convexFun_coe_iff.2 (convexOn_mul_sum_abs (ι := κ) hτρ)).isProxAt_prox
        (lowerSemicontinuous_coe_iff.2 (continuous_mul_sum_abs (τ / ρ)).lowerSemicontinuous)
        (D (x (k + 1)) + ρ⁻¹ • y k)
      rw [prox_mul_sum_abs hτρ] at h3
      rw [hz k]
      convert h3 using 4 with i
      simp [div_eq_inv_mul]
  · simpa [sub_eq_add_neg] using hy k

/-- **The rate of the explicit proximal ADMM for `F x = ‖T x - b‖² / 2 + τ ‖D x‖₁`**: for
`α ≥ ‖T‖² + ρ ‖D‖²`, `α > 0`, every start `x 0`, `z 0`, `y 0` and every comparison point `u`, the
average `x̄` of `x 1, …, x (N + 1)` satisfies
`F x̄ - F u ≤ (α ‖u - x 0‖² - ‖T (u - x 0)‖² - ρ ‖D (u - x 0)‖² + ρ ‖D u - z 0‖² +
(τ √κ + ‖y 0‖)² / ρ) / (2 (N + 1))`, `κ` the number of rows of `D`. No minimizer and no multiplier
is assumed to exist. -/
theorem leastSquares_add_l1_average_sub_le (hτ : 0 ≤ τ) (hρ : 0 < ρ) (hα : 0 < α)
    (hαTD : ‖T‖ ^ 2 + ρ * ‖D‖ ^ 2 ≤ α)
    (hx : ∀ k, x (k + 1) = x k - α⁻¹ • ((T†) (T (x k) - b) + (D†) (y k + ρ • (D (x k) - z k))))
    (hz : ∀ k, z (k + 1) =
      WithLp.toLp 2 fun i ↦ softThreshold (τ / ρ) (D (x (k + 1)) i + y k i / ρ))
    (hy : ∀ k, y (k + 1) = y k + ρ • (D (x (k + 1)) - z (k + 1))) (u : H) (N : ℕ) :
    let F : H → ℝ := fun v ↦ ‖T v - b‖ ^ 2 / 2 + τ * ∑ i, |D v i|
    F ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) - F u ≤
      (α * ‖u - x 0‖ ^ 2 - ‖T (u - x 0)‖ ^ 2 - ρ * ‖D (u - x 0)‖ ^ 2 + ρ * ‖D u - z 0‖ ^ 2 +
        ρ⁻¹ * (τ * √(Fintype.card κ) + ‖y 0‖) ^ 2) / (2 * (N + 1)) := by
  intro F
  have h := (isProxADMMRun_leastSquares_add_l1 hτ hρ hα hx hz hy).average_comp_le_of_lipschitz
    (convexFun_coe_iff.2 (convexOn_norm_sub_sq_div_two T b)) (isProper_coe _)
    (convexOn_mul_sum_abs hτ) hρ (isPositive_leastSquaresProx hρ.le hαTD)
    ContinuousLinearMap.isPositive_zero
    (ℓ := τ * √(Fintype.card κ)) (by positivity)
    (fun v w ↦ by
      rw [EuclideanSpace.norm_eq]
      simpa using mul_sum_abs_sub_le hτ (fun i ↦ v i) fun i ↦ w i) u N
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff, sub_zero, zero_apply, inner_zero_left,
    add_zero, inner_leastSquaresProx_self] at h
  rw [sub_le_iff_le_add']
  refine h.trans_eq ?_
  simp only [F]
  congr 2
  ring

/-- **The rate from the natural start** `z 0 = D x 0`, `y 0 = 0`:
`F x̄ - F u ≤ (α ‖u - x 0‖² + κ τ² / ρ) / (2 (N + 1))` for
`F x = ‖T x - b‖² / 2 + τ ‖D x‖₁`. -/
theorem leastSquares_add_l1_average_sub_le_of_start (hτ : 0 ≤ τ) (hρ : 0 < ρ) (hα : 0 < α)
    (hαTD : ‖T‖ ^ 2 + ρ * ‖D‖ ^ 2 ≤ α)
    (hx : ∀ k, x (k + 1) = x k - α⁻¹ • ((T†) (T (x k) - b) + (D†) (y k + ρ • (D (x k) - z k))))
    (hz : ∀ k, z (k + 1) =
      WithLp.toLp 2 fun i ↦ softThreshold (τ / ρ) (D (x (k + 1)) i + y k i / ρ))
    (hy : ∀ k, y (k + 1) = y k + ρ • (D (x (k + 1)) - z (k + 1))) (hz0 : z 0 = D (x 0))
    (hy0 : y 0 = 0) (u : H) (N : ℕ) :
    let F : H → ℝ := fun v ↦ ‖T v - b‖ ^ 2 / 2 + τ * ∑ i, |D v i|
    F ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) - F u ≤
      (α * ‖u - x 0‖ ^ 2 + Fintype.card κ * τ ^ 2 / ρ) / (2 * (N + 1)) := by
  intro F
  refine (leastSquares_add_l1_average_sub_le hτ hρ hα hαTD hx hz hy u N).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [hz0, hy0, norm_zero, add_zero, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← map_sub]
  have : 0 ≤ ‖T (u - x 0)‖ ^ 2 := by positivity
  have e : ρ⁻¹ * (τ ^ 2 * (Fintype.card κ : ℝ)) = Fintype.card κ * τ ^ 2 / ρ := by ring
  linarith

end AnalysisLasso

/-! ### A low-rank plus sparse decomposition -/

section RobustPCA

open Matrix
open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n] {τ : ℝ}

/-- The squared Frobenius norm is the sum of the squares of the entries. -/
private theorem norm_sq_eq_sum_prod (X : Matrix m n ℝ) :
    ‖X‖ ^ 2 = ∑ p : m × n, X p.1 p.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_trace, Fintype.sum_prod_type_right]
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

/-- The entrywise `ℓ¹` norm of matrices, times `τ ≥ 0`, is convex. -/
theorem convexOn_mul_sum_abs_entries (hτ : 0 ≤ τ) :
    ConvexOn ℝ Set.univ fun X : Matrix m n ℝ ↦ τ * ∑ p : m × n, |X p.1 p.2| := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb _ ↦ ?_⟩
  have : ∀ p : m × n, |(a • X + b • Y) p.1 p.2| ≤ a * |X p.1 p.2| + b * |Y p.1 p.2| := fun p ↦
    (abs_add_le _ _).trans_eq (by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  calc τ * ∑ p : m × n, |(a • X + b • Y) p.1 p.2|
      ≤ τ * ∑ p : m × n, (a * |X p.1 p.2| + b * |Y p.1 p.2|) := by
        gcongr with p
        exact this p
    _ = a • (τ * ∑ p : m × n, |X p.1 p.2|) + b • (τ * ∑ p : m × n, |Y p.1 p.2|) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, smul_eq_mul, smul_eq_mul]
        ring

/-- The proximal operator of the entrywise `ℓ¹` norm of matrices, times `τ ≥ 0`, is soft
thresholding of the entries. -/
theorem prox_mul_sum_abs_entries (hτ : 0 ≤ τ) (X : Matrix m n ℝ) :
    prox (fun Y : Matrix m n ℝ ↦ ((τ * ∑ p : m × n, |Y p.1 p.2| : ℝ) : EReal)) X =
      X.map (softThreshold τ) := by
  refine HasSubgradientAt.prox_eq (hasSubgradientAt_coe_iff.2 fun Y ↦ ?_)
  have h1 : ∀ p : m × n, τ * |softThreshold τ (X p.1 p.2)| +
      (Y p.1 p.2 - softThreshold τ (X p.1 p.2)) * (X p.1 p.2 - softThreshold τ (X p.1 p.2)) ≤
        τ * |Y p.1 p.2| := by
    intro p
    have h := ConvexFun.hasSubgradientAt_prox
      (convexFun_coe_iff.2 ((convexOn_norm (E := ℝ) convex_univ).smul hτ))
      (lowerSemicontinuous_coe_iff.2 (Continuous.lowerSemicontinuous (by fun_prop)))
      (isProper_coe _) (X p.1 p.2)
    simp only [smul_eq_mul, Real.norm_eq_abs, prox_const_mul_abs hτ] at h
    simpa [mul_comm] using hasSubgradientAt_coe_iff.1 h (Y p.1 p.2)
  have h2 : ⟪X - X.map (softThreshold τ), Y - X.map (softThreshold τ)⟫_ℝ =
      ∑ p : m × n, (Y p.1 p.2 - softThreshold τ (X p.1 p.2)) *
        (X p.1 p.2 - softThreshold τ (X p.1 p.2)) := by
    rw [inner_eq_trace, Fintype.sum_prod_type_right]
    simp [Matrix.trace, Matrix.mul_apply, mul_comm]
  have h3 := sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (m × n))) ↦ h1 p
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h3
  rw [real_inner_comm, h2]
  simpa using h3

variable [DecidableEq n] {M : Matrix m n ℝ} {ρ : ℝ} {X Z Y : ℕ → Matrix m n ℝ}

/-- **The rate of ADMM for the decomposition of a matrix into a low-rank and a sparse part**
(principal component pursuit), `min F` with `F X = ‖X‖_* + τ ∑ |X i j - M i j|`, for the splitting
`X - Z = M`: singular value thresholding for `X`, soft thresholding of the entries for `Z`, and
`Y (k + 1) = Y k + ρ (X (k + 1) - Z (k + 1) - M)`. For every `U`, the average `X̄` of
`X 1, …, X (N + 1)` satisfies
`F X̄ - F U ≤ (ρ ‖U - M - Z 0‖² + (τ √(m n) + ‖Y 0‖)² / ρ) / (2 (N + 1))` with Frobenius norms. The
proximal operator in the first step is `ConvexAnalysis.prox_const_mul_nuclearNorm`. -/
theorem nuclearNorm_add_l1_average_sub_le (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hX : ∀ k, X (k + 1) = prox (fun U : Matrix m n ℝ ↦ ((ρ⁻¹ * nuclearNorm U : ℝ) : EReal))
      (Z k + M - ρ⁻¹ • Y k))
    (hZ : ∀ k, Z (k + 1) = (X (k + 1) - M + ρ⁻¹ • Y k).map (softThreshold (τ / ρ)))
    (hY : ∀ k, Y (k + 1) = Y k + ρ • (X (k + 1) - Z (k + 1) - M)) (U : Matrix m n ℝ) (N : ℕ) :
    let F : Matrix m n ℝ → ℝ := fun V ↦ nuclearNorm V + τ * ∑ p : m × n, |V p.1 p.2 - M p.1 p.2|
    F ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), X (k + 1)) - F U ≤
      (ρ * ‖U - M - Z 0‖ ^ 2 + ρ⁻¹ * (τ * √(Fintype.card (m × n)) + ‖Y 0‖) ^ 2) /
        (2 * (N + 1)) := by
  intro F
  have hgc := convexOn_mul_sum_abs_entries (m := m) (n := n) hτ
  have hgl : Continuous fun V : Matrix m n ℝ ↦ τ * ∑ p : m × n, |V p.1 p.2| := by fun_prop
  have hrun : IsProxADMMRun (fun V : Matrix m n ℝ ↦ ((nuclearNorm V : ℝ) : EReal))
      (fun V ↦ ((τ * ∑ p : m × n, |V p.1 p.2| : ℝ) : EReal))
      (ContinuousLinearMap.id ℝ (Matrix m n ℝ)) (-ContinuousLinearMap.id ℝ (Matrix m n ℝ)) M ρ 0 0
      X Z Y := by
    have h := (isProxADMMRun_linearizedProx_iff (A := ContinuousLinearMap.id ℝ (Matrix m n ℝ))
      (B := -ContinuousLinearMap.id ℝ (Matrix m n ℝ)) (c := M) (x := X) (z := Z) (y := Y)
      (convexFun_coe_iff.2 convexOn_nuclearNorm) (isProper_coe _)
      (lowerSemicontinuous_coe_iff.2 continuous_nuclearNorm.lowerSemicontinuous)
      (convexFun_coe_iff.2 hgc) (isProper_coe _)
      (lowerSemicontinuous_coe_iff.2 hgl.lowerSemicontinuous) hρ hρ (ρ := ρ)).2 ?_
    · rwa [linearizedProx_id, linearizedProx_neg_id] at h
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hX k]
      simp only [← EReal.coe_mul]
      congr 1
      simp [div_self hρ.ne']
      abel
    · have e : (fun V : Matrix m n ℝ ↦ ((ρ⁻¹ : ℝ) : EReal) *
          ((τ * ∑ p : m × n, |V p.1 p.2| : ℝ) : EReal)) =
          fun V ↦ ((τ / ρ * ∑ p : m × n, |V p.1 p.2| : ℝ) : EReal) := by
        funext V
        rw [← EReal.coe_mul]
        congr 1
        ring
      rw [hZ k, e, prox_mul_sum_abs_entries (by positivity)]
      congr 1
      simp [div_self hρ.ne']
      abel
    · simpa [sub_eq_add_neg] using hY k
  have h := hrun.average_comp_le_of_lipschitz (convexFun_coe_iff.2 convexOn_nuclearNorm)
    (isProper_coe _) hgc hρ
    ContinuousLinearMap.isPositive_zero ContinuousLinearMap.isPositive_zero
    (ℓ := τ * √(Fintype.card (m × n))) (by positivity) (fun V W : Matrix m n ℝ ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (V - W)), norm_sq_eq_sum_prod]
      exact mul_sum_abs_sub_le hτ (fun p : m × n ↦ V p.1 p.2) fun p ↦ W p.1 p.2) U N
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff, zero_apply, inner_zero_left, zero_add,
    ContinuousLinearMap.id_apply, Matrix.sub_apply] at h
  rw [sub_le_iff_le_add']
  exact h

end RobustPCA

end ConvexAnalysis
