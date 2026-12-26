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

Problems for which ADMM or the proximal ADMM of `ConvexAnalysis/ADMMErgodic.lean` has explicit steps
and an explicit rate for the averages of the iterates. For problems of the form
`min f x + g (A x - c)` with a Lipschitz `g` the rate
`ConvexAnalysis.IsProxADMMRun.average_comp_le_of_lipschitz` holds at feasible points, against every
comparison point and without a multiplier.

## Main definitions

* `ConvexAnalysis.leastSquaresProx T D ρ α`: the operator `α id - T† T - ρ D† D`.

## Main statements

* `ConvexAnalysis.isProxADMMRun_leastSquares_add_l1`: for `min ‖T x - b‖² / 2 + τ ‖D x‖₁`, an
  iteration with one gradient-like step, one soft thresholding and one multiplier step is a run of
  the proximal ADMM with `P = α id - T† T - ρ D† D`, `Q = 0`.
  `ConvexAnalysis.leastSquares_add_l1_average_sub_le`: **its rate** for `α ≥ ‖T‖² + ρ ‖D‖²`;
  `ConvexAnalysis.leastSquares_add_l1_average_sub_le_of_start`: the short form
  `(α ‖u - x 0‖² + κ τ² / ρ) / (2 (N + 1))` for `z 0 = D x 0`, `y 0 = 0`.
* `ConvexAnalysis.isProxADMMRun_leastSquares_add_l1_of_normalEquation`,
  `ConvexAnalysis.leastSquares_add_l1_average_sub_le_of_normalEquation`: the same for ADMM without a
  proximal term, whose first step is a normal equation, for example **ADMM for the LASSO**
  (`D = id`); `ConvexAnalysis.existsUnique_normalEquation`: this equation has exactly one solution.
* `ConvexAnalysis.isProxADMMRun_basisPursuit`, `ConvexAnalysis.basisPursuit_average_abs_sub_le`: the
  linearized ADMM for **basis pursuit**, `min ‖x‖₁` subject to `T x = b`, and its rate.
* `ConvexAnalysis.isProxADMMRun_nuclearNorm_add_l1`,
  `ConvexAnalysis.nuclearNorm_add_l1_average_sub_le`: ADMM and its **rate for a low-rank plus sparse
  decomposition**, `min ‖X‖_* + τ ∑ |X i j - M i j|`, on real matrices with the Frobenius norm.
* `ConvexAnalysis.prox_mul_sum_abs_entries`: the proximal operator of the entrywise `ℓ¹` norm of
  matrices thresholds the entries.

## Implementation notes

**Least squares.** [Beck, Example 15.5][Beck] is the case `D = id`, with the `ℓ¹` norm in the first
block and the quadratic function of `T x` in the second, in two forms of ADMM and one linearized
form. Here the quadratic function is in the first block. The operator `P = α id - T† T - ρ D† D`
cancels both quadratic terms of the first step at once, so no linear system occurs for any `D`.

This explicit method is known: with the multiplier step written as a proximal step for the conjugate
of `τ ‖·‖₁`, the pairs `(x (k + 1), y k)` are the iterates of [Condat, Algorithm 3.2][Condat2013]
with the step sizes `1 / α` and `ρ`, without relaxation, since
`y k + ρ (D x k - z k) = 2 y k - y (k - 1)` for `k ≥ 1`. (The method of [Vũ][Vu2013] extrapolates
the primal variable instead.) The convergence theorem there, [Condat, Theorem 3.1][Condat2013],
needs only `α ≥ ‖T‖² / 2 + ρ ‖D‖²`; the ergodic rate here needs a positive semidefinite `P`, hence
the full `‖T‖²`. The library has the Chambolle–Pock method (`ConvexAnalysis/PrimalDual.lean`), which
is the case without a smooth term, and not the method of Condat and Vũ. The Lipschitz constant of
`τ ‖·‖₁` for the Euclidean norm is `τ √κ`, where `κ` is the number of rows
(`ConvexAnalysis.mul_sum_abs_sub_le`).

**Basis pursuit** has no second block: the constraint `T x = b` is the case `B = 0`, `g = 0`. The
multiplier exists since all functions are real-valued, and enters the rate through `γ`.

**The low-rank plus sparse problem** is the principal component pursuit of
[Candès–Li–Ma–Wright][CandesLiMaWright2011]. The second block is `Z = X - M`, the negative of the
sparse part, and the splitting has `A = id`, `B = -id`, so both steps are proximal without extra
terms.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapter 15.
* [E. J. Candès, X. Li, Y. Ma, J. Wright, *Robust principal component
  analysis?*][CandesLiMaWright2011], J. ACM 58 (2011), no. 3, Article 11.
* [L. Condat, *A primal–dual splitting method for convex optimization involving Lipschitzian,
  proximable and linear composite terms*][Condat2013], J. Optim. Theory Appl. 158 (2013), 460–479.
* [B. C. Vũ, *A splitting algorithm for dual monotone inclusions involving cocoercive
  operators*][Vu2013], Adv. Comput. Math. 38 (2013), 667–681.

## Tags

ADMM, proximal ADMM, ergodic convergence, LASSO, generalized LASSO, total variation, basis pursuit,
soft thresholding, nuclear norm, robust principal component analysis
-/

@[expose] public section

open Set Finset
open scoped InnerProductSpace InnerProduct

namespace ConvexAnalysis

/-! ### Least squares with an `ℓ¹` term composed with a linear map -/

section AnalysisLasso

variable {H E κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype κ]
  {T : H →L[ℝ] E} {b : E} {D : H →L[ℝ] EuclideanSpace ℝ κ} {τ ρ α : ℝ}
  {x : ℕ → H} {z y : ℕ → EuclideanSpace ℝ κ}

/-- The step of the splitting variable for `τ ‖·‖₁`: soft thresholding with the level `τ / ρ`. -/
private theorem prox_inv_mul_l1 (hτ : 0 ≤ τ) (hρ : 0 < ρ) (v w : EuclideanSpace ℝ κ) :
    prox (fun v : EuclideanSpace ℝ κ ↦ ((ρ⁻¹ : ℝ) : EReal) * ((τ * ∑ i, |v i| : ℝ) : EReal))
      (v - 0 + ρ⁻¹ • w) = WithLp.toLp 2 fun i ↦ softThreshold (τ / ρ) (v i + w i / ρ) := by
  have e : (fun v : EuclideanSpace ℝ κ ↦
      ((ρ⁻¹ : ℝ) : EReal) * ((τ * ∑ i, |v i| : ℝ) : EReal)) =
      fun v ↦ ((τ / ρ * ∑ i, |v i| : ℝ) : EReal) := by
    funext v
    rw [← EReal.coe_mul]
    congr 1
    ring
  rw [e, prox_mul_sum_abs (by positivity)]
  congr 1
  funext i
  simp [div_eq_inv_mul]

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
  refine (isProxADMMRun_neg_id_iff (convexFun_coe_iff.2 (convexOn_mul_sum_abs hτ)) (isProper_coe _)
    (lowerSemicontinuous_coe_iff.2 (continuous_mul_sum_abs τ).lowerSemicontinuous) hρ).2
    ⟨fun k ↦ isMinOn_iff.2 fun u _ ↦ ?_, fun k ↦ (hz k).trans (prox_inv_mul_l1 hτ hρ _ _).symm,
      fun k ↦ by simpa using hy k⟩
  set w : EuclideanSpace ℝ κ := ρ⁻¹ • y k - z k with hw
  set s : H := (T†) (T (x k) - b) + ρ • (D†) (D (x k) + w) with hs
  have hs' : s = (T†) (T (x k) - b) + (D†) (y k + ρ • (D (x k) - z k)) := by
    rw [hs, ← map_smul]
    congr 2
    simp only [hw, smul_add, smul_sub, smul_inv_smul₀ hρ.ne']
    abel
  have key : ∀ v, ‖T v - b‖ ^ 2 / 2 + (ρ / 2 * ‖D v - z k - 0 + ρ⁻¹ • y k‖ ^ 2 +
      ⟪leastSquaresProx T D ρ α (v - x k), v - x k⟫_ℝ / 2) =
      α / 2 * ‖v - (x k - α⁻¹ • s)‖ ^ 2 + (‖T (x k) - b‖ ^ 2 / 2 + ρ / 2 * ‖D (x k) + w‖ ^ 2 -
        α⁻¹ / 2 * ‖s‖ ^ 2) := by
    intro v
    have e1 : D v - z k - 0 + ρ⁻¹ • y k = (D (x k) + w) + D (v - x k) := by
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
    (mul_sum_abs_sub_le hτ) u N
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

/-! ### ADMM with a linear system in each step -/

/-- **ADMM for `min ‖T x - b‖² / 2 + τ ‖D x‖₁`**, the splitting `D x - z = 0` without a proximal
term: the `x`-step is the normal equation
`T† (T x (k + 1) - b) + D† (y k + ρ (D x (k + 1) - z k)) = 0`, and the other two steps are those of
`ConvexAnalysis.isProxADMMRun_leastSquares_add_l1`. For `D = id` this is ADMM for the LASSO. -/
theorem isProxADMMRun_leastSquares_add_l1_of_normalEquation (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hx : ∀ k, (T†) (T (x (k + 1)) - b) + (D†) (y k + ρ • (D (x (k + 1)) - z k)) = 0)
    (hz : ∀ k, z (k + 1) =
      WithLp.toLp 2 fun i ↦ softThreshold (τ / ρ) (D (x (k + 1)) i + y k i / ρ))
    (hy : ∀ k, y (k + 1) = y k + ρ • (D (x (k + 1)) - z (k + 1))) :
    IsProxADMMRun (fun u ↦ ((‖T u - b‖ ^ 2 / 2 : ℝ) : EReal))
      (fun v : EuclideanSpace ℝ κ ↦ ((τ * ∑ i, |v i| : ℝ) : EReal)) D
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) 0 ρ 0 0 x z y := by
  refine (isProxADMMRun_neg_id_iff (convexFun_coe_iff.2 (convexOn_mul_sum_abs hτ)) (isProper_coe _)
    (lowerSemicontinuous_coe_iff.2 (continuous_mul_sum_abs τ).lowerSemicontinuous) hρ).2
    ⟨fun k ↦ isMinOn_iff.2 fun u _ ↦ ?_, fun k ↦ (hz k).trans (prox_inv_mul_l1 hτ hρ _ _).symm,
      fun k ↦ by simpa using hy k⟩
  set p := x (k + 1)
  set w := D p - z k - 0 + ρ⁻¹ • y k with hw
  have h1 : ⟪T p - b, T (u - p)⟫_ℝ + ρ * ⟪w, D (u - p)⟫_ℝ = 0 := by
    have h : (T†) (T p - b) + (D†) (y k + ρ • (D p - z k)) = 0 := hx k
    have e : y k + ρ • (D p - z k) = ρ • w := by
      simp only [hw, sub_zero, smul_add, smul_inv_smul₀ hρ.ne']
      abel
    rw [e] at h
    have h := congrArg (fun v ↦ ⟪v, u - p⟫_ℝ) h
    simpa only [inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_zero_left,
      real_inner_smul_left] using h
  have e1 : D u - z k - 0 + ρ⁻¹ • y k = w + D (u - p) := by
    rw [hw, map_sub]
    abel
  have e2 : T u - b = (T p - b) + T (u - p) := by
    rw [map_sub]
    abel
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, e1, e2, norm_add_sq_real (T p - b),
    norm_add_sq_real w]
  simp only [zero_apply, inner_zero_left, zero_div, add_zero]
  have h2 : 0 ≤ ρ * ‖D (u - p)‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖T (u - p)‖]

/-- **The rate of ADMM for `F x = ‖T x - b‖² / 2 + τ ‖D x‖₁`**: for every `u`,
`F x̄ - F u ≤ (ρ ‖D u - z 0‖² + (τ √κ + ‖y 0‖)² / ρ) / (2 (N + 1))`, `κ` the number of rows of `D`.
There is no condition on `ρ > 0`, and `x 0` does not enter. -/
theorem leastSquares_add_l1_average_sub_le_of_normalEquation (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hx : ∀ k, (T†) (T (x (k + 1)) - b) + (D†) (y k + ρ • (D (x (k + 1)) - z k)) = 0)
    (hz : ∀ k, z (k + 1) =
      WithLp.toLp 2 fun i ↦ softThreshold (τ / ρ) (D (x (k + 1)) i + y k i / ρ))
    (hy : ∀ k, y (k + 1) = y k + ρ • (D (x (k + 1)) - z (k + 1))) (u : H) (N : ℕ) :
    let F : H → ℝ := fun v ↦ ‖T v - b‖ ^ 2 / 2 + τ * ∑ i, |D v i|
    F ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)) - F u ≤
      (ρ * ‖D u - z 0‖ ^ 2 + ρ⁻¹ * (τ * √(Fintype.card κ) + ‖y 0‖) ^ 2) / (2 * (N + 1)) := by
  intro F
  have h := (isProxADMMRun_leastSquares_add_l1_of_normalEquation hτ hρ hx hz
    hy).average_comp_le_of_lipschitz (convexFun_coe_iff.2 (convexOn_norm_sub_sq_div_two T b))
    (isProper_coe _) (convexOn_mul_sum_abs hτ) hρ ContinuousLinearMap.isPositive_zero
    ContinuousLinearMap.isPositive_zero (ℓ := τ * √(Fintype.card κ)) (by positivity)
    (mul_sum_abs_sub_le hτ) u N
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff, sub_zero, zero_apply, inner_zero_left,
    zero_add] at h
  rw [sub_le_iff_le_add']
  exact h

omit [Fintype κ] in
/-- **The normal equation is solvable**: for `m > 0` with `m ‖u‖² ≤ ‖T u‖² + ρ ‖D u‖²` there is for
all `z`, `y` exactly one `x` with `T† (T x - b) + D† (y + ρ (D x - z)) = 0`. For `D = id` and
`ρ > 0` the condition holds with `m = ρ`. -/
theorem existsUnique_normalEquation {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] {D : H →L[ℝ] K} {m : ℝ} (hm : 0 < m)
    (h : ∀ u, m * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2 + ρ * ‖D u‖ ^ 2) (z y : K) :
    ∃! x, (T†) (T x - b) + (D†) (y + ρ • (D x - z)) = 0 := by
  let S : H →L[ℝ] H := (T†) ∘L T + ρ • ((D†) ∘L D)
  have hS : IsUnit S := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map S (c := ⟨m, hm.le⟩) hm fun u ↦ ?_
    refine le_trans (le_of_eq_of_le (mul_comm _ _) (h u)) (le_of_eq_of_le ?_ (le_abs_self _))
    simp [S, inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  have e : ∀ x, (T†) (T x - b) + (D†) (y + ρ • (D x - z)) = 0 ↔
      S x = (T†) b + (D†) (ρ • z - y) := fun x ↦ by
    have : (T†) (T x - b) + (D†) (y + ρ • (D x - z)) =
        S x - ((T†) b + (D†) (ρ • z - y)) := by
      simp only [S, add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_sub,
        map_smul]
      module
    rw [this, sub_eq_zero]
  simp only [e]
  exact (ContinuousLinearMap.isUnit_iff_bijective.1 hS).existsUnique _

end AnalysisLasso

/-! ### Basis pursuit -/

section BasisPursuit

variable {ι K : Type*} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [FiniteDimensional ℝ K] {T : EuclideanSpace ℝ ι →L[ℝ] K} {b : K} {ρ α : ℝ}
  {x : ℕ → EuclideanSpace ℝ ι} {y : ℕ → K}

/-- **The linearized ADMM for basis pursuit**, `min ‖x‖₁` subject to `T x = b`: the iteration
`x (k + 1) = S_{1 / α} (x k - α⁻¹ T† (y k + ρ (T x k - b)))`,
`y (k + 1) = y k + ρ (T x (k + 1) - b)` with soft thresholding `S` in each coordinate is a run of
the proximal ADMM with `P = α id - ρ T† T` and without a second block. -/
theorem isProxADMMRun_basisPursuit (hρ : ρ ≠ 0) (hα : 0 < α)
    (hx : ∀ k, x (k + 1) = WithLp.toLp 2 fun i ↦ softThreshold α⁻¹
      ((x k - α⁻¹ • (T†) (y k + ρ • (T (x k) - b))) i))
    (hy : ∀ k, y (k + 1) = y k + ρ • (T (x (k + 1)) - b)) :
    IsProxADMMRun (fun u : EuclideanSpace ℝ ι ↦ ((∑ i, |u i| : ℝ) : EReal)) (fun _ : K ↦ 0) T 0 b ρ
      (linearizedProx T ρ α) 0 x 0 y := by
  refine isProxADMMRun_zero_right_iff.2 ⟨fun k ↦ ?_, hy⟩
  have e : ∀ u, T u - b + ρ⁻¹ • y k = T u + (ρ⁻¹ • y k - b) := fun u ↦ by abel
  simp only [e]
  rw [isMinOn_add_linearizedProx_iff_isProxAt hα]
  have hα' : 0 ≤ α⁻¹ := (inv_pos.2 hα).le
  have h := (convexFun_coe_iff.2 (convexOn_mul_sum_abs (ι := ι) hα')).isProxAt_prox
    (lowerSemicontinuous_coe_iff.2 (continuous_mul_sum_abs α⁻¹).lowerSemicontinuous)
    (x k - (ρ / α) • (T†) (T (x k) + (ρ⁻¹ • y k - b)))
  have e1 : (ρ / α) • (T†) (T (x k) + (ρ⁻¹ • y k - b)) =
      α⁻¹ • (T†) (y k + ρ • (T (x k) - b)) := by
    rw [div_eq_inv_mul, mul_smul, ← map_smul]
    congr 2
    rw [smul_add, smul_sub, smul_inv_smul₀ hρ, smul_sub]
    abel
  rw [prox_mul_sum_abs hα', e1] at h
  rw [hx k, e1]
  simpa only [EReal.coe_mul] using h

/-- Every point is in the relative interior of the domain of a real function. -/
private theorem mem_intrinsicInterior_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (φ : E → ℝ) (u : E) :
    u ∈ intrinsicInterior ℝ (effectiveDomain fun v ↦ (φ v : EReal)) := by
  refine interior_subset_intrinsicInterior ?_
  rw [show effectiveDomain (fun v ↦ (φ v : EReal)) = Set.univ from
    Set.eq_univ_of_forall fun _ ↦ EReal.coe_lt_top _, interior_univ]
  exact Set.mem_univ _

/-- **The rate for basis pursuit**: let `xs` solve `min ‖x‖₁` subject to `T x = b` and
`α ≥ ρ ‖T‖²`, `α > 0`. Then there is a multiplier `ys` such that for all `γ ≥ 2 ‖ys‖` and `N` the
average `x̄` of `x 1, …, x (N + 1)` satisfies `|‖x̄‖₁ - ‖xs‖₁| ≤ δ` and `γ ‖T x̄ - b‖ ≤ 2 δ` with
`δ = (α ‖xs - x 0‖² - ρ ‖T (xs - x 0)‖² + (γ + ‖y 0‖)² / ρ) / (2 (N + 1))`. -/
theorem basisPursuit_average_abs_sub_le (hρ : 0 < ρ) (hα : 0 < α) (hαT : ρ * ‖T‖ ^ 2 ≤ α)
    (hx : ∀ k, x (k + 1) = WithLp.toLp 2 fun i ↦ softThreshold α⁻¹
      ((x k - α⁻¹ • (T†) (y k + ρ • (T (x k) - b))) i))
    (hy : ∀ k, y (k + 1) = y k + ρ • (T (x (k + 1)) - b)) {xs : EuclideanSpace ℝ ι}
    (hxs : T xs = b) (hmin : IsMinOn (fun u ↦ ∑ i, |u i|) {u | T u = b} xs) :
    ∃ ys : K, ∀ γ, 2 * ‖ys‖ ≤ γ → ∀ N : ℕ,
      let xa := (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)
      let δ := (α * ‖xs - x 0‖ ^ 2 - ρ * ‖T (xs - x 0)‖ ^ 2 + ρ⁻¹ * (γ + ‖y 0‖) ^ 2) /
        (2 * (N + 1))
      |(∑ i, |xa i|) - (∑ i, |xs i|)| ≤ δ ∧ γ * ‖T xa - b‖ ≤ 2 * δ := by
  have hc : ConvexFun fun u : EuclideanSpace ℝ ι ↦ ((∑ i, |u i| : ℝ) : EReal) := by
    simpa using convexFun_coe_iff.2 (convexOn_mul_sum_abs (ι := ι) zero_le_one)
  have hl : LowerSemicontinuous fun u : EuclideanSpace ℝ ι ↦ ((∑ i, |u i| : ℝ) : EReal) := by
    simpa using lowerSemicontinuous_coe_iff.2
      (continuous_mul_sum_abs (ι := ι) 1).lowerSemicontinuous
  obtain ⟨ys, h1, -⟩ := exists_kkt_of_intrinsicInterior (A := T) (B := (0 : K →L[ℝ] K)) (c := b)
    (g := fun _ : K ↦ ((0 : ℝ) : EReal)) hc (isProper_coe _) hl
    (convexFun_coe_iff.2 (convexOn_const (0 : ℝ) convex_univ)) (isProper_coe _)
    (lowerSemicontinuous_coe_iff.2 lowerSemicontinuous_const)
    (mem_intrinsicInterior_coe _ xs) (mem_intrinsicInterior_coe (fun _ ↦ 0) (0 : K))
    (by simpa using hxs) (zs := 0) (by simpa using hxs) (by
      rintro ⟨u, v⟩ (huv : T u + (0 : K →L[ℝ] K) v = b)
      have h := hmin (show u ∈ {u | T u = b} by simpa using huv)
      exact add_le_add (EReal.coe_le_coe_iff.2 h) le_rfl)
  refine ⟨ys, fun γ hγ N ↦ ?_⟩
  obtain ⟨hx', hy'⟩ := isProxADMMRun_zero_right_iff.1 (isProxADMMRun_basisPursuit hρ.ne' hα hx hy)
  have h := average_le_and_le_and_mul_norm_le_of_eq hc hρ (isPositive_linearizedProx hρ.le hαT)
    hx' hy' h1 hxs hγ N
  simp only [inner_linearizedProx_self, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  exact ⟨abs_le.2 ⟨by linarith [h.2.1], by linarith [h.1]⟩, h.2.2⟩

end BasisPursuit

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

/-- **ADMM for the decomposition of a matrix into a low-rank and a sparse part** (principal
component pursuit), `min ‖X‖_* + τ ∑ |X i j - M i j|` with the splitting `X - Z = M`: the iteration
with singular value thresholding for `X` (`ConvexAnalysis.prox_const_mul_nuclearNorm`), soft
thresholding of the entries for `Z` and `Y (k + 1) = Y k + ρ (X (k + 1) - Z (k + 1) - M)` is a run
of ADMM. -/
theorem isProxADMMRun_nuclearNorm_add_l1 (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hX : ∀ k, X (k + 1) = prox (fun U : Matrix m n ℝ ↦ ((ρ⁻¹ * nuclearNorm U : ℝ) : EReal))
      (Z k + M - ρ⁻¹ • Y k))
    (hZ : ∀ k, Z (k + 1) = (X (k + 1) - M + ρ⁻¹ • Y k).map (softThreshold (τ / ρ)))
    (hY : ∀ k, Y (k + 1) = Y k + ρ • (X (k + 1) - Z (k + 1) - M)) :
    IsProxADMMRun (fun V : Matrix m n ℝ ↦ ((nuclearNorm V : ℝ) : EReal))
      (fun V ↦ ((τ * ∑ p : m × n, |V p.1 p.2| : ℝ) : EReal))
      (ContinuousLinearMap.id ℝ (Matrix m n ℝ)) (-ContinuousLinearMap.id ℝ (Matrix m n ℝ)) M ρ 0 0
      X Z Y := by
  have hgc := convexOn_mul_sum_abs_entries (m := m) (n := n) hτ
  have hgl : Continuous fun V : Matrix m n ℝ ↦ τ * ∑ p : m × n, |V p.1 p.2| := by fun_prop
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
  have h := (isProxADMMRun_nuclearNorm_add_l1 hτ hρ hX hZ hY).average_comp_le_of_lipschitz
    (convexFun_coe_iff.2 convexOn_nuclearNorm) (isProper_coe _) hgc hρ
    ContinuousLinearMap.isPositive_zero ContinuousLinearMap.isPositive_zero
    (ℓ := τ * √(Fintype.card (m × n))) (by positivity) (fun V W : Matrix m n ℝ ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (V - W)), norm_sq_eq_sum_prod]
      simpa [EuclideanSpace.norm_eq] using mul_sum_abs_sub_le hτ
        (WithLp.toLp 2 fun p : m × n ↦ V p.1 p.2) (WithLp.toLp 2 fun p ↦ W p.1 p.2)) U N
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff, zero_apply, inner_zero_left, zero_add,
    ContinuousLinearMap.id_apply, Matrix.sub_apply] at h
  rw [sub_le_iff_le_add']
  exact h

end RobustPCA

end ConvexAnalysis
