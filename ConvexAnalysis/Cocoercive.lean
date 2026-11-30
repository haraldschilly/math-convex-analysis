/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Algorithms

/-!
# Cocoercive gradients and steps up to `2 / L`

## Main results

For a convex `f : H → ℝ` with an `L`-Lipschitz gradient `f'`, in the form
`‖f' x - f' y‖ ≤ L ‖x - y‖` of `Algorithms.lean`:

* `ConvexAnalysis.add_inner_add_norm_sub_sq_div_le`: the strengthened gradient inequality
  `f x + ⟪f' x, y - x⟫ + ‖f' y - f' x‖² / (2 L) ≤ f y`.
* `ConvexAnalysis.norm_sub_sq_le_mul_inner`: the **Baillon–Haddad theorem**, the gradient is
  cocoercive, `‖f' x - f' y‖² ≤ L ⟪f' x - f' y, x - y⟫`; `forall_norm_sub_sq_le_mul_inner_iff`
  is the equivalence of cocoercivity and the Lipschitz condition for `L ≥ 0`.
* `ConvexAnalysis.norm_sub_smul_sub_sub_smul_sq_le`: the gradient step `x ↦ x - γ f' x`,
  `γ ≥ 0`, satisfies `‖(x - γ f' x) - (y - γ f' y)‖² ≤ ‖x - y‖² - γ (2 / L - γ) ‖f' x - f' y‖²`;
  it is nonexpansive for `γ ≤ 2 / L` (`lipschitzWith_sub_smul`).
* **Gradient descent** `x (k + 1) = x k - γ f' (x k)` with `γ ∈ (0, 2 / L)` and a minimizer
  `x⋆` (the zeros of `f'`, `isMinOn_univ_iff_gradient_eq_zero`): sufficient decrease
  (`apply_sub_smul_le`, `gradientDescent_le_sub`), Fejér monotonicity
  (`gradientDescent_norm_sub_sq_le`, `gradientDescent_norm_sub_le`), the rate
  `f (x (N + 1)) - f x⋆ ≤ ‖x 0 - x⋆‖² / (γ (1 - γ L / 2) (N + 1))`
  (`gradientDescent_rate_of_mul_lt_two`), and `f' (x k) → 0` with summable `‖f' (x k)‖²`.
* The **forward–backward step** `T x = prox_{γ g} (x - γ f' x)`, which is
  `proxGradStep f' g γ⁻¹ x` (`proxGradStep_inv_eq`), for a proper lower semicontinuous convex
  `g` and `γ > 0`: its fixed points are the minimizers of `f + g`
  (`proxGradStep_inv_eq_self_iff`, via the optimality condition `-f' x ∈ ∂g x`,
  `hasSubgradientAt_neg_iff_forall_le`); it is averaged,
  `‖T x - T y‖² ≤ ‖x - y‖² - (1 - γ L / 2) ‖(x - T x) - (y - T y)‖²`
  (`norm_proxGradStep_inv_sub_proxGradStep_inv_sq_le`), hence nonexpansive for `γ ≤ 2 / L`
  (`lipschitzWith_proxGradStep_inv`).
* The **forward–backward method** `x (k + 1) = T (x k)` with `γ ∈ (0, 2 / L)` and a minimizer
  `x⋆` of `f + g`: Fejér monotonicity with the term `(1 - γ L / 2) ‖x (k + 1) - x k‖²`
  (`forwardBackward_norm_sub_sq_le`, `forwardBackward_norm_sub_le`), summable squared steps and
  asymptotic regularity `x (k + 1) - x k → 0` (`tendsto_forwardBackward_sub`).

The rate of gradient descent follows Nesterov: with `Δ k = f (x k) - f x⋆`,
`ω = γ (1 - γ L / 2)` and `r = ‖x 0 - x⋆‖`, convexity and Fejér monotonicity give
`Δ k ≤ r ‖f' (x k)‖`, so `Δ (k + 1) ≤ Δ k - (ω / r²) Δ k²`, and this recursion gives
`Δ N (1 + (ω / r²) N Δ 0) ≤ Δ 0`.

Not formalized here: convergence of the iterates (weak in Hilbert space, by Opial's lemma and the
demiclosedness of `id - T`; strong in finite dimension).

## Implementation notes

Mathlib PR #41501 (open) proves the Baillon–Haddad theorem for `LipschitzSmoothWith K f`
(`K : ℝ≥0`, the gradient `∇ f`) with the predicate
`CocoerciveWith K f := ∀ x y, ‖∇ f y - ∇ f x‖² ≤ K ⟪∇ f y - ∇ f x, y - x⟫` and the equivalence
`ConvexOn.cocoerciveWith_iff_lipschitzWith_gradient`. Here the gradient is a function `f'` with
`HasGradientAt f (f' x) x` and `L : ℝ`, as in `Algorithms.lean`, and no predicate is defined:
`norm_sub_sq_le_mul_inner hf hf' hL y x` is the body of `CocoerciveWith L f` for `f' = ∇ f`, and
`forall_norm_sub_sq_le_mul_inner_iff` is the equivalence (with `lipschitzWith_iff_norm_sub_le`
for `LipschitzWith`). The proofs here are independent of the PR.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 4, 18 and 28.
* A. Beck, *First-Order Methods in Optimization*, SIAM, 2017, Chapters 3, 5 and 10.
* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer, 2018, Chapter 2.
-/

@[expose] public section

open Set Filter Topology Finset
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H} {L : ℝ}

section Cocoercive

/-- The gradient inequality of a convex `f` with an `L`-Lipschitz gradient `f'`, strengthened by
the gradient difference [Beck, Chapter 5], [Nesterov, Chapter 2]:
`f x + ⟪f' x, y - x⟫ + ‖f' y - f' x‖² / (2 L) ≤ f y`. -/
theorem add_inner_add_norm_sub_sq_div_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (x y : H) :
    f x + ⟪f' x, y - x⟫_ℝ + ‖f' y - f' x‖ ^ 2 / (2 * L) ≤ f y := by
  set d := f' y - f' x
  -- compare `x` and `y` through the gradient step `y - d / L`
  have h1 := (hasSubgradientAt_coe_iff.1 (hasSubgradientAt_coe_of_hasGradientAt hf (hf' x)))
    (y - L⁻¹ • d)
  have h2 := descent_lemma hf' hL y (y - L⁻¹ • d)
  rw [show y - L⁻¹ • d - x = (y - x) - L⁻¹ • d by abel, inner_sub_left,
    real_inner_smul_left] at h1
  rw [show y - L⁻¹ • d - y = -(L⁻¹ • d) by abel, inner_neg_right, real_inner_smul_right,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL0.le), mul_pow] at h2
  have e : L⁻¹ * ⟪f' y, d⟫_ℝ - L⁻¹ * ⟪d, f' x⟫_ℝ = L⁻¹ * ‖d‖ ^ 2 := by
    rw [← mul_sub, real_inner_comm (f' x) d, ← inner_sub_left]
    exact congrArg _ (real_inner_self_eq_norm_sq d)
  have e2 : ‖d‖ ^ 2 / (2 * L) = L⁻¹ * ‖d‖ ^ 2 - L / 2 * (L⁻¹ ^ 2 * ‖d‖ ^ 2) := by
    field_simp
    ring
  rw [real_inner_comm (y - x) (f' x), e2]
  linarith

/-- **Baillon–Haddad theorem** [BC, Chapter 18]: the `L`-Lipschitz gradient `f'` of a convex `f`
is cocoercive, `‖f' x - f' y‖² ≤ L ⟪f' x - f' y, x - y⟫`, that is `f' / L` is firmly
nonexpansive. No sign of `L` is assumed: for `L ≤ 0` the gradient is constant. -/
theorem norm_sub_sq_le_mul_inner (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (x y : H) :
    ‖f' x - f' y‖ ^ 2 ≤ L * ⟪f' x - f' y, x - y⟫_ℝ := by
  rcases le_or_gt L 0 with hL0 | hL0
  · have h : ‖f' x - f' y‖ = 0 :=
      le_antisymm ((hL x y).trans (mul_nonpos_of_nonpos_of_nonneg hL0 (norm_nonneg _)))
        (norm_nonneg _)
    rw [norm_eq_zero.1 h]
    simp
  have h1 := add_inner_add_norm_sub_sq_div_le hf hf' hL0 hL x y
  have h2 := add_inner_add_norm_sub_sq_div_le hf hf' hL0 hL y x
  rw [norm_sub_rev (f' y) (f' x)] at h1
  have e : ⟪f' x - f' y, x - y⟫_ℝ = -(⟪f' x, y - x⟫_ℝ + ⟪f' y, x - y⟫_ℝ) := by
    rw [inner_sub_left, ← neg_sub x y, inner_neg_right]
    ring
  rw [e]
  have h3 : ‖f' x - f' y‖ ^ 2 / L ≤ -(⟪f' x, y - x⟫_ℝ + ⟪f' y, x - y⟫_ℝ) := by
    have : ‖f' x - f' y‖ ^ 2 / L = ‖f' x - f' y‖ ^ 2 / (2 * L) + ‖f' x - f' y‖ ^ 2 / (2 * L) := by
      field_simp
      ring
    linarith
  rwa [div_le_iff₀ hL0, mul_comm] at h3

/-- **Baillon–Haddad theorem**, equivalence form: for a convex `f` with gradient `f'` and `L ≥ 0`,
the gradient is `L`-cocoercive iff it is `L`-Lipschitz. The direction from cocoercivity needs
neither convexity nor the gradient. -/
theorem forall_norm_sub_sq_le_mul_inner_iff (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L) :
    (∀ x y, ‖f' x - f' y‖ ^ 2 ≤ L * ⟪f' x - f' y, x - y⟫_ℝ) ↔
      ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖ := by
  refine ⟨fun h x y ↦ ?_, fun hL ↦ norm_sub_sq_le_mul_inner hf hf' hL⟩
  have h1 := h x y
  have h2 := real_inner_le_norm (f' x - f' y) (x - y)
  rcases (norm_nonneg (f' x - f' y)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have h3 : ‖f' x - f' y‖ ^ 2 ≤ ‖f' x - f' y‖ * (L * ‖x - y‖) := by
    nlinarith
  rw [sq] at h3
  exact le_of_mul_le_mul_left h3 h0

/-- The gradient step `x ↦ x - γ f' x` of a convex `f` with an `L`-Lipschitz gradient `f'`, for
`γ ≥ 0` [Nesterov, Chapter 2]:
`‖(x - γ f' x) - (y - γ f' y)‖² ≤ ‖x - y‖² - γ (2 / L - γ) ‖f' x - f' y‖²`. -/
theorem norm_sub_smul_sub_sub_smul_sq_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {γ : ℝ} (hγ : 0 ≤ γ) (x y : H) :
    ‖x - γ • f' x - (y - γ • f' y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - γ * (2 / L - γ) * ‖f' x - f' y‖ ^ 2 := by
  have h := norm_sub_sq_le_mul_inner hf hf' hL x y
  have e : x - γ • f' x - (y - γ • f' y) = (x - y) - γ • (f' x - f' y) := by
    rw [smul_sub]
    abel
  rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ, mul_pow,
    real_inner_comm]
  have h' : 2 / L * ‖f' x - f' y‖ ^ 2 ≤ 2 * ⟪f' x - f' y, x - y⟫_ℝ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h' hγ]

/-- The gradient step `x ↦ x - γ f' x` is nonexpansive for `0 ≤ γ ≤ 2 / L`. -/
theorem lipschitzWith_sub_smul (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {γ : ℝ} (hγ : 0 ≤ γ)
    (hγL : γ * L ≤ 2) : LipschitzWith 1 fun x ↦ x - γ • f' x := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h := norm_sub_smul_sub_sub_smul_sq_le hf hf' hL0 hL hγ x y
  have h2 : 0 ≤ γ * (2 / L - γ) := by
    refine mul_nonneg hγ (sub_nonneg.2 ?_)
    rw [le_div_iff₀ hL0]
    exact hγL
  have h3 : ‖x - γ • f' x - (y - γ • f' y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [mul_nonneg h2 (sq_nonneg ‖f' x - f' y‖)]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h3

end Cocoercive

/-- If `c b k ≤ a k - a (k + 1)` with `c > 0`, `b ≥ 0` and `a ≥ 0`, then `b` is summable. -/
private theorem summable_of_mul_le_sub {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ k, 0 ≤ b k)
    (ha : ∀ k, 0 ≤ a k) (hab : ∀ k, c * b k ≤ a k - a (k + 1)) : Summable b := by
  have hsum : ∀ N, (∑ k ∈ range N, b k) * c ≤ a 0 - a N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, add_mul]
      linarith [hab N]
  refine summable_of_sum_range_le hb (c := a 0 / c) fun N ↦ ?_
  rw [le_div_iff₀ hc]
  linarith [hsum N, ha N]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A sequence with summable squared norms tends to `0`. -/
private theorem tendsto_zero_of_summable_norm_sq {v : ℕ → H}
    (h : Summable fun k ↦ ‖v k‖ ^ 2) : Tendsto v atTop (𝓝 0) := by
  have h1 := h.tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h1
  exact tendsto_zero_iff_norm_tendsto_zero.2 h1

/-- **Nesterov's recursion**: if `0 ≤ a (k + 1) ≤ a k - c a k²` with `c ≥ 0`, then
`a N (1 + c N a 0) ≤ a 0`. -/
private theorem mul_one_add_le_of_le_sub_mul_sq {a : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (ha0 : ∀ k, 0 ≤ a k) (ha : ∀ k, a (k + 1) ≤ a k - c * a k ^ 2) (N : ℕ) :
    a N * (1 + c * N * a 0) ≤ a 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hca : 0 ≤ c * a N := mul_nonneg hc (ha0 N)
    have hmono : a (N + 1) ≤ a N := by nlinarith [ha N]
    -- `1 / a (N + 1) ≥ 1 / a N + c`, multiplied out
    have h1 : a (N + 1) * (1 + c * a N) ≤ a N := by
      nlinarith [ha N, mul_le_mul_of_nonneg_left hmono hca]
    set D := 1 + c * N * a 0 + c * a 0
    have hD : 0 ≤ D := by
      have := mul_nonneg (mul_nonneg hc (Nat.cast_nonneg N)) (ha0 0)
      have := mul_nonneg hc (ha0 0)
      linarith
    have h2 : a (N + 1) * D * (1 + c * a N) ≤ a 0 * (1 + c * a N) := by
      have h3 := mul_le_mul_of_nonneg_right h1 hD
      have h4 : a N * D ≤ a 0 * (1 + c * a N) := by
        simp only [D]
        nlinarith [mul_le_mul_of_nonneg_left (ha0 N) (mul_nonneg hc (ha0 0))]
      nlinarith
    have h5 := le_of_mul_le_mul_right h2 (by linarith)
    push_cast
    linarith

section GradientDescent

variable {γ : ℝ} {x : ℕ → H} {xs : H}

/-- A minimizer of a function with a gradient is a zero of the gradient; no convexity is
needed. -/
theorem gradient_eq_zero_of_isMinOn (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hxs : IsMinOn f univ xs) : f' xs = 0 := by
  have h : HasSubgradientAt (fun y ↦ (f y : EReal)) 0 xs := by
    rw [hasSubgradientAt_coe_iff]
    intro y
    simpa using isMinOn_iff.1 hxs y (mem_univ y)
  exact (h.eq_of_hasGradientAt (hf' xs)).symm

/-- A point minimizes a convex `f` with gradient `f'` iff `f' x = 0`. -/
theorem isMinOn_univ_iff_gradient_eq_zero (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) : IsMinOn f univ xs ↔ f' xs = 0 := by
  refine ⟨gradient_eq_zero_of_isMinOn hf', fun h ↦ isMinOn_iff.2 fun y _ ↦ ?_⟩
  have h1 := (hasSubgradientAt_coe_iff.1 (hasSubgradientAt_coe_of_hasGradientAt hf (hf' xs))) y
  rwa [h, inner_zero_right, add_zero] at h1

/-- **Sufficient decrease** of a gradient step [Beck, Chapter 10], [Nesterov, Chapter 2]: for `f`
with an `L`-Lipschitz gradient `f'` and every `γ`, `f (x - γ f' x) ≤ f x - γ (1 - γ L / 2) ‖f' x‖²`.
No convexity is needed. -/
theorem apply_sub_smul_le (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (γ : ℝ) (x : H) :
    f (x - γ • f' x) ≤ f x - γ * (1 - γ * L / 2) * ‖f' x‖ ^ 2 := by
  have h := descent_lemma hf' hL x (x - γ • f' x)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  linarith

/-- Sufficient decrease along **gradient descent** `x (k + 1) = x k - γ f' (x k)`:
`f (x (k + 1)) ≤ f (x k) - γ (1 - γ L / 2) ‖f' (x k)‖²`. -/
theorem gradientDescent_le_sub (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hx : ∀ k, x (k + 1) = x k - γ • f' (x k))
    (k : ℕ) : f (x (k + 1)) ≤ f (x k) - γ * (1 - γ * L / 2) * ‖f' (x k)‖ ^ 2 :=
  hx k ▸ apply_sub_smul_le hf' hL γ (x k)

/-- **Fejér monotonicity of gradient descent** [Nesterov, Chapter 2]: for
`x (k + 1) = x k - γ f' (x k)` with `γ ≥ 0` and a minimizer `x⋆` of a convex `f` with an
`L`-Lipschitz gradient, `‖x (k + 1) - x⋆‖² ≤ ‖x k - x⋆‖² - γ (2 / L - γ) ‖f' (x k)‖²`. -/
theorem gradientDescent_norm_sub_sq_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 ≤ γ)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) (hxs : IsMinOn f univ xs) (k : ℕ) :
    ‖x (k + 1) - xs‖ ^ 2 ≤ ‖x k - xs‖ ^ 2 - γ * (2 / L - γ) * ‖f' (x k)‖ ^ 2 := by
  have h := norm_sub_smul_sub_sub_smul_sq_le hf hf' hL0 hL hγ (x k) xs
  rwa [gradient_eq_zero_of_isMinOn hf' hxs, smul_zero, sub_zero, sub_zero, ← hx k] at h

/-- **Fejér monotonicity of gradient descent** with step `0 ≤ γ ≤ 2 / L`:
`‖x (k + 1) - x⋆‖ ≤ ‖x k - x⋆‖` for a minimizer `x⋆`. -/
theorem gradientDescent_norm_sub_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 ≤ γ) (hγL : γ * L ≤ 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) (hxs : IsMinOn f univ xs) (k : ℕ) :
    ‖x (k + 1) - xs‖ ≤ ‖x k - xs‖ := by
  have h := (lipschitzWith_sub_smul hf hf' hL0 hL hγ hγL).dist_le_mul (x k) xs
  rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, gradient_eq_zero_of_isMinOn hf' hxs,
    smul_zero, sub_zero, ← hx k] at h

/-- **Rate of gradient descent** with a constant step `γ ∈ (0, 2 / L)` [Nesterov, Chapter 2]: for
a convex `f` with an `L`-Lipschitz gradient, `x (k + 1) = x k - γ f' (x k)` and a minimizer `x⋆`,
`f (x (N + 1)) - f x⋆ ≤ ‖x 0 - x⋆‖² / (γ (1 - γ L / 2) (N + 1))`. -/
theorem gradientDescent_rate_of_mul_lt_two (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) (hxs : IsMinOn f univ xs) (N : ℕ) :
    f (x (N + 1)) - f xs ≤ ‖x 0 - xs‖ ^ 2 / (γ * (1 - γ * L / 2) * (N + 1)) := by
  set ω := γ * (1 - γ * L / 2)
  have hω : 0 < ω := mul_pos hγ (by linarith)
  set a : ℕ → ℝ := fun k ↦ f (x k) - f xs
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ sub_nonneg.2 (isMinOn_iff.1 hxs _ (mem_univ _))
  have hdec : ∀ k, a (k + 1) ≤ a k - ω * ‖f' (x k)‖ ^ 2 := fun k ↦ by
    have := gradientDescent_le_sub hf' hL hx k
    simp only [a, ω]
    linarith
  set r := ‖x 0 - xs‖
  have hr : ∀ k, ‖x k - xs‖ ≤ r := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact (gradientDescent_norm_sub_le hf hf' hL0 hL hγ.le hγL.le hx hxs k).trans ih
  -- `a k ≤ ⟪f' (x k), x k - x⋆⟫ ≤ ‖f' (x k)‖ r`
  have hgrad : ∀ k, a k ≤ ‖f' (x k)‖ * r := by
    intro k
    have h1 := (hasSubgradientAt_coe_iff.1
      (hasSubgradientAt_coe_of_hasGradientAt hf (hf' (x k)))) xs
    have h2 := real_inner_le_norm (x k - xs) (f' (x k))
    have e : ⟪xs - x k, f' (x k)⟫_ℝ = -⟪x k - xs, f' (x k)⟫_ℝ := by
      rw [← neg_sub, inner_neg_left]
    have h3 := mul_le_mul_of_nonneg_left (hr k) (norm_nonneg (f' (x k)))
    simp only [a]
    nlinarith
  have hanti : Antitone a :=
    antitone_nat_of_succ_le fun k ↦ by nlinarith [hdec k, sq_nonneg ‖f' (x k)‖]
  have hden : 0 < ω * (N + 1) := by positivity
  rcases (norm_nonneg (x 0 - xs)).eq_or_lt with hr0 | hr0
  · -- `x 0 = x⋆`
    have hx0 : x 0 = xs := sub_eq_zero.1 (norm_eq_zero.1 hr0.symm)
    have h0 : a 0 = 0 := by simp [a, hx0]
    show a (N + 1) ≤ _
    rw [show r = 0 from hr0.symm, sq, zero_mul, zero_div]
    exact (hanti (Nat.zero_le _)).trans h0.le
  set c := ω / r ^ 2
  have hrec : ∀ k, a (k + 1) ≤ a k - c * a k ^ 2 := by
    intro k
    have h1 : a k ^ 2 ≤ ‖f' (x k)‖ ^ 2 * r ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (ha0 k) (hgrad k) 2
    have h2 : c * a k ^ 2 ≤ ω * ‖f' (x k)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h1 hω.le]
    linarith [hdec k]
  have key := mul_one_add_le_of_le_sub_mul_sq (by positivity) ha0 hrec (N + 1)
  rw [le_div_iff₀ hden]
  rcases (ha0 0).eq_or_lt with h00 | h00
  · rw [← h00, mul_zero, add_zero, mul_one] at key
    nlinarith [sq_nonneg r]
  · push_cast at key
    have h1 : a (N + 1) * c * (N + 1) * a 0 ≤ a 0 := by nlinarith [ha0 (N + 1)]
    have h2 : a (N + 1) * c * (N + 1) ≤ 1 := by
      rw [← mul_le_mul_iff_left₀ h00, one_mul]
      linarith
    have h3 : c * r ^ 2 = ω := div_mul_cancel₀ ω (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]

/-- Along gradient descent with a step `γ ∈ (0, 2 / L)`, the squared gradient norms are summable
when `f` has a minimizer. No convexity is needed. -/
theorem summable_gradientDescent_norm_sq (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) (hxs : IsMinOn f univ xs) :
    Summable fun k ↦ ‖f' (x k)‖ ^ 2 := by
  refine summable_of_mul_le_sub (a := fun k ↦ f (x k) - f xs) (c := γ * (1 - γ * L / 2))
    (mul_pos hγ (by linarith))
    (fun k ↦ sq_nonneg _) (fun k ↦ sub_nonneg.2 (isMinOn_iff.1 hxs _ (mem_univ _))) fun k ↦ ?_
  linarith [gradientDescent_le_sub hf' hL hx k]

/-- Along gradient descent with a step `γ ∈ (0, 2 / L)`, the gradients tend to `0` when `f` has
a minimizer. -/
theorem tendsto_gradientDescent_gradient (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) (hxs : IsMinOn f univ xs) :
    Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) :=
  tendsto_zero_of_summable_norm_sq (summable_gradientDescent_norm_sq hf' hL hγ hγL hx hxs)

end GradientDescent

section ForwardBackward

variable {g : H → EReal} {γ : ℝ}

omit [CompleteSpace H] in
/-- The proximal gradient step with step size `γ` is the forward–backward step
`prox_{γ g} (x - γ f' x)`. -/
theorem proxGradStep_inv_eq (f' : H → H) (g : H → EReal) (γ : ℝ) (x : H) :
    proxGradStep f' g γ⁻¹ x = prox (fun y ↦ (γ : EReal) * g y) (x - γ • f' x) := by
  simp only [proxGradStep, inv_inv]

/-- The fixed points of the forward–backward step `x ↦ prox_{γ g} (x - γ f' x)`, `γ > 0`, are
the points with `-f' x ∈ ∂g x`. No assumption on `f'` is needed. -/
theorem proxGradStep_inv_eq_self_iff_hasSubgradientAt (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) {x : H} :
    proxGradStep f' g γ⁻¹ x = x ↔ HasSubgradientAt g (-f' x) x := by
  rw [proxGradStep_inv_eq, hg.prox_const_mul_eq_iff hglsc hgp hγ, sub_sub_cancel_left, smul_neg,
    inv_smul_smul₀ hγ.ne']

/-- **Optimality condition** for `f + g` with a differentiable convex `f` [Beck, Chapter 3]: for
a proper convex `g` with `g x = s` finite, `x` minimizes `f + g` iff `-f' x ∈ ∂g x`. -/
theorem hasSubgradientAt_neg_iff_forall_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hgp : IsProper g) {x : H} {s : ℝ}
    (hs : g x = s) :
    HasSubgradientAt g (-f' x) x ↔ ∀ z (r : ℝ), g z = r → f x + s ≤ f z + r := by
  constructor
  · intro h z r hz
    have h1 := (hasSubgradientAt_iff_of_eq_coe hs).1 h z
    rw [hz, EReal.coe_le_coe_iff, inner_neg_right] at h1
    have h2 := (hasSubgradientAt_coe_iff.1 (hasSubgradientAt_coe_of_hasGradientAt hf (hf' x))) z
    linarith
  intro hmin
  rw [hasSubgradientAt_iff_of_eq_coe hs]
  intro y
  by_cases hytop : g y = ⊤
  · rw [hytop]
    exact le_top
  set r := (g y).toReal
  have hr : g y = r := (EReal.coe_toReal hytop (hgp.ne_bot y)).symm
  rw [hr, EReal.coe_le_coe_iff, inner_neg_right]
  -- the slope of `f` from `x` towards `y` is at least `s - r`
  have hlim := ((hf' x).hasFDerivAt.hasLineDerivAt (y - x)).tendsto_slope_zero_right
  rw [InnerProductSpace.toDual_apply_apply] at hlim
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), s - r ≤ t⁻¹ • (f (x + t • (y - x)) - f x) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hz : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hgz := hg.apply_smul_add_smul_le hs.le hr.le (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [hz] at hgz
    obtain ⟨rz, hrz⟩ : ∃ rz : ℝ, g (x + t • (y - x)) = rz :=
      ⟨_, (EReal.coe_toReal (hgz.trans_lt (EReal.coe_lt_top _)).ne (hgp.ne_bot _)).symm⟩
    rw [hrz, EReal.coe_le_coe_iff] at hgz
    have := hmin _ _ hrz
    rw [smul_eq_mul, le_inv_mul_iff₀ ht.1]
    nlinarith
  have := ge_of_tendsto hlim hev
  rw [real_inner_comm] at this
  linarith

/-- **Fixed points of the forward–backward step** [Beck, Chapter 10]: for `γ > 0`, `x` is a fixed
point of `x ↦ prox_{γ g} (x - γ f' x)` iff `g x = s` is finite and `x` minimizes `f + g`. -/
theorem proxGradStep_inv_eq_self_iff (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hγ : 0 < γ) {x : H} :
    proxGradStep f' g γ⁻¹ x = x ↔
      ∃ s : ℝ, g x = s ∧ ∀ z (r : ℝ), g z = r → f x + s ≤ f z + r := by
  rw [proxGradStep_inv_eq_self_iff_hasSubgradientAt hg hglsc hgp hγ]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h.exists_coe
    exact ⟨s, hs, (hasSubgradientAt_neg_iff_forall_le hf hf' hg hgp hs).1 h⟩
  · rintro ⟨s, hs, hmin⟩
    exact (hasSubgradientAt_neg_iff_forall_le hf hf' hg hgp hs).2 hmin

/-- The forward–backward step `T x = prox_{γ g} (x - γ f' x)` is **averaged**
[BC, Chapters 4 and 28]: for a convex `f` with an `L`-Lipschitz gradient, a proper lower
semicontinuous convex `g` and `γ > 0`,
`‖T x - T y‖² ≤ ‖x - y‖² - (1 - γ L / 2) ‖(x - T x) - (y - T y)‖²`. For `γ < 2 / L` this says that
`T` is `2 / (4 - γ L)`-averaged. -/
theorem norm_proxGradStep_inv_sub_proxGradStep_inv_sq_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (x y : H) :
    ‖proxGradStep f' g γ⁻¹ x - proxGradStep f' g γ⁻¹ y‖ ^ 2 ≤ ‖x - y‖ ^ 2 -
      (1 - γ * L / 2) * ‖(x - proxGradStep f' g γ⁻¹ x) - (y - proxGradStep f' g γ⁻¹ y)‖ ^ 2 := by
  set p := proxGradStep f' g γ⁻¹ x
  set q := proxGradStep f' g γ⁻¹ y
  -- firm nonexpansiveness of the backward step
  have hFN : ‖p - q‖ ^ 2 ≤ ⟪p - q, (x - γ • f' x) - (y - γ • f' y)⟫_ℝ := by
    simp only [p, q, proxGradStep_inv_eq]
    exact (hg.const_mul hγ.le).norm_prox_sub_prox_sq_le_inner
      (lowerSemicontinuous_const_mul hglsc hγ.le) (hgp.const_mul hγ) _ _
  -- cocoercivity of the forward step
  have hCC := norm_sub_sq_le_mul_inner hf hf' hL x y
  have e1 : (x - γ • f' x) - (y - γ • f' y) = (x - y) - γ • (f' x - f' y) := by
    rw [smul_sub]
    abel
  have e2 : (x - p) - (y - q) = (x - y) - (p - q) := by abel
  rw [e1, inner_sub_right, real_inner_smul_right] at hFN
  rw [e2]
  set e := x - y
  set Q := p - q
  set d := f' x - f' y
  -- `L ⟪e - Q, d⟫ ≤ ‖d‖² + L² / 4 ‖e - Q‖²`
  have hAM : L * (⟪d, e⟫_ℝ - ⟪Q, d⟫_ℝ) ≤
      ‖d‖ ^ 2 + L ^ 2 / 4 * (‖e‖ ^ 2 - 2 * ⟪Q, e⟫_ℝ + ‖Q‖ ^ 2) := by
    have h1 := real_inner_le_norm (e - Q) d
    rw [inner_sub_left, real_inner_comm d e] at h1
    have h2 : ‖e - Q‖ ^ 2 = ‖e‖ ^ 2 - 2 * ⟪Q, e⟫_ℝ + ‖Q‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    rw [← h2]
    nlinarith [mul_le_mul_of_nonneg_left h1 hL0.le, sq_nonneg (‖d‖ - L / 2 * ‖e - Q‖)]
  rw [norm_sub_sq_real e Q, real_inner_comm Q e]
  refine le_of_mul_le_mul_left ?_ hL0
  nlinarith [mul_le_mul_of_nonneg_left hFN hL0.le, mul_le_mul_of_nonneg_left hCC hγ.le,
    mul_le_mul_of_nonneg_left hAM hγ.le]

/-- The forward–backward step `x ↦ prox_{γ g} (x - γ f' x)` is nonexpansive for
`0 < γ ≤ 2 / L`. -/
theorem lipschitzWith_proxGradStep_inv (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 2) :
    LipschitzWith 1 (proxGradStep f' g γ⁻¹) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h := norm_proxGradStep_inv_sub_proxGradStep_inv_sq_le hf hf' hL0 hL hg hglsc hgp hγ x y
  have h2 : 0 ≤ 1 - γ * L / 2 := by linarith
  have h3 : ‖proxGradStep f' g γ⁻¹ x - proxGradStep f' g γ⁻¹ y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [mul_nonneg h2 (sq_nonneg
      ‖(x - proxGradStep f' g γ⁻¹ x) - (y - proxGradStep f' g γ⁻¹ y)‖)]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h3

/-- **Fejér monotonicity of the forward–backward step** [BC, Chapter 28]: for a minimizer `x⋆`
of `f + g` and `γ > 0`, `‖T x - x⋆‖² ≤ ‖x - x⋆‖² - (1 - γ L / 2) ‖T x - x‖²`, where
`T x = prox_{γ g} (x - γ f' x)`. -/
theorem proxGradStep_inv_norm_sub_sq_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) {xs : H} {s : ℝ}
    (hs : g xs = s) (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) (x : H) :
    ‖proxGradStep f' g γ⁻¹ x - xs‖ ^ 2 ≤
      ‖x - xs‖ ^ 2 - (1 - γ * L / 2) * ‖proxGradStep f' g γ⁻¹ x - x‖ ^ 2 := by
  have hfix := (proxGradStep_inv_eq_self_iff hf hf' hg hglsc hgp hγ).2 ⟨s, hs, hmin⟩
  have h := norm_proxGradStep_inv_sub_proxGradStep_inv_sq_le hf hf' hL0 hL hg hglsc hgp hγ x xs
  rwa [hfix, sub_self, sub_zero, norm_sub_rev x (proxGradStep f' g γ⁻¹ x)] at h

variable {x : ℕ → H} {xs : H} {s : ℝ}

/-- **Fejér monotonicity of the forward–backward method**
`x (k + 1) = prox_{γ g} (x k - γ f' (x k))` with `γ > 0` [BC, Chapter 28]: for a minimizer `x⋆`
of `f + g`,
`‖x (k + 1) - x⋆‖² ≤ ‖x k - x⋆‖² - (1 - γ L / 2) ‖x (k + 1) - x k‖²`. -/
theorem forwardBackward_norm_sub_sq_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ⁻¹ (x k)) (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) (k : ℕ) :
    ‖x (k + 1) - xs‖ ^ 2 ≤ ‖x k - xs‖ ^ 2 - (1 - γ * L / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
  rw [hx k]
  exact proxGradStep_inv_norm_sub_sq_le hf hf' hL0 hL hg hglsc hgp hγ hs hmin (x k)

/-- **Fejér monotonicity of the forward–backward method** with step `0 < γ ≤ 2 / L`:
`‖x (k + 1) - x⋆‖ ≤ ‖x k - x⋆‖` for every minimizer `x⋆` of `f + g`. -/
theorem forwardBackward_norm_sub_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ⁻¹ (x k)) (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) (k : ℕ) :
    ‖x (k + 1) - xs‖ ≤ ‖x k - xs‖ := by
  have h := forwardBackward_norm_sub_sq_le hf hf' hL0 hL hg hglsc hgp hγ hx hs hmin k
  have h2 : 0 ≤ 1 - γ * L / 2 := by linarith
  have h3 : ‖x (k + 1) - xs‖ ^ 2 ≤ ‖x k - xs‖ ^ 2 := by
    nlinarith [mul_nonneg h2 (sq_nonneg ‖x (k + 1) - x k‖)]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h3

/-- Along the forward–backward method with step `γ ∈ (0, 2 / L)`, the squared step lengths
`‖x (k + 1) - x k‖²` are summable when `f + g` has a minimizer. -/
theorem summable_forwardBackward_norm_sub_sq (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ⁻¹ (x k)) (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    Summable fun k ↦ ‖x (k + 1) - x k‖ ^ 2 := by
  refine summable_of_mul_le_sub (a := fun k ↦ ‖x k - xs‖ ^ 2) (c := 1 - γ * L / 2)
    (by linarith) (fun k ↦ sq_nonneg _) (fun k ↦ sq_nonneg _) fun k ↦ ?_
  linarith [forwardBackward_norm_sub_sq_le hf hf' hL0 hL hg hglsc hgp hγ hx hs hmin k]

/-- **Asymptotic regularity of the forward–backward method** with step `γ ∈ (0, 2 / L)`:
`x (k + 1) - x k → 0` when `f + g` has a minimizer. -/
theorem tendsto_forwardBackward_sub (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ⁻¹ (x k)) (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) :=
  tendsto_zero_of_summable_norm_sq
    (summable_forwardBackward_norm_sub_sq hf hf' hL0 hL hg hglsc hgp hγ hγL hx hs hmin)

end ForwardBackward

end ConvexAnalysis
