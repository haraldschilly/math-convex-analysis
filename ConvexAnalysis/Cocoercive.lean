/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Algorithms
public import ConvexAnalysis.Fejer
public import ConvexAnalysis.LineSearch
public import ConvexAnalysis.SmoothConvex

/-!
# Cocoercive operators, gradients and steps up to `2 / L`

A `1 / L`-cocoercive operator is `L`-Lipschitz, and gradient and forward–backward steps with it
stay nonexpansive, indeed averaged, for every step size below `2 / L`. By the Baillon–Haddad
theorem the gradient of a convex function with an `L`-Lipschitz gradient is `1 / L`-cocoercive,
which gives Fejér monotonicity and rates for gradient descent and the forward–backward method with
these steps.

## Main statements

For an operator `B : H → H` with `‖B x - B y‖² ≤ L ⟪B x - B y, x - y⟫` and `L ≥ 0` (for `L > 0`,
`B` is `1 / L`-**cocoercive**, that is `B / L` is firmly nonexpansive; for `L = 0`, `B` is
constant):

* `B` is `L`-Lipschitz, since `‖u‖² ≤ L ⟪u, v⟫` implies `‖u‖ ≤ L ‖v‖`
  (`ConvexAnalysis.norm_le_mul_norm_of_norm_sq_le_mul_inner`, in `Averaged.lean`).
* `ConvexAnalysis.norm_sub_smul_sub_sub_smul_sq_le`: the forward step `x ↦ x - γ B x`, `γ ≥ 0`,
  satisfies `‖(x - γ B x) - (y - γ B y)‖² ≤ ‖x - y‖² - γ (2 / L - γ) ‖B x - B y‖²` (`L > 0`); it is
  nonexpansive for `γ ≤ 2 / L` (`ConvexAnalysis.lipschitzWith_sub_smul`) and `γ L / 2`-averaged for
  `0 < γ < 2 / L` (`ConvexAnalysis.isAveraged_sub_smul`).
* `ConvexAnalysis.norm_proxGradStep_sub_proxGradStep_sq_le`: the **forward–backward step**
  `T x = prox_{γ g} (x - γ B x)`, which is `proxGradStep B g γ x`, for a proper lower semicontinuous
  convex `g` and `γ > 0`, satisfies
  `‖T x - T y‖² ≤ ‖x - y‖² - (1 - γ L / 2) ‖(x - T x) - (y - T y)‖²`; so it is
  `2 / (4 - γ L)`-averaged for `γ < 2 / L` (`ConvexAnalysis.isAveraged_proxGradStep`) and
  nonexpansive for `γ ≤ 2 / L` (`ConvexAnalysis.lipschitzWith_proxGradStep`). The same holds with
  any firmly nonexpansive map in place of `prox_{γ g}`, for example a resolvent
  (`ConvexAnalysis.IsFirmlyNonexpansive.norm_apply_sub_smul_sub_sq_le`,
  `ConvexAnalysis.IsFirmlyNonexpansive.isAveraged_comp_sub_smul`); forward–backward splitting for
  maximal monotone operators is in `Splitting.lean`.

For a convex `f : H → ℝ` with an `L`-Lipschitz gradient `f'`, in the form
`‖f' x - f' y‖ ≤ L ‖x - y‖` of `Algorithms.lean`:

* `ConvexAnalysis.add_inner_add_norm_sub_sq_div_le`: the strengthened gradient inequality
  `f x + ⟪f' x, y - x⟫ + ‖f' y - f' x‖² / (2 L) ≤ f y`.
* `ConvexAnalysis.norm_sub_sq_le_mul_inner`: the **Baillon–Haddad theorem**, the gradient is
  cocoercive, `‖f' x - f' y‖² ≤ L ⟪f' x - f' y, x - y⟫`;
  `ConvexAnalysis.forall_norm_sub_sq_le_mul_inner_iff` is the equivalence of this inequality and the
  Lipschitz condition for `L ≥ 0`. So the results on cocoercive operators apply to `B = f'`:
  `ConvexAnalysis.ConvexOn.norm_sub_smul_sub_sub_smul_sq_le`,
  `ConvexAnalysis.ConvexOn.lipschitzWith_sub_smul`,
  `ConvexAnalysis.ConvexOn.norm_proxGradStep_sub_proxGradStep_sq_le`,
  `ConvexAnalysis.ConvexOn.isAveraged_proxGradStep` and
  `ConvexAnalysis.ConvexOn.lipschitzWith_proxGradStep`. Both inequalities need only the descent
  inequality `f y ≤ f x + ⟪f' x, y - x⟫ + L / 2 ‖y - x‖²`
  (`ConvexAnalysis.add_inner_add_norm_sub_sq_div_le_of_descent`,
  `ConvexAnalysis.norm_sub_sq_le_mul_inner_of_descent`).
* `ConvexAnalysis.convexOn_div_two_mul_norm_sq_sub_iff`: for convex `f` and `L ≥ 0`, the gradient
  is `L`-Lipschitz iff `(L / 2) ‖·‖² - f` is convex ([Beck, Theorem 5.8][Beck], (i) ⇔ (v) in a
  Euclidean norm); the
  direction from the Lipschitz condition, `ConvexAnalysis.convexOn_div_two_mul_norm_sq_sub`, holds
  on every convex set without convexity of `f`.
* For a `μ`-strongly convex `f`, `μ ≤ L`: the cocoercivity inequality
  `μ L ‖x - y‖² + ‖f' x - f' y‖² ≤ (μ + L) ⟪f' x - f' y, x - y⟫` of
  [Nesterov, Theorem 2.1.12][Nesterov]
  (`ConvexAnalysis.mul_norm_sub_sq_add_norm_sub_sq_le_of_strongConvexOn`), and for `0 ≤ μ` and
  steps `0 ≤ γ ≤ 2 / (L + μ)` the gradient step contracts with the factor `1 - γ μ`
  (`ConvexAnalysis.norm_sub_smul_sub_sub_smul_le_of_strongConvexOn`, which sharpens the factor of
  [Nesterov, Theorem 2.1.15][Nesterov]); so gradient descent and the forward–backward method
  converge linearly, `‖x N - x⋆‖ ≤ (1 - γ μ)ᴺ ‖x 0 - x⋆‖`
  (`ConvexAnalysis.gradientDescent_norm_sub_le_of_strongConvexOn`,
  `ConvexAnalysis.forwardBackward_norm_sub_le_of_strongConvexOn`).
* **Gradient descent** `x (k + 1) = x k - γ f' (x k)` with `γ ∈ (0, 2 / L)` and a minimizer `x⋆`
  (the zeros of `f'`, `ConvexAnalysis.isMinOn_univ_iff_gradient_eq_zero`): sufficient decrease
  (`ConvexAnalysis.apply_sub_smul_gradient_le`, `ConvexAnalysis.gradientDescent_le_sub`), which
  bounds the gradient by the suboptimality, `‖f' x‖² ≤ 2 L (f x - inf f)`, with no convexity
  (`ConvexAnalysis.norm_sq_le_two_mul_mul_sub_of_forall_le`,
  `ConvexAnalysis.norm_sq_le_two_mul_mul_sub_of_isMinOn`), Fejér monotonicity
  (`ConvexAnalysis.gradientDescent_norm_sub_sq_le`, `ConvexAnalysis.gradientDescent_fejerMonotone`),
  and the rate
  `f (x (N + 1)) - f x⋆ ≤ ‖x 0 - x⋆‖² / (γ (1 - γ L / 2) (N + 1))`
  (`ConvexAnalysis.gradientDescent_rate_of_mul_lt_two`), a consequence of the bound
  `f (x N) - f x⋆ ≤ Δ 0 r² / (r² + γ (1 - γ L / 2) N Δ 0)` of [Nesterov, Theorem 2.1.14][Nesterov]
  with `Δ 0 = f (x 0) - f x⋆` and `r = ‖x 0 - x⋆‖`
  (`ConvexAnalysis.gradientDescent_le_mul_div_of_mul_lt_two`). For `f` bounded below, without
  convexity, `‖f' (x k)‖²` is summable and `f' (x k) → 0`
  (`ConvexAnalysis.gradientDescent_summable_norm_sq`,
  `ConvexAnalysis.gradientDescent_tendsto_gradient`; [Nesterov, Section 1.2.3][Nesterov], (1.2.20)
  and (1.2.21)).
* **Fermat's rule** for a proper convex `g` plus a differentiable function that need not be convex:
  `ConvexAnalysis.le_add_of_isMinOn_coe_add` with a derivative within `dom g` in a normed space,
  `ConvexAnalysis.ConvexFun.hasSubgradientAt_neg_of_isMinOn_add` with a gradient.
* The **forward–backward step** for `B = f'`: its fixed points are the minimizers of `f + g`
  (`ConvexAnalysis.proxGradStep_eq_self_iff`, via the optimality condition `-f' x ∈ ∂g x`,
  `ConvexAnalysis.hasSubgradientAt_neg_iff_isMinOn`).
* The **forward–backward method** `x (k + 1) = T (x k)` with `γ ∈ (0, 2 / L)` and a minimizer `x⋆`
  of `f + g`: Fejér monotonicity with the term `(1 - γ L / 2) ‖x (k + 1) - x k‖²`
  (`ConvexAnalysis.forwardBackward_norm_sub_sq_le`, `ConvexAnalysis.forwardBackward_fejerMonotone`),
  summable squared steps and asymptotic regularity `x (k + 1) - x k → 0`
  (`ConvexAnalysis.forwardBackward_summable_norm_sub_sq`,
  `ConvexAnalysis.forwardBackward_tendsto_sub`), from the results on averaged maps in `Fejer.lean`.

* The **proximal gradient method for nonconvex `f`** with an `L`-Lipschitz gradient: sufficient
  decrease `F x⁺ ≤ F x - (1 / γ - L / 2) ‖x⁺ - x‖²` for every step `γ > 0`
  (`ConvexAnalysis.proxGradStep_le_sub_norm_sq`, [Beck, Lemma 10.4][Beck]); for `γ ≤ 2 / L` and
  `F = f + g` bounded below by `m` along the iterates, the gradient mapping
  `G (x k) = (x k - x (k + 1)) / γ` satisfies `min_{k ≤ N} γ (1 - γ L / 2) (N + 1) ‖G (x k)‖² ≤
  F (x 0) - m` (`ConvexAnalysis.forwardBackward_exists_mul_norm_sq_le`,
  [Beck, Theorem 10.15 (c)][Beck]), and for `γ < 2 / L` it tends to `0`
  (`ConvexAnalysis.forwardBackward_tendsto_sub_of_bddBelow`).

Minimizers of `f + g` are written `IsMinOn (fun w ↦ (f w : EReal) + g w) univ x⋆`.

The rate of gradient descent follows the proof of [Nesterov, Theorem 2.1.14][Nesterov]: with
`Δ k = f (x k) - f x⋆`, `ω = γ (1 - γ L / 2)` and `r = ‖x 0 - x⋆‖`, convexity and Fejér
monotonicity give `Δ k ≤ r ‖f' (x k)‖`, so `Δ (k + 1) ≤ Δ k - (ω / r²) Δ k²`, and this recursion
gives `Δ N (1 + (ω / r²) N Δ 0) ≤ Δ 0`.

The iterates of both methods converge, weakly in Hilbert space and in norm in finite dimension:
see `IterateConvergence.lean`.

## Implementation notes

Mathlib PR #41501 (open) proves the Baillon–Haddad theorem for `LipschitzSmoothWith K f` (`K : ℝ≥0`,
the gradient `∇ f`) with the predicate
`CocoerciveWith K f := ∀ x y, ‖∇ f y - ∇ f x‖² ≤ K ⟪∇ f y - ∇ f x, y - x⟫` and the equivalence
`ConvexOn.cocoerciveWith_iff_lipschitzWith_gradient`. Here the gradient is a function `f'` with
`HasGradientAt f (f' x) x` and `L : ℝ`, as in `Algorithms.lean`, and no cocoercivity predicate is
defined: cocoercivity of an operator `B` is the hypothesis
`∀ x y, ‖B x - B y‖² ≤ L ⟪B x - B y, x - y⟫`, `ConvexAnalysis.norm_sub_sq_le_mul_inner hf hf' hL` is
this hypothesis for `B = f'` (the body of `CocoerciveWith L f` for `f' = ∇ f`), and
`ConvexAnalysis.forall_norm_sub_sq_le_mul_inner_iff` is the equivalence (with
`lipschitzWith_iff_norm_sub_le` for `LipschitzWith`). The proofs here are independent of the PR.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 4, 5, 18, 26 and 28.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Theorems 3.72, 5.8 and
  10.15, Lemma 10.4 and Corollary 10.8.
* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Section
  1.2.3 and Theorems 2.1.5, 2.1.12, 2.1.14 and 2.1.15.
* [J.-B. Baillon, G. Haddad, *Quelques propriétés des opérateurs angle-bornés et n-cycliquement
  monotones*][BaillonHaddad1977], Israel J. Math. 26 (1977), 137–150.

## Tags

cocoercive operator, Baillon–Haddad theorem, averaged operator, gradient descent,
forward–backward method, proximal gradient method, Fejér monotonicity, strong convexity, linear
convergence, gradient mapping
-/

@[expose] public section

open Set Filter Topology Finset Function
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L γ : ℝ}

section Cocoercive

variable {B : H → H}

/-- If `‖u‖² ≤ L ⟪u, v⟫` with `L ≥ 0`, then `⟪u, v⟫ ≥ 0`: a cocoercive operator is monotone. -/
theorem inner_nonneg_of_norm_sq_le_mul_inner {u v : H} (hL0 : 0 ≤ L)
    (h : ‖u‖ ^ 2 ≤ L * ⟪u, v⟫_ℝ) : 0 ≤ ⟪u, v⟫_ℝ := by
  by_contra hneg
  push Not at hneg
  have h1 : ‖u‖ ^ 2 ≤ 0 := h.trans (mul_nonpos_of_nonneg_of_nonpos hL0 hneg.le)
  have hu : u = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg u]
  rw [hu, inner_zero_left] at hneg
  exact lt_irrefl _ hneg

/-- The forward step `x ↦ x - γ B x` of an operator `B` with
`‖B x - B y‖² ≤ L ⟪B x - B y, x - y⟫`, for `γ ≥ 0` and any `L`:
`‖(x - γ B x) - (y - γ B y)‖² ≤ ‖x - y‖² - γ (2 - γ L) ⟪B x - B y, x - y⟫`. -/
private theorem norm_sub_smul_sub_sub_smul_sq_le_inner
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 ≤ γ) (x y : H) :
    ‖x - γ • B x - (y - γ • B y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - γ * (2 - γ * L) * ⟪B x - B y, x - y⟫_ℝ := by
  have e : x - γ • B x - (y - γ • B y) = (x - y) - γ • (B x - B y) := by
    rw [smul_sub]
    abel
  rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ, mul_pow,
    real_inner_comm]
  nlinarith [mul_le_mul_of_nonneg_left (hB x y) (sq_nonneg γ)]

/-- The forward step `x ↦ x - γ B x` of a `1 / L`-cocoercive operator `B`,
`‖B x - B y‖² ≤ L ⟪B x - B y, x - y⟫`, for `γ ≥ 0` [BC, Propositions 4.35 and 4.39][BC]:
`‖(x - γ B x) - (y - γ B y)‖² ≤ ‖x - y‖² - γ (2 / L - γ) ‖B x - B y‖²`. -/
theorem norm_sub_smul_sub_sub_smul_sq_le (hL0 : 0 < L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 ≤ γ) (x y : H) :
    ‖x - γ • B x - (y - γ • B y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - γ * (2 / L - γ) * ‖B x - B y‖ ^ 2 := by
  have h := hB x y
  have e : x - γ • B x - (y - γ • B y) = (x - y) - γ • (B x - B y) := by
    rw [smul_sub]
    abel
  rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ, mul_pow,
    real_inner_comm]
  have h' : 2 / L * ‖B x - B y‖ ^ 2 ≤ 2 * ⟪B x - B y, x - y⟫_ℝ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h' hγ]

/-- The forward step `x ↦ x - γ B x` of a `1 / L`-cocoercive `B`, `L ≥ 0`, is nonexpansive for
`0 ≤ γ ≤ 2 / L` ([BC, Proposition 4.39][BC] for `0 < γ < 2 / L`). -/
theorem lipschitzWith_sub_smul (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 ≤ γ) (hγL : γ * L ≤ 2) :
    LipschitzWith 1 fun x ↦ x - γ • B x := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h := norm_sub_smul_sub_sub_smul_sq_le_inner hB hγ x y
  have h2 : 0 ≤ γ * (2 - γ * L) * ⟪B x - B y, x - y⟫_ℝ :=
    mul_nonneg (mul_nonneg hγ (by linarith)) (inner_nonneg_of_norm_sq_le_mul_inner hL0 (hB x y))
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (by linarith)

/-- The forward step `x ↦ x - γ B x` of a `1 / L`-cocoercive `B` with `0 < γ < 2 / L` is
`γ L / 2`-averaged [BC, Proposition 4.39][BC]. -/
theorem isAveraged_sub_smul (hL0 : 0 < L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ) (hγL : γ * L < 2) :
    IsAveraged (γ * L / 2) fun x ↦ x - γ • B x := by
  refine ⟨⟨by positivity, by linarith⟩, fun x y ↦ ?_⟩
  have h := norm_sub_smul_sub_sub_smul_sq_le hL0 hB hγ.le x y
  have e : x - (x - γ • B x) - (y - (y - γ • B y)) = γ • (B x - B y) := by
    rw [smul_sub]
    abel
  have e2 : (1 - γ * L / 2) / (γ * L / 2) * (γ ^ 2 * ‖B x - B y‖ ^ 2) =
      γ * (2 / L - γ) * ‖B x - B y‖ ^ 2 := by
    field_simp
  rw [e, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow, e2]
  exact h

/-- The **forward–backward map** `T x = P (x - γ B x)` of a firmly nonexpansive `P` and a
`1 / L`-cocoercive `B`, `L ≥ 0`, `γ ≥ 0`, satisfies
`‖T x - T y‖² ≤ ‖x - y‖² - (1 - γ L / 2) ‖(x - T x) - (y - T y)‖²`, which is
[BC, Proposition 26.1 (iv)(d)][BC] in the form of [BC, Proposition 4.35 (iii)][BC] (there for
`P = J_{γ A}`, a resolvent, and `B` `β`-cocoercive with `β = 1 / L > 0`), from
[BC, Propositions 4.39 and 4.44][BC]. For `L = 0` the operator `B` is constant and `T` is firmly
nonexpansive. -/
theorem IsFirmlyNonexpansive.norm_apply_sub_smul_sub_sq_le {P : H → H}
    (hP : IsFirmlyNonexpansive P) (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 ≤ γ) (x y : H) :
    ‖P (x - γ • B x) - P (y - γ • B y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 -
      (1 - γ * L / 2) * ‖(x - P (x - γ • B x)) - (y - P (y - γ • B y))‖ ^ 2 := by
  set p := P (x - γ • B x)
  set q := P (y - γ • B y)
  -- firm nonexpansiveness of the backward step
  have hFN : ‖p - q‖ ^ 2 ≤ ⟪p - q, (x - γ • B x) - (y - γ • B y)⟫_ℝ := hP _ _
  -- cocoercivity of the forward step
  have hCC := hB x y
  have e1 : (x - γ • B x) - (y - γ • B y) = (x - y) - γ • (B x - B y) := by
    rw [smul_sub]
    abel
  have e2 : (x - p) - (y - q) = (x - y) - (p - q) := by abel
  rw [e1, inner_sub_right, real_inner_smul_right] at hFN
  rw [e2]
  set e := x - y
  set Q := p - q
  set d := B x - B y
  rw [norm_sub_sq_real e Q, real_inner_comm Q e]
  rcases hL0.eq_or_lt with rfl | hL0
  · -- `L = 0`: `B` is constant
    have hd : d = 0 := by
      rw [← norm_eq_zero]
      nlinarith [norm_nonneg d]
    rw [hd, inner_zero_right, mul_zero, sub_zero] at hFN
    nlinarith
  -- `L ⟪e - Q, d⟫ ≤ ‖d‖² + L² / 4 ‖e - Q‖²`
  have hAM : L * (⟪d, e⟫_ℝ - ⟪Q, d⟫_ℝ) ≤
      ‖d‖ ^ 2 + L ^ 2 / 4 * (‖e‖ ^ 2 - 2 * ⟪Q, e⟫_ℝ + ‖Q‖ ^ 2) := by
    have h1 := real_inner_le_norm (e - Q) d
    rw [inner_sub_left, real_inner_comm d e] at h1
    have h2 : ‖e - Q‖ ^ 2 = ‖e‖ ^ 2 - 2 * ⟪Q, e⟫_ℝ + ‖Q‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    rw [← h2]
    nlinarith [mul_le_mul_of_nonneg_left h1 hL0.le, sq_nonneg (‖d‖ - L / 2 * ‖e - Q‖)]
  refine le_of_mul_le_mul_left ?_ hL0
  nlinarith [mul_le_mul_of_nonneg_left hFN hL0.le, mul_le_mul_of_nonneg_left hCC hγ,
    mul_le_mul_of_nonneg_left hAM hγ]

/-- The forward–backward map `x ↦ P (x - γ B x)` of a firmly nonexpansive `P` and a
`1 / L`-cocoercive `B`, `L ≥ 0`, is `2 / (4 - γ L)`-averaged for `0 ≤ γ < 2 / L`
[BC, Proposition 26.1 (iv)(d)][BC] (there for `P = J_{γ A}`, a resolvent, `γ > 0`, and `B`
`β`-cocoercive with `β = 1 / L > 0`; `L = 0`, a constant `B`, is included here). -/
theorem IsFirmlyNonexpansive.isAveraged_comp_sub_smul {P : H → H} (hP : IsFirmlyNonexpansive P)
    (hL0 : 0 ≤ L) (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 ≤ γ)
    (hγL : γ * L < 2) : IsAveraged (2 / (4 - γ * L)) fun x ↦ P (x - γ • B x) := by
  have h := IsAveraged.of_norm_sub_sq_le_sub (by linarith)
    (hP.norm_apply_sub_smul_sub_sq_le hL0 hB hγ)
  have e : (1 + (1 - γ * L / 2))⁻¹ = 2 / (4 - γ * L) := by
    have : 4 - γ * L ≠ 0 := by linarith
    field_simp
    ring
  rwa [e] at h

end Cocoercive

section ForwardBackwardStep

variable [CompleteSpace H] {B : H → H} {g : H → EReal}

/-- The forward–backward step `T x = prox_{γ g} (x - γ B x)` of a `1 / L`-cocoercive `B`, `L ≥ 0`,
satisfies, for a proper lower semicontinuous convex `g` and `γ > 0`,
`‖T x - T y‖² ≤ ‖x - y‖² - (1 - γ L / 2) ‖(x - T x) - (y - T y)‖²`, which is
[BC, Proposition 26.1 (iv)(d)][BC] in the form of [BC, Proposition 4.35 (iii)][BC], from
[BC, Propositions 4.39 and 4.44][BC]. [BC] has a resolvent `J_{γ A}` in place of `prox_{γ g}`
and `L > 0`; the form with any firmly nonexpansive map is
`ConvexAnalysis.IsFirmlyNonexpansive.norm_apply_sub_smul_sub_sq_le`. So `T` is averaged
for `γ < 2 / L` (`isAveraged_proxGradStep`) and nonexpansive for `γ ≤ 2 / L`
(`lipschitzWith_proxGradStep`). For `L = 0` the operator `B` is constant and `T` is firmly
nonexpansive. -/
theorem norm_proxGradStep_sub_proxGradStep_sq_le (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (x y : H) :
    ‖proxGradStep B g γ x - proxGradStep B g γ y‖ ^ 2 ≤ ‖x - y‖ ^ 2 -
      (1 - γ * L / 2) * ‖(x - proxGradStep B g γ x) - (y - proxGradStep B g γ y)‖ ^ 2 :=
  ((hg.const_mul hγ.le).isFirmlyNonexpansive_prox (lowerSemicontinuous_const_mul hglsc hγ.le)
    (hgp.const_mul hγ)).norm_apply_sub_smul_sub_sq_le hL0 hB hγ.le x y

/-- The forward–backward step `x ↦ prox_{γ g} (x - γ B x)` of a `1 / L`-cocoercive `B`, `L ≥ 0`,
is `2 / (4 - γ L)`-averaged for `0 < γ < 2 / L` [BC, Proposition 26.1 (iv)(d)][BC] (there for
`L > 0`). -/
theorem isAveraged_proxGradStep (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2) :
    IsAveraged (2 / (4 - γ * L)) (proxGradStep B g γ) :=
  ((hg.const_mul hγ.le).isFirmlyNonexpansive_prox (lowerSemicontinuous_const_mul hglsc hγ.le)
    (hgp.const_mul hγ)).isAveraged_comp_sub_smul hL0 hB hγ.le hγL

/-- The forward–backward step `x ↦ prox_{γ g} (x - γ B x)` of a `1 / L`-cocoercive `B`, `L ≥ 0`,
is nonexpansive for `0 < γ ≤ 2 / L`. -/
theorem lipschitzWith_proxGradStep (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 2) :
    LipschitzWith 1 (proxGradStep B g γ) :=
  lipschitzWith_of_norm_sub_sq_le_sub (by linarith)
    (norm_proxGradStep_sub_proxGradStep_sq_le hL0 hB hg hglsc hgp hγ)

end ForwardBackwardStep

/-- **Nesterov's recursion**, from the proof of [Nesterov, Theorem 2.1.14][Nesterov]: if
`0 ≤ a (k + 1) ≤ a k - c a k²` with `c ≥ 0`, then `a N (1 + c N a 0) ≤ a 0`. -/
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

section Smooth

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H}

/-- The gradient inequality of a convex `f` strengthened by the gradient difference, from the
descent inequality `f y ≤ f x + ⟪f' x, y - x⟫ + L / 2 ‖y - x‖²` with `L ≥ 0` (the proof of
[Beck, Theorem 5.8][Beck], (ii) ⇒ (iii), and of (2.1.10) in [Nesterov, Theorem 2.1.5][Nesterov]):
`f x + ⟪f' x, y - x⟫ + ‖f' y - f' x‖² / (2 L) ≤ f y`. For `L = 0` the added term is `0` (division
by `0` is `0`), and this is the gradient inequality. -/
theorem add_inner_add_norm_sub_sq_div_le_of_descent (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hD : ∀ x y, f y ≤ f x + ⟪f' x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) (x y : H) :
    f x + ⟪f' x, y - x⟫_ℝ + ‖f' y - f' x‖ ^ 2 / (2 * L) ≤ f y :=
  add_inner_add_norm_sub_sq_div_le_of_forall_le
    (fun x y ↦ ConvexOn.add_hasGradientAt_le hf (mem_univ x) (mem_univ y) (hf' x)) hL0 hD x y

/-- The gradient inequality of a convex `f` with an `L`-Lipschitz gradient `f'`, strengthened by
the gradient difference [Beck, Theorem 5.8 (iii)][Beck], (2.1.10) in
[Nesterov, Theorem 2.1.5][Nesterov]: `f x + ⟪f' x, y - x⟫ + ‖f' y - f' x‖² / (2 L) ≤ f y`. Beck
and Nesterov work in finite dimension (Beck with any norm); here `H` is a real Hilbert space. -/
theorem add_inner_add_norm_sub_sq_div_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (x y : H) :
    f x + ⟪f' x, y - x⟫_ℝ + ‖f' y - f' x‖ ^ 2 / (2 * L) ≤ f y :=
  add_inner_add_norm_sub_sq_div_le_of_descent hf hf' hL0.le (descent_lemma hf' hL) x y

/-- **Baillon–Haddad theorem** from the descent inequality ([Beck, Theorem 5.8][Beck], (ii) ⇒
(iv); (2.1.11) in [Nesterov, Theorem 2.1.5][Nesterov]): for a convex `f` with gradient `f'` and
`f y ≤ f x + ⟪f' x, y - x⟫ + L / 2 ‖y - x‖²` for all `x`, `y`, with `L ≥ 0`,
`‖f' x - f' y‖² ≤ L ⟪f' x - f' y, x - y⟫`. For `L = 0` the gradient is constant. -/
theorem norm_sub_sq_le_mul_inner_of_descent (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hD : ∀ x y, f y ≤ f x + ⟪f' x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) (x y : H) :
    ‖f' x - f' y‖ ^ 2 ≤ L * ⟪f' x - f' y, x - y⟫_ℝ := by
  have e : ⟪f' x - f' y, x - y⟫_ℝ = -(⟪f' x, y - x⟫_ℝ + ⟪f' y, x - y⟫_ℝ) := by
    rw [inner_sub_left, ← neg_sub x y, inner_neg_right]
    ring
  -- the inequality for every `M > 0` with the descent inequality
  have hM : ∀ M, 0 < M → L ≤ M → ‖f' x - f' y‖ ^ 2 ≤ M * ⟪f' x - f' y, x - y⟫_ℝ := by
    intro M hM0 hLM
    have hD' : ∀ x y, f y ≤ f x + ⟪f' x, y - x⟫_ℝ + M / 2 * ‖y - x‖ ^ 2 := fun x y ↦
      (hD x y).trans (by gcongr)
    have h1 := add_inner_add_norm_sub_sq_div_le_of_descent hf hf' hM0.le hD' x y
    have h2 := add_inner_add_norm_sub_sq_div_le_of_descent hf hf' hM0.le hD' y x
    rw [norm_sub_rev (f' y) (f' x)] at h1
    rw [e]
    have h3 : ‖f' x - f' y‖ ^ 2 / M ≤ -(⟪f' x, y - x⟫_ℝ + ⟪f' y, x - y⟫_ℝ) := by
      have : ‖f' x - f' y‖ ^ 2 / M =
          ‖f' x - f' y‖ ^ 2 / (2 * M) + ‖f' x - f' y‖ ^ 2 / (2 * M) := by
        field_simp
        ring
      linarith
    rwa [div_le_iff₀ hM0, mul_comm] at h3
  rcases hL0.eq_or_lt with rfl | hL0
  · -- `L = 0`: let `M ↓ 0`
    rw [zero_mul]
    by_contra hpos
    push Not at hpos
    set c := ⟪f' x - f' y, x - y⟫_ℝ
    have h := hM (‖f' x - f' y‖ ^ 2 / (2 * (|c| + 1))) (by positivity) (by positivity)
    have h1 : ‖f' x - f' y‖ ^ 2 / (2 * (|c| + 1)) * c ≤ ‖f' x - f' y‖ ^ 2 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [le_abs_self c, abs_nonneg c]
    linarith
  · exact hM L hL0 le_rfl

/-- **Baillon–Haddad theorem** [BC, Corollary 18.17][BC]: the `L`-Lipschitz gradient `f'` of a
convex `f` is cocoercive, `‖f' x - f' y‖² ≤ L ⟪f' x - f' y, x - y⟫`, that is `f' / L` is firmly
nonexpansive; also [Beck, Theorem 5.8][Beck] ((i) ⇒ (iv)) and (2.1.11) in
[Nesterov, Theorem 2.1.5][Nesterov]. No sign of `L` is assumed: for `L ≤ 0` the gradient is
constant. -/
theorem norm_sub_sq_le_mul_inner (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (x y : H) :
    ‖f' x - f' y‖ ^ 2 ≤ L * ⟪f' x - f' y, x - y⟫_ℝ := by
  rcases le_or_gt L 0 with hL0 | hL0
  · have h : ‖f' x - f' y‖ = 0 :=
      le_antisymm ((hL x y).trans (mul_nonpos_of_nonpos_of_nonneg hL0 (norm_nonneg _)))
        (norm_nonneg _)
    rw [norm_eq_zero.1 h]
    simp
  exact norm_sub_sq_le_mul_inner_of_descent hf hf' hL0.le (descent_lemma hf' hL) x y

/-- **Baillon–Haddad theorem**, equivalence form: for a convex `f` with gradient `f'` and `L ≥ 0`,
`‖f' x - f' y‖² ≤ L ⟪f' x - f' y, x - y⟫` for all `x`, `y` (for `L > 0`, `f'` is
`1 / L`-cocoercive) iff `‖f' x - f' y‖ ≤ L ‖x - y‖` for all `x`, `y` ([Beck, Theorem 5.8][Beck],
(i) ⇔ (iv);
[Nesterov, Theorem 2.1.5][Nesterov]). The direction from cocoercivity needs neither convexity nor
the gradient (`ConvexAnalysis.norm_le_mul_norm_of_norm_sq_le_mul_inner`). -/
theorem forall_norm_sub_sq_le_mul_inner_iff (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L) :
    (∀ x y, ‖f' x - f' y‖ ^ 2 ≤ L * ⟪f' x - f' y, x - y⟫_ℝ) ↔
      ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖ :=
  ⟨fun h x y ↦ norm_le_mul_norm_of_norm_sq_le_mul_inner hL0 (h x y),
    fun hL ↦ norm_sub_sq_le_mul_inner hf hf' hL⟩

/-- **An `L`-Lipschitz gradient makes `(L / 2) ‖·‖² - f` convex**: if `f` has the gradient `f' x`
within the convex set `s` at every point of `s` and `‖f' x - f' y‖ ≤ L ‖x - y‖` on `s`, then
`x ↦ L / 2 ‖x‖² - f x` is convex on `s`. No convexity of `f` and no sign of `L` is needed: the
gradient `L x - f' x` is monotone on `s` by the Cauchy–Schwarz inequality,
`⟪x - y, f' x - f' y⟫ ≤ L ‖x - y‖²` ((2.1.12) in [Nesterov, Theorem 2.1.5][Nesterov]).
optlib states this as `lipschitz_to_lnorm_sub_convex` (for `L > 0`). -/
theorem convexOn_div_two_mul_norm_sq_sub {s : Set H} (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasGradientWithinAt f (f' x) s x)
    (hL : ∀ x ∈ s, ∀ y ∈ s, ‖f' x - f' y‖ ≤ L * ‖x - y‖) :
    ConvexOn ℝ s fun x ↦ L / 2 * ‖x‖ ^ 2 - f x := by
  have hg : ∀ x ∈ s, HasGradientWithinAt (fun w ↦ L / 2 * ‖w‖ ^ 2 - f w) (L • x - f' x) s x := by
    intro x hx
    have h := hasGradientWithinAt_iff_hasFDerivWithinAt.1
      (HasGradientWithinAt.sub_const_mul_norm_sq (hf' x hx) L)
    rw [hasGradientWithinAt_iff_hasFDerivWithinAt, ← neg_sub, map_neg]
    convert h.neg using 1
    funext w
    simp only [Pi.neg_apply]
    ring
  refine convexOn_of_inner_sub_sub_nonneg hs hg fun x hx y hy ↦ ?_
  have h1 := real_inner_le_norm (x - y) (f' x - f' y)
  have h2 := mul_le_mul_of_nonneg_left (hL x hx y hy) (norm_nonneg (x - y))
  rw [show L • x - f' x - (L • y - f' y) = L • (x - y) - (f' x - f' y) by module, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith

/-- **`L`-smoothness of a convex function** ([Beck, Theorem 5.8][Beck], (i) ⇔ (v), whose (v) in a
Euclidean norm says that `(L / 2) ‖·‖² - f` is convex; (2.1.12) in
[Nesterov, Theorem 2.1.5][Nesterov]): for a convex `f` with gradient `f'` and `L ≥ 0`,
`x ↦ L / 2 ‖x‖² - f x` is convex iff `‖f' x - f' y‖ ≤ L ‖x - y‖` for all `x`, `y`. The
direction from convexity of `(L / 2) ‖·‖² - f` passes through the descent inequality and the
Baillon–Haddad theorem (`ConvexAnalysis.norm_sub_sq_le_mul_inner_of_descent`); the other one,
`ConvexAnalysis.convexOn_div_two_mul_norm_sq_sub`, needs no convexity of `f`. optlib states this as
`lipshictz_iff_lnorm_sub_convex` (for `L > 0`). -/
theorem convexOn_div_two_mul_norm_sq_sub_iff (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L) :
    (ConvexOn ℝ univ fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) ↔ ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖ := by
  refine ⟨fun hg x y ↦ ?_, fun hL ↦
    convexOn_div_two_mul_norm_sq_sub convex_univ
      (fun x _ ↦ HasGradientAt.hasGradientWithinAt (hf' x)) fun x _ y _ ↦ hL x y⟩
  have hg' : ∀ x, HasGradientAt (fun w ↦ L / 2 * ‖w‖ ^ 2 - f w) (L • x - f' x) x := by
    intro x
    have h := hasGradientAt_iff_hasFDerivAt.1 (HasGradientAt.sub_const_mul_norm_sq (hf' x) L)
    rw [hasGradientAt_iff_hasFDerivAt, ← neg_sub, map_neg]
    convert h.neg using 1
    funext w
    simp only [Pi.neg_apply]
    ring
  -- the gradient inequality of `(L / 2) ‖·‖² - f` is the descent inequality of `f`
  have hD : ∀ x y, f y ≤ f x + ⟪f' x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
    intro x y
    have h := ConvexOn.add_hasGradientAt_le hg (mem_univ x) (mem_univ y) (hg' x)
    rw [inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    rw [norm_sub_sq_real, real_inner_comm x y]
    linarith
  exact norm_le_mul_norm_of_norm_sq_le_mul_inner hL0
    (norm_sub_sq_le_mul_inner_of_descent hf hf' hL0 hD x y)

/-- The gradient step `x ↦ x - γ f' x` of a convex `f` with an `L`-Lipschitz gradient `f'`, for
`γ ≥ 0`: `‖(x - γ f' x) - (y - γ f' y)‖² ≤ ‖x - y‖² - γ (2 / L - γ) ‖f' x - f' y‖²`. The proof of
[Nesterov, Theorem 2.1.14][Nesterov] has this for `y = x⋆`. -/
theorem ConvexOn.norm_sub_smul_sub_sub_smul_sq_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 ≤ γ) (x y : H) :
    ‖x - γ • f' x - (y - γ • f' y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - γ * (2 / L - γ) * ‖f' x - f' y‖ ^ 2 :=
  ConvexAnalysis.norm_sub_smul_sub_sub_smul_sq_le hL0 (norm_sub_sq_le_mul_inner hf hf' hL) hγ x y

/-- The gradient step `x ↦ x - γ f' x` of a convex `f` with an `L`-Lipschitz gradient, `L ≥ 0`,
is nonexpansive for `0 ≤ γ ≤ 2 / L`. -/
theorem ConvexOn.lipschitzWith_sub_smul (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 ≤ γ) (hγL : γ * L ≤ 2) :
    LipschitzWith 1 fun x ↦ x - γ • f' x :=
  ConvexAnalysis.lipschitzWith_sub_smul hL0 (norm_sub_sq_le_mul_inner hf hf' hL) hγ hγL

section GradientDescent

variable {x : ℕ → H} {xs : H}

/-- A minimizer of a function that is differentiable there is a zero of the gradient; no convexity
is needed. -/
theorem gradient_eq_zero_of_isMinOn {u : H} (hf' : HasGradientAt f u xs)
    (hxs : IsMinOn f univ xs) : u = 0 := by
  simpa using (hxs.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hf'.hasFDerivAt

/-- A point `x⋆` minimizes a convex `f` with gradient `f' x⋆` at `x⋆` iff `f' x⋆ = 0`. -/
theorem isMinOn_univ_iff_gradient_eq_zero (hf : ConvexOn ℝ univ f)
    (hf' : HasGradientAt f (f' xs) xs) : IsMinOn f univ xs ↔ f' xs = 0 := by
  refine ⟨gradient_eq_zero_of_isMinOn hf', fun h ↦ isMinOn_iff.2 fun y _ ↦ ?_⟩
  have h1 := (hasSubgradientAt_coe_iff.1 (hasSubgradientAt_coe_of_hasGradientAt hf hf')) y
  rwa [h, inner_zero_right, add_zero] at h1

/-- **Sufficient decrease** of a gradient step, (1.2.19) in [Nesterov, Section 1.2.3][Nesterov]:
for `f` with an `L`-Lipschitz gradient `f'` and every `γ`,
`f (x - γ f' x) ≤ f x - γ (1 - γ L / 2) ‖f' x‖²`. No convexity is needed.
[Beck, Lemma 10.4][Beck] with `g = 0` is the case `γ ∈ (0, 2 / L)`. -/
theorem apply_sub_smul_gradient_le (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (γ : ℝ) (x : H) :
    f (x - γ • f' x) ≤ f x - γ * (1 - γ * L / 2) * ‖f' x‖ ^ 2 := by
  have h := descent_lemma hf' hL x (x - γ • f' x)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  linarith

/-- **Gradient norm and suboptimality**: for `f` with an `L`-Lipschitz gradient `f'`, `L ≥ 0`, and
a lower bound `m ≤ f y` for all `y`, `‖f' x‖² ≤ 2 L (f x - m)`. No convexity is needed: the
gradient step `x - f' x / L` decreases `f` by `‖f' x‖² / (2 L)`
(`ConvexAnalysis.apply_sub_smul_gradient_le`, (1.2.19) in [Nesterov, Section 1.2.3][Nesterov]);
for `L = 0` the steps `x - γ f' x`, `γ → ∞`, decrease `f` by `γ ‖f' x‖²`, so `f' x = 0`. For
convex `f` and `m = f x⋆` this is (2.1.10) in [Nesterov, Theorem 2.1.5][Nesterov] with
`x = x⋆`. -/
theorem norm_sq_le_two_mul_mul_sub_of_forall_le (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 ≤ L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {m : ℝ} (hm : ∀ y, m ≤ f y)
    (x : H) : ‖f' x‖ ^ 2 ≤ 2 * L * (f x - m) := by
  rcases hL0.eq_or_lt with rfl | hL0
  · -- `L = 0`: `f (x - γ f' x) ≤ f x - γ ‖f' x‖²` for every `γ`
    rw [mul_zero, zero_mul]
    by_contra hpos
    push Not at hpos
    have h := apply_sub_smul_gradient_le hf' hL ((f x - m + 1) / ‖f' x‖ ^ 2) x
    have h2 := hm (x - ((f x - m + 1) / ‖f' x‖ ^ 2) • f' x)
    rw [mul_zero, zero_div, sub_zero, mul_one, div_mul_cancel₀ _ hpos.ne'] at h
    linarith
  have h := apply_sub_smul_gradient_le hf' hL L⁻¹ x
  have h2 := hm (x - L⁻¹ • f' x)
  have e : L⁻¹ * (1 - L⁻¹ * L / 2) * ‖f' x‖ ^ 2 = ‖f' x‖ ^ 2 / (2 * L) := by
    field_simp
    ring
  have h3 : ‖f' x‖ ^ 2 / (2 * L) ≤ f x - m := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h3

/-- **Gradient norm and suboptimality** at a minimizer `x⋆`: for `f` with an `L`-Lipschitz
gradient, `L ≥ 0`, `‖f' x‖² ≤ 2 L (f x - f x⋆)`. -/
theorem norm_sq_le_two_mul_mul_sub_of_isMinOn (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 ≤ L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hxs : IsMinOn f univ xs) (x : H) :
    ‖f' x‖ ^ 2 ≤ 2 * L * (f x - f xs) :=
  norm_sq_le_two_mul_mul_sub_of_forall_le hf' hL0 hL (fun y ↦ isMinOn_univ_iff.1 hxs y) x

/-- The form `‖f' x‖² / (2 L) ≤ f x - m` of
`ConvexAnalysis.norm_sq_le_two_mul_mul_sub_of_forall_le`, for `L > 0`. -/
theorem norm_sq_div_le_sub_of_forall_le (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {m : ℝ} (hm : ∀ y, m ≤ f y) (x : H) :
    ‖f' x‖ ^ 2 / (2 * L) ≤ f x - m := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact norm_sq_le_two_mul_mul_sub_of_forall_le hf' hL0.le hL hm x

/-- The form `‖f' x‖² / (2 L) ≤ f x - f x⋆` at a minimizer `x⋆`, for `L > 0`. -/
theorem norm_sq_div_le_sub_of_isMinOn (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hxs : IsMinOn f univ xs) (x : H) :
    ‖f' x‖ ^ 2 / (2 * L) ≤ f x - f xs :=
  norm_sq_div_le_sub_of_forall_le hf' hL0 hL (fun y ↦ isMinOn_univ_iff.1 hxs y) x

/-- Sufficient decrease along **gradient descent** `x (k + 1) = x k - γ f' (x k)`:
`f (x (k + 1)) ≤ f (x k) - γ (1 - γ L / 2) ‖f' (x k)‖²`. -/
theorem gradientDescent_le_sub (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hx : ∀ k, x (k + 1) = x k - γ • f' (x k))
    (k : ℕ) : f (x (k + 1)) ≤ f (x k) - γ * (1 - γ * L / 2) * ‖f' (x k)‖ ^ 2 :=
  hx k ▸ apply_sub_smul_gradient_le hf' hL γ (x k)

/-- **Fejér monotonicity of gradient descent**, from the proof of
[Nesterov, Theorem 2.1.14][Nesterov]: for
`x (k + 1) = x k - γ f' (x k)` with `γ ≥ 0` and a minimizer `x⋆` of a convex `f` with an
`L`-Lipschitz gradient, `L > 0`, `‖x (k + 1) - x⋆‖² ≤ ‖x k - x⋆‖² - γ (2 / L - γ) ‖f' (x k)‖²`. -/
theorem gradientDescent_norm_sub_sq_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 ≤ γ)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) (hxs : IsMinOn f univ xs) (k : ℕ) :
    ‖x (k + 1) - xs‖ ^ 2 ≤ ‖x k - xs‖ ^ 2 - γ * (2 / L - γ) * ‖f' (x k)‖ ^ 2 := by
  have h := ConvexOn.norm_sub_smul_sub_sub_smul_sq_le hf hf' hL0 hL hγ (x k) xs
  rwa [gradient_eq_zero_of_isMinOn (hf' xs) hxs, smul_zero, sub_zero, sub_zero, ← hx k] at h

/-- **Fejér monotonicity of gradient descent** with step `0 ≤ γ ≤ 2 / L`:
`‖x (k + 1) - x⋆‖ ≤ ‖x k - x⋆‖` for a minimizer `x⋆`. -/
theorem gradientDescent_norm_sub_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 ≤ γ) (hγL : γ * L ≤ 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) (hxs : IsMinOn f univ xs) (k : ℕ) :
    ‖x (k + 1) - xs‖ ≤ ‖x k - xs‖ := by
  have h := (ConvexOn.lipschitzWith_sub_smul hf hf' hL0 hL hγ hγL).dist_le_mul (x k) xs
  rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    gradient_eq_zero_of_isMinOn (hf' xs) hxs, smul_zero, sub_zero, ← hx k] at h

/-- **Fejér monotonicity of gradient descent** (from [BC, Example 5.3, Proposition 4.39 and
Corollary 18.17][BC]): for a convex `f` with an `L`-Lipschitz gradient and a step `0 ≤ γ ≤ 2 / L`,
the iterates `x (k + 1) = x k - γ f' (x k)` are Fejér monotone with respect to the set of minimizers
of `f`. -/
theorem gradientDescent_fejerMonotone (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 ≤ γ) (hγL : γ * L ≤ 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) : FejerMonotone x {z | IsMinOn f univ z} :=
  fun _ hz k ↦ gradientDescent_norm_sub_le hf hf' hL0 hL hγ hγL hx hz k

/-- **Rate of gradient descent** with a constant step `γ ∈ (0, 2 / L)`, the bound of
[Nesterov, Theorem 2.1.14][Nesterov]: for a convex `f` with an `L`-Lipschitz gradient,
`x (k + 1) = x k - γ f' (x k)` and a minimizer `x⋆`, with `Δ k = f (x k) - f x⋆`,
`r = ‖x 0 - x⋆‖` and `ω = γ (1 - γ L / 2)`,
`Δ N ≤ Δ 0 r² / (r² + ω N Δ 0)`. Nesterov writes the bound as
`2 Δ 0 r² / (2 r² + N γ (2 - γ L) Δ 0)`; it holds for every `N`, also when the denominator
vanishes (then `x 0 = x⋆`). -/
theorem gradientDescent_le_mul_div_of_mul_lt_two (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) (hxs : IsMinOn f univ xs) (N : ℕ) :
    f (x N) - f xs ≤ (f (x 0) - f xs) * ‖x 0 - xs‖ ^ 2 /
      (‖x 0 - xs‖ ^ 2 + γ * (1 - γ * L / 2) * N * (f (x 0) - f xs)) := by
  set ω := γ * (1 - γ * L / 2)
  have hω : 0 < ω := mul_pos hγ (by linarith)
  set a : ℕ → ℝ := fun k ↦ f (x k) - f xs
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ sub_nonneg.2 (isMinOn_iff.1 hxs _ (mem_univ _))
  have hdec : ∀ k, a (k + 1) ≤ a k - ω * ‖f' (x k)‖ ^ 2 := fun k ↦ by
    have := gradientDescent_le_sub hf' hL hx k
    simp only [a, ω]
    linarith
  set r := ‖x 0 - xs‖
  have hr : ∀ k, ‖x k - xs‖ ≤ r := fun k ↦
    (gradientDescent_fejerMonotone hf hf' hL0 hL hγ.le hγL.le hx).norm_sub_le hxs (Nat.zero_le k)
  -- `a k ≤ ⟪f' (x k), x k - x⋆⟫ ≤ ‖f' (x k)‖ r`
  have hgrad : ∀ k, a k ≤ ‖f' (x k)‖ * r := by
    intro k
    have h1 := sub_le_inner_of_hasSubgradientAt
      (hasSubgradientAt_coe_of_hasGradientAt hf (hf' (x k))) xs
    have h2 := real_inner_le_norm (f' (x k)) (x k - xs)
    have h3 := mul_le_mul_of_nonneg_left (hr k) (norm_nonneg (f' (x k)))
    simp only [a]
    nlinarith
  have hanti : Antitone a :=
    antitone_nat_of_succ_le fun k ↦ by nlinarith [hdec k, sq_nonneg ‖f' (x k)‖]
  rcases (norm_nonneg (x 0 - xs)).eq_or_lt with hr0 | hr0
  · -- `x 0 = x⋆`
    have hx0 : x 0 = xs := sub_eq_zero.1 (norm_eq_zero.1 hr0.symm)
    have h0 : a 0 = 0 := by simp [a, hx0]
    show a N ≤ a 0 * r ^ 2 / (r ^ 2 + ω * N * a 0)
    rw [h0, zero_mul, zero_div]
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
  have key := mul_one_add_le_of_le_sub_mul_sq (by positivity) ha0 hrec N
  have h3 : c * r ^ 2 = ω := div_mul_cancel₀ ω (by positivity)
  have hden : 0 < r ^ 2 + ω * N * a 0 := by
    have := mul_nonneg (mul_nonneg hω.le (Nat.cast_nonneg N)) (ha0 0)
    positivity
  show a N ≤ a 0 * r ^ 2 / (r ^ 2 + ω * N * a 0)
  rw [le_div_iff₀ hden]
  calc a N * (r ^ 2 + ω * N * a 0) = a N * (1 + c * N * a 0) * r ^ 2 := by
        rw [← h3]
        ring
    _ ≤ a 0 * r ^ 2 := mul_le_mul_of_nonneg_right key (sq_nonneg r)

/-- **Rate of gradient descent** with a constant step `γ ∈ (0, 2 / L)`
[Nesterov, Theorem 2.1.14][Nesterov]: for a convex `f` with an `L`-Lipschitz gradient,
`x (k + 1) = x k - γ f' (x k)` and a minimizer `x⋆`,
`f (x (N + 1)) - f x⋆ ≤ ‖x 0 - x⋆‖² / (γ (1 - γ L / 2) (N + 1))`. This drops the term
`f (x 0) - f x⋆` of Nesterov's bound, `ConvexAnalysis.gradientDescent_le_mul_div_of_mul_lt_two`. -/
theorem gradientDescent_rate_of_mul_lt_two (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) (hxs : IsMinOn f univ xs) (N : ℕ) :
    f (x (N + 1)) - f xs ≤ ‖x 0 - xs‖ ^ 2 / (γ * (1 - γ * L / 2) * (N + 1)) := by
  have h := gradientDescent_le_mul_div_of_mul_lt_two hf hf' hL0 hL hγ hγL hx hxs (N + 1)
  set ω := γ * (1 - γ * L / 2)
  have hω : 0 < ω := mul_pos hγ (by linarith)
  set r := ‖x 0 - xs‖
  set a : ℕ → ℝ := fun k ↦ f (x k) - f xs
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ sub_nonneg.2 (isMinOn_iff.1 hxs _ (mem_univ _))
  change a (N + 1) ≤ a 0 * r ^ 2 / (r ^ 2 + ω * ↑(N + 1) * a 0) at h
  change a (N + 1) ≤ r ^ 2 / (ω * (N + 1))
  have hden : 0 < ω * (N + 1) := by positivity
  rcases (ha0 0).eq_or_lt with h00 | h00
  · -- `Δ 0 = 0`, so `Δ (N + 1) = 0`
    rw [← h00, zero_mul, zero_div] at h
    exact h.trans (by positivity)
  · refine h.trans ?_
    rw [div_le_div_iff₀ (by positivity) hden]
    push_cast
    nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (mul_nonneg hden.le (ha0 0))]

/-- Along gradient descent with a step `γ ∈ (0, 2 / L)`, the squared gradient norms are summable
when `f` is bounded below ((1.2.20) in [Nesterov, Section 1.2.3][Nesterov]). No convexity is
needed. The steps are Armijo steps with `c₁ = 1 - γ L / 2`
(`ConvexAnalysis.summable_norm_sq_of_armijoCondition`). -/
theorem gradientDescent_summable_norm_sq (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) {m : ℝ} (hm : ∀ y, m ≤ f y) :
    Summable fun k ↦ ‖f' (x k)‖ ^ 2 :=
  summable_norm_sq_of_armijoCondition (f := f) (c₁ := 1 - γ * L / 2) (α := fun _ ↦ γ)
    (by linarith) hγ
    (fun _ ↦ le_rfl) (fun k ↦ armijoCondition_neg_iff.2 (by
      have := gradientDescent_le_sub hf' hL hx k
      rw [← hx k]
      linarith)) hx ⟨m, by rintro _ ⟨k, rfl⟩; exact hm _⟩

/-- Along gradient descent with a step `γ ∈ (0, 2 / L)`, the gradients tend to `0` when `f` is
bounded below ((1.2.21) in [Nesterov, Section 1.2.3][Nesterov]). No convexity is needed. -/
theorem gradientDescent_tendsto_gradient (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) {m : ℝ} (hm : ∀ y, m ≤ f y) :
    Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) :=
  tendsto_zero_of_summable_norm_sq (gradientDescent_summable_norm_sq hf' hL hγ hγL hx hm)

end GradientDescent

section ForwardBackward

variable {g : H → EReal}

/-- The fixed points of the forward–backward step `x ↦ prox_{γ g} (x - γ f' x)`, `γ > 0`, are
the points with `-f' x ∈ ∂g x`. No assumption on `f'` is needed. -/
theorem proxGradStep_eq_self_iff_hasSubgradientAt (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) {x : H} :
    proxGradStep f' g γ x = x ↔ HasSubgradientAt g (-f' x) x := by
  rw [proxGradStep, hg.prox_const_mul_eq_iff hglsc hgp hγ, sub_sub_cancel_left, smul_neg,
    inv_smul_smul₀ hγ.ne']

/-- **First-order condition for `φ + G`** [Beck, Theorem 3.72 (a)][Beck]: if `x` minimizes `φ + G`,
where `G` is proper and convex and `φ` has the derivative `φ'` at `x` within `dom G`, then
`G x ≤ G y + φ' (y - x)` for all `y`, so `-φ'` is a subgradient of `G` at `x`. The function `φ` need
not be convex. -/
theorem le_add_of_isMinOn_coe_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V → ℝ}
    {φ' : V →L[ℝ] ℝ} {G : V → EReal} {x : V} (hG : ConvexFun G) (hGp : IsProper G)
    (hφ : HasFDerivWithinAt φ φ' (effectiveDomain G) x)
    (hmin : IsMinOn (fun y ↦ (φ y : EReal) + G y) univ x) (y : V) :
    G x ≤ G y + (φ' (y - x) : ℝ) := by
  obtain ⟨y₀, hy₀⟩ := hGp.nonempty_effectiveDomain
  have hco : ∀ w ∈ effectiveDomain G, G w = ((G w).toReal : EReal) := fun w hw ↦
    (EReal.coe_toReal (ne_of_lt hw) (hGp.ne_bot w)).symm
  have hx : x ∈ effectiveDomain G := by
    by_contra hx
    have h1 := isMinOn_univ_iff.1 hmin y₀
    rw [mem_effectiveDomain, not_lt, top_le_iff] at hx
    rw [hx, EReal.coe_add_top, top_le_iff, hco _ hy₀, ← EReal.coe_add] at h1
    exact EReal.coe_ne_top _ h1
  by_cases hy : y ∈ effectiveDomain G
  swap
  · rw [mem_effectiveDomain, not_lt, top_le_iff] at hy
    rw [hy, EReal.top_add_coe]
    exact le_top
  rw [hco _ hx, hco _ hy, ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine ConvexOn.le_add_of_isMinOn_add (f := fun z ↦ (G z).toReal)
    (hG.convexOn_toReal hG.convex_effectiveDomain subset_rfl fun y _ ↦ hGp.bot_lt y) hx hy
    (hφ.hasLineDerivWithinAt (y - x)) fun z hz ↦ ?_
  have h1 := isMinOn_univ_iff.1 hmin z
  rwa [hco _ hx, hco _ hz, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, add_comm (φ x),
    add_comm (φ z)] at h1

/-- **Fermat's rule for a convex plus a differentiable function**, necessary half: if `p` minimizes
`g + h` for a proper convex `g` and a real function `h` with gradient `v` at `p`, then
`-v ∈ ∂g p`. No convexity of `h`, no lower semicontinuity and no sum rule is needed. It is
`ConvexAnalysis.le_add_of_isMinOn_coe_add` with a gradient. -/
theorem ConvexFun.hasSubgradientAt_neg_of_isMinOn_add (hg : ConvexFun g) (hp : IsProper g)
    {h : H → ℝ} {v p : H} (hv : HasGradientAt h v p)
    (hmin : IsMinOn (fun u ↦ g u + ((h u : ℝ) : EReal)) univ p) :
    HasSubgradientAt g (-v) p := by
  have hle := le_add_of_isMinOn_coe_add hg hp hv.hasFDerivAt.hasFDerivWithinAt
    (by simpa only [add_comm] using hmin)
  obtain ⟨y₀, hy₀⟩ := hp.nonempty_effectiveDomain
  have hlt : g p < ⊤ := (hle y₀).trans_lt (EReal.add_lt_top (ne_of_lt hy₀) (EReal.coe_ne_top _))
  obtain ⟨r, hr⟩ : ∃ r : ℝ, g p = r := ⟨_, (EReal.coe_toReal hlt.ne (hp.ne_bot p)).symm⟩
  rw [hasSubgradientAt_iff_of_eq_coe hr]
  intro y
  have h1 := hle y
  rw [InnerProductSpace.toDual_apply_apply, hr] at h1
  rw [inner_neg_right, real_inner_comm, ← sub_eq_add_neg, EReal.coe_sub]
  exact EReal.sub_le_of_le_add h1

/-- **Optimality condition** for `f + g` with a convex `f` differentiable at `x`
[Beck, Theorem 3.72 (b)][Beck]: for a proper convex `g`, `x` minimizes `f + g` iff
`-f' x ∈ ∂g x`. -/
theorem hasSubgradientAt_neg_iff_isMinOn (hf : ConvexOn ℝ univ f) {x : H}
    (hf' : HasGradientAt f (f' x) x) (hg : ConvexFun g) (hgp : IsProper g) :
    HasSubgradientAt g (-f' x) x ↔ IsMinOn (fun w ↦ (f w : EReal) + g w) univ x := by
  refine ⟨fun h ↦ hgp.isMinOn_coe_add_iff.2 ?_, fun h ↦
    hg.hasSubgradientAt_neg_of_isMinOn_add hgp hf' (by simpa only [add_comm] using h)⟩
  obtain ⟨s, hs⟩ := h.exists_coe
  refine ⟨s, hs, fun z r hz ↦ ?_⟩
  have h1 := (hasSubgradientAt_iff_of_eq_coe hs).1 h z
  rw [hz, EReal.coe_le_coe_iff, inner_neg_right] at h1
  have h2 := (hasSubgradientAt_coe_iff.1 (hasSubgradientAt_coe_of_hasGradientAt hf hf')) z
  linarith

/-- **Fixed points of the forward–backward step** [Beck, Corollary 10.8][Beck]: for a convex `f`
differentiable at `x` and `γ > 0`, `x` is a fixed point of `x ↦ prox_{γ g} (x - γ f' x)` iff `x`
minimizes `f + g`. -/
theorem proxGradStep_eq_self_iff (hf : ConvexOn ℝ univ f) {x : H}
    (hf' : HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hγ : 0 < γ) :
    proxGradStep f' g γ x = x ↔ IsMinOn (fun w ↦ (f w : EReal) + g w) univ x := by
  rw [proxGradStep_eq_self_iff_hasSubgradientAt hg hglsc hgp hγ,
    hasSubgradientAt_neg_iff_isMinOn hf hf' hg hgp]

/-- The forward–backward step `T x = prox_{γ g} (x - γ f' x)` of a convex `f` with an `L`-Lipschitz
gradient `f'`, `L ≥ 0` ([BC, Proposition 26.1][BC] with the gradient, which is cocoercive by
[BC, Corollary 18.17][BC]): for a proper lower semicontinuous convex `g` and `γ > 0`,
`‖T x - T y‖² ≤ ‖x - y‖² - (1 - γ L / 2) ‖(x - T x) - (y - T y)‖²`. -/
theorem ConvexOn.norm_proxGradStep_sub_proxGradStep_sq_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (x y : H) :
    ‖proxGradStep f' g γ x - proxGradStep f' g γ y‖ ^ 2 ≤ ‖x - y‖ ^ 2 -
      (1 - γ * L / 2) * ‖(x - proxGradStep f' g γ x) - (y - proxGradStep f' g γ y)‖ ^ 2 :=
  ConvexAnalysis.norm_proxGradStep_sub_proxGradStep_sq_le hL0
    (norm_sub_sq_le_mul_inner hf hf' hL) hg hglsc hgp hγ x y

/-- The forward–backward step `x ↦ prox_{γ g} (x - γ f' x)` of a convex `f` with an `L`-Lipschitz
gradient, `L ≥ 0`, is `2 / (4 - γ L)`-averaged for `0 < γ < 2 / L`. -/
theorem ConvexOn.isAveraged_proxGradStep (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2) :
    IsAveraged (2 / (4 - γ * L)) (proxGradStep f' g γ) :=
  ConvexAnalysis.isAveraged_proxGradStep hL0 (norm_sub_sq_le_mul_inner hf hf' hL) hg hglsc hgp
    hγ hγL

/-- The forward–backward step `x ↦ prox_{γ g} (x - γ f' x)` of a convex `f` with an `L`-Lipschitz
gradient, `L ≥ 0`, is nonexpansive for `0 < γ ≤ 2 / L`. -/
theorem ConvexOn.lipschitzWith_proxGradStep (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 2) :
    LipschitzWith 1 (proxGradStep f' g γ) :=
  ConvexAnalysis.lipschitzWith_proxGradStep hL0 (norm_sub_sq_le_mul_inner hf hf' hL) hg hglsc
    hgp hγ hγL

variable {xs : H}

/-- **Fejér monotonicity of the forward–backward step** (from [BC, Propositions 4.35 and 26.1][BC]):
for a minimizer `x⋆` of `f + g` and `γ > 0`, `‖T x - x⋆‖² ≤ ‖x - x⋆‖² - (1 - γ L / 2) ‖T x - x‖²`,
where `T x = prox_{γ g} (x - γ f' x)`. -/
theorem proxGradStep_norm_sub_sq_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (x : H) :
    ‖proxGradStep f' g γ x - xs‖ ^ 2 ≤
      ‖x - xs‖ ^ 2 - (1 - γ * L / 2) * ‖proxGradStep f' g γ x - x‖ ^ 2 := by
  have hfix := (proxGradStep_eq_self_iff hf (hf' xs) hg hglsc hgp hγ).2 hxs
  have h := ConvexOn.norm_proxGradStep_sub_proxGradStep_sq_le hf hf' hL0 hL hg hglsc hgp hγ x xs
  rwa [hfix, sub_self, sub_zero, norm_sub_rev x (proxGradStep f' g γ x)] at h

variable {x : ℕ → H}

/-- **Fejér monotonicity of the forward–backward method**
`x (k + 1) = prox_{γ g} (x k - γ f' (x k))` with `γ > 0` (the estimate in the proof of
[BC, Proposition 28.13][BC], here with the sharp constant `1 - γ L / 2`): for a minimizer `x⋆` of
`f + g`,
`‖x (k + 1) - x⋆‖² ≤ ‖x k - x⋆‖² - (1 - γ L / 2) ‖x (k + 1) - x k‖²`. -/
theorem forwardBackward_norm_sub_sq_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k))
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (k : ℕ) :
    ‖x (k + 1) - xs‖ ^ 2 ≤ ‖x k - xs‖ ^ 2 - (1 - γ * L / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
  rw [hx k]
  exact proxGradStep_norm_sub_sq_le hf hf' hL0 hL hg hglsc hgp hγ hxs (x k)

/-- **Fejér monotonicity of the forward–backward method** with step `0 < γ ≤ 2 / L`:
`‖x (k + 1) - x⋆‖ ≤ ‖x k - x⋆‖` for every minimizer `x⋆` of `f + g`. For `γ ≤ 1 / L` this is
`ConvexAnalysis.proxGradStep_norm_sub_le`, which needs no cocoercivity. -/
theorem forwardBackward_norm_sub_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k))
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (k : ℕ) :
    ‖x (k + 1) - xs‖ ≤ ‖x k - xs‖ :=
  picard_fejerMonotone (ConvexOn.lipschitzWith_proxGradStep hf hf' hL0 hL hg hglsc hgp hγ hγL) hx
    xs ((proxGradStep_eq_self_iff hf (hf' xs) hg hglsc hgp hγ).2 hxs) k

/-- **Fejér monotonicity of the forward–backward method** [BC, Proposition 28.13][BC] (there for
steps in `[ε, 2 / L - ε]`): with step `0 < γ ≤ 2 / L`, the iterates are Fejér monotone with respect
to the set of minimizers of `f + g`. -/
theorem forwardBackward_fejerMonotone (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) :
    FejerMonotone x {z | IsMinOn (fun w ↦ (f w : EReal) + g w) univ z} :=
  fun _ hz k ↦ forwardBackward_norm_sub_le hf hf' hL0 hL hg hglsc hgp hγ hγL hx hz k

/-- Along the forward–backward method with step `γ ∈ (0, 2 / L)`, the squared step lengths
`‖x (k + 1) - x k‖²` are summable when `f + g` has a minimizer: the step is averaged
(`ConvexAnalysis.IsAveraged.picard_summable_norm_sub_sq`). -/
theorem forwardBackward_summable_norm_sub_sq (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k))
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    Summable fun k ↦ ‖x (k + 1) - x k‖ ^ 2 :=
  (ConvexOn.isAveraged_proxGradStep hf hf' hL0 hL hg hglsc hgp hγ hγL).picard_summable_norm_sub_sq
    ⟨xs, (proxGradStep_eq_self_iff hf (hf' xs) hg hglsc hgp hγ).2 hxs⟩ hx

/-- **Asymptotic regularity of the forward–backward method** with step `γ ∈ (0, 2 / L)`:
`x (k + 1) - x k → 0` when `f + g` has a minimizer. -/
theorem forwardBackward_tendsto_sub (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k))
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) :=
  tendsto_zero_of_summable_norm_sq
    (forwardBackward_summable_norm_sub_sq hf hf' hL0 hL hg hglsc hgp hγ hγL hx hxs)

end ForwardBackward

section StronglyConvex

variable {μ : ℝ} {g : H → EReal} {x : ℕ → H} {xs : H}

/-- **Cocoercivity of the gradient of a strongly convex function**
[Nesterov, Theorem 2.1.12][Nesterov] ((2.1.32)): for a `μ`-strongly convex `f` with an
`L`-Lipschitz gradient `f'` and `μ ≤ L`,
`μ L ‖x - y‖² + ‖f' x - f' y‖² ≤ (μ + L) ⟪f' x - f' y, x - y⟫`. As in Nesterov's proof, this is
the Baillon–Haddad inequality for `f - μ / 2 ‖·‖²`
(`ConvexAnalysis.norm_sub_sq_le_mul_inner_of_descent` with `L - μ`). Nesterov works in `ℝⁿ`. -/
theorem mul_norm_sub_sq_add_norm_sub_sq_le_of_strongConvexOn (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hμL : μ ≤ L) (x y : H) :
    μ * L * ‖x - y‖ ^ 2 + ‖f' x - f' y‖ ^ 2 ≤ (μ + L) * ⟪f' x - f' y, x - y⟫_ℝ := by
  -- `φ = f - μ / 2 ‖·‖²` is convex with gradient `f' - μ id` and the descent constant `L - μ`
  have hc := strongConvexOn_iff_convex.1 hf
  have hφ' : ∀ z, HasGradientAt (fun w ↦ f w - μ / (2 : ℝ) * ‖w‖ ^ 2) (f' z - μ • z) z :=
    fun z ↦ HasGradientAt.sub_const_mul_norm_sq (hf' z) μ
  have hD : ∀ u v, f v - μ / 2 * ‖v‖ ^ 2 ≤ f u - μ / 2 * ‖u‖ ^ 2 + ⟪f' u - μ • u, v - u⟫_ℝ +
      (L - μ) / 2 * ‖v - u‖ ^ 2 := by
    intro u v
    have h := descent_lemma hf' hL u v
    have e1 : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, u⟫_ℝ + ‖u‖ ^ 2 := by
      rw [norm_sub_sq_real]
    have e2 : ⟪f' u - μ • u, v - u⟫_ℝ = ⟪f' u, v - u⟫_ℝ - μ * (⟪v, u⟫_ℝ - ‖u‖ ^ 2) := by
      rw [inner_sub_left, real_inner_smul_left, inner_sub_right u v u, real_inner_self_eq_norm_sq,
        real_inner_comm u v]
    rw [e2, e1]
    rw [e1] at h
    nlinarith
  have h := norm_sub_sq_le_mul_inner_of_descent hc hφ' (sub_nonneg.2 hμL) hD x y
  have hdiff : f' x - μ • x - (f' y - μ • y) = (f' x - f' y) - μ • (x - y) := by
    rw [smul_sub]
    abel
  rw [hdiff] at h
  set d := f' x - f' y
  set e := x - y
  have e3 : ‖d - μ • e‖ ^ 2 = ‖d‖ ^ 2 - 2 * μ * ⟪d, e⟫_ℝ + μ ^ 2 * ‖e‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have e4 : ⟪d - μ • e, e⟫_ℝ = ⟪d, e⟫_ℝ - μ * ‖e‖ ^ 2 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [e3, e4] at h
  nlinarith

/-- **Contraction of the gradient step for a strongly convex function**: for a `μ`-strongly
convex `f` with an `L`-Lipschitz gradient, `0 ≤ μ ≤ L` and a step `0 ≤ γ ≤ 2 / (L + μ)`,
`‖(x - γ f' x) - (y - γ f' y)‖² ≤ (1 - γ μ)² ‖x - y‖²`. This sharpens the factor
`1 - 2 γ μ L / (μ + L)` of [Nesterov, Theorem 2.1.15][Nesterov], with which it agrees at
`γ = 2 / (L + μ)`: Nesterov's proof drops the term `γ (γ - 2 / (μ + L)) ‖f' x - f' y‖²`, which is
at most `γ (γ - 2 / (μ + L)) μ² ‖x - y‖²`. -/
theorem norm_sub_smul_sub_sub_smul_sq_le_of_strongConvexOn (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hγ : 0 ≤ γ) (hγL : γ * (L + μ) ≤ 2) (x y : H) :
    ‖x - γ • f' x - (y - γ • f' y)‖ ^ 2 ≤ (1 - γ * μ) ^ 2 * ‖x - y‖ ^ 2 := by
  have h := mul_norm_sub_sq_add_norm_sub_sq_le_of_strongConvexOn hf hf' hL hμL x y
  -- strong monotonicity `⟪f' x - f' y, x - y⟫ ≥ μ ‖x - y‖²`
  have hmono : μ * ‖x - y‖ ^ 2 ≤ ⟪f' x - f' y, x - y⟫_ℝ := by
    have h1 := le_of_strongConvexOn hf hf' x y
    have h2 := le_of_strongConvexOn hf hf' y x
    rw [norm_sub_rev y x] at h1
    have e2 : ⟪f' x - f' y, x - y⟫_ℝ = -(⟪f' x, y - x⟫_ℝ + ⟪f' y, x - y⟫_ℝ) := by
      rw [inner_sub_left, ← neg_sub x y, inner_neg_right]
      ring
    rw [e2]
    linarith
  have e1 : x - γ • f' x - (y - γ • f' y) = (x - y) - γ • (f' x - f' y) := by
    rw [smul_sub]
    abel
  rw [e1]
  set e := x - y
  set d := f' x - f' y
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ, mul_pow,
    real_inner_comm]
  have hde : μ * ‖e‖ ≤ ‖d‖ := by
    rcases (norm_nonneg e).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact norm_nonneg d
    have := hmono.trans (real_inner_le_norm d e)
    rw [sq] at this
    nlinarith
  have hde2 : μ ^ 2 * ‖e‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hde 2
  rcases (add_nonneg (hμ.trans hμL) hμ).eq_or_lt with hsum | hsum
  · -- `L = μ = 0`: the gradient is constant
    have hL0 : L = 0 := by linarith
    have hμ0 : μ = 0 := by linarith
    have hd : ‖d‖ = 0 := le_antisymm (by simpa [hL0] using hL x y) (norm_nonneg _)
    rw [hd, hμ0]
    have := hmono
    rw [hμ0, zero_mul] at this
    nlinarith [mul_nonneg hγ this]
  · -- multiply out by `μ + L > 0`
    refine le_of_mul_le_mul_left ?_ hsum
    have h3 : γ * (L + μ) - 2 ≤ 0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h hγ, mul_le_mul_of_nonpos_left hde2
      (mul_nonpos_of_nonneg_of_nonpos hγ h3)]

/-- **Contraction of the gradient step for a strongly convex function**, in norm: under the
hypotheses of `ConvexAnalysis.norm_sub_smul_sub_sub_smul_sq_le_of_strongConvexOn`,
`‖(x - γ f' x) - (y - γ f' y)‖ ≤ (1 - γ μ) ‖x - y‖`, with `0 ≤ 1 - γ μ`. -/
theorem norm_sub_smul_sub_sub_smul_le_of_strongConvexOn (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hγ : 0 ≤ γ) (hγL : γ * (L + μ) ≤ 2) (x y : H) :
    ‖x - γ • f' x - (y - γ • f' y)‖ ≤ (1 - γ * μ) * ‖x - y‖ := by
  have h1 : 0 ≤ 1 - γ * μ := by nlinarith [mul_le_mul_of_nonneg_left hμL hγ]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow]
  exact norm_sub_smul_sub_sub_smul_sq_le_of_strongConvexOn hf hf' hL hμ hμL hγ hγL x y

/-- **Linear convergence of the forward–backward method for a strongly convex `f`**, with the
factor of `ConvexAnalysis.norm_sub_smul_sub_sub_smul_le_of_strongConvexOn`: for a `μ`-strongly
convex `f` with an `L`-Lipschitz gradient, `0 ≤ μ ≤ L`, a proper lower semicontinuous convex `g`,
a step `0 < γ ≤ 2 / (L + μ)`, the iteration `x (k + 1) = prox_{γ g} (x k - γ f' (x k))` and a
minimizer `x⋆` of `f + g`, `‖x N - x⋆‖ ≤ (1 - γ μ)ᴺ ‖x 0 - x⋆‖`. For `γ ≤ 1 / L` this sharpens
`ConvexAnalysis.ista_norm_sub_sq_le_of_strongConvexOn`, whose factor is `1 - γ μ` for the
squares; for `g = 0` it is the sharpened [Nesterov, Theorem 2.1.15][Nesterov]
(`ConvexAnalysis.gradientDescent_norm_sub_le_of_strongConvexOn`). -/
theorem forwardBackward_norm_sub_le_of_strongConvexOn (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * (L + μ) ≤ 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k))
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (N : ℕ) :
    ‖x N - xs‖ ≤ (1 - γ * μ) ^ N * ‖x 0 - xs‖ := by
  have hfix : proxGradStep f' g γ xs = xs :=
    (proxGradStep_eq_self_iff (strongConvexOn_zero.1 (hf.mono hμ)) (hf' xs) hg hglsc hgp hγ).2 hxs
  have hq : 0 ≤ 1 - γ * μ := by nlinarith [mul_le_mul_of_nonneg_left hμL hγ.le]
  have hstep : ∀ k, ‖x (k + 1) - xs‖ ≤ (1 - γ * μ) * ‖x k - xs‖ := fun k ↦ by
    calc ‖x (k + 1) - xs‖ = ‖proxGradStep f' g γ (x k) - proxGradStep f' g γ xs‖ := by
          rw [hx k, hfix]
      _ ≤ ‖x k - γ • f' (x k) - (xs - γ • f' xs)‖ :=
          (hg.const_mul hγ.le).norm_prox_sub_prox_le (lowerSemicontinuous_const_mul hglsc hγ.le)
            (hgp.const_mul hγ) _ _
      _ ≤ (1 - γ * μ) * ‖x k - xs‖ :=
          norm_sub_smul_sub_sub_smul_le_of_strongConvexOn hf hf' hL hμ hμL hγ.le hγL _ _
  exact le_geom (u := fun n ↦ ‖x n - xs‖) hq N fun k _ ↦ hstep k

/-- **Linear convergence of gradient descent for a strongly convex `f`** (sharpening
[Nesterov, Theorem 2.1.15][Nesterov]): for a `μ`-strongly convex `f` with an `L`-Lipschitz
gradient, `0 ≤ μ ≤ L`, a step `0 ≤ γ ≤ 2 / (L + μ)` and the minimizer `x⋆`,
`‖x N - x⋆‖ ≤ (1 - γ μ)ᴺ ‖x 0 - x⋆‖`. Nesterov's bound is
`‖x N - x⋆‖² ≤ (1 - 2 γ μ L / (μ + L))ᴺ ‖x 0 - x⋆‖²`; for `γ = 2 / (L + μ)` both give
`‖x N - x⋆‖ ≤ ((L - μ) / (L + μ))ᴺ ‖x 0 - x⋆‖`, the second bound of
[Nesterov, Theorem 2.1.15][Nesterov], whose squared form is (2.1.40). -/
theorem gradientDescent_norm_sub_le_of_strongConvexOn (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hγ : 0 ≤ γ) (hγL : γ * (L + μ) ≤ 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) (hxs : IsMinOn f univ xs) (N : ℕ) :
    ‖x N - xs‖ ≤ (1 - γ * μ) ^ N * ‖x 0 - xs‖ := by
  have hq : 0 ≤ 1 - γ * μ := by nlinarith [mul_le_mul_of_nonneg_left hμL hγ]
  have hstep : ∀ k, ‖x (k + 1) - xs‖ ≤ (1 - γ * μ) * ‖x k - xs‖ := fun k ↦ by
    have h := norm_sub_smul_sub_sub_smul_le_of_strongConvexOn hf hf' hL hμ hμL hγ hγL (x k) xs
    rwa [gradient_eq_zero_of_isMinOn (hf' xs) hxs, smul_zero, sub_zero, ← hx k] at h
  exact le_geom (u := fun n ↦ ‖x n - xs‖) hq N fun k _ ↦ hstep k

end StronglyConvex

section Nonconvex

variable {g : H → EReal} {x : ℕ → H}

/-- **Sufficient decrease of the proximal gradient step** [Beck, Lemma 10.4][Beck] (with
`L̄ = 1 / γ`; Beck assumes `γ < 2 / L`): for `f` with an `L`-Lipschitz gradient `f'`, not
necessarily convex, a proper lower semicontinuous convex `g`, any step `γ > 0` and `g x = s`
finite, the step `x⁺ = prox_{γ g} (x - γ f' x)` has `g x⁺ = r` finite and
`f x⁺ + r ≤ f x + s - (1 / γ - L / 2) ‖x⁺ - x‖²`. For `γ ≤ 1 / L` this sharpens
`ConvexAnalysis.proxGradStep_le_self`, whose constant is `1 / (2 γ)`. -/
theorem proxGradStep_le_sub_norm_sq (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) {x : H} {s : ℝ}
    (hx : g x = s) :
    ∃ r : ℝ, g (proxGradStep f' g γ x) = r ∧
      f (proxGradStep f' g γ x) + r ≤
        f x + s - (γ⁻¹ - L / 2) * ‖proxGradStep f' g γ x - x‖ ^ 2 := by
  set p := proxGradStep f' g γ x
  -- the prox optimality condition: `(x - γ f' x - p) / γ ∈ ∂g p`
  have hsub : HasSubgradientAt g (γ⁻¹ • (x - γ • f' x - p)) p :=
    (hg.prox_const_mul_eq_iff hglsc hgp hγ).1 rfl
  obtain ⟨r, hr⟩ := hsub.exists_coe
  refine ⟨r, hr, ?_⟩
  have h1 := (hasSubgradientAt_iff_of_eq_coe hr).1 hsub x
  rw [hx, EReal.coe_le_coe_iff] at h1
  have h2 := descent_lemma hf' hL x p
  have e1 : ⟪x - p, γ⁻¹ • (x - γ • f' x - p)⟫_ℝ = γ⁻¹ * ‖p - x‖ ^ 2 - ⟪x - p, f' x⟫_ℝ := by
    rw [show x - γ • f' x - p = (x - p) - γ • f' x by abel, smul_sub, smul_smul,
      inv_mul_cancel₀ hγ.ne', one_smul, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_sub_rev]
  have e2 : ⟪f' x, p - x⟫_ℝ = -⟪x - p, f' x⟫_ℝ := by
    rw [real_inner_comm, ← inner_neg_left, neg_sub]
  rw [e1] at h1
  rw [e2] at h2
  linarith

/-- **Decrease of the proximal gradient method**, summed (from the proof of
[Beck, Theorem 10.15][Beck]): for `f` with an `L`-Lipschitz gradient, not necessarily convex, a
proper lower semicontinuous convex `g`, a step `γ > 0`, the iteration
`x (k + 1) = prox_{γ g} (x k - γ f' (x k))` and real values `g (x k) = r k`,
`(1 / γ - L / 2) ∑_{k < N} ‖x (k + 1) - x k‖² ≤ F (x 0) - F (x N)` with `F = f + g`. -/
theorem forwardBackward_sum_norm_sub_sq_le (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) {r : ℕ → ℝ} (hr : ∀ k, g (x k) = r k)
    (N : ℕ) :
    (γ⁻¹ - L / 2) * ∑ k ∈ range N, ‖x (k + 1) - x k‖ ^ 2 ≤ f (x 0) + r 0 - (f (x N) + r N) := by
  have hstep : ∀ k, (γ⁻¹ - L / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
      f (x k) + r k - (f (x (k + 1)) + r (k + 1)) := fun k ↦ by
    obtain ⟨r', hr', h⟩ := proxGradStep_le_sub_norm_sq hf' hL hg hglsc hgp hγ (hr k)
    rw [← hx k] at hr' h
    rw [EReal.coe_injective (hr'.symm.trans (hr (k + 1)))] at h
    linarith
  rw [mul_sum, ← sum_range_sub' (fun k ↦ f (x k) + r k) N]
  exact sum_le_sum fun k _ ↦ hstep k

/-- **Rate of the proximal gradient method in the nonconvex case** [Beck, Theorem 10.15 (c)][Beck]
(there with the step `1 / L̄`, `L̄ > L / 2`): for `f` with an `L`-Lipschitz gradient, not
necessarily convex, a proper lower semicontinuous convex `g`, a step `0 < γ ≤ 2 / L`, the
iteration `x (k + 1) = prox_{γ g} (x k - γ f' (x k))`, real values `g (x k) = r k` and a lower
bound `m ≤ F (x k)`, `F = f + g`, some `k ≤ N` has a small gradient mapping
`G (x k) = (x k - x (k + 1)) / γ`:
`γ (1 - γ L / 2) (N + 1) ‖G (x k)‖² ≤ F (x 0) - m`. For `γ L < 2` this gives
`min_{k ≤ N} ‖G (x k)‖² = O(1 / N)`; for `γ L = 2` the left-hand side is `0`, and the rate fails
(`f x = L x² / 2`, `g = 0`, where `x (k + 1) = -x k`). -/
theorem forwardBackward_exists_mul_norm_sq_le (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) {r : ℕ → ℝ} (hr : ∀ k, g (x k) = r k)
    {m : ℝ} (hm : ∀ k, m ≤ f (x k) + r k) (N : ℕ) :
    ∃ k ≤ N, γ * (1 - γ * L / 2) * (N + 1) * ‖γ⁻¹ • (x k - x (k + 1))‖ ^ 2 ≤
      f (x 0) + r 0 - m := by
  obtain ⟨k, hk, hmin⟩ := (range (N + 1)).exists_min_image (fun k ↦ ‖x (k + 1) - x k‖ ^ 2)
    nonempty_range_add_one
  refine ⟨k, Nat.lt_succ_iff.1 (mem_range.1 hk), ?_⟩
  have hsum := forwardBackward_sum_norm_sub_sq_le hf' hL hg hglsc hgp hγ hx hr (N + 1)
  have hcard : ((N : ℝ) + 1) * ‖x (k + 1) - x k‖ ^ 2 ≤
      ∑ j ∈ range (N + 1), ‖x (j + 1) - x j‖ ^ 2 := by
    have := (range (N + 1)).card_nsmul_le_sum (fun j ↦ ‖x (j + 1) - x j‖ ^ 2) _ hmin
    rw [card_range, nsmul_eq_mul] at this
    exact_mod_cast this
  have hc : 0 ≤ γ⁻¹ - L / 2 := by
    have e : γ * (γ⁻¹ - L / 2) = 1 - γ * L / 2 := by
      rw [mul_sub, mul_inv_cancel₀ hγ.ne']
      ring
    exact (mul_nonneg_iff_of_pos_left hγ).1 (by rw [e]; linarith)
  have e : γ * (1 - γ * L / 2) * (N + 1) * ‖γ⁻¹ • (x k - x (k + 1))‖ ^ 2 =
      (γ⁻¹ - L / 2) * (((N : ℝ) + 1) * ‖x (k + 1) - x k‖ ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 hγ.le), norm_sub_rev]
    field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hcard hc, hm (N + 1)]

/-- Along the proximal gradient method with a step `γ ∈ (0, 2 / L)`, for `f` with an
`L`-Lipschitz gradient, not necessarily convex, the squared steps `‖x (k + 1) - x k‖²` are
summable when `F = f + g` is bounded below along the iterates. -/
theorem forwardBackward_summable_norm_sub_sq_of_bddBelow (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) {r : ℕ → ℝ} (hr : ∀ k, g (x k) = r k)
    (hbdd : BddBelow (Set.range fun k ↦ f (x k) + r k)) :
    Summable fun k ↦ ‖x (k + 1) - x k‖ ^ 2 := by
  obtain ⟨m, hm⟩ := hbdd
  replace hm : ∀ k, m ≤ f (x k) + r k := fun k ↦ hm ⟨k, rfl⟩
  have hc : 0 < γ⁻¹ - L / 2 := by
    have e : γ * (γ⁻¹ - L / 2) = 1 - γ * L / 2 := by
      rw [mul_sub, mul_inv_cancel₀ hγ.ne']
      ring
    exact (mul_pos_iff_of_pos_left hγ).1 (by rw [e]; linarith)
  refine summable_of_mul_le_sub (a := fun k ↦ f (x k) + r k - m) hc (fun k ↦ sq_nonneg _)
    (fun k ↦ sub_nonneg.2 (hm k)) fun k ↦ ?_
  have h := forwardBackward_sum_norm_sub_sq_le hf' hL hg hglsc hgp hγ
    (x := fun j ↦ x (k + j)) (fun j ↦ by simpa [add_assoc] using hx (k + j))
    (r := fun j ↦ r (k + j)) (fun j ↦ hr (k + j)) 1
  simp only [range_one, sum_singleton, add_zero] at h
  linarith

/-- **The gradient mapping of the proximal gradient method tends to `0`**
[Beck, Theorem 10.15 (b)][Beck]: with a step `γ ∈ (0, 2 / L)`, for `f` with an `L`-Lipschitz
gradient, not necessarily convex, and `F = f + g` bounded below along the iterates,
`x (k + 1) - x k → 0`. -/
theorem forwardBackward_tendsto_sub_of_bddBelow (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) {r : ℕ → ℝ} (hr : ∀ k, g (x k) = r k)
    (hbdd : BddBelow (Set.range fun k ↦ f (x k) + r k)) :
    Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) :=
  tendsto_zero_of_summable_norm_sq
    (forwardBackward_summable_norm_sub_sq_of_bddBelow hf' hL hg hglsc hgp hγ hγL hx hr hbdd)

end Nonconvex

end Smooth

end ConvexAnalysis
