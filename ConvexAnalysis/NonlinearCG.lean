/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.LineSearch
public import Mathlib.Analysis.PSeries

/-!
# Nonlinear conjugate gradient methods

The Fletcher–Reeves method and its variants with `|β k| ≤ β^FR k` [NW, Section 5.2][NW]: the
directions are descent directions under the strong Wolfe conditions with `c₂ < 1/2`
([NW, Lemma 5.6][NW]), and `liminf ‖∇f (x k)‖ = 0` (Al-Baali's theorem, [NW, Theorem 5.7][NW]);
methods that restart infinitely often with the steepest descent direction converge in the same
sense ([NW, (5.61), (5.62)][NW]).

## Main statements

* `ConvexAnalysis.nonlinearCG_inner_bounds`: **the bounds (5.53) of [NW, Lemma 5.6][NW]**,
  `-‖g k‖² ≤ (1 - c₂) ⟪g k, p k⟫ ≤ (2 c₂ - 1) ‖g k‖²`, for every `|β k| ≤ β^FR k`
  ([NW, Exercise 5.12][NW]) and `0 ≤ c₂ < 1`; `ConvexAnalysis.nonlinearCG_inner_neg`: descent
  directions for `c₂ < 1/2`.
* `ConvexAnalysis.nonlinearCG_abs_inner_succ_le`, `ConvexAnalysis.nonlinearCG_norm_sq_le`: the
  bound (5.66) and the growth bound (5.67) of the directions.
* `ConvexAnalysis.nonlinearCG_frequently_norm_lt`,
  `ConvexAnalysis.fletcherReeves_frequently_norm_lt`: **Al-Baali's theorem**
  [NW, Theorem 5.7][NW] for `|β k| ≤ β^FR k` and for Fletcher–Reeves.
* `ConvexAnalysis.frequently_norm_lt_of_frequently_eq_neg`: **global convergence with
  restarts** [NW, (5.61), (5.62)][NW].

## Implementation notes

As in `LineSearch.lean`, the iteration `x (k + 1) = x k + α k p k`, the directions
`p 0 = -∇f (x 0)`, `p (k + 1) = -∇f (x (k + 1)) + β (k + 1) p k` and the line search conditions
are hypotheses on given sequences, and the gradient `f'` is a separate map, so no
differentiability of `f` is assumed. The Fletcher–Reeves coefficient is
`β^FR (k + 1) = ‖∇f (x (k + 1))‖² / ‖∇f (x k)‖²` ((5.41a)); the general results take
`|β (k + 1)| ≤ β^FR (k + 1)` ((5.47)), which covers Fletcher–Reeves, its restarted versions
(`β = 0` at restarts) and the FR-PR method (5.48). This hypothesis is stated without the
denominator, `|β (k + 1)| ‖∇f (x k)‖² ≤ ‖∇f (x (k + 1))‖²`, so that it does not depend on Lean's
`x / 0 = 0` at a vanishing gradient.

The bounds of Lemma 5.6 use only the second strong Wolfe condition (as NW remark); they hold for
every `0 ≤ c₂ < 1` and need no nonzero gradient, while the descent property needs `c₂ < 1/2`.
Theorem 5.7 is proved under weaker hypotheses than NW's Assumptions 5.1: a gradient that is
Lipschitz on the level set `{y | f y ≤ f (x 0)}` and values bounded below along the iterates,
without a bounded level set, and without any relation between `c₁` and `c₂` (the existence of strong
Wolfe steps needs `c₁ ≤ c₂` and `c₁ < 1`, `ConvexAnalysis.exists_strongWolfeConditions`). Besides
Zoutendijk's theorem, NW's proof uses the bounded level set for the bound `‖∇f‖ ≤ γ̄` (5.59) in
(5.68); the factor `‖∇f (x k)‖⁴` of (5.67) cancels against the Zoutendijk sum (5.65) instead, so
that the terms of the Zoutendijk sum are at least `δ² / (c₃ ∑_{j ≤ k} ‖∇f (x j)‖⁻²)`. NW's proof
also assumes `‖∇f (x k)‖ ≥ γ` only for large `k` (5.64) but uses it for all `j ≤ k` in (5.68), and
counts `k` instead of `k + 1` terms there; here the first terms enter through a constant. Algorithm
5.4 stops at a stationary point; here a vanishing gradient makes the direction vanish, the run stays
at the stationary point, and the conclusion holds trivially, so no gradient needs to be nonzero.

Left out: the Polak–Ribière, PR+ and Hestenes–Stiefel methods and the choices (5.49), (5.50);
Powell's example [NW, Theorem 5.8][NW] (an existence proof that NW do not give); the global
convergence of PR+ with a modified line search; the reduction of Algorithm 5.4 to Algorithm 5.2
on strongly convex quadratics with exact line searches; the `n`-step quadratic convergence
(5.51).

Mathlib has no nonlinear conjugate gradient method, and no open Mathlib PR proposes one
(searched on 2026-12-03 for conjugate gradient, Fletcher-Reeves, Polak-Ribiere, nonlinear CG).
optlib has none. ReasBook's formalization of [Sun–Yuan][SunYuan2006] (branch v4.30.0,
Chapter 4) states the Fletcher–Reeves and Dai–Yuan convergence theorems (Theorems 4.3.5,
4.3.6) with `sorry`; its later branch `book/optimization-lean432` proves them. Nothing is adapted
from it.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 5.2
  (Algorithm 5.4, (5.41)–(5.68), Lemma 5.6, Theorem 5.7, Exercise 5.12).
* [W. Sun, Y.-X. Yuan, *Optimization Theory and Methods: Nonlinear Programming*][SunYuan2006],
  Springer, 2006, Chapter 4.

## Tags

conjugate gradient method, Fletcher–Reeves, strong Wolfe conditions, Zoutendijk's theorem,
descent direction, global convergence, restart
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Descent directions -/

section Descent

variable {g p : ℕ → H} {β : ℕ → ℝ} {c₂ : ℝ}

/-- **The angle bounds of the Fletcher–Reeves method** [NW, Lemma 5.6, (5.53)][NW], for every
parameter `|β (k + 1)| ≤ β^FR (k + 1) = ‖g (k + 1)‖² / ‖g k‖²` ([NW, Exercise 5.12][NW]), stated
without the denominator as `|β (k + 1)| ‖g k‖² ≤ ‖g (k + 1)‖²`, and every `0 ≤ c₂ < 1`: if
`p 0 = -g 0`, `p (k + 1) = -g (k + 1) + β (k + 1) p k` and the steps satisfy the second strong Wolfe
condition `|⟪g (k + 1), p k⟫| ≤ c₂ |⟪g k, p k⟫|` (5.43b), then
`-‖g k‖² ≤ (1 - c₂) ⟪g k, p k⟫ ≤ (2 c₂ - 1) ‖g k‖²`, which is (5.53) multiplied by
`(1 - c₂) ‖g k‖²`. Here `g k` stands for the gradient at the `k`-th iterate; no gradient needs to be
nonzero. -/
theorem nonlinearCG_inner_bounds (hc₂ : 0 ≤ c₂) (hc₂' : c₂ < 1) (hp0 : p 0 = -g 0)
    (hp : ∀ k, p (k + 1) = -g (k + 1) + β (k + 1) • p k)
    (hβ : ∀ k, |β (k + 1)| * ‖g k‖ ^ 2 ≤ ‖g (k + 1)‖ ^ 2)
    (hcurv : ∀ k, |⟪g (k + 1), p k⟫_ℝ| ≤ c₂ * |⟪g k, p k⟫_ℝ|) (k : ℕ) :
    -‖g k‖ ^ 2 ≤ (1 - c₂) * ⟪g k, p k⟫_ℝ ∧ (1 - c₂) * ⟪g k, p k⟫_ℝ ≤ (2 * c₂ - 1) * ‖g k‖ ^ 2 := by
  induction k with
  | zero =>
    rw [hp0, inner_neg_right, real_inner_self_eq_norm_sq]
    constructor <;> nlinarith [sq_nonneg ‖g 0‖]
  | succ k ih =>
    set G := ‖g k‖ ^ 2
    set G' := ‖g (k + 1)‖ ^ 2
    set t := ⟪g k, p k⟫_ℝ
    set s := ⟪g (k + 1), p k⟫_ℝ
    have hG : 0 ≤ G := by positivity
    have hG' : 0 ≤ G' := by positivity
    -- `(1 - c₂) |t| ≤ G`
    have ht : (1 - c₂) * |t| ≤ G := by
      rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [ih.1, ih.2]
    -- `|β| G ≤ G'`
    have hβG : |β (k + 1)| * G ≤ G' := hβ k
    -- `(1 - c₂) |β s| ≤ c₂ G'`
    have hβs : (1 - c₂) * |β (k + 1) * s| ≤ c₂ * G' := by
      rw [abs_mul]
      have h1 : (1 - c₂) * (|β (k + 1)| * |s|) ≤ (1 - c₂) * (|β (k + 1)| * (c₂ * |t|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcurv k) (abs_nonneg _))
          (by linarith)
      have h2 : (1 - c₂) * (|β (k + 1)| * (c₂ * |t|)) = c₂ * |β (k + 1)| * ((1 - c₂) * |t|) := by
        ring
      have h3 : c₂ * |β (k + 1)| * ((1 - c₂) * |t|) ≤ c₂ * |β (k + 1)| * G :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg hc₂ (abs_nonneg _))
      have h4 : c₂ * |β (k + 1)| * G ≤ c₂ * G' := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hβG hc₂
      linarith
    have he : ⟪g (k + 1), p (k + 1)⟫_ℝ = -G' + β (k + 1) * s := by
      rw [hp, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
    rw [he]
    have hab := abs_le.1 (show |(1 - c₂) * (β (k + 1) * s)| ≤ c₂ * G' by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - c₂)]; exact hβs)
    constructor <;> nlinarith [hab.1, hab.2]

/-- Under the hypotheses of `ConvexAnalysis.nonlinearCG_inner_bounds`,
`(1 - c₂) |⟪g k, p k⟫| ≤ ‖g k‖²`. -/
theorem nonlinearCG_abs_inner_le (hc₂ : 0 ≤ c₂) (hc₂' : c₂ < 1) (hp0 : p 0 = -g 0)
    (hp : ∀ k, p (k + 1) = -g (k + 1) + β (k + 1) • p k)
    (hβ : ∀ k, |β (k + 1)| * ‖g k‖ ^ 2 ≤ ‖g (k + 1)‖ ^ 2)
    (hcurv : ∀ k, |⟪g (k + 1), p k⟫_ℝ| ≤ c₂ * |⟪g k, p k⟫_ℝ|) (k : ℕ) :
    (1 - c₂) * |⟪g k, p k⟫_ℝ| ≤ ‖g k‖ ^ 2 := by
  have hb := nonlinearCG_inner_bounds hc₂ hc₂' hp0 hp hβ hcurv k
  rcases abs_cases ⟪g k, p k⟫_ℝ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [hb.1, hb.2]

/-- **The bound (5.66)**: under the hypotheses of `ConvexAnalysis.nonlinearCG_inner_bounds`,
`(1 - c₂) |⟪g (k + 1), p k⟫| ≤ c₂ ‖g k‖²`. -/
theorem nonlinearCG_abs_inner_succ_le (hc₂ : 0 ≤ c₂) (hc₂' : c₂ < 1) (hp0 : p 0 = -g 0)
    (hp : ∀ k, p (k + 1) = -g (k + 1) + β (k + 1) • p k)
    (hβ : ∀ k, |β (k + 1)| * ‖g k‖ ^ 2 ≤ ‖g (k + 1)‖ ^ 2)
    (hcurv : ∀ k, |⟪g (k + 1), p k⟫_ℝ| ≤ c₂ * |⟪g k, p k⟫_ℝ|) (k : ℕ) :
    (1 - c₂) * |⟪g (k + 1), p k⟫_ℝ| ≤ c₂ * ‖g k‖ ^ 2 := by
  have ht := nonlinearCG_abs_inner_le hc₂ hc₂' hp0 hp hβ hcurv k
  calc (1 - c₂) * |⟪g (k + 1), p k⟫_ℝ| ≤ (1 - c₂) * (c₂ * |⟪g k, p k⟫_ℝ|) :=
        mul_le_mul_of_nonneg_left (hcurv k) (by linarith)
    _ = c₂ * ((1 - c₂) * |⟪g k, p k⟫_ℝ|) := by ring
    _ ≤ c₂ * ‖g k‖ ^ 2 := mul_le_mul_of_nonneg_left ht hc₂

/-- **The Fletcher–Reeves directions are descent directions** [NW, Lemma 5.6][NW]: under the
hypotheses of `ConvexAnalysis.nonlinearCG_inner_bounds` with `c₂ < 1/2`, `⟪g k, p k⟫ < 0`
whenever `g k ≠ 0`. -/
theorem nonlinearCG_inner_neg (hc₂ : 0 ≤ c₂) (hc₂' : c₂ < 1 / 2) (hp0 : p 0 = -g 0)
    (hp : ∀ k, p (k + 1) = -g (k + 1) + β (k + 1) • p k)
    (hβ : ∀ k, |β (k + 1)| * ‖g k‖ ^ 2 ≤ ‖g (k + 1)‖ ^ 2)
    (hcurv : ∀ k, |⟪g (k + 1), p k⟫_ℝ| ≤ c₂ * |⟪g k, p k⟫_ℝ|) {k : ℕ} (hg : g k ≠ 0) :
    ⟪g k, p k⟫_ℝ < 0 := by
  have h := (nonlinearCG_inner_bounds hc₂ (by linarith) hp0 hp hβ hcurv k).2
  have hG : 0 < ‖g k‖ ^ 2 := by positivity
  nlinarith

end Descent

/-! ### Global convergence -/

section Convergence

variable {f : H → ℝ} {f' : H → H} {c₁ c₂ L : ℝ} {x p : ℕ → H} {α β : ℕ → ℝ}

/-- **Global convergence of nonlinear conjugate gradient methods with restarts** [NW, (5.61),
(5.62)][NW]: for a line search method with descent directions and Wolfe steps under the
hypotheses of Zoutendijk's theorem
(`ConvexAnalysis.summable_inner_sq_div_norm_sq_of_wolfeConditions`),
if the method restarts infinitely often with the steepest descent direction `p k = -f' (x k)`,
then `liminf ‖f' (x k)‖ = 0`: for every `ε > 0`, `‖f' (x k)‖ < ε` for infinitely many `k`. -/
theorem frequently_norm_lt_of_frequently_eq_neg
    (hx : ∀ k, x (k + 1) = x k + α k • p k) (hα : ∀ k, 0 ≤ α k)
    (hp : ∀ k, ⟪f' (x k), p k⟫_ℝ < 0)
    (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hL : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hbdd : BddBelow (range fun k ↦ f (x k))) (hrestart : ∃ᶠ k in atTop, p k = -f' (x k))
    {ε : ℝ} (hε : 0 < ε) : ∃ᶠ k in atTop, ‖f' (x k)‖ < ε := by
  have hs := summable_inner_sq_div_norm_sq_of_wolfeConditions hx hα hp hW hc₁ hc₂ hL hbdd
  have hev : ∀ᶠ k in atTop, ⟪f' (x k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2 < ε ^ 2 :=
    hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by positivity))
  refine (hrestart.and_eventually hev).mono fun k ⟨hk, hlt⟩ ↦ ?_
  have hg : f' (x k) ≠ 0 := by
    intro h0
    have := hp k
    rw [h0, inner_zero_left] at this
    exact lt_irrefl _ this
  rw [hk, inner_neg_right, norm_neg, real_inner_self_eq_norm_sq, neg_sq,
    pow_two (‖f' (x k)‖ ^ 2), mul_div_assoc, div_self (by positivity), mul_one] at hlt
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 hlt

/-- The growth bound (5.67) of the directions: under the hypotheses of
`ConvexAnalysis.nonlinearCG_inner_bounds` with nonzero `g k`,
`‖p k‖² ≤ c₃ ‖g k‖⁴ ∑_{j ≤ k} ‖g j‖⁻²` with `c₃ = (1 + c₂) / (1 - c₂)`. -/
theorem nonlinearCG_norm_sq_le {g : ℕ → H} (hc₂ : 0 ≤ c₂) (hc₂' : c₂ < 1) (hp0 : p 0 = -g 0)
    (hp : ∀ k, p (k + 1) = -g (k + 1) + β (k + 1) • p k)
    (hβ : ∀ k, |β (k + 1)| * ‖g k‖ ^ 2 ≤ ‖g (k + 1)‖ ^ 2)
    (hcurv : ∀ k, |⟪g (k + 1), p k⟫_ℝ| ≤ c₂ * |⟪g k, p k⟫_ℝ|) (hg : ∀ k, g k ≠ 0) (k : ℕ) :
    ‖p k‖ ^ 2 ≤ (1 + c₂) / (1 - c₂) * ‖g k‖ ^ 4 *
      ∑ j ∈ Finset.range (k + 1), 1 / ‖g j‖ ^ 2 := by
  have hc3 : 1 ≤ (1 + c₂) / (1 - c₂) := by rw [le_div_iff₀ (by linarith)]; linarith
  induction k with
  | zero =>
    have hG : 0 < ‖g 0‖ ^ 2 := by have := hg 0; positivity
    have e : (1 + c₂) / (1 - c₂) * ‖g 0‖ ^ 4 * (1 / ‖g 0‖ ^ 2) =
        (1 + c₂) / (1 - c₂) * ‖g 0‖ ^ 2 := by
      field_simp
    rw [hp0, norm_neg, Finset.sum_range_one, e]
    nlinarith
  | succ k ih =>
    set G := ‖g k‖ ^ 2
    set G' := ‖g (k + 1)‖ ^ 2
    set D := ∑ j ∈ Finset.range (k + 1), 1 / ‖g j‖ ^ 2
    set c₃ := (1 + c₂) / (1 - c₂)
    have hG : 0 < G := by have := hg k; positivity
    have hG' : 0 < G' := by have := hg (k + 1); positivity
    have hβG : |β (k + 1)| * G ≤ G' := hβ k
    -- `2 |β| |⟪g (k + 1), p k⟫| ≤ 2 c₂ / (1 - c₂) G'`, from (5.66)
    have hcross : (1 - c₂) * (2 * |β (k + 1)| * |⟪g (k + 1), p k⟫_ℝ|) ≤ 2 * c₂ * G' := by
      have h66 := nonlinearCG_abs_inner_succ_le hc₂ hc₂' hp0 hp hβ hcurv k
      calc (1 - c₂) * (2 * |β (k + 1)| * |⟪g (k + 1), p k⟫_ℝ|)
          = 2 * |β (k + 1)| * ((1 - c₂) * |⟪g (k + 1), p k⟫_ℝ|) := by ring
        _ ≤ 2 * |β (k + 1)| * (c₂ * G) :=
          mul_le_mul_of_nonneg_left h66 (by positivity)
        _ = 2 * c₂ * (|β (k + 1)| * G) := by ring
        _ ≤ 2 * c₂ * G' := mul_le_mul_of_nonneg_left hβG (by linarith)
    -- `β² ‖p k‖² ≤ c₃ G'² D`
    have hsq : β (k + 1) ^ 2 * ‖p k‖ ^ 2 ≤ c₃ * G' ^ 2 * D := by
      have hβ2 : β (k + 1) ^ 2 * G ^ 2 ≤ G' ^ 2 := by
        rw [← sq_abs (β (k + 1)), ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hβG 2
      have ih' : ‖p k‖ ^ 2 ≤ c₃ * G ^ 2 * D := by
        have := ih; rwa [show ‖g k‖ ^ 4 = G ^ 2 by rw [← pow_mul]] at this
      have hD : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ by positivity
      calc β (k + 1) ^ 2 * ‖p k‖ ^ 2 ≤ β (k + 1) ^ 2 * (c₃ * G ^ 2 * D) :=
            mul_le_mul_of_nonneg_left ih' (sq_nonneg _)
        _ = c₃ * D * (β (k + 1) ^ 2 * G ^ 2) := by ring
        _ ≤ c₃ * D * G' ^ 2 :=
            mul_le_mul_of_nonneg_left hβ2 (mul_nonneg (by linarith) hD)
        _ = c₃ * G' ^ 2 * D := by ring
    -- expand `‖p (k + 1)‖²`
    have hexp : ‖p (k + 1)‖ ^ 2 ≤ G' + 2 * |β (k + 1)| * |⟪g (k + 1), p k⟫_ℝ| +
        β (k + 1) ^ 2 * ‖p k‖ ^ 2 := by
      rw [hp, norm_add_sq_real, norm_neg, inner_neg_left, real_inner_smul_right, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs]
      have := neg_abs_le (β (k + 1) * ⟪g (k + 1), p k⟫_ℝ)
      rw [abs_mul] at this
      nlinarith
    have hc3' : 0 < 1 - c₂ := by linarith
    have hcross' : 2 * |β (k + 1)| * |⟪g (k + 1), p k⟫_ℝ| ≤ (c₃ - 1) * G' := by
      have e : c₃ - 1 = 2 * c₂ / (1 - c₂) := by
        simp only [c₃]; field_simp; ring
      rw [e, div_mul_eq_mul_div, le_div_iff₀ hc3', mul_comm]
      exact hcross
    rw [Finset.sum_range_succ, show ‖g (k + 1)‖ ^ 4 = G' ^ 2 by rw [← pow_mul]]
    have e2 : c₃ * G' ^ 2 * (D + 1 / G') = c₃ * G' ^ 2 * D + c₃ * G' := by
      field_simp
    rw [e2]
    linarith

/-- **Al-Baali's theorem** for nonlinear conjugate gradient methods with
`|β (k + 1)| ≤ β^FR (k + 1)` [NW, Theorem 5.7][NW] (NW's remark after the proof, with (5.47); this
covers Fletcher–Reeves, its restarted versions and the FR-PR method (5.48)): for the iteration
`x (k + 1) = x k + α k p k`, `α k ≥ 0`, with `p 0 = -∇f (x 0)`,
`p (k + 1) = -∇f (x (k + 1)) + β (k + 1) p k`, steps satisfying the strong Wolfe conditions with
`0 < c₁` and `0 ≤ c₂ < 1/2`, a gradient that is `L`-Lipschitz on the level set `{y | f y ≤ f (x 0)}`
and values bounded below along the iterates, `liminf ‖∇f (x k)‖ = 0`: for every `ε > 0`,
`‖∇f (x k)‖ < ε` for infinitely many `k`.

NW assume a bounded level set and a Lipschitz gradient on a neighbourhood of it (Assumptions 5.1),
and their proof uses the bound `‖∇f‖ ≤ γ̄` of (5.59); this bound is not needed, since the factor
`‖∇f (x k)‖⁴` of (5.67) cancels against the Zoutendijk sum (5.65). -/
theorem nonlinearCG_frequently_norm_lt (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 ≤ α k) (hp0 : p 0 = -f' (x 0))
    (hp : ∀ k, p (k + 1) = -f' (x (k + 1)) + β (k + 1) • p k)
    (hβ : ∀ k, |β (k + 1)| * ‖f' (x k)‖ ^ 2 ≤ ‖f' (x (k + 1))‖ ^ 2)
    (hW : ∀ k, StrongWolfeConditions f f' c₁ c₂ (x k) (p k) (α k)) (hc₁ : 0 < c₁)
    (hc₂ : 0 ≤ c₂) (hc₂' : c₂ < 1 / 2)
    (hL : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hbdd : BddBelow (range fun k ↦ f (x k))) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ‖f' (x k)‖ < ε := by
  by_cases hg : ∀ k, f' (x k) ≠ 0
  swap
  · -- the run reaches a stationary point and stays there
    push Not at hg
    classical
    obtain ⟨K, hK, hmin⟩ : ∃ K, f' (x K) = 0 ∧ ∀ j < K, f' (x j) ≠ 0 :=
      ⟨Nat.find hg, Nat.find_spec hg, fun j hj ↦ Nat.find_min hg hj⟩
    have hpK : p K = 0 := by
      cases K with
      | zero => rw [hp0, hK, neg_zero]
      | succ K =>
        have hG : 0 < ‖f' (x K)‖ ^ 2 := by have := hmin K K.lt_succ_self; positivity
        have hb := hβ K
        rw [hK, norm_zero, zero_pow two_ne_zero] at hb
        have hβ0 : β (K + 1) = 0 :=
          abs_eq_zero.1 (le_antisymm (by nlinarith [abs_nonneg (β (K + 1))]) (abs_nonneg _))
        rw [hp, hK, hβ0, neg_zero, zero_smul, add_zero]
    have hstay : ∀ k, K ≤ k → f' (x k) = 0 ∧ p k = 0 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact ⟨hK, hpK⟩
      | succ k _ ih =>
        have hx' : x (k + 1) = x k := by rw [hx, ih.2, smul_zero, add_zero]
        refine ⟨by rw [hx', ih.1], ?_⟩
        rw [hp, hx', ih.1, ih.2, neg_zero, smul_zero, add_zero]
    exact (eventually_atTop.2 ⟨K, fun k hk ↦ by
      rw [(hstay k hk).1, norm_zero]; exact hε⟩).frequently
  set g : ℕ → H := fun k ↦ f' (x k)
  have hcurv : ∀ k, |⟪g (k + 1), p k⟫_ℝ| ≤ c₂ * |⟪g k, p k⟫_ℝ| := fun k ↦ by
    have := (hW k).2
    rwa [← hx k] at this
  have hdesc : ∀ k, ⟪f' (x k), p k⟫_ℝ < 0 := fun k ↦
    nonlinearCG_inner_neg (g := g) hc₂ hc₂' hp0 hp hβ hcurv (hg k)
  have hs := summable_inner_sq_div_norm_sq_of_wolfeConditions hx hα hdesc
    (fun k ↦ (hW k).wolfeConditions (hdesc k).le) hc₁ (by linarith) hL hbdd
  set δ := (1 - 2 * c₂) / (1 - c₂)
  set c₃ := (1 + c₂) / (1 - c₂)
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  have hc₃ : 0 < c₃ := div_pos (by linarith) (by linarith)
  set D : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), 1 / ‖g j‖ ^ 2
  have hD : ∀ k, 0 < D k := fun k ↦ Finset.sum_pos (fun j _ ↦ by have := hg j; positivity)
    ⟨0, by simp⟩
  -- the terms of the Zoutendijk sum are at least `δ² / (c₃ D k)`
  have hterm : ∀ k, δ ^ 2 / (c₃ * D k) ≤ ⟪g k, p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2 := by
    intro k
    have hb := (nonlinearCG_inner_bounds hc₂ (by linarith) hp0 hp hβ hcurv k).2
    have hG : 0 < ‖g k‖ ^ 2 := by have := hg k; positivity
    have hpk : p k ≠ 0 := by
      intro h0; have := hdesc k; simp [h0] at this
    have hpn : 0 < ‖p k‖ ^ 2 := by positivity
    -- `δ ‖g k‖² ≤ -⟪g k, p k⟫`
    have h1 : δ * ‖g k‖ ^ 2 ≤ -⟪g k, p k⟫_ℝ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : δ ^ 2 * (‖g k‖ ^ 2) ^ 2 ≤ ⟪g k, p k⟫_ℝ ^ 2 := by
      rw [← mul_pow, ← neg_sq ⟪g k, p k⟫_ℝ]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 := nonlinearCG_norm_sq_le hc₂ (by linarith) hp0 hp hβ hcurv hg k
    rw [show ‖g k‖ ^ 4 = (‖g k‖ ^ 2) ^ 2 by rw [← pow_mul]] at h3
    rw [div_le_div_iff₀ (mul_pos hc₃ (hD k)) hpn]
    calc δ ^ 2 * ‖p k‖ ^ 2 ≤ δ ^ 2 * (c₃ * (‖g k‖ ^ 2) ^ 2 * D k) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = δ ^ 2 * (‖g k‖ ^ 2) ^ 2 * (c₃ * D k) := by ring
      _ ≤ ⟪g k, p k⟫_ℝ ^ 2 * (c₃ * D k) :=
          mul_le_mul_of_nonneg_right h2 (mul_pos hc₃ (hD k)).le
  -- if `‖g k‖ ≥ ε` eventually, then `D k ≤ D K + (k + 1) / ε²` and the sum diverges
  by_contra hcon
  rw [not_frequently] at hcon
  obtain ⟨K, hK⟩ := eventually_atTop.1 hcon
  have hDle : ∀ k, D k ≤ D K + (k + 1) / ε ^ 2 := by
    intro k
    rcases le_total k K with hk | hk
    · have hmono : D k ≤ D K := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (by omega)) fun j _ _ ↦ by positivity
      have : 0 ≤ ((k : ℝ) + 1) / ε ^ 2 := by positivity
      linarith
    · induction k, hk using Nat.le_induction with
      | base =>
        have : 0 ≤ ((K : ℝ) + 1) / ε ^ 2 := by positivity
        linarith
      | succ k hk ih =>
        have hgk : ε ≤ ‖g (k + 1)‖ := not_lt.1 (hK (k + 1) (by omega))
        have h1 : 1 / ‖g (k + 1)‖ ^ 2 ≤ 1 / ε ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hε.le hgk 2)
        have e : D (k + 1) = D k + 1 / ‖g (k + 1)‖ ^ 2 := Finset.sum_range_succ _ _
        rw [e]
        push_cast
        have : ((k : ℝ) + 1 + 1) / ε ^ 2 = (k + 1) / ε ^ 2 + 1 / ε ^ 2 := by ring
        linarith
  -- comparison with the harmonic series
  set N : ℝ := D K * ε ^ 2 + 1
  have hN : 0 < N := by have := hD K; positivity
  have hharm : ¬Summable fun k : ℕ ↦ δ ^ 2 * ε ^ 2 / (c₃ * N) * (1 / ((k + 1 : ℕ) : ℝ)) := by
    intro hsum
    have hc : δ ^ 2 * ε ^ 2 / (c₃ * N) ≠ 0 := by positivity
    have := (hsum.mul_left (δ ^ 2 * ε ^ 2 / (c₃ * N))⁻¹)
    simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at this
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 this)
  refine hharm (hs.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ (le_trans ?_ (hterm k)))
  -- `δ² ε² / (c₃ N (k + 1)) ≤ δ² / (c₃ D k)`
  have hDk := hDle k
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hDN : D k * ε ^ 2 ≤ N * (k + 1) := by
    have h1 : D k * ε ^ 2 ≤ D K * ε ^ 2 + (k + 1) := by
      have := mul_le_mul_of_nonneg_right hDk (sq_nonneg ε)
      rwa [add_mul, div_mul_cancel₀ _ (by positivity)] at this
    have h2 : D K * ε ^ 2 ≤ D K * ε ^ 2 * (k + 1) :=
      le_mul_of_one_le_right (mul_nonneg (hD K).le (sq_nonneg ε))
        (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    simp only [N]
    nlinarith
  push_cast
  rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (mul_pos hc₃ (hD k))]
  have := mul_le_mul_of_nonneg_left hDN (mul_nonneg (sq_nonneg δ) hc₃.le)
  nlinarith [sq_nonneg δ]

/-- **Al-Baali's theorem for the Fletcher–Reeves method** [NW, Theorem 5.7][NW]: Algorithm 5.4
(FR) with strong Wolfe steps, `0 < c₁` and `0 ≤ c₂ < 1/2`, satisfies `liminf ‖∇f (x k)‖ = 0`,
under the hypotheses of `ConvexAnalysis.nonlinearCG_frequently_norm_lt` (no bounded level set,
no relation between `c₁` and `c₂`). -/
theorem fletcherReeves_frequently_norm_lt (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 ≤ α k) (hp0 : p 0 = -f' (x 0))
    (hp : ∀ k, p (k + 1) = -f' (x (k + 1)) +
      (‖f' (x (k + 1))‖ ^ 2 / ‖f' (x k)‖ ^ 2) • p k)
    (hW : ∀ k, StrongWolfeConditions f f' c₁ c₂ (x k) (p k) (α k)) (hc₁ : 0 < c₁)
    (hc₂ : 0 ≤ c₂) (hc₂' : c₂ < 1 / 2)
    (hL : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hbdd : BddBelow (range fun k ↦ f (x k))) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ‖f' (x k)‖ < ε := by
  refine nonlinearCG_frequently_norm_lt (β := fun k ↦ ‖f' (x k)‖ ^ 2 / ‖f' (x (k - 1))‖ ^ 2) hx hα
    hp0 hp (fun k ↦ ?_) hW hc₁ hc₂ hc₂' hL hbdd hε
  change |‖f' (x (k + 1))‖ ^ 2 / ‖f' (x k)‖ ^ 2| * ‖f' (x k)‖ ^ 2 ≤ ‖f' (x (k + 1))‖ ^ 2
  rw [abs_of_nonneg (by positivity)]
  rcases eq_or_ne (‖f' (x k)‖ ^ 2) 0 with h0 | h0
  · rw [h0, mul_zero]; positivity
  · rw [div_mul_cancel₀ _ h0]

end Convergence

end ConvexAnalysis
