/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.AcceleratedVariants
public import ConvexAnalysis.Fejer

/-!
# Line search: Armijo and Wolfe conditions, Zoutendijk's theorem

Line search methods `x (k + 1) = x k + α k p k` for `f : H → ℝ` on a real inner product space,
with a gradient `f'`, a descent direction `p` (`⟪f' x, p⟫ < 0`) and a step `α > 0`
[NW, Chapter 3][NW]. The step is chosen to satisfy the Armijo (sufficient decrease) condition,
by backtracking, or the (strong) Wolfe conditions; Zoutendijk's theorem turns these conditions
into global convergence.

## Main definitions

* `ConvexAnalysis.ArmijoCondition f f' c₁ x p α`: `f (x + α p) ≤ f x + c₁ α ⟪f' x, p⟫`
  [NW, (3.4)][NW].
* `ConvexAnalysis.WolfeConditions f f' c₁ c₂ x p α`: the Armijo condition and the curvature
  condition `c₂ ⟪f' x, p⟫ ≤ ⟪f' (x + α p), p⟫` [NW, (3.6)][NW].
* `ConvexAnalysis.StrongWolfeConditions f f' c₁ c₂ x p α`: the Armijo condition and
  `|⟪f' (x + α p), p⟫| ≤ c₂ |⟪f' x, p⟫|` [NW, (3.7)][NW].

## Main statements

* `ConvexAnalysis.exists_forall_armijoCondition`: all small steps satisfy the Armijo condition,
  for `f` with a gradient at `x` and `c₁ < 1`; `ConvexAnalysis.armijoCondition_backtrack`:
  **Armijo backtracking terminates** [NW, Algorithm 3.1][NW], with the library's
  `ConvexAnalysis.backtrack`.
* `ConvexAnalysis.exists_strongWolfeConditions`, `ConvexAnalysis.exists_Ioo_strongWolfeConditions`:
  **existence of (strong) Wolfe steps** [NW, Lemma 3.1][NW]: for `f` with gradients along the ray
  `x + t p`, `t ≥ 0`, bounded below on it, and `0 < c₁ < 1`, `c₁ < c₂`, a strong Wolfe step
  exists, and an interval of them if the gradient is continuous along the ray.
* `ConvexAnalysis.summable_inner_sq_div_norm_sq_of_wolfeConditions`: **Zoutendijk's theorem**
  [NW, Theorem 3.2][NW], `∑ cos² θ k ‖f' (x k)‖² = ∑ ⟪f' (x k), p k⟫² / ‖p k‖² < ∞` for Wolfe
  steps, values bounded below and a gradient that is Lipschitz on the level set;
  `ConvexAnalysis.tendsto_gradient_of_wolfeConditions`: `f' (x k) → 0` if the angle between
  `p k` and `-f' (x k)` stays away from `90°` [NW, (3.17), (3.18)][NW].
* `ConvexAnalysis.summable_norm_sq_of_armijoCondition`: **steepest descent with Armijo steps**
  bounded below gives `∑ ‖f' (x k)‖² < ∞` for values bounded below, with no differentiability;
  `ConvexAnalysis.steepestDescent_armijo_summable`: with Armijo backtracking and an `L`-Lipschitz
  gradient, `∑ ‖f' (x k)‖² < ∞` and `f' (x k) → 0`.
* `ConvexAnalysis.steepestDescent_armijo_mul_sub_le`,
  `ConvexAnalysis.steepestDescent_armijo_rate_of_le`: the **rate `O(1 / k)` of steepest descent
  with Armijo steps** for convex `f` and every `c₁ > 0`, for steps at most `τ`:
  `(2 ∑_{k ≤ N} α k + τ / c₁) (f (x (N + 1)) - f y) ≤ ‖x 0 - y‖² + τ / c₁ (f (x 0) - f y)`;
  `ConvexAnalysis.steepestDescent_armijo_rate`: for `1/2 ≤ c₁ < 1` the bound
  `f (x (N + 1)) - f y ≤ ‖x 0 - y‖² / (2 (N + 1) min τ (2 β (1 - c₁) / L))`, derived from
  `ConvexAnalysis.ista_rate_of_descent` with `g = 0`.

## Implementation notes

The conditions are predicates on the step `α`, with the gradient `f'` as a separate map, as
`ConvexAnalysis.ProxGradSufficientDecrease` for the proximal gradient method; Zoutendijk's
theorem and the decrease lemmas need no differentiability of `f` at all, only the conditions and
a Lipschitz bound on `f'`. Backtracking is `ConvexAnalysis.backtrack` of
`AcceleratedVariants.lean`, with the trial steps `σ k` as hypotheses (a fixed `τ`, or the
previous step), as in `ConvexAnalysis.ista_rate_backtrack_of_trial`; NW's contraction factor `ρ`
is `β` here, and NW's `ᾱ` is `σ k`. NW write `cos θ k = -⟪∇f k, p k⟫ / (‖∇f k‖ ‖p k‖)`
[NW, (3.12)][NW]; the statements use `⟪f' (x k), p k⟫² / ‖p k‖²`, which is
`cos² θ k ‖f' (x k)‖²` and needs no division by `‖f' (x k)‖`.

Relative to NW: Lemma 3.1 is proved for `c₁ < 1`, `c₁ ≤ c₂` for a single step and `c₁ < c₂` for
an interval (NW: `c₁ < c₂ < 1`), and a single strong Wolfe step needs no continuity of the
gradient (the step is a minimizer of `f (x + t p) - c₁ t ⟪f' x, p⟫` on an interval, where its
derivative vanishes); Theorem 3.2 needs the values bounded below only along the iterates and `f'`
Lipschitz only on the level set `{y | f y ≤ f (x 0)}` (NW: `f` bounded below, `C¹` with a
Lipschitz gradient on an open neighbourhood of it). The rate of steepest descent with Armijo
steps holds for every `c₁ > 0` with an extra term `τ / c₁ (f (x 0) - f y)`; for `c₁ ≥ 1/2` the
Armijo condition along `-f' x` implies Beck's sufficient decrease condition and gives the bound
without it. Constant steps `γ < 2 / L` are Armijo steps with `c₁ = 1 - γ L / 2`; the library's
`ConvexAnalysis.gradientDescent_summable_norm_sq` is derived from
`ConvexAnalysis.summable_norm_sq_of_armijoCondition`, and `ConvexAnalysis.gradientDescent_rate`
and `ConvexAnalysis.gradientDescent_rate_of_mul_lt_two` give the rates of constant steps. The
rates of steepest descent with exact line searches, on quadratics [NW, Theorem 3.3][NW] and near
a nondegenerate minimizer [NW, Theorem 3.4][NW], are not formalized.

Mathlib has no line search, Armijo or Wolfe conditions and no Zoutendijk theorem, and no open
Mathlib PR proposes them (searched on 2026-12-02 for Wolfe, Armijo, line search, Zoutendijk,
steepest descent, descent direction). optlib and ReasBook have no line search either.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Chapter 3
  ((3.4)–(3.7), (3.12), (3.17), (3.18), Lemma 3.1, Theorem 3.2, Algorithm 3.1, Theorems 3.3
  and 3.4).
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Theorem 10.21.

## Tags

line search, Armijo condition, sufficient decrease, Wolfe conditions, strong Wolfe conditions,
backtracking, Zoutendijk's theorem, steepest descent, global convergence
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H} {c₁ c₂ L : ℝ}

/-! ### The conditions -/

section Conditions

variable {x p : H} {α : ℝ}

/-- The **Armijo condition** (sufficient decrease condition) for the step `α` along `p` at `x`,
`f (x + α p) ≤ f x + c₁ α ⟪f' x, p⟫` [NW, (3.4)][NW]; `f'` is the gradient of `f`. -/
def ArmijoCondition (f : H → ℝ) (f' : H → H) (c₁ : ℝ) (x p : H) (α : ℝ) : Prop :=
  f (x + α • p) ≤ f x + c₁ * α * ⟪f' x, p⟫_ℝ

/-- The **Wolfe conditions** for the step `α` along `p` at `x` [NW, (3.6)][NW]: the Armijo
condition with the constant `c₁` and the curvature condition
`c₂ ⟪f' x, p⟫ ≤ ⟪f' (x + α p), p⟫` [NW, (3.5)][NW]. Nocedal–Wright take `0 < c₁ < c₂ < 1`; each
result states the bounds it needs. -/
def WolfeConditions (f : H → ℝ) (f' : H → H) (c₁ c₂ : ℝ) (x p : H) (α : ℝ) : Prop :=
  ArmijoCondition f f' c₁ x p α ∧ c₂ * ⟪f' x, p⟫_ℝ ≤ ⟪f' (x + α • p), p⟫_ℝ

/-- The **strong Wolfe conditions** for the step `α` along `p` at `x` [NW, (3.7)][NW]: the
Armijo condition with the constant `c₁` and `|⟪f' (x + α p), p⟫| ≤ c₂ |⟪f' x, p⟫|`. -/
def StrongWolfeConditions (f : H → ℝ) (f' : H → H) (c₁ c₂ : ℝ) (x p : H) (α : ℝ) : Prop :=
  ArmijoCondition f f' c₁ x p α ∧ |⟪f' (x + α • p), p⟫_ℝ| ≤ c₂ * |⟪f' x, p⟫_ℝ|

omit [CompleteSpace H] in
/-- The strong Wolfe conditions imply the Wolfe conditions along a direction with
`⟪f' x, p⟫ ≤ 0`. -/
theorem StrongWolfeConditions.wolfeConditions (h : StrongWolfeConditions f f' c₁ c₂ x p α)
    (hp : ⟪f' x, p⟫_ℝ ≤ 0) : WolfeConditions f f' c₁ c₂ x p α := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [abs_of_nonpos hp] at h2
  linarith [neg_abs_le ⟪f' (x + α • p), p⟫_ℝ]

omit [CompleteSpace H] in
/-- Along a descent direction (`⟪f' x, p⟫ < 0`), an Armijo step `α ≥ 0` with `c₁ ≥ 0` does not
increase `f`. -/
theorem ArmijoCondition.le (h : ArmijoCondition f f' c₁ x p α) (hc₁ : 0 ≤ c₁) (hα : 0 ≤ α)
    (hp : ⟪f' x, p⟫_ℝ ≤ 0) : f (x + α • p) ≤ f x := by
  have : c₁ * α * ⟪f' x, p⟫_ℝ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₁ hα) hp
  exact h.trans (by linarith)

/-- The derivative of `f` along the ray `t ↦ x + t p` is `⟪f' (x + t p), p⟫`. -/
theorem HasGradientAt.hasDerivAt_apply_add_smul {g : H} {t : ℝ}
    (hf : HasGradientAt f g (x + t • p)) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • p)) ⟪g, p⟫_ℝ t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • p) p t := by
    simpa using ((hasDerivAt_id t).smul_const p).const_add x
  have h2 := hf.hasFDerivAt.comp_hasDerivAt t h1
  rwa [InnerProductSpace.toDual_apply_apply] at h2

end Conditions

/-! ### Existence of steps -/

section Existence

variable {x p : H}

/-- **Armijo steps exist for all small steps** ([NW, Section 3.1][NW], Figure 3.3): if `f` has
the gradient `f' x` at `x`, `p` is a descent direction (`⟪f' x, p⟫ < 0`) and `c₁ < 1`, then
there is `δ > 0` such that every `α ∈ (0, δ]` satisfies the Armijo condition. -/
theorem exists_forall_armijoCondition (hf : HasGradientAt f (f' x) x) (hc₁ : c₁ < 1)
    (hp : ⟪f' x, p⟫_ℝ < 0) :
    ∃ δ > 0, ∀ α, 0 < α → α ≤ δ → ArmijoCondition f f' c₁ x p α := by
  set g := ⟪f' x, p⟫_ℝ
  have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • p)) g 0 :=
    HasGradientAt.hasDerivAt_apply_add_smul (by simpa using hf)
  have hε : 0 < (1 - c₁) * -g := mul_pos (by linarith) (by linarith)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 ((hasDerivAt_iff_isLittleO.1 hd).def hε)
  refine ⟨δ / 2, half_pos hδ, fun α hα hαδ ↦ ?_⟩
  have hα' : dist α 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα]
    linarith
  have h1 := h hα'
  simp only [zero_smul, add_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs,
    abs_of_pos hα] at h1
  have h2 := le_abs_self (f (x + α • p) - f x - α * g)
  unfold ArmijoCondition
  nlinarith

/-- **Armijo backtracking terminates** [NW, Algorithm 3.1][NW]: if `f` has the gradient `f' x`
at `x`, `p` is a descent direction and `c₁ < 1`, then for a trial step `s > 0` and `β ∈ (0, 1)`
the step `backtrack (ArmijoCondition f f' c₁ x p) s β` found by backtracking satisfies the Armijo
condition and lies in `(0, s]`. -/
theorem armijoCondition_backtrack (hf : HasGradientAt f (f' x) x) (hc₁ : c₁ < 1)
    (hp : ⟪f' x, p⟫_ℝ < 0) {s β : ℝ} (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ArmijoCondition f f' c₁ x p (backtrack (ArmijoCondition f f' c₁ x p) s β) ∧
      0 < backtrack (ArmijoCondition f f' c₁ x p) s β ∧
      backtrack (ArmijoCondition f f' c₁ x p) s β ≤ s := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_armijoCondition hf hc₁ hp
  obtain ⟨h1, h2, h3⟩ := backtrack_spec hs hβ0 hβ1 hδ h
  exact ⟨h1, (lt_min hs (mul_pos hβ0 hδ)).trans_le h2, h3⟩

/-- Along the ray of a descent direction, if `f` is bounded below on it, there is a step `α > 0`
at which the graph of `t ↦ f (x + t p)` lies strictly below the Armijo line
`t ↦ f x + c₁ t ⟪f' x, p⟫` and its tangent is parallel to it, `⟪f' (x + α p), p⟫ = c₁ ⟪f' x, p⟫`.
This plays the role of the step `α''` of the proof of [NW, Lemma 3.1][NW] (there found by the
mean value theorem before the first intersection with the line); here it is a minimizer of
`f (x + t p) - f x - c₁ t ⟪f' x, p⟫` on an interval `[0, T]` at whose end the function is
positive. -/
theorem exists_armijo_lt_and_inner_eq (hf : ∀ t : ℝ, 0 ≤ t → HasGradientAt f (f' (x + t • p))
    (x + t • p)) (hbdd : BddBelow ((fun t : ℝ ↦ f (x + t • p)) '' Ioi 0)) (hc₁ : 0 < c₁)
    (hc₁1 : c₁ < 1) (hp : ⟪f' x, p⟫_ℝ < 0) :
    ∃ α > 0, f (x + α • p) < f x + c₁ * α * ⟪f' x, p⟫_ℝ ∧
      ⟪f' (x + α • p), p⟫_ℝ = c₁ * ⟪f' x, p⟫_ℝ := by
  set g := ⟪f' x, p⟫_ℝ
  set h : ℝ → ℝ := fun t ↦ f (x + t • p) - f x - c₁ * t * g
  have hd : ∀ t, 0 ≤ t → HasDerivAt h (⟪f' (x + t • p), p⟫_ℝ - c₁ * g) t := by
    intro t ht
    have h3 : HasDerivAt (fun t : ℝ ↦ c₁ * t * g) (c₁ * g) t := by
      simpa using ((hasDerivAt_id t).const_mul c₁).mul_const g
    exact ((HasGradientAt.hasDerivAt_apply_add_smul (hf t ht)).sub_const (f x)).sub h3
  have hh0 : h 0 = 0 := by simp [h]
  -- `h` is negative at some `δ > 0`
  obtain ⟨δ, hδ, hδh⟩ := exists_forall_armijoCondition (f' := f') (hf 0 le_rfl |> fun h ↦ by
    simpa using h) (c₁ := (1 + c₁) / 2) (by linarith) hp
  have hhδ : h δ < 0 := by
    have := hδh δ hδ le_rfl
    unfold ArmijoCondition at this
    have : c₁ * δ * g > (1 + c₁) / 2 * δ * g := by
      nlinarith [mul_pos (mul_pos hδ (by linarith : (0 : ℝ) < -g)) (by linarith : (0 : ℝ) < 1 - c₁)]
    simp only [h]
    linarith
  -- `h` is positive at some `T > δ`, as `f` is bounded below along the ray
  obtain ⟨b, hb⟩ := hbdd
  set T := δ + |f x - b| / (c₁ * -g) + 1 with hT
  have hcg : 0 < c₁ * -g := mul_pos hc₁ (by linarith)
  have hδT : δ < T := by
    have : 0 ≤ |f x - b| / (c₁ * -g) := by positivity
    linarith
  have hhT : 0 < h T := by
    have h1 : b ≤ f (x + T • p) := hb ⟨T, by simp only [mem_Ioi]; linarith, rfl⟩
    have h2 : |f x - b| < T * (c₁ * -g) := by
      have : |f x - b| = |f x - b| / (c₁ * -g) * (c₁ * -g) := (div_mul_cancel₀ _ hcg.ne').symm
      nlinarith [abs_nonneg (f x - b)]
    have h3 := le_abs_self (f x - b)
    simp only [h]
    nlinarith
  -- a minimizer of `h` on `[0, T]` lies in the interior
  have hcont : ContinuousOn h (Icc 0 T) := fun t ht ↦ (hd t ht.1).continuousAt.continuousWithinAt
  obtain ⟨α, hα, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith)) hcont
  have hαδ : h α ≤ h δ := hmin ⟨hδ.le, hδT.le⟩
  have hα0 : α ≠ 0 := by
    rintro rfl
    linarith
  have hαT : α ≠ T := by
    rintro rfl
    linarith
  have hαI : α ∈ Ioo 0 T := ⟨lt_of_le_of_ne hα.1 (Ne.symm hα0), lt_of_le_of_ne hα.2 hαT⟩
  have hloc : IsLocalMin h α := hmin.isLocalMin (Icc_mem_nhds hαI.1 hαI.2)
  have hder := hloc.hasDerivAt_eq_zero (hd α hα.1)
  refine ⟨α, hαI.1, ?_, by linarith⟩
  have : h α < 0 := hαδ.trans_lt hhδ
  simp only [h] at this
  linarith

/-- **Existence of strong Wolfe steps** [NW, Lemma 3.1][NW]: if `f` has gradients `f'` along the
ray `{x + t p | t ≥ 0}`, is bounded below on it, `p` is a descent direction and `0 < c₁ < 1`,
`c₁ ≤ c₂`, then some step `α > 0` satisfies the strong Wolfe conditions (and so the Wolfe
conditions, `StrongWolfeConditions.wolfeConditions`). No continuity of the gradient is needed for
a single step; NW assume `f` continuously differentiable and `c₁ < c₂ < 1`. -/
theorem exists_strongWolfeConditions (hf : ∀ t : ℝ, 0 ≤ t → HasGradientAt f (f' (x + t • p))
    (x + t • p)) (hbdd : BddBelow ((fun t : ℝ ↦ f (x + t • p)) '' Ioi 0)) (hc₁ : 0 < c₁)
    (hc₁1 : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) (hp : ⟪f' x, p⟫_ℝ < 0) :
    ∃ α > 0, StrongWolfeConditions f f' c₁ c₂ x p α := by
  obtain ⟨α, hα, h1, h2⟩ := exists_armijo_lt_and_inner_eq hf hbdd hc₁ hc₁1 hp
  refine ⟨α, hα, h1.le, ?_⟩
  rw [h2, abs_mul, abs_of_pos hc₁]
  exact mul_le_mul_of_nonneg_right hc₁₂ (abs_nonneg _)

/-- **Intervals of strong Wolfe steps** [NW, Lemma 3.1][NW]: if moreover the slope
`t ↦ ⟪f' (x + t p), p⟫` is continuous on `(0, ∞)` (for instance, `f'` continuous), then a whole
interval `(a, b)` of steps, `0 < a < b`, satisfies the
strong Wolfe conditions, and so the Wolfe conditions. -/
theorem exists_Ioo_strongWolfeConditions (hf : ∀ t : ℝ, 0 ≤ t → HasGradientAt f (f' (x + t • p))
    (x + t • p)) (hcont : ContinuousOn (fun t : ℝ ↦ ⟪f' (x + t • p), p⟫_ℝ) (Ioi 0))
    (hbdd : BddBelow ((fun t : ℝ ↦ f (x + t • p)) '' Ioi 0)) (hc₁ : 0 < c₁) (hc₁1 : c₁ < 1)
    (hc₁₂ : c₁ < c₂) (hp : ⟪f' x, p⟫_ℝ < 0) :
    ∃ a b, 0 < a ∧ a < b ∧ ∀ α ∈ Ioo a b, StrongWolfeConditions f f' c₁ c₂ x p α := by
  set g := ⟪f' x, p⟫_ℝ
  obtain ⟨α, hα, h1, h2⟩ := exists_armijo_lt_and_inner_eq hf hbdd hc₁ hc₁1 hp
  -- both conditions hold strictly at `α`, and the functions involved are continuous there
  have hc1 : ContinuousAt (fun t : ℝ ↦ f (x + t • p) - (f x + c₁ * t * g)) α :=
    ((HasGradientAt.hasDerivAt_apply_add_smul (hf α hα.le)).continuousAt).sub (by fun_prop)
  have hc2 : ContinuousAt (fun t : ℝ ↦ |⟪f' (x + t • p), p⟫_ℝ|) α :=
    (hcont.continuousAt (Ioi_mem_nhds hα)).abs
  have hlt : |⟪f' (x + α • p), p⟫_ℝ| < c₂ * |g| := by
    rw [h2, abs_mul, abs_of_pos hc₁]
    exact mul_lt_mul_of_pos_right hc₁₂ (abs_pos.2 hp.ne)
  have hU : {t : ℝ | f (x + t • p) - (f x + c₁ * t * g) < 0} ∩
      {t | |⟪f' (x + t • p), p⟫_ℝ| < c₂ * |g|} ∩ Ioi 0 ∈ 𝓝 α :=
    inter_mem (inter_mem (hc1.eventually (gt_mem_nhds (by linarith)))
      (hc2.eventually (gt_mem_nhds hlt))) (Ioi_mem_nhds hα)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨max (α - ε) (α / 2), α + ε, lt_max_of_lt_right (half_pos hα),
    max_lt (by linarith) (by linarith), fun t ht ↦ ?_⟩
  have htb : t ∈ Metric.ball α ε := by
    rw [Real.ball_eq_Ioo]
    exact ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  obtain ⟨⟨ha, hb⟩, -⟩ := hball htb
  exact ⟨by simp only [mem_ofPred_eq] at ha; unfold ArmijoCondition; linarith, hb.le⟩

end Existence

/-! ### Zoutendijk's theorem -/

section Zoutendijk

omit [CompleteSpace H] in
/-- The curvature condition and a Lipschitz bound on the gradient between `x` and `x + α p`
bound the step from below: `(1 - c₂) (-⟪f' x, p⟫) ≤ L α ‖p‖²` (the first step of the proof of
[NW, Theorem 3.2][NW]). -/
theorem WolfeConditions.mul_neg_inner_le {x p : H} {α : ℝ}
    (hW : WolfeConditions f f' c₁ c₂ x p α) (hα : 0 ≤ α)
    (hL : ‖f' (x + α • p) - f' x‖ ≤ L * ‖x + α • p - x‖) :
    (1 - c₂) * -⟪f' x, p⟫_ℝ ≤ L * α * ‖p‖ ^ 2 := by
  have h1 := hW.2
  have h2 := real_inner_le_norm (f' (x + α • p) - f' x) p
  rw [inner_sub_left] at h2
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα] at hL
  have h3 := mul_le_mul_of_nonneg_right hL (norm_nonneg p)
  nlinarith

omit [CompleteSpace H] in
/-- **One step of Zoutendijk's argument** [NW, Theorem 3.2][NW]: a Wolfe step `α ≥ 0` along a
descent direction `p`, with `c₁ ≥ 0`, `c₂ < 1` and an `L`-Lipschitz bound on the gradient between
`x` and `x + α p`, decreases `f` by
`c₁ (1 - c₂) ⟪f' x, p⟫² / ‖p‖² ≤ L (f x - f (x + α p))`; here `⟪f' x, p⟫² / ‖p‖²` is
`cos² θ ‖f' x‖²` for the angle `θ` between `p` and `-f' x`. Moreover `L > 0`. -/
theorem WolfeConditions.mul_inner_sq_div_le {x p : H} {α : ℝ}
    (hW : WolfeConditions f f' c₁ c₂ x p α) (hc₁ : 0 ≤ c₁) (hc₂ : c₂ < 1) (hα : 0 ≤ α)
    (hp : ⟪f' x, p⟫_ℝ < 0) (hL : ‖f' (x + α • p) - f' x‖ ≤ L * ‖x + α • p - x‖) :
    c₁ * (1 - c₂) * (⟪f' x, p⟫_ℝ ^ 2 / ‖p‖ ^ 2) ≤ L * (f x - f (x + α • p)) ∧ 0 < L := by
  set g := ⟪f' x, p⟫_ℝ
  have hA := hW.mul_neg_inner_le hα hL
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [g] at hp
  have hpn : 0 < ‖p‖ ^ 2 := by positivity
  have hpos : 0 < (1 - c₂) * -g := mul_pos (by linarith) (by linarith)
  have hL0 : 0 < L := by
    by_contra h
    have : L * α * ‖p‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hα) hpn.le
    linarith
  refine ⟨?_, hL0⟩
  have hq : (1 - c₂) * (g ^ 2 / ‖p‖ ^ 2) ≤ L * α * -g := by
    rw [mul_div_assoc', div_le_iff₀ hpn]
    nlinarith
  have harm : c₁ * α * -g ≤ f x - f (x + α • p) := by
    have := hW.1
    unfold ArmijoCondition at this
    linarith
  calc c₁ * (1 - c₂) * (g ^ 2 / ‖p‖ ^ 2) = c₁ * ((1 - c₂) * (g ^ 2 / ‖p‖ ^ 2)) := by ring
    _ ≤ c₁ * (L * α * -g) := mul_le_mul_of_nonneg_left hq hc₁
    _ = L * (c₁ * α * -g) := by ring
    _ ≤ L * (f x - f (x + α • p)) := mul_le_mul_of_nonneg_left harm hL0.le

omit [CompleteSpace H] in
/-- Along a line search method with Wolfe steps `α k ≥ 0` along directions with
`⟪f' (x k), p k⟫ ≤ 0` and `c₁ ≥ 0`, the iterates stay in the level set `{y | f y ≤ f (x 0)}`, and
the values decrease. -/
theorem antitone_of_wolfeConditions {x p : ℕ → H} {α : ℕ → ℝ}
    (hx : ∀ k, x (k + 1) = x k + α k • p k) (hα : ∀ k, 0 ≤ α k)
    (hp : ∀ k, ⟪f' (x k), p k⟫_ℝ ≤ 0)
    (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k)) (hc₁ : 0 ≤ c₁) :
    Antitone (fun k ↦ f (x k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [hx k]
    exact (hW k).1.le hc₁ (hα k) (hp k)

omit [CompleteSpace H] in
/-- **Zoutendijk's theorem** [NW, Theorem 3.2][NW]: for a line search method
`x (k + 1) = x k + α k p k` with descent directions `p k`, steps `α k ≥ 0` satisfying the Wolfe
conditions with `0 < c₁` and `c₂ < 1`, values `f (x k)` bounded below and a gradient `f'` that is
`L`-Lipschitz on the level set `{y | f y ≤ f (x 0)}`, the Zoutendijk condition
`∑ cos² θ k ‖f' (x k)‖² < ∞` holds, written as `∑ ⟪f' (x k), p k⟫² / ‖p k‖² < ∞`. NW assume `f`
bounded below and continuously differentiable, with a Lipschitz gradient on an open set around
the level set; here `f'` is any map, and only the values along the iterates must be bounded
below. -/
theorem summable_inner_sq_div_norm_sq_of_wolfeConditions {x p : ℕ → H} {α : ℕ → ℝ}
    (hx : ∀ k, x (k + 1) = x k + α k • p k) (hα : ∀ k, 0 ≤ α k)
    (hp : ∀ k, ⟪f' (x k), p k⟫_ℝ < 0)
    (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hL : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hbdd : BddBelow (range fun k ↦ f (x k))) :
    Summable fun k ↦ ⟪f' (x k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2 := by
  obtain ⟨m, hm⟩ := hbdd
  have hanti := antitone_of_wolfeConditions hx hα (fun k ↦ (hp k).le) hW hc₁.le
  have hstep : ∀ k, c₁ * (1 - c₂) * (⟪f' (x k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2) ≤
      L * (f (x k) - f (x (k + 1))) ∧ 0 < L := fun k ↦ by
    have hLk := hL (x (k + 1)) (x k) (hanti (Nat.zero_le _)) (hanti (Nat.zero_le _))
    rw [hx k] at hLk ⊢
    exact (hW k).mul_inner_sq_div_le hc₁.le hc₂ (hα k) (hp k) hLk
  have hL0 := (hstep 0).2
  refine summable_of_mul_le_sub (a := fun k ↦ L * (f (x k) - m)) (c := c₁ * (1 - c₂))
    (mul_pos hc₁ (by linarith)) (fun k ↦ by positivity)
    (fun k ↦ mul_nonneg hL0.le (sub_nonneg.2 (hm ⟨k, rfl⟩))) fun k ↦ ?_
  have := (hstep k).1
  linarith

omit [CompleteSpace H] in
/-- **Global convergence of line search methods with an angle condition** [NW, (3.17),
(3.18)][NW]: under the hypotheses of Zoutendijk's theorem, if the angle between `p k` and
`-f' (x k)` is bounded away from `90°`, `δ ‖f' (x k)‖ ‖p k‖ ≤ -⟪f' (x k), p k⟫` with `δ > 0`, then
the gradients tend to `0`. -/
theorem tendsto_gradient_of_wolfeConditions {x p : ℕ → H} {α : ℕ → ℝ}
    (hx : ∀ k, x (k + 1) = x k + α k • p k) (hα : ∀ k, 0 ≤ α k)
    (hp : ∀ k, ⟪f' (x k), p k⟫_ℝ < 0)
    (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hL : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    (hbdd : BddBelow (range fun k ↦ f (x k))) {δ : ℝ} (hδ : 0 < δ)
    (hcos : ∀ k, δ * (‖f' (x k)‖ * ‖p k‖) ≤ -⟪f' (x k), p k⟫_ℝ) :
    Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) := by
  have hs := summable_inner_sq_div_norm_sq_of_wolfeConditions hx hα hp hW hc₁ hc₂ hL hbdd
  refine tendsto_zero_of_summable_norm_sq ((hs.div_const (δ ^ 2)).of_nonneg_of_le
    (fun k ↦ sq_nonneg _) fun k ↦ ?_)
  have hp0 : p k ≠ 0 := by
    rintro h
    have := hp k
    simp [h] at this
  have hpn : 0 < ‖p k‖ := norm_pos_iff.2 hp0
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  have h1 : 0 ≤ δ * (‖f' (x k)‖ * ‖p k‖) := by positivity
  nlinarith [mul_self_le_mul_self h1 (hcos k)]

end Zoutendijk

/-! ### Steepest descent with Armijo steps -/

section SteepestDescent

omit [CompleteSpace H] in
/-- The Armijo condition along the steepest descent direction `-f' x`:
`f (x - α f' x) ≤ f x - c₁ α ‖f' x‖²`. -/
theorem armijoCondition_neg_iff {x : H} {α : ℝ} :
    ArmijoCondition f f' c₁ x (-f' x) α ↔ f (x - α • f' x) ≤ f x - c₁ * α * ‖f' x‖ ^ 2 := by
  rw [ArmijoCondition, smul_neg, ← sub_eq_add_neg, inner_neg_right, real_inner_self_eq_norm_sq,
    mul_neg, ← sub_eq_add_neg]

omit [CompleteSpace H] in
/-- **Steepest descent with Armijo steps bounded below**: if `x (k + 1) = x k - α k f' (x k)`,
every step satisfies the Armijo condition along `-f' (x k)` with `c₁ > 0`, the steps satisfy
`α k ≥ ℓ > 0` and the values `f (x k)` are bounded below, then `∑ ‖f' (x k)‖² < ∞`. No
differentiability or convexity is needed; `f'` is any map. This covers backtracking
(`ConvexAnalysis.steepestDescent_armijo_summable`) and constant steps `γ < 2 / L`, which satisfy
the Armijo condition with `c₁ = 1 - γ L / 2` (`ConvexAnalysis.gradientDescent_summable_norm_sq`). -/
theorem summable_norm_sq_of_armijoCondition {x : ℕ → H} {α : ℕ → ℝ} {ℓ : ℝ} (hc₁ : 0 < c₁)
    (hℓ : 0 < ℓ) (hα : ∀ k, ℓ ≤ α k)
    (hA : ∀ k, ArmijoCondition f f' c₁ (x k) (-f' (x k)) (α k))
    (hx : ∀ k, x (k + 1) = x k - α k • f' (x k)) (hbdd : BddBelow (range fun k ↦ f (x k))) :
    Summable fun k ↦ ‖f' (x k)‖ ^ 2 := by
  obtain ⟨m, hm⟩ := hbdd
  refine summable_of_mul_le_sub (a := fun k ↦ f (x k) - m) (c := c₁ * ℓ) (mul_pos hc₁ hℓ)
    (fun k ↦ sq_nonneg _) (fun k ↦ sub_nonneg.2 (hm ⟨k, rfl⟩)) fun k ↦ ?_
  have h := armijoCondition_neg_iff.1 (hA k)
  rw [← hx k] at h
  nlinarith [mul_le_mul_of_nonneg_right (hα k) (mul_nonneg hc₁.le (sq_nonneg ‖f' (x k)‖))]

/-- **The rate of steepest descent with Armijo steps** for convex `f`, for every `c₁ > 0`: if
`x (k + 1) = x k - α k f' (x k)` with steps `0 ≤ α k ≤ τ` that satisfy the Armijo condition
along `-f' (x k)`, then for every `y`
`(2 ∑_{k ≤ N} α k + τ / c₁) (f (x (N + 1)) - f y) ≤ ‖x 0 - y‖² + τ / c₁ (f (x 0) - f y)`.
The proof adds the gradient inequality of `f` at `x k` to the expansion of `‖x (k + 1) - y‖²`,
and bounds the term `α k² ‖f' (x k)‖²` by the decrease `(τ / c₁) (f (x k) - f (x (k + 1)))`
that the Armijo condition gives. -/
theorem steepestDescent_armijo_mul_sub_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hc₁ : 0 < c₁) {τ : ℝ} {α : ℕ → ℝ} {x : ℕ → H}
    (hα : ∀ k, 0 ≤ α k) (hατ : ∀ k, α k ≤ τ)
    (hA : ∀ k, ArmijoCondition f f' c₁ (x k) (-f' (x k)) (α k))
    (hx : ∀ k, x (k + 1) = x k - α k • f' (x k)) (y : H) (N : ℕ) :
    (2 * ∑ k ∈ Finset.range (N + 1), α k + τ / c₁) * (f (x (N + 1)) - f y) ≤
      ‖x 0 - y‖ ^ 2 + τ / c₁ * (f (x 0) - f y) := by
  have hdec : ∀ k, c₁ * α k * ‖f' (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := fun k ↦ by
    have h := armijoCondition_neg_iff.1 (hA k)
    rw [← hx k] at h
    linarith
  have hanti : Antitone fun k ↦ f (x k) := antitone_nat_of_succ_le fun k ↦ by
    have := hdec k
    nlinarith [mul_nonneg (mul_nonneg hc₁.le (hα k)) (sq_nonneg ‖f' (x k)‖)]
  -- one step
  have hstep : ∀ k, 2 * α k * (f (x k) - f y) ≤ ‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2 +
      τ / c₁ * (f (x k) - f (x (k + 1))) := fun k ↦ by
    have hg := ConvexOn.add_hasGradientAt_le hf (mem_univ (x k)) (mem_univ y) (hf' (x k))
    have hn : ‖x (k + 1) - y‖ ^ 2 = ‖x k - y‖ ^ 2 - 2 * α k * ⟪f' (x k), x k - y⟫_ℝ +
        α k ^ 2 * ‖f' (x k)‖ ^ 2 := by
      rw [hx k, show x k - α k • f' (x k) - y = (x k - y) - α k • f' (x k) by abel,
        norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (hα k),
        real_inner_comm]
      ring
    have hy : f (x k) - f y ≤ ⟪f' (x k), x k - y⟫_ℝ := by
      have e : ⟪f' (x k), y - x k⟫_ℝ = -⟪f' (x k), x k - y⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hsq : α k ^ 2 * ‖f' (x k)‖ ^ 2 ≤ τ / c₁ * (f (x k) - f (x (k + 1))) := by
      have h1 : α k ^ 2 * ‖f' (x k)‖ ^ 2 ≤ α k / c₁ * (f (x k) - f (x (k + 1))) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
        nlinarith [mul_le_mul_of_nonneg_left (hdec k) (hα k)]
      refine h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hατ k) hc₁.le) ?_)
      nlinarith [mul_nonneg (mul_nonneg hc₁.le (hα k)) (sq_nonneg ‖f' (x k)‖), hdec k]
    nlinarith [mul_le_mul_of_nonneg_left hy (by linarith [hα k] : (0 : ℝ) ≤ 2 * α k)]
  -- summed
  have hsum : ∀ n, ∑ k ∈ Finset.range n, 2 * α k * (f (x k) - f y) + ‖x n - y‖ ^ 2 ≤
      ‖x 0 - y‖ ^ 2 + τ / c₁ * (f (x 0) - f (x n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep n]
  have hlow : (2 * ∑ k ∈ Finset.range (N + 1), α k) * (f (x (N + 1)) - f y) ≤
      ∑ k ∈ Finset.range (N + 1), 2 * α k * (f (x k) - f y) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk : f (x (N + 1)) ≤ f (x k) :=
      hanti ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans (Nat.le_succ N))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hk (f y)) (by linarith [hα k])
  nlinarith [hsum (N + 1), sq_nonneg ‖x (N + 1) - y‖]

/-- Under an `L`-Lipschitz gradient, the Armijo condition holds for every step `α ≥ 0` with
`α L ‖p‖² ≤ 2 (1 - c₁) (-⟪f' x, p⟫)`, by the descent lemma. -/
theorem armijoCondition_of_mul_le (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {x p : H} {α : ℝ} (hα : 0 ≤ α)
    (h : α * L * ‖p‖ ^ 2 ≤ 2 * (1 - c₁) * -⟪f' x, p⟫_ℝ) : ArmijoCondition f f' c₁ x p α := by
  have hd := descent_lemma hf' hL x (x + α • p)
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hα] at hd
  unfold ArmijoCondition
  nlinarith [mul_le_mul_of_nonneg_left h hα]

/-- Steepest descent steps `α ∈ [0, 2 (1 - c₁) / L]` satisfy the Armijo condition along
`p = -f' x`, for an `L`-Lipschitz gradient. -/
theorem armijoCondition_neg_of_mul_le (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (x : H) {α : ℝ} (hα : 0 ≤ α)
    (h : α * L ≤ 2 * (1 - c₁)) : ArmijoCondition f f' c₁ x (-f' x) α := by
  refine armijoCondition_of_mul_le hf' hL hα ?_
  rw [norm_neg, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- The steps of **steepest descent with Armijo backtracking** are bounded below: for an
`L`-Lipschitz gradient, `L > 0`, `c₁ < 1`, `β ∈ (0, 1)`, `τ > 0` and a trial step
`σ ≥ min τ (2 β (1 - c₁) / L)`, the step `backtrack (ArmijoCondition f f' c₁ x (-f' x)) σ β`
satisfies the Armijo condition and lies in `[min τ (2 β (1 - c₁) / L), σ]`. -/
theorem armijoCondition_backtrack_neg (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hc₁ : c₁ < 1) {τ β σ : ℝ} (hτ : 0 < τ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : min τ (2 * β * (1 - c₁) / L) ≤ σ) (x : H) :
    ArmijoCondition f f' c₁ x (-f' x) (backtrack (ArmijoCondition f f' c₁ x (-f' x)) σ β) ∧
      min τ (2 * β * (1 - c₁) / L) ≤ backtrack (ArmijoCondition f f' c₁ x (-f' x)) σ β ∧
      backtrack (ArmijoCondition f f' c₁ x (-f' x)) σ β ≤ σ := by
  have hδ : 0 < 2 * (1 - c₁) / L := div_pos (by linarith) hL0
  have hm : 0 < min τ (2 * β * (1 - c₁) / L) := lt_min hτ (by positivity)
  obtain ⟨h1, h2, h3⟩ := backtrack_spec (hm.trans_le hσ) hβ0 hβ1 hδ fun α hα hαδ ↦
    armijoCondition_neg_of_mul_le hf' hL x hα.le (by rwa [le_div_iff₀ hL0] at hαδ)
  refine ⟨h1, le_trans ?_ h2, h3⟩
  rw [show β * (2 * (1 - c₁) / L) = 2 * β * (1 - c₁) / L by ring]
  exact le_min hσ (min_le_right _ _)

/-- **Sufficient decrease of steepest descent with Armijo backtracking**: with the steps of
`armijoCondition_backtrack_neg` and `x (k + 1) = x k - α k f' (x k)`,
`f (x (k + 1)) ≤ f (x k) - c₁ min τ (2 β (1 - c₁) / L) ‖f' (x k)‖²`. -/
theorem steepestDescent_armijo_le (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ < 1) {τ β : ℝ}
    (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1) {σ α : ℕ → ℝ} {x : ℕ → H}
    (hσ : ∀ k, min τ (2 * β * (1 - c₁) / L) ≤ σ k)
    (hα : ∀ k, α k = backtrack (ArmijoCondition f f' c₁ (x k) (-f' (x k))) (σ k) β)
    (hx : ∀ k, x (k + 1) = x k - α k • f' (x k)) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) - c₁ * min τ (2 * β * (1 - c₁) / L) * ‖f' (x k)‖ ^ 2 := by
  obtain ⟨h1, h2, -⟩ := armijoCondition_backtrack_neg hf' hL0 hL hc₁ hτ hβ0 hβ1 (hσ k) (x k)
  rw [← hα k] at h1 h2
  have h := armijoCondition_neg_iff.1 h1
  rw [← hx k] at h
  nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hc₁0 (sq_nonneg ‖f' (x k)‖))]

/-- **Global convergence of steepest descent with Armijo backtracking** (the argument of
[NW, Theorem 3.2][NW] with the lower bound on backtracking steps of [NW, Section 3.1][NW] in
place of the curvature condition): for `f` with an `L`-Lipschitz gradient, `0 < c₁ < 1`,
`β ∈ (0, 1)`, trial steps `σ k ≥ min τ (2 β (1 - c₁) / L)` (a fixed `τ`, or the previous step), the
steps of Armijo backtracking and values `f (x k)` bounded below, `∑ ‖f' (x k)‖² < ∞`, so
`f' (x k) → 0`. No convexity is needed. -/
theorem steepestDescent_armijo_summable (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hc₁0 : 0 < c₁) (hc₁ : c₁ < 1) {τ β : ℝ}
    (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1) {σ α : ℕ → ℝ} {x : ℕ → H}
    (hσ : ∀ k, min τ (2 * β * (1 - c₁) / L) ≤ σ k)
    (hα : ∀ k, α k = backtrack (ArmijoCondition f f' c₁ (x k) (-f' (x k))) (σ k) β)
    (hx : ∀ k, x (k + 1) = x k - α k • f' (x k)) (hbdd : BddBelow (range fun k ↦ f (x k))) :
    Summable (fun k ↦ ‖f' (x k)‖ ^ 2) ∧ Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) := by
  have hb := fun k ↦ armijoCondition_backtrack_neg hf' hL0 hL hc₁ hτ hβ0 hβ1 (hσ k) (x k)
  have hs : Summable (fun k ↦ ‖f' (x k)‖ ^ 2) :=
    summable_norm_sq_of_armijoCondition hc₁0 (lt_min hτ (by
        have : 0 < 1 - c₁ := by linarith
        positivity)) (fun k ↦ (hα k) ▸ (hb k).2.1) (fun k ↦ (hα k) ▸ (hb k).1) hx hbdd
  exact ⟨hs, tendsto_zero_of_summable_norm_sq hs⟩

/-- **Rate of steepest descent with Armijo backtracking for every `c₁ ∈ (0, 1)`**: for convex `f`
with an `L`-Lipschitz gradient, `β ∈ (0, 1)`, trial steps
`min τ (2 β (1 - c₁) / L) ≤ σ k ≤ τ` (for instance the fixed trial step `τ`) and the steps of
Armijo backtracking, with `ℓ = min τ (2 β (1 - c₁) / L)`,
`f (x (N + 1)) - f y ≤ (‖x 0 - y‖² + τ / c₁ (f (x 0) - f y)) / (2 (N + 1) ℓ + τ / c₁)` for every
`y`, from `ConvexAnalysis.steepestDescent_armijo_mul_sub_le`. For `c₁ ≥ 1/2`
`ConvexAnalysis.steepestDescent_armijo_rate` has no term in `f (x 0) - f y`. -/
theorem steepestDescent_armijo_rate_of_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hc₁0 : 0 < c₁) (hc₁ : c₁ < 1) {τ β : ℝ}
    (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1) {σ α : ℕ → ℝ} {x : ℕ → H}
    (hσ : ∀ k, min τ (2 * β * (1 - c₁) / L) ≤ σ k) (hστ : ∀ k, σ k ≤ τ)
    (hα : ∀ k, α k = backtrack (ArmijoCondition f f' c₁ (x k) (-f' (x k))) (σ k) β)
    (hx : ∀ k, x (k + 1) = x k - α k • f' (x k)) (y : H) (N : ℕ) :
    f (x (N + 1)) - f y ≤ (‖x 0 - y‖ ^ 2 + τ / c₁ * (f (x 0) - f y)) /
      (2 * (N + 1) * min τ (2 * β * (1 - c₁) / L) + τ / c₁) := by
  set ℓ := min τ (2 * β * (1 - c₁) / L)
  have hℓ : 0 < ℓ := lt_min hτ (by
    have : 0 < 1 - c₁ := by linarith
    positivity)
  have hb : ∀ k, ArmijoCondition f f' c₁ (x k) (-f' (x k)) (α k) ∧ ℓ ≤ α k ∧ α k ≤ τ :=
    fun k ↦ by
      obtain ⟨h1, h2, h3⟩ := armijoCondition_backtrack_neg hf' hL0 hL hc₁ hτ hβ0 hβ1 (hσ k) (x k)
      rw [← hα k] at h1 h2 h3
      exact ⟨h1, h2, h3.trans (hστ k)⟩
  have h := steepestDescent_armijo_mul_sub_le hf hf' hc₁0 (fun k ↦ hℓ.le.trans (hb k).2.1)
    (fun k ↦ (hb k).2.2) (fun k ↦ (hb k).1) hx y N
  have hsum : (N + 1) * ℓ ≤ ∑ k ∈ Finset.range (N + 1), α k := by
    have := Finset.card_nsmul_le_sum (Finset.range (N + 1)) α ℓ fun k _ ↦ (hb k).2.1
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact_mod_cast this
  have hT : 0 < τ / c₁ := div_pos hτ hc₁0
  have hanti : f (x (N + 1)) ≤ f (x 0) := by
    have hdec : ∀ k, f (x (k + 1)) ≤ f (x k) := fun k ↦ by
      have h := armijoCondition_neg_iff.1 (hb k).1
      rw [← hx k] at h
      nlinarith [mul_nonneg (mul_nonneg hc₁0.le (hℓ.le.trans (hb k).2.1))
        (sq_nonneg ‖f' (x k)‖)]
    exact (antitone_nat_of_succ_le (f := fun k ↦ f (x k)) hdec) (Nat.zero_le (N + 1))
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt 0 (f (x (N + 1)) - f y) with he | he
  · nlinarith [mul_le_mul_of_nonneg_right hsum he]
  · have h1 : 0 ≤ 2 * (N + 1) * ℓ := by positivity
    nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ -(f (x (N + 1)) - f y)),
      mul_le_mul_of_nonneg_left (sub_le_sub_right hanti (f y)) hT.le, sq_nonneg ‖x 0 - y‖]

/-- **Rate of steepest descent with Armijo backtracking** for convex `f` (the case `g = 0` of
`ConvexAnalysis.ista_rate_of_descent`, [Beck, Theorem 10.21][Beck]): for convex `f` with an
`L`-Lipschitz gradient, `1/2 ≤ c₁ < 1`, `β ∈ (0, 1)`, trial steps
`σ k ≥ min τ (2 β (1 - c₁) / L)` and the steps of Armijo backtracking,
`f (x (N + 1)) - f y ≤ ‖x 0 - y‖² / (2 (N + 1) min τ (2 β (1 - c₁) / L))` for every `y`. For
`c₁ = 1/2` the Armijo condition along `-f' x` is the sufficient decrease condition
`ProxGradSufficientDecrease f f' 0 x` of Beck's backtracking, and the bound is that of
`ConvexAnalysis.ista_rate_backtrack_of_trial`. For `0 < c₁ < 1/2` see
`ConvexAnalysis.steepestDescent_armijo_rate_of_le`. -/
theorem steepestDescent_armijo_rate (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hc₁half : 1 / 2 ≤ c₁) (hc₁ : c₁ < 1) {τ β : ℝ}
    (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1) {σ α : ℕ → ℝ} {x : ℕ → H}
    (hσ : ∀ k, min τ (2 * β * (1 - c₁) / L) ≤ σ k)
    (hα : ∀ k, α k = backtrack (ArmijoCondition f f' c₁ (x k) (-f' (x k))) (σ k) β)
    (hx : ∀ k, x (k + 1) = x k - α k • f' (x k)) (y : H) (N : ℕ) :
    f (x (N + 1)) - f y ≤ ‖x 0 - y‖ ^ 2 / (2 * (N + 1) * min τ (2 * β * (1 - c₁) / L)) := by
  set ℓ := min τ (2 * β * (1 - c₁) / L)
  have hℓ : 0 < ℓ := lt_min hτ (by
    have : 0 < 1 - c₁ := by linarith
    positivity)
  have hb : ∀ k, ArmijoCondition f f' c₁ (x k) (-f' (x k)) (α k) ∧ ℓ ≤ α k := fun k ↦ by
    obtain ⟨h1, h2, -⟩ := armijoCondition_backtrack_neg hf' hL0 hL hc₁ hτ hβ0 hβ1 (hσ k) (x k)
    rw [← hα k] at h1 h2
    exact ⟨h1, h2⟩
  have hpos : ∀ k, 0 < α k := fun k ↦ hℓ.trans_le (hb k).2
  have hdesc : ∀ k, f (x (k + 1)) ≤ f (x k) + ⟪f' (x k), x (k + 1) - x k⟫_ℝ +
      ‖x (k + 1) - x k‖ ^ 2 / (2 * α k) := fun k ↦ by
    have h1 := (hb k).1
    unfold ArmijoCondition at h1
    rw [smul_neg, ← sub_eq_add_neg, ← hx k, inner_neg_right, real_inner_self_eq_norm_sq] at h1
    rw [hx k, sub_sub_cancel_left, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (hpos k).le, real_inner_self_eq_norm_sq, ← hx k]
    have e : (α k * ‖f' (x k)‖) ^ 2 / (2 * α k) = α k / 2 * ‖f' (x k)‖ ^ 2 := by
      field_simp
    rw [e]
    nlinarith [mul_nonneg (hpos k).le (sq_nonneg ‖f' (x k)‖)]
  obtain ⟨r, hr, h⟩ := ista_rate_of_descent (g := 0) hf hf' convexFun_zero
    lowerSemicontinuous_const ⟨fun _ ↦ EReal.bot_lt_zero, 0, EReal.zero_lt_top⟩ hpos
    (fun k ↦ (hx k).trans (proxGradStep_zero f' (α k) _).symm) hdesc (y := y) (s := 0)
    (by simp) N
  have hr0 : r = 0 := by simpa using hr.symm
  rw [hr0] at h
  refine (by linarith : f (x (N + 1)) - f y ≤ f (x (N + 1)) + 0 - (f y + 0)).trans
    (h.trans ?_)
  have hsum : (N + 1) * ℓ ≤ ∑ k ∈ Finset.range (N + 1), α k := by
    have := Finset.card_nsmul_le_sum (Finset.range (N + 1)) α ℓ fun k _ ↦ (hb k).2
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact_mod_cast this
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

end SteepestDescent

end ConvexAnalysis
