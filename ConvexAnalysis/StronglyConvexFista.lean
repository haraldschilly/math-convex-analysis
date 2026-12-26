/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Cocoercive
public import ConvexAnalysis.UniformConvexity

/-!
# FISTA with constant momentum for strongly convex functions (V-FISTA)

Let `F = f + g` on a real Hilbert space `H`, where `f : H → ℝ` is `μ`-strongly convex with an
`L`-Lipschitz gradient `f'`, `0 < μ ≤ L`, and `g : H → EReal` is proper, lower semicontinuous and
convex. V-FISTA is the accelerated proximal gradient method with the constant momentum
`β = (1 - √(μ / L)) / (1 + √(μ / L))`,
`x (k + 1) = prox_{g / L} (y k - f' (y k) / L)`, `y (k + 1) = x (k + 1) + β (x (k + 1) - x k)`,
`y 0 = x 0`. Its values converge linearly with the factor `1 - √(μ / L)`, while the proximal
gradient method has the factor `1 - μ / L`.

## Main statements

* `ConvexAnalysis.vfista_sub_le`: **the rate of V-FISTA** [Beck, Theorem 10.42][Beck],
  `F (x k) - F z ≤ (1 - √(μ / L))ᵏ (F (x 0) - F z + μ / 2 ‖x 0 - z‖²)` for every `z` in the domain
  of `g`. The start `x 0` has to lie in the domain of `g`, since `F (x 0)` is part of the bound.
* `ConvexAnalysis.vfista_sub_le_of_descent`: the same with a step `γ`, `γ μ ≤ 1`, that satisfies the
  sufficient decrease condition at the points `y k`; the factor is `1 - √(γ μ)`.
* `ConvexAnalysis.vfista_sub_le_of_strongConvexFun`,
  `ConvexAnalysis.vfista_sub_le_of_descent_of_strongConvexFun`: the same for `m`-strongly convex
  `g`, `m ≥ 0`, with `q = (μ + m) / (L + m)` in place of `μ / L`
  [ChambollePock2016, Remark B.2][ChambollePock2016]. The other two are the case `m = 0`.
* `ConvexAnalysis.add_norm_sq_le_of_isMinOn`: quadratic growth of `F` at a minimizer,
  `F x⋆ + μ / 2 ‖z - x⋆‖² ≤ F z`, and `ConvexAnalysis.vfista_norm_sq_le`,
  `ConvexAnalysis.vfista_norm_sq_le_of_descent`: the iterates of V-FISTA converge linearly to the
  minimizer.

For the LASSO see `ConvexAnalysis.vfista_rate_lasso` in `Lasso.lean`.

## Implementation notes

**The proof** follows the energy `E k = F (x k) - F z + (μ + m) / 2 ‖v k - z‖²` with `v 0 = x 0` and
`v (k + 1) = x k + (x (k + 1) - x k) / a`, `a = √q`. The momentum is chosen so that
`(1 + a) y k = x k + a v k`, and the inequality of the proximal gradient step, compared with the
point `(1 - a) x k + a z`, gives `E (k + 1) ≤ (1 - a) E k`: the squares cancel up to a nonnegative
multiple of `‖x k - v k‖²`. Neither a minimizer nor the sign of `E k` is used, so `z` is any point
of the domain of `g`; Beck takes a minimizer.

**Sources.** Beck's proof follows the review of Chambolle and Pock, whose Theorem 4.10 has the
factor `1 - √q` for strongly convex `f` and `g` and a variable momentum, and whose Remark B.2 is the
method with constant momentum of this file, with the same bound. The review works in a Hilbert or
Euclidean space, and its inequalities hold for every comparison point. Added here is only that the
descent condition is needed just for the steps taken.

**The case `g = 0`** is Nesterov's constant step scheme III. There the bound is
`ConvexAnalysis.constantStep_sub_le` of `EstimateSequences.lean`, with the same constants, proved
from estimating sequences.

**Related work.** ReasBook proves Beck's theorem for minimizers in finite-dimensional spaces, optlib
has Nesterov's methods for convex functions without a linear rate; nothing was adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], MOS-SIAM Series on Optimization, SIAM,
  2017, Section 10.7.7.
* [A. Chambolle, T. Pock, *An introduction to continuous optimization for
  imaging*][ChambollePock2016], Acta Numerica 25, 2016, Section 4 and Appendix B (the numbers are
  those of the version hal-01346507v1).
* [Y. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Section
  2.2.1.

## Tags

FISTA, V-FISTA, accelerated proximal gradient method, strong convexity, linear convergence
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

section Growth

/-! ### Quadratic growth at a minimizer -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → ℝ} {g : H → EReal}
  {μ m : ℝ}

/-- `0`-strong convexity is convexity. -/
private theorem strongConvexFun_zero_of_convexFun (hg : ConvexFun g) : StrongConvexFun 0 g :=
  fun x y s t hx hy a b ha hb hab ↦ by simpa using hg.apply_smul_add_smul_le hx hy ha hb hab

/-- The sum of a real valued `μ`-strongly convex function and an `m`-strongly convex function with
values in `EReal` is `(μ + m)`-strongly convex. -/
theorem StrongConvexFun.coe_add (hf : StrongConvexOn univ μ f) (hg : StrongConvexFun m g) :
    StrongConvexFun (μ + m) fun w ↦ (f w : EReal) + g w := by
  have key : ∀ {w : H} {c : ℝ}, (f w : EReal) + g w ≤ c ↔ g w ≤ ((c - f w : ℝ) : EReal) := by
    intro w c
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _)), add_comm]
  intro x y s t hx hy a b ha hb hab
  refine key.2 ((hg (key.1 hx) (key.1 hy) ha hb hab).trans (EReal.coe_le_coe_iff.2 ?_))
  have h := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h
  linarith

/-- **Quadratic growth at a minimizer**, a special case of [Beck, Theorem 5.25 (b)][Beck]: if `f` is
`μ`-strongly convex and `g` is `m`-strongly convex, and `x⋆` minimizes `F = f + g`, then
`F x⋆ + (μ + m) / 2 ‖z - x⋆‖² ≤ F z` for `z` in the domain of `g`. -/
theorem add_norm_sq_le_of_isMinOn_of_strongConvexFun (hf : StrongConvexOn univ μ f)
    (hg : StrongConvexFun m g) {xs z : H} (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    {s r : ℝ} (hs : g xs = s) (hr : g z = r) :
    f xs + s + (μ + m) / 2 * ‖z - xs‖ ^ 2 ≤ f z + r := by
  have h := (StrongConvexFun.coe_add hf hg).add_inner_add_le (x := xs) (u := 0)
    (hasSubgradientAt_zero_iff.2 ⟨by
      rw [mem_effectiveDomain, hs, ← EReal.coe_add]
      exact EReal.coe_lt_top _, by
      rw [hs, ← EReal.coe_add]
      exact EReal.bot_lt_coe _, hxs⟩) z
  rwa [hs, hr, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    inner_zero_right, zero_add] at h

/-- `ConvexAnalysis.add_norm_sq_le_of_isMinOn_of_strongConvexFun` for convex `g`:
`F x⋆ + μ / 2 ‖z - x⋆‖² ≤ F z`. -/
theorem add_norm_sq_le_of_isMinOn (hf : StrongConvexOn univ μ f) (hg : ConvexFun g) {xs z : H}
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) {s r : ℝ} (hs : g xs = s)
    (hr : g z = r) : f xs + s + μ / 2 * ‖z - xs‖ ^ 2 ≤ f z + r := by
  simpa using add_norm_sq_le_of_isMinOn_of_strongConvexFun hf
    (strongConvexFun_zero_of_convexFun hg) hxs hs hr

end Growth

section Rate

/-! ### The rate -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H} {g : H → EReal} {x y : ℕ → H} {γ μ m L : ℝ}

/-- The inequality of the proximal gradient step for an `m`-strongly convex `g`: with the point `p`
of the step from `y` and every `w` in the domain of `g`,
`F p + (1 / γ + m) / 2 ‖p - w‖² ≤ f y + ⟪f' y, w - y⟫ + g w + ‖y - w‖² / (2 γ)`. -/
private theorem proxGradStep_add_le (hg : ConvexFun g) (hgm : StrongConvexFun m g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) {y p w : H}
    (hp : p = proxGradStep f' g γ y)
    (hdesc : f p ≤ f y + ⟪f' y, p - y⟫_ℝ + ‖p - y‖ ^ 2 / (2 * γ)) {r' t : ℝ} (hr' : g p = r')
    (ht : g w = t) :
    f p + r' + (γ⁻¹ + m) / 2 * ‖p - w‖ ^ 2 ≤
      f y + ⟪f' y, w - y⟫_ℝ + t + γ⁻¹ / 2 * ‖y - w‖ ^ 2 := by
  have h1 := hgm.add_inner_add_le ((hg.prox_const_mul_eq_iff hglsc hgp hγ).1 hp.symm) w
  rw [hr', ht, ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_smul_right] at h1
  have e1 : ⟪w - p, y - γ • f' y - p⟫_ℝ =
      (‖p - w‖ ^ 2 + ‖p - y‖ ^ 2 - ‖y - w‖ ^ 2) / 2 - γ * ⟪f' y, w - p⟫_ℝ := by
    have e2 : y - w = (p - w) - (p - y) := by abel
    rw [show y - γ • f' y - p = -(p - y) - γ • f' y by abel, inner_sub_right, inner_neg_right,
      real_inner_smul_right, e2, norm_sub_sq_real (p - w), ← neg_sub p w, inner_neg_left,
      inner_neg_left, inner_neg_right, real_inner_comm (p - w) (f' y)]
    ring
  have e3 : ⟪f' y, w - p⟫_ℝ = ⟪f' y, w - y⟫_ℝ - ⟪f' y, p - y⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  have e4 : γ⁻¹ * ((‖p - w‖ ^ 2 + ‖p - y‖ ^ 2 - ‖y - w‖ ^ 2) / 2 - γ * ⟪f' y, w - p⟫_ℝ) =
      γ⁻¹ / 2 * (‖p - w‖ ^ 2 + ‖p - y‖ ^ 2 - ‖y - w‖ ^ 2) - ⟪f' y, w - p⟫_ℝ := by
    field_simp
  rw [e1, e4, e3, norm_sub_rev w p] at h1
  have e5 : ‖p - y‖ ^ 2 / (2 * γ) = γ⁻¹ / 2 * ‖p - y‖ ^ 2 := by
    field_simp
  rw [e5] at hdesc
  linarith

/-- One step of V-FISTA: with `a² (1 + γ m) = γ (μ + m)`, `(1 + a) y = x + a v` and
`a v⁺ = x⁺ - (1 - a) x`, the energy `F x - F z + (μ + m) / 2 ‖v - z‖²` contracts by `1 - a`. -/
private theorem vfista_step (hf : StrongConvexOn univ μ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hg : ConvexFun g) (hgm : StrongConvexFun m g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hγ : 0 < γ) (hμm : 0 ≤ μ + m)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (ha : a ^ 2 * (1 + γ * m) = γ * (μ + m))
    {x y v v' p z : H} (hp : p = proxGradStep f' g γ y)
    (hdesc : f p ≤ f y + ⟪f' y, p - y⟫_ℝ + ‖p - y‖ ^ 2 / (2 * γ))
    (hy : (1 + a) • y = x + a • v) (hv' : a • v' = p - (1 - a) • x) {r r' s : ℝ}
    (hr : g x = r) (hr' : g p = r') (hs : g z = s) :
    f p + r' - (f z + s) + (μ + m) / 2 * ‖v' - z‖ ^ 2 ≤
      (1 - a) * (f x + r - (f z + s) + (μ + m) / 2 * ‖v - z‖ ^ 2) := by
  have h1a : 0 ≤ 1 - a := sub_nonneg.2 ha1
  set w := (1 - a) • x + a • z with hw
  have hgw := hgm hr.le hs.le h1a ha0.le (sub_add_cancel 1 a)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, g w = t :=
    ⟨_, (EReal.coe_toReal (hgw.trans_lt (EReal.coe_lt_top _)).ne (hgp.ne_bot w)).symm⟩
  rw [← hw, ht, EReal.coe_le_coe_iff] at hgw
  -- the proximal gradient step from `y`, compared with `w`
  have h := proxGradStep_add_le hg hgm hglsc hgp hγ hp hdesc hr' ht
  have hx := le_of_strongConvexOn hf hf' y x
  have hz := le_of_strongConvexOn hf hf' y z
  have e0 : ⟪f' y, w - y⟫_ℝ = (1 - a) * ⟪f' y, x - y⟫_ℝ + a * ⟪f' y, z - y⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    congr 1
    rw [hw]
    module
  have hγa : a ^ 2 * γ⁻¹ = μ + m - a ^ 2 * m := by
    field_simp
    linarith
  -- all squares in terms of `Y = y - z` and `V = v - z`
  set Y := y - z with hY
  set V := v - z with hV
  have e1 : ‖p - w‖ ^ 2 = a ^ 2 * ‖v' - z‖ ^ 2 := by
    have : p - w = a • (v' - z) := by
      rw [smul_sub, hv', hw]
      module
    rw [this, norm_smul, mul_pow, Real.norm_of_nonneg ha0.le]
  have hxz : x - z = (1 + a) • Y - a • V := by
    rw [hY, hV]
    linear_combination (norm := module) (-1 : ℝ) • hy
  have e2 : ‖y - w‖ ^ 2 = a ^ 2 * ‖a • Y + (1 - a) • V‖ ^ 2 := by
    have : y - w = a • (a • Y + (1 - a) • V) := by
      have : y - w = Y - (1 - a) • (x - z) := by
        rw [hw, hY]
        module
      rw [this, hxz]
      module
    rw [this, norm_smul, mul_pow, Real.norm_of_nonneg ha0.le]
  have e3 : ‖x - y‖ ^ 2 = a ^ 2 * ‖Y - V‖ ^ 2 := by
    have : x - y = a • (Y - V) := by
      rw [show x - y = (x - z) - Y by rw [hY]; abel, hxz]
      module
    rw [this, norm_smul, mul_pow, Real.norm_of_nonneg ha0.le]
  have e4 : ‖z - y‖ ^ 2 = ‖Y‖ ^ 2 := by rw [hY, norm_sub_rev]
  have e5 : ‖a • Y + (1 - a) • V‖ ^ 2 =
      a ^ 2 * ‖Y‖ ^ 2 + 2 * (a * (1 - a)) * ⟪Y, V⟫_ℝ + (1 - a) ^ 2 * ‖V‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have e6 : ‖(1 + a) • Y - a • V‖ ^ 2 =
      (1 + a) ^ 2 * ‖Y‖ ^ 2 - 2 * ((1 + a) * a) * ⟪Y, V⟫_ℝ + a ^ 2 * ‖V‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have e7 := norm_sub_sq_real Y V
  have h5 := mul_le_mul_of_nonneg_left hx h1a
  have h6 := mul_le_mul_of_nonneg_left hz ha0.le
  -- the terms `γ⁻¹ a²` are `μ + m - a² m`
  have e8 : (γ⁻¹ + m) / 2 * (a ^ 2 * ‖v' - z‖ ^ 2) = (μ + m) / 2 * ‖v' - z‖ ^ 2 := by
    linear_combination (‖v' - z‖ ^ 2 / 2) * hγa
  have e9 : γ⁻¹ / 2 * (a ^ 2 * ‖a • Y + (1 - a) • V‖ ^ 2) =
      (μ + m - a ^ 2 * m) / 2 * ‖a • Y + (1 - a) • V‖ ^ 2 := by
    linear_combination (‖a • Y + (1 - a) • V‖ ^ 2 / 2) * hγa
  beta_reduce at hgw
  rw [hxz, e6] at hgw
  rw [e3] at h5
  rw [e4] at h6
  rw [e1, e2, e8, e9, e5, e0] at h
  have h7 : 0 ≤ a * (1 - a) * (1 + a) * ((μ + m) / 2) * ‖Y - V‖ ^ 2 := by positivity
  rw [e7] at h5 h7
  linarith

/-- **The rate of V-FISTA for strongly convex `f` and `g` with a step that satisfies the sufficient
decrease condition**: let `f` be `μ`-strongly convex and differentiable, `g` proper, lower
semicontinuous and `m`-strongly convex, `m ≥ 0`, `μ + m > 0`, `γ > 0`, `γ μ ≤ 1`, and
`q = γ (μ + m) / (1 + γ m)`. Let `y 0 = x 0` with `x 0` in the domain of `g`,
`x (k + 1) = prox_{γ g} (y k - γ f' (y k))` and `y (k + 1) = x (k + 1) + β (x (k + 1) - x k)` with
`β = (1 - √q) / (1 + √q)`. If
`f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫ + ‖x (k + 1) - y k‖² / (2 γ)` for all `k`,
then `F (x k) - F z ≤ (1 - √q)ᵏ (F (x 0) - F z + (μ + m) / 2 ‖x 0 - z‖²)` for every `z` in the
domain of `g`. For an `L`-Lipschitz gradient and `γ ≤ 1 / L` this is
[ChambollePock2016, Remark B.2][ChambollePock2016]. The gradient of `f` need not be Lipschitz here,
and `μ` may be negative. -/
theorem vfista_sub_le_of_descent_of_strongConvexFun (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : StrongConvexFun m g) (hm : 0 ≤ m)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hμm : 0 < μ + m)
    (hγμ : γ * μ ≤ 1) (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (y k))
    (hdesc : ∀ k, f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫_ℝ +
      ‖x (k + 1) - y k‖ ^ 2 / (2 * γ))
    (hy : ∀ k, y (k + 1) = x (k + 1) +
      ((1 - √(γ * (μ + m) / (1 + γ * m))) / (1 + √(γ * (μ + m) / (1 + γ * m)))) •
        (x (k + 1) - x k)) {r₀ : ℝ} (hr₀ : g (x 0) = r₀) {z : H} {s : ℝ} (hs : g z = s) (k : ℕ) :
    ∃ r : ℝ, g (x k) = r ∧
      f (x k) + r - (f z + s) ≤ (1 - √(γ * (μ + m) / (1 + γ * m))) ^ k *
        (f (x 0) + r₀ - (f z + s) + (μ + m) / 2 * ‖x 0 - z‖ ^ 2) := by
  have h1 : 0 < 1 + γ * m := by positivity
  have hq : 0 < γ * (μ + m) / (1 + γ * m) := by positivity
  set a := √(γ * (μ + m) / (1 + γ * m)) with haf
  have ha0 : 0 < a := Real.sqrt_pos.2 hq
  have ha1 : a ≤ 1 := Real.sqrt_le_one.2 ((div_le_one h1).2 (by linarith))
  have ha : a ^ 2 * (1 + γ * m) = γ * (μ + m) := by
    rw [haf, Real.sq_sqrt hq.le, div_mul_cancel₀ _ h1.ne']
  suffices ∃ (r : ℝ) (v : H), g (x k) = r ∧ (1 + a) • y k = x k + a • v ∧
      f (x k) + r - (f z + s) + (μ + m) / 2 * ‖v - z‖ ^ 2 ≤
        (1 - a) ^ k * (f (x 0) + r₀ - (f z + s) + (μ + m) / 2 * ‖x 0 - z‖ ^ 2) by
    obtain ⟨r, v, hr, -, h⟩ := this
    exact ⟨r, hr, by linarith [show 0 ≤ (μ + m) / 2 * ‖v - z‖ ^ 2 by positivity]⟩
  have hgc := hg.convexFun hm
  induction k with
  | zero => exact ⟨r₀, x 0, hr₀, by rw [hy0]; module, by simp⟩
  | succ k ih =>
    obtain ⟨r, v, hr, hyv, h⟩ := ih
    obtain ⟨r', hr'⟩ := exists_coe_proxGradStep hgc hglsc hgp hγ f' (y k)
    rw [← hx k] at hr'
    have hv' : a • (a⁻¹ • (x (k + 1) - (1 - a) • x k)) = x (k + 1) - (1 - a) • x k :=
      smul_inv_smul₀ ha0.ne' _
    refine ⟨r', a⁻¹ • (x (k + 1) - (1 - a) • x k), hr', ?_, ?_⟩
    · have hc : (1 + a) * ((1 - a) / (1 + a)) = 1 - a := mul_div_cancel₀ _ (by positivity)
      rw [hv', hy k]
      linear_combination (norm := module) hc • (x (k + 1) - x k)
    · refine (vfista_step hf hf' hgc hg hglsc hgp hγ hμm.le ha0 ha1 ha (hx k) (hdesc k) hyv hv' hr
        hr' hs).trans ?_
      rw [pow_succ' (1 - a) k, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (sub_nonneg.2 ha1)

/-- **The rate of V-FISTA for strongly convex `f` and `g`**
[ChambollePock2016, Remark B.2][ChambollePock2016]: let `f` be `μ`-strongly convex with an
`L`-Lipschitz gradient, `g` proper, lower semicontinuous and `m`-strongly convex, `m ≥ 0`,
`μ + m > 0`, `μ ≤ L`, `L > 0`, and let `x 0` lie in the domain of `g`. With the step `1 / L` and the
momentum `β = (1 - √q) / (1 + √q)`, `q = (μ + m) / (L + m)`,
`F (x k) - F z ≤ (1 - √q)ᵏ (F (x 0) - F z + (μ + m) / 2 ‖x 0 - z‖²)` for every `z` in the domain of
`g`. -/
theorem vfista_sub_le_of_strongConvexFun (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : StrongConvexFun m g) (hm : 0 ≤ m) (hglsc : LowerSemicontinuous g) (hgp : IsProper g)
    (hL0 : 0 < L) (hμm : 0 < μ + m) (hμL : μ ≤ L) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) +
      ((1 - √((μ + m) / (L + m))) / (1 + √((μ + m) / (L + m)))) • (x (k + 1) - x k))
    {r₀ : ℝ} (hr₀ : g (x 0) = r₀) {z : H} {s : ℝ} (hs : g z = s) (k : ℕ) :
    ∃ r : ℝ, g (x k) = r ∧
      f (x k) + r - (f z + s) ≤ (1 - √((μ + m) / (L + m))) ^ k *
        (f (x 0) + r₀ - (f z + s) + (μ + m) / 2 * ‖x 0 - z‖ ^ 2) := by
  have e : (μ + m) / (L + m) = L⁻¹ * (μ + m) / (1 + L⁻¹ * m) := by field_simp
  rw [e] at hy ⊢
  exact vfista_sub_le_of_descent_of_strongConvexFun hf hf' hg hm hglsc hgp (inv_pos.2 hL0) hμm
    ((inv_mul_le_one₀ hL0).2 hμL) hy0 hx (fun k ↦ descent_lemma_of_mul_le_one hf' hL
      (inv_pos.2 hL0) (inv_mul_cancel₀ hL0.ne').le _ _) hy hr₀ hs k

/-- **The rate of V-FISTA with a step that satisfies the sufficient decrease condition**: let `f` be
`μ`-strongly convex and differentiable, `g` proper, lower semicontinuous and convex, `γ, μ > 0`,
`γ μ ≤ 1`, `y 0 = x 0` with `x 0` in the domain of `g`, `x (k + 1) = prox_{γ g} (y k - γ f' (y k))`
and `y (k + 1) = x (k + 1) + β (x (k + 1) - x k)` with `β = (1 - √(γ μ)) / (1 + √(γ μ))`. If
`f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫ + ‖x (k + 1) - y k‖² / (2 γ)` for all `k`,
then
`F (x k) - F z ≤ (1 - √(γ μ))ᵏ (F (x 0) - F z + μ / 2 ‖x 0 - z‖²)` for every `z` in the domain of
`g`. The gradient of `f` need not be Lipschitz. -/
theorem vfista_sub_le_of_descent (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hγ : 0 < γ) (hμ : 0 < μ) (hγμ : γ * μ ≤ 1) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (y k))
    (hdesc : ∀ k, f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫_ℝ +
      ‖x (k + 1) - y k‖ ^ 2 / (2 * γ))
    (hy : ∀ k, y (k + 1) = x (k + 1) +
      ((1 - √(γ * μ)) / (1 + √(γ * μ))) • (x (k + 1) - x k)) {r₀ : ℝ} (hr₀ : g (x 0) = r₀)
    {z : H} {s : ℝ} (hs : g z = s) (k : ℕ) :
    ∃ r : ℝ, g (x k) = r ∧
      f (x k) + r - (f z + s) ≤
        (1 - √(γ * μ)) ^ k * (f (x 0) + r₀ - (f z + s) + μ / 2 * ‖x 0 - z‖ ^ 2) := by
  have h := vfista_sub_le_of_descent_of_strongConvexFun (m := 0) hf hf'
    (strongConvexFun_zero_of_convexFun hg) le_rfl hglsc hgp hγ (by simpa using hμ) hγμ hy0 hx hdesc
    (by simpa using hy) hr₀ hs k
  simpa using h

/-- **The rate of V-FISTA** [Beck, Theorem 10.42][Beck]: let `f` be `μ`-strongly convex with an
`L`-Lipschitz gradient `f'`, `0 < μ ≤ L`, and `g` proper, lower semicontinuous and convex. For
`y 0 = x 0` with `x 0` in the domain of `g`, `x (k + 1) = prox_{g / L} (y k - f' (y k) / L)` and
`y (k + 1) = x (k + 1) + β (x (k + 1) - x k)` with `β = (1 - √(μ / L)) / (1 + √(μ / L))`,
`F (x k) - F z ≤ (1 - √(μ / L))ᵏ (F (x 0) - F z + μ / 2 ‖x 0 - z‖²)` for every `z` in the domain of
`g`. In the source `z` is a minimizer, `β` is written with the condition number `κ = L / μ`. -/
theorem vfista_sub_le (hf : StrongConvexOn univ μ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hμ : 0 < μ) (hμL : μ ≤ L) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) +
      ((1 - √(μ / L)) / (1 + √(μ / L))) • (x (k + 1) - x k)) {r₀ : ℝ} (hr₀ : g (x 0) = r₀)
    {z : H} {s : ℝ} (hs : g z = s) (k : ℕ) :
    ∃ r : ℝ, g (x k) = r ∧
      f (x k) + r - (f z + s) ≤
        (1 - √(μ / L)) ^ k * (f (x 0) + r₀ - (f z + s) + μ / 2 * ‖x 0 - z‖ ^ 2) := by
  have hL0 : 0 < L := hμ.trans_le hμL
  have e : μ / L = L⁻¹ * μ := by rw [div_eq_inv_mul]
  rw [e] at hy ⊢
  exact vfista_sub_le_of_descent hf hf' hg hglsc hgp (inv_pos.2 hL0) hμ
    ((inv_mul_le_one₀ hL0).2 hμL) hy0 hx (fun k ↦ descent_lemma_of_mul_le_one hf' hL
      (inv_pos.2 hL0) (inv_mul_cancel₀ hL0.ne').le _ _) hy hr₀ hs k

/-- **The iterates of V-FISTA converge linearly** to the minimizer `x⋆` of `F = f + g`, for a step
that satisfies the sufficient decrease condition: under the hypotheses of
`ConvexAnalysis.vfista_sub_le_of_descent`, in particular `x 0` in the domain of `g`,
`‖x k - x⋆‖² ≤ (1 - √(γ μ))ᵏ (2 / μ (F (x 0) - F x⋆) + ‖x 0 - x⋆‖²)`. -/
theorem vfista_norm_sq_le_of_descent (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hγ : 0 < γ) (hμ : 0 < μ) (hγμ : γ * μ ≤ 1) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (y k))
    (hdesc : ∀ k, f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫_ℝ +
      ‖x (k + 1) - y k‖ ^ 2 / (2 * γ))
    (hy : ∀ k, y (k + 1) = x (k + 1) +
      ((1 - √(γ * μ)) / (1 + √(γ * μ))) • (x (k + 1) - x k)) {r₀ : ℝ} (hr₀ : g (x 0) = r₀)
    {xs : H} {s : ℝ} (hs : g xs = s) (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (k : ℕ) :
    ‖x k - xs‖ ^ 2 ≤
      (1 - √(γ * μ)) ^ k * (2 / μ * (f (x 0) + r₀ - (f xs + s)) + ‖x 0 - xs‖ ^ 2) := by
  obtain ⟨r, hr, h⟩ := vfista_sub_le_of_descent hf hf' hg hglsc hgp hγ hμ hγμ hy0 hx hdesc hy
    hr₀ hs k
  have h1 := add_norm_sq_le_of_isMinOn hf hg hxs hs hr
  have h2 : μ / 2 * ‖x k - xs‖ ^ 2 ≤
      (1 - √(γ * μ)) ^ k * (f (x 0) + r₀ - (f xs + s) + μ / 2 * ‖x 0 - xs‖ ^ 2) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / μ)
  calc ‖x k - xs‖ ^ 2 = 2 / μ * (μ / 2 * ‖x k - xs‖ ^ 2) := by field_simp
    _ ≤ _ := h3
    _ = _ := by field_simp

/-- **The iterates of V-FISTA converge linearly** to the minimizer `x⋆` of `F = f + g`: under the
hypotheses of `ConvexAnalysis.vfista_sub_le`, in particular `x 0` in the domain of `g`,
`‖x k - x⋆‖² ≤ (1 - √(μ / L))ᵏ (2 / μ (F (x 0) - F x⋆) + ‖x 0 - x⋆‖²)`. -/
theorem vfista_norm_sq_le (hf : StrongConvexOn univ μ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hμ : 0 < μ) (hμL : μ ≤ L) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) +
      ((1 - √(μ / L)) / (1 + √(μ / L))) • (x (k + 1) - x k)) {r₀ : ℝ} (hr₀ : g (x 0) = r₀)
    {xs : H} {s : ℝ} (hs : g xs = s) (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (k : ℕ) :
    ‖x k - xs‖ ^ 2 ≤
      (1 - √(μ / L)) ^ k * (2 / μ * (f (x 0) + r₀ - (f xs + s)) + ‖x 0 - xs‖ ^ 2) := by
  have hL0 : 0 < L := hμ.trans_le hμL
  have e : μ / L = L⁻¹ * μ := by rw [div_eq_inv_mul]
  rw [e] at hy ⊢
  exact vfista_norm_sq_le_of_descent hf hf' hg hglsc hgp (inv_pos.2 hL0) hμ
    ((inv_mul_le_one₀ hL0).2 hμL) hy0 hx (fun k ↦ descent_lemma_of_mul_le_one hf' hL
      (inv_pos.2 hL0) (inv_mul_cancel₀ hL0.ne').le _ _) hy hr₀ hs hxs k

end Rate

end ConvexAnalysis
