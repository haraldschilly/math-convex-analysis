/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Cocoercive
public import Mathlib.Analysis.Convex.Mul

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
  of `g`.
* `ConvexAnalysis.vfista_sub_le_of_descent`: the same with a step `γ`, `γ μ ≤ 1`, that satisfies the
  sufficient decrease condition at the points `y k`; the factor is `1 - √(γ μ)`.
* `ConvexAnalysis.add_norm_sq_le_of_isMinOn`: quadratic growth of `F` at a minimizer,
  `F x⋆ + μ / 2 ‖z - x⋆‖² ≤ F z`, and `ConvexAnalysis.vfista_norm_sq_le`: the iterates of V-FISTA
  converge linearly to the minimizer.

## Implementation notes

**The proof** follows the energy `E k = F (x k) - F z + μ / 2 ‖v k - z‖²` with `v 0 = x 0` and
`v (k + 1) = x k + (x (k + 1) - x k) / a`, `a = √(γ μ)`. The momentum is chosen so that
`(1 + a) y k = x k + a v k`, and the inequality of the proximal gradient step
(`ConvexAnalysis.proxGradStep_le_linearization_of_descent`), compared with the point
`(1 - a) x k + a z`, gives `E (k + 1) ≤ (1 - a) E k`. Neither a minimizer nor the sign of `E k` is
used, so `z` is any point of the domain of `g`; the source takes a minimizer.

**The case `g = 0`** is Nesterov's constant step scheme III. There the bound is
`ConvexAnalysis.constantStep_sub_le` of `EstimateSequences.lean`, with the same constants, proved
from estimating sequences.

**Related work.** ReasBook proves Beck's theorem for minimizers in finite-dimensional spaces, optlib
has Nesterov's methods for convex functions without a linear rate; nothing was adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], MOS-SIAM Series on Optimization, SIAM,
  2017, Section 10.7.7.
* [Y. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Section
  2.2.1.

## Tags

FISTA, V-FISTA, accelerated proximal gradient method, strong convexity, linear convergence
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H} {g : H → EReal} {x y : ℕ → H} {γ μ L : ℝ}

/-- One step of V-FISTA: with `a² = γ μ`, `(1 + a) y = x + a v` and `a v⁺ = x⁺ - (1 - a) x`, the
energy `F x - F z + μ / 2 ‖v - z‖²` contracts by `1 - a`. -/
private theorem vfista_step (hf : StrongConvexOn univ μ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (ha : a ^ 2 = γ * μ) {x y v v' p z : H}
    (hp : p = proxGradStep f' g γ y)
    (hdesc : f p ≤ f y + ⟪f' y, p - y⟫_ℝ + ‖p - y‖ ^ 2 / (2 * γ))
    (hy : (1 + a) • y = x + a • v) (hv' : a • v' = p - (1 - a) • x) {r r' s : ℝ}
    (hr : g x = r) (hr' : g p = r') (hs : g z = s) :
    f p + r' - (f z + s) + μ / 2 * ‖v' - z‖ ^ 2 ≤
      (1 - a) * (f x + r - (f z + s) + μ / 2 * ‖v - z‖ ^ 2) := by
  have h1a : 0 ≤ 1 - a := sub_nonneg.2 ha1
  have hμ : 0 < μ := pos_of_mul_pos_right (ha ▸ sq_pos_of_pos ha0) hγ.le
  set w := (1 - a) • x + a • z with hw
  have hgw := hg.apply_smul_add_smul_le hr.le hs.le h1a ha0.le (sub_add_cancel 1 a)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, g w = t :=
    ⟨_, (EReal.coe_toReal (hgw.trans_lt (EReal.coe_lt_top _)).ne (hgp.ne_bot w)).symm⟩
  rw [← hw, ht, EReal.coe_le_coe_iff] at hgw
  -- the proximal gradient step from `y`, compared with `w`
  subst hp
  obtain ⟨r'', hr'', h⟩ := proxGradStep_le_linearization_of_descent hg hglsc hgp hγ y hdesc ht
  rw [EReal.coe_injective (hr''.symm.trans hr')] at h
  set p := proxGradStep f' g γ y
  have hx := le_of_strongConvexOn hf hf' y x
  have hz := le_of_strongConvexOn hf hf' y z
  have e0 : ⟪f' y, w - y⟫_ℝ = (1 - a) * ⟪f' y, x - y⟫_ℝ + a * ⟪f' y, z - y⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    congr 1
    rw [hw]
    module
  -- the two squares
  have e1 : ‖p - w‖ ^ 2 / (2 * γ) = μ / 2 * ‖v' - z‖ ^ 2 := by
    have : p - w = a • (v' - z) := by
      rw [smul_sub, hv', hw]
      module
    rw [this, norm_smul, mul_pow, Real.norm_of_nonneg ha0.le, ha]
    field_simp
  have e2 : ‖y - w‖ ^ 2 / (2 * γ) = μ / 2 * ‖(1 - a) • (v - z) + a • (y - z)‖ ^ 2 := by
    have : y - w = a • ((1 - a) • (v - z) + a • (y - z)) := by
      rw [hw]
      linear_combination (norm := module) (1 - a) • hy
    rw [this, norm_smul, mul_pow, Real.norm_of_nonneg ha0.le, ha]
    field_simp
  have h3 : ‖(1 - a) • (v - z) + a • (y - z)‖ ^ 2 ≤ (1 - a) * ‖v - z‖ ^ 2 + a * ‖z - y‖ ^ 2 := by
    rw [norm_sub_rev z y]
    have h := ConvexOn.pow (convexOn_univ_norm (E := H)) (fun x _ ↦ norm_nonneg x) 2
    simpa using h.2 (mem_univ (v - z)) (mem_univ (y - z)) h1a ha0.le (sub_add_cancel 1 a)
  have h4 := mul_le_mul_of_nonneg_left h3 (half_pos hμ).le
  have h5 := mul_le_mul_of_nonneg_left hx h1a
  have h6 := mul_le_mul_of_nonneg_left hz ha0.le
  have h7 : 0 ≤ (1 - a) * (μ / 2 * ‖x - y‖ ^ 2) := by positivity
  rw [sub_div, e1, e2, e0] at h
  linarith

/-- **The rate of V-FISTA with a step that satisfies the sufficient decrease condition**: let `f` be
`μ`-strongly convex and differentiable, `g` proper, lower semicontinuous and convex, `γ, μ > 0`,
`γ μ ≤ 1`, `y 0 = x 0`, `x (k + 1) = prox_{γ g} (y k - γ f' (y k))` and
`y (k + 1) = x (k + 1) + β (x (k + 1) - x k)` with `β = (1 - √(γ μ)) / (1 + √(γ μ))`. If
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
  set a := √(γ * μ) with haf
  have ha0 : 0 < a := Real.sqrt_pos.2 (mul_pos hγ hμ)
  have ha1 : a ≤ 1 := Real.sqrt_le_one.2 hγμ
  have ha : a ^ 2 = γ * μ := Real.sq_sqrt (mul_pos hγ hμ).le
  suffices ∃ (r : ℝ) (v : H), g (x k) = r ∧ (1 + a) • y k = x k + a • v ∧
      f (x k) + r - (f z + s) + μ / 2 * ‖v - z‖ ^ 2 ≤
        (1 - a) ^ k * (f (x 0) + r₀ - (f z + s) + μ / 2 * ‖x 0 - z‖ ^ 2) by
    obtain ⟨r, v, hr, -, h⟩ := this
    exact ⟨r, hr, by linarith [show 0 ≤ μ / 2 * ‖v - z‖ ^ 2 by positivity]⟩
  induction k with
  | zero => exact ⟨r₀, x 0, hr₀, by rw [hy0]; module, by simp⟩
  | succ k ih =>
    obtain ⟨r, v, hr, hyv, h⟩ := ih
    obtain ⟨r', hr'⟩ := exists_coe_proxGradStep hg hglsc hgp hγ f' (y k)
    rw [← hx k] at hr'
    have hv' : a • (a⁻¹ • (x (k + 1) - (1 - a) • x k)) = x (k + 1) - (1 - a) • x k :=
      smul_inv_smul₀ ha0.ne' _
    refine ⟨r', a⁻¹ • (x (k + 1) - (1 - a) • x k), hr', ?_, ?_⟩
    · have hc : (1 + a) * ((1 - a) / (1 + a)) = 1 - a := mul_div_cancel₀ _ (by positivity)
      rw [hv', hy k]
      linear_combination (norm := module) hc • (x (k + 1) - x k)
    · refine (vfista_step hf hf' hg hglsc hgp hγ ha0 ha1 ha (hx k) (hdesc k) hyv hv' hr hr'
        hs).trans ?_
      rw [pow_succ' (1 - a) k, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (sub_nonneg.2 ha1)

/-- **The rate of V-FISTA** [Beck, Theorem 10.42][Beck]: let `f` be `μ`-strongly convex with an
`L`-Lipschitz gradient `f'`, `0 < μ ≤ L`, and `g` proper, lower semicontinuous and convex. For
`y 0 = x 0`, `x (k + 1) = prox_{g / L} (y k - f' (y k) / L)` and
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

/-- **Quadratic growth at a minimizer**: if `f` is `μ`-strongly convex with gradient `f'`, `μ ≥ 0`,
`g` is proper and convex, and `x⋆` minimizes `F = f + g`, then `F x⋆ + μ / 2 ‖z - x⋆‖² ≤ F z` for
`z` in the domain of `g`, a special case of [Beck, Theorem 5.25 (b)][Beck]. -/
theorem add_norm_sq_le_of_isMinOn (hf : StrongConvexOn univ μ f) (hμ : 0 ≤ μ)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hgp : IsProper g) {xs z : H}
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) {s r : ℝ} (hs : g xs = s)
    (hr : g z = r) : f xs + s + μ / 2 * ‖z - xs‖ ^ 2 ≤ f z + r := by
  have hfc : ConvexOn ℝ univ f := strongConvexOn_zero.1 (hf.mono hμ)
  have h := (hasSubgradientAt_iff_of_eq_coe hs).1
    ((hasSubgradientAt_neg_iff_isMinOn hfc (hf' xs) hg hgp).2 hxs) z
  rw [hr, EReal.coe_le_coe_iff, inner_neg_right, real_inner_comm] at h
  linarith [le_of_strongConvexOn hf hf' xs z]

/-- **The iterates of V-FISTA converge linearly** to the minimizer `x⋆` of `F = f + g`: under the
hypotheses of `ConvexAnalysis.vfista_sub_le`,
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
  obtain ⟨r, hr, h⟩ := vfista_sub_le hf hf' hL hg hglsc hgp hμ hμL hy0 hx hy hr₀ hs k
  have h1 := add_norm_sq_le_of_isMinOn hf hμ.le hf' hg hgp hxs hs hr
  have h2 : μ / 2 * ‖x k - xs‖ ^ 2 ≤
      (1 - √(μ / L)) ^ k * (f (x 0) + r₀ - (f xs + s) + μ / 2 * ‖x 0 - xs‖ ^ 2) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / μ)
  calc ‖x k - xs‖ ^ 2 = 2 / μ * (μ / 2 * ‖x k - xs‖ ^ 2) := by field_simp
    _ ≤ _ := h3
    _ = _ := by field_simp

end ConvexAnalysis
