/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Cocoercive
public import ConvexAnalysis.Fejer

/-!
# Convergence of the iterates of first-order methods

The rates in `Algorithms.lean` and `Cocoercive.lean` bound function values. Here the iterates
themselves converge: weakly to a minimizer in a Hilbert space, in norm in finite dimension. All
proofs go through one abstract result on the Picard iteration of a nonexpansive map, which combines
Fejér monotonicity, Opial's lemma and the demiclosedness principle (`Fejer.lean`).

## Main results

* `ConvexAnalysis.picard_exists_tendsto_toWeakSpace`: if `T` is nonexpansive with a fixed point and
  `x (k + 1) = T (x k)` is asymptotically regular, `x (k + 1) - x k → 0`, then `x` converges weakly
  to a fixed point of `T`; `ConvexAnalysis.picard_exists_tendsto` in a proper space, in norm.
* `ConvexAnalysis.proximalPoint_exists_tendsto_toWeakSpace`: the **proximal point method**
  `x (k + 1) = prox_{γ g} (x k)` for a proper lower semicontinuous convex `g` with a minimizer
  converges weakly to a minimizer of `g` (Martinet, Rockafellar).
* `ConvexAnalysis.forwardBackward_exists_tendsto_toWeakSpace`: the **proximal gradient method**
  with step `γ ∈ (0, 2 / L)` converges weakly to a minimizer of `f + g`; ISTA (step `1 / L`) is
  `ConvexAnalysis.ista_exists_tendsto_toWeakSpace`.
* `ConvexAnalysis.gradientDescent_exists_tendsto_toWeakSpace`: **gradient descent** with step
  `γ ∈ (0, 2 / L)` converges weakly to a minimizer of `f`.
* The same in finite dimension, with convergence in norm: the names without `toWeakSpace`.

Weak convergence `x ⇀ z` is written with Mathlib's weak topology, as
`Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z))`.

Not covered: the iterates of FISTA. They are not Fejér monotone, and their convergence for the
Beck–Teboulle momentum was proved only in 2025 (Jang–Ryu; Boţ–Fadili–Nguyen).

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 5 and 28.
* R. T. Rockafellar, *Monotone operators and the proximal point algorithm*, SIAM J. Control
  Optim. 14 (1976), 877–898.
-/

@[expose] public section

open Set Filter Topology Function
open scoped InnerProductSpace

namespace ConvexAnalysis

section Picard

variable {E : Type*} [NormedAddCommGroup E] {T : E → E} {x : ℕ → E}

/-- The Picard iteration `x (k + 1) = T (x k)` of a nonexpansive `T` is Fejér monotone with
respect to the fixed points of `T`. -/
theorem picard_fejerMonotone (hT : LipschitzWith 1 T) (hx : ∀ k, x (k + 1) = T (x k)) :
    FejerMonotone x (fixedPoints T) := by
  intro z hz k
  rw [hx k]
  simpa [hz.eq] using hT.norm_sub_le (x k) z

private theorem tendsto_sub_apply_comp (hx : ∀ k, x (k + 1) = T (x k))
    (hreg : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun k ↦ x (φ k) - T (x (φ k))) atTop (𝓝 0) := by
  have h := (hreg.comp hφ.tendsto_atTop).neg
  rw [neg_zero] at h
  exact h.congr fun k ↦ by simp [hx]

/-- **Picard iteration of a nonexpansive map** in a proper space, for example in finite dimension
[BC, Chapter 5]: if `T` is nonexpansive with a fixed point and `x (k + 1) - x k → 0`, then `x`
converges in norm to a fixed point of `T`. -/
theorem picard_exists_tendsto [ProperSpace E] (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) (hx : ∀ k, x (k + 1) = T (x k))
    (hreg : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0)) :
    ∃ z ∈ fixedPoints T, Tendsto x atTop (𝓝 z) := by
  refine (picard_fejerMonotone hT hx).exists_tendsto hfix fun z φ hφ hz ↦ ?_
  have h1 : Tendsto (fun k ↦ x (φ k) - T (x (φ k))) atTop (𝓝 (z - T z)) :=
    hz.sub ((hT.continuous.tendsto z).comp hz)
  exact (sub_eq_zero.1 (tendsto_nhds_unique h1 (tendsto_sub_apply_comp hx hreg hφ))).symm

end Picard

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Picard iteration of a nonexpansive map** [BC, Chapter 5]: if `T` is nonexpansive with a
fixed point and `x (k + 1) = T (x k)` is asymptotically regular, `x (k + 1) - x k → 0`, then `x`
converges weakly to a fixed point of `T`. -/
theorem picard_exists_tendsto_toWeakSpace [CompleteSpace H] {T : H → H} {x : ℕ → H}
    (hT : LipschitzWith 1 T) (hfix : (fixedPoints T).Nonempty) (hx : ∀ k, x (k + 1) = T (x k))
    (hreg : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0)) :
    ∃ z ∈ fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) :=
  (picard_fejerMonotone hT hx).exists_tendsto_toWeakSpace hfix fun _ _ hφ hz ↦
    LipschitzWith.isFixedPt_of_tendsto_toWeakSpace hT hz (tendsto_sub_apply_comp hx hreg hφ)

section ProximalPoint

variable {g : H → EReal} {γ : ℝ} {x : ℕ → H}

private theorem isMinOn_const_mul_iff {α : Type*} {φ : α → EReal} (hγ : 0 < γ) {z : α} :
    IsMinOn (fun w ↦ (γ : EReal) * φ w) univ z ↔ IsMinOn φ univ z := by
  simp only [isMinOn_univ_iff, coe_mul_le_coe_mul_iff hγ]

private theorem fixedPoints_prox_const_mul [CompleteSpace H] (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) {z : H} :
    z ∈ fixedPoints (prox fun w ↦ (γ : EReal) * g w) ↔ IsMinOn g univ z := by
  rw [mem_fixedPoints, IsFixedPt, (hg.const_mul hγ.le).prox_eq_self_iff
    (lowerSemicontinuous_const_mul hglsc hγ.le) (hgp.const_mul hγ), isMinOn_const_mul_iff hγ]

/-- **Convergence of the proximal point method** (Martinet, Rockafellar) [BC, Chapter 28]: for a
proper lower semicontinuous convex `g` with a minimizer and a step `γ > 0`, the iterates
`x (k + 1) = prox_{γ g} (x k)` converge weakly to a minimizer of `g`. -/
theorem proximalPoint_exists_tendsto_toWeakSpace [CompleteSpace H] (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = prox (fun w ↦ (γ : EReal) * g w) (x k)) {xs : H}
    (hxs : IsMinOn g univ xs) :
    ∃ z, IsMinOn g univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨z, hz, h⟩ := exists_tendsto_toWeakSpace_of_norm_sub_sq_le_inner
    ((hg.const_mul hγ.le).norm_prox_sub_prox_sq_le_inner
      (lowerSemicontinuous_const_mul hglsc hγ.le) (hgp.const_mul hγ))
    ⟨xs, (fixedPoints_prox_const_mul hg hglsc hgp hγ).2 hxs⟩ hx
  exact ⟨z, (fixedPoints_prox_const_mul hg hglsc hgp hγ).1 hz, h⟩

/-- **Convergence of the proximal point method** in finite dimension [BC, Chapter 28]: the iterates
`x (k + 1) = prox_{γ g} (x k)` converge in norm to a minimizer of `g`. -/
theorem proximalPoint_exists_tendsto [FiniteDimensional ℝ H] (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = prox (fun w ↦ (γ : EReal) * g w) (x k)) {xs : H}
    (hxs : IsMinOn g univ xs) : ∃ z, IsMinOn g univ z ∧ Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, hz, h⟩ := exists_tendsto_of_norm_sub_sq_le_inner
    ((hg.const_mul hγ.le).norm_prox_sub_prox_sq_le_inner
      (lowerSemicontinuous_const_mul hglsc hγ.le) (hgp.const_mul hγ))
    ⟨xs, (fixedPoints_prox_const_mul hg hglsc hgp hγ).2 hxs⟩ hx
  exact ⟨z, (fixedPoints_prox_const_mul hg hglsc hgp hγ).1 hz, h⟩

end ProximalPoint

section Smooth

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H} {L : ℝ} {g : H → EReal} {γ : ℝ}
  {x : ℕ → H}

/-- **Convergence of the proximal gradient method** (forward–backward splitting)
[BC, Chapter 28]: for convex `f` with an `L`-Lipschitz gradient `f'`, a proper lower
semicontinuous convex `g`, a step `γ ∈ (0, 2 / L)` and a minimizer of `f + g`, the iterates
`x (k + 1) = prox_{γ g} (x k - γ f' (x k))` converge weakly to a minimizer of `f + g`. -/
theorem forwardBackward_exists_tendsto_toWeakSpace (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ⁻¹ (x k)) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨z, hz, h⟩ := picard_exists_tendsto_toWeakSpace
    (lipschitzWith_proxGradStep_inv hf hf' hL0 hL hg hglsc hgp hγ hγL.le)
    ⟨xs, (proxGradStep_inv_eq_self_iff hf hf' hg hglsc hgp hγ).2 ⟨s, hs, hmin⟩⟩ hx
    (tendsto_forwardBackward_sub hf hf' hL0 hL hg hglsc hgp hγ hγL hx hs hmin)
  exact ⟨z, (proxGradStep_inv_eq_self_iff hf hf' hg hglsc hgp hγ).1 hz, h⟩

/-- **Convergence of the proximal gradient method** in finite dimension [BC, Chapter 28]: with a
step `γ ∈ (0, 2 / L)` the iterates converge in norm to a minimizer of `f + g`. -/
theorem forwardBackward_exists_tendsto [FiniteDimensional ℝ H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ⁻¹ (x k)) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, hz, h⟩ := picard_exists_tendsto
    (lipschitzWith_proxGradStep_inv hf hf' hL0 hL hg hglsc hgp hγ hγL.le)
    ⟨xs, (proxGradStep_inv_eq_self_iff hf hf' hg hglsc hgp hγ).2 ⟨s, hs, hmin⟩⟩ hx
    (tendsto_forwardBackward_sub hf hf' hL0 hL hg hglsc hgp hγ hγL hx hs hmin)
  exact ⟨z, (proxGradStep_inv_eq_self_iff hf hf' hg hglsc hgp hγ).1 hz, h⟩

/-- **Convergence of ISTA** [BC, Chapter 28]: the proximal gradient method with step `1 / L`,
`x (k + 1) = prox_{g / L} (x k - f' (x k) / L)`, converges weakly to a minimizer of `f + g`. -/
theorem ista_exists_tendsto_toWeakSpace (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L (x k)) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) :=
  forwardBackward_exists_tendsto_toWeakSpace hf hf' hL0 hL hg hglsc hgp (inv_pos.2 hL0)
    (by rw [inv_mul_cancel₀ hL0.ne']; norm_num) (fun k ↦ by rw [inv_inv]; exact hx k) hs hmin

/-- **Convergence of ISTA** in finite dimension [BC, Chapter 28]: the iterates converge in norm to
a minimizer of `f + g`. -/
theorem ista_exists_tendsto [FiniteDimensional ℝ H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L (x k)) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto x atTop (𝓝 z) :=
  forwardBackward_exists_tendsto hf hf' hL0 hL hg hglsc hgp (inv_pos.2 hL0)
    (by rw [inv_mul_cancel₀ hL0.ne']; norm_num) (fun k ↦ by rw [inv_inv]; exact hx k) hs hmin

private theorem isFixedPt_sub_smul_iff (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hγ : 0 < γ) {z : H} :
    z ∈ fixedPoints (fun y ↦ y - γ • f' y) ↔ IsMinOn f univ z := by
  rw [mem_fixedPoints, IsFixedPt, sub_eq_self, smul_eq_zero, or_iff_right hγ.ne',
    isMinOn_univ_iff_gradient_eq_zero hf hf']

private theorem tendsto_gradientDescent_sub (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) {xs : H} (hxs : IsMinOn f univ xs) :
    Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
  have h := ((tendsto_gradientDescent_gradient hf' hL hγ hγL hx hxs).const_smul γ).neg
  rw [smul_zero, neg_zero] at h
  exact h.congr fun k ↦ by rw [hx k, sub_sub_cancel_left]

/-- **Convergence of gradient descent** [BC, Chapter 28]: for convex `f` with an `L`-Lipschitz
gradient `f'` and a minimizer, the iterates `x (k + 1) = x k - γ f' (x k)` with a step
`γ ∈ (0, 2 / L)` converge weakly to a minimizer of `f`. -/
theorem gradientDescent_exists_tendsto_toWeakSpace (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) {xs : H} (hxs : IsMinOn f univ xs) :
    ∃ z, IsMinOn f univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨z, hz, h⟩ := picard_exists_tendsto_toWeakSpace
    (lipschitzWith_sub_smul hf hf' hL0 hL hγ.le hγL.le)
    ⟨xs, (isFixedPt_sub_smul_iff hf hf' hγ).2 hxs⟩ hx
    (tendsto_gradientDescent_sub hf' hL hγ hγL hx hxs)
  exact ⟨z, (isFixedPt_sub_smul_iff hf hf' hγ).1 hz, h⟩

/-- **Convergence of gradient descent** in finite dimension [BC, Chapter 28]: with a step
`γ ∈ (0, 2 / L)` the iterates converge in norm to a minimizer of `f`. -/
theorem gradientDescent_exists_tendsto [FiniteDimensional ℝ H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) {xs : H} (hxs : IsMinOn f univ xs) :
    ∃ z, IsMinOn f univ z ∧ Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, hz, h⟩ := picard_exists_tendsto
    (lipschitzWith_sub_smul hf hf' hL0 hL hγ.le hγL.le)
    ⟨xs, (isFixedPt_sub_smul_iff hf hf' hγ).2 hxs⟩ hx
    (tendsto_gradientDescent_sub hf' hL hγ hγL hx hxs)
  exact ⟨z, (isFixedPt_sub_smul_iff hf hf' hγ).1 hz, h⟩

end Smooth

end ConvexAnalysis
