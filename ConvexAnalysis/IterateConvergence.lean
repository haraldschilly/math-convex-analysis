/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Cocoercive
public import ConvexAnalysis.MonotoneOperator

/-!
# Convergence of the iterates of first-order methods

The rates in `Algorithms.lean` and `Cocoercive.lean` bound function values. Here the iterates
themselves converge: weakly to a minimizer in a Hilbert space, in norm in finite dimension. Each
method is the Picard iteration `x (k + 1) = T (x k)` of an averaged map,
`‖T u - T v‖² ≤ ‖u - v‖² - κ ‖(u - T u) - (v - T v)‖²` with `κ > 0`, whose fixed points are the
minimizers: the proximal point method with `κ = 1` (`prox` is firmly nonexpansive), the
forward–backward method with `κ = 1 - γ L / 2`, and gradient descent with `κ = 2 / (γ L) - 1`. So
all proofs go through one abstract result, `picard_exists_tendsto_toWeakSpace_of_norm_sub_sq_le_sub`
(in finite dimension `picard_exists_tendsto_of_norm_sub_sq_le_sub`) in `Fejer.lean`, which
combines Fejér monotonicity, asymptotic regularity, Opial's lemma and the demiclosedness principle.

## Main statements

* `ConvexAnalysis.fixedPoints_prox_const_mul`: the fixed points of `prox_{γ g}` are the minimizers
  of `g`; `ConvexAnalysis.isFixedPt_sub_smul_iff`: the fixed points of the gradient step are the
  minimizers of `f`.
* `ConvexAnalysis.proximalPoint_exists_tendsto_toWeakSpace`: the **proximal point method**
  `x (k + 1) = prox_{γ g} (x k)` for a proper lower semicontinuous convex `g` with a minimizer
  converges weakly to a minimizer of `g` ([Martinet][Martinet1970], [Rockafellar][Rockafellar1976]);
  it is Fejér monotone with respect to the minimizers
  (`ConvexAnalysis.proximalPoint_fejerMonotone`).
* `ConvexAnalysis.forwardBackward_exists_tendsto_toWeakSpace`: the **proximal gradient method**
  with step `γ ∈ (0, 2 / L)` converges weakly to a minimizer of `f + g`; ISTA (step `1 / L`) is
  `ConvexAnalysis.ista_exists_tendsto_toWeakSpace`.
* `ConvexAnalysis.gradientDescent_exists_tendsto_toWeakSpace`: **gradient descent** with step
  `γ ∈ (0, 2 / L)` converges weakly to a minimizer of `f`.
* The same in finite dimension, with convergence in norm: the names without `toWeakSpace`
  ([Beck, Theorems 10.24 and 10.28 (b)][Beck] for ISTA and the proximal point method).
* `ConvexAnalysis.IsMaximalMonotone.mem_of_tendsto_toWeakSpace`: the graph of a maximal monotone
  operator is sequentially closed for weak convergence in the first and norm convergence in the
  second component: `x ⇀ z`, `u → v` and `u k ∈ T (x k)` imply `v ∈ T z`;
  `ConvexAnalysis.ConvexFun.mem_subdifferential_of_tendsto_toWeakSpace` for `T = ∂f`. This
  identifies the weak cluster points of splitting methods as solutions.

Weak convergence `x ⇀ z` is written with Mathlib's weak topology, as
`Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z))`.

The iterates of FISTA are not Fejér monotone; their convergence, proved only in 2025 for the
Beck–Teboulle momentum ([Jang–Ryu][JangRyu2025]; [Boţ–Fadili–Nguyen][BotFadiliNguyen2025]), is in
`FistaConvergence.lean`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 5, 12, 16, 20 and 28.
* [B. Martinet, *Régularisation d'inéquations variationnelles par approximations
  successives*][Martinet1970], Rev. Française Informat. Recherche Opérationnelle 4 (1970), 154–158.
* [R. T. Rockafellar, *Monotone operators and the proximal point algorithm*][Rockafellar1976], SIAM
  J. Control Optim. 14 (1976), 877–898.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Theorems 10.24 and 10.28.

## Tags

proximal point method, proximal gradient method, forward–backward splitting, ISTA, gradient
descent, weak convergence, Fejér monotonicity, averaged operator
-/

@[expose] public section

open Set Filter Topology Function
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section ProximalPoint

variable {g : H → EReal} {γ : ℝ} {x : ℕ → H}

/-- The fixed points of `prox_{γ g}` are the minimizers of `g`, for a proper lower semicontinuous
convex `g` and `γ > 0` [BC, Proposition 12.29][BC] (applied to `γ g`). -/
theorem fixedPoints_prox_const_mul [CompleteSpace H] (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) :
    fixedPoints (prox fun w ↦ (γ : EReal) * g w) = {z | IsMinOn g univ z} := by
  ext z
  rw [mem_fixedPoints, IsFixedPt, (hg.const_mul hγ.le).prox_eq_self_iff
    (lowerSemicontinuous_const_mul hglsc hγ.le) (hgp.const_mul hγ), isMinOn_const_mul_iff hγ,
    mem_ofPred_eq]

/-- **Fejér monotonicity of the proximal point method** (from the proof of [BC, Theorem 28.1][BC]):
the iterates `x (k + 1) = prox_{γ g} (x k)` of a proper lower semicontinuous convex `g`, `γ > 0`,
are Fejér monotone with respect to the set of minimizers of `g`. -/
theorem proximalPoint_fejerMonotone [CompleteSpace H] (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = prox (fun w ↦ (γ : EReal) * g w) (x k)) :
    FejerMonotone x {z | IsMinOn g univ z} := by
  rw [← fixedPoints_prox_const_mul hg hglsc hgp hγ]
  exact picard_fejerMonotone ((hg.const_mul hγ.le).lipschitzWith_prox
    (lowerSemicontinuous_const_mul hglsc hγ.le) (hgp.const_mul hγ)) hx

/-- **Convergence of the proximal point method** ([Martinet][Martinet1970],
[Rockafellar][Rockafellar1976]) [BC, Theorem 28.1][BC]: for a proper lower semicontinuous convex `g`
with a minimizer and a step `γ > 0`, the iterates `x (k + 1) = prox_{γ g} (x k)` converge weakly
to a minimizer of `g`. This is the special case of constant steps; [BC] allows steps `γ_n` with
`∑ γ_n = ∞`. -/
theorem proximalPoint_exists_tendsto_toWeakSpace [CompleteSpace H] (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = prox (fun w ↦ (γ : EReal) * g w) (x k)) {xs : H}
    (hxs : IsMinOn g univ xs) :
    ∃ z, IsMinOn g univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hfix := fixedPoints_prox_const_mul hg hglsc hgp hγ
  obtain ⟨z, hz, h⟩ := picard_exists_tendsto_toWeakSpace_of_norm_sub_sq_le_inner
    ((hg.const_mul hγ.le).norm_prox_sub_prox_sq_le_inner
      (lowerSemicontinuous_const_mul hglsc hγ.le) (hgp.const_mul hγ))
    (hfix ▸ ⟨xs, hxs⟩) hx
  rw [hfix] at hz
  exact ⟨z, hz, h⟩

/-- **Convergence of the proximal point method** in finite dimension (from [BC, Theorem 28.1][BC];
[Beck, Theorem 10.28 (b)][Beck]): the iterates `x (k + 1) = prox_{γ g} (x k)` converge in norm to a
minimizer of `g`. -/
theorem proximalPoint_exists_tendsto [FiniteDimensional ℝ H] (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = prox (fun w ↦ (γ : EReal) * g w) (x k)) {xs : H}
    (hxs : IsMinOn g univ xs) : ∃ z, IsMinOn g univ z ∧ Tendsto x atTop (𝓝 z) := by
  have hfix := fixedPoints_prox_const_mul hg hglsc hgp hγ
  obtain ⟨z, hz, h⟩ := picard_exists_tendsto_of_norm_sub_sq_le_inner
    ((hg.const_mul hγ.le).norm_prox_sub_prox_sq_le_inner
      (lowerSemicontinuous_const_mul hglsc hγ.le) (hgp.const_mul hγ))
    (hfix ▸ ⟨xs, hxs⟩) hx
  rw [hfix] at hz
  exact ⟨z, hz, h⟩

end ProximalPoint

section Smooth

variable {f : H → ℝ} {f' : H → H} {L : ℝ} {g : H → EReal} {γ : ℝ} {x : ℕ → H}

/-- **Convergence of the proximal gradient method** (forward–backward splitting)
[BC, Corollary 28.9][BC] (a special case: [BC] also allows relaxation): for convex `f` with an
`L`-Lipschitz gradient `f'`, a proper lower semicontinuous convex `g`, a step `γ ∈ (0, 2 / L)` and a
minimizer of `f + g`, the iterates `x (k + 1) = prox_{γ g} (x k - γ f' (x k))` converge weakly to a
minimizer of `f + g`. -/
theorem forwardBackward_exists_tendsto_toWeakSpace [CompleteSpace H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ⁻¹ (x k)) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨z, hz, h⟩ := picard_exists_tendsto_toWeakSpace_of_norm_sub_sq_le_sub
    (by linarith : (0 : ℝ) < 1 - γ * L / 2)
    (ConvexOn.norm_proxGradStep_inv_sub_proxGradStep_inv_sq_le hf hf' hL0 hL hg hglsc hgp hγ)
    ⟨xs, (proxGradStep_inv_eq_self_iff hf hf' hg hglsc hgp hγ).2 ⟨s, hs, hmin⟩⟩ hx
  exact ⟨z, (proxGradStep_inv_eq_self_iff hf hf' hg hglsc hgp hγ).1 hz, h⟩

/-- **Convergence of the proximal gradient method** in finite dimension (from
[BC, Corollary 28.9][BC]): with a step `γ ∈ (0, 2 / L)` the iterates converge in norm to a minimizer
of `f + g`. -/
theorem forwardBackward_exists_tendsto [FiniteDimensional ℝ H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ⁻¹ (x k)) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, hz, h⟩ := picard_exists_tendsto_of_norm_sub_sq_le_sub
    (by linarith : (0 : ℝ) < 1 - γ * L / 2)
    (ConvexOn.norm_proxGradStep_inv_sub_proxGradStep_inv_sq_le hf hf' hL0 hL hg hglsc hgp hγ)
    ⟨xs, (proxGradStep_inv_eq_self_iff hf hf' hg hglsc hgp hγ).2 ⟨s, hs, hmin⟩⟩ hx
  exact ⟨z, (proxGradStep_inv_eq_self_iff hf hf' hg hglsc hgp hγ).1 hz, h⟩

/-- **Convergence of ISTA** [BC, Corollary 28.9][BC]: the proximal gradient method with step
`1 / L`, `x (k + 1) = prox_{g / L} (x k - f' (x k) / L)`, converges weakly to a minimizer of
`f + g`. -/
theorem ista_exists_tendsto_toWeakSpace [CompleteSpace H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L (x k)) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) :=
  forwardBackward_exists_tendsto_toWeakSpace hf hf' hL0 hL hg hglsc hgp (inv_pos.2 hL0)
    (by rw [inv_mul_cancel₀ hL0.ne']; norm_num) (fun k ↦ by rw [inv_inv]; exact hx k) hs hmin

/-- **Convergence of ISTA** in finite dimension (from [BC, Corollary 28.9][BC];
[Beck, Theorem 10.24][Beck]): the iterates converge in norm to a minimizer of `f + g`. -/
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

/-- The fixed points of the gradient step `y ↦ y - γ f' y`, `γ ≠ 0`, of a convex `f` with
gradient `f'` are the minimizers of `f`. -/
theorem isFixedPt_sub_smul_iff [CompleteSpace H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hγ : γ ≠ 0) {z : H} :
    IsFixedPt (fun y ↦ y - γ • f' y) z ↔ IsMinOn f univ z := by
  rw [IsFixedPt, sub_eq_self, smul_eq_zero, or_iff_right hγ,
    isMinOn_univ_iff_gradient_eq_zero hf hf']

/-- The gradient step `y ↦ y - γ f' y` with `γ ∈ (0, 2 / L)` is averaged with
`κ = 2 / (γ L) - 1 > 0`. -/
private theorem gradientStep_averaged [CompleteSpace H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2) :
    0 < 2 / (γ * L) - 1 ∧ ∀ u v, ‖u - γ • f' u - (v - γ • f' v)‖ ^ 2 ≤
      ‖u - v‖ ^ 2 - (2 / (γ * L) - 1) * ‖u - (u - γ • f' u) - (v - (v - γ • f' v))‖ ^ 2 := by
  refine ⟨?_, norm_sub_smul_sub_sub_smul_sq_le_sub hL0 (norm_sub_sq_le_mul_inner hf hf' hL) hγ⟩
  rw [sub_pos, lt_div_iff₀ (mul_pos hγ hL0)]
  linarith

/-- **Convergence of gradient descent** [BC, Corollary 28.10][BC] (the projected gradient method,
here with `C = H` and no relaxation): for convex `f` with an `L`-Lipschitz gradient `f'` and a
minimizer, the iterates `x (k + 1) = x k - γ f' (x k)` with a step `γ ∈ (0, 2 / L)` converge weakly
to a minimizer of `f`. -/
theorem gradientDescent_exists_tendsto_toWeakSpace [CompleteSpace H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) {xs : H} (hxs : IsMinOn f univ xs) :
    ∃ z, IsMinOn f univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨hκ, hT⟩ := gradientStep_averaged hf hf' hL0 hL hγ hγL
  obtain ⟨z, hz, h⟩ := picard_exists_tendsto_toWeakSpace_of_norm_sub_sq_le_sub
    (T := fun y ↦ y - γ • f' y) hκ hT ⟨xs, (isFixedPt_sub_smul_iff hf hf' hγ.ne').2 hxs⟩ hx
  exact ⟨z, (isFixedPt_sub_smul_iff hf hf' hγ.ne').1 hz, h⟩

/-- **Convergence of gradient descent** in finite dimension (from [BC, Corollary 28.10][BC]): with a
step `γ ∈ (0, 2 / L)` the iterates converge in norm to a minimizer of `f`. -/
theorem gradientDescent_exists_tendsto [FiniteDimensional ℝ H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) {xs : H} (hxs : IsMinOn f univ xs) :
    ∃ z, IsMinOn f univ z ∧ Tendsto x atTop (𝓝 z) := by
  obtain ⟨hκ, hT⟩ := gradientStep_averaged hf hf' hL0 hL hγ hγL
  obtain ⟨z, hz, h⟩ := picard_exists_tendsto_of_norm_sub_sq_le_sub
    (T := fun y ↦ y - γ • f' y) hκ hT ⟨xs, (isFixedPt_sub_smul_iff hf hf' hγ.ne').2 hxs⟩ hx
  exact ⟨z, (isFixedPt_sub_smul_iff hf hf' hγ.ne').1 hz, h⟩

end Smooth

section WeakStrongClosedness

variable {T : H → Set H} {x u : ℕ → H} {z v : H}

/-- The graph of a maximal monotone operator is **sequentially closed in the weak–strong
topology** [BC, Proposition 20.38][BC]: if `x ⇀ z`, `u → v` in norm and `u k ∈ T (x k)`, then
`v ∈ T z`. No completeness is needed. -/
theorem IsMaximalMonotone.mem_of_tendsto_toWeakSpace (hT : IsMaximalMonotone T)
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hu : Tendsto u atTop (𝓝 v)) (h : ∀ k, u k ∈ T (x k)) : v ∈ T z := by
  refine hT.2 z v fun y w hw ↦ ?_
  -- `⟪x k - y, u k - w⟫ = ⟪x k, u k - w⟫ - ⟪y, u k - w⟫ → ⟪z - y, v - w⟫`
  have h1 := tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hx (hu.sub_const w)
  have h2 : Tendsto (fun k ↦ ⟪y, u k - w⟫_ℝ) atTop (𝓝 ⟪y, v - w⟫_ℝ) :=
    tendsto_const_nhds.inner (hu.sub_const w)
  have hlim := h1.sub h2
  simp only [← inner_sub_left] at hlim
  exact ge_of_tendsto' hlim fun k ↦ hT.1 (h k) hw

/-- The graph of the subdifferential of a lower semicontinuous convex function is **sequentially
closed in the weak–strong topology** [BC, Proposition 16.36][BC]: if `x ⇀ z`, `u → v` in norm and
`u k ∈ ∂f (x k)`, then `v ∈ ∂f z`. The function is proper since it has a subgradient, so `∂f` is
maximal monotone (Rockafellar's theorem, `ConvexFun.isMaximalMonotone_subdifferential`). -/
theorem ConvexFun.mem_subdifferential_of_tendsto_toWeakSpace [CompleteSpace H] {f : H → EReal}
    (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hu : Tendsto u atTop (𝓝 v)) (h : ∀ k, u k ∈ subdifferential f (x k)) :
    v ∈ subdifferential f z :=
  IsMaximalMonotone.mem_of_tendsto_toWeakSpace
    (hf.isMaximalMonotone_subdifferential hlsc (HasSubgradientAt.isProper (h 0))) hx hu h

end WeakStrongClosedness

end ConvexAnalysis
