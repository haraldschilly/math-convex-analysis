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
method is the Picard iteration `x (k + 1) = T (x k)` of an `α`-averaged map
(`ConvexAnalysis.IsAveraged`), whose fixed points are the
minimizers: the proximal point method with `α = 1 / 2` (`prox` is firmly nonexpansive), the
forward–backward method with `α = 2 / (4 - γ L)`, and gradient descent, the forward–backward
method with `g = 0`. So all proofs go through one abstract result,
`ConvexAnalysis.IsAveraged.picard_exists_tendsto_toWeakSpace` in `Fejer.lean`, which combines
Fejér monotonicity, asymptotic regularity, Opial's lemma and the demiclosedness principle; in finite
dimension weak convergence is convergence in norm (`ConvexAnalysis.tendsto_of_tendsto_toWeakSpace`).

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
  (forward–backward splitting) with step `γ ∈ (0, 2 / L)` converges weakly to a minimizer of
  `f + g` (written `IsMinOn (fun w ↦ (f w : EReal) + g w) univ z`). This covers ISTA, which in
  this library is the proximal gradient method with a step `γ ≤ 1 / L` (the rates
  `ConvexAnalysis.ista_rate` of `Algorithms.lean`); the iterates converge for steps up to
  `2 / L`. With relaxation `x (k + 1) = x k + ρ k (T (x k) - x k)`, `ρ k ∈ [0, 2 - γ L / 2]` and
  `∑ ρ k (2 - γ L / 2 - ρ k) = ∞`:
  `ConvexAnalysis.forwardBackward_relaxed_exists_tendsto_toWeakSpace`. Forward–backward splitting
  for maximal monotone operators is in `Splitting.lean`.
* `ConvexAnalysis.gradientDescent_exists_tendsto_toWeakSpace`: **gradient descent** with step
  `γ ∈ (0, 2 / L)` converges weakly to a minimizer of `f`.
* The same in finite dimension, with convergence in norm: the names without `toWeakSpace`
  ([Beck, Theorems 10.24 and 10.28 (b)][Beck] for the proximal gradient method with step `1 / L`
  and the proximal point method).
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
  have hT := (hg.const_mul hγ.le).isFirmlyNonexpansive_prox
    (lowerSemicontinuous_const_mul hglsc hγ.le) (hgp.const_mul hγ)
  obtain ⟨z, hz, h⟩ := hT.picard_exists_tendsto_toWeakSpace (hfix ▸ ⟨xs, hxs⟩) hx
  rw [hfix] at hz
  exact ⟨z, hz, h⟩

/-- **Convergence of the proximal point method** in finite dimension (from [BC, Theorem 28.1][BC];
[Beck, Theorem 10.28 (b)][Beck]): the iterates `x (k + 1) = prox_{γ g} (x k)` converge in norm to a
minimizer of `g`. -/
theorem proximalPoint_exists_tendsto [FiniteDimensional ℝ H] (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = prox (fun w ↦ (γ : EReal) * g w) (x k)) {xs : H}
    (hxs : IsMinOn g univ xs) : ∃ z, IsMinOn g univ z ∧ Tendsto x atTop (𝓝 z) :=
  let ⟨z, hz, h⟩ := proximalPoint_exists_tendsto_toWeakSpace hg hglsc hgp hγ hx hxs
  ⟨z, hz, tendsto_of_tendsto_toWeakSpace h⟩

end ProximalPoint

section Smooth

variable {f : H → ℝ} {f' : H → H} {L : ℝ} {g : H → EReal} {γ : ℝ} {x : ℕ → H}

/-- **Convergence of the proximal gradient method** (forward–backward splitting)
[BC, Corollary 28.9 (i)][BC] (the case `ρ k = 1` of
`ConvexAnalysis.forwardBackward_relaxed_exists_tendsto_toWeakSpace`; [BC] has `f` and `g`
exchanged and `L > 0`): for convex `f` with an `L`-Lipschitz gradient `f'`, `L ≥ 0`, a proper
lower semicontinuous convex `g`, a step `γ ∈ (0, 2 / L)` and a minimizer of `f + g`, the iterates
`x (k + 1) = prox_{γ g} (x k - γ f' (x k))` converge weakly to a minimizer of `f + g`. -/
theorem forwardBackward_exists_tendsto_toWeakSpace [CompleteSpace H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) {xs : H}
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hT := ConvexOn.isAveraged_proxGradStep hf hf' hL0 hL hg hglsc hgp hγ hγL
  obtain ⟨z, hz, h⟩ := hT.picard_exists_tendsto_toWeakSpace
    ⟨xs, (proxGradStep_eq_self_iff hf (hf' xs) hg hglsc hgp hγ).2 hxs⟩ hx
  exact ⟨z, (proxGradStep_eq_self_iff hf (hf' z) hg hglsc hgp hγ).1 hz, h⟩

/-- **Convergence of the proximal gradient method** in finite dimension (from
[BC, Corollary 28.9 (i)][BC]; [Beck, Theorem 10.24][Beck] for the step `1 / L` of ISTA): with a step
`γ ∈ (0, 2 / L)` the iterates converge in norm to a minimizer of `f + g`. -/
theorem forwardBackward_exists_tendsto [FiniteDimensional ℝ H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) {xs : H}
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧ Tendsto x atTop (𝓝 z) :=
  let ⟨z, hz, h⟩ :=
    forwardBackward_exists_tendsto_toWeakSpace hf hf' hL0 hL hg hglsc hgp hγ hγL hx hxs
  ⟨z, hz, tendsto_of_tendsto_toWeakSpace h⟩

/-- **Convergence of the relaxed proximal gradient method** [BC, Corollary 28.9 (i)][BC] (there
with `f` and `g` exchanged and `L > 0`): for a convex `f` with an `L`-Lipschitz gradient `f'`,
`L ≥ 0`, a proper lower semicontinuous convex `g`, a step `0 < γ < 2 / L`, relaxation parameters
`ρ k ∈ [0, δ]`, `δ = 2 - γ L / 2`, with `∑ ρ k (δ - ρ k) = ∞`, and a minimizer of `f + g`, the
iterates `x (k + 1) = x k + ρ k (prox_{γ g} (x k - γ f' (x k)) - x k)` converge weakly to a
minimizer of `f + g`. The forward–backward step is `2 / (4 - γ L)`-averaged
(`ConvexAnalysis.ConvexOn.isAveraged_proxGradStep`) and `δ = (4 - γ L) / 2`, so this is the
relaxed Krasnosel'skiĭ–Mann theorem
`ConvexAnalysis.IsAveraged.krasnoselskiiMann_exists_tendsto_toWeakSpace`. -/
theorem forwardBackward_relaxed_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 - γ * L / 2))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ρ k * (2 - γ * L / 2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (proxGradStep f' g γ (x k) - x k)) {xs : H}
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hinv : (2 / (4 - γ * L))⁻¹ = 2 - γ * L / 2 := by
    rw [inv_div]
    ring
  rw [← hinv] at hρ hsum
  obtain ⟨z, hz, h⟩ := (ConvexOn.isAveraged_proxGradStep hf hf' hL0 hL hg hglsc hgp hγ
    hγL).krasnoselskiiMann_exists_tendsto_toWeakSpace
    ⟨xs, (proxGradStep_eq_self_iff hf (hf' xs) hg hglsc hgp hγ).2 hxs⟩ hρ hsum hx
  exact ⟨z, (proxGradStep_eq_self_iff hf (hf' z) hg hglsc hgp hγ).1 hz, h⟩

/-- **Convergence of the relaxed proximal gradient method** in finite dimension (from
[BC, Corollary 28.9 (i)][BC]): the iterates converge in norm to a minimizer of `f + g`. -/
theorem forwardBackward_relaxed_exists_tendsto [FiniteDimensional ℝ H]
    (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 - γ * L / 2))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ρ k * (2 - γ * L / 2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (proxGradStep f' g γ (x k) - x k)) {xs : H}
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧ Tendsto x atTop (𝓝 z) :=
  let ⟨z, hz, h⟩ := forwardBackward_relaxed_exists_tendsto_toWeakSpace hf hf' hL0 hL hg hglsc hgp
    hγ hγL hρ hsum hx hxs
  ⟨z, hz, tendsto_of_tendsto_toWeakSpace h⟩

/-- The fixed points of the gradient step `y ↦ y - γ f' y`, `γ ≠ 0`, of a convex `f` with
gradient `f' z` at `z` are the minimizers of `f`. -/
theorem isFixedPt_sub_smul_iff [CompleteSpace H] (hf : ConvexOn ℝ univ f) {z : H}
    (hf' : HasGradientAt f (f' z) z) (hγ : γ ≠ 0) :
    IsFixedPt (fun y ↦ y - γ • f' y) z ↔ IsMinOn f univ z := by
  rw [IsFixedPt, sub_eq_self, smul_eq_zero, or_iff_right hγ,
    isMinOn_univ_iff_gradient_eq_zero hf hf']

/-- **Convergence of gradient descent** [BC, Corollary 28.10][BC] (the projected gradient method,
here with `C = H` and no relaxation): for convex `f` with an `L`-Lipschitz gradient `f'`, `L ≥ 0`,
and a minimizer, the iterates `x (k + 1) = x k - γ f' (x k)` with a step `γ ∈ (0, 2 / L)` converge
weakly to a minimizer of `f`. This is the forward–backward method with `g = 0`. -/
theorem gradientDescent_exists_tendsto_toWeakSpace [CompleteSpace H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) {xs : H} (hxs : IsMinOn f univ xs) :
    ∃ z, IsMinOn f univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨z, hz, h⟩ := forwardBackward_exists_tendsto_toWeakSpace hf hf' hL0 hL convexFun_zero
    lowerSemicontinuous_const ⟨fun _ ↦ EReal.bot_lt_zero, 0, EReal.zero_lt_top⟩ hγ hγL
    (fun k ↦ (hx k).trans (proxGradStep_zero f' γ _).symm) (isMinOn_coe_add_zero_iff.2 hxs)
  exact ⟨z, isMinOn_coe_add_zero_iff.1 hz, h⟩

/-- **Convergence of gradient descent** in finite dimension (from [BC, Corollary 28.10][BC]): with a
step `γ ∈ (0, 2 / L)` the iterates converge in norm to a minimizer of `f`. -/
theorem gradientDescent_exists_tendsto [FiniteDimensional ℝ H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) {xs : H} (hxs : IsMinOn f univ xs) :
    ∃ z, IsMinOn f univ z ∧ Tendsto x atTop (𝓝 z) :=
  let ⟨z, hz, h⟩ := gradientDescent_exists_tendsto_toWeakSpace hf hf' hL0 hL hγ hγL hx hxs
  ⟨z, hz, tendsto_of_tendsto_toWeakSpace h⟩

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
`u k ∈ ∂f (x k)`, then `v ∈ ∂f z`. No completeness is needed: the subgradient inequalities
`f (x k) + ⟪y - x k, u k⟫ ≤ f y` pass to the limit by the weak lower semicontinuity of `f`
(`ConvexFun.le_liminf_of_tendsto_toWeakSpace`) and the weak–strong convergence of the inner
products. -/
theorem ConvexFun.mem_subdifferential_of_tendsto_toWeakSpace {f : H → EReal}
    (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hu : Tendsto u atTop (𝓝 v)) (h : ∀ k, u k ∈ subdifferential f (x k)) :
    v ∈ subdifferential f z := by
  have hp : IsProper f := HasSubgradientAt.isProper (h 0)
  have hlim : ∀ y, Tendsto (fun k ↦ ⟪y - x k, u k⟫_ℝ) atTop (𝓝 ⟪y - z, v⟫_ℝ) := fun y ↦ by
    simp only [inner_sub_left]
    exact (tendsto_const_nhds.inner hu).sub (tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hx hu)
  -- the subgradient inequality at `z`
  have hle : ∀ y, f z + ((⟪y - z, v⟫_ℝ : ℝ) : EReal) ≤ f y := by
    intro y
    rcases eq_or_ne (f y) ⊤ with hy | hy
    · rw [hy]
      exact le_top
    obtain ⟨s, hs⟩ : ∃ s : ℝ, f y = s := ⟨_, (EReal.coe_toReal hy (hp.ne_bot y)).symm⟩
    have hk : ∀ k, f (x k) ≤ ((s - ⟪y - x k, u k⟫_ℝ : ℝ) : EReal) := fun k ↦ by
      have h' := (h k).le y
      rw [hs] at h'
      rw [EReal.coe_sub]
      exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2 h'
    have hlim' : Tendsto (fun k ↦ ((s - ⟪y - x k, u k⟫_ℝ : ℝ) : EReal)) atTop
        (𝓝 ((s - ⟪y - z, v⟫_ℝ : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp ((hlim y).const_sub s)
    have h3 := (hf.le_liminf_of_tendsto_toWeakSpace hlsc hx).trans
      ((liminf_le_liminf (Eventually.of_forall hk)).trans_eq hlim'.liminf_eq)
    rw [hs]
    rw [EReal.coe_sub] at h3
    exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 h3
  have hz : f z < ⊤ := by
    obtain ⟨y, hy⟩ := hp.nonempty_effectiveDomain
    refine lt_top_iff_ne_top.2 fun hzt ↦ ?_
    have h' := hle y
    rw [hzt, EReal.top_add_coe, top_le_iff] at h'
    exact hy.ne h'
  exact ⟨hz, bot_lt_iff_ne_bot.2 (hp.ne_bot z), hle⟩

end WeakStrongClosedness

end ConvexAnalysis
