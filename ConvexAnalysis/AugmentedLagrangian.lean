/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.PenaltyMethods

/-!
# The augmented Lagrangian method

The augmented Lagrangian `L_A(x, λ; μ) = f x - ∑ i, λ i c i x + (μ / 2) ∑ i, c i x²` of the
equality-constrained problem `min f x` subject to `c i x = 0` for all `i`, and the method of
multipliers [NW, Section 17.3][NW]. At a KKT point satisfying the second-order sufficient
conditions, the solution is a strict local minimizer of `L_A(·, λ⋆; μ)` with quadratic growth
for all large `μ` (Theorem 17.5). Along approximately stationary points `x k → x⋆` of the
augmented Lagrangians, the updated multipliers `λ k - μ k c(x k)` converge to some `λ` with
`∇f x⋆ = ∑ i, λ i ∇c i x⋆` (`x⋆` need not be feasible); if the penalty parameters tend to infinity
and the multiplier estimates stay bounded, `x⋆` is a KKT point with multiplier `λ`.

## Main definitions

* `ConvexAnalysis.augmentedLagrangian f c λ μ`: the augmented Lagrangian `L_A(·, λ; μ)`
  [NW, (17.36)][NW].
* `ConvexAnalysis.multiplierUpdate c λ μ x`: the multiplier update `λ - μ c(x)`
  [NW, (17.39)][NW].

## Main statements

* `ConvexAnalysis.gradient_augmentedLagrangian`: `∇ₓL_A(x, λ; μ) = ∇f x - ∑ i, λ⁺ i ∇c i x`
  [NW, (17.37)][NW].
* `ConvexAnalysis.exists_forall_mul_sq_le_add_mul_sum_sq`: **Finsler's (Debreu's) lemma**, in
  the quantitative form `σ ‖w‖² ≤ B w w + μ̄ ∑ i, ⟪a i, w⟫²`, in finite dimension.
* `ConvexAnalysis.exists_forall_add_sq_le_add_sum_sq`: quadratic growth of `L + (μ / 2) ∑ g i²`
  at a critical point of `L` whose Hessian is positive on `{w | ⟪∇g i, w⟫ = 0}`.
* `ConvexAnalysis.IsKKTPoint.exists_forall_add_sq_le_augmentedLagrangian`,
  `ConvexAnalysis.IsKKTPoint.eventually_augmentedLagrangian_lt`: **[NW, Theorem 17.5][NW]**,
  without LICQ.
* `ConvexAnalysis.not_isLocalMin_augmentedLagrangian_neg_sq`: without LICQ the choice of the
  multiplier matters.
* `ConvexAnalysis.exists_tendsto_multiplierUpdate_of_tendsto`: the updated multipliers converge
  along approximately stationary points (compare [NW, (17.38)][NW]).
* `ConvexAnalysis.exists_isKKTPoint_of_tendsto_augmentedLagrangian`: limits of the method of
  multipliers ([NW, Framework 17.3][NW]) with `μ k → ∞` and bounded multiplier estimates are KKT
  points.

## Implementation notes

[NW, Theorem 17.5][NW] assumes LICQ and that `x⋆` is a local solution satisfying the
second-order sufficient conditions. The proof only uses the KKT conditions and the second-order
sufficient conditions; local optimality follows from them (Theorem 12.6), and LICQ serves only to
obtain the KKT conditions. Without LICQ the result covers cases outside NW's statement, for example
`min x² - y²` subject to `y² = 0` at `0`, where the second-order sufficient conditions hold exactly
for `λ < -1`. The data need to be twice differentiable at `x⋆` only (NW: `C²`).

`ConvexAnalysis.exists_isKKTPoint_of_tendsto_augmentedLagrangian` needs `μ k → ∞` and bounded
multiplier estimates, like the quadratic penalty method; the point of the method of multipliers,
convergence without `μ k → ∞`, is [NW, Theorem 17.6][NW], which is not formalized.

Not formalized: [NW, Theorem 17.6][NW] (local convergence of the method of multipliers with
error bounds in terms of `‖λ k - λ⋆‖ / μ k`, which needs a quantitative implicit function theorem
for the perturbed optimality conditions), the bound-constrained formulation of
[NW, Section 17.4][NW] (Algorithm 17.4, whose convergence NW do not prove), and the discussion of
ill-conditioning of the quadratic penalty Hessian.

Mathlib search (December 2026): Mathlib has no augmented Lagrangian, method of multipliers or
Finsler's lemma; its pull requests for "augmented Lagrangian" and "method of multipliers" found
nothing. optlib has ADMM (treated in `ConvexAnalysis.ADMM`) but no augmented Lagrangian method for
nonlinear constraints.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Chapter 17.

## Tags

augmented Lagrangian, method of multipliers, Finsler lemma, Debreu lemma, second-order sufficient
conditions, KKT point
-/

@[expose] public section

open Set Filter Topology Asymptotics
open scoped InnerProductSpace NNReal

namespace ConvexAnalysis

section Definitions

variable {H : Type*} {ι : Type*} [Fintype ι]

/-- The **augmented Lagrangian** `L_A(x, λ; μ) = f x - ∑ i, λ i c i x + (μ / 2) ∑ i, c i x²` of the
equality-constrained problem `min f` subject to `c i = 0` for all `i` [NW, (17.36)][NW]. -/
noncomputable def augmentedLagrangian (f : H → ℝ) (c : ι → H → ℝ) (lam : ι → ℝ) (μ : ℝ) (x : H) :
    ℝ :=
  nlpLagrangian f c lam x + μ / 2 * ∑ i, c i x ^ 2

/-- The **multiplier update** `λ⁺ i = λ i - μ c i x` of the method of multipliers
[NW, (17.39)][NW]. -/
def multiplierUpdate (c : ι → H → ℝ) (lam : ι → ℝ) (μ : ℝ) (x : H) : ι → ℝ :=
  fun i ↦ lam i - μ * c i x

variable {f : H → ℝ} {c : ι → H → ℝ}

/-- With `λ = 0` the augmented Lagrangian is the quadratic penalty function of the equality
constraints. -/
theorem augmentedLagrangian_zero (μ : ℝ) :
    augmentedLagrangian f c 0 μ = quadraticPenalty univ f c μ := by
  funext x
  simp [augmentedLagrangian, quadraticPenalty, nlpLagrangian,
    constraintViolation_of_mem (mem_univ _)]

/-- On the feasible set `c = 0` the augmented Lagrangian is `f`. -/
theorem augmentedLagrangian_eq_of_mem_feasibleSet {lam : ι → ℝ} {μ : ℝ} {x : H}
    (hx : x ∈ feasibleSet univ c) : augmentedLagrangian f c lam μ x = f x := by
  simp [augmentedLagrangian, nlpLagrangian, hx.1 _ (mem_univ _)]

end Definitions

section Gradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Fintype ι] {c : ι → H → ℝ} {f : H → ℝ} {x : H}

/-- The gradient of the augmented Lagrangian, `∇ₓL_A(x, λ; μ) = ∇f x - ∑ i, (λ i - μ c i x) ∇c i x`
[NW, (17.37)][NW]: the gradient of the Lagrangian at the updated multipliers `λ⁺`. -/
theorem hasGradientAt_augmentedLagrangian {lam : ι → ℝ} {μ : ℝ} (hf : DifferentiableAt ℝ f x)
    (hc : ∀ i, DifferentiableAt ℝ (c i) x) :
    HasGradientAt (augmentedLagrangian f c lam μ)
      (gradient f x - ∑ i, multiplierUpdate c lam μ x i • gradient (c i) x) x := by
  have h1 := hasGradientAt_quadraticPenalty (E := univ) (μ := μ) hf hc
  have h2 : HasGradientAt (fun y ↦ ∑ i, lam i * c i y) (∑ i, lam i • gradient (c i) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have := HasFDerivAt.fun_sum (u := Finset.univ) (A := fun i y ↦ lam i * c i y)
      fun i _ ↦ ((hc i).hasGradientAt.hasFDerivAt.const_mul (lam i))
    convert this using 1
    simp [map_sum, map_smul]
  rw [hasGradientAt_iff_hasFDerivAt] at h1 h2 ⊢
  convert h1.sub h2 using 1
  · funext y
    simp [augmentedLagrangian, quadraticPenalty, nlpLagrangian,
      constraintViolation_of_mem (mem_univ _)]
    ring
  · rw [← map_sub]
    congr 1
    simp only [multiplierUpdate, constraintViolation_of_mem (mem_univ _), sub_smul,
      Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    abel

/-- The gradient of the augmented Lagrangian is the gradient of the Lagrangian at the updated
multipliers [NW, (17.37), (17.39)][NW]. -/
theorem gradient_augmentedLagrangian {lam : ι → ℝ} {μ : ℝ} (hf : DifferentiableAt ℝ f x)
    (hc : ∀ i, DifferentiableAt ℝ (c i) x) :
    gradient (augmentedLagrangian f c lam μ) x =
      gradient f x - ∑ i, multiplierUpdate c lam μ x i • gradient (c i) x :=
  (hasGradientAt_augmentedLagrangian hf hc).gradient

end Gradient

section Debreu

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H] {κ : Type*}
  [Fintype κ]

/-- **Debreu's lemma** (Finsler's lemma) in finite dimension: if the quadratic form `B w w` is
positive on the nonzero common zeros of `⟪a i, ·⟫`, then `B w w + μ̄ ∑ i, ⟪a i, w⟫²` is coercive
for some `μ̄`: `σ ‖w‖² ≤ B w w + μ̄ ∑ i, ⟪a i, w⟫²` with `σ > 0`. This is the second part of the
proof of [NW, Theorem 17.5][NW], by compactness of the unit sphere instead of a sequence. -/
theorem exists_forall_mul_sq_le_add_mul_sum_sq (B : H →L[ℝ] H →L[ℝ] ℝ) (a : κ → H)
    (hpos : ∀ w ≠ 0, (∀ i, ⟪a i, w⟫_ℝ = 0) → 0 < B w w) :
    ∃ μbar σ : ℝ, 0 < σ ∧ ∀ w, σ * ‖w‖ ^ 2 ≤ B w w + μbar * ∑ i, ⟪a i, w⟫_ℝ ^ 2 := by
  set g : H → ℝ := fun w ↦ ∑ i, ⟪a i, w⟫_ℝ ^ 2
  have hg : Continuous g :=
    continuous_finsetSum _ fun i _ ↦ (continuous_const.inner continuous_id).pow 2
  have hg0 : ∀ w, 0 ≤ g w := fun w ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hg0' : ∀ w, g w = 0 → ∀ i, ⟪a i, w⟫_ℝ = 0 := fun w hw i ↦
    pow_eq_zero_iff two_ne_zero |>.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ⟪a i, w⟫_ℝ).1 hw i (Finset.mem_univ i)
  have hBc : Continuous fun v ↦ B v v := B.continuous.clm_apply continuous_id
  set S := Metric.sphere (0 : H) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hS0 : ∀ w ∈ S, w ≠ 0 := fun w hw h ↦ by simp [S, h] at hw
  -- `B ≥ β > 0` on the common zeros on the sphere
  have hK₀ : IsCompact (S ∩ {w | g w = 0}) := hS.inter_right (isClosed_eq hg continuous_const)
  obtain ⟨β, hβ, hβB⟩ : ∃ β > 0, ∀ w ∈ S ∩ {w | g w = 0}, β ≤ B w w := by
    rcases (S ∩ {w | g w = 0}).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨w₀, hw₀, hmin⟩ := hK₀.exists_isMinOn hne hBc.continuousOn
      exact ⟨B w₀ w₀, hpos w₀ (hS0 w₀ hw₀.1) (hg0' w₀ hw₀.2), fun w hw ↦ hmin hw⟩
  -- `g ≥ γ > 0` on the sphere outside `{B > β / 2}`
  have hU : IsOpen {w | β / 2 < B w w} := isOpen_lt continuous_const hBc
  have hK₁ : IsCompact (S \ {w | β / 2 < B w w}) := hS.diff hU
  obtain ⟨γ, hγ, hγg⟩ : ∃ γ > 0, ∀ w ∈ S \ {w | β / 2 < B w w}, γ ≤ g w := by
    rcases (S \ {w | β / 2 < B w w}).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨w₀, hw₀, hmin⟩ := hK₁.exists_isMinOn hne hg.continuousOn
      refine ⟨g w₀, lt_of_le_of_ne (hg0 w₀) (Ne.symm fun h ↦ hw₀.2 ?_), fun w hw ↦ hmin hw⟩
      exact lt_of_lt_of_le (half_lt_self hβ) (hβB w₀ ⟨hw₀.1, h⟩)
  set μbar := (‖B‖ + β / 2) / γ
  have hμbar : 0 ≤ μbar := by positivity
  -- the inequality on the sphere
  have hsphere : ∀ u ∈ S, β / 2 ≤ B u u + μbar * g u := by
    intro u hu
    by_cases huU : β / 2 < B u u
    · nlinarith [hg0 u]
    · have hγu := hγg u ⟨hu, huU⟩
      have hu1 : ‖u‖ = 1 := by simpa [S] using hu
      have hB : -‖B‖ ≤ B u u := by
        have := B.le_opNorm₂ u u
        rw [hu1, mul_one, mul_one] at this
        exact neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using this)
      have : ‖B‖ + β / 2 ≤ μbar * g u := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
        nlinarith [norm_nonneg B]
      linarith
  refine ⟨μbar, β / 2, by positivity, fun w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  set u := ‖w‖⁻¹ • w
  have hu : u ∈ S := by simp [S, u, norm_smul, hw0.ne']
  have hwu : w = ‖w‖ • u := by simp [u, smul_smul, hw0.ne']
  have hscale : ∀ (t : ℝ) (v : H), B (t • v) (t • v) = t ^ 2 * B v v := by
    intro t v
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hBu : B w w = ‖w‖ ^ 2 * B u u := by
    calc B w w = B (‖w‖ • u) (‖w‖ • u) := by rw [← hwu]
      _ = ‖w‖ ^ 2 * B u u := hscale _ _
  have hgu : ∑ i, ⟪a i, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 * g u := by
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ⟪a i, w⟫_ℝ ^ 2 = ⟪a i, ‖w‖ • u⟫_ℝ ^ 2 := by rw [← hwu]
      _ = ‖w‖ ^ 2 * ⟪a i, u⟫_ℝ ^ 2 := by rw [inner_smul_right]; ring
  rw [hBu, hgu]
  have := hsphere u hu
  nlinarith [sq_nonneg ‖w‖]

end Debreu

section QuadraticGrowth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H] {κ : Type*}
  [Fintype κ]

/-- **Quadratic growth of a penalized function**: if `L` is twice differentiable at `x` with
`L' x = 0`, the functions `g i` vanish at `x` and are differentiable there, and `L'' x` is positive
on the nonzero `w` with `⟪∇g i x, w⟫ = 0` for all `i`, then for all `μ` above some `μ̄` the function
`L + (μ / 2) ∑ i, g i²` grows quadratically near `x`:
`L x + σ ‖y - x‖² ≤ L y + (μ / 2) ∑ i, g i y²`. This is [NW, Theorem 17.5][NW] for
`L = L(·, λ)`; the proof is Debreu's lemma and Taylor's formula, with no second derivatives of the
`g i` and no linear independence of their gradients. -/
theorem exists_forall_add_sq_le_add_sum_sq {L : H → ℝ} {g : κ → H → ℝ} {x : H}
    (hL : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ L y) (hL' : DifferentiableAt ℝ (fderiv ℝ L) x)
    (hD : fderiv ℝ L x = 0) (hg0 : ∀ i, g i x = 0) (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hpos : ∀ w ≠ 0, (∀ i, ⟪gradient (g i) x, w⟫_ℝ = 0) → 0 < fderiv ℝ (fderiv ℝ L) x w w) :
    ∃ μbar, ∃ σ > 0, ∀ μ ≥ μbar, ∀ᶠ y in 𝓝 x,
      L x + σ * ‖y - x‖ ^ 2 ≤ L y + μ / 2 * ∑ i, g i y ^ 2 := by
  set B := fderiv ℝ (fderiv ℝ L) x
  obtain ⟨μ₀, σ₀, hσ₀, hDeb⟩ :=
    exists_forall_mul_sq_le_add_mul_sum_sq B (fun i ↦ gradient (g i) x) hpos
  refine ⟨max μ₀ 0, σ₀ / 4, by positivity, fun μ hμ ↦ ?_⟩
  have hμ0 : 0 ≤ μ := le_trans (le_max_right _ _) hμ
  have hμ₀ : μ₀ ≤ μ := le_trans (le_max_left _ _) hμ
  -- Taylor's formula for `L` and the first-order expansions of the `g i`
  have hT := isLittleO_sub_sub_fderiv_fderiv hL hL'
  have hG : ∀ i, (fun h ↦ g i (x + h) ^ 2 - ⟪gradient (g i) x, h⟫_ℝ ^ 2) =o[𝓝 0]
      fun h ↦ ‖h‖ ^ 2 := by
    intro i
    have h1 : (fun h ↦ g i (x + h) - ⟪gradient (g i) x, h⟫_ℝ) =o[𝓝 0] fun h ↦ ‖h‖ := by
      have := (hg i).hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at this
      simpa [hg0 i, inner_gradient_left] using this.norm_right
    have h3 : (fun h ↦ ⟪gradient (g i) x, h⟫_ℝ) =O[𝓝 0] fun h ↦ ‖h‖ :=
      IsBigO.of_bound ‖gradient (g i) x‖ (.of_forall fun h ↦ by
        rw [Real.norm_eq_abs, norm_norm]
        exact abs_real_inner_le_norm _ _)
    have h2 : (fun h ↦ g i (x + h) + ⟪gradient (g i) x, h⟫_ℝ) =O[𝓝 0] fun h ↦ ‖h‖ := by
      have := h1.isBigO.add (h3.const_mul_left 2)
      refine this.congr_left fun h ↦ ?_
      ring
    have := h1.mul_isBigO h2
    refine (this.congr_left fun h ↦ ?_).congr_right fun h ↦ ?_
    · ring
    · ring
  have hR : (fun h ↦ (L (x + h) + μ / 2 * ∑ i, g i (x + h) ^ 2 - L x) -
      (2 : ℝ)⁻¹ * (B h h + μ * ∑ i, ⟪gradient (g i) x, h⟫_ℝ ^ 2)) =o[𝓝 0]
      fun h ↦ ‖h‖ ^ 2 := by
    have hs := IsLittleO.fun_sum (s := Finset.univ) fun i _ ↦ hG i
    have := hT.add (hs.const_mul_left (μ / 2))
    refine this.congr_left fun h ↦ ?_
    simp only [hD, zero_apply, sub_zero, smul_eq_mul, Finset.sum_sub_distrib]
    ring
  have hev := hR.def (show 0 < σ₀ / 4 by positivity)
  have hxy : Tendsto (fun y ↦ y - x) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 x)).sub_const x
  filter_upwards [hxy.eventually hev] with y hy
  have hyx : x + (y - x) = y := by abel
  rw [hyx, norm_pow, norm_norm] at hy
  have h1 := hDeb (y - x)
  have h2 : 0 ≤ ∑ i, ⟪gradient (g i) x, y - x⟫_ℝ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h3 : μ₀ * ∑ i, ⟪gradient (g i) x, y - x⟫_ℝ ^ 2 ≤
      μ * ∑ i, ⟪gradient (g i) x, y - x⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_right hμ₀ h2
  have h4 := le_abs_self ((L y + μ / 2 * ∑ i, g i y ^ 2 - L x) -
    (2 : ℝ)⁻¹ * (B (y - x) (y - x) + μ * ∑ i, ⟪gradient (g i) x, y - x⟫_ℝ ^ 2))
  have h5 := neg_abs_le ((L y + μ / 2 * ∑ i, g i y ^ 2 - L x) -
    (2 : ℝ)⁻¹ * (B (y - x) (y - x) + μ * ∑ i, ⟪gradient (g i) x, y - x⟫_ℝ ^ 2))
  rw [Real.norm_eq_abs] at hy
  nlinarith

end QuadraticGrowth

section AugmentedLagrangianExact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H] {ι : Type*}
  [Fintype ι] {c : ι → H → ℝ} {f : H → ℝ} {x : H} {lam : ι → ℝ}

/-- **The solution minimizes the augmented Lagrangian at the optimal multipliers**
[NW, Theorem 17.5][NW], with quadratic growth: if `(x, λ)` is a KKT point of the
equality-constrained problem (`E = univ`) at which the second-order sufficient conditions of
[NW, Theorem 12.6][NW] hold, then there is `μ̄` such that for every `μ ≥ μ̄`,
`L_A(y, λ; μ) ≥ L_A(x, λ; μ) + σ ‖y - x‖²` near `x`, with `σ > 0` independent of `μ`. NW also
assume LICQ, which they use only to obtain the KKT conditions from Theorem 12.1 (here they are a
hypothesis, as in Theorem 12.6), and that `x` is a local solution, which is redundant since the
second-order sufficient conditions imply it. Here `f` and the `c i` with `λ i ≠ 0` are twice
differentiable at `x` (differentiable near `x`, with derivatives differentiable at `x`), and the
other `c i` differentiable at `x`. -/
theorem IsKKTPoint.exists_forall_add_sq_le_augmentedLagrangian
    (hKKT : IsKKTPoint univ f c x lam)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    (hc2 : ∀ i, lam i ≠ 0 → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (c i) y)
    (hc' : ∀ i, lam i ≠ 0 → DifferentiableAt ℝ (fderiv ℝ (c i)) x)
    (hpos : ∀ w ∈ criticalCone univ c x lam, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x w w) :
    ∃ μbar, ∃ σ > 0, ∀ μ ≥ μbar, ∀ᶠ y in 𝓝 x,
      augmentedLagrangian f c lam μ x + σ * ‖y - x‖ ^ 2 ≤ augmentedLagrangian f c lam μ y := by
  obtain ⟨hL1, hL2⟩ := differentiableAt_fderiv_nlpLagrangian (lam := lam) hf hf' hc2 hc'
  have hD := hKKT.fderiv_nlpLagrangian_eq_zero hf.self_of_nhds fun i _ ↦ hc i
  obtain ⟨μbar, σ, hσ, h⟩ := exists_forall_add_sq_le_add_sum_sq hL1 hL2 hD
    (fun i ↦ hKKT.mem_feasibleSet.1 i (mem_univ i)) hc fun w hw hw' ↦
      hpos w ⟨⟨fun i _ ↦ hw' i, fun i hi ↦ absurd (mem_univ i) hi⟩,
        fun i hi ↦ absurd (mem_univ i) hi⟩ hw
  refine ⟨μbar, σ, hσ, fun μ hμ ↦ (h μ hμ).mono fun y hy ↦ ?_⟩
  rw [augmentedLagrangian_eq_of_mem_feasibleSet hKKT.mem_feasibleSet,
    ← hKKT.nlpLagrangian_eq]
  exact hy

/-- **The solution is a strict local minimizer of the augmented Lagrangian** [NW, Theorem 17.5][NW]
under the hypotheses of `ConvexAnalysis.IsKKTPoint.exists_forall_add_sq_le_augmentedLagrangian`,
for all `μ ≥ μ̄`. -/
theorem IsKKTPoint.eventually_augmentedLagrangian_lt
    (hKKT : IsKKTPoint univ f c x lam)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    (hc2 : ∀ i, lam i ≠ 0 → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (c i) y)
    (hc' : ∀ i, lam i ≠ 0 → DifferentiableAt ℝ (fderiv ℝ (c i)) x)
    (hpos : ∀ w ∈ criticalCone univ c x lam, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x w w) :
    ∃ μbar, ∀ μ ≥ μbar, ∀ᶠ y in 𝓝[≠] x,
      augmentedLagrangian f c lam μ x < augmentedLagrangian f c lam μ y := by
  obtain ⟨μbar, σ, hσ, h⟩ :=
    hKKT.exists_forall_add_sq_le_augmentedLagrangian hf hf' hc hc2 hc' hpos
  refine ⟨μbar, fun μ hμ ↦ ?_⟩
  filter_upwards [nhdsWithin_le_nhds (h μ hμ), self_mem_nhdsWithin] with y hy hy'
  have : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy')
  nlinarith [mul_pos hσ (pow_pos this 2)]

/-- The multiplier matters in [NW, Theorem 17.5][NW]: for `min -y²` subject to `y² = 0` on `ℝ`,
`0` is a KKT point with every multiplier `λ` (LICQ fails) and the second-order sufficient
conditions hold exactly for `λ < -1` (`L(y, λ) = -(1 + λ) y²`); with `λ = -2`,
`L_A(y, -2; μ) = y² + (μ / 2) y⁴`, but with `λ = 0` the augmented Lagrangian
`L_A(y, 0; μ) = -y² + (μ / 2) y⁴` has no local minimum at `0` for any `μ`. -/
theorem not_isLocalMin_augmentedLagrangian_neg_sq (μ : ℝ) :
    ¬ IsLocalMin (augmentedLagrangian (fun y : ℝ ↦ -y ^ 2) (fun (_ : Unit) y ↦ y ^ 2) 0 μ) 0 := by
  intro hmin
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hmin
  set t := min (δ / 2) (1 / (|μ| + 1))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have htμ : (|μ| + 1) * t ≤ 1 := by
    have := min_le_right (δ / 2) (1 / (|μ| + 1))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have := h (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact htδ)
  simp only [augmentedLagrangian, nlpLagrangian, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    sub_zero, Finset.univ_unique, Finset.sum_singleton] at this
  have h1 : μ * t ^ 4 ≤ |μ| * t ^ 4 :=
    mul_le_mul_of_nonneg_right (le_abs_self μ) (pow_pos ht 4).le
  have h2 : |μ| * t ^ 4 ≤ t ^ 2 := by
    have ht1 : t ≤ 1 := by nlinarith [abs_nonneg μ]
    have : |μ| * t ≤ 1 := by nlinarith [abs_nonneg μ]
    calc |μ| * t ^ 4 = (|μ| * t) * t * t ^ 2 := by ring
      _ ≤ 1 * 1 * t ^ 2 := by gcongr
      _ = t ^ 2 := by ring
  norm_num at this
  nlinarith [pow_pos ht 2]

end AugmentedLagrangianExact

section MethodOfMultipliers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Fintype ι] {f : H → ℝ} {c : ι → H → ℝ} {α : Type*} {l : Filter α} {x : α → H} {xstar : H}
  {lamk : α → ι → ℝ} {μ : α → ℝ}

/-- **Multiplier estimates of the method of multipliers** [NW, (17.39)][NW]: if the iterates
`x a → x⋆` are approximately stationary for the augmented Lagrangians, `∇ₓL_A(x a, λ a; μ a) → 0`,
and the gradients `∇c i (x⋆)` are linearly independent, then the updated multipliers
`λ a - μ a c (x a)` converge to some `λ` with `∇f x⋆ = ∑ i, λ i ∇c i x⋆`. No assumption on the
penalty parameters `μ a` is needed. -/
theorem exists_tendsto_multiplierUpdate_of_tendsto [l.NeBot] (hx : Tendsto x l (𝓝 xstar))
    (hfd : ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ f y)
    (hcd : ∀ i, ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ (c i) y)
    (hfc : ContinuousAt (gradient f) xstar) (hcc : ∀ i, ContinuousAt (gradient (c i)) xstar)
    (hLA : Tendsto (fun a ↦ gradient (augmentedLagrangian f c (lamk a) (μ a)) (x a)) l (𝓝 0))
    (hLI : LinearIndependent ℝ fun i ↦ gradient (c i) xstar) :
    ∃ lam : ι → ℝ, gradient f xstar = ∑ i, lam i • gradient (c i) xstar ∧
      Tendsto (fun a ↦ multiplierUpdate c (lamk a) (μ a) (x a)) l (𝓝 lam) := by
  have hcd' : ∀ᶠ y in 𝓝 xstar, ∀ i, DifferentiableAt ℝ (c i) y := eventually_all.2 hcd
  obtain ⟨lam, hlam, hsum, -⟩ := exists_tendsto_of_tendsto_sub_sum_smul
    (ν := fun a ↦ multiplierUpdate c (lamk a) (μ a) (x a)) (S := univ)
    (hfc.tendsto.comp hx) (fun i _ ↦ (hcc i).tendsto.comp hx)
    (hLI.comp (fun i : (univ : Set ι) ↦ i.1) Subtype.val_injective)
    (fun i hi ↦ absurd (mem_univ i) hi)
    (hLA.congr' (by
      filter_upwards [hx.eventually hfd, hx.eventually hcd'] with a h1 h2
      rw [gradient_augmentedLagrangian h1 h2]
      rfl))
  exact ⟨lam, hsum, hlam⟩

/-- **Convergence of the method of multipliers to KKT points**: if, in addition to the hypotheses of
`ConvexAnalysis.exists_tendsto_multiplierUpdate_of_tendsto`, `μ a → ∞` and the multiplier estimates
`λ a` stay bounded, then `x⋆` is feasible and a KKT point with the limit multiplier, a statement
for [NW, Framework 17.3][NW] in the form of [NW, Theorem 17.2][NW]. Convergence without
`μ a → ∞` ([NW, Theorem 17.6][NW]) is not formalized. -/
theorem exists_isKKTPoint_of_tendsto_augmentedLagrangian [l.NeBot] (hμ : Tendsto μ l atTop)
    (hbdd : ∃ C, ∀ᶠ a in l, ∀ i, |lamk a i| ≤ C) (hx : Tendsto x l (𝓝 xstar))
    (hfd : ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ f y)
    (hcd : ∀ i, ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ (c i) y)
    (hfc : ContinuousAt (gradient f) xstar) (hcc : ∀ i, ContinuousAt (gradient (c i)) xstar)
    (hLA : Tendsto (fun a ↦ gradient (augmentedLagrangian f c (lamk a) (μ a)) (x a)) l (𝓝 0))
    (hLI : LinearIndependent ℝ fun i ↦ gradient (c i) xstar) :
    ∃ lam : ι → ℝ, IsKKTPoint univ f c xstar lam ∧
      Tendsto (fun a ↦ multiplierUpdate c (lamk a) (μ a) (x a)) l (𝓝 lam) := by
  obtain ⟨lam, hsum, hlam⟩ :=
    exists_tendsto_multiplierUpdate_of_tendsto hx hfd hcd hfc hcc hLA hLI
  obtain ⟨C, hC⟩ := hbdd
  have hzero : ∀ i, c i xstar = 0 := by
    intro i
    have hcont : Tendsto (fun a ↦ c i (x a)) l (𝓝 (c i xstar)) :=
      ((hcd i).self_of_nhds.continuousAt.tendsto).comp hx
    have hb : ∀ᶠ a in l, ‖lamk a i - multiplierUpdate c (lamk a) (μ a) (x a) i‖ ≤
        C + (|lam i| + 1) := by
      have h1 : ∀ᶠ a in l, |multiplierUpdate c (lamk a) (μ a) (x a) i| < |lam i| + 1 :=
        ((tendsto_pi_nhds.1 hlam i).abs).eventually_lt_const (lt_add_one _)
      filter_upwards [hC, h1] with a ha h1
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (ha i) h1.le)
    have h0 : Tendsto (fun a ↦ (μ a)⁻¹ * (lamk a i - multiplierUpdate c (lamk a) (μ a) (x a) i))
        l (𝓝 0) :=
      hμ.inv_tendsto_atTop.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le hb)
    refine tendsto_nhds_unique hcont (h0.congr' ?_)
    filter_upwards [hμ.eventually_gt_atTop 0] with a ha
    simp only [multiplierUpdate, sub_sub_cancel]
    field_simp
  refine ⟨lam, ⟨⟨fun i _ ↦ hzero i, fun i hi ↦ absurd (mem_univ i) hi⟩, hsum,
    fun i hi ↦ absurd (mem_univ i) hi, fun i ↦ by rw [hzero i, mul_zero]⟩, hlam⟩

end MethodOfMultipliers

end ConvexAnalysis
