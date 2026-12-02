/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ConservativeField
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Conservative fields defined by circulations

Bolte and Pauwels [BoltePauwels2021, Definition 1][BoltePauwels2021] call `D : ℝᵖ ⇉ ℝᵖ` a
conservative field if it has a closed graph and nonempty compact values and the circulation
`∫₀¹ max_{v ∈ D (γ t)} ⟪γ' t, v⟫ dt` vanishes along every absolutely continuous loop `γ`; a
potential is given by the same integral along curves from `0`
[BoltePauwels2021, Definition 2][BoltePauwels2021]. This file formalizes both definitions and
proves that they are equivalent to the chain rule along absolutely continuous curves for a locally
Lipschitz potential, with no local boundedness of `D`. In particular **every potential is locally
Lipschitz**, the claim of [BoltePauwels2021, Remark 3 (d)][BoltePauwels2021]. The remark derives
it from local boundedness of `D`, which it takes from
[BorweinMoorsWang2001, Lemma 3][BorweinMoorsWang2001]; that lemma is about upper semicontinuous
maps with compact values, and conservative fields need not be locally bounded
(`ConvexAnalysis.not_forall_locallyBounded_of_isCirculationConservative` in
`ConservativeFieldCounterexamples.lean`).

## Main definitions

* `ConvexAnalysis.maxPairing D γ t` and `ConvexAnalysis.minPairing D γ t`: the integrands
  `max_{v ∈ D (γ t)} ⟪v, γ' t⟫` and `min_{v ∈ D (γ t)} ⟪v, γ' t⟫`, written `sSup` and `sInf`.
* `ConvexAnalysis.IsCirculationConservative D`: [BoltePauwels2021, Definition 1][BoltePauwels2021].
* `ConvexAnalysis.IsCirculationPotential D f`: [BoltePauwels2021, Definition 2][BoltePauwels2021].
* `ConvexAnalysis.concatCurve γ₁ γ₂`: the concatenation of two curves on `[0, 1]`.

## Main statements

* `ConvexAnalysis.IsCirculationConservative.intervalIntegrable_maxPairing`,
  `ConvexAnalysis.IsCirculationConservative.intervalIntegrable_minPairing` and
  `ConvexAnalysis.IsCirculationConservative.ae_maxPairing_eq_minPairing`: along every absolutely
  continuous curve, not only along loops, both integrands are integrable and agree almost
  everywhere: this extends [BoltePauwels2021, Remark 1][BoltePauwels2021] from loops to all
  curves and is implicit in [BoltePauwels2021, Remark 3 (a)][BoltePauwels2021].
* `ConvexAnalysis.IsCirculationConservative.integral_maxPairing_eq` (the integral depends only on
  the endpoints), `ConvexAnalysis.IsCirculationConservative.exists_isCirculationPotential`,
  `ConvexAnalysis.IsCirculationPotential.sub_eq_integral` (`f (γ b) - f (γ a) = ∫ₐᵇ max …` along
  every curve) and `ConvexAnalysis.IsCirculationPotential.sub_eq_sub` (uniqueness up to a
  constant).
* `ConvexAnalysis.IsCirculationPotential.hasDerivAt_comp` and
  `ConvexAnalysis.isCirculationConservative_of_hasDerivAt_comp`: **the chain rule characterizes
  conservativity** [BoltePauwels2021, Lemma 2][BoltePauwels2021], without the hypothesis of local
  boundedness of Lemma 2.
* `ConvexAnalysis.locallyLipschitz_of_boundedVariationOn_comp`: a function of bounded variation
  along every Lipschitz curve is locally Lipschitz; hence
  `ConvexAnalysis.IsCirculationPotential.locallyLipschitz`: **potentials are locally Lipschitz**.
* `ConvexAnalysis.isCirculationConservative_and_isCirculationPotential_iff`: Definitions 1 and 2
  are the chain rule for a locally Lipschitz `f`, with closed graph and nonempty compact values;
  `ConvexAnalysis.isConservativeField_iff_isCirculationConservative`: the library's
  `ConvexAnalysis.IsConservativeField` is Definitions 1 and 2 plus local boundedness.

## Implementation notes

The integrand pairs `v` with `deriv γ t` in the order `⟪v, deriv γ t⟫` of the library's chain rule;
the real inner product is symmetric. As in `ConservativeField.lean`, curves are functions
`γ : ℝ → E` absolutely continuous on an interval, and `deriv γ t` is the derivative of `γ` at almost
every `t` in finite dimension. Integrability along loops is a separate field of the definition:
Lean's integral of a non-integrable function is `0`, while a Lebesgue integral equal to `0`, as in
Definition 1, is finite. Integrability includes measurability, which Bolte and Pauwels derive from
the closed graph [BoltePauwels2021, Lemma 1][BoltePauwels2021]; the closed graph is part of the
definition but no proof here uses it.

No measurable selection is needed. Integrability along any curve and the almost everywhere
equality of maximum and minimum come from the loop that runs along `γ` and back
([BoltePauwels2021, Remark 1][BoltePauwels2021]), built with `ConvexAnalysis.concatCurve` and
`ConvexAnalysis.AbsolutelyContinuousOnInterval.trans`. The chain rule follows from
`f (γ t) = f (γ 0) + ∫₀ᵗ max …` and Lebesgue's differentiation theorem
(`IntervalIntegrable.ae_hasDerivAt_integral`). For the local Lipschitz property, if `f` is not
Lipschitz near `x₀` there are `x k, y k` within `2⁻ᵏ` of `x₀` with
`|f (x k) - f (y k)| > 4ᵏ ‖x k - y k‖`; a Lipschitz curve that runs `⌈2⁻ᵏ / ‖x k - y k‖⌉` times from
`x k` to `y k` and back, for all `k`, has finite length, but `f` has infinite variation along it,
while `f ∘ γ` is absolutely continuous. The curve is obtained by Lipschitz extension
(`LipschitzOnWith.extend_finite_dimension`) from the times at which it reaches the points, so no
polygon has to be parametrized; this needs finite dimension.

Mathlib has absolutely continuous functions on intervals, Lebesgue's differentiation theorem and
Lipschitz extension into finite-dimensional spaces, but no lemma for absolute continuity on
adjacent intervals and no conservative fields; no open pull request covers them (searched on
2026-12-02 for "AbsolutelyContinuousOnInterval", "absolutely continuous concatenation",
"circulation", "conservative field"; the open PR #44098 adds a translation lemma).

## References

The numbers of results of [BoltePauwels2021] are those of the journal version.

* [J. Bolte, E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic
  gradient methods and deep learning*][BoltePauwels2021], Math. Program. 188 (2021),
  Definitions 1, 2, Lemmas 1, 2, Remarks 1, 3.
* [J. M. Borwein, W. B. Moors, X. Wang, *Generalized subdifferentials: a Baire categorical
  approach*][BorweinMoorsWang2001], Trans. Amer. Math. Soc. 353 (2001), Lemma 3.
* [J. Boman, *Differentiability of a function and of its compositions with functions of one
  variable*][Boman1967], Math. Scand. 20 (1967) (related: regularity from curves).
* [A. Kriegl, P. W. Michor, *The Convenient Setting of Global Analysis*][KrieglMichor1997], AMS,
  1997, Section 12 (related: the general curve lemma).

## Tags

conservative field, circulation, potential, path differentiable, absolutely continuous curve,
chain rule, locally Lipschitz, bounded variation
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace NNReal Pointwise

namespace ConvexAnalysis

/-! ### The integrands `max_{v ∈ D (γ t)} ⟪v, γ' t⟫` and `min_{v ∈ D (γ t)} ⟪v, γ' t⟫` -/

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : E → Set E}
  {γ γ₁ γ₂ : ℝ → E} {a b c d t : ℝ}

/-- The integrand `t ↦ max_{v ∈ D (γ t)} ⟪v, γ' t⟫` of [BoltePauwels2021, Definition 1]
[BoltePauwels2021], written `sSup`; for nonempty compact values it is a maximum. -/
noncomputable def maxPairing (D : E → Set E) (γ : ℝ → E) (t : ℝ) : ℝ :=
  sSup ((fun v ↦ ⟪v, deriv γ t⟫_ℝ) '' D (γ t))

/-- The integrand `t ↦ min_{v ∈ D (γ t)} ⟪v, γ' t⟫` of [BoltePauwels2021, Definition 1]
[BoltePauwels2021], written `sInf`; for nonempty compact values it is a minimum. -/
noncomputable def minPairing (D : E → Set E) (γ : ℝ → E) (t : ℝ) : ℝ :=
  sInf ((fun v ↦ ⟪v, deriv γ t⟫_ℝ) '' D (γ t))

/-- Scaling the direction scales the set of pairings. -/
private theorem image_inner_smul_right (S : Set E) (w : E) (c : ℝ) :
    (fun v ↦ ⟪v, c • w⟫_ℝ) '' S = c • ((fun v ↦ ⟪v, w⟫_ℝ) '' S) := by
  rw [← Set.image_smul, Set.image_image]
  simp only [real_inner_smul_right, smul_eq_mul]

/-- The derivative of an affine reparametrization, at every point. -/
private theorem deriv_comp_mul_add_const (γ : ℝ → E) (c d t : ℝ) :
    deriv (fun s ↦ γ (c * s + d)) t = c • deriv γ (c * t + d) := by
  have h := deriv_comp_mul_left c (fun u ↦ γ (u + d)) t
  simpa only [deriv_comp_add_const] using h

/-- The integrand after an increasing affine reparametrization. -/
theorem maxPairing_comp_mul_add (hc : 0 ≤ c) :
    maxPairing D (fun s ↦ γ (c * s + d)) t = c * maxPairing D γ (c * t + d) := by
  simp only [maxPairing, deriv_comp_mul_add_const, image_inner_smul_right]
  rw [Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- The integrand after a decreasing affine reparametrization: maximum and minimum swap. -/
theorem maxPairing_comp_mul_add_of_nonpos (hc : c ≤ 0) :
    maxPairing D (fun s ↦ γ (c * s + d)) t = c * minPairing D γ (c * t + d) := by
  simp only [maxPairing, minPairing, deriv_comp_mul_add_const, image_inner_smul_right]
  rw [Real.sSup_smul_of_nonpos hc, smul_eq_mul]

/-- The lower integrand after an increasing affine reparametrization. -/
theorem minPairing_comp_mul_add (hc : 0 ≤ c) :
    minPairing D (fun s ↦ γ (c * s + d)) t = c * minPairing D γ (c * t + d) := by
  simp only [minPairing, deriv_comp_mul_add_const, image_inner_smul_right]
  rw [Real.sInf_smul_of_nonneg hc, smul_eq_mul]

/-- The integrand along the reversed curve `s ↦ γ (1 - s)`. -/
theorem maxPairing_comp_one_sub :
    maxPairing D (fun s ↦ γ (1 - s)) t = -minPairing D γ (1 - t) := by
  have e : (fun s ↦ γ (1 - s)) = fun s ↦ γ (-1 * s + 1) := by
    ext s
    ring_nf
  rw [e, maxPairing_comp_mul_add_of_nonpos (by norm_num)]
  ring_nf

/-- The integrand depends only on the germ of the curve. -/
theorem maxPairing_congr (h : γ₁ =ᶠ[𝓝 t] γ₂) : maxPairing D γ₁ t = maxPairing D γ₂ t := by
  simp only [maxPairing, h.deriv_eq, h.eq_of_nhds]

/-- For compact values the set of pairings is bounded. -/
theorem isBounded_image_inner {S : Set E} (hS : IsCompact S) (w : E) :
    Bornology.IsBounded ((fun v ↦ ⟪v, w⟫_ℝ) '' S) :=
  (hS.image (continuous_id.inner continuous_const)).isBounded

/-- For compact values every pairing lies between the two integrands. -/
theorem minPairing_le_inner (hc : IsCompact (D (γ t))) {v : E} (hv : v ∈ D (γ t)) :
    minPairing D γ t ≤ ⟪v, deriv γ t⟫_ℝ :=
  csInf_le (isBounded_image_inner hc _).bddBelow (mem_image_of_mem _ hv)

/-- For compact values every pairing lies between the two integrands. -/
theorem inner_le_maxPairing (hc : IsCompact (D (γ t))) {v : E} (hv : v ∈ D (γ t)) :
    ⟪v, deriv γ t⟫_ℝ ≤ maxPairing D γ t :=
  le_csSup (isBounded_image_inner hc _).bddAbove (mem_image_of_mem _ hv)

/-- For nonempty compact values the minimum is at most the maximum. -/
theorem minPairing_le_maxPairing (hne : (D (γ t)).Nonempty) (hc : IsCompact (D (γ t))) :
    minPairing D γ t ≤ maxPairing D γ t := by
  obtain ⟨v, hv⟩ := hne
  exact (minPairing_le_inner hc hv).trans (inner_le_maxPairing hc hv)

/-- If every pairing equals `r`, both integrands equal `r`. -/
theorem maxPairing_eq_of_forall (hne : (D (γ t)).Nonempty) {r : ℝ}
    (h : ∀ v ∈ D (γ t), ⟪v, deriv γ t⟫_ℝ = r) : maxPairing D γ t = r := by
  have : (fun v ↦ ⟪v, deriv γ t⟫_ℝ) '' D (γ t) = {r} :=
    eq_singleton_iff_nonempty_unique_mem.2 ⟨hne.image _, by rintro _ ⟨v, hv, rfl⟩; exact h v hv⟩
  rw [maxPairing, this, csSup_singleton]

/-- Along a constant curve the integrand is `0`. -/
theorem maxPairing_const {x : E} (hne : (D x).Nonempty) (t : ℝ) :
    maxPairing D (fun _ ↦ x) t = 0 :=
  maxPairing_eq_of_forall hne fun v _ ↦ by simp

end Pairing

/-! ### Change of variables -/

section ChangeOfVariables

variable {g : ℝ → ℝ} {a b c d : ℝ}

/-- Interval integrability under an affine change of variables. -/
private theorem intervalIntegrable_comp_mul_add_iff (hc : c ≠ 0) :
    IntervalIntegrable (fun s ↦ g (c * s + d)) volume a b ↔
      IntervalIntegrable g volume (c * a + d) (c * b + d) := by
  have h1 := IntervalIntegrable.comp_mul_left_iff (f := fun u ↦ g (u + d)) (a := c * a)
    (b := c * b) hc
  rw [mul_div_cancel_left₀ _ hc, mul_div_cancel_left₀ _ hc] at h1
  rw [h1, IntervalIntegrable.comp_add_right_iff]

/-- Interval integrability is not changed by a nonzero factor. -/
private theorem intervalIntegrable_const_mul_iff (hc : c ≠ 0) :
    IntervalIntegrable (fun s ↦ c * g s) volume a b ↔ IntervalIntegrable g volume a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul c⟩
  have := h.const_mul c⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using this

/-- Interval integrability of `s ↦ c * g (c * s + d)` on `[0, 1]`. -/
private theorem intervalIntegrable_mul_comp_mul_add_iff (hc : c ≠ 0) :
    IntervalIntegrable (fun s ↦ c * g (c * s + d)) volume 0 1 ↔
      IntervalIntegrable g volume d (c + d) := by
  rw [intervalIntegrable_const_mul_iff hc, intervalIntegrable_comp_mul_add_iff hc, mul_zero,
    zero_add, mul_one]

/-- The integral of `s ↦ c * g (c * s + d)` over `[0, 1]`. -/
private theorem integral_mul_comp_mul_add (hc : c ≠ 0) :
    ∫ s in (0 : ℝ)..1, c * g (c * s + d) = ∫ t in d..(c + d), g t := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add _ hc,
    mul_zero, zero_add, mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

end ChangeOfVariables

/-! ### Concatenation of curves -/

section Concat

variable {X : Type*} {γ₁ γ₂ : ℝ → X}

/-- The concatenation of two curves on `[0, 1]`, each run at double speed. -/
noncomputable def concatCurve (γ₁ γ₂ : ℝ → X) (s : ℝ) : X :=
  if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)

/-- The concatenation starts where the first curve starts. -/
@[simp] theorem concatCurve_zero : concatCurve γ₁ γ₂ 0 = γ₁ 0 := by
  simp [concatCurve]

/-- The concatenation ends where the second curve ends. -/
theorem concatCurve_one : concatCurve γ₁ γ₂ 1 = γ₂ 1 := by
  norm_num [concatCurve]

/-- On `[0, 1/2]` the concatenation runs along the first curve. -/
theorem concatCurve_eqOn_left :
    EqOn (concatCurve γ₁ γ₂) (fun s ↦ γ₁ (2 * s + 0)) (Iic (1 / 2)) := fun s hs ↦ by
  have hs' : s ≤ 1 / 2 := hs
  simp only [concatCurve, hs', ↓reduceIte, add_zero]

/-- On `[1/2, 1]` the concatenation runs along the second curve, if the curves meet. -/
theorem concatCurve_eqOn_right (h : γ₁ 1 = γ₂ 0) :
    EqOn (concatCurve γ₁ γ₂) (fun s ↦ γ₂ (2 * s + -1)) (Ici (1 / 2)) := fun s hs ↦ by
  simp only [concatCurve]
  split_ifs with h'
  · have : s = 1 / 2 := le_antisymm h' hs
    subst this
    norm_num [h]
  · rw [← sub_eq_add_neg]

/-- The concatenation of two absolutely continuous curves is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_concatCurve [PseudoMetricSpace X]
    (h₁ : AbsolutelyContinuousOnInterval γ₁ 0 1) (h₂ : AbsolutelyContinuousOnInterval γ₂ 0 1)
    (h : γ₁ 1 = γ₂ 0) : AbsolutelyContinuousOnInterval (concatCurve γ₁ γ₂) 0 1 := by
  have l : AbsolutelyContinuousOnInterval (concatCurve γ₁ γ₂) 0 (1 / 2) := by
    refine (AbsolutelyContinuousOnInterval.comp_mul_add (c := 2) (d := 0) two_ne_zero ?_).congr
      (concatCurve_eqOn_left.symm.mono ?_)
    · convert h₁ using 1 <;> norm_num
    · rw [uIcc_of_le (by norm_num)]
      exact Icc_subset_Iic_self
  have r : AbsolutelyContinuousOnInterval (concatCurve γ₁ γ₂) (1 / 2) 1 := by
    refine (AbsolutelyContinuousOnInterval.comp_mul_add (c := 2) (d := -1) two_ne_zero ?_).congr
      ((concatCurve_eqOn_right h).symm.mono ?_)
    · convert h₂ using 1 <;> norm_num
    · rw [uIcc_of_le (by norm_num)]
      exact Icc_subset_Ici_self
  exact AbsolutelyContinuousOnInterval.trans l r

end Concat

section ConcatPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : E → Set E}
  {γ γ₁ γ₂ : ℝ → E} {t : ℝ}

/-- The integrand of a concatenation on `(0, 1/2)`. -/
theorem maxPairing_concatCurve_of_lt (ht : t < 1 / 2) :
    maxPairing D (concatCurve γ₁ γ₂) t = 2 * maxPairing D γ₁ (2 * t) := by
  have h : concatCurve γ₁ γ₂ =ᶠ[𝓝 t] fun s ↦ γ₁ (2 * s + 0) :=
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ concatCurve_eqOn_left (le_of_lt hs)
  rw [maxPairing_congr h, maxPairing_comp_mul_add zero_le_two, add_zero]

/-- The integrand of a concatenation on `(1/2, 1)`. -/
theorem maxPairing_concatCurve_of_gt (ht : 1 / 2 < t) :
    maxPairing D (concatCurve γ₁ γ₂) t = 2 * maxPairing D γ₂ (2 * t - 1) := by
  have h : concatCurve γ₁ γ₂ =ᶠ[𝓝 t] fun s ↦ γ₂ (2 * s + -1) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
      have hs' : ¬s ≤ 1 / 2 := not_le.2 hs
      simp only [concatCurve, hs', ↓reduceIte, sub_eq_add_neg]
  rw [maxPairing_congr h, maxPairing_comp_mul_add zero_le_two, sub_eq_add_neg]

private theorem intervalIntegrable_concatCurve_left_iff :
    IntervalIntegrable (maxPairing D (concatCurve γ₁ γ₂)) volume 0 (1 / 2) ↔
      IntervalIntegrable (maxPairing D γ₁) volume 0 1 := by
  rw [intervalIntegrable_congr_uIoo (g := fun s ↦ 2 * maxPairing D γ₁ (2 * s + 0)) ?_,
    intervalIntegrable_const_mul_iff two_ne_zero, intervalIntegrable_comp_mul_add_iff two_ne_zero]
  · norm_num
  intro s hs
  rw [uIoo_of_le (by norm_num)] at hs
  simp only [maxPairing_concatCurve_of_lt hs.2, add_zero]

private theorem intervalIntegrable_concatCurve_right_iff :
    IntervalIntegrable (maxPairing D (concatCurve γ₁ γ₂)) volume (1 / 2) 1 ↔
      IntervalIntegrable (maxPairing D γ₂) volume 0 1 := by
  rw [intervalIntegrable_congr_uIoo (g := fun s ↦ 2 * maxPairing D γ₂ (2 * s + -1)) ?_,
    intervalIntegrable_const_mul_iff two_ne_zero, intervalIntegrable_comp_mul_add_iff two_ne_zero]
  · norm_num
  intro s hs
  rw [uIoo_of_le (by norm_num)] at hs
  simp only [maxPairing_concatCurve_of_gt hs.1, sub_eq_add_neg]

private theorem half_mem_uIcc : (1 / 2 : ℝ) ∈ uIcc 0 1 := by
  rw [uIcc_of_le zero_le_one]
  constructor <;> norm_num

/-- The integrand of a concatenation is integrable if and only if those of the two curves are. -/
theorem intervalIntegrable_maxPairing_concatCurve_iff :
    IntervalIntegrable (maxPairing D (concatCurve γ₁ γ₂)) volume 0 1 ↔
      IntervalIntegrable (maxPairing D γ₁) volume 0 1 ∧
        IntervalIntegrable (maxPairing D γ₂) volume 0 1 := by
  constructor
  · intro h
    exact ⟨intervalIntegrable_concatCurve_left_iff.1
      (h.mono_set (uIcc_subset_uIcc left_mem_uIcc half_mem_uIcc)),
      intervalIntegrable_concatCurve_right_iff.1
      (h.mono_set (uIcc_subset_uIcc half_mem_uIcc right_mem_uIcc))⟩
  · rintro ⟨h₁, h₂⟩
    exact (intervalIntegrable_concatCurve_left_iff.2 h₁).trans
      (intervalIntegrable_concatCurve_right_iff.2 h₂)

/-- The integral along a concatenation is the sum of the integrals. -/
theorem integral_maxPairing_concatCurve (h₁ : IntervalIntegrable (maxPairing D γ₁) volume 0 1)
    (h₂ : IntervalIntegrable (maxPairing D γ₂) volume 0 1) :
    ∫ t in (0 : ℝ)..1, maxPairing D (concatCurve γ₁ γ₂) t =
      (∫ t in (0 : ℝ)..1, maxPairing D γ₁ t) + ∫ t in (0 : ℝ)..1, maxPairing D γ₂ t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (intervalIntegrable_concatCurve_left_iff.2 h₁) (intervalIntegrable_concatCurve_right_iff.2 h₂)]
  congr 1
  · rw [intervalIntegral.integral_congr_uIoo (g := fun s ↦ 2 * maxPairing D γ₁ (2 * s + 0))]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add _
        two_ne_zero, show (2 : ℝ) * 0 + 0 = 0 by norm_num, show (2 : ℝ) * (1 / 2) + 0 = 1 by
        norm_num, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    · intro s hs
      rw [uIoo_of_le (by norm_num)] at hs
      simp only [maxPairing_concatCurve_of_lt hs.2, add_zero]
  · rw [intervalIntegral.integral_congr_uIoo (g := fun s ↦ 2 * maxPairing D γ₂ (2 * s + -1))]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add _
        two_ne_zero, show (2 : ℝ) * (1 / 2) + -1 = 0 by norm_num, show (2 : ℝ) * 1 + -1 = 1 by
        norm_num, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    · intro s hs
      rw [uIoo_of_le (by norm_num)] at hs
      simp only [maxPairing_concatCurve_of_gt hs.1, sub_eq_add_neg]

/-- The integrand along the reversed curve is integrable if and only if the lower integrand along
the curve is. -/
theorem intervalIntegrable_maxPairing_comp_one_sub_iff :
    IntervalIntegrable (maxPairing D (fun s ↦ γ (1 - s))) volume 0 1 ↔
      IntervalIntegrable (minPairing D γ) volume 0 1 := by
  rw [show maxPairing D (fun s ↦ γ (1 - s)) = fun t ↦ -1 * minPairing D γ (1 - t) from
    funext fun t ↦ by rw [maxPairing_comp_one_sub]; ring, intervalIntegrable_const_mul_iff
    (by norm_num)]
  have := IntervalIntegrable.comp_sub_left_iff (f := minPairing D γ) (a := 1) (b := 0) 1
  norm_num at this
  rw [this]
  exact ⟨IntervalIntegrable.symm, IntervalIntegrable.symm⟩

/-- The integral along the reversed curve. -/
theorem integral_maxPairing_comp_one_sub :
    ∫ t in (0 : ℝ)..1, maxPairing D (fun s ↦ γ (1 - s)) t =
      -∫ t in (0 : ℝ)..1, minPairing D γ t := by
  simp only [maxPairing_comp_one_sub, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun t ↦ minPairing D γ t)]
  norm_num

end ConcatPairing

/-! ### The definition by circulations -/

section Circulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : E → Set E}
  {f g : E → ℝ} {γ γ₁ γ₂ : ℝ → E} {a b : ℝ}

/-- A **conservative field in the sense of circulations** [BoltePauwels2021, Definition 1]
[BoltePauwels2021]: `D` has a closed graph and nonempty compact values, and along every absolutely
continuous loop `γ : [0, 1] → E` the circulation `∫₀¹ max_{v ∈ D (γ t)} ⟪v, γ' t⟫ dt` is a Lebesgue
integral equal to `0`. Integrability is a separate field: Lean's integral of a non-integrable
function is `0`. Local boundedness is not assumed; `ConvexAnalysis.IsConservativeField` adds it
(`ConvexAnalysis.isConservativeField_iff_isCirculationConservative`). -/
structure IsCirculationConservative (D : E → Set E) : Prop where
  /-- The values are nonempty. -/
  nonempty : ∀ x, (D x).Nonempty
  /-- The values are compact. -/
  isCompact : ∀ x, IsCompact (D x)
  /-- The graph is closed. -/
  isClosed_graph : IsClosed {p : E × E | p.2 ∈ D p.1}
  /-- Along loops the integrand is integrable. -/
  intervalIntegrable : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 → γ 0 = γ 1 →
    IntervalIntegrable (maxPairing D γ) volume 0 1
  /-- The circulation along loops vanishes. -/
  integral_eq_zero : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 → γ 0 = γ 1 →
    ∫ t in (0 : ℝ)..1, maxPairing D γ t = 0

/-- `f` is a **potential** of `D` [BoltePauwels2021, Definition 2, (2)][BoltePauwels2021]:
`f x = f 0 + ∫₀¹ max_{v ∈ D (γ t)} ⟪v, γ' t⟫ dt` for every absolutely continuous `γ` from `0` to
`x`. As in Definition 2, this is meant for a circulation-conservative `D`: for other `D` the
integral of a non-integrable integrand is `0` in Lean, and the condition says little. For a
circulation-conservative `D` a potential exists and is unique up to a constant
(`ConvexAnalysis.IsCirculationConservative.exists_isCirculationPotential`,
`ConvexAnalysis.IsCirculationPotential.sub_eq_sub`). -/
def IsCirculationPotential (D : E → Set E) (f : E → ℝ) : Prop :=
  ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 → γ 0 = 0 →
    f (γ 1) = f 0 + ∫ t in (0 : ℝ)..1, maxPairing D γ t

namespace IsCirculationConservative

/-- Along a curve on `[0, 1]` both integrands are integrable and have the same integral. -/
private theorem unit (h : IsCirculationConservative D) (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    IntervalIntegrable (maxPairing D γ) volume 0 1 ∧
      IntervalIntegrable (minPairing D γ) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, maxPairing D γ t = ∫ t in (0 : ℝ)..1, minPairing D γ t := by
  have hr := AbsolutelyContinuousOnInterval.comp_one_sub hγ
  have hl := absolutelyContinuousOnInterval_concatCurve hγ hr (by simp)
  have hloop : concatCurve γ (fun s ↦ γ (1 - s)) 0 = concatCurve γ (fun s ↦ γ (1 - s)) 1 := by
    simp [concatCurve_one]
  have hi := intervalIntegrable_maxPairing_concatCurve_iff.1 (h.intervalIntegrable _ hl hloop)
  have h0 := h.integral_eq_zero _ hl hloop
  rw [integral_maxPairing_concatCurve hi.1 hi.2, integral_maxPairing_comp_one_sub] at h0
  exact ⟨hi.1, intervalIntegrable_maxPairing_comp_one_sub_iff.1 hi.2, by linarith⟩

/-- Along a curve on `[a, b]` with `a ≤ b` both integrands are integrable and have the same
integral. -/
private theorem of_le (h : IsCirculationConservative D)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b) :
    IntervalIntegrable (maxPairing D γ) volume a b ∧
      IntervalIntegrable (minPairing D γ) volume a b ∧
      ∫ t in a..b, maxPairing D γ t = ∫ t in a..b, minPairing D γ t := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  set c := b - a with hc
  have hc0 : c ≠ 0 := (sub_pos.2 hab).ne'
  have e : c + a = b := by rw [hc]; ring
  have hγ' : AbsolutelyContinuousOnInterval (fun s ↦ γ (c * s + a)) 0 1 :=
    AbsolutelyContinuousOnInterval.comp_mul_add hc0 (by simpa [e] using hγ)
  obtain ⟨h1, h2, h3⟩ := h.unit hγ'
  have emax : maxPairing D (fun s ↦ γ (c * s + a)) = fun s ↦ c * maxPairing D γ (c * s + a) :=
    funext fun s ↦ maxPairing_comp_mul_add (sub_pos.2 hab).le
  have emin : minPairing D (fun s ↦ γ (c * s + a)) = fun s ↦ c * minPairing D γ (c * s + a) :=
    funext fun s ↦ minPairing_comp_mul_add (sub_pos.2 hab).le
  rw [emax, intervalIntegrable_mul_comp_mul_add_iff hc0, e] at h1
  rw [emin, intervalIntegrable_mul_comp_mul_add_iff hc0, e] at h2
  rw [emax, emin, integral_mul_comp_mul_add hc0, integral_mul_comp_mul_add hc0, e] at h3
  exact ⟨h1, h2, h3⟩

/-- Along a curve on `[a, b]` both integrands are integrable and have the same integral. -/
private theorem interval (h : IsCirculationConservative D)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IntervalIntegrable (maxPairing D γ) volume a b ∧
      IntervalIntegrable (minPairing D γ) volume a b ∧
      ∫ t in a..b, maxPairing D γ t = ∫ t in a..b, minPairing D γ t := by
  rcases le_total a b with hab | hab
  · exact h.of_le hγ hab
  · obtain ⟨h1, h2, h3⟩ := h.of_le hγ.symm hab
    refine ⟨h1.symm, h2.symm, ?_⟩
    rw [intervalIntegral.integral_symm, h3, ← intervalIntegral.integral_symm]

/-- **Integrability along every curve**: along every absolutely continuous curve the integrand
`max_{v ∈ D (γ t)} ⟪v, γ' t⟫` is integrable, not only along loops. This is implicit in
[BoltePauwels2021, Remark 3 (a)][BoltePauwels2021]. -/
theorem intervalIntegrable_maxPairing (h : IsCirculationConservative D)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IntervalIntegrable (maxPairing D γ) volume a b :=
  (h.interval hγ).1

/-- The lower integrand `min_{v ∈ D (γ t)} ⟪v, γ' t⟫` is integrable along every curve. -/
theorem intervalIntegrable_minPairing (h : IsCirculationConservative D)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IntervalIntegrable (minPairing D γ) volume a b :=
  (h.interval hγ).2.1

/-- **Maximum and minimum agree almost everywhere**: along every absolutely continuous curve, for
almost every `t`, all pairings `⟪v, γ' t⟫` with `v ∈ D (γ t)` coincide. This extends
[BoltePauwels2021, Remark 1][BoltePauwels2021] from loops to all curves. -/
theorem ae_maxPairing_eq_minPairing (h : IsCirculationConservative D)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∀ᵐ t, t ∈ uIoc a b → maxPairing D γ t = minPairing D γ t := by
  obtain ⟨h1, h2, h3⟩ := h.interval hγ
  have hz : ∫ t in a..b, (maxPairing D γ t - minPairing D γ t) = 0 := by
    rw [intervalIntegral.integral_sub h1 h2, h3, sub_self]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b ∪ Ioc b a)]
      fun t ↦ maxPairing D γ t - minPairing D γ t :=
    Eventually.of_forall fun t ↦ sub_nonneg.2
      (minPairing_le_maxPairing (h.nonempty _) (h.isCompact _))
  have := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn (h1.sub h2)).1 hz
  rw [← uIoc_eq_union, Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc] at this
  filter_upwards [this] with t ht hmem
  exact sub_eq_zero.1 (ht hmem)

/-- **The circulation depends only on the endpoints** [BoltePauwels2021, Remark 3 (a)]
[BoltePauwels2021]. -/
theorem integral_maxPairing_eq (h : IsCirculationConservative D)
    (h₁ : AbsolutelyContinuousOnInterval γ₁ 0 1) (h₂ : AbsolutelyContinuousOnInterval γ₂ 0 1)
    (h0 : γ₁ 0 = γ₂ 0) (h1 : γ₁ 1 = γ₂ 1) :
    ∫ t in (0 : ℝ)..1, maxPairing D γ₁ t = ∫ t in (0 : ℝ)..1, maxPairing D γ₂ t := by
  have hr := AbsolutelyContinuousOnInterval.comp_one_sub h₂
  have hl := absolutelyContinuousOnInterval_concatCurve h₁ hr (by simp [h1])
  have hloop : concatCurve γ₁ (fun s ↦ γ₂ (1 - s)) 0 = concatCurve γ₁ (fun s ↦ γ₂ (1 - s)) 1 := by
    simp [concatCurve_one, h0]
  have hi := intervalIntegrable_maxPairing_concatCurve_iff.1 (h.intervalIntegrable _ hl hloop)
  have hz := h.integral_eq_zero _ hl hloop
  rw [integral_maxPairing_concatCurve hi.1 hi.2, integral_maxPairing_comp_one_sub,
    ← (h.unit h₂).2.2] at hz
  linarith

/-- **Existence of a potential** [BoltePauwels2021, Definition 2][BoltePauwels2021]: the integral
along segments from `0` is a potential. -/
theorem exists_isCirculationPotential (h : IsCirculationConservative D) :
    ∃ f, IsCirculationPotential D f := by
  set F : E → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, maxPairing D (fun s : ℝ ↦ (0 : E) + s • x) t
  have hF0 : F 0 = 0 := by
    have e0 : (fun s : ℝ ↦ (0 : E) + s • (0 : E)) = fun _ ↦ 0 := by ext; simp
    simp only [F, e0, maxPairing_const (h.nonempty 0), intervalIntegral.integral_zero]
  refine ⟨F, fun γ hγ hγ0 ↦ ?_⟩
  rw [hF0, zero_add]
  exact h.integral_maxPairing_eq (absolutelyContinuousOnInterval_add_smul _ _ 0 1) hγ
    (by simp [hγ0]) (by simp)

end IsCirculationConservative

namespace IsCirculationPotential

/-- **The potential along curves on `[0, 1]`**. -/
private theorem sub_eq_integral_unit (hD : IsCirculationConservative D)
    (hf : IsCirculationPotential D f) (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    f (γ 1) - f (γ 0) = ∫ t in (0 : ℝ)..1, maxPairing D γ t := by
  set σ : ℝ → E := fun s ↦ (0 : E) + s • γ 0
  have hσ : AbsolutelyContinuousOnInterval σ 0 1 := absolutelyContinuousOnInterval_add_smul _ _ 0 1
  have hμ := absolutelyContinuousOnInterval_concatCurve hσ hγ (by simp [σ])
  have h1 := hf _ hμ (by simp [σ])
  have h2 := hf σ hσ (by simp [σ])
  rw [concatCurve_one, integral_maxPairing_concatCurve (hD.intervalIntegrable_maxPairing hσ)
    (hD.intervalIntegrable_maxPairing hγ)] at h1
  simp only [σ, one_smul, zero_add] at h1 h2
  rw [h1, h2]
  ring

/-- **The potential along every curve** [BoltePauwels2021, Definition 2, Remark 3 (a)]
[BoltePauwels2021]: `f (γ b) - f (γ a) = ∫_a^b max_{v ∈ D (γ t)} ⟪v, γ' t⟫ dt` for every absolutely
continuous `γ` on `[a, b]`. -/
theorem sub_eq_integral (hD : IsCirculationConservative D) (hf : IsCirculationPotential D f)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    f (γ b) - f (γ a) = ∫ t in a..b, maxPairing D γ t := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, ← this hγ.symm (le_of_not_ge hab)]
    ring
  rcases hab.eq_or_lt with rfl | hab
  · simp
  set c := b - a with hc
  have hc0 : c ≠ 0 := (sub_pos.2 hab).ne'
  have e : c + a = b := by rw [hc]; ring
  have hγ' : AbsolutelyContinuousOnInterval (fun s ↦ γ (c * s + a)) 0 1 :=
    AbsolutelyContinuousOnInterval.comp_mul_add hc0 (by simpa [e] using hγ)
  have h := hf.sub_eq_integral_unit hD hγ'
  have emax : maxPairing D (fun s ↦ γ (c * s + a)) = fun s ↦ c * maxPairing D γ (c * s + a) :=
    funext fun s ↦ maxPairing_comp_mul_add (sub_pos.2 hab).le
  rw [emax, integral_mul_comp_mul_add hc0, e] at h
  simpa [e] using h

/-- **The potential is unique up to a constant** [BoltePauwels2021, Definition 2]
[BoltePauwels2021]. -/
theorem sub_eq_sub (hD : IsCirculationConservative D) (hf : IsCirculationPotential D f)
    (hg : IsCirculationPotential D g) (x y : E) : f y - g y = f x - g x := by
  have hγ := absolutelyContinuousOnInterval_add_smul x (y - x) 0 1
  have h1 := hf.sub_eq_integral hD hγ
  have h2 := hg.sub_eq_integral hD hγ
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h1 h2
  linarith

/-- Along an absolutely continuous curve, `f ∘ γ` is the indefinite integral of the integrand. -/
theorem comp_eq_add_integral (hD : IsCirculationConservative D) (hf : IsCirculationPotential D f)
    (hγ : AbsolutelyContinuousOnInterval γ a b) {t : ℝ} (ht : t ∈ uIcc a b) :
    f (γ t) = f (γ a) + ∫ s in a..t, maxPairing D γ s := by
  rw [← hf.sub_eq_integral hD (hγ.mono (uIcc_subset_uIcc left_mem_uIcc ht))]
  ring

/-- Along an absolutely continuous curve, `f ∘ γ` is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_comp (hD : IsCirculationConservative D)
    (hf : IsCirculationPotential D f) (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (f ∘ γ) a b := by
  have h := (hD.intervalIntegrable_maxPairing hγ).absolutelyContinuousOnInterval_intervalIntegral
    (left_mem_uIcc (a := a) (b := b))
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f (γ a)) a b :=
    (LipschitzWith.const (f (γ a))).lipschitzOnWith.absolutelyContinuousOnInterval
  exact (hc.add h).congr fun t ht ↦ (hf.comp_eq_add_integral hD hγ ht).symm

/-- **The chain rule** [BoltePauwels2021, Lemma 2][BoltePauwels2021], for circulation-conservative
fields: along every absolutely continuous curve, for almost every `t`, `(f ∘ γ)'(t) = ⟪v, γ' t⟫`
for every `v ∈ D (γ t)`. Local boundedness, a hypothesis of Lemma 2, is not needed. -/
theorem hasDerivAt_comp (hD : IsCirculationConservative D) (hf : IsCirculationPotential D f)
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → ∀ v ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪v, deriv γ t⟫_ℝ t := by
  have hi := hD.intervalIntegrable_maxPairing hγ
  have h01 : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ 1 := by
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h0, h1] with t ht0 ht1 using ⟨ht0, ht1⟩
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hi, hD.ae_maxPairing_eq_minPairing hγ,
    h01] with t hd heq ⟨ht0, ht1⟩ hmem v hv
  have hmem' : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hmem.1 (Ne.symm ht0), lt_of_le_of_ne hmem.2 ht1⟩
  have hu : t ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact hmem
  have hd' := (hd hu 0 left_mem_uIcc).const_add (f (γ 0))
  have hev : (fun s ↦ f (γ 0) + ∫ u in (0 : ℝ)..s, maxPairing D γ u) =ᶠ[𝓝 t] f ∘ γ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hmem'.1 hmem'.2) fun s hs ↦
      (hf.comp_eq_add_integral hD hγ
        (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hs)).symm
  have hval : ⟪v, deriv γ t⟫_ℝ = maxPairing D γ t := by
    have hu' : t ∈ uIoc (0 : ℝ) 1 := by rw [uIoc_of_le zero_le_one]; exact ⟨hmem'.1, hmem.2⟩
    exact le_antisymm (inner_le_maxPairing (hD.isCompact _) hv)
      ((heq hu').le.trans (minPairing_le_inner (hD.isCompact _) hv))
  rw [hval]
  exact hd'.congr_of_eventuallyEq hev.symm

end IsCirculationPotential

/-- **The chain rule implies vanishing circulations** [BoltePauwels2021, Lemma 2][BoltePauwels2021]:
if `D` has a closed graph and nonempty compact values, `f` is locally Lipschitz, and along every
absolutely continuous curve `(f ∘ γ)'(t) = ⟪v, γ' t⟫` for almost every `t` and all
`v ∈ D (γ t)`, then `D` is conservative in the sense of circulations with potential `f`. Local
boundedness, a hypothesis of Lemma 2, is not needed. -/
theorem isCirculationConservative_of_hasDerivAt_comp (hne : ∀ x, (D x).Nonempty)
    (hcpt : ∀ x, IsCompact (D x)) (hcl : IsClosed {p : E × E | p.2 ∈ D p.1})
    (hf : LocallyLipschitz f)
    (hchain : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 →
      ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → ∀ v ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪v, deriv γ t⟫_ℝ t) :
    IsCirculationConservative D ∧ IsCirculationPotential D f := by
  have key : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 →
      IntervalIntegrable (maxPairing D γ) volume 0 1 ∧
        ∫ t in (0 : ℝ)..1, maxPairing D γ t = f (γ 1) - f (γ 0) := by
    intro γ hγ
    have hfγ := LocallyLipschitz.comp_absolutelyContinuousOnInterval hf hγ
    have hae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → deriv (f ∘ γ) t = maxPairing D γ t := by
      filter_upwards [hchain γ hγ] with t ht hmem
      rw [uIoc_of_le zero_le_one] at hmem
      have hmem' : t ∈ Icc (0 : ℝ) 1 := ⟨hmem.1.le, hmem.2⟩
      rw [maxPairing_eq_of_forall (hne _) (r := deriv (f ∘ γ) t) fun v hv ↦
        (ht hmem' v hv).deriv.symm]
    refine ⟨hfγ.intervalIntegrable_deriv.congr_ae ?_, ?_⟩
    · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact hae
    · rw [← intervalIntegral.integral_congr_ae hae]
      exact hfγ.integral_deriv_eq_sub
  refine ⟨⟨hne, hcpt, hcl, fun γ hγ _ ↦ (key γ hγ).1, fun γ hγ hloop ↦ ?_⟩, fun γ hγ hγ0 ↦ ?_⟩
  · rw [(key γ hγ).2, hloop, sub_self]
  · rw [(key γ hγ).2, hγ0]
    ring

end Circulation

/-! ### Potentials are locally Lipschitz -/

section LocallyLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **A Lipschitz curve through a sequence of points of finite length**: if the polygon through
`p 0, p 1, …` has length at most `S`, a Lipschitz curve passes through the points `p j` at
increasing times `τ j ∈ [0, 1]`. The curve is a Lipschitz extension
(`LipschitzOnWith.extend_finite_dimension`) of `τ j ↦ p j`, with `τ j` proportional to the length
of the polygon up to `p j`. -/
theorem exists_lipschitzWith_comp_eq (p : ℕ → E) {S : ℝ}
    (hS : ∀ N, ∑ l ∈ Finset.range N, dist (p l) (p (l + 1)) ≤ S) :
    ∃ γ : ℝ → E, ∃ K, LipschitzWith K γ ∧ ∃ τ : ℕ → ℝ, Monotone τ ∧
      (∀ j, τ j ∈ Icc (0 : ℝ) 1) ∧ ∀ j, γ (τ j) = p j := by
  classical
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  set L : ℕ → ℝ := fun j ↦ ∑ l ∈ Finset.range j, dist (p l) (p (l + 1))
  set τ : ℕ → ℝ := fun j ↦ L j / (S + 1)
  have hS1 : 0 < S + 1 := by linarith [hS 0, show ∑ l ∈ Finset.range 0, dist (p l) (p (l + 1)) = 0
    from Finset.sum_range_zero _]
  have hL : Monotone L := monotone_nat_of_le_succ fun j ↦ by
    simp only [L, Finset.sum_range_succ]
    linarith [dist_nonneg (x := p j) (y := p (j + 1))]
  have hmono : Monotone τ := fun i j hij ↦ div_le_div_of_nonneg_right (hL hij) hS1.le
  have hτ : ∀ j, τ j ∈ Icc (0 : ℝ) 1 := fun j ↦
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) hS1.le,
      (div_le_one hS1).2 ((hS j).trans (by linarith))⟩
  have hdist : ∀ i j, i ≤ j → dist (p i) (p j) ≤ (S + 1) * (τ j - τ i) := by
    intro i j hij
    have e : (S + 1) * (τ j - τ i) = L j - L i := by
      simp only [τ]
      field_simp
    rw [e, ← Finset.sum_Ico_eq_sub _ hij]
    exact dist_le_Ico_sum_dist p hij
  have hdist' : ∀ i j, dist (p i) (p j) ≤ (S + 1) * dist (τ i) (τ j) := by
    intro i j
    rcases le_total i j with hij | hij
    · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono hij))]
      exact hdist i j hij
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono hij)), dist_comm]
      exact hdist j i hij
  have hpeq : ∀ i j, τ i = τ j → p i = p j := fun i j h ↦
    dist_le_zero.1 ((hdist' i j).trans (by rw [h, dist_self, mul_zero]))
  let g₀ : ℝ → E := fun t ↦ if h : ∃ j, τ j = t then p (Nat.find h) else 0
  have hg₀ : ∀ j, g₀ (τ j) = p j := fun j ↦ by
    have h : ∃ i, τ i = τ j := ⟨j, rfl⟩
    simp only [g₀, h, ↓reduceDIte]
    exact hpeq _ _ (Nat.find_spec h)
  have hlip : LipschitzOnWith (S + 1).toNNReal g₀ (range τ) := by
    refine LipschitzOnWith.of_dist_le_mul fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦ ?_
    subst hi hj
    rw [hg₀, hg₀, Real.coe_toNNReal _ hS1.le]
    exact hdist' i j
  obtain ⟨γ, hγ, hEq⟩ := hlip.extend_finite_dimension
  exact ⟨γ, _, hγ, τ, hmono, hτ, fun j ↦ (hEq (mem_range_self j)).symm.trans (hg₀ j)⟩

/-- **Bounded variation along Lipschitz curves forces local Lipschitz continuity**: if `f ∘ γ` has
bounded variation on `[0, 1]` for every Lipschitz curve `γ`, then `f` is locally Lipschitz. If
`f` is not Lipschitz near `x₀`, there are `x k ≠ y k` within `2⁻ᵏ` of `x₀` with
`|f (x k) - f (y k)| > 4ᵏ ‖x k - y k‖`; a curve that runs `⌈2⁻ᵏ / ‖x k - y k‖⌉` times from `x k` to
`y k` and back, for `k = 0, 1, …`, has finite length, and `f` varies along it by at least `2ᵏ` in
the `k`-th block. We do not claim that this is new: results of Boman type
[Boman1967][Boman1967] infer the regularity of `f` from that of `f ∘ c` along curves `c`, and the
general curve lemma [KrieglMichor1997, Section 12][KrieglMichor1997] joins infinitely many pieces of
curves into one curve, as the zigzag curve here does. -/
theorem locallyLipschitz_of_boundedVariationOn_comp {f : E → ℝ}
    (hf : ∀ γ : ℝ → E, ∀ K, LipschitzWith K γ → BoundedVariationOn (f ∘ γ) (Icc 0 1)) :
    LocallyLipschitz f := by
  by_contra hnot
  simp only [LocallyLipschitz, not_forall, not_exists, not_and] at hnot
  obtain ⟨x₀, hx₀⟩ := hnot
  set r : ℕ → ℝ := fun k ↦ (1 / 2) ^ k with hr_def
  have hr : ∀ k, 0 < r k := fun k ↦ by positivity
  have hpair : ∀ k, ∃ x ∈ Metric.ball x₀ (r k), ∃ y ∈ Metric.ball x₀ (r k),
      (4 : ℝ) ^ k * dist x y < |f x - f y| := by
    intro k
    by_contra hk
    simp only [not_exists, not_and, not_lt] at hk
    refine hx₀ ((4 : ℝ≥0) ^ k) _ (Metric.ball_mem_nhds _ (hr k))
      (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_)
    rw [Real.dist_eq]
    push_cast
    exact hk x hx y hy
  choose x hx y hy hxy using hpair
  set d : ℕ → ℝ := fun k ↦ dist (x k) (y k)
  have hd : ∀ k, 0 < d k := fun k ↦ by
    refine dist_pos.2 fun he ↦ ?_
    have := hxy k
    rw [he, sub_self, abs_zero] at this
    exact (this.trans_le' (mul_nonneg (by positivity) dist_nonneg)).false
  have hd2 : ∀ k, d k < 2 * r k := fun k ↦ by
    have := dist_triangle_left (x k) (y k) x₀
    rw [dist_comm x₀ (x k), dist_comm x₀ (y k)] at this
    have h1 := Metric.mem_ball.1 (hx k)
    have h2 := Metric.mem_ball.1 (hy k)
    simp only [d]
    linarith
  set n : ℕ → ℕ := fun k ↦ ⌈r k / d k⌉₊
  have hn1 : ∀ k, 1 ≤ n k := fun k ↦ Nat.ceil_pos.2 (div_pos (hr k) (hd k))
  have hnr : ∀ k, r k ≤ n k * d k := fun k ↦ (div_le_iff₀ (hd k)).1 (Nat.le_ceil _)
  have hn3 : ∀ k, n k * d k < 3 * r k := fun k ↦ by
    have h := Nat.ceil_lt_add_one (div_nonneg (hr k).le (hd k).le)
    have h' := (mul_lt_mul_of_pos_right h (hd k))
    rw [add_mul, div_mul_cancel₀ _ (hd k).ne', one_mul] at h'
    linarith [hd2 k]
  -- the blocks: state `(k, i)` is the `i`-th point of block `k`, `i < 2 n k`
  let step : ℕ × ℕ → ℕ × ℕ := fun q ↦ if q.2 + 1 < 2 * n q.1 then (q.1, q.2 + 1) else (q.1 + 1, 0)
  let st : ℕ → ℕ × ℕ := fun j ↦ step^[j] (0, 0)
  have hst : ∀ j, st (j + 1) = step (st j) := fun j ↦ Function.iterate_succ_apply' step j (0, 0)
  let p : ℕ → E := fun j ↦ if (st j).2 % 2 = 0 then x (st j).1 else y (st j).1
  have hstep₁ : ∀ k i, i + 1 < 2 * n k → step (k, i) = (k, i + 1) := fun k i h ↦ by
    simp [step, h]
  have hstep₂ : ∀ k i, ¬i + 1 < 2 * n k → step (k, i) = (k + 1, 0) := fun k i h ↦ by
    simp [step, h]
  have hp : ∀ j k i, st j = (k, i) → p j = if i % 2 = 0 then x k else y k := fun j k i h ↦ by
    simp only [p, h]
  have hpow : ∀ k, (1 : ℝ) ≤ 4 ^ k * r k := fun k ↦ by
    simp only [r, ← mul_pow]
    exact one_le_pow₀ (by norm_num)
  have inv : ∀ j, (st j).2 < 2 * n (st j).1 ∧
      ∑ l ∈ Finset.range j, dist (p l) (p (l + 1)) ≤
        16 - 16 * r (st j).1 + (st j).2 * d (st j).1 ∧
      ((st j).1 : ℝ) + (st j).2 * (4 ^ (st j).1 * d (st j).1) ≤
        ∑ l ∈ Finset.range j, |f (p (l + 1)) - f (p l)| := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa [st] using (by have := hn1 0; omega : 0 < 2 * n 0), ?_, ?_⟩ <;>
        simp [st, r]
    | succ j ih =>
      rcases hj : st j with ⟨k, i⟩
      rw [hj] at ih
      obtain ⟨h0, h1, h2⟩ := ih
      simp only at h0 h1 h2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hst, hj]
      by_cases hc : i + 1 < 2 * n k
      · have hj1 : st (j + 1) = (k, i + 1) := by rw [hst, hj, hstep₁ k i hc]
        rw [hstep₁ k i hc, hp j k i hj, hp (j + 1) k (i + 1) hj1]
        have hdk : dist (if i % 2 = 0 then x k else y k)
            (if (i + 1) % 2 = 0 then x k else y k) = d k ∧
            |f (if (i + 1) % 2 = 0 then x k else y k) - f (if i % 2 = 0 then x k else y k)| =
              |f (x k) - f (y k)| := by
          rcases Nat.mod_two_eq_zero_or_one i with hi | hi
          · have : (i + 1) % 2 = 1 := by omega
            simp [hi, this, d, abs_sub_comm (f (y k)) (f (x k))]
          · have : (i + 1) % 2 = 0 := by omega
            simp [hi, this, d, dist_comm (y k) (x k)]
        rw [hdk.1, hdk.2]
        refine ⟨hc, ?_, ?_⟩
        · push_cast
          linarith
        · push_cast
          linarith [hxy k]
      · have hi : i + 1 = 2 * n k := by omega
        have hj1 : st (j + 1) = (k + 1, 0) := by rw [hst, hj, hstep₂ k i hc]
        rw [hstep₂ k i hc, hp j k i hj, hp (j + 1) (k + 1) 0 hj1]
        have hodd : i % 2 = 1 := by omega
        simp only [hodd, one_ne_zero, ↓reduceIte, Nat.zero_mod]
        have hi' : (i : ℝ) + 1 = 2 * n k := by exact_mod_cast hi
        have hy1 := Metric.mem_ball.1 (hy k)
        have hx1 := Metric.mem_ball.1 (hx (k + 1))
        have hrk : r (k + 1) = r k / 2 := by simp only [r, pow_succ]; ring
        refine ⟨by have := hn1 (k + 1); omega, ?_, ?_⟩
        · have := dist_triangle (y k) x₀ (x (k + 1))
          rw [dist_comm x₀] at this
          push_cast
          nlinarith [hn3 k, hd k, hr k]
        · have hb : (1 : ℝ) ≤ i * (4 ^ k * d k) := by
            have : (n k : ℝ) ≤ i := by
              have := hn1 k
              have : n k ≤ i := by omega
              exact_mod_cast this
            calc (1 : ℝ) ≤ 4 ^ k * r k := hpow k
              _ ≤ 4 ^ k * (n k * d k) := by gcongr; exact hnr k
              _ = n k * (4 ^ k * d k) := by ring
              _ ≤ i * (4 ^ k * d k) := by gcongr
          push_cast
          linarith [abs_nonneg (f (x (k + 1)) - f (y k))]
  -- every block is reached
  have run : ∀ j k i, st j = (k, i) → ∀ m, i + m < 2 * n k → st (j + m) = (k, i + m) := by
    intro j k i hj m
    induction m with
    | zero => intro _; simpa using hj
    | succ m ih =>
      intro hm
      rw [← add_assoc, hst, ih (by omega), hstep₁ k (i + m) (by omega), add_assoc]
  have reach : ∀ K, ∃ j, (st j).1 = K := by
    intro K
    induction K with
    | zero => exact ⟨0, rfl⟩
    | succ K ih =>
      obtain ⟨j, hj⟩ := ih
      have hsj : st j = (K, (st j).2) := Prod.ext hj rfl
      have hi := (inv j).1
      rw [hj] at hi
      refine ⟨j + (2 * n K - 1 - (st j).2) + 1, ?_⟩
      rw [hst, run j K _ hsj _ (by omega), hstep₂ K _ (by omega)]
  -- the polygon has length at most `16`
  have hlen : ∀ N, ∑ l ∈ Finset.range N, dist (p l) (p (l + 1)) ≤ 16 := by
    intro N
    obtain ⟨h0, h1, -⟩ := inv N
    have : ((st N).2 : ℝ) ≤ 2 * n (st N).1 := by exact_mod_cast h0.le
    nlinarith [hn3 (st N).1, hr (st N).1, hd (st N).1]
  obtain ⟨γ, K, hγ, τ, hτm, hτ, hγτ⟩ := exists_lipschitzWith_comp_eq p hlen
  have hbv := hf γ K hγ
  have hsum : ∀ N, ∑ l ∈ Finset.range N, |f (p (l + 1)) - f (p l)| ≤
      (eVariationOn (f ∘ γ) (Icc 0 1)).toReal := by
    intro N
    have h := eVariationOn.sum_le (f := f ∘ γ) (n := N) hτm hτ
    simp only [Function.comp_apply, hγτ, edist_dist, Real.dist_eq] at h
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hbv).1 h
  obtain ⟨M, hM⟩ := exists_nat_gt (eVariationOn (f ∘ γ) (Icc 0 1)).toReal
  obtain ⟨j, hj⟩ := reach M
  have h2 := (inv j).2.2
  rw [hj] at h2
  have : (0 : ℝ) ≤ (st j).2 * (4 ^ M * d M) := by
    have := hd M
    positivity
  linarith [hsum j]

end LocallyLipschitz

section CirculationLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {D : E → Set E} {f : E → ℝ}

/-- **Potentials of circulation-conservative fields are locally Lipschitz**, the claim of
[BoltePauwels2021, Remark 3 (d)][BoltePauwels2021]. The remark derives it from local boundedness
of `D`, which does not follow from [BoltePauwels2021, Definition 1][BoltePauwels2021]
(`ConvexAnalysis.not_forall_locallyBounded_of_isCirculationConservative`); here it follows
without local boundedness: `f ∘ γ` is absolutely continuous along every absolutely continuous `γ`
(`ConvexAnalysis.IsCirculationPotential.absolutelyContinuousOnInterval_comp`), hence of bounded
variation, and `ConvexAnalysis.locallyLipschitz_of_boundedVariationOn_comp` applies. The bound
`M ≥ max {‖v‖ | x ∈ conv S, v ∈ D x}` of Remark 3 (d) can be infinite: the spike field is not
locally bounded but has constant potentials. -/
theorem IsCirculationPotential.locallyLipschitz (hD : IsCirculationConservative D)
    (hf : IsCirculationPotential D f) : LocallyLipschitz f :=
  locallyLipschitz_of_boundedVariationOn_comp fun _ _ hK ↦ by
    have h := (hf.absolutelyContinuousOnInterval_comp (a := 0) (b := 1) hD
      hK.lipschitzOnWith.absolutelyContinuousOnInterval).boundedVariationOn
    rwa [uIcc_of_le zero_le_one] at h

/-- **Bolte and Pauwels' Definitions 1 and 2 in chain-rule form**: `D` is conservative in the
sense of circulations with potential `f` if and only if `D` has a closed graph and nonempty
compact values, `f` is locally Lipschitz, and the chain rule holds along every absolutely
continuous curve. This is [BoltePauwels2021, Lemma 2][BoltePauwels2021] without its hypothesis of
local boundedness, and with the local Lipschitz continuity of `f` derived. -/
theorem isCirculationConservative_and_isCirculationPotential_iff :
    IsCirculationConservative D ∧ IsCirculationPotential D f ↔
      (∀ x, (D x).Nonempty) ∧ (∀ x, IsCompact (D x)) ∧ IsClosed {p : E × E | p.2 ∈ D p.1} ∧
        LocallyLipschitz f ∧ ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 →
          ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → ∀ v ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪v, deriv γ t⟫_ℝ t :=
  ⟨fun ⟨hD, hf⟩ ↦ ⟨hD.nonempty, hD.isCompact, hD.isClosed_graph, hf.locallyLipschitz hD,
    fun _ hγ ↦ hf.hasDerivAt_comp hD hγ⟩,
    fun ⟨hne, hcpt, hcl, hf, hchain⟩ ↦
      isCirculationConservative_of_hasDerivAt_comp hne hcpt hcl hf hchain⟩

/-- **The library's conservative fields are Bolte and Pauwels' conservative fields that are
locally bounded**: `ConvexAnalysis.IsConservativeField f D` holds if and only if `D` is
conservative in the sense of circulations [BoltePauwels2021, Definition 1][BoltePauwels2021], `f`
is a potential [BoltePauwels2021, Definition 2][BoltePauwels2021], and `D` is locally bounded. -/
theorem isConservativeField_iff_isCirculationConservative :
    IsConservativeField f D ↔ IsCirculationConservative D ∧ IsCirculationPotential D f ∧
      ∀ x, ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ y ∈ U, D y) := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := isCirculationConservative_of_hasDerivAt_comp h.nonempty h.isCompact
      h.isClosed_graph h.locallyLipschitz h.hasDerivAt_comp
    exact ⟨h₁, h₂, h.locallyBounded⟩
  · rintro ⟨hD, hf, hb⟩
    exact ⟨⟨hD.nonempty, hD.isClosed_graph, hb⟩, hf.locallyLipschitz hD,
      fun _ hγ ↦ hf.hasDerivAt_comp hD hγ⟩

end CirculationLipschitz

end ConvexAnalysis
