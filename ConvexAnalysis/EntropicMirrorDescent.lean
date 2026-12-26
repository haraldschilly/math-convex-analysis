/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.MirrorDescent
public import ConvexAnalysis.ProxActivation
public import ConvexAnalysis.Simplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mirror descent with the entropy on the simplex

On the probability simplex with the `ℓ₁` norm and `w x = ∑ x i log (x i)`, a step of mirror descent
is the multiplicative update `x i ↦ x i exp (-t a i) / ∑ j, x j exp (-t a j)`. The negative entropy
is `1`-strongly convex for the `ℓ₁` norm (Pinsker's inequality), and its Bregman distance to the
uniform distribution on `n` points is at most `log n`; so the rate depends on `n` only through
`√(log n)`, and on the subgradients through their largest entry.

## Main definitions

* `ConvexAnalysis.negEntropy x = ∑ i, x i * log (x i)`: the negative entropy.
* `ConvexAnalysis.relativeEntropy x y = ∑ i, x i * log (x i / y i)`: the relative entropy
  (Kullback–Leibler divergence) of two vectors.
* `ConvexAnalysis.entropicStep x a`: the multiplicative update of `x` with exponents `-a i`.
* `ConvexAnalysis.softmax`: the softmax operator, the multiplicative update of `(1, …, 1)`.
* `ConvexAnalysis.orthantEntropy`: the negative entropy with the value `⊤` outside the closed
  orthant.

## Main statements

* `ConvexAnalysis.half_sum_abs_sub_sq_le_relativeEntropy`: **Pinsker's inequality**
  `(∑ |x i - y i|)² / 2 ≤ relativeEntropy x y` for `x, y` in the simplex, if `x i = 0` wherever
  `y i = 0`.
* `ConvexAnalysis.strongConvexOn_negEntropy`: the negative entropy is `1`-strongly convex on the
  whole simplex, boundary included, for the `ℓ₁` norm ([Beck, Example 5.27][Beck]); its Bregman
  distance is the relative entropy (`ConvexAnalysis.bregmanDist_negEntropy`, [Beck, (9.13)][Beck]).
* `ConvexAnalysis.sum_mul_add_relativeEntropy_eq`: the variational identity
  `∑ a i y i + relativeEntropy y x = relativeEntropy y (entropicStep x a) - log Z` with
  `Z = ∑ x j exp (-a j)`, for positive `x`; so the multiplicative update is the **unique minimizer**
  of the left side over the simplex (`ConvexAnalysis.isMinOn_iff_eq_entropicStep`), and a mirror
  step (`ConvexAnalysis.isMirrorStep_entropicStep`), [Beck, Example 9.10][Beck].
* `ConvexAnalysis.prox_negEntropy_sub_half_norm_sq`: **softmax is a proximity operator**, of the
  function `negEntropy y - ‖y‖² / 2` on the simplex; minus the uniform vector it is an activation
  operator (`ConvexAnalysis.isProxActivation_softmax_sub`)
  ([CombettesPesquet2020a, Example 2.23][CombettesPesquet2020a]). Both follow from the variational
  identity and Pinsker's inequality (`ConvexAnalysis.negEntropy_softmax_add_le`).
* `ConvexAnalysis.relativeEntropy_uniform_le`: the relative entropy to the uniform vector is at
  most `log n`.
* `ConvexAnalysis.entropicDescent_bestValue_sub_le_of_const`: from the uniform vector, with
  subgradients `|a k i| ≤ L` and the steps `√(2 log n) / (L √(N + 1))`, the least of
  `f (x 0), …, f (x N)` is at most `√(2 log n) L / √(N + 1)` above `f u`, for every `u` in the
  simplex; for the mean of the iterates `ConvexAnalysis.entropicDescent_average_sub_le_of_const`
  (for `f` convex on the simplex), and for steps `√2 / (L √(k + 1))`, `L > 0`, which do not depend
  on the horizon, `ConvexAnalysis.entropicDescent_bestValue_sub_le_of_dynamic`.
* `ConvexAnalysis.projectedSubgradient_simplex_bestValue_sub_le`: for comparison the Euclidean bound
  `√(1 - 1 / n) L₂ / √(N + 1)` with `‖a k‖₂ ≤ L₂` ([Beck, Example 9.17][Beck]).
* `ConvexAnalysis.multiplicativeWeights_regret_le`: the **regret of the multiplicative weights
  method** for losses `a k` that may change with `k` in any way, `|a k i| ≤ L`: with a constant
  `η > 0`, `∑_{k < N} ⟨a k, x k - u⟩ ≤ log n / η + η N L² / 2`; with `η = √(2 log n / N) / L` at
  most `L √(2 N log n)` (`ConvexAnalysis.multiplicativeWeights_regret_le_sqrt`).

## Implementation notes

**Spaces.** The statements for users are about vectors `ι → ℝ` in
`ConvexAnalysis.probabilitySimplex ι`, with subgradients as vectors `a` and the pairing
`∑ i, a i * y i`. The `ℓ₁` norm enters through `PiLp 1 (fun _ : ι ↦ ℝ)`; the functional with
coefficients `a` is `ConvexAnalysis.l1Dual a`, whose norm is at most `max |a i|`
(`ConvexAnalysis.norm_l1Dual_le`).

**The boundary.** Lean's `log 0 = 0` gives `0 log 0 = 0`, as in the usual convention, so
`negEntropy` is right on the whole simplex. The formula `log y i + 1` for the derivative is a
derivative only for positive `y`; therefore the start must be a positive vector, and the iterates
stay positive (`ConvexAnalysis.entropicStep_pos`). This is a case of the general result on steps
that stay where `ω` is differentiable: `ConvexAnalysis.orthantEntropy` satisfies its hypotheses
(`ConvexAnalysis.hasFDerivAt_orthantEntropy_of_forall_le`), and so the step has positive entries on
every closed convex part of the simplex with a positive point
(`ConvexAnalysis.exists_forall_isMirrorStep_negEntropy`). In `relativeEntropy x y` a term with
`y i = 0 < x i` would be `+∞`, but is `0` here (`x / 0 = 0`); hence the hypotheses
`y i = 0 → x i = 0`. The comparison point `u` may lie on the boundary.

**Pinsker's inequality.** The proof is the known one with the scalar inequality
`3 (r - 1)² ≤ (2 r + 4) (r log r - r + 1)` and the Cauchy–Schwarz inequality
([Tsybakov, Lemma 2.5][Tsybakov2009]). Beck derives strong convexity from the smoothness of the
log-sum-exp function by duality; here it comes from Pinsker's inequality at the point between `x`
and `y`, which also covers the boundary.

**Comparison of the two bounds.** Since `max |a i| ≤ ‖a‖₂ ≤ √n max |a i|`, the ratio of the entropic
to the Euclidean bound is between orders `√(log n / n)` and `√(log n)` [Beck, Example 9.17][Beck];
this ratio is not formalized. Beck uses `Θ = 1` in the Euclidean case; the exact maximum
`(1 - 1 / n) / 2` is used here. In (9.25) the entropy is `⊤` outside the open orthant; this function
is not lower semicontinuous, and its domain does not contain the simplex, both of which Beck
assumes. The definition of his Example 9.10, on the closed orthant, is meant.

**Regret.** The constant is the one of the general theorem; the better constant for losses in
`[0, 1]` (Hoeffding's lemma) is not formalized. The bounds hold for every `u` in the simplex, in
particular for each single `i` (`u = Pi.single i 1`).

**Mathlib** has the scalar function `InformationTheory.klFun` and the Kullback–Leibler divergence of
measures, `InformationTheory.klDiv`, but no Pinsker inequality; pull request #36637 with a version
for finite distributions was closed without being merged (searched on 2026-12-26 for Pinsker,
relative entropy, total variation, multiplicative weights). No code was taken from it. **ReasBook**
(branch `v4.30.0`, no `sorry` in its formalization of Beck by a text search on 2026-12-26) has the
softmax point as the minimizer of the entropy plus a linear function over the simplex (its
`softmax_point` and Proposition 3.35), the entropic step (its Text 9.6), and the bounds of [Beck,
Example 9.17][Beck] for the entropic and the Euclidean method with the comparison of the two (its
Texts 9.8 and 9.9), which is not formalized here. Nothing is adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Examples 5.27, 9.10, 9.17.
* [P. L. Combettes, J.-C. Pesquet, *Deep Neural Network Structures Solving Variational
  Inequalities*][CombettesPesquet2020a], Set-Valued Var. Anal. 28 (2020), Example 2.23.
* [A. B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009], Springer, 2009,
  Lemma 2.5.

## Tags

entropy, Kullback–Leibler divergence, Pinsker's inequality, exponentiated gradient, multiplicative
weights, mirror descent, probability simplex, regret, softmax
-/

@[expose] public section

open Set Filter Topology Finset
open scoped InnerProductSpace

namespace ConvexAnalysis

section Pinsker

/-- `(r + 1) log r - 2 (r - 1)` has the sign of `r - 1`. -/
private theorem two_mul_sub_one_le {r : ℝ} (hr : 1 ≤ r) : 2 * (r - 1) ≤ (r + 1) * Real.log r := by
  have h := Real.le_log_one_add_of_nonneg (sub_nonneg.2 hr)
  rw [show r - 1 + 2 = r + 1 by ring, show 1 + (r - 1) = r by ring, div_le_iff₀ (by linarith)] at h
  linarith

private theorem le_two_mul_sub_one {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) :
    (r + 1) * Real.log r ≤ 2 * (r - 1) := by
  have h := mul_le_mul_of_nonneg_left (two_mul_sub_one_le ((one_le_inv₀ hr0).2 hr)) hr0.le
  rw [Real.log_inv] at h
  have e1 : r * (2 * (r⁻¹ - 1)) = -(2 * (r - 1)) := by field_simp; ring
  have e2 : r * ((r⁻¹ + 1) * -Real.log r) = -((r + 1) * Real.log r) := by field_simp; ring
  rw [e1, e2] at h
  linarith

/-- The scalar inequality behind Pinsker's inequality. -/
private theorem three_mul_sq_le_mul_klFun {r : ℝ} (hr : 0 ≤ r) :
    3 * (r - 1) ^ 2 ≤ (2 * r + 4) * (r * Real.log r - r + 1) := by
  set G : ℝ → ℝ := fun r ↦ (2 * r + 4) * (r * Real.log r - r + 1) - 3 * (r - 1) ^ 2 with hG
  have hcont : Continuous G := by
    have := Real.continuous_mul_log
    fun_prop
  have hder : ∀ s : ℝ, 0 < s → HasDerivAt G (4 * ((s + 1) * Real.log s - 2 * (s - 1))) s := by
    intro s hs
    have h1 := (((hasDerivAt_id s).const_mul 2).add_const 4).mul
      (((Real.hasDerivAt_mul_log hs.ne').sub (hasDerivAt_id s)).add_const 1)
    have h2 := (((hasDerivAt_id s).sub_const 1).pow 2).const_mul 3
    convert! h1.sub h2 using 1
    simp only [id, Pi.sub_apply]
    push_cast
    ring
  have hG1 : G 1 = 0 := by simp [hG]
  suffices h : 0 ≤ G r by
    simp only [hG] at h
    linarith
  rw [← hG1]
  rcases le_total r 1 with h | h
  · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont.continuousOn ?_ ?_ ⟨hr, h⟩
      ⟨zero_le_one, le_rfl⟩ h
    · rw [interior_Icc]
      exact fun s hs ↦ (hder s hs.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hder s hs.1).deriv]
      linarith [le_two_mul_sub_one hs.1 hs.2.le]
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont.continuousOn ?_ ?_ self_mem_Ici h h
    · rw [interior_Ici]
      exact fun s hs ↦ (hder s (one_pos.trans hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      rw [(hder s (one_pos.trans hs)).deriv]
      linarith [two_mul_sub_one_le (le_of_lt hs)]

/-- The scalar inequality for two numbers `a ≥ 0`, `b ≥ 0`, with `a = 0` if `b = 0`. -/
private theorem sub_sq_le_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    (a - b) ^ 2 ≤ (2 * a + 4 * b) / 3 * (a * Real.log (a / b) - a + b) := by
  rcases hb.eq_or_lt with h | h
  · simp [← h, hab h.symm]
  · have h1 := mul_le_mul_of_nonneg_left (three_mul_sq_le_mul_klFun (div_nonneg ha hb))
      (sq_nonneg b)
    have e1 : b ^ 2 * (3 * (a / b - 1) ^ 2) = 3 * (a - b) ^ 2 := by field_simp
    have e2 : b ^ 2 * ((2 * (a / b) + 4) * (a / b * Real.log (a / b) - a / b + 1)) =
        (2 * a + 4 * b) * (a * Real.log (a / b) - a + b) := by field_simp
    rw [e1, e2] at h1
    linarith

variable {ι : Type*} [Fintype ι] {x y z : ι → ℝ}

/-- The **negative entropy** `∑ i, x i * log (x i)` of a vector, with `0 log 0 = 0`. -/
noncomputable def negEntropy (x : ι → ℝ) : ℝ :=
  ∑ i, x i * Real.log (x i)

/-- The **relative entropy** (Kullback–Leibler divergence) `∑ i, x i * log (x i / y i)` of two
vectors. It is used for `x`, `y` in the probability simplex with `x i = 0` wherever `y i = 0`; a
term with `y i = 0 < x i` is `0` in Lean instead of `+∞`. -/
noncomputable def relativeEntropy (x y : ι → ℝ) : ℝ :=
  ∑ i, x i * Real.log (x i / y i)

/-- **Pinsker's inequality** for finite distributions: `(∑ |x i - y i|)² / 2 ≤ relativeEntropy x y`
for `x`, `y` in the probability simplex, if `x i = 0` wherever `y i = 0`. -/
theorem half_sum_abs_sub_sq_le_relativeEntropy (hx : x ∈ probabilitySimplex ι)
    (hy : y ∈ probabilitySimplex ι) (hxy : ∀ i, y i = 0 → x i = 0) :
    (∑ i, |x i - y i|) ^ 2 / 2 ≤ relativeEntropy x y := by
  have hp : ∀ i, 0 ≤ (2 * x i + 4 * y i) / 3 := fun i ↦ by linarith [hx.1 i, hy.1 i]
  have hk := fun i ↦ sub_sq_le_mul (hx.1 i) (hy.1 i) (hxy i)
  have hq : ∀ i, 0 ≤ x i * Real.log (x i / y i) - x i + y i := fun i ↦ by
    rcases (hy.1 i).eq_or_lt with h | h
    · simp [← h, hxy i h.symm]
    · have := InformationTheory.klFun_nonneg (div_nonneg (hx.1 i) h.le)
      rw [InformationTheory.klFun_apply] at this
      have h2 := mul_nonneg h.le this
      have e : y i * (x i / y i * Real.log (x i / y i) + 1 - x i / y i) =
          x i * Real.log (x i / y i) - x i + y i := by field_simp; ring
      rwa [e] at h2
  have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun i ↦ |x i - y i|) (fun i _ ↦ hp i)
    (fun i _ ↦ hq i) fun i _ ↦ by rw [sq_abs]; exact hk i
  have e1 : ∑ i, (2 * x i + 4 * y i) / 3 = 2 := by
    rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, hx.2, hy.2]
    norm_num
  have e2 : ∑ i, (x i * Real.log (x i / y i) - x i + y i) = relativeEntropy x y := by
    rw [sum_add_distrib, sum_sub_distrib, hx.2, hy.2, relativeEntropy]
    ring
  rw [e1, e2] at h1
  linarith

/-- The relative entropy of two vectors of the probability simplex is nonnegative, if `x i = 0`
wherever `y i = 0`. -/
theorem relativeEntropy_nonneg (hx : x ∈ probabilitySimplex ι) (hy : y ∈ probabilitySimplex ι)
    (hxy : ∀ i, y i = 0 → x i = 0) : 0 ≤ relativeEntropy x y :=
  (by positivity : 0 ≤ (∑ i, |x i - y i|) ^ 2 / 2).trans
    (half_sum_abs_sub_sq_le_relativeEntropy hx hy hxy)

/-- The relative entropy of two vectors of the probability simplex is `0` only for `x = y`, if
`x i = 0` wherever `y i = 0`. -/
theorem relativeEntropy_eq_zero_iff (hx : x ∈ probabilitySimplex ι) (hy : y ∈ probabilitySimplex ι)
    (hxy : ∀ i, y i = 0 → x i = 0) : relativeEntropy x y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 := half_sum_abs_sub_sq_le_relativeEntropy hx hy hxy
    have h2 : ∑ i, |x i - y i| = 0 := by
      have := sq_nonneg (∑ i, |x i - y i|)
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    funext i
    exact sub_eq_zero.1 (abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _).1 h2 i
      (mem_univ i)))
  · rintro rfl
    refine sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · simp [div_self h]

/-- For a convex combination `z = b x + c y` of vectors with nonnegative entries,
`b negEntropy x + c negEntropy y - negEntropy z = b relativeEntropy x z + c relativeEntropy y z`. -/
private theorem combo_negEntropy_sub (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {b c : ℝ} (hb : 0 < b)
    (hc : 0 < c) :
    b * negEntropy x + c * negEntropy y - negEntropy (b • x + c • y) =
      b * relativeEntropy x (b • x + c • y) + c * relativeEntropy y (b • x + c • y) := by
  simp only [negEntropy, relativeEntropy, mul_sum, ← sum_add_distrib, ← sum_sub_distrib,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  have key : ∀ p q : ℝ, (p ≠ 0 → q ≠ 0) →
      p * Real.log (p / q) = p * Real.log p - p * Real.log q := fun p q h ↦ by
    rcases eq_or_ne p 0 with hp | hp
    · simp [hp]
    · rw [Real.log_div hp (h hp)]
      ring
  have h1 : x i ≠ 0 → b * x i + c * y i ≠ 0 := fun h ↦ ne_of_gt
    (add_pos_of_pos_of_nonneg (mul_pos hb ((hx i).lt_of_ne' h)) (mul_nonneg hc.le (hy i)))
  have h2 : y i ≠ 0 → b * x i + c * y i ≠ 0 := fun h ↦ ne_of_gt
    (add_pos_of_nonneg_of_pos (mul_nonneg hb.le (hx i)) (mul_pos hc ((hy i).lt_of_ne' h)))
  rw [key _ _ h1, key _ _ h2]
  ring

end Pinsker

section L1

/-! ### The entropy as a function on the `ℓ₁` space -/

variable {ι : Type*} [Fintype ι]

/-- The linear functional `y ↦ ∑ i, a i * y i` on `ℝ^ι` with the `ℓ₁` norm. -/
noncomputable def l1Dual (a : ι → ℝ) : StrongDual ℝ (PiLp 1 fun _ : ι ↦ ℝ) :=
  ∑ i, a i • PiLp.proj 1 (fun _ : ι ↦ ℝ) i

/-- The value of `ConvexAnalysis.l1Dual`. -/
@[simp]
theorem l1Dual_apply (a : ι → ℝ) (y : PiLp 1 fun _ : ι ↦ ℝ) : l1Dual a y = ∑ i, a i * y i := by
  simp [l1Dual, sum_apply]

/-- The dual norm of the `ℓ₁` norm is at most the largest entry: if `|a i| ≤ L` for all `i`,
`L ≥ 0`, then `‖l1Dual a‖ ≤ L`. -/
theorem norm_l1Dual_le {a : ι → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ i, |a i| ≤ L) :
    ‖l1Dual a‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL0 fun y ↦ ?_
  rw [l1Dual_apply, PiLp.norm_eq_of_L1, mul_sum, Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hL i) (abs_nonneg _)

/-- The probability simplex as a subset of `ℝ^ι` with the `ℓ₁` norm. -/
def l1Simplex (ι : Type*) [Fintype ι] : Set (PiLp 1 fun _ : ι ↦ ℝ) :=
  {x | x.ofLp ∈ probabilitySimplex ι}

/-- **The negative entropy is `1`-strongly convex on the simplex for the `ℓ₁` norm**
[Beck, Example 5.27][Beck], on the whole simplex including its boundary. -/
theorem strongConvexOn_negEntropy :
    StrongConvexOn (l1Simplex ι) 1 fun x : PiLp 1 fun _ : ι ↦ ℝ ↦ negEntropy x.ofLp := by
  have hconv : Convex ℝ (l1Simplex ι) := fun x hx y hy b c hb hc hbc ↦
    convex_probabilitySimplex hx hy hb hc hbc
  refine ⟨hconv, fun x hx y hy b c hb hc hbc ↦ ?_⟩
  rcases hb.eq_or_lt with rfl | hb
  · obtain rfl : c = 1 := by linarith
    simp
  rcases hc.eq_or_lt with rfl | hc
  · obtain rfl : b = 1 := by linarith
    simp
  have hz : b • x.ofLp + c • y.ofLp ∈ probabilitySimplex ι := hconv hx hy hb.le hc.le hbc
  have h0 : ∀ i, (b • x.ofLp + c • y.ofLp) i = 0 → x i = 0 ∧ y i = 0 := fun i hi ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have h1 := mul_nonneg hb.le (hx.1 i)
    have h2 := mul_nonneg hc.le (hy.1 i)
    exact ⟨(mul_eq_zero.1 (by linarith)).resolve_left hb.ne',
      (mul_eq_zero.1 (by linarith)).resolve_left hc.ne'⟩
  have h1 := half_sum_abs_sub_sq_le_relativeEntropy hx hz fun i hi ↦ (h0 i hi).1
  have h2 := half_sum_abs_sub_sq_le_relativeEntropy hy hz fun i hi ↦ (h0 i hi).2
  have h3 := combo_negEntropy_sub hx.1 hy.1 hb hc
  obtain rfl : b = 1 - c := by linarith
  have e1 : ∑ i, |x.ofLp i - ((1 - c) • x.ofLp + c • y.ofLp) i| = c * ‖x - y‖ := by
    rw [PiLp.norm_eq_of_L1, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, ← abs_of_pos hc, ← abs_mul, abs_of_pos hc]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply]
    ring
  have e2 : ∑ i, |y.ofLp i - ((1 - c) • x.ofLp + c • y.ofLp) i| = (1 - c) * ‖x - y‖ := by
    rw [PiLp.norm_eq_of_L1, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, ← abs_of_pos hb, ← abs_mul, abs_of_pos hb, abs_sub_comm]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply]
    ring
  rw [e1] at h1
  rw [e2] at h2
  have h4 := mul_le_mul_of_nonneg_left h1 hb.le
  have h5 := mul_le_mul_of_nonneg_left h2 hc.le
  simp only [smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul]
  nlinarith

/-- The derivative `log (y i) + 1` of the negative entropy, as a functional on the `ℓ₁` space; it is
the derivative only at vectors with positive entries (`ConvexAnalysis.hasFDerivAt_negEntropy`). -/
noncomputable def negEntropyDeriv (y : PiLp 1 fun _ : ι ↦ ℝ) :
    StrongDual ℝ (PiLp 1 fun _ : ι ↦ ℝ) :=
  l1Dual fun i ↦ Real.log (y i) + 1

/-- The negative entropy has the derivative `ConvexAnalysis.negEntropyDeriv y` at every `y` with
positive entries. -/
theorem hasFDerivAt_negEntropy {y : PiLp 1 fun _ : ι ↦ ℝ} (hy : ∀ i, 0 < y i) :
    HasFDerivAt (fun x : PiLp 1 fun _ : ι ↦ ℝ ↦ negEntropy x.ofLp) (negEntropyDeriv y) y := by
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  exact HasDerivAt.comp_hasFDerivAt (f := fun x : PiLp 1 fun _ : ι ↦ ℝ ↦ x i) y
    (Real.hasDerivAt_mul_log (hy i).ne') (PiLp.proj 1 (fun _ : ι ↦ ℝ) i).hasFDerivAt

/-- **The Bregman distance of the negative entropy is the relative entropy** [Beck, (9.13)][Beck],
for `x`, `y` in the simplex and `y` positive. -/
theorem bregmanDist_negEntropy {x y : ι → ℝ} (hx : x ∈ probabilitySimplex ι)
    (hy : y ∈ probabilitySimplex ι) (hy0 : ∀ i, 0 < y i) :
    bregmanDist (fun x : PiLp 1 fun _ : ι ↦ ℝ ↦ negEntropy x.ofLp) negEntropyDeriv (WithLp.toLp 1 x)
      (WithLp.toLp 1 y) = relativeEntropy x y := by
  have h : ∀ i, x i * Real.log (x i / y i) = x i * Real.log (x i) - y i * Real.log (y i) -
      (Real.log (y i) + 1) * (x i - y i) + (x i - y i) := fun i ↦ by
    rcases eq_or_ne (x i) 0 with h | h
    · rw [h]
      ring
    · rw [Real.log_div h (hy0 i).ne']
      ring
  simp only [bregmanDist, negEntropyDeriv, l1Dual_apply, negEntropy, relativeEntropy, h,
    sum_add_distrib, sum_sub_distrib, hx.2, hy.2, PiLp.sub_apply]
  ring

end L1

section Step

/-! ### The multiplicative update -/

variable {ι : Type*} [Fintype ι] {x y a : ι → ℝ}

/-- The **multiplicative update** (exponentiated gradient step) of `x` with exponents `-a i`:
`x i exp (-a i) / ∑ j, x j exp (-a j)`. -/
noncomputable def entropicStep (x a : ι → ℝ) (i : ι) : ℝ :=
  x i * Real.exp (-a i) / ∑ j, x j * Real.exp (-a j)

/-- The normalizing sum of the multiplicative update is positive. -/
private theorem sum_mul_exp_pos [Nonempty ι] (hx : ∀ i, 0 < x i) (a : ι → ℝ) :
    0 < ∑ j, x j * Real.exp (-a j) :=
  sum_pos (fun j _ ↦ mul_pos (hx j) (Real.exp_pos _)) univ_nonempty

/-- The multiplicative update of a positive vector is positive. -/
theorem entropicStep_pos (hx : ∀ i, 0 < x i) (a : ι → ℝ) (i : ι) : 0 < entropicStep x a i :=
  have : Nonempty ι := ⟨i⟩
  div_pos (mul_pos (hx i) (Real.exp_pos _)) (sum_mul_exp_pos hx a)

/-- The multiplicative update of a positive vector lies in the simplex. -/
theorem entropicStep_mem [Nonempty ι] (hx : ∀ i, 0 < x i) (a : ι → ℝ) :
    entropicStep x a ∈ probabilitySimplex ι := by
  refine ⟨fun i ↦ (entropicStep_pos hx a i).le, ?_⟩
  simp only [entropicStep]
  rw [← sum_div, div_self (sum_mul_exp_pos hx a).ne']

/-- The logarithm of the multiplicative update. -/
private theorem log_entropicStep [Nonempty ι] (hx : ∀ i, 0 < x i) (a : ι → ℝ) (i : ι) :
    Real.log (entropicStep x a i) =
      Real.log (x i) - a i - Real.log (∑ j, x j * Real.exp (-a j)) := by
  rw [entropicStep, Real.log_div (mul_pos (hx i) (Real.exp_pos _)).ne' (sum_mul_exp_pos hx a).ne',
    Real.log_mul (hx i).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **The variational identity of the multiplicative update**: for a positive vector `x` and `y`
with `∑ y i = 1`,
`∑ a i y i + relativeEntropy y x = relativeEntropy y (entropicStep x a) - log (∑ x j exp (-a j))`.
-/
theorem sum_mul_add_relativeEntropy_eq [Nonempty ι] (hx : ∀ i, 0 < x i) (a : ι → ℝ)
    (hy : ∑ i, y i = 1) :
    ∑ i, a i * y i + relativeEntropy y x =
      relativeEntropy y (entropicStep x a) - Real.log (∑ j, x j * Real.exp (-a j)) := by
  set Z := ∑ j, x j * Real.exp (-a j)
  have h : ∀ i, y i * Real.log (y i / entropicStep x a i) =
      a i * y i + y i * Real.log (y i / x i) + y i * Real.log Z := fun i ↦ by
    rcases eq_or_ne (y i) 0 with h | h
    · simp [h]
    · rw [Real.log_div h (entropicStep_pos hx a i).ne', log_entropicStep hx,
        Real.log_div h (hx i).ne']
      ring
  simp only [relativeEntropy, h, sum_add_distrib, ← sum_mul, hy]
  ring

/-- **The multiplicative update is the unique solution of the mirror step**
[Beck, Example 9.10][Beck]: for a positive vector `x`, a point `y` of the simplex minimizes
`∑ a i z i + relativeEntropy z x` over `z` in the simplex iff `y = entropicStep x a`. -/
theorem isMinOn_iff_eq_entropicStep [Nonempty ι] (hx : ∀ i, 0 < x i) (a : ι → ℝ)
    (hy : y ∈ probabilitySimplex ι) :
    IsMinOn (fun z ↦ ∑ i, a i * z i + relativeEntropy z x) (probabilitySimplex ι) y ↔
      y = entropicStep x a := by
  have hs := entropicStep_mem hx a
  have h0 : ∀ z : ι → ℝ, ∀ i, entropicStep x a i = 0 → z i = 0 := fun z i hi ↦
    absurd hi (entropicStep_pos hx a i).ne'
  have hself := (relativeEntropy_eq_zero_iff hs hs (h0 _)).2 rfl
  rw [isMinOn_iff]
  constructor
  · intro h
    have h1 := h _ hs
    rw [sum_mul_add_relativeEntropy_eq hx a hy.2, sum_mul_add_relativeEntropy_eq hx a hs.2] at h1
    exact (relativeEntropy_eq_zero_iff hy hs (h0 _)).1
      (le_antisymm (by linarith) (relativeEntropy_nonneg hy hs (h0 _)))
  · rintro rfl z hz
    rw [sum_mul_add_relativeEntropy_eq hx a hy.2, sum_mul_add_relativeEntropy_eq hx a hz.2]
    linarith [relativeEntropy_nonneg hz hs (h0 _)]

/-- **The multiplicative update is a mirror step** for the negative entropy on the simplex: for a
positive vector `x`, `entropicStep x (t • a)` is the mirror step from `x` with the functional
`l1Dual a` and step size `t`. -/
theorem isMirrorStep_entropicStep [Nonempty ι] (hx : ∀ i, 0 < x i) (a : ι → ℝ) (t : ℝ) :
    IsMirrorStep (l1Simplex ι) 0 negEntropyDeriv t (l1Dual a) (WithLp.toLp 1 x)
      (WithLp.toLp 1 (entropicStep x (t • a))) := by
  have hs := entropicStep_mem hx (t • a)
  refine ⟨hs, fun y hy ↦ le_of_eq ?_⟩
  simp only [Pi.zero_apply, mul_zero, zero_add, sub_apply, add_apply, smul_apply, smul_eq_mul,
    negEntropyDeriv, l1Dual_apply, PiLp.sub_apply, log_entropicStep hx, Pi.smul_apply]
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  have h1 : ∑ i, (y i - entropicStep x (t • a) i) = 0 := by
    rw [sum_sub_distrib, hs.2, hy.2, sub_self]
  have h2 := congrArg (-Real.log (∑ j, x j * Real.exp (-(t * a j))) * ·) h1
  simp only [mul_sum, mul_zero] at h2
  rw [← h2]
  exact sum_congr rfl fun i _ ↦ by ring

end Step

section Softmax

/-! ### Softmax as a proximity operator -/

variable {ι : Type*} [Fintype ι]

/-- The **softmax** operator `x ↦ (exp (x i) / ∑ j, exp (x j))ᵢ` on the Euclidean space, the
multiplicative update of the vector `(1, …, 1)` with exponents `x i`. -/
noncomputable def softmax (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (entropicStep 1 (-x.ofLp))

/-- The entries of softmax. -/
theorem softmax_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    softmax x i = Real.exp (x i) / ∑ j, Real.exp (x j) := by
  simp [softmax, entropicStep]

/-- Softmax of `0` is the uniform vector. -/
theorem softmax_zero_apply (i : ι) : softmax (0 : EuclideanSpace ℝ ι) i = 1 / Fintype.card ι := by
  simp [softmax_apply]

/-- Softmax has values in the probability simplex. -/
theorem softmax_mem [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    (softmax x).ofLp ∈ probabilitySimplex ι :=
  entropicStep_mem (fun _ ↦ one_pos) _

/-- **The variational inequality of softmax**: `s = softmax x` maximizes `⟪y, x⟫ - negEntropy y`
over the simplex, and every other `y` in the simplex falls short by at least `‖y - s‖² / 2`. -/
theorem negEntropy_softmax_add_le [Nonempty ι] (x : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι}
    (hy : y.ofLp ∈ probabilitySimplex ι) :
    negEntropy (softmax x).ofLp + ⟪y - softmax x, x⟫_ℝ + ‖y - softmax x‖ ^ 2 / 2 ≤
      negEntropy y.ofLp := by
  have h1 : ∀ i, 0 < (1 : ι → ℝ) i := fun _ ↦ one_pos
  have hs := softmax_mem x
  have h0 : ∀ z : ι → ℝ, ∀ i, (softmax x).ofLp i = 0 → z i = 0 := fun z i hi ↦
    absurd hi (entropicStep_pos h1 _ i).ne'
  have ey := sum_mul_add_relativeEntropy_eq h1 (-x.ofLp) hy.2
  have es := sum_mul_add_relativeEntropy_eq h1 (-x.ofLp) hs.2
  change _ = relativeEntropy _ (softmax x).ofLp - _ at ey es
  rw [(relativeEntropy_eq_zero_iff hs hs (h0 _)).2 rfl] at es
  have hp := half_sum_abs_sub_sq_le_relativeEntropy hy hs (h0 _)
  have hn : ‖y - softmax x‖ ^ 2 ≤ (∑ i, |y i - softmax x i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa using sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i ↦ |y i - softmax x i|)
      fun i _ ↦ abs_nonneg _
  have hi : ⟪y - softmax x, x⟫_ℝ = ∑ i, x i * y i - ∑ i, x i * softmax x i := by
    simp [PiLp.inner_apply, mul_sub]
  simp only [relativeEntropy, Pi.one_apply, div_one, Pi.neg_apply, neg_mul, sum_neg_distrib]
    at ey es hp
  simp only [negEntropy, hi]
  linarith

/-- **Softmax is a proximity operator**, of the function `negEntropy y - ‖y‖² / 2` on the simplex,
`ψ` of [CombettesPesquet2020a, (2.19)][CombettesPesquet2020a]. That this function is convex is not
stated here; the proof does not need it. -/
theorem prox_negEntropy_sub_half_norm_sq [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    prox ((fun y : EuclideanSpace ℝ ι ↦ ((negEntropy y.ofLp - ‖y‖ ^ 2 / 2 : ℝ) : EReal)) +
      convexIndicator {y | y.ofLp ∈ probabilitySimplex ι}) x = softmax x := by
  refine HasSubgradientAt.prox_eq (hasSubgradientAt_coe_add_convexIndicator_iff_forall.2
    ⟨softmax_mem x, fun y hy ↦ ?_⟩)
  have h := negEntropy_softmax_add_le x hy
  have e : ‖y‖ ^ 2 = ‖softmax x‖ ^ 2 + 2 * ⟪y - softmax x, softmax x⟫_ℝ + ‖y - softmax x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  rw [inner_sub_right]
  linarith

/-- Softmax minus a constant vector is the proximity operator of a proper lower semicontinuous
convex function. The proof uses that the map is the gradient of the log-sum-exp function minus
`⟪c, ·⟫`. -/
theorem isProx_softmax_sub [Nonempty ι] (c : EuclideanSpace ℝ ι) :
    IsProx fun x ↦ softmax x - c := by
  refine isProx_of_le_of_le
    (h := fun x ↦ ⟪softmax x, x⟫_ℝ - negEntropy (softmax x).ofLp - ⟪c, x⟫_ℝ)
    (fun x z ↦ ?_) fun x z ↦ ?_
  · have h := negEntropy_softmax_add_le z (softmax_mem x)
    have := sq_nonneg ‖softmax x - softmax z‖
    simp only [inner_sub_left, inner_sub_right] at h ⊢
    linarith
  · have h := negEntropy_softmax_add_le x (softmax_mem z)
    have h2 := sq_nonneg ‖(softmax z - softmax x) - (z - x)‖
    rw [norm_sub_sq_real] at h2
    simp only [inner_sub_left, inner_sub_right] at h h2 ⊢
    linarith

/-- **Softmax, translated to vanish at `0`, is an activation operator**
[CombettesPesquet2020a, Example 2.23][CombettesPesquet2020a]; `softmax 0` is the uniform vector
(`ConvexAnalysis.softmax_zero_apply`). -/
theorem isProxActivation_softmax_sub [Nonempty ι] :
    IsProxActivation fun x : EuclideanSpace ℝ ι ↦ softmax x - softmax 0 :=
  isProxActivation_iff.2 ⟨isProx_softmax_sub _, sub_self _⟩

end Softmax

section Orthant

/-! ### The entropy with values in `EReal` -/

variable {ι : Type*} [Fintype ι]

/-- The negative entropy on the `ℓ₁` space as an extended valued function: `⊤` outside the closed
orthant, the function `ω` of [Beck, Example 9.10][Beck]. -/
noncomputable def orthantEntropy (x : PiLp 1 fun _ : ι ↦ ℝ) : EReal :=
  (negEntropy x.ofLp : EReal) + convexIndicator {y : PiLp 1 fun _ : ι ↦ ℝ | ∀ i, 0 ≤ y i} x

/-- On the closed orthant `orthantEntropy` is the negative entropy. -/
theorem orthantEntropy_of_nonneg {x : PiLp 1 fun _ : ι ↦ ℝ} (hx : ∀ i, 0 ≤ x i) :
    orthantEntropy x = negEntropy x.ofLp := by
  rw [orthantEntropy, convexIndicator_of_mem (by exact hx), add_zero]

/-- The domain of `orthantEntropy` is the closed orthant. -/
theorem effectiveDomain_orthantEntropy :
    effectiveDomain (orthantEntropy (ι := ι)) = {x | ∀ i, 0 ≤ x i} := by
  ext x
  rw [mem_effectiveDomain]
  constructor
  · intro h
    by_contra hx
    rw [orthantEntropy, convexIndicator_of_notMem hx, EReal.coe_add_top] at h
    exact lt_irrefl _ h
  · intro h
    rw [orthantEntropy_of_nonneg h]
    exact EReal.coe_lt_top _

/-- `orthantEntropy` is proper. -/
theorem isProper_orthantEntropy : IsProper (orthantEntropy (ι := ι)) := by
  refine ⟨fun x ↦ ?_, 0, ?_⟩
  · by_cases hx : ∀ i, 0 ≤ x i
    · rw [orthantEntropy_of_nonneg hx]
      exact EReal.bot_lt_coe _
    · rw [orthantEntropy, convexIndicator_of_notMem hx, EReal.coe_add_top]
      exact bot_lt_top
  · change (0 : PiLp 1 fun _ : ι ↦ ℝ) ∈ effectiveDomain _
    rw [effectiveDomain_orthantEntropy]
    exact fun _ ↦ le_rfl

/-- `orthantEntropy` is convex. -/
theorem convexFun_orthantEntropy : ConvexFun (orthantEntropy (ι := ι)) := by
  refine convexFun_coe_add_convexIndicator_iff.2 ⟨fun x hx y hy b c hb hc _ i ↦
    add_nonneg (mul_nonneg hb (hx i)) (mul_nonneg hc (hy i)), fun x hx y hy b c hb hc hbc ↦ ?_⟩
  simp only [negEntropy, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ Real.convexOn_mul_log.2 (hx i) (hy i) hb hc hbc

/-- `orthantEntropy` is lower semicontinuous. -/
theorem lowerSemicontinuous_orthantEntropy : LowerSemicontinuous (orthantEntropy (ι := ι)) := by
  have hc : IsClosed {y : PiLp 1 fun _ : ι ↦ ℝ | ∀ i, 0 ≤ y i} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const
      (PiLp.proj (𝕜 := ℝ) 1 (fun _ : ι ↦ ℝ) i).continuous
  exact (lowerSemicontinuous_coe_add_convexIndicator_iff hc).2 (Continuous.continuousOn
    (continuous_finsetSum _ fun i _ ↦ Real.continuous_mul_log.comp
      (PiLp.proj (𝕜 := ℝ) 1 (fun _ : ι ↦ ℝ) i).continuous)).lowerSemicontinuousOn

/-- Positive vectors are interior points of the domain of `orthantEntropy`. -/
theorem mem_interior_effectiveDomain_orthantEntropy {x : PiLp 1 fun _ : ι ↦ ℝ}
    (hx : ∀ i, 0 < x i) : x ∈ interior (effectiveDomain (orthantEntropy (ι := ι))) := by
  rw [effectiveDomain_orthantEntropy]
  refine mem_interior.2 ⟨⋂ i, {y | 0 < y i}, fun y hy i ↦ (mem_iInter.1 hy i).le,
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
      (PiLp.proj (𝕜 := ℝ) 1 (fun _ : ι ↦ ℝ) i).continuous,
    mem_iInter.2 hx⟩

/-- **The entropy has subgradients only at positive vectors**: if `L` is a subgradient of
`orthantEntropy` at `b`, then all `b i > 0`; at a vector with `b i = 0` the slope in direction `i`
is `-∞`. -/
theorem pos_of_forall_orthantEntropy_le {b : PiLp 1 fun _ : ι ↦ ℝ}
    {L : StrongDual ℝ (PiLp 1 fun _ : ι ↦ ℝ)}
    (hL : ∀ y, orthantEntropy b + (L (y - b) : ℝ) ≤ orthantEntropy y) (i : ι) : 0 < b i := by
  classical
  have hb : ∀ i, 0 ≤ b i := by
    have h : b ∈ effectiveDomain (orthantEntropy (ι := ι)) := by
      rw [mem_effectiveDomain, lt_top_iff_ne_top]
      intro h
      have h0 := hL 0
      rw [h, EReal.top_add_coe, orthantEntropy_of_nonneg fun _ ↦ le_rfl, top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    rwa [effectiveDomain_orthantEntropy] at h
  refine (hb i).lt_of_ne' fun h0 ↦ ?_
  set e : PiLp 1 fun _ : ι ↦ ℝ := WithLp.toLp 1 (Pi.single i 1)
  set s := Real.exp (L e - 1) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hy : ∀ j, (b + s • e) j = if j = i then s else b j := fun j ↦ by
    by_cases hj : j = i
    · subst hj
      simp [e, h0]
    · simp [e, hj]
  have h := hL (b + s • e)
  rw [orthantEntropy_of_nonneg hb, orthantEntropy_of_nonneg fun j ↦ by
    rw [hy]; split_ifs; exacts [hs0.le, hb j], ← EReal.coe_add, EReal.coe_le_coe_iff,
    add_sub_cancel_left, map_smul, smul_eq_mul] at h
  have h1 : negEntropy (b + s • e).ofLp = negEntropy b.ofLp + s * Real.log s := by
    simp only [negEntropy, hy]
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase (a := i) _ _ (mem_univ i), h0,
      sum_congr rfl fun j hj ↦ by rw [ite_eq_right (ne_of_mem_erase hj)]]
    simp
    ring
  rw [h1, hs, Real.log_exp] at h
  nlinarith

/-- The interior of the domain of `orthantEntropy` consists of the positive vectors. -/
theorem mem_interior_effectiveDomain_orthantEntropy_iff {x : PiLp 1 fun _ : ι ↦ ℝ} :
    x ∈ interior (effectiveDomain (orthantEntropy (ι := ι))) ↔ ∀ i, 0 < x i := by
  classical
  refine ⟨fun hx i ↦ ?_, mem_interior_effectiveDomain_orthantEntropy⟩
  rw [effectiveDomain_orthantEntropy, mem_interior_iff_mem_nhds] at hx
  -- `x - s e_i` still has nonnegative entries for some `s > 0`
  have hc : Tendsto (fun s : ℝ ↦ x - s • WithLp.toLp 1 (Pi.single i 1)) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous fun s : ℝ ↦ x - s • (WithLp.toLp 1 (Pi.single i 1) :
      PiLp 1 fun _ : ι ↦ ℝ) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((hc.eventually hx).and self_mem_nhdsWithin).exists
  have h := hs i
  simp only [PiLp.sub_apply, PiLp.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h
  linarith [mem_Ioi.1 hs0]

/-- `ConvexAnalysis.negEntropyDeriv` is the derivative of `orthantEntropy` wherever this function
has a subgradient, the hypothesis on `ω` of
`ConvexAnalysis.exists_forall_isMirrorStep_mem_interior`. -/
theorem hasFDerivAt_orthantEntropy_of_forall_le (b : PiLp 1 fun _ : ι ↦ ℝ)
    (L : StrongDual ℝ (PiLp 1 fun _ : ι ↦ ℝ))
    (hL : ∀ y, orthantEntropy b + (L (y - b) : ℝ) ≤ orthantEntropy y) :
    b ∈ interior (effectiveDomain (orthantEntropy (ι := ι))) ∧
      HasFDerivAt (fun y ↦ (orthantEntropy y).toReal) (negEntropyDeriv b) b := by
  have hb := pos_of_forall_orthantEntropy_le hL
  have hi := mem_interior_effectiveDomain_orthantEntropy hb
  refine ⟨hi, (hasFDerivAt_negEntropy hb).congr_of_eventuallyEq ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 hi] with y hy
  rw [effectiveDomain_orthantEntropy] at hy
  rw [orthantEntropy_of_nonneg hy, EReal.toReal_coe]

/-- **Entropic mirror descent on a closed convex part `C` of the simplex**, where the step has no
closed form in general: from a positive vector `x₀ ∈ C` there is, for every choice of functionals
`G k y` and steps `T k y > 0`, a run of mirror steps on `C` for the negative entropy whose iterates
are all positive. So the general rates of `MirrorDescent.lean` apply to it. It is
`ConvexAnalysis.exists_forall_isMirrorStep_mem_interior` for `orthantEntropy`; for the whole simplex
the step is `ConvexAnalysis.entropicStep`. -/
theorem exists_forall_isMirrorStep_negEntropy {C : Set (PiLp 1 fun _ : ι ↦ ℝ)}
    (hC : IsClosed C) (hcv : Convex ℝ C) (hCs : C ⊆ l1Simplex ι)
    (G : ℕ → (PiLp 1 fun _ : ι ↦ ℝ) → StrongDual ℝ (PiLp 1 fun _ : ι ↦ ℝ))
    {T : ℕ → (PiLp 1 fun _ : ι ↦ ℝ) → ℝ} (hT : ∀ k y, 0 < T k y) {x₀ : PiLp 1 fun _ : ι ↦ ℝ}
    (hx₀ : x₀ ∈ C) (hpos : ∀ i, 0 < x₀ i) :
    ∃ x : ℕ → PiLp 1 fun _ : ι ↦ ℝ, x 0 = x₀ ∧ ∀ k, (∀ i, 0 < x k i) ∧
      IsMirrorStep C 0 negEntropyDeriv (T k (x k)) (G k (x k)) (x k) (x (k + 1)) := by
  have hdom := effectiveDomain_convexIndicator (C := C)
  have hw : StrongConvexOn C 1 fun y ↦ (orthantEntropy y).toReal := by
    have he : ∀ y ∈ C, (orthantEntropy y).toReal = negEntropy y.ofLp := fun y hy ↦ by
      rw [orthantEntropy_of_nonneg (hCs hy).1, EReal.toReal_coe]
    refine ⟨hcv, fun y hy z hz b c hb hc hbc ↦ ?_⟩
    simp only [he y hy, he z hz, he _ (hcv hy hz hb hc hbc)]
    exact strongConvexOn_negEntropy.2 (hCs hy) (hCs hz) hb hc hbc
  obtain ⟨x, h0, hx⟩ := exists_forall_isMirrorStep_mem_interior (g := convexIndicator C)
    (ω := orthantEntropy) (w' := negEntropyDeriv) (σ := 1) (T := T) (x₀ := x₀)
    (convexFun_convexIndicator_iff.2 hcv) (isProper_convexIndicator_iff.2 ⟨x₀, hx₀⟩)
    (lowerSemicontinuous_convexIndicator_iff.2 hC) convexFun_orthantEntropy
    isProper_orthantEntropy lowerSemicontinuous_orthantEntropy
    (by rw [hdom, effectiveDomain_orthantEntropy]; exact fun y hy ↦ (hCs hy).1)
    (by rw [hdom]; exact hw) one_pos hasFDerivAt_orthantEntropy_of_forall_le G
    (fun k y _ ↦ hT k y)
    ⟨by rw [hdom]; exact hx₀, mem_interior_effectiveDomain_orthantEntropy hpos⟩
  refine ⟨x, h0, fun k ↦ ?_⟩
  obtain ⟨hmem, -, h1, h2⟩ := hx k
  constructor
  · exact mem_interior_effectiveDomain_orthantEntropy_iff.1 hmem.2
  · rw [hdom] at h1 h2
    refine ⟨h1, fun y hy ↦ ?_⟩
    simpa [convexIndicator_of_mem h1, convexIndicator_of_mem hy] using h2 y hy

end Orthant

section Rates

/-! ### Rates from the uniform distribution -/

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {x a : ℕ → ι → ℝ} {t : ℕ → ℝ} {u : ι → ℝ}
  {L : ℝ} {N : ℕ}

/-- The uniform vector lies in the simplex. -/
theorem uniform_mem_probabilitySimplex [Nonempty ι] :
    (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) ∈ probabilitySimplex ι :=
  ⟨fun _ ↦ by positivity, by simp⟩

/-- **The relative entropy to the uniform vector** on `n` points is at most `log n`
[Beck, Example 9.17][Beck]. -/
theorem relativeEntropy_uniform_le (hu : u ∈ probabilitySimplex ι) :
    relativeEntropy u (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) ≤ Real.log (Fintype.card ι) := by
  have h : ∀ i, u i * Real.log (u i / (Fintype.card ι : ℝ)⁻¹) ≤ u i * Real.log (Fintype.card ι) :=
    fun i ↦ by
      have : Nonempty ι := ⟨i⟩
      have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
      have h1 : u i ≤ 1 := hu.2 ▸ single_le_sum (fun j _ ↦ hu.1 j) (mem_univ i)
      rcases (hu.1 i).eq_or_lt with h | h
      · simp [← h]
      · refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) h.le
        rw [div_inv_eq_mul]
        exact mul_le_of_le_one_left hn.le h1
  refine (sum_le_sum fun i _ ↦ h i).trans_eq ?_
  rw [← sum_mul, hu.2, one_mul]

/-- Iterates of the multiplicative update from a positive vector stay positive. -/
theorem entropicDescent_pos (hx0 : ∀ i, 0 < x 0 i)
    (hx : ∀ k < N, x (k + 1) = entropicStep (x k) (t k • a k)) : ∀ k ≤ N, ∀ i, 0 < x k i
  | 0, _ => hx0
  | k + 1, hk => fun i ↦ by
    rw [hx k hk]
    exact entropicStep_pos (entropicDescent_pos hx0 hx k (Nat.le_of_succ_le hk)) _ i

/-- The iterates of the multiplicative update form a run of mirror descent. -/
private theorem isMirrorStep_of_entropicDescent [Nonempty ι] (hx0 : ∀ i, 0 < x 0 i)
    (hx : ∀ k < N, x (k + 1) = entropicStep (x k) (t k • a k)) (k : ℕ) (hk : k < N) :
    IsMirrorStep (l1Simplex ι) 0 negEntropyDeriv (t k) (l1Dual (a k)) (WithLp.toLp 1 (x k))
      (WithLp.toLp 1 (x (k + 1))) := by
  rw [hx k hk]
  exact isMirrorStep_entropicStep (entropicDescent_pos hx0 hx k hk.le) _ _

/-- The derivative of the entropy within the simplex at the iterates. -/
private theorem hasFDerivWithinAt_of_entropicDescent (hx0 : ∀ i, 0 < x 0 i)
    (hx : ∀ k < N, x (k + 1) = entropicStep (x k) (t k • a k)) (k : ℕ) (hk : k ≤ N) :
    HasFDerivWithinAt (fun x : PiLp 1 fun _ : ι ↦ ℝ ↦ negEntropy x.ofLp)
      (negEntropyDeriv (WithLp.toLp 1 (x k))) (l1Simplex ι) (WithLp.toLp 1 (x k)) :=
  (hasFDerivAt_negEntropy fun i ↦ entropicDescent_pos hx0 hx k hk i).hasFDerivWithinAt

/-- The uniform start: positive, in the simplex, and at Bregman distance at most `log n`. -/
private theorem uniform_start [Nonempty ι] (h0 : x 0 = fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
    (hu : u ∈ probabilitySimplex ι) :
    (∀ i, 0 < x 0 i) ∧ x 0 ∈ probabilitySimplex ι ∧
      bregmanDist (fun x : PiLp 1 fun _ : ι ↦ ℝ ↦ negEntropy x.ofLp) negEntropyDeriv
        (WithLp.toLp 1 u) (WithLp.toLp 1 (x 0)) ≤ Real.log (Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hpos : ∀ i, 0 < x 0 i := fun i ↦ by
    rw [h0]
    positivity
  have hmem : x 0 ∈ probabilitySimplex ι := h0 ▸ uniform_mem_probabilitySimplex
  refine ⟨hpos, hmem, ?_⟩
  rw [bregmanDist_negEntropy hu hmem hpos, h0]
  exact relativeEntropy_uniform_le hu

/-- **The rate of entropic mirror descent** [Beck, Example 9.17, (9.26)][Beck]: let `x 0` be the
uniform vector on `n` points, `a k` subgradients of `f` on the simplex at `x k` with `|a k i| ≤ L`,
and `x (k + 1) = entropicStep (x k) (τ • a k)` with `τ = √(2 log n) / (L √(N + 1))`. Then the least
of `f (x 0), …, f (x N)` is at most `√(2 log n) L / √(N + 1)` above `f u`, for every `u` in the
simplex. -/
theorem entropicDescent_bestValue_sub_le_of_const [Nonempty ι]
    (h0 : x 0 = fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
    (hx : ∀ k < N, x (k + 1) =
      entropicStep (x k) ((√(2 * Real.log (Fintype.card ι)) / (L * √(N + 1))) • a k))
    (ha : ∀ k ≤ N, ∀ y ∈ probabilitySimplex ι, f (x k) + ∑ i, a k i * (y i - x k i) ≤ f y)
    (hL : ∀ k ≤ N, ∀ i, |a k i| ≤ L) (hu : u ∈ probabilitySimplex ι) :
    bestValue f x N - f u ≤ √(2 * Real.log (Fintype.card ι)) * L / √(N + 1) := by
  obtain ⟨hpos, hmem, hB⟩ := uniform_start h0 hu
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0 N.zero_le (Classical.arbitrary ι))
  have h1 := mirrorDescent_bestValue_sub_le_of_const (N := N) (L := L)
    (f := fun y : PiLp 1 fun _ : ι ↦ ℝ ↦ f y.ofLp) (x := fun k ↦ WithLp.toLp 1 (x k))
    (g := fun k ↦ l1Dual (a k)) (u := WithLp.toLp 1 u) (Θ := Real.log (Fintype.card ι))
    strongConvexOn_negEntropy one_pos hmem
    (fun k hk ↦ by
      rw [mul_one]
      exact isMirrorStep_of_entropicDescent (t := fun _ ↦ _) hpos hx k hk)
    (hasFDerivWithinAt_of_entropicDescent (t := fun _ ↦ _) hpos hx)
    (fun k hk y hy ↦ by simpa using ha k hk y.ofLp hy) hu
    (fun k hk ↦ norm_l1Dual_le hL0 (hL k hk)) hB
  rw [Real.sqrt_one, one_mul] at h1
  exact h1

/-- **The rate for the mean of the iterates** of entropic mirror descent: if `f` is convex on
the simplex, the bound of
`ConvexAnalysis.entropicDescent_bestValue_sub_le_of_const` holds for the value of `f` at
`(N + 1)⁻¹ ∑_{k ≤ N} x k`. -/
theorem entropicDescent_average_sub_le_of_const [Nonempty ι]
    (hf : ConvexOn ℝ (probabilitySimplex ι) f) (h0 : x 0 = fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
    (hx : ∀ k < N, x (k + 1) =
      entropicStep (x k) ((√(2 * Real.log (Fintype.card ι)) / (L * √(N + 1))) • a k))
    (ha : ∀ k ≤ N, ∀ y ∈ probabilitySimplex ι, f (x k) + ∑ i, a k i * (y i - x k i) ≤ f y)
    (hL : ∀ k ≤ N, ∀ i, |a k i| ≤ L) (hu : u ∈ probabilitySimplex ι) :
    f ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x k) - f u ≤
      √(2 * Real.log (Fintype.card ι)) * L / √(N + 1) := by
  obtain ⟨hpos, hmem, hB⟩ := uniform_start h0 hu
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0 N.zero_le (Classical.arbitrary ι))
  have hf' : ConvexOn ℝ (l1Simplex ι) fun y : PiLp 1 fun _ : ι ↦ ℝ ↦ f y.ofLp :=
    ⟨strongConvexOn_negEntropy.1, fun y hy z hz b c hb hc hbc ↦ hf.2 hy hz hb hc hbc⟩
  have h1 := mirrorDescent_average_sub_le_of_const (N := N) (L := L)
    (x := fun k ↦ WithLp.toLp 1 (x k)) (g := fun k ↦ l1Dual (a k)) (u := WithLp.toLp 1 u)
    (Θ := Real.log (Fintype.card ι)) hf' strongConvexOn_negEntropy one_pos hmem
    (fun k hk ↦ by
      rw [mul_one]
      exact isMirrorStep_of_entropicDescent (t := fun _ ↦ _) hpos hx k hk)
    (hasFDerivWithinAt_of_entropicDescent (t := fun _ ↦ _) hpos hx)
    (fun k hk y hy ↦ by simpa using ha k hk y.ofLp hy) hu
    (fun k hk ↦ norm_l1Dual_le hL0 (hL k hk)) hB
  rw [Real.sqrt_one, one_mul, WithLp.ofLp_smul, WithLp.ofLp_sum] at h1
  exact h1

/-- **Entropic mirror descent with dynamic steps** ([Beck, Theorem 9.18 (b)][Beck] on the simplex):
from the uniform vector on `n` points with the steps `√2 / (L √(k + 1))`, `L > 0`, the least of
`f (x 0), …, f (x N)` is at most `L (log n + 1 + log (N + 1)) / (√2 √(N + 1))` above `f u`, for
every `u` in the simplex. -/
theorem entropicDescent_bestValue_sub_le_of_dynamic [Nonempty ι]
    (h0 : x 0 = fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
    (hx : ∀ k < N, x (k + 1) = entropicStep (x k) ((√2 / (L * √(k + 1))) • a k))
    (ha : ∀ k ≤ N, ∀ y ∈ probabilitySimplex ι, f (x k) + ∑ i, a k i * (y i - x k i) ≤ f y)
    (hL0 : 0 < L) (hL : ∀ k ≤ N, ∀ i, |a k i| ≤ L) (hu : u ∈ probabilitySimplex ι) :
    bestValue f x N - f u ≤
      L * (Real.log (Fintype.card ι) + 1 + Real.log (N + 1)) / (√2 * √(N + 1)) := by
  obtain ⟨hpos, hmem, hB⟩ := uniform_start h0 hu
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ k : ℕ, t k = √(2 * 1) / (L * √((k : ℝ) + 1)) := ⟨_, fun _ ↦ rfl⟩
  have hx' : ∀ k < N, x (k + 1) = entropicStep (x k) (t k • a k) := fun k hk ↦ by
    rw [ht, mul_one]
    exact hx k hk
  have hcond : ∀ k ≤ N, t k * ‖l1Dual (a k)‖ ≤ √(2 * 1) / √((k : ℝ) + 1) := fun k hk ↦ by
    have hn : ‖l1Dual (a k)‖ ≤ L := norm_l1Dual_le hL0.le (hL k hk)
    exact (dynamicStep_conditions (σ := 1) (t := t k) (g := l1Dual (a k)) (k := k) hL0 hn
      (Or.inl (ht k))).2
  have h1 := mirrorDescent_bestValue_sub_le_of_dynamic (N := N) (L := L)
    (f := fun y : PiLp 1 fun _ : ι ↦ ℝ ↦ f y.ofLp) (x := fun k ↦ WithLp.toLp 1 (x k))
    (g := fun k ↦ l1Dual (a k)) (u := WithLp.toLp 1 u) (t := t)
    strongConvexOn_negEntropy one_pos hmem
    (fun k hk ↦ isMirrorStep_of_entropicDescent hpos hx' k hk)
    (hasFDerivWithinAt_of_entropicDescent hpos hx')
    (fun k hk y hy ↦ by simpa using ha k hk y.ofLp hy) hu hL0 (fun k _ ↦ (ht k).ge) hcond
  rw [mul_one] at h1
  refine LE.le.trans h1 ?_
  gcongr

end Rates

section Euclidean

/-! ### The Euclidean bound for comparison -/

variable {ι : Type*} [Fintype ι]

/-- **The projected subgradient method on the simplex** [Beck, Example 9.17][Beck], sharper than
(9.24) there, which has `√2` for `√(1 - 1/n)`: for the start `x 0 = (1/n, …, 1/n)`, subgradients
`a k` of `f` on the simplex with `‖a k‖₂ ≤ L` and the constant steps `√(1 - 1/n) / (L √(N + 1))`,
the least of `f (x 0), …, f (x N)` is at most `√(1 - 1/n) L / √(N + 1)` above `f u`, for every `u`
in the simplex. It is the general rate of mirror descent for `w = ‖·‖² / 2`, with
`‖u - x 0‖² / 2 ≤ (1 - 1/n) / 2`. The entropic method has `√(2 log n)` instead of `√(1 - 1/n)`, but
the largest entry of `a k` instead of its Euclidean norm
(`ConvexAnalysis.entropicDescent_bestValue_sub_le_of_const`). -/
theorem projectedSubgradient_simplex_bestValue_sub_le [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ}
    {x a : ℕ → EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ ι} {L : ℝ} {N : ℕ}
    (h0 : ∀ i, x 0 i = (Fintype.card ι : ℝ)⁻¹)
    (hx : ∀ k < N, IsProxAt (convexIndicator {y | y.ofLp ∈ probabilitySimplex ι}) (x (k + 1))
      (x k - (√(1 - (Fintype.card ι : ℝ)⁻¹) / (L * √(N + 1))) • a k))
    (ha : ∀ k ≤ N, ∀ y : EuclideanSpace ℝ ι, y.ofLp ∈ probabilitySimplex ι →
      f (x k) + inner ℝ (a k) (y - x k) ≤ f y)
    (hL : ∀ k ≤ N, ‖a k‖ ≤ L) (hu : u.ofLp ∈ probabilitySimplex ι) :
    bestValue f x N - f u ≤ √(1 - (Fintype.card ι : ℝ)⁻¹) * L / √(N + 1) := by
  set C : Set (EuclideanSpace ℝ ι) := {y | y.ofLp ∈ probabilitySimplex ι}
  have hC : Convex ℝ C := fun y hy z hz b c hb hc hbc ↦ convex_probabilitySimplex hy hz hb hc hbc
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hx0 : x 0 ∈ C := by
    have : (x 0).ofLp = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ := funext h0
    change (x 0).ofLp ∈ probabilitySimplex ι
    rw [this]
    exact uniform_mem_probabilitySimplex
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 N.zero_le)
  have hB : bregmanDist (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 / 2) (innerSL ℝ) u (x 0) ≤
      (1 - (Fintype.card ι : ℝ)⁻¹) / 2 := by
    rw [bregmanDist_half_norm_sq, EuclideanSpace.real_norm_sq_eq]
    have h1 : ∀ i, (u - x 0) i ^ 2 ≤ u i - 2 * (Fintype.card ι : ℝ)⁻¹ * u i +
        (Fintype.card ι : ℝ)⁻¹ ^ 2 := fun i ↦ by
      have h2 : u i ≤ 1 := hu.2 ▸ single_le_sum (fun j _ ↦ hu.1 j) (mem_univ i)
      rw [PiLp.sub_apply, h0]
      nlinarith [mul_le_mul_of_nonneg_left h2 (hu.1 i)]
    have h3 := sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hu.2, sum_const, card_univ, nsmul_eq_mul] at h3
    have e : (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)⁻¹ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
      field_simp
    rw [e] at h3
    linarith
  have h1 := mirrorDescent_bestValue_sub_le_of_const (N := N) (L := L) (f := f) (x := x)
    (g := fun k ↦ innerSL ℝ (a k)) (Θ := (1 - (Fintype.card ι : ℝ)⁻¹) / 2)
    (strongConvexOn_half_norm_sq hC) one_pos hx0
    (fun k hk ↦ (isMirrorStep_zero_innerSL_iff hC ⟨_, hx0⟩ (by positivity)).2 (by
      rw [mul_one, mul_div_cancel₀ _ two_ne_zero]
      exact hx k hk))
    (fun k _ ↦ (hasFDerivAt_half_norm_sq _).hasFDerivWithinAt)
    (fun k hk y hy ↦ by simpa only [innerSL_apply_apply] using ha k hk y hy) hu
    (fun k hk ↦ by rw [innerSL_apply_norm]; exact hL k hk) hB
  rwa [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_one, one_mul] at h1

end Euclidean

section Regret

/-! ### Multiplicative weights -/

variable {ι : Type*} [Fintype ι] {x a : ℕ → ι → ℝ} {u : ι → ℝ} {η L : ℝ} {N : ℕ}

/-- **The regret of the multiplicative weights method**: let `x 0` be the uniform vector on `n`
points and `x (k + 1) = entropicStep (x k) (η • a k)` for losses `a k` with `|a k i| ≤ L`, which may
depend on `k` and on the past in any way; the update after the last loss is not used. Then
`∑_{k < N} ∑ i, a k i (x k i - u i) ≤ log n / η + η N L² / 2` for `η > 0` and every `u` in the
simplex. It is `ConvexAnalysis.mirrorDescent_sum_le` for the entropy. -/
theorem multiplicativeWeights_regret_le [Nonempty ι] (hη : 0 < η)
    (h0 : x 0 = fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
    (hx : ∀ k, k + 1 < N → x (k + 1) = entropicStep (x k) (η • a k))
    (hL : ∀ k < N, ∀ i, |a k i| ≤ L) (hu : u ∈ probabilitySimplex ι) :
    ∑ k ∈ range N, ∑ i, a k i * (x k i - u i) ≤
      Real.log (Fintype.card ι) / η + η * N * L ^ 2 / 2 := by
  obtain ⟨hpos, hmem, hB⟩ := uniform_start h0 hu
  rcases N with _ | N
  · simpa using div_nonneg (Real.log_natCast_nonneg _) hη.le
  have hx : ∀ k < N, x (k + 1) = entropicStep (x k) (η • a k) := fun k hk ↦
    hx k (Nat.succ_lt_succ hk)
  have h1 := mirrorDescent_sum_mul_le (N := N) (x := fun k ↦ WithLp.toLp 1 (x k))
    (g := fun k ↦ l1Dual (a k)) (u := WithLp.toLp 1 u) (t := fun _ ↦ η) strongConvexOn_negEntropy
    one_pos hmem (isMirrorStep_of_entropicDescent hpos hx)
    (hasFDerivWithinAt_of_entropicDescent (t := fun _ ↦ η) hpos hx) hu
  have h3 : ∑ k ∈ range (N + 1), η ^ 2 * ‖l1Dual (a k)‖ ^ 2 / (2 * 1) ≤
      ((N + 1 : ℕ) : ℝ) * (η ^ 2 * L ^ 2 / 2) := by
    refine (sum_le_sum fun k hk ↦ ?_).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
    have hk := mem_range.1 hk
    have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL k hk (Classical.arbitrary ι))
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_l1Dual_le hL0 (hL k hk)) 2
    rw [mul_one]
    gcongr
  simp only [l1Dual_apply, PiLp.sub_apply, ← mul_sum] at h1
  have h4 : η * ∑ k ∈ range (N + 1), ∑ i, a k i * (x k i - u i) ≤
      Real.log (Fintype.card ι) + ((N + 1 : ℕ) : ℝ) * (η ^ 2 * L ^ 2 / 2) := by linarith
  rw [← le_div_iff₀' hη] at h4
  refine h4.trans_eq ?_
  field_simp

/-- **The regret of the multiplicative weights method with the best constant step**
`η = √(2 log n / N) / L`: at most `L √(2 N log n)` after `N` steps, for losses with `|a k i| ≤ L`.
The average regret per step is at most `L √(2 log n / N)`. -/
theorem multiplicativeWeights_regret_le_sqrt [Nonempty ι]
    (h0 : x 0 = fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
    (hx : ∀ k, k + 1 < N → x (k + 1) =
      entropicStep (x k) ((√(2 * Real.log (Fintype.card ι) / N) / L) • a k))
    (hL : ∀ k < N, ∀ i, |a k i| ≤ L) (hu : u ∈ probabilitySimplex ι) :
    ∑ k ∈ range N, ∑ i, a k i * (x k i - u i) ≤ L * √(2 * N * Real.log (Fintype.card ι)) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0 hN (Classical.arbitrary ι))
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  rcases hL0.eq_or_lt with rfl | hL0
  · refine (sum_eq_zero fun k hk ↦ sum_eq_zero fun i _ ↦ ?_).le.trans (by simp)
    rw [abs_nonpos_iff.1 (hL k (mem_range.1 hk) i), zero_mul]
  rcases hn.eq_or_lt with h1 | h1
  · -- on one point the simplex is a single vector
    have hs : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1.symm.le
    have hone : ∀ v ∈ probabilitySimplex ι, ∀ i, v i = 1 := fun v hv i ↦ by
      rw [← hv.2, Fintype.sum_subsingleton _ i]
    have hpos := (uniform_start h0 hu).1
    have hxs : ∀ k < N, x k ∈ probabilitySimplex ι := fun k hk ↦
      mem_of_forall_isMirrorStep (x := fun k ↦ WithLp.toLp 1 (x k)) (g := fun k ↦ l1Dual (a k))
        (t := fun _ ↦ √(2 * Real.log (Fintype.card ι) / N) / L) (N := k) (uniform_start h0 hu).2.1
        (isMirrorStep_of_entropicDescent hpos fun j hj ↦ hx j (by omega)) k le_rfl
    refine (sum_eq_zero fun k hk ↦ sum_eq_zero fun i _ ↦ ?_).le.trans (by positivity)
    rw [hone _ (hxs k (mem_range.1 hk)), hone _ hu, sub_self, mul_zero]
  · have hlog : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast h1)
    set l := Real.log (Fintype.card ι) with hl
    have hη : 0 < √(2 * l / N) / L := by positivity
    refine (multiplicativeWeights_regret_le hη h0 hx hL hu).trans_eq ?_
    have e1 : √(2 * N * l) = N * √(2 * l / N) := by
      rw [show 2 * N * l = (N : ℝ) ^ 2 * (2 * l / N) by field_simp, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hN'.le]
    have e2 := Real.sq_sqrt (show 0 ≤ 2 * l / N by positivity)
    have hs : 0 < √(2 * l / N) := by positivity
    rw [e1]
    set s := √(2 * l / N)
    have e3 : l = s ^ 2 * N / 2 := by rw [e2]; field_simp
    rw [← hl, e3]
    field_simp
    ring

end Regret

end ConvexAnalysis
