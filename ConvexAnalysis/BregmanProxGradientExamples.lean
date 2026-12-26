/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.BregmanProxGradient
public import ConvexAnalysis.EntropicMirrorDescent

/-!
# Bregman proximal gradient methods with explicit steps

Two instances of the method of `BregmanProxGradient.lean`, stated for vectors `ι → ℝ` with explicit
formulas for the steps.

* **The exponentiated gradient method** on the probability simplex, with the negative entropy: for a
  convex function whose partial derivatives are Lipschitz for the `ℓ₁` norm, the multiplicative
  updates converge at the rate `L log n / N` from the uniform vector, and the iterates converge.
* **Poisson inverse problems** on the positive orthant, with the Burg entropy `-∑ log x j`: the
  function `∑ ((A x) i - b i log ((A x) i))` in general has no Lipschitz gradient, but it is smooth
  relative to the Burg entropy with the constant `∑ b i`. This is the example of [Bauschke, Bolte
  and Teboulle][BauschkeBolteTeboulle2017].

## Main definitions

* `ConvexAnalysis.poissonLoss A b x`: `∑ i, ((A x) i - b i log ((A x) i))`, the negative
  log-likelihood of Poisson data `b` up to a constant, and its gradient
  `ConvexAnalysis.poissonGradient`.

## Main statements

* `ConvexAnalysis.exponentiatedGradient_sub_le`,
  `ConvexAnalysis.exponentiatedGradient_sub_le_of_uniform`: the rate on the simplex;
  `ConvexAnalysis.exponentiatedGradient_exists_tendsto`: convergence of the iterates.
* `ConvexAnalysis.negEntropyProxGrad_sub_le`, `ConvexAnalysis.negEntropyProxGrad_exists_tendsto`:
  the same for mirror steps on a convex part `C` of the simplex and an additional term `g`, where
  the steps have no closed form in general. For closed `C` and `g = 0` they exist by
  `ConvexAnalysis.exists_forall_isMirrorStep_negEntropy`.
* `ConvexAnalysis.bregmanDist_poissonLoss_le`: **relative smoothness of the Poisson loss**
  [BauschkeBolteTeboulle2017, Lemma 7][BauschkeBolteTeboulle2017].
* `ConvexAnalysis.poissonBurg_sub_le`: the iteration
  `x (k + 1) j = x k j / (1 + x k j ∂ⱼ f (x k) / L)`, `L ≥ ∑ b i`, stays positive and has the rate
  `f (x N) - f u ≤ L / N ∑ j, (u j / x 0 j - 1 - log (u j / x 0 j))`.
* `ConvexAnalysis.not_exists_lipschitz_poisson`: in one variable, the gradient `1 - 1 / x` of
  `x - log x` is not Lipschitz on `(0, ∞)`.

## Implementation notes

**The proof of relative smoothness** bounds the Bregman distances directly. With
`φ s = s - 1 - log s` the distance of the Burg entropy is `∑ φ (x j / y j)`, that of the loss is
`∑ b i φ ((A x) i / (A y) i)`, and `(A x) i / (A y) i` is a convex combination of the `x j / y j`.
The source compares the second derivatives.

**The norm** of `ι → ℝ` plays no role in the second example, since relative smoothness does not
mention it. In the first one the `ℓ₁` norm enters through the space `PiLp 1` of
`EntropicMirrorDescent.lean`.

**Related work.** See `BregmanProxGradient.lean`; ReasBook and optlib have no such examples.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], MOS-SIAM Series on Optimization, SIAM,
  2017, Section 10.9.2.
* [H. H. Bauschke, J. Bolte, M. Teboulle, *A descent lemma beyond Lipschitz gradient continuity:
  first-order methods revisited and applications*][BauschkeBolteTeboulle2017], Math. Oper. Res. 42,
  2017, Section 5 (the numbers are those of the authors' version).

## Tags

exponentiated gradient, negative entropy, Burg entropy, Poisson inverse problem, relative
smoothness, probability simplex
-/

@[expose] public section

open Set Filter Topology Finset Matrix

namespace ConvexAnalysis

section Simplex

/-! ### The exponentiated gradient method on the simplex -/

variable {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ} {G : (ι → ℝ) → ι → ℝ} {L : ℝ}
  {x : ℕ → ι → ℝ} {u : ι → ℝ} {N : ℕ}

/-- The hypotheses of the theorems on the Bregman proximal gradient method, for the negative entropy
on a convex part `C` of the simplex in the `ℓ₁` space. -/
private theorem negEntropy_setting {C : Set (ι → ℝ)} (hCs : C ⊆ probabilitySimplex ι)
    (hf : ConvexOn ℝ C f)
    (hG : ∀ y ∈ C, HasFDerivWithinAt f (∑ i, G y i • ContinuousLinearMap.proj (R := ℝ) i) C y)
    (hL0 : 0 < L) (hL : ∀ y ∈ C, ∀ z ∈ C, ∀ i, |G y i - G z i| ≤ L * ∑ j, |y j - z j|) :
    ConvexOn ℝ {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C} (fun y ↦ f y.ofLp) ∧
      (∀ y ∈ {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C},
        HasFDerivWithinAt (fun y : PiLp 1 fun _ : ι ↦ ℝ ↦ f y.ofLp)
          (l1Dual (G y.ofLp)) {y | y.ofLp ∈ C} y) ∧
      StrongConvexOn {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C} 1 (fun y ↦ negEntropy y.ofLp) ∧
      ∀ y ∈ {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C},
        ∀ z ∈ {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C},
        HasFDerivWithinAt (fun x : PiLp 1 fun _ : ι ↦ ℝ ↦ negEntropy x.ofLp)
          (negEntropyDeriv z) {y | y.ofLp ∈ C} z →
        bregmanDist (fun y : PiLp 1 fun _ : ι ↦ ℝ ↦ f y.ofLp) (fun y ↦ l1Dual (G y.ofLp)) y z ≤
          L * bregmanDist (fun x : PiLp 1 fun _ : ι ↦ ℝ ↦ negEntropy x.ofLp)
            negEntropyDeriv y z := by
  let e := PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι ↦ ℝ)
  have hfc : ConvexOn ℝ {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C} (fun y ↦ f y.ofLp) :=
    hf.comp_linearMap e.toLinearEquiv.toLinearMap
  have hd : ∀ y ∈ {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C},
      HasFDerivWithinAt (fun y : PiLp 1 fun _ : ι ↦ ℝ ↦ f y.ofLp)
        (l1Dual (G y.ofLp)) {y | y.ofLp ∈ C} y := fun y hy ↦ by
    have h := (hG y.ofLp hy).comp y (e.hasFDerivAt.hasFDerivWithinAt (s := {y | y.ofLp ∈ C}))
      fun z hz ↦ hz
    refine h.congr_fderiv ?_
    ext w
    simp [e, sum_apply]
  have hw : StrongConvexOn {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C} 1
      (fun y ↦ negEntropy y.ofLp) :=
    ⟨hfc.1, fun y hy z hz _ _ ha hb hab ↦
      strongConvexOn_negEntropy.2 (hCs hy) (hCs hz) ha hb hab⟩
  refine ⟨hfc, hd, hw, fun y hy z hz hz' ↦ ?_⟩
  have h := Convex.bregmanDist_le_div_mul_bregmanDist hw one_pos hd hL0.le
    (fun y hy z hz ↦ ?_) hy hz hz'
  · rwa [div_one] at h
  · have h : l1Dual (G y.ofLp) - l1Dual (G z.ofLp) = l1Dual (G y.ofLp - G z.ofLp) := by
      ext w
      simp [sub_mul]
    rw [h, PiLp.norm_eq_of_L1]
    exact norm_l1Dual_le (by positivity) fun j ↦ by simpa using hL _ hy _ hz j

/-- **The entropic proximal gradient method on a convex part `C` of the simplex**, a special case of
[Beck, Theorem 10.81][Beck]: let `f` be convex on `C` with partial derivatives `G y i` within `C`,
`|G y i - G z i| ≤ L ∑ j, |y j - z j|` on `C`, `L > 0`, `g` any function, and let the positive
vectors `x k ∈ C` be a run of mirror steps on `C` for the negative entropy with the functionals
`G (x k)`, the term `g` and the step size `1 / L`. Then, with `F = f + g`,
`F (x N) - F u ≤ L / N ∑ i, u i log (u i / x 0 i)` for every `u ∈ C`. For closed `C` and `g = 0`
such a run exists from every positive vector of `C`
(`ConvexAnalysis.exists_forall_isMirrorStep_negEntropy`); on the whole simplex it is the
exponentiated gradient method (`ConvexAnalysis.exponentiatedGradient_sub_le`). -/
theorem negEntropyProxGrad_sub_le {C : Set (ι → ℝ)} (hCs : C ⊆ probabilitySimplex ι)
    (hf : ConvexOn ℝ C f)
    (hG : ∀ y ∈ C, HasFDerivWithinAt f (∑ i, G y i • ContinuousLinearMap.proj (R := ℝ) i) C y)
    (hL0 : 0 < L) (hL : ∀ y ∈ C, ∀ z ∈ C, ∀ i, |G y i - G z i| ≤ L * ∑ j, |y j - z j|)
    (hx0' : x 0 ∈ C) (hpos : ∀ k ≤ N, ∀ i, 0 < x k i)
    (hx : ∀ k < N, IsMirrorStep {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C} (fun y ↦ g y.ofLp)
      negEntropyDeriv L⁻¹ (l1Dual (G (x k))) (WithLp.toLp 1 (x k)) (WithLp.toLp 1 (x (k + 1))))
    (hu : u ∈ C) (hN : 0 < N) :
    f (x N) + g (x N) - (f u + g u) ≤ L * relativeEntropy u (x 0) / N := by
  obtain ⟨h1, h2, h3, h4⟩ := negEntropy_setting hCs hf hG hL0 hL
  have hmem : ∀ k ≤ N, WithLp.toLp 1 (x k) ∈ {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C} :=
    mem_of_forall_isMirrorStep (N := N) (x := fun k ↦ WithLp.toLp 1 (x k)) hx0' hx
  have h := bregmanProxGrad_sub_le_of_const (x := fun k ↦ WithLp.toLp 1 (x k))
    (u := WithLp.toLp 1 u) (N := N) (f := fun y : PiLp 1 fun _ : ι ↦ ℝ ↦ f y.ofLp)
    (g := fun y ↦ g y.ofLp) (w := fun x : PiLp 1 fun _ : ι ↦ ℝ ↦ negEntropy x.ofLp)
    (w' := negEntropyDeriv) (C := {y | y.ofLp ∈ C}) (L := L) (f' := fun y ↦ l1Dual (G y.ofLp)) h1
    (h3.strictConvexOn one_pos).convexOn hx0' hx (fun k hk ↦ h2 _ (hmem k hk.le))
    (fun k hk ↦ (hasFDerivAt_negEntropy (hpos k hk)).hasFDerivWithinAt) hL0 h4 hu hN
  rwa [bregmanDist_negEntropy (hCs hu) (hCs hx0') (hpos 0 (Nat.zero_le N))] at h

/-- **The iterates of the entropic proximal gradient method converge** to a minimizer of `F = f + g`
on a closed convex part `C` of the simplex, under the hypotheses of
`ConvexAnalysis.negEntropyProxGrad_sub_le` for all `k`, if `g` is lower semicontinuous on `C`. The
minimizer may lie on the boundary, where the entropy has no derivative. -/
theorem negEntropyProxGrad_exists_tendsto {C : Set (ι → ℝ)} (hC : IsClosed C)
    (hCs : C ⊆ probabilitySimplex ι) (hf : ConvexOn ℝ C f) (hg : LowerSemicontinuousOn g C)
    (hG : ∀ y ∈ C, HasFDerivWithinAt f (∑ i, G y i • ContinuousLinearMap.proj (R := ℝ) i) C y)
    (hL0 : 0 < L) (hL : ∀ y ∈ C, ∀ z ∈ C, ∀ i, |G y i - G z i| ≤ L * ∑ j, |y j - z j|)
    (hx0' : x 0 ∈ C) (hpos : ∀ k i, 0 < x k i)
    (hx : ∀ k, IsMirrorStep {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C} (fun y ↦ g y.ofLp)
      negEntropyDeriv L⁻¹ (l1Dual (G (x k))) (WithLp.toLp 1 (x k)) (WithLp.toLp 1 (x (k + 1)))) :
    ∃ z ∈ C, IsMinOn (fun y ↦ f y + g y) C z ∧ Tendsto x atTop (𝓝 z) := by
  obtain ⟨h1, h2, h3, h4⟩ := negEntropy_setting hCs hf hG hL0 hL
  let e := PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι ↦ ℝ)
  have hmem : ∀ k, x k ∈ C := fun k ↦ mem_of_forall_isMirrorStep (N := k)
    (C := {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C})
    (x := fun k ↦ WithLp.toLp 1 (x k)) hx0' (fun k _ ↦ hx k) k le_rfl
  have hcont : ContinuousOn f C := fun y hy ↦ (hG y hy).continuousWithinAt
  have hF : LowerSemicontinuousOn (fun y ↦ f y + g y) C := hcont.lowerSemicontinuousOn.add hg
  obtain ⟨u, hu, hmin⟩ := hF.exists_isMinOn ⟨x 0, hx0'⟩
    (isCompact_probabilitySimplex.of_isClosed_subset hC hCs)
  have hw : ∀ k, HasFDerivWithinAt (fun x : PiLp 1 fun _ : ι ↦ ℝ ↦ negEntropy x.ofLp)
      (negEntropyDeriv (WithLp.toLp 1 (x k))) {y | y.ofLp ∈ C} (WithLp.toLp 1 (x k)) := fun k ↦
    (hasFDerivAt_negEntropy (hpos k)).hasFDerivWithinAt
  -- the distance to a limit point tends to zero, also at the boundary
  have hB : ∀ z ∈ {y : PiLp 1 fun _ : ι ↦ ℝ | y.ofLp ∈ C}, ∀ φ : ℕ → ℕ,
      Tendsto ((fun k ↦ WithLp.toLp 1 (x k)) ∘ φ) atTop (𝓝 z) →
        Tendsto (fun n ↦ bregmanDist (fun x : PiLp 1 fun _ : ι ↦ ℝ ↦ negEntropy x.ofLp)
          negEntropyDeriv z (WithLp.toLp 1 (x (φ n)))) atTop (𝓝 0) := by
    intro z hz φ hφ
    have hφ' : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 z.ofLp) := (e.continuous.tendsto z).comp hφ
    have h : ∀ n, bregmanDist (fun x : PiLp 1 fun _ : ι ↦ ℝ ↦ negEntropy x.ofLp) negEntropyDeriv z
        (WithLp.toLp 1 (x (φ n))) = relativeEntropy z.ofLp (x (φ n)) := fun n ↦
      bregmanDist_negEntropy (hCs hz) (hCs (hmem _)) (hpos _)
    simp only [h, relativeEntropy]
    rw [show (0 : ℝ) = ∑ i : ι, 0 by simp]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    rcases eq_or_ne (z i) 0 with h0 | h0
    · simp [h0]
    · have h6 : Tendsto (fun n ↦ z i / x (φ n) i) atTop (𝓝 (z i / z i)) :=
        tendsto_const_nhds.div ((continuous_apply i).tendsto _ |>.comp hφ') h0
      rw [div_self h0] at h6
      simpa using (h6.log one_ne_zero).const_mul (z i)
  obtain ⟨z, hz, hzm, hlim⟩ := bregmanProxGrad_exists_tendsto (x := fun k ↦ WithLp.toLp 1 (x k))
    (u := WithLp.toLp 1 u) (f := fun y : PiLp 1 fun _ : ι ↦ ℝ ↦ f y.ofLp) (g := fun y ↦ g y.ofLp)
    (f' := fun y ↦ l1Dual (G y.ofLp)) (t := fun _ ↦ L⁻¹) h1 h3 one_pos
    (hC.preimage e.continuous) (hF.comp e.continuous.continuousOn fun y hy ↦ hy) hx0' hx
    (fun k ↦ h2 _ (hmem k)) hw (inv_pos.2 hL0) (fun _ ↦ le_rfl)
    (fun k ↦ (inv_mul_le_iff₀ hL0).2 (h4 _ (hmem _) _ (hmem k) (hw k))) hu
    (isMinOn_iff.2 fun y hy ↦ isMinOn_iff.1 hmin _ hy) fun z hz _ φ _ hφ ↦ hB z hz φ hφ
  exact ⟨z.ofLp, hz, isMinOn_iff.2 fun y hy ↦ isMinOn_iff.1 hzm (WithLp.toLp 1 y) hy,
    (e.continuous.tendsto z).comp hlim⟩

/-- **The rate of the exponentiated gradient method**, a special case of
[Beck, Theorem 10.81][Beck]: let `f` be convex on the probability simplex with partial derivatives
`G y i` within the simplex, `|G y i - G z i| ≤ L ∑ j, |y j - z j|`, `L > 0`, and let
`x (k + 1) = entropicStep (x k) (L⁻¹ • G (x k))` for `k < N`, that is
`x (k + 1) i ∝ x k i exp (-G (x k) i / L)`, from a positive vector `x 0` of the simplex. Then
`f (x N) - f u ≤ L / N ∑ i, u i log (u i / x 0 i)` for every `u` in the simplex. -/
theorem exponentiatedGradient_sub_le [Nonempty ι] (hf : ConvexOn ℝ (probabilitySimplex ι) f)
    (hG : ∀ y ∈ probabilitySimplex ι, HasFDerivWithinAt f
      (∑ i, G y i • ContinuousLinearMap.proj (R := ℝ) i) (probabilitySimplex ι) y)
    (hL0 : 0 < L) (hL : ∀ y ∈ probabilitySimplex ι, ∀ z ∈ probabilitySimplex ι, ∀ i,
      |G y i - G z i| ≤ L * ∑ j, |y j - z j|) (hx0 : ∀ i, 0 < x 0 i)
    (hx0' : x 0 ∈ probabilitySimplex ι)
    (hx : ∀ k < N, x (k + 1) = entropicStep (x k) (L⁻¹ • G (x k)))
    (hu : u ∈ probabilitySimplex ι) (hN : 0 < N) :
    f (x N) - f u ≤ L * relativeEntropy u (x 0) / N := by
  have hpos := entropicDescent_pos (t := fun _ ↦ L⁻¹) (a := fun k ↦ G (x k)) hx0 hx
  simpa using negEntropyProxGrad_sub_le (g := 0) subset_rfl hf hG hL0 hL hx0' hpos
    (fun k hk ↦ by rw [hx k hk]; exact isMirrorStep_entropicStep (hpos k hk.le) _ _) hu hN

/-- **The rate from the uniform vector**: under the hypotheses of
`ConvexAnalysis.exponentiatedGradient_sub_le` with `x 0 = (1 / n, …, 1 / n)`,
`f (x N) - f u ≤ L log n / N`. For comparison, entropic mirror descent for functions with bounded
subgradients has a rate of order `√(log n / N)`
(`ConvexAnalysis.entropicDescent_bestValue_sub_le_of_const`). -/
theorem exponentiatedGradient_sub_le_of_uniform [Nonempty ι]
    (hf : ConvexOn ℝ (probabilitySimplex ι) f)
    (hG : ∀ y ∈ probabilitySimplex ι, HasFDerivWithinAt f
      (∑ i, G y i • ContinuousLinearMap.proj (R := ℝ) i) (probabilitySimplex ι) y)
    (hL0 : 0 < L) (hL : ∀ y ∈ probabilitySimplex ι, ∀ z ∈ probabilitySimplex ι, ∀ i,
      |G y i - G z i| ≤ L * ∑ j, |y j - z j|) (h0 : x 0 = fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
    (hx : ∀ k < N, x (k + 1) = entropicStep (x k) (L⁻¹ • G (x k)))
    (hu : u ∈ probabilitySimplex ι) (hN : 0 < N) :
    f (x N) - f u ≤ L * Real.log (Fintype.card ι) / N := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine (exponentiatedGradient_sub_le hf hG hL0 hL (fun i ↦ by rw [h0]; positivity)
    (h0 ▸ uniform_mem_probabilitySimplex) hx hu hN).trans ?_
  rw [h0]
  gcongr
  exact relativeEntropy_uniform_le hu

/-- **The iterates of the exponentiated gradient method converge** to a minimizer of `f` on the
simplex, under the hypotheses of `ConvexAnalysis.exponentiatedGradient_sub_le`. The minimizer may
lie on the boundary, where the entropy has no derivative. -/
theorem exponentiatedGradient_exists_tendsto [Nonempty ι] (hf : ConvexOn ℝ (probabilitySimplex ι) f)
    (hG : ∀ y ∈ probabilitySimplex ι, HasFDerivWithinAt f
      (∑ i, G y i • ContinuousLinearMap.proj (R := ℝ) i) (probabilitySimplex ι) y)
    (hL0 : 0 < L) (hL : ∀ y ∈ probabilitySimplex ι, ∀ z ∈ probabilitySimplex ι, ∀ i,
      |G y i - G z i| ≤ L * ∑ j, |y j - z j|) (hx0 : ∀ i, 0 < x 0 i)
    (hx0' : x 0 ∈ probabilitySimplex ι)
    (hx : ∀ k, x (k + 1) = entropicStep (x k) (L⁻¹ • G (x k))) :
    ∃ z ∈ probabilitySimplex ι, IsMinOn f (probabilitySimplex ι) z ∧ Tendsto x atTop (𝓝 z) := by
  have hpos : ∀ k i, 0 < x k i := fun k ↦ entropicDescent_pos (N := k) (t := fun _ ↦ L⁻¹)
    (a := fun k ↦ G (x k)) hx0 (fun j _ ↦ hx j) k le_rfl
  simpa using negEntropyProxGrad_exists_tendsto (g := 0) isCompact_probabilitySimplex.isClosed
    subset_rfl hf (continuousOn_const (c := (0 : ℝ))).lowerSemicontinuousOn hG hL0 hL hx0' hpos
    fun k ↦ by rw [hx k]; exact isMirrorStep_entropicStep (hpos k) _ _

end Simplex

section Poisson

/-! ### Poisson inverse problems with the Burg entropy -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix κ ι ℝ} {b : κ → ℝ} {x y : ι → ℝ}

/-- The **Poisson loss** `∑ i, ((A x) i - b i log ((A x) i))`: up to a constant that does not depend
on `x`, the negative log-likelihood of independent Poisson data `b` with means `A x`, and the
Kullback–Leibler divergence of `b` and `A x` in [BauschkeBolteTeboulle2017]. -/
noncomputable def poissonLoss (A : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ((A *ᵥ x) i - b i * Real.log ((A *ᵥ x) i))

/-- The gradient `Aᵀ (1 - b / (A x))` of the Poisson loss: its entry `j` is
`∑ i, A i j (1 - b i / (A x) i)`. -/
noncomputable def poissonGradient (A : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) (j : ι) : ℝ :=
  ∑ i, A i j * (1 - b i / (A *ᵥ x) i)

/-- A vector as the functional `∑ j, a j x j`. -/
private noncomputable def piDual (a : ι → ℝ) : StrongDual ℝ (ι → ℝ) :=
  ∑ j, a j • ContinuousLinearMap.proj (R := ℝ) j

private theorem piDual_apply (a z : ι → ℝ) : piDual a z = ∑ j, a j * z j := by
  simp [piDual, sum_apply]

omit [Fintype κ] in
/-- `A x` is positive for positive `x`, if `A ≥ 0` has no zero row. -/
theorem mulVec_pos_of_pos (hA : ∀ i j, 0 ≤ A i j) (hA' : ∀ i, ∃ j, 0 < A i j) (hx : ∀ j, 0 < x j)
    (i : κ) : 0 < (A *ᵥ x) i := by
  obtain ⟨j, hj⟩ := hA' i
  exact sum_pos' (fun j _ ↦ mul_nonneg (hA i j) (hx j).le) ⟨j, Finset.mem_univ j, mul_pos hj (hx j)⟩

/-- The derivative of the Poisson loss at points with `(A x) i ≠ 0` is given by
`ConvexAnalysis.poissonGradient`. -/
theorem hasFDerivAt_poissonLoss (hx : ∀ i, (A *ᵥ x) i ≠ 0) :
    HasFDerivAt (poissonLoss A b)
      (∑ j, poissonGradient A b x j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)
      x := by
  have h1 : ∀ i, HasFDerivAt (fun z : ι → ℝ ↦ (A *ᵥ z) i)
      (∑ j, A i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x := fun i ↦
    HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι ↦ ℝ) j x).const_mul (A i j)
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (h1 i).sub (((h1 i).log (hx i)).const_mul (b i))
  refine h2.congr_fderiv ?_
  ext z
  simp only [sum_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    poissonGradient, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The Bregman distance of the Burg entropy at positive points: with `φ s = s - 1 - log s`,
`∑ j, φ (x j / y j)`. -/
private theorem bregmanDist_burg (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    bregmanDist (fun z : ι → ℝ ↦ -∑ j, Real.log (z j)) (fun z ↦ piDual fun j ↦ -(z j)⁻¹) x y =
      ∑ j, (x j / y j - 1 - Real.log (x j / y j)) := by
  rw [bregmanDist, piDual_apply, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_div (hx j).ne' (hy j).ne', Pi.sub_apply]
  have := (hy j).ne'
  field_simp
  ring

/-- The Bregman distance of the Poisson loss at positive points: with `φ s = s - 1 - log s`,
`∑ i, b i φ ((A x) i / (A y) i)`. -/
theorem bregmanDist_poissonLoss (hA : ∀ i j, 0 ≤ A i j) (hA' : ∀ i, ∃ j, 0 < A i j)
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    bregmanDist (poissonLoss A b)
      (fun z ↦ ∑ j, poissonGradient A b z j • ContinuousLinearMap.proj (R := ℝ) j) x y =
        ∑ i, b i * ((A *ᵥ x) i / (A *ᵥ y) i - 1 - Real.log ((A *ᵥ x) i / (A *ᵥ y) i)) := by
  have h : (∑ j, poissonGradient A b y j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)
      (x - y) = ∑ i, (1 - b i / (A *ᵥ y) i) * ((A *ᵥ x) i - (A *ᵥ y) i) := by
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, poissonGradient,
      sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [mulVec, dotProduct]
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [Pi.sub_apply]; ring
  rw [bregmanDist, h, poissonLoss, poissonLoss, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 := mulVec_pos_of_pos hA hA' hx i
  have h2 := mulVec_pos_of_pos hA hA' hy i
  rw [Real.log_div h1.ne' h2.ne']
  field_simp
  ring

/-- **The Poisson loss is smooth relative to the Burg entropy**
[BauschkeBolteTeboulle2017, Lemma 7][BauschkeBolteTeboulle2017]: for `A ≥ 0` without zero rows,
`b ≥ 0` and positive `x`, `y`, the Bregman distance of the loss is at most `∑ i, b i` times that of
the Burg entropy `-∑ log x j`, which is `∑ j, (x j / y j - 1 - log (x j / y j))`. -/
theorem bregmanDist_poissonLoss_le (hA : ∀ i j, 0 ≤ A i j) (hA' : ∀ i, ∃ j, 0 < A i j)
    (hb : ∀ i, 0 ≤ b i) (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    bregmanDist (poissonLoss A b)
      (fun z ↦ ∑ j, poissonGradient A b z j • ContinuousLinearMap.proj (R := ℝ) j) x y ≤
        (∑ i, b i) * ∑ j, (x j / y j - 1 - Real.log (x j / y j)) := by
  rw [bregmanDist_poissonLoss hA hA' hx hy, sum_mul]
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hb i)
  have hAy := mulVec_pos_of_pos hA hA' hy i
  -- `(A x) i / (A y) i` is a convex combination of the `x j / y j`
  set c : ι → ℝ := fun j ↦ A i j * y j / (A *ᵥ y) i with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ div_nonneg (mul_nonneg (hA i j) (hy j).le) hAy.le
  have hc1 : ∑ j, c j = 1 := by
    rw [hc, ← sum_div]
    exact div_self hAy.ne'
  have hs : ∀ j, 0 < x j / y j := fun j ↦ div_pos (hx j) (hy j)
  have h1 : ∑ j, c j * (x j / y j) = (A *ᵥ x) i / (A *ᵥ y) i := by
    simp only [hc]
    rw [show (A *ᵥ x) i = ∑ j, A i j * x j from rfl, sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    have := (hy j).ne'
    field_simp
  have h2 : ∑ j, c j * Real.log (x j / y j) ≤ Real.log ((A *ᵥ x) i / (A *ᵥ y) i) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := c)
      (p := fun j ↦ x j / y j) (fun j _ ↦ hc0 j) hc1 fun j _ ↦ hs j
    simpa only [smul_eq_mul, h1] using h
  have h3 : ∀ j, 0 ≤ x j / y j - 1 - Real.log (x j / y j) := fun j ↦ by
    linarith [Real.log_le_sub_one_of_pos (hs j)]
  calc (A *ᵥ x) i / (A *ᵥ y) i - 1 - Real.log ((A *ᵥ x) i / (A *ᵥ y) i)
      ≤ ∑ j, c j * (x j / y j) - ∑ j, c j - ∑ j, c j * Real.log (x j / y j) := by
        rw [h1, hc1]
        linarith
    _ = ∑ j, c j * (x j / y j - 1 - Real.log (x j / y j)) := by
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ ↦ by ring
    _ ≤ _ := sum_le_sum fun j _ ↦ mul_le_of_le_one_left (h3 j)
        (hc1 ▸ single_le_sum (fun j _ ↦ hc0 j) (Finset.mem_univ j))

/-- The denominators of the iteration for the Poisson loss are positive: `0 < 1 + x j ∂ⱼ f (x) / L`
for `L ≥ ∑ i, b i`, `L > 0`. -/
theorem one_add_mul_poissonGradient_pos (hA : ∀ i j, 0 ≤ A i j) (hA' : ∀ i, ∃ j, 0 < A i j)
    (hb : ∀ i, 0 ≤ b i) {L : ℝ} (hL0 : 0 < L) (hL : ∑ i, b i ≤ L) (hx : ∀ j, 0 < x j) (j : ι) :
    0 < 1 + x j * poissonGradient A b x j / L := by
  have h0 : ∀ i, A i j * x j ≤ (A *ᵥ x) i := fun i ↦
    single_le_sum (f := fun j ↦ A i j * x j) (fun j _ ↦ mul_nonneg (hA i j) (hx j).le)
      (Finset.mem_univ j)
  have h1 : x j * poissonGradient A b x j =
      ∑ i, (A i j * x j - b i * (A i j * x j / (A *ᵥ x) i)) := by
    rw [poissonGradient, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have h2 : ∀ i, A i j * x j / (A *ᵥ x) i ≤ 1 := fun i ↦
    (div_le_one (mulVec_pos_of_pos hA hA' hx i)).2 (h0 i)
  have h3 : ∑ i, b i * (A i j * x j / (A *ᵥ x) i) ≤ L :=
    (sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hb i) (h2 i)).trans hL
  have h4 : 0 < L + x j * poissonGradient A b x j := by
    rw [h1, sum_sub_distrib]
    by_cases h : ∃ i, 0 < A i j
    · obtain ⟨i, hi⟩ := h
      have : 0 < ∑ i, A i j * x j := sum_pos' (fun i _ ↦ mul_nonneg (hA i j) (hx j).le)
        ⟨i, Finset.mem_univ i, mul_pos hi (hx j)⟩
      linarith
    · have : ∀ i, A i j = 0 := fun i ↦ le_antisymm (not_lt.1 fun hi ↦ h ⟨i, hi⟩) (hA i j)
      simpa [this] using hL0
  rw [show 1 + x j * poissonGradient A b x j / L = (L + x j * poissonGradient A b x j) / L by
    field_simp]
  exact div_pos h4 hL0

/-- **The Bregman proximal gradient method for Poisson inverse problems**
[BauschkeBolteTeboulle2017, Section 5][BauschkeBolteTeboulle2017], with the steps `1 / L`: for
`A ≥ 0` without zero rows, `b ≥ 0`, `L ≥ ∑ i, b i`, `L > 0` and a positive start, the iteration
`x (k + 1) j = x k j / (1 + x k j ∂ⱼ f (x k) / L)` for the Poisson loss `f` stays in the positive
orthant, and for `N ≥ 1` and every positive `u`
`f (x N) - f u ≤ L / N ∑ j, (u j / x 0 j - 1 - log (u j / x 0 j))`. -/
theorem poissonBurg_sub_le (hA : ∀ i j, 0 ≤ A i j) (hA' : ∀ i, ∃ j, 0 < A i j) (hb : ∀ i, 0 ≤ b i)
    {L : ℝ} (hL0 : 0 < L) (hL : ∑ i, b i ≤ L) {x : ℕ → ι → ℝ} (hx0 : ∀ j, 0 < x 0 j)
    (hx : ∀ k j, x (k + 1) j = x k j / (1 + x k j * poissonGradient A b (x k) j / L)) :
    (∀ k j, 0 < x k j) ∧ ∀ N, 0 < N → ∀ u : ι → ℝ, (∀ j, 0 < u j) →
      poissonLoss A b (x N) - poissonLoss A b u ≤
        L * (∑ j, (u j / x 0 j - 1 - Real.log (u j / x 0 j))) / N := by
  have hpos : ∀ k j, 0 < x k j := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k ih =>
      intro j
      rw [hx k j]
      exact div_pos (ih j) (one_add_mul_poissonGradient_pos hA hA' hb hL0 hL ih j)
  refine ⟨hpos, fun N hN u hu ↦ ?_⟩
  set C : Set (ι → ℝ) := {z | ∀ j, 0 < z j} with hC
  have hCc : Convex ℝ C := by
    have : C = Set.univ.pi fun _ ↦ Ioi 0 := by
      ext z
      simp [hC]
    exact this ▸ convex_pi fun _ _ ↦ convex_Ioi 0
  have hw' : ∀ z ∈ C, HasFDerivWithinAt (fun z : ι → ℝ ↦ -∑ j, Real.log (z j))
      (piDual fun j ↦ -(z j)⁻¹) C z := fun z hz ↦ by
    have h := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι ↦ ℝ) j z).log (hz j).ne').neg
    refine (h.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [piDual_apply, sum_apply]
  have hf' : ∀ z ∈ C, HasFDerivWithinAt (poissonLoss A b)
      (∑ j, poissonGradient A b z j • ContinuousLinearMap.proj (R := ℝ) j) C z := fun z hz ↦
    (hasFDerivAt_poissonLoss fun i ↦ (mulVec_pos_of_pos hA hA' hz i).ne').hasFDerivWithinAt
  have hφ : ∀ s : ℝ, 0 < s → 0 ≤ s - 1 - Real.log s := fun s hs ↦ by
    linarith [Real.log_le_sub_one_of_pos hs]
  have h := bregmanProxGrad_sub_le_of_const (C := C) (f := poissonLoss A b) (g := 0) (L := L)
    (f' := fun z ↦ ∑ j, poissonGradient A b z j • ContinuousLinearMap.proj (R := ℝ) j)
    (w := fun z : ι → ℝ ↦ -∑ j, Real.log (z j))
    (w' := fun z ↦ piDual fun j ↦ -(z j)⁻¹) (x := x) (u := u) (N := N)
    (convexOn_of_forall_bregmanDist_nonneg hCc fun y hy z hz ↦ by
      rw [bregmanDist_poissonLoss hA hA' hy hz]
      exact sum_nonneg fun i _ ↦ mul_nonneg (hb i) (hφ _
        (div_pos (mulVec_pos_of_pos hA hA' hy i) (mulVec_pos_of_pos hA hA' hz i))))
    (convexOn_of_forall_bregmanDist_nonneg hCc fun y hy z hz ↦ by
      rw [bregmanDist_burg hy hz]
      exact sum_nonneg fun j _ ↦ hφ _ (div_pos (hy j) (hz j)))
    hx0 (fun k _ ↦ ⟨hpos (k + 1), fun y _ ↦ le_of_eq ?_⟩) (fun k _ ↦ hf' _ (hpos k))
    (fun k _ ↦ hw' _ (hpos k)) hL0 (fun y hy z hz _ ↦ ?_) hu hN
  · rw [bregmanDist_burg hu hx0] at h
    simpa using h
  · -- the functional of the step vanishes: `1 / x (k + 1) j = 1 / x k j + ∂ⱼ f (x k) / L`
    have h0 : L⁻¹ • (∑ j, poissonGradient A b (x k) j • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ι ↦ ℝ) j) + piDual (fun j ↦ -(x (k + 1) j)⁻¹) -
          piDual (fun j ↦ -(x k j)⁻¹) = 0 := by
      ext v
      simp only [sub_apply, add_apply, smul_apply, sum_apply, piDual_apply, smul_eq_mul,
        ContinuousLinearMap.proj_apply, _root_.zero_apply]
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_eq_zero fun j _ ↦ ?_
      have h1 := (hpos k j).ne'
      rw [hx k j, inv_div]
      field_simp
      ring
    simp only [h0]
    simp
  · rw [bregmanDist_burg hy hz]
    refine (bregmanDist_poissonLoss_le hA hA' hb hy hz).trans
      (mul_le_mul_of_nonneg_right hL ?_)
    exact sum_nonneg fun j _ ↦ hφ _ (div_pos (hy j) (hz j))

/-- **The Poisson loss has no Lipschitz gradient in general**: for one variable and `A = b = 1` the
derivative `1 - 1 / x` of `x - log x` is not Lipschitz on `(0, ∞)`. -/
theorem not_exists_lipschitz_poisson :
    ¬ ∃ L : ℝ, ∀ x y : ℝ, 0 < x → 0 < y → |(1 - 1 / x) - (1 - 1 / y)| ≤ L * |x - y| := by
  rintro ⟨L, hL⟩
  have hc : 0 < |L| + 1 := by positivity
  have h := hL (1 / (|L| + 1)) (1 / (2 * (|L| + 1))) (by positivity) (by positivity)
  have e1 : (1 - 1 / (1 / (|L| + 1))) - (1 - 1 / (1 / (2 * (|L| + 1)))) = |L| + 1 := by
    field_simp
    ring
  have e2 : 1 / (|L| + 1) - 1 / (2 * (|L| + 1)) = 1 / (2 * (|L| + 1)) := by
    field_simp
    ring
  have hc' : 0 < 1 / (2 * (|L| + 1)) := by positivity
  rw [e1, e2, abs_of_pos hc, abs_of_pos hc', mul_one_div, le_div_iff₀ (by positivity)] at h
  nlinarith [le_abs_self L, abs_nonneg L]

end Poisson

end ConvexAnalysis
