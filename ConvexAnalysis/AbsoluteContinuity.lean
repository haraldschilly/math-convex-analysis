/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Absolutely continuous curves and locally Lipschitz maps

Lemmas on absolutely continuous curves (Mathlib's `AbsolutelyContinuousOnInterval`) and on
locally Lipschitz maps in finite dimension, used for the chain rule along curves in
`ConservativeField.lean` and for Clarke's gradient formula in `ClarkeGradientLimits.lean`.

## Main statements

* `ConvexAnalysis.LocallyLipschitz.comp_absolutelyContinuousOnInterval`: a locally Lipschitz map
  after an absolutely continuous curve is absolutely continuous.
* `ConvexAnalysis.AbsolutelyContinuousOnInterval.ae_hasDerivAt`: an absolutely continuous curve in
  a finite-dimensional space is differentiable almost everywhere.
* `ConvexAnalysis.AbsolutelyContinuousOnInterval.comp_mul_add`: absolute continuity is preserved
  by affine reparametrizations, `ConvexAnalysis.AbsolutelyContinuousOnInterval.comp_neg` by the
  reflection `s ↦ -s` and `ConvexAnalysis.AbsolutelyContinuousOnInterval.comp_one_sub` by the
  reversal of a curve on `[0, 1]`.
* `ConvexAnalysis.AbsolutelyContinuousOnInterval.trans`: a function absolutely continuous on
  `[a, b]` and on `[b, c]` is absolutely continuous on `[a, c]`, so curves can be concatenated.
* `ConvexAnalysis.LipschitzOnWith.ae_differentiableAt_of_mem_interior` and
  `ConvexAnalysis.LocallyLipschitz.ae_differentiableAt`: **Rademacher's theorem** on the interior
  of a set and for locally Lipschitz maps, from Mathlib's
  `LipschitzOnWith.ae_differentiableWithinAt_of_mem`.
* `ConvexAnalysis.ae_ae_add_smul_notMem`: almost every line parallel to `v` meets a null set in a
  null set of parameters.
* `ConvexAnalysis.eq_of_ae_hasFDerivAt_zero`: a locally Lipschitz function whose derivative
  vanishes almost everywhere is constant.

## Implementation notes

Mathlib has absolutely continuous functions on intervals, their composition with Lipschitz maps
and the fundamental theorem of calculus for real functions, Rademacher's theorem for maps that
are Lipschitz on a set, and the disintegration of Haar measure along lines. The open Mathlib pull
request #44098 adds a translation lemma for absolute continuity on intervals; the affine
reparametrization here contains it. Mathlib has no lemma for adjacent intervals; `trans` splits
each interval of a family at the common endpoint `b` by clamping its endpoints to `(-∞, b]` and
`[b, ∞)`.

## Tags

absolutely continuous, Rademacher's theorem, locally Lipschitz, Fubini along lines
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace ConvexAnalysis

section Curves

variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ}

/-- A locally Lipschitz map after an absolutely continuous curve is absolutely continuous. -/
theorem LocallyLipschitz.comp_absolutelyContinuousOnInterval {E G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup G] {F : E → G}
    (hF : LocallyLipschitz F) {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (F ∘ γ) a b := by
  have hc : IsCompact (γ '' uIcc a b) := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  obtain ⟨K, hK⟩ := (hF.locallyLipschitzOn (s := γ '' uIcc a b)).exists_lipschitzOnWith_of_compact
    hc
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hγ

/-- An increasing affine map `s ↦ c * s + d` maps `uIoc x y` to `uIoc (c * x + d) (c * y + d)`. -/
theorem mem_uIoc_mul_add {c d x y z : ℝ} (hc : 0 < c) :
    c * z + d ∈ uIoc (c * x + d) (c * y + d) ↔ z ∈ uIoc x y := by
  simp only [mem_uIoc, add_lt_add_iff_right, add_le_add_iff_right, mul_lt_mul_iff_right₀ hc,
    mul_le_mul_iff_right₀ hc]

/-- Reflection `s ↦ -s` keeps two intervals disjoint. -/
theorem disjoint_uIoc_neg_neg {a b c d : ℝ} :
    Disjoint (uIoc (-a) (-b)) (uIoc (-c) (-d)) ↔ Disjoint (uIoc a b) (uIoc c d) := by
  simp only [uIoc, Ioc_disjoint_Ioc]
  rw [min_neg_neg, max_neg_neg, min_neg_neg, max_neg_neg, min_neg_neg, max_neg_neg,
    neg_le_neg_iff]

/-- **The reflection `s ↦ -s` preserves absolute continuity**: if `γ` is absolutely continuous
on `uIcc (-a) (-b)`, then `s ↦ γ (-s)` is absolutely continuous on `uIcc a b`. -/
theorem AbsolutelyContinuousOnInterval.comp_neg {γ : ℝ → X}
    (hγ : AbsolutelyContinuousOnInterval γ (-a) (-b)) :
    AbsolutelyContinuousOnInterval (fun s ↦ γ (-s)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hγ ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hγ ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
  have hmem : ∀ z ∈ uIcc a b, -z ∈ uIcc (-a) (-b) := fun z hz ↦ by
    rcases mem_uIcc.1 hz with h | h
    · exact mem_uIcc.2 (Or.inr ⟨neg_le_neg h.2, neg_le_neg h.1⟩)
    · exact mem_uIcc.2 (Or.inl ⟨neg_le_neg h.2, neg_le_neg h.1⟩)
  exact h (E.1, fun i ↦ (-(E.2 i).1, -(E.2 i).2))
    ⟨fun i hi ↦ ⟨hmem _ (hE.1 i hi).1, hmem _ (hE.1 i hi).2⟩,
      fun i hi j hj hij ↦ disjoint_uIoc_neg_neg.2 (hE.2 hi hj hij)⟩
    (by simpa only [dist_neg_neg] using hlen)

private theorem AbsolutelyContinuousOnInterval.comp_mul_add_of_pos {γ : ℝ → X} {c d : ℝ}
    (hc : 0 < c)
    (hγ : AbsolutelyContinuousOnInterval γ (c * a + d) (c * b + d)) :
    AbsolutelyContinuousOnInterval (fun s ↦ γ (c * s + d)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hγ ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hγ ε hε
  refine ⟨δ / c, div_pos hδ hc, fun E hE hlen ↦ ?_⟩
  have hmem : ∀ z ∈ uIcc a b, c * z + d ∈ uIcc (c * a + d) (c * b + d) := fun z hz ↦ by
    rcases mem_uIcc.1 hz with h | h
    · exact mem_uIcc.2 (Or.inl ⟨by nlinarith [h.1], by nlinarith [h.2]⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by nlinarith [h.1], by nlinarith [h.2]⟩)
  refine h (E.1, fun i ↦ (c * (E.2 i).1 + d, c * (E.2 i).2 + d))
    ⟨fun i hi ↦ ⟨hmem _ (hE.1 i hi).1, hmem _ (hE.1 i hi).2⟩, fun i hi j hj hij ↦ ?_⟩ ?_
  · refine Set.disjoint_left.2 fun z hzi hzj ↦ ?_
    have e : z = c * ((z - d) / c) + d := by field_simp; ring
    rw [e, mem_uIoc_mul_add hc] at hzi hzj
    exact Set.disjoint_left.1 (hE.2 hi hj hij) hzi hzj
  · calc ∑ i ∈ Finset.range E.1, dist (c * (E.2 i).1 + d) (c * (E.2 i).2 + d)
        = c * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
            abs_of_pos hc]
      _ < c * (δ / c) := mul_lt_mul_of_pos_left hlen hc
      _ = δ := by field_simp

/-- **Affine reparametrizations preserve absolute continuity**: if `γ` is absolutely continuous
on `uIcc (c * a + d) (c * b + d)` and `c ≠ 0`, then `s ↦ γ (c * s + d)` is absolutely continuous
on `uIcc a b`. With `c = 1` this is a translation, with `c = -1` a reversal. -/
theorem AbsolutelyContinuousOnInterval.comp_mul_add {γ : ℝ → X} {c d : ℝ} (hc : c ≠ 0)
    (hγ : AbsolutelyContinuousOnInterval γ (c * a + d) (c * b + d)) :
    AbsolutelyContinuousOnInterval (fun s ↦ γ (c * s + d)) a b := by
  rcases hc.lt_or_gt with hc | hc
  · have h' : AbsolutelyContinuousOnInterval (fun u ↦ γ (-u)) (-c * a + -d) (-c * b + -d) :=
      comp_neg (by simpa only [neg_mul, ← neg_add, neg_neg] using hγ)
    have := AbsolutelyContinuousOnInterval.comp_mul_add_of_pos (neg_pos.2 hc) h'
    simpa only [neg_mul, ← neg_add, neg_neg] using this
  · exact AbsolutelyContinuousOnInterval.comp_mul_add_of_pos hc hγ

/-- **Reversal** `s ↦ γ (1 - s)` of a curve absolutely continuous on `[0, 1]`. -/
theorem AbsolutelyContinuousOnInterval.comp_one_sub {γ : ℝ → X}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    AbsolutelyContinuousOnInterval (fun s ↦ γ (1 - s)) 0 1 := by
  have h := AbsolutelyContinuousOnInterval.comp_mul_add (c := -1) (d := 1) (a := 0) (b := 1)
    (by norm_num) (by convert hγ.symm using 1 <;> norm_num)
  refine h.congr fun s _ ↦ ?_
  simp only
  ring_nf

/-- The interval `uIoc (min x b) (min y b)` lies in `uIoc x y`. -/
private theorem uIoc_min_subset (x y b : ℝ) : uIoc (min x b) (min y b) ⊆ uIoc x y := by
  intro z hz
  simp only [uIoc, mem_Ioc] at hz ⊢
  constructor <;> grind

/-- The interval `uIoc (max x b) (max y b)` lies in `uIoc x y`. -/
private theorem uIoc_max_subset (x y b : ℝ) : uIoc (max x b) (max y b) ⊆ uIoc x y := by
  intro z hz
  simp only [uIoc, mem_Ioc] at hz ⊢
  constructor <;> grind

/-- Splitting at `b`: the increment of `f` over `[x, y]` is at most the increments over the parts
of `[x, y]` below and above `b`. -/
private theorem dist_le_dist_min_add_dist_max (f : ℝ → X) (x y b : ℝ) :
    dist (f x) (f y) ≤ dist (f (min x b)) (f (min y b)) + dist (f (max x b)) (f (max y b)) := by
  rcases le_total x b with hx | hx <;> rcases le_total y b with hy | hy
  · simp [min_eq_left hx, min_eq_left hy, max_eq_right hx, max_eq_right hy]
  · rw [min_eq_left hx, min_eq_right hy, max_eq_right hx, max_eq_left hy]
    exact dist_triangle _ _ _
  · rw [min_eq_right hx, min_eq_left hy, max_eq_left hx, max_eq_right hy, add_comm]
    exact dist_triangle _ _ _
  · simp [min_eq_right hx, min_eq_right hy, max_eq_left hx, max_eq_left hy]

private theorem AbsolutelyContinuousOnInterval.trans_of_le {f : ℝ → X} {c : ℝ}
    (hab : AbsolutelyContinuousOnInterval f a b) (hbc : AbsolutelyContinuousOnInterval f b c)
    (h₁ : a ≤ b) (h₂ : b ≤ c) : AbsolutelyContinuousOnInterval f a c := by
  rw [absolutelyContinuousOnInterval_iff] at hab hbc ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, k₁⟩ := hab (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, k₂⟩ := hbc (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hE hlen ↦ ?_⟩
  have hac : a ≤ c := h₁.trans h₂
  have m₁ := k₁ (E.1, fun i ↦ (min (E.2 i).1 b, min (E.2 i).2 b)) ⟨fun i hi ↦ ?_, ?_⟩ ?_
  · have m₂ := k₂ (E.1, fun i ↦ (max (E.2 i).1 b, max (E.2 i).2 b)) ⟨fun i hi ↦ ?_, ?_⟩ ?_
    · calc ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)
          ≤ ∑ i ∈ Finset.range E.1, (dist (f (min (E.2 i).1 b)) (f (min (E.2 i).2 b)) +
              dist (f (max (E.2 i).1 b)) (f (max (E.2 i).2 b))) :=
            Finset.sum_le_sum fun i _ ↦ dist_le_dist_min_add_dist_max f _ _ b
        _ < ε / 2 + ε / 2 := by rw [Finset.sum_add_distrib]; exact add_lt_add m₁ m₂
        _ = ε := add_halves ε
    · have := hE.1 i hi
      rw [uIcc_of_le hac] at this
      rw [uIcc_of_le h₂]
      exact ⟨⟨le_max_right _ _, max_le this.1.2 h₂⟩, ⟨le_max_right _ _, max_le this.2.2 h₂⟩⟩
    · exact fun i hi j hj hij ↦ (hE.2 hi hj hij).mono (uIoc_max_subset _ _ b)
        (uIoc_max_subset _ _ b)
    · refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_) (hlen.trans_le (min_le_right _ _))
      simp only [Real.dist_eq]
      exact abs_max_sub_max_le_abs _ _ _
  · have := hE.1 i hi
    rw [uIcc_of_le hac] at this
    rw [uIcc_of_le h₁]
    exact ⟨⟨le_min this.1.1 h₁, min_le_right _ _⟩, ⟨le_min this.2.1 h₁, min_le_right _ _⟩⟩
  · exact fun i hi j hj hij ↦ (hE.2 hi hj hij).mono (uIoc_min_subset _ _ b)
      (uIoc_min_subset _ _ b)
  · refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_) (hlen.trans_le (min_le_left _ _))
    simp only [Real.dist_eq]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

/-- **Adjacent intervals**: a function absolutely continuous on `uIcc a b` and on `uIcc b c` is
absolutely continuous on `uIcc a c`. -/
theorem AbsolutelyContinuousOnInterval.trans {f : ℝ → X} {c : ℝ}
    (hab : AbsolutelyContinuousOnInterval f a b) (hbc : AbsolutelyContinuousOnInterval f b c) :
    AbsolutelyContinuousOnInterval f a c := by
  wlog hac : a ≤ c generalizing a c
  · exact (this hbc.symm hab.symm (le_of_not_ge hac)).symm
  rcases le_total a b with h₁ | h₁
  · rcases le_total b c with h₂ | h₂
    · exact AbsolutelyContinuousOnInterval.trans_of_le hab hbc h₁ h₂
    · exact hab.mono (uIcc_subset_uIcc_left (mem_uIcc.2 (Or.inl ⟨hac, h₂⟩)))
  · exact hbc.mono (uIcc_subset_uIcc (mem_uIcc.2 (Or.inl ⟨h₁, hac⟩)) right_mem_uIcc)

/-- An absolutely continuous curve in a finite-dimensional space is differentiable almost
everywhere on its interval. -/
theorem AbsolutelyContinuousOnInterval.ae_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∀ᵐ t, t ∈ uIcc a b → HasDerivAt γ (deriv γ t) t := by
  filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
  exact (ht hmem).hasDerivAt

/-- A segment `s ↦ p + s • v` is absolutely continuous on every interval. -/
theorem absolutelyContinuousOnInterval_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p v : E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ p + s • v) a b :=
  ContDiffOn.absolutelyContinuousOnInterval
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn

/-- The derivative of a segment `s ↦ p + s • v` is `v`. -/
theorem hasDerivAt_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p v : E)
    (t : ℝ) : HasDerivAt (fun s : ℝ ↦ p + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add p

end Curves

/-! ### Rademacher's theorem for locally Lipschitz maps -/

section Rademacher

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F}

/-- **Rademacher's theorem** on the interior of a set: a map that is Lipschitz on `U` is
differentiable at almost every point of the interior of `U`. -/
theorem LipschitzOnWith.ae_differentiableAt_of_mem_interior {K : NNReal} {U : Set E}
    (hf : LipschitzOnWith K f U) : ∀ᵐ x ∂μ, x ∈ interior U → DifferentiableAt ℝ f x := by
  filter_upwards [hf.ae_differentiableWithinAt_of_mem (μ := μ)] with y hy hyU
  exact (hy (interior_subset hyU)).differentiableAt (mem_interior_iff_mem_nhds.1 hyU)

/-- **Rademacher's theorem** for locally Lipschitz maps between finite-dimensional spaces. -/
theorem LocallyLipschitz.ae_differentiableAt (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ f x := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x _ ↦ ?_
  obtain ⟨K, t, ht, hK⟩ := hf x
  refine ⟨{y | ¬DifferentiableAt ℝ f y} ∩ interior t,
    inter_mem_nhdsWithin _ (interior_mem_nhds.2 ht), ?_⟩
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [LipschitzOnWith.ae_differentiableAt_of_mem_interior μ hK] with y hy ⟨hnd, hyt⟩
  exact hnd (hy hyt)

/-- **Fubini along lines**: for a null set `N` and a direction `v`, for almost every `y` the line
`s ↦ y + s • v` meets `N` in a null set of parameters. The case `L = toSpanSingleton v` of
Mathlib's `MeasureTheory.ae_ae_add_linearMap_mem_iff`. -/
theorem ae_ae_add_smul_notMem {μ : Measure E} [μ.IsAddHaarMeasure] {N : Set E} (hN : μ N = 0)
    (v : E) :
    ∀ᵐ y ∂μ, ∀ᵐ s : ℝ, y + s • v ∉ N := by
  have h := (ae_ae_add_linearMap_mem_iff (LinearMap.toSpanSingleton ℝ E v) volume μ
    (measurableSet_toMeasurable μ N).compl).2
    (measure_eq_zero_iff_ae_notMem.1 (by rwa [measure_toMeasurable]))
  filter_upwards [h] with y hy
  filter_upwards [hy] with s hs
  exact fun hN' ↦ hs (subset_toMeasurable μ N hN')

/-- A locally Lipschitz function whose derivative vanishes almost everywhere is constant: along
almost every line it is absolutely continuous with derivative `0` almost everywhere
(`ConvexAnalysis.ae_ae_add_smul_notMem`), and it is continuous. -/
theorem eq_of_ae_hasFDerivAt_zero {h : E → ℝ} (hh : LocallyLipschitz h)
    (h0 : ∀ᵐ x ∂μ, HasFDerivAt h (0 : E →L[ℝ] ℝ) x) (x y : E) : h x = h y := by
  have key : ∀ v y, h (y + v) = h y := by
    intro v
    have hN : μ {x | ¬HasFDerivAt h (0 : E →L[ℝ] ℝ) x} = 0 := ae_iff.1 h0
    have h1 : ∀ᵐ y ∂μ, h (y + v) = h y := by
      filter_upwards [ae_ae_add_smul_notMem hN v] with y hy
      have hφ := LocallyLipschitz.comp_absolutelyContinuousOnInterval hh
        (absolutelyContinuousOnInterval_add_smul y v 0 1)
      obtain ⟨C, hC⟩ := hφ.const_of_ae_hasDerivAt_zero (by
        filter_upwards [hy] with s hs _
        have hd : HasFDerivAt h (0 : E →L[ℝ] ℝ) (y + s • v) := not_not.1 hs
        simpa [Function.comp_def] using hd.comp_hasDerivAt s (hasDerivAt_add_smul y v s))
      have e1 := hC 1 (by simp)
      have e0 := hC 0 (by simp)
      simp only [Function.comp_apply, one_smul, zero_smul, add_zero] at e1 e0
      rw [e1, e0]
    exact congrFun (((hh.continuous.comp (continuous_id.add continuous_const)).ae_eq_iff_eq μ
      hh.continuous).1 h1)
  simpa using key (x - y) y

end Rademacher

end ConvexAnalysis
