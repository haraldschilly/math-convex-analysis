/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Simplex

/-!
# Schauder's fixed point theorem

Schauder's fixed point theorem: a continuous self-map of a nonempty compact convex set in a real
normed space has a fixed point. It follows from Brouwer's theorem through the Schauder projection
onto the convex hull of finitely many points; the form of Granas and Dugundji
[Granas–Dugundji, Theorem (6.3.2)][GranasDugundji2003] needs neither a closed domain nor
completeness.

## Main statements

* `ConvexAnalysis.continuousOn_centerMass_max_sub_dist` and
  `ConvexAnalysis.centerMass_max_sub_dist_mem_convexHull`: the **Schauder projection**. If the
  balls `ball (a i) ε` cover `S`, the convex combination `∑ᵢ (wᵢ y / ∑ⱼ wⱼ y) • v i` with the
  weights `wᵢ y = max 0 (ε - dist y (a i))` depends continuously on `y ∈ S` and involves only the
  values `v i` with `dist y (a i) < ε`. `ConvexAnalysis.continuousOn_centerMass` and
  `ConvexAnalysis.centerMass_mem_convexHull_image` are the same for any continuous nonnegative
  weights.
* `ConvexAnalysis.exists_isFixedPt_centerMass`: a Schauder projection
  `x ↦ ∑ᵢ (wᵢ x / ∑ⱼ wⱼ x) • y i` with continuous weights, from a convex set `C` into the convex
  hull of finitely many points `y i ∈ C`, has a fixed point, in any real topological vector
  space. Schauder's and Tychonoff's theorems (`ConvexAnalysis.Tychonoff`) take their approximate
  fixed points from it.
* `ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex`: **Schauder's fixed point theorem**.
  A continuous self-map of a nonempty compact convex set in a real normed space has a fixed
  point. Brouwer's theorem
  (`ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex_of_finiteDimensional`) is the
  finite-dimensional case, Tychonoff's theorem
  (`ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex_of_locallyConvexSpace`) the
  generalization to locally convex spaces.
* `ConvexAnalysis.exists_isFixedPt_of_convex_of_mapsTo_isCompact`: the form of Granas and
  Dugundji, [Granas–Dugundji, Theorem (6.3.2)][GranasDugundji2003]. A continuous map `f` of a
  nonempty convex set `C` of a real normed space into a compact set `L ⊆ C` has a fixed point;
  `C` need not be closed nor the space complete.
  `ConvexAnalysis.exists_isFixedPt_of_isClosed_of_convex_of_mapsTo_isCompact` is the same for a
  closed `C` and any compact `L`.
* `ConvexAnalysis.exists_isFixedPt_of_isClosed_of_convex_of_totallyBounded_image`: in a Banach
  space, a continuous self-map `f` of a nonempty closed convex set `C` with totally bounded
  (equivalently, relatively compact) image `f '' C` has a fixed point. Here completeness is
  needed.

## Implementation notes

For `ε > 0`, cover the totally bounded set `f '' C` by finitely many balls `ball (a i) ε` with
centres `a i ∈ f '' C`. The Schauder projection `P` with these balls maps `f '' C` into the
convex hull of the `a i` and moves each point by less than `ε`, so a fixed point `x ∈ C` of
`P ∘ f` has `‖f x - x‖ < ε`. Such a fixed point exists by `exists_isFixedPt_centerMass`: instead
of working in the finite-dimensional span of the points, it applies Brouwer's theorem on the
probability simplex of weight vectors (`ConvexAnalysis.probabilitySimplex`), to the map
`p ↦ (normalized weights at x)` with `x = ∑ⱼ pⱼ • y j`. For a compact `L ⊆ C` with
`f '' C ⊆ L`, a subsequence of `f xₙ` converges to some `y ∈ L`, the approximate fixed points
`xₙ` converge to `y` as well, and `f y = y`.

Mathlib has no Schauder theorem.

## References

* [J. Schauder, *Der Fixpunktsatz in Funktionalräumen*][Schauder1930], Studia Math. 2 (1930),
  171–180.
* [A. Granas, J. Dugundji, *Fixed Point Theory*][GranasDugundji2003], Springer, 2003,
  Theorem (6.3.2).

## Tags

Schauder fixed point theorem, Schauder projection, compact convex set, Brouwer fixed point theorem,
totally bounded image
-/

public section

open Set Function Metric Filter Topology

namespace ConvexAnalysis

/-! ### The Schauder projection -/

section SchauderProjection

variable {X ι F : Type*} [Fintype ι] [AddCommGroup F] [Module ℝ F]

/-- The center of mass of values `v i` with nonnegative weights `w i` of positive sum lies in the
convex hull of the values with positive weight. -/
theorem centerMass_mem_convexHull_image {w : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w i)
    (hw : 0 < ∑ i, w i) (v : ι → F) :
    Finset.univ.centerMass w v ∈ convexHull ℝ (v '' {i | 0 < w i}) := by
  classical
  rw [← Finset.centerMass_filter_ne_zero]
  refine Finset.centerMass_mem_convexHull _ (fun i _ ↦ hw₀ i) ?_ fun i hi ↦ ?_
  · rwa [Finset.sum_filter_ne_zero]
  · exact mem_image_of_mem v (lt_of_le_of_ne (hw₀ i) (Finset.mem_filter.1 hi).2.symm)

/-- **Schauder projection**, continuity, for any weights: the convex combination of values `v i` in
a real topological vector space with weights `w i`, continuous on `s` and with a positive sum on
`s`, depends continuously on the point of `s`. -/
theorem continuousOn_centerMass [TopologicalSpace X] [TopologicalSpace F] [ContinuousAdd F]
    [ContinuousSMul ℝ F] {s : Set X} {w : ι → X → ℝ} (hw : ∀ i, ContinuousOn (w i) s)
    (hpos : ∀ y ∈ s, 0 < ∑ i, w i y) (v : ι → F) :
    ContinuousOn (fun y ↦ Finset.univ.centerMass (fun i ↦ w i y) v) s :=
  ((continuousOn_finsetSum _ fun i _ ↦ hw i).inv₀ fun y hy ↦ (hpos y hy).ne').smul
    (continuousOn_finsetSum _ fun i _ ↦ (hw i).smul continuousOn_const)

/-- **Fixed points of Schauder projections**. Let `C` be a nonempty convex set in a real
topological vector space, `y i` finitely many points of `C`, and `w i` weights that are
nonnegative and continuous on `C`, with a positive sum at every point of `C`. Then the map
`x ↦ ∑ᵢ (wᵢ x / ∑ⱼ wⱼ x) • y i` of `C` into the convex hull of the `y i` has a fixed point.

This is Brouwer's theorem on the probability simplex, for `p ↦ (wᵢ x / ∑ⱼ wⱼ x)ᵢ` with
`x = ∑ⱼ pⱼ • y j`; `C` need not be compact, and the space need not be normed or Hausdorff. -/
theorem exists_isFixedPt_centerMass [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {C : Set F} (hC : Convex ℝ C) (hne : C.Nonempty) {w : ι → F → ℝ}
    (hw : ∀ i, ContinuousOn (w i) C) (hw₀ : ∀ i, ∀ x ∈ C, 0 ≤ w i x)
    (hpos : ∀ x ∈ C, 0 < ∑ i, w i x) {y : ι → F} (hy : ∀ i, y i ∈ C) :
    ∃ x ∈ C, IsFixedPt (fun x ↦ Finset.univ.centerMass (fun i ↦ w i x) y) x := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hpos _ hne.some_mem
  set σ : (ι → ℝ) → F := fun p ↦ ∑ i, p i • y i
  have hσc : Continuous σ := continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).smul continuous_const
  have hσC : MapsTo σ (probabilitySimplex ι) C := fun p hp ↦
    hC.sum_mem (fun i _ ↦ hp.1 i) hp.2 fun i _ ↦ hy i
  -- the normalized weights at `σ p`, a self-map of the simplex
  set Ψ : (ι → ℝ) → ι → ℝ := fun p i ↦ w i (σ p) / ∑ j, w j (σ p)
  have hΨc : ContinuousOn Ψ (probabilitySimplex ι) := continuousOn_pi.2 fun i ↦
    ((hw i).comp hσc.continuousOn hσC).div
      ((continuousOn_finsetSum _ fun j _ ↦ hw j).comp hσc.continuousOn hσC)
      fun p hp ↦ (hpos _ (hσC hp)).ne'
  have hΨ : MapsTo Ψ (probabilitySimplex ι) (probabilitySimplex ι) := fun p hp ↦
    ⟨fun i ↦ div_nonneg (hw₀ i _ (hσC hp)) (hpos _ (hσC hp)).le, by
      simp only [Ψ, ← Finset.sum_div]
      exact div_self (hpos _ (hσC hp)).ne'⟩
  obtain ⟨p, hp, hfix⟩ := exists_isFixedPt_of_isCompact_of_convex_of_finiteDimensional
    isCompact_probabilitySimplex convex_probabilitySimplex probabilitySimplex_nonempty hΨc hΨ
  refine ⟨σ p, hσC hp, ?_⟩
  have h : ∀ i, (∑ j, w j (σ p))⁻¹ • (w i (σ p) • y i) = p i • y i := fun i ↦ by
    rw [smul_smul, ← congrFun hfix.eq i, inv_mul_eq_div]
  simp only [IsFixedPt, Finset.centerMass, Finset.smul_sum, h, σ]

variable [PseudoMetricSpace X] {ε : ℝ}

/-- The weights of the Schauder projection have a positive sum on the union of the balls. -/
private theorem sum_max_sub_dist_pos {a : ι → X} {y : X} (hy : y ∈ ⋃ i, ball (a i) ε) :
    0 < ∑ i, max 0 (ε - dist y (a i)) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  exact Finset.sum_pos' (fun j _ ↦ le_max_left _ _)
    ⟨i, Finset.mem_univ i, lt_max_of_lt_right (sub_pos.2 hi)⟩

/-- **Schauder projection**, continuity: for finitely many points `a i` and values `v i` in a real
topological vector space, the convex combination of the `v i` with the weights
`max 0 (ε - dist y (a i))` depends continuously on `y` in the union of the balls `ball (a i) ε`. -/
theorem continuousOn_centerMass_max_sub_dist [TopologicalSpace F] [ContinuousAdd F]
    [ContinuousSMul ℝ F] (a : ι → X) (v : ι → F) :
    ContinuousOn (fun y ↦ Finset.univ.centerMass (fun i ↦ max 0 (ε - dist y (a i))) v)
      (⋃ i, ball (a i) ε) :=
  continuousOn_centerMass (fun i ↦ by fun_prop) (fun _ hy ↦ sum_max_sub_dist_pos hy) v

/-- **Schauder projection**, values: at a point `y` of the union of the balls `ball (a i) ε`, the
convex combination of the values `v i` with the weights `max 0 (ε - dist y (a i))` lies in the
convex hull of the `v i` with `dist y (a i) < ε`. For `v = a` in a normed space, it lies in the
convex hull of the centres and in `ball y ε`. -/
theorem centerMass_max_sub_dist_mem_convexHull (a : ι → X) (v : ι → F) {y : X}
    (hy : y ∈ ⋃ i, ball (a i) ε) :
    Finset.univ.centerMass (fun i ↦ max 0 (ε - dist y (a i))) v ∈
      convexHull ℝ (v '' {i | dist y (a i) < ε}) := by
  convert centerMass_mem_convexHull_image (w := fun i ↦ max 0 (ε - dist y (a i)))
    (fun i ↦ le_max_left _ _) (sum_max_sub_dist_pos hy) v using 4 with i
  simp

end SchauderProjection

/-! ### Schauder's fixed point theorem -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Approximate fixed points: a continuous self-map `f` of a nonempty convex set `C` in a real
normed space with totally bounded image `f '' C` moves some point of `C` by less than `ε`. The
point is a fixed point of the composition of `f` with a Schauder projection onto finitely many
points of `f '' C` (`exists_isFixedPt_centerMass`). -/
private theorem exists_mem_norm_sub_lt_of_totallyBounded_image {C : Set E} (hCc : Convex ℝ C)
    (hne : C.Nonempty) {f : E → E} (hf : ContinuousOn f C) (hfC : MapsTo f C C)
    (hfb : TotallyBounded (f '' C)) {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ C, ‖f x - x‖ < ε := by
  obtain ⟨t, htS, htf, hcov⟩ := finite_approx_of_totallyBounded hfb ε hε
  have : Fintype t := htf.fintype
  set a : t → E := Subtype.val
  have hcov' : ∀ x ∈ C, f x ∈ ⋃ i, ball (a i) ε := fun x hx ↦ by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hcov (mem_image_of_mem f hx))
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hyi⟩
  obtain ⟨x, hxC, hx⟩ := exists_isFixedPt_centerMass hCc hne
    (w := fun i x ↦ max 0 (ε - dist (f x) (a i))) (fun i ↦ by fun_prop)
    (fun i x _ ↦ le_max_left _ _) (fun x hx ↦ sum_max_sub_dist_pos (hcov' x hx))
    fun i ↦ image_subset_iff.2 hfC (htS i.2)
  have h := centerMass_max_sub_dist_mem_convexHull a a (hcov' x hxC)
  rw [show Finset.univ.centerMass (fun i ↦ max 0 (ε - dist (f x) (a i))) a = x from hx.eq] at h
  have hx' : x ∈ ball (f x) ε := convexHull_min (by
    rintro _ ⟨i, hi, rfl⟩
    exact mem_ball'.2 hi) (convex_ball _ _) h
  rw [mem_ball, dist_comm, dist_eq_norm] at hx'
  exact ⟨x, hxC, hx'⟩

/-- **Schauder's fixed point theorem** in the form of
[Granas–Dugundji, Theorem (6.3.2)][GranasDugundji2003]: a continuous map `f` of a nonempty convex
set `C` in a real normed space into a compact set `L ⊆ C` (a compact map in the sense of
[Granas–Dugundji, Definition (6.1.1) (i)][GranasDugundji2003]) has a fixed point. Neither closedness
of `C` nor completeness of the space is needed. -/
theorem exists_isFixedPt_of_convex_of_mapsTo_isCompact {C L : Set E} (hCc : Convex ℝ C)
    (hne : C.Nonempty) {f : E → E} (hf : ContinuousOn f C) (hL : IsCompact L) (hLC : L ⊆ C)
    (hfL : MapsTo f C L) : ∃ x ∈ C, IsFixedPt f x := by
  choose x hxC hx using fun n : ℕ ↦ exists_mem_norm_sub_lt_of_totallyBounded_image hCc hne hf
    (hfL.mono_right hLC) (hL.totallyBounded.subset (image_subset_iff.2 hfL))
    (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨y, hyL, φ, hφ, hlim⟩ := hL.tendsto_subseq fun n ↦ hfL (hxC n)
  have h0 : Tendsto (fun n ↦ f (x n) - x n) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (hx n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hxlim : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 y) := by
    simpa using hlim.sub (h0.comp hφ.tendsto_atTop)
  have hfy : Tendsto (fun n ↦ f (x (φ n))) atTop (𝓝 (f y)) :=
    (hf y (hLC hyL)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hxlim, Eventually.of_forall fun n ↦ hxC (φ n)⟩)
  exact ⟨y, hLC hyL, tendsto_nhds_unique hfy hlim⟩

/-- **Schauder's fixed point theorem** [Schauder][Schauder1930]: a continuous self-map of a nonempty
compact convex set in a real normed space has a fixed point. Brouwer's theorem
(`ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex_of_finiteDimensional`) is the
finite-dimensional case. -/
theorem exists_isFixedPt_of_isCompact_of_convex {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hne : K.Nonempty) {f : E → E} (hf : ContinuousOn f K)
    (hfK : MapsTo f K K) : ∃ x ∈ K, IsFixedPt f x :=
  exists_isFixedPt_of_convex_of_mapsTo_isCompact hKc hne hf hK subset_rfl hfK

/-- **Schauder's fixed point theorem** for a continuous self-map `f` of a nonempty closed convex
set `C` of a real normed space that maps `C` into a compact set. -/
theorem exists_isFixedPt_of_isClosed_of_convex_of_mapsTo_isCompact {C L : Set E}
    (hC : IsClosed C) (hCc : Convex ℝ C) (hne : C.Nonempty) {f : E → E} (hf : ContinuousOn f C)
    (hfC : MapsTo f C C) (hL : IsCompact L) (hfL : MapsTo f C L) : ∃ x ∈ C, IsFixedPt f x :=
  exists_isFixedPt_of_convex_of_mapsTo_isCompact hCc hne hf (hL.inter_right hC)
    inter_subset_right fun _ hx ↦ ⟨hfL hx, hfC hx⟩

/-- **Schauder's fixed point theorem**, second form: in a real Banach space, a continuous self-map
`f` of a nonempty closed convex set `C` whose image `f '' C` is totally bounded (equivalently,
relatively compact) has a fixed point.

Completeness is needed. In the space `c₀₀` of finitely supported real sequences with the `ℓ²`
norm, let `C` be the closed unit ball and `(f x)₁ = 1 / 2`, `(f x)ₖ₊₁ = 2⁻⁽ᵏ⁺¹⁾ xₖ`. Then `f` is
continuous, `f '' C ⊆ C` is totally bounded, and the only fixed point of `f` in `ℓ²`,
`xₖ₊₁ = 2⁻⁽ᵏ⁺¹⁾ xₖ` with `x₁ = 1 / 2`, is not finitely supported. -/
theorem exists_isFixedPt_of_isClosed_of_convex_of_totallyBounded_image [CompleteSpace E]
    {C : Set E} (hC : IsClosed C) (hCc : Convex ℝ C) (hne : C.Nonempty) {f : E → E}
    (hf : ContinuousOn f C) (hfC : MapsTo f C C) (hfb : TotallyBounded (f '' C)) :
    ∃ x ∈ C, IsFixedPt f x :=
  exists_isFixedPt_of_convex_of_mapsTo_isCompact hCc hne hf
    (hfb.closure.isCompact_of_isClosed isClosed_closure)
    (closure_minimal (image_subset_iff.2 hfC) hC) fun _ hx ↦ subset_closure (mem_image_of_mem f hx)

end ConvexAnalysis
