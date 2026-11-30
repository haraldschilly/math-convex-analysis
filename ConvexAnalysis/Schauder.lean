/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Simplex

/-!
# Schauder's fixed point theorem

## Main results

* `ConvexAnalysis.continuousOn_centerMass_max_sub_dist` and
  `ConvexAnalysis.centerMass_max_sub_dist_mem_convexHull`: the **Schauder projection**. If the
  balls `ball (a i) ε` cover `S`, the convex combination `∑ᵢ (wᵢ y / ∑ⱼ wⱼ y) • v i` with the
  weights `wᵢ y = max 0 (ε - dist y (a i))` depends continuously on `y ∈ S` and involves only the
  values `v i` with `dist y (a i) < ε`. Kakutani's theorem (`ConvexAnalysis.Kakutani`) uses it
  too.
* `ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex`: **Schauder's fixed point theorem**.
  A continuous self-map of a nonempty compact convex set in a real normed space has a fixed
  point. Brouwer's theorem
  (`ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex_of_finiteDimensional`) is the
  finite-dimensional case.
* `ConvexAnalysis.exists_isFixedPt_of_convex_of_mapsTo_isCompact`: the form of Granas and
  Dugundji. A continuous map `f` of a nonempty convex set `C` of a real normed space into a
  compact set `L ⊆ C` has a fixed point; `C` need not be closed nor the space complete.
  `ConvexAnalysis.exists_isFixedPt_of_isClosed_of_convex_of_mapsTo_isCompact` is the same for a
  closed `C` and any compact `L`.
* `ConvexAnalysis.exists_isFixedPt_of_isClosed_of_convex_of_totallyBounded_image`: in a Banach
  space, a continuous self-map `f` of a nonempty closed convex set `C` with totally bounded
  (equivalently, relatively compact) image `f '' C` has a fixed point. Here completeness is
  needed.

## Implementation notes

For `ε > 0`, cover the totally bounded set `f '' C` by finitely many balls `ball (a i) ε` with
centres `a i ∈ f '' C`. The Schauder projection `P` with these balls maps `f '' C` into the
convex hull of the `a i` and moves each point by less than `ε`. Instead of working in the
finite-dimensional span of the `a i`, we apply Brouwer's theorem on the probability simplex of
weight vectors (`ConvexAnalysis.probabilitySimplex`): `p ↦ (weights of P at f (∑ⱼ pⱼ • a j))` is
a continuous self-map of the simplex. Both the weight vector and the point are values of the
Schauder projection, for the values `v i = (Pi.single i 1, a i)` in `(ι → ℝ) × E`. A fixed point
`p` gives `x = ∑ⱼ pⱼ • a j ∈ C` with `‖f x - x‖ < ε`. For a compact `L ⊆ C` with
`f '' C ⊆ L`, a subsequence of `f xₙ` converges to some `y ∈ L`, the approximate fixed points
`xₙ` converge to `y` as well, and `f y = y`.

Mathlib has no Schauder theorem.

## References

* J. Schauder, *Der Fixpunktsatz in Funktionalräumen*, Studia Math. 2 (1930), 171–180.
* A. Granas, J. Dugundji, *Fixed Point Theory*, Springer, 2003.
-/

public section

open Set Function Metric Filter Topology

namespace ConvexAnalysis

/-! ### The Schauder projection -/

section SchauderProjection

variable {X ι F : Type*} [PseudoMetricSpace X] [Fintype ι] [AddCommGroup F] [Module ℝ F]
  {ε : ℝ}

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
      (⋃ i, ball (a i) ε) := by
  have hc : ∀ i, Continuous fun y ↦ max 0 (ε - dist y (a i)) := fun i ↦ by fun_prop
  exact ((continuous_finsetSum _ fun i _ ↦ hc i).continuousOn.inv₀
    fun y hy ↦ (sum_max_sub_dist_pos hy).ne').smul
    (continuous_finsetSum _ fun i _ ↦ (hc i).smul continuous_const).continuousOn

/-- **Schauder projection**, values: at a point `y` of the union of the balls `ball (a i) ε`, the
convex combination of the values `v i` with the weights `max 0 (ε - dist y (a i))` lies in the
convex hull of the `v i` with `dist y (a i) < ε`. For `v = a` in a normed space, it lies in the
convex hull of the centres and in `ball y ε`. -/
theorem centerMass_max_sub_dist_mem_convexHull (a : ι → X) (v : ι → F) {y : X}
    (hy : y ∈ ⋃ i, ball (a i) ε) :
    Finset.univ.centerMass (fun i ↦ max 0 (ε - dist y (a i))) v ∈
      convexHull ℝ (v '' {i | dist y (a i) < ε}) := by
  classical
  rw [← Finset.centerMass_filter_ne_zero]
  refine Finset.centerMass_mem_convexHull _ (fun i _ ↦ le_max_left _ _) ?_ fun i hi ↦ ?_
  · rw [Finset.sum_filter_ne_zero]
    exact sum_max_sub_dist_pos hy
  · rw [Finset.mem_filter] at hi
    exact mem_image_of_mem v (not_le.1 fun h ↦ hi.2 (max_eq_left (sub_nonpos.2 h)))

end SchauderProjection

/-! ### Schauder's fixed point theorem -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Approximate fixed points: a continuous self-map `f` of a nonempty convex set `C` in a real
normed space with totally bounded image `f '' C` moves some point of `C` by less than `ε`. The
proof applies Brouwer's theorem on the probability simplex to the composition of `f` with a
Schauder projection onto finitely many points of `f '' C`. -/
private theorem exists_mem_norm_sub_lt_of_totallyBounded_image {C : Set E} (hCc : Convex ℝ C)
    (hne : C.Nonempty) {f : E → E} (hf : ContinuousOn f C) (hfC : MapsTo f C C)
    (hfb : TotallyBounded (f '' C)) {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ C, ‖f x - x‖ < ε := by
  classical
  obtain ⟨t, htS, htf, hcov⟩ := finite_approx_of_totallyBounded hfb ε hε
  have : Fintype t := htf.fintype
  set a : t → E := Subtype.val
  have hcov' : f '' C ⊆ ⋃ i, ball (a i) ε := fun y hy ↦ by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hyi⟩
  have : Nonempty t :=
    let ⟨i, _⟩ := mem_iUnion.1 (hcov' (mem_image_of_mem f hne.some_mem)); ⟨i⟩
  -- convex combinations of the centres
  set σ : (t → ℝ) → E := fun p ↦ ∑ i, p i • a i
  have hσc : Continuous σ := continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).smul continuous_const
  have hσC : MapsTo σ (probabilitySimplex t) C := fun p hp ↦
    hCc.sum_mem (fun i _ ↦ hp.1 i) hp.2 fun i _ ↦ image_subset_iff.2 hfC (htS i.2)
  have hfσ : MapsTo (f ∘ σ) (probabilitySimplex t) (⋃ i, ball (a i) ε) := fun p hp ↦
    hcov' (mem_image_of_mem f (hσC hp))
  -- the Schauder projection, with the weight vector in the first component
  set v : t → (t → ℝ) × E := fun i ↦ (Pi.single i 1, a i)
  set P : E → (t → ℝ) × E := fun y ↦
    Finset.univ.centerMass (fun i ↦ max 0 (ε - dist y (a i))) v
  have hgraph : Convex ℝ {q : (t → ℝ) × E | σ q.1 = q.2} := by
    intro q hq r hr α β _ _ hαβ
    simp only [mem_ofPred_eq, σ] at hq hr ⊢
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      hq, hr]
  have hP : ∀ y ∈ ⋃ i, ball (a i) ε,
      P y ∈ (probabilitySimplex t ×ˢ ball y ε) ∩ {q | σ q.1 = q.2} := by
    intro y hy
    refine convexHull_min ?_ ((convex_probabilitySimplex.prod (convex_ball y ε)).inter hgraph)
      (centerMass_max_sub_dist_mem_convexHull a v hy)
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨⟨single_mem_probabilitySimplex i, mem_ball'.2 hi⟩, ?_⟩
    simp [σ, v, Pi.single_apply]
  -- a self-map of the simplex
  set Φ : (t → ℝ) → t → ℝ := fun p ↦ (P (f (σ p))).1
  have hΦc : ContinuousOn Φ (probabilitySimplex t) :=
    continuous_fst.comp_continuousOn ((continuousOn_centerMass_max_sub_dist a v).comp
      (hf.comp hσc.continuousOn hσC) hfσ)
  have hΦ : MapsTo Φ (probabilitySimplex t) (probabilitySimplex t) := fun p hp ↦
    (hP _ (hfσ hp)).1.1
  obtain ⟨p, hp, hfix⟩ := exists_isFixedPt_of_isCompact_of_convex_of_finiteDimensional
    isCompact_probabilitySimplex convex_probabilitySimplex probabilitySimplex_nonempty hΦc hΦ
  obtain ⟨⟨-, hball⟩, hσ⟩ := hP (f (σ p)) (hfσ hp)
  have hσp : σ p = (P (f (σ p))).2 := by
    have h : (P (f (σ p))).1 = p := hfix.eq
    rw [mem_ofPred_eq, h] at hσ
    exact hσ
  refine ⟨σ p, hσC hp, ?_⟩
  rw [mem_ball, ← hσp] at hball
  rwa [dist_comm, dist_eq_norm] at hball

/-- **Schauder's fixed point theorem** in the form of Granas and Dugundji: a continuous map `f`
of a nonempty convex set `C` in a real normed space into a compact set `L ⊆ C` has a fixed point.
Neither closedness of `C` nor completeness of the space is needed. -/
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

/-- **Schauder's fixed point theorem**: a continuous self-map of a nonempty compact convex set in
a real normed space has a fixed point. Brouwer's theorem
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
