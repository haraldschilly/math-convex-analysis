/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Nash
public import Mathlib.Analysis.Convex.TotallyBounded

/-!
# Schauder's fixed point theorem

## Main results

* `ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex_of_normedSpace`: **Schauder's fixed
  point theorem**. A continuous self-map of a nonempty compact convex set in a real normed space
  has a fixed point.
* `ConvexAnalysis.exists_isFixedPt_of_isClosed_of_convex_of_totallyBounded`: in a Banach space, a
  continuous self-map `f` of a nonempty closed convex set `C` with totally bounded (equivalently,
  relatively compact) image `f '' C` has a fixed point;
  `ConvexAnalysis.exists_isFixedPt_of_isClosed_of_convex_of_mapsTo_isCompact` is the same with
  `f '' C` contained in a compact set.

## Implementation notes

For `ε > 0`, cover `K` by finitely many balls `ball xᵢ ε` with `xᵢ ∈ K`. The weights
`wᵢ y = max 0 (ε - ‖y - xᵢ‖)` do not all vanish on `K`, and the **Schauder projection**
`y ↦ ∑ᵢ (wᵢ y / ∑ⱼ wⱼ y) • xᵢ` moves points of `K` by at most `ε` into the convex hull of the
`xᵢ`. Instead of working in the finite-dimensional span of the `xᵢ`, we apply Brouwer's theorem
(`ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex`) on the standard simplex of weight
vectors (`ConvexAnalysis.mixedStrategies`): `p ↦ (wᵢ (f (∑ⱼ pⱼ • xⱼ)) / ∑ₖ wₖ (f (∑ⱼ pⱼ • xⱼ)))ᵢ`
is a continuous self-map of the simplex. Its fixed points give `x ∈ K` with `‖f x - x‖ ≤ ε`; the
minimum of `‖f x - x‖` on `K` is therefore `0`.

Mathlib has no Schauder theorem. It has total boundedness of convex hulls of totally bounded
sets (`TotallyBounded.convexHull`), which gives the second form.

## References

* J. Schauder, *Der Fixpunktsatz in Funktionalräumen*, Studia Math. 2 (1930), 171–180.
* A. Granas, J. Dugundji, *Fixed Point Theory*, Springer, 2003.
-/

public section

open Set Function Metric

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Approximate fixed points: a continuous self-map of a nonempty compact convex set `K` in a real
normed space moves some point of `K` by at most `ε`. The proof applies Brouwer's theorem to the
composition of `f` with a Schauder projection, on the standard simplex. -/
private theorem exists_mem_norm_sub_le_of_isCompact_of_convex {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hne : K.Nonempty) {f : E → E} (hf : ContinuousOn f K)
    (hfK : MapsTo f K K) {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ K, ‖f x - x‖ ≤ ε := by
  obtain ⟨t, htK, htf, hcov⟩ := hK.finite_cover_balls hε
  have : Fintype t := htf.fintype
  have hcov' : ∀ y ∈ K, ∃ i : t, dist y i < ε := fun y hy ↦ by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hcov hy)
    exact ⟨⟨i, hi⟩, hyi⟩
  have : Nonempty t := let ⟨i, _⟩ := hcov' _ hne.some_mem; ⟨i⟩
  -- the weights of the Schauder projection
  set w : t → E → ℝ := fun i y ↦ max 0 (ε - dist y i)
  set W : E → ℝ := fun y ↦ ∑ i, w i y
  have hw0 : ∀ i y, 0 ≤ w i y := fun i y ↦ le_max_left _ _
  have hwc : ∀ i, Continuous (w i) := fun i ↦
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hWpos : ∀ y ∈ K, 0 < W y := fun y hy ↦ by
    obtain ⟨i, hi⟩ := hcov' y hy
    exact Finset.sum_pos' (fun j _ ↦ hw0 j y)
      ⟨i, Finset.mem_univ i, lt_max_of_lt_right (sub_pos.2 hi)⟩
  -- convex combinations of the centers
  set σ : (t → ℝ) → E := fun p ↦ ∑ i, p i • (i : E)
  have hσc : Continuous σ := continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).smul continuous_const
  have hσK : MapsTo σ (mixedStrategies t) K := fun p hp ↦
    hKc.sum_mem (fun i _ ↦ hp.1 i) hp.2 fun i _ ↦ htK i.2
  have hfσ : ContinuousOn (f ∘ σ) (mixedStrategies t) := hf.comp hσc.continuousOn hσK
  -- a self-map of the simplex
  set Φ : (t → ℝ) → t → ℝ := fun p i ↦ w i (f (σ p)) / W (f (σ p))
  have hΦc : ContinuousOn Φ (mixedStrategies t) := continuousOn_pi.2 fun i ↦
    ((hwc i).comp_continuousOn hfσ).div
      ((continuous_finsetSum _ fun j _ ↦ hwc j).comp_continuousOn hfσ)
      fun p hp ↦ (hWpos _ (hfK (hσK hp))).ne'
  have hsum : ∀ y ∈ K, ∑ i, w i y / W y = 1 := fun y hy ↦ by
    rw [← Finset.sum_div, div_self (hWpos y hy).ne']
  have hΦK : MapsTo Φ (mixedStrategies t) (mixedStrategies t) := fun p hp ↦
    ⟨fun i ↦ div_nonneg (hw0 i _) (hWpos _ (hfK (hσK hp))).le, hsum _ (hfK (hσK hp))⟩
  obtain ⟨p, hp, hfix⟩ := exists_isFixedPt_of_isCompact_of_convex isCompact_mixedStrategies
    convex_mixedStrategies mixedStrategies_nonempty hΦc hΦK
  -- `σ p` is the point
  set x := σ p
  have hxK : x ∈ K := hσK hp
  set y := f x
  have hyK : y ∈ K := hfK hxK
  refine ⟨x, hxK, ?_⟩
  have hx : x = ∑ i, (w i y / W y) • (i : E) := by
    simp only [x, σ]
    conv_lhs => rw [← hfix.eq]
  have hyx : y - x = ∑ i, (w i y / W y) • (y - i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum y hyK, one_smul, hx]
  rw [hyx]
  calc ‖∑ i, (w i y / W y) • (y - i)‖ ≤ ∑ i, (w i y / W y) * ε := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        have hc : 0 ≤ w i y / W y := div_nonneg (hw0 i y) (hWpos y hyK).le
        rw [norm_smul, Real.norm_of_nonneg hc]
        rcases lt_or_ge (dist y i) ε with h | h
        · exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact h.le) hc
        · have : w i y = 0 := max_eq_left (sub_nonpos.2 h)
          simp [this]
    _ = ε := by rw [← Finset.sum_mul, hsum y hyK, one_mul]

/-- **Schauder's fixed point theorem**: a continuous self-map of a nonempty compact convex set in
a real normed space has a fixed point. Brouwer's theorem
(`ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex`) is the finite-dimensional case. -/
theorem exists_isFixedPt_of_isCompact_of_convex_of_normedSpace {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hne : K.Nonempty) {f : E → E} (hf : ContinuousOn f K)
    (hfK : MapsTo f K K) : ∃ x ∈ K, IsFixedPt f x := by
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne (hf.sub continuousOn_id).norm
  refine ⟨x, hx, sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ ↦ ?_))⟩
  obtain ⟨z, hz, hzδ⟩ := exists_mem_norm_sub_le_of_isCompact_of_convex hK hKc hne hf hfK hδ
  rw [zero_add]
  exact (hmin hz).trans hzδ

/-- **Schauder's fixed point theorem**, second form: in a real Banach space, a continuous self-map
`f` of a nonempty closed convex set `C` whose image `f '' C` is totally bounded (equivalently,
relatively compact) has a fixed point. -/
theorem exists_isFixedPt_of_isClosed_of_convex_of_totallyBounded [CompleteSpace E] {C : Set E}
    (hC : IsClosed C) (hCc : Convex ℝ C) (hne : C.Nonempty) {f : E → E} (hf : ContinuousOn f C)
    (hfC : MapsTo f C C) (hfb : TotallyBounded (f '' C)) : ∃ x ∈ C, IsFixedPt f x := by
  set K := closure (convexHull ℝ (f '' C))
  have hKC : K ⊆ C := closure_minimal (convexHull_min (image_subset_iff.2 hfC) hCc) hC
  obtain ⟨x, hx, hfix⟩ := exists_isFixedPt_of_isCompact_of_convex_of_normedSpace
    (hfb.convexHull.closure.isCompact_of_isClosed isClosed_closure) (convex_convexHull ℝ _).closure
    (hne.image f).convexHull.closure (hf.mono hKC)
    fun y hy ↦ subset_closure (subset_convexHull ℝ _ (mem_image_of_mem f (hKC hy)))
  exact ⟨x, hKC hx, hfix⟩

/-- **Schauder's fixed point theorem** for a continuous self-map `f` of a nonempty closed convex
set `C` of a real Banach space that maps `C` into a compact set. -/
theorem exists_isFixedPt_of_isClosed_of_convex_of_mapsTo_isCompact [CompleteSpace E] {C L : Set E}
    (hC : IsClosed C) (hCc : Convex ℝ C) (hne : C.Nonempty) {f : E → E} (hf : ContinuousOn f C)
    (hfC : MapsTo f C C) (hL : IsCompact L) (hfL : MapsTo f C L) : ∃ x ∈ C, IsFixedPt f x :=
  exists_isFixedPt_of_isClosed_of_convex_of_totallyBounded hC hCc hne hf hfC
    (hL.totallyBounded.subset (image_subset_iff.2 hfL))

end ConvexAnalysis
