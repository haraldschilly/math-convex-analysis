/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Nash

/-!
# The Knaster–Kuratowski–Mazurkiewicz lemma

## Main results

* `ConvexAnalysis.exists_forall_mem_of_forall_exists_pos_mem`: the KKM lemma on the standard
  simplex: closed sets `G i` such that every point `p` of the simplex lies in some `G i` with
  `p i > 0` have a common point in the simplex.
* `ConvexAnalysis.convexHull_inter_iInter_nonempty`: the **Knaster–Kuratowski–Mazurkiewicz
  lemma**. For finitely many points `a i` of a real topological vector space and closed sets
  `F i` with `convexHull ℝ (a '' J) ⊆ ⋃ i ∈ J, F i` for every finite `J`, the intersection
  `⋂ i, F i` meets `convexHull ℝ (range a)`.
* `ConvexAnalysis.iInter_nonempty_of_isCompact`: **Ky Fan's KKM lemma**, the same for an arbitrary
  family of closed sets, one of which is compact.

## Implementation notes

On the simplex, if the closed sets `G i` had no common point, the distances `dᵢ p` from `p` to
`G i` would not all vanish, and `p ↦ (pᵢ + dᵢ p) / (1 + ∑ₖ dₖ p)` would be a continuous self-map
of the simplex. At a fixed point `p` (Brouwer's theorem,
`ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex`), `pᵢ ∑ₖ dₖ p = dᵢ p` for all `i`; this
is `0` for an `i` with `pᵢ > 0` and `p ∈ G i`, so `∑ₖ dₖ p = 0`, a contradiction. The general
lemma pulls the sets `F i` back to the simplex along `p ↦ ∑ᵢ pᵢ • a i`. The standard simplex is
`ConvexAnalysis.mixedStrategies`. Ky Fan's version follows from the finite one by the finite
intersection property of the compact set (`IsCompact.inter_iInter_nonempty`).

Mathlib has no KKM lemma and no Sperner lemma (see `ConvexAnalysis.Brouwer`).

## References

* B. Knaster, C. Kuratowski, S. Mazurkiewicz, *Ein Beweis des Fixpunktsatzes für
  n-dimensionale Simplexe*, Fund. Math. 14 (1929), 132–137.
* K. Fan, *A generalization of Tychonoff's fixed point theorem*, Math. Ann. 142 (1961),
  305–310.
* A. Granas, J. Dugundji, *Fixed Point Theory*, Springer, 2003.
-/

public section

open Set Function Metric

namespace ConvexAnalysis

/-- The **KKM lemma on the standard simplex**: closed sets `G i` such that every point `p` of the
standard simplex lies in some `G i` with `0 < p i` have a common point in the simplex. -/
theorem exists_forall_mem_of_forall_exists_pos_mem {ι : Type*} [Fintype ι] [Nonempty ι]
    {G : ι → Set (ι → ℝ)} (hG : ∀ i, IsClosed (G i))
    (h : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → ∃ i, 0 < p i ∧ p ∈ G i) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ i, p ∈ G i := by
  classical
  by_contra! hcon
  -- each `G i` contains the vertex `Pi.single i 1`
  have hne : ∀ i, (G i).Nonempty := fun i ↦ by
    obtain ⟨j, hj, hjG⟩ := h _ (single_mem_mixedStrategies i).1 (single_mem_mixedStrategies i).2
    have hji : j = i := by
      by_contra hji
      simp [hji] at hj
    exact ⟨_, hji ▸ hjG⟩
  set d : ι → (ι → ℝ) → ℝ := fun i p ↦ infDist p (G i)
  set D : (ι → ℝ) → ℝ := fun p ↦ ∑ k, d k p
  have hD0 : ∀ p, 0 ≤ D p := fun p ↦ Finset.sum_nonneg fun k _ ↦ infDist_nonneg
  set T : (ι → ℝ) → ι → ℝ := fun p j ↦ (p j + d j p) / (1 + D p)
  have hTc : ContinuousOn T (mixedStrategies ι) := by
    refine (continuous_pi fun j ↦ ?_).continuousOn
    exact ((continuous_apply j).add (continuous_infDist_pt _)).div
      (continuous_const.add (continuous_finsetSum _ fun k _ ↦ continuous_infDist_pt _))
      fun p ↦ (add_pos_of_pos_of_nonneg one_pos (hD0 p)).ne'
  have hTK : MapsTo T (mixedStrategies ι) (mixedStrategies ι) := fun p hp ↦ by
    have hpos : 0 < 1 + D p := add_pos_of_pos_of_nonneg one_pos (hD0 p)
    refine ⟨fun j ↦ div_nonneg (add_nonneg (hp.1 j) infDist_nonneg) hpos.le, ?_⟩
    simp only [T, ← Finset.sum_div, Finset.sum_add_distrib, hp.2]
    exact div_self hpos.ne'
  obtain ⟨p, hp, hfix⟩ := exists_isFixedPt_of_isCompact_of_convex isCompact_mixedStrategies
    convex_mixedStrategies mixedStrategies_nonempty hTc hTK
  have hpos : 0 < 1 + D p := add_pos_of_pos_of_nonneg one_pos (hD0 p)
  -- `p j * D p = d j p` for all `j`
  have hpj : ∀ j, p j * D p = d j p := fun j ↦ by
    have := congrFun hfix.eq j
    simp only [T] at this
    rw [div_eq_iff hpos.ne'] at this
    linarith
  obtain ⟨i, hi, hiG⟩ := h p hp.1 hp.2
  obtain ⟨k, hk⟩ := hcon p hp.1 hp.2
  have hDp : 0 < D p := lt_of_lt_of_le (((hG k).notMem_iff_infDist_pos (hne k)).1 hk)
    (Finset.single_le_sum (f := fun k ↦ d k p) (fun k _ ↦ infDist_nonneg) (Finset.mem_univ k))
  have := hpj i
  rw [show d i p = 0 from infDist_zero_of_mem hiG] at this
  exact (mul_pos hi hDp).ne' this

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- The **Knaster–Kuratowski–Mazurkiewicz lemma**: for finitely many points `a i` of a real
topological vector space and closed sets `F i` such that the convex hull of `a '' J` is covered
by the `F i` with `i ∈ J`, for every finite `J`, the intersection `⋂ i, F i` meets the convex
hull of the points. -/
theorem convexHull_inter_iInter_nonempty {ι : Type*} [Finite ι] [Nonempty ι] (a : ι → E)
    {F : ι → Set E} (hF : ∀ i, IsClosed (F i))
    (h : ∀ J : Finset ι, convexHull ℝ (a '' J) ⊆ ⋃ i ∈ J, F i) :
    (convexHull ℝ (range a) ∩ ⋂ i, F i).Nonempty := by
  classical
  have := Fintype.ofFinite ι
  set σ : (ι → ℝ) → E := fun p ↦ ∑ i, p i • a i
  have hσc : Continuous σ := continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).smul continuous_const
  obtain ⟨p, hp0, hp1, hpF⟩ := exists_forall_mem_of_forall_exists_pos_mem
    (G := fun i ↦ σ ⁻¹' F i) (fun i ↦ (hF i).preimage hσc) fun p hp0 hp1 ↦ by
      set J := Finset.univ.filter fun i ↦ p i ≠ 0
      have hσJ : σ p = ∑ i ∈ J, p i • a i :=
        (Finset.sum_filter_of_ne fun i _ hi ↦ left_ne_zero_of_smul hi).symm
      have hpJ : ∑ i ∈ J, p i = 1 := (Finset.sum_filter_of_ne fun _ _ hi ↦ hi).trans hp1
      have hmem : σ p ∈ convexHull ℝ (a '' J) := hσJ ▸ (convex_convexHull ℝ _).sum_mem
        (fun i _ ↦ hp0 i) hpJ fun i hi ↦ subset_convexHull ℝ _ (mem_image_of_mem a hi)
      obtain ⟨i, hiJ, hi⟩ := mem_iUnion₂.1 (h J hmem)
      exact ⟨i, lt_of_le_of_ne (hp0 i) (Finset.mem_filter.1 hiJ).2.symm, hi⟩
  refine ⟨σ p, ?_, mem_iInter.2 hpF⟩
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hp0 i) hp1 fun i _ ↦
    subset_convexHull ℝ _ (mem_range_self i)

/-- **Ky Fan's KKM lemma**: for points `a i` of a real topological vector space and closed sets
`F i`, indexed by an arbitrary type, such that the convex hull of `a '' J` is covered by the `F i`
with `i ∈ J`, for every finite `J`, the intersection `⋂ i, F i` is nonempty if one of the `F i`
is compact. -/
theorem iInter_nonempty_of_isCompact {ι : Type*} (a : ι → E) {F : ι → Set E}
    (hF : ∀ i, IsClosed (F i)) (h : ∀ J : Finset ι, convexHull ℝ (a '' J) ⊆ ⋃ i ∈ J, F i)
    {i₀ : ι} (hi₀ : IsCompact (F i₀)) : (⋂ i, F i).Nonempty := by
  classical
  refine (hi₀.inter_iInter_nonempty F hF fun u ↦ ?_).mono inter_subset_right
  -- the KKM lemma for the finite family indexed by `insert i₀ u`
  set J := insert i₀ u
  have : Nonempty J := ⟨⟨i₀, Finset.mem_insert_self i₀ u⟩⟩
  obtain ⟨x, -, hx⟩ := convexHull_inter_iInter_nonempty (fun j : J ↦ a j)
    (F := fun j : J ↦ F j) (fun j ↦ hF j) fun J' ↦ by
      have hJ' := h (J'.map (Embedding.subtype _))
      rw [Finset.coe_map, Embedding.coe_subtype, image_image] at hJ'
      refine hJ'.trans (iUnion₂_subset fun i hi ↦ ?_)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      exact subset_iUnion₂ (s := fun j (_ : j ∈ J') ↦ F j) j hj
  rw [mem_iInter] at hx
  refine ⟨x, hx ⟨i₀, Finset.mem_insert_self i₀ u⟩, mem_iInter₂.2 fun i hi ↦ ?_⟩
  exact hx ⟨i, Finset.mem_insert_of_mem hi⟩

end ConvexAnalysis
