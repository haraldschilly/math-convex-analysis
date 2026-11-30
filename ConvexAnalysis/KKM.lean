/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Simplex

/-!
# The Knaster–Kuratowski–Mazurkiewicz lemma

The lemma of Knaster, Kuratowski and Mazurkiewicz: if closed sets `F i` cover, for every finite set
`J` of indices, the convex hull of the points `a i` with `i ∈ J`, then the sets `F i` have a common
point. It is proved from Brouwer's theorem, in any real topological vector space, together with Ky
Fan's version for infinite families.

## Main definitions

* `ConvexAnalysis.IsKKMMap a F`: the sets `F i` form a **KKM map** for the points `a i` (Dugundji
  and Granas, [Granas–Dugundji, Definition (3.1.1)][GranasDugundji2003], here for an indexed
  family of points): the convex hull of the points `a i` with `i ∈ J` is covered by the `F i` with
  `i ∈ J`, for every finite `J`. Then `a i ∈ F i` (`IsKKMMap.mem`).

## Main statements

* `ConvexAnalysis.probabilitySimplex_inter_iInter_nonempty`: the KKM lemma on the probability
  simplex: closed sets `G i` such that every point `p` of the simplex lies in some `G i` with
  `p i > 0` have a common point in the simplex. The hypothesis is the KKM condition for the
  vertices `Pi.single i 1` (`ConvexAnalysis.isKKMMap_single_iff`).
* `ConvexAnalysis.IsKKMMap.convexHull_inter_iInter_nonempty`: the **Knaster–Kuratowski–Mazurkiewicz
  lemma**. For finitely many points `a i` of a real topological vector space and a KKM map of
  closed sets `F i`, the intersection `⋂ i, F i` meets `convexHull ℝ (range a)` (compare
  [Granas–Dugundji, Theorems (5.8.1) and (5.8.5)][GranasDugundji2003]).
* `ConvexAnalysis.IsKKMMap.iInter_nonempty_of_isCompact`: **Ky Fan's KKM lemma**, the same for a
  KKM map of closed sets indexed by an arbitrary type, one of which is compact
  ([Granas–Dugundji, Theorem (5.8.2)][GranasDugundji2003], the topological KKM principle, there in
  a Hausdorff space).

## Implementation notes

On the simplex, if the closed sets `G i` had no common point, the distances `dᵢ p` from `p` to
`G i` would not all vanish, and `p ↦ (pᵢ + dᵢ p) / (1 + ∑ₖ dₖ p)` would be a continuous self-map
of the simplex. At a fixed point `p` (Brouwer's theorem,
`ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex_of_finiteDimensional`),
`pᵢ ∑ₖ dₖ p = dᵢ p` for all `i`; this is `0` for an `i` with `pᵢ > 0` and `p ∈ G i`, so
`∑ₖ dₖ p = 0`, a contradiction. The general lemma pulls the sets `F i` back to the simplex along
`p ↦ ∑ᵢ pᵢ • a i`. Ky Fan's version follows from the finite one by the finite intersection
property of the compact set (`IsCompact.inter_iInter_nonempty`).

Mathlib has no KKM lemma and no Sperner lemma (see `ConvexAnalysis.Brouwer`).

## References

* [B. Knaster, C. Kuratowski, S. Mazurkiewicz, *Ein Beweis des Fixpunktsatzes für n-dimensionale
  Simplexe*][KnasterKuratowskiMazurkiewicz1929], Fund. Math. 14 (1929), 132–137.
* [K. Fan, *A generalization of Tychonoff's fixed point theorem*][Fan1961], Math. Ann. 142 (1961),
  305–310.
* [A. Granas, J. Dugundji, *Fixed Point Theory*][GranasDugundji2003], Springer, 2003,
  Definition (3.1.1) and Section 5.8.

## Tags

KKM lemma, Knaster–Kuratowski–Mazurkiewicz lemma, KKM map, Ky Fan's lemma, probability simplex,
Brouwer fixed point theorem
-/

@[expose] public section

open Set Function Metric

namespace ConvexAnalysis

variable {ι E : Type*}

/-! ### KKM maps -/

section KKMMap

variable [AddCommGroup E] [Module ℝ E] {a : ι → E} {F G : ι → Set E}

/-- The sets `F i` form a **KKM map** for the points `a i`
([Granas–Dugundji, Definition (3.1.1)][GranasDugundji2003]) if the convex hull of the points `a i`
with `i ∈ J` is covered by the sets `F i` with `i ∈ J`, for every finite `J`. Granas and Dugundji
define it for a map on a set of points; the indexed family here may repeat points. -/
def IsKKMMap (a : ι → E) (F : ι → Set E) : Prop :=
  ∀ J : Finset ι, convexHull ℝ (a '' J) ⊆ ⋃ i ∈ J, F i

/-- For a KKM map, `a i ∈ F i`. -/
theorem IsKKMMap.mem (h : IsKKMMap a F) (i : ι) : a i ∈ F i := by
  classical
  simpa using h {i} (subset_convexHull ℝ _ (by simp))

/-- Larger sets form a KKM map as well. -/
theorem IsKKMMap.mono (h : IsKKMMap a F) (hFG : ∀ i, F i ⊆ G i) : IsKKMMap a G :=
  fun J ↦ (h J).trans (iUnion₂_mono fun i _ ↦ hFG i)

/-- A KKM map restricts along any map of the index types, in particular to a subfamily. -/
theorem IsKKMMap.comp {κ : Type*} (h : IsKKMMap a F) (e : κ → ι) : IsKKMMap (a ∘ e) (F ∘ e) := by
  classical
  intro J
  have hJ := h (J.image e)
  rw [Finset.coe_image, image_image] at hJ
  refine hJ.trans (iUnion₂_subset fun i hi ↦ ?_)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
  exact subset_iUnion₂ (s := fun j (_ : j ∈ J) ↦ (F ∘ e) j) j hj

/-- A point `p` of the probability simplex gives a convex combination of the points `a i` with
`p i ≠ 0`. -/
private theorem sum_smul_mem_convexHull_image [Fintype ι] (a : ι → E) {p : ι → ℝ}
    (hp : p ∈ probabilitySimplex ι) :
    ∑ i, p i • a i ∈ convexHull ℝ (a '' ↑(Finset.univ.filter fun i ↦ p i ≠ 0)) := by
  have hσJ : ∑ i, p i • a i = ∑ i ∈ Finset.univ.filter fun i ↦ p i ≠ 0, p i • a i :=
    (Finset.sum_filter_of_ne fun i _ hi ↦ left_ne_zero_of_smul hi).symm
  have hpJ : ∑ i ∈ Finset.univ.filter fun i ↦ p i ≠ 0, p i = 1 :=
    (Finset.sum_filter_of_ne fun _ _ hi ↦ hi).trans hp.2
  rw [hσJ]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hp.1 i) hpJ fun i hi ↦
    subset_convexHull ℝ _ (mem_image_of_mem a hi)

end KKMMap

/-! ### The KKM lemma on the simplex -/

/-- For the vertices `Pi.single i 1` of the probability simplex, the KKM condition says that
every point `p` of the simplex lies in some `G i` with `0 < p i`. -/
theorem isKKMMap_single_iff [Fintype ι] [DecidableEq ι] {G : ι → Set (ι → ℝ)} :
    IsKKMMap (fun i ↦ Pi.single i (1 : ℝ)) G ↔
      ∀ p ∈ probabilitySimplex ι, ∃ i, 0 < p i ∧ p ∈ G i := by
  refine ⟨fun h p hp ↦ ?_, fun h J p hp ↦ ?_⟩
  · have hmem := sum_smul_mem_convexHull_image (fun i ↦ Pi.single i (1 : ℝ)) hp
    have hsum : ∑ i, p i • (Pi.single i 1 : ι → ℝ) = p := by
      ext j
      simp [Pi.single_apply]
    rw [hsum] at hmem
    obtain ⟨i, hiJ, hi⟩ := mem_iUnion₂.1 (h _ hmem)
    exact ⟨i, lt_of_le_of_ne (hp.1 i) (Finset.mem_filter.1 hiJ).2.symm, hi⟩
  · -- the convex hull of the vertices in `J` is the face of the simplex spanned by them
    have hface : Convex ℝ {q : ι → ℝ | ∀ i ∉ J, q i = 0} := by
      intro q hq r hr α β _ _ _ i hi
      simp [hq i hi, hr i hi]
    have hp' := convexHull_min (t := probabilitySimplex ι ∩ {q | ∀ i ∉ J, q i = 0})
      (by
        rintro _ ⟨i, hi, rfl⟩
        refine ⟨single_mem_probabilitySimplex i, fun j hj ↦ ?_⟩
        simp [show j ≠ i from fun h ↦ hj (h ▸ hi)])
      (convex_probabilitySimplex.inter hface) hp
    obtain ⟨i, hi, hiG⟩ := h p hp'.1
    have hiJ : i ∈ J := by
      by_contra hiJ
      exact hi.ne' (hp'.2 i hiJ)
    exact mem_iUnion₂.2 ⟨i, hiJ, hiG⟩

/-- The **KKM lemma on the probability simplex**: closed sets `G i` such that every point `p` of
the probability simplex lies in some `G i` with `0 < p i` have a common point in the simplex. The
hypothesis is the KKM condition for the vertices of the simplex (`isKKMMap_single_iff`). -/
theorem probabilitySimplex_inter_iInter_nonempty [Fintype ι] [Nonempty ι]
    {G : ι → Set (ι → ℝ)} (hG : ∀ i, IsClosed (G i))
    (h : ∀ p ∈ probabilitySimplex ι, ∃ i, 0 < p i ∧ p ∈ G i) :
    (probabilitySimplex ι ∩ ⋂ i, G i).Nonempty := by
  classical
  by_contra hcon
  have hcon' : ∀ p ∈ probabilitySimplex ι, ∃ k, p ∉ G k := fun p hp ↦ by
    by_contra! hk
    exact hcon ⟨p, hp, mem_iInter.2 hk⟩
  -- each `G i` contains the vertex `Pi.single i 1`
  have hne : ∀ i, (G i).Nonempty := fun i ↦ by
    obtain ⟨j, hj, hjG⟩ := h _ (single_mem_probabilitySimplex i)
    have hji : j = i := by
      by_contra hji
      simp [hji] at hj
    exact ⟨_, hji ▸ hjG⟩
  set d : ι → (ι → ℝ) → ℝ := fun i p ↦ infDist p (G i)
  set D : (ι → ℝ) → ℝ := fun p ↦ ∑ k, d k p
  have hD0 : ∀ p, 0 ≤ D p := fun p ↦ Finset.sum_nonneg fun k _ ↦ infDist_nonneg
  set T : (ι → ℝ) → ι → ℝ := fun p j ↦ (p j + d j p) / (1 + D p)
  have hTc : ContinuousOn T (probabilitySimplex ι) := by
    refine (continuous_pi fun j ↦ ?_).continuousOn
    exact ((continuous_apply j).add (continuous_infDist_pt _)).div
      (continuous_const.add (continuous_finsetSum _ fun k _ ↦ continuous_infDist_pt _))
      fun p ↦ (add_pos_of_pos_of_nonneg one_pos (hD0 p)).ne'
  have hTK : MapsTo T (probabilitySimplex ι) (probabilitySimplex ι) := fun p hp ↦ by
    have hpos : 0 < 1 + D p := add_pos_of_pos_of_nonneg one_pos (hD0 p)
    refine ⟨fun j ↦ div_nonneg (add_nonneg (hp.1 j) infDist_nonneg) hpos.le, ?_⟩
    simp only [T, ← Finset.sum_div, Finset.sum_add_distrib, hp.2]
    exact div_self hpos.ne'
  obtain ⟨p, hp, hfix⟩ := exists_isFixedPt_of_isCompact_of_convex_of_finiteDimensional
    isCompact_probabilitySimplex convex_probabilitySimplex probabilitySimplex_nonempty hTc hTK
  have hpos : 0 < 1 + D p := add_pos_of_pos_of_nonneg one_pos (hD0 p)
  -- `p j * D p = d j p` for all `j`
  have hpj : ∀ j, p j * D p = d j p := fun j ↦ by
    have := congrFun hfix.eq j
    simp only [T] at this
    rw [div_eq_iff hpos.ne'] at this
    linarith
  obtain ⟨i, hi, hiG⟩ := h p hp
  obtain ⟨k, hk⟩ := hcon' p hp
  have hDp : 0 < D p := lt_of_lt_of_le (((hG k).notMem_iff_infDist_pos (hne k)).1 hk)
    (Finset.single_le_sum (f := fun k ↦ d k p) (fun k _ ↦ infDist_nonneg) (Finset.mem_univ k))
  have := hpj i
  rw [show d i p = 0 from infDist_zero_of_mem hiG] at this
  exact (mul_pos hi hDp).ne' this

/-! ### The KKM lemma and Ky Fan's lemma -/

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {a : ι → E} {F : ι → Set E}

/-- The **Knaster–Kuratowski–Mazurkiewicz lemma** [KKM][KnasterKuratowskiMazurkiewicz1929]: for
finitely many points `a i` of a real topological vector space and a KKM map of closed sets `F i`
(the convex hull of `a '' J` is covered by the `F i` with `i ∈ J`, for every finite `J`), the
intersection `⋂ i, F i` meets the convex hull of the points. Compare
[Granas–Dugundji, Theorems (5.8.1) and (5.8.5)][GranasDugundji2003], with a weaker closedness
condition and without the convex hull in the conclusion. -/
theorem IsKKMMap.convexHull_inter_iInter_nonempty [Finite ι] [Nonempty ι] (h : IsKKMMap a F)
    (hF : ∀ i, IsClosed (F i)) : (convexHull ℝ (range a) ∩ ⋂ i, F i).Nonempty := by
  have := Fintype.ofFinite ι
  set σ : (ι → ℝ) → E := fun p ↦ ∑ i, p i • a i
  have hσc : Continuous σ := continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).smul continuous_const
  obtain ⟨p, hp, hpF⟩ := probabilitySimplex_inter_iInter_nonempty
    (G := fun i ↦ σ ⁻¹' F i) (fun i ↦ (hF i).preimage hσc) fun p hp ↦ by
      obtain ⟨i, hiJ, hi⟩ := mem_iUnion₂.1 (h _ (sum_smul_mem_convexHull_image a hp))
      exact ⟨i, lt_of_le_of_ne (hp.1 i) (Finset.mem_filter.1 hiJ).2.symm, hi⟩
  refine ⟨σ p, ?_, mem_iInter.2 fun i ↦ mem_iInter.1 hpF i⟩
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hp.1 i) hp.2 fun i _ ↦
    subset_convexHull ℝ _ (mem_range_self i)

/-- **Ky Fan's KKM lemma** [Fan][Fan1961], [Granas–Dugundji, Theorem (5.8.2)][GranasDugundji2003]:
for points `a i` of a real topological vector space and a KKM map of closed sets `F i`, indexed by
an arbitrary type, the intersection `⋂ i, F i` is nonempty if one of the `F i` is compact. The
space need not be Hausdorff. -/
theorem IsKKMMap.iInter_nonempty_of_isCompact (h : IsKKMMap a F) (hF : ∀ i, IsClosed (F i))
    {i₀ : ι} (hi₀ : IsCompact (F i₀)) : (⋂ i, F i).Nonempty := by
  classical
  refine (hi₀.inter_iInter_nonempty F hF fun u ↦ ?_).mono inter_subset_right
  -- the KKM lemma for the finite family indexed by `insert i₀ u`
  set J := insert i₀ u
  have : Nonempty J := ⟨⟨i₀, Finset.mem_insert_self i₀ u⟩⟩
  obtain ⟨x, -, hx⟩ :=
    (h.comp ((↑) : J → ι)).convexHull_inter_iInter_nonempty fun j ↦ hF j
  rw [mem_iInter] at hx
  refine ⟨x, hx ⟨i₀, Finset.mem_insert_self i₀ u⟩, mem_iInter₂.2 fun i hi ↦ ?_⟩
  exact hx ⟨i, Finset.mem_insert_of_mem hi⟩

end ConvexAnalysis
