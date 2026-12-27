/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.PolyhedralSet
public import ConvexAnalysis.Recession
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Closed images and sums of closed convex sets

The image of a closed convex set under a linear map, and the sum of two closed convex sets, need not
be closed: the projection of `{(x, y) | x > 0, x y ≥ 1}` to the first coordinate is `(0, ∞)`. This
file shows that they are closed if the directions of recession that the map sends to `0`, or that
cancel in the sum, are directions of lines in the set. Polyhedral sets are exempt from this
condition.

## Main definitions

* `ConvexAnalysis.Convex.homogenizationCone`: the cone of the pairs `(t, x)` with `t ≥ 0` and
  `x ∈ t C + rec C`.

## Main statements

Images:
* `ConvexAnalysis.IsPolyhedralSet.isClosed_image_inter`: **the image `A '' (P ∩ C)` of the
  intersection of a polyhedral and a closed convex set is closed** if every
  `d ∈ rec P ∩ rec C` with `A d = 0` satisfies `-d ∈ rec C`, and
  `ConvexAnalysis.IsPolyhedralSet.recessionCone_image_inter`: its recession cone is
  `A '' (rec P ∩ rec C)`. The other results on images, sums and convex hulls and the conditions for
  strong separation are derived from these two.
* `ConvexAnalysis.Convex.isClosed_image`, `ConvexAnalysis.Convex.recessionCone_image` and
  `ConvexAnalysis.Convex.closure_image`: the case of one set.

Sums and differences:
* `ConvexAnalysis.IsPolyhedralSet.isClosed_add`: a polyhedral and a closed convex set;
  `ConvexAnalysis.Convex.isClosed_add`: two closed convex sets;
  `ConvexAnalysis.isClosed_sum_of_recessionCone`: finitely many sets, some of them polyhedral. The
  recession cone of the sum is the sum of the recession cones
  (`ConvexAnalysis.recessionCone_sum`).

Strong separation:
* `ConvexAnalysis.zero_notMem_closure_sub_iff_exists_le_lt_le`: **two convex sets are strongly
  separated iff `0` is not in the closure of their difference**, in every locally convex space;
  `ConvexAnalysis.exists_le_lt_le_of_isClosed_sub`: disjoint sets with a closed difference;
* `ConvexAnalysis.IsPolyhedralSet.exists_le_lt_le_of_disjoint_of_isClosed` and
  `ConvexAnalysis.Convex.exists_le_lt_le_of_disjoint`: the conditions on the recession cones.

Convex hulls of finite unions:
* `ConvexAnalysis.closure_convexHull_iUnion_eq_iUnion` and
  `ConvexAnalysis.recessionCone_closure_convexHull_iUnion`: the closure and its recession cone,
  where polyhedral members are exempt from the condition;
* `ConvexAnalysis.isClosed_convexHull_iUnion_of_recessionCone_eq` and
  `ConvexAnalysis.recessionCone_convexHull_iUnion_of_recessionCone_eq`: if all sets have the same
  recession cone, the hull is closed and has this recession cone. For compact sets see
  `ConvexAnalysis.isCompact_convexHull_iUnion`.
* `ConvexAnalysis.Convex.isClosed_homogenizationCone` and
  `ConvexAnalysis.IsPolyhedralSet.homogenizationCone`: the cone over a closed convex set is closed,
  and over a polyhedral set polyhedral; both in every dimension.

## Implementation notes

**Proof.** If no common direction of recession other than `0` is sent to `0`, then the points of the
set with values in a bounded set form a bounded set, and compactness gives the claim. In general let
`K` be the lineality space of `C` and `q` the map to the quotient `E ⧸ K`. Then
`C` is the preimage of the closed convex set `D = q '' C`
(`ConvexAnalysis.Convex.preimage_mkQ_image_mkQ`), the image `Q` of `P` under `(A, q)` is polyhedral,
and `A '' (P ∩ C)` is the projection of `Q ∩ (F × D)`, for which the first case applies. The
polyhedral set `P` is not divided, only mapped; so nothing is needed about its lineality space.

**The empty set.** The recession cone of `∅` is the whole space here, while [R, Section 8][R]
defines it for nonempty sets only. The theorems on closedness hold for empty sets, those on
recession cones assume nonempty ones.

**Dimension.** The space `E` is finite-dimensional (`ProperSpace`), the target of a map is any
Hausdorff topological vector space. In infinite dimension the results fail even
for `C = E`, where every direction is a lineality direction: a continuous linear operator on `ℓ²`
can have a range that is not closed (an example is in `verify/NonVacuity.lean`). Images of
polyhedral sets are treated in `ConvexAnalysis.PolyhedralImage`.

**The condition is needed.** The examples in `verify/NonVacuity.lean` contain a closed convex set
in the plane whose sum with a line is not closed.

**Other libraries.** PaperLib (`google-deepmind/formal-papers`) has the case in which no
direction of recession other than `0` is sent to `0`. ReasBook
(<https://github.com/optpku/ReasBook>) proves [R, Theorems 9.1, 9.8 and 20.3][R] with their
corollaries on `Fin n → ℝ`. Nothing is adapted from them. Mathlib has no criterion of this kind
(searched 2026-12-27).

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Sections 8, 9, 11
  and 20.

## Tags

closed convex set, recession cone, lineality space, image under a linear map, Minkowski sum,
polyhedral set, strong separation, convex hull
-/

@[expose] public section

open Set Filter Topology Module Bornology
open scoped Pointwise

namespace ConvexAnalysis

/-! ### Images -/

section FirstCase
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Set E} {A : E →L[ℝ] F}

/-- If no direction of recession of `M` other than `0` lies in the kernel of `A`, then the points of
`M` with values in a bounded closed convex set form a compact set. -/
private theorem isCompact_inter_preimage (hM : Convex ℝ M) (hMc : IsClosed M)
    (h : ∀ d ∈ recessionCone M, A d = 0 → d = 0) {B : Set F} (hB : Convex ℝ B)
    (hBc : IsClosed B) (hBb : IsBounded B) : IsCompact (M ∩ A ⁻¹' B) := by
  rcases (M ∩ A ⁻¹' B).eq_empty_or_nonempty with he | hne
  · rw [he]
    exact isCompact_empty
  have hc := hB.linear_preimage (A : E →ₗ[ℝ] F)
  have hcl := hBc.preimage A.continuous
  refine Metric.isCompact_of_isClosed_isBounded (hMc.inter hcl)
    ((Convex.isBounded_iff_recessionCone_subset (hM.inter hc) (hMc.inter hcl) hne).2 ?_)
  rw [Convex.recessionCone_inter hM hMc hc hcl hne]
  rintro d ⟨hd, hd'⟩
  refine h d hd ?_
  obtain ⟨x, -, hx⟩ := hne
  have h1 : A d ∈ recessionCone B := by
    refine Convex.mem_recessionCone_of_forall_add_smul_mem hB hBc (x := A x) fun t ht ↦ ?_
    simpa using Convex.add_smul_mem_of_mem_recessionCone hc hd' hx ht
  exact recessionCone_subset_singleton_of_isBounded hBb ⟨_, hx⟩ h1

private theorem isClosed_image_aux (hM : Convex ℝ M) (hMc : IsClosed M)
    (h : ∀ d ∈ recessionCone M, A d = 0 → d = 0) : IsClosed (A '' M) := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  have hcomp : ∀ n : ℕ, IsCompact (M ∩ A ⁻¹' Metric.closedBall y (1 / (n + 1))) := fun n ↦
    isCompact_inter_preimage hM hMc h (convex_closedBall _ _) Metric.isClosed_closedBall
      Metric.isBounded_closedBall
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun n ↦ inter_subset_inter_right _ (preimage_mono (Metric.closedBall_subset_closedBall
      (one_div_le_one_div_of_le n.cast_add_one_pos (by push_cast; linarith))))) (fun n ↦ by
      obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := Metric.mem_closure_iff.1 hy _ (n.one_div_pos_of_nat (α := ℝ))
      exact ⟨x, hx, (dist_comm y _ ▸ hxy).le⟩) (hcomp 0) fun n ↦ (hcomp n).isClosed
  rw [mem_iInter] at hx
  refine ⟨x, (hx 0).1, dist_le_zero.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
    fun n ↦ (hx n).2)⟩

private theorem recessionCone_image_aux (hM : Convex ℝ M) (hMc : IsClosed M) (hne : M.Nonempty)
    (h : ∀ d ∈ recessionCone M, A d = 0 → d = 0) :
    recessionCone (A '' M) = A '' recessionCone M := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine Subset.antisymm (fun d hd ↦ ?_) ?_
  · -- the points `y` with `x₀ + n y ∈ M` and `A y = d`
    set T : ℕ → Set E := fun n ↦ {y | x₀ + (n + 1 : ℝ) • y ∈ M} ∩ A ⁻¹' {d}
    have hcl : ∀ n, IsClosed (T n) := fun n ↦
      (hMc.preimage (by fun_prop)).inter (isClosed_singleton.preimage A.continuous)
    have h0 : IsCompact (T 0) := by
      have e : {y | x₀ + ((0 : ℕ) + 1 : ℝ) • y ∈ M} = (x₀ + ·) ⁻¹' M := by ext; simp
      simp only [T, e]
      refine isCompact_inter_preimage (hM.translate_preimage_right x₀)
        (hMc.preimage (by fun_prop)) (fun z hz ↦ h z fun x hx ↦ ?_) (convex_singleton d)
        isClosed_singleton isBounded_singleton
      simpa [← add_assoc] using hz (x - x₀) (by simpa using hx)
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
      (fun n y ⟨hy, hyd⟩ ↦ ⟨by
        have hn : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
        have := hM.add_smul_mem hx₀ hy (t := (n + 1) / (n + 1 + 1))
          ⟨by positivity, (div_le_one hn).2 (by linarith)⟩
        rwa [smul_smul, Nat.cast_succ, div_mul_cancel₀ _ hn.ne'] at this, hyd⟩)
      (fun n ↦ by
        obtain ⟨x, hx, hxd⟩ := nsmul_mem_recessionCone hd (n + 1) _ (mem_image_of_mem A hx₀)
        have hn : ((n : ℝ) + 1) ≠ 0 := n.cast_add_one_ne_zero
        refine ⟨(n + 1 : ℝ)⁻¹ • (x - x₀), ?_, ?_⟩
        · simpa [smul_smul, hn] using hx
        · rw [mem_preimage, map_smul, map_sub, hxd, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ,
            smul_smul, Nat.cast_add_one, inv_mul_cancel₀ hn, one_smul, mem_singleton_iff]) h0 hcl
    rw [mem_iInter] at hy
    refine ⟨y, Convex.mem_recessionCone_of_forall_add_smul_mem hM hMc (x := x₀) fun t ht ↦ ?_,
      (hy 0).2⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hn' : (0 : ℝ) < n + 1 := n.cast_add_one_pos
    have := hM.add_smul_mem hx₀ (hy n).1 (t := t / (n + 1))
      ⟨by positivity, (div_le_one hn').2 (by linarith)⟩
    rwa [smul_smul, div_mul_cancel₀ _ hn'.ne'] at this
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨x + r, hr x hx, map_add A x r⟩

end FirstCase

section Main
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [AddCommGroup F] [Module ℝ F] {P C : Set E}

private theorem image_inter_aux (hP : IsPolyhedralSet P) (hC : Convex ℝ C) (hCc : IsClosed C)
    (A : E →ₗ[ℝ] F) (hne : (P ∩ C).Nonempty)
    (h : ∀ d ∈ recessionCone P, d ∈ recessionCone C → A d = 0 → -d ∈ recessionCone C) :
    ∃ (m : ℕ) (j : (Fin m → ℝ) →ₗ[ℝ] F) (S : Set (Fin m → ℝ)), Function.Injective j ∧
      IsClosed S ∧ A '' (P ∩ C) = j '' S ∧
      recessionCone (A '' (P ∩ C)) = A '' (recessionCone P ∩ recessionCone C) := by
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  -- `A` factors through coordinates on its range
  set e := (Module.finBasis ℝ (LinearMap.range A)).equivFun
  set j : (Fin (finrank ℝ (LinearMap.range A)) → ℝ) →ₗ[ℝ] F :=
    (LinearMap.range A).subtype ∘ₗ (e.symm : _ →ₗ[ℝ] _)
  have hj : Function.Injective j := (Submodule.injective_subtype _).comp e.symm.injective
  set A₀ : E →ₗ[ℝ] Fin (finrank ℝ (LinearMap.range A)) → ℝ := (e : _ →ₗ[ℝ] _) ∘ₗ A.rangeRestrict
  have hA : ∀ x, j (A₀ x) = A x := fun x ↦ by simp [j, A₀]
  -- divide by the lineality space `K` of `C`
  set K := Convex.linealitySpace hC
  have : IsClosed (K : Set E) := K.isClosed_of_finiteDimensional
  set D := K.mkQ '' C
  have hD : Convex ℝ D := hC.linear_image K.mkQ
  have hDc : IsClosed D := Convex.isClosed_image_mkQ hC hCc le_rfl
  have hCD : K.mkQ ⁻¹' D = C := Convex.preimage_mkQ_image_mkQ hC le_rfl
  have hrec : ∀ d, d ∈ recessionCone C ↔ K.mkQ d ∈ recessionCone D := fun d ↦
    (Convex.mkQ_mem_recessionCone_image_iff hC le_rfl).symm
  set Φ := A₀.prod K.mkQ
  have hΦP := hP.image Φ
  set M : Set ((Fin _ → ℝ) × (E ⧸ K)) := Φ '' P ∩ Prod.snd ⁻¹' D
  have hDs : Convex ℝ (Prod.snd ⁻¹' D :
      Set ((Fin (finrank ℝ (LinearMap.range A)) → ℝ) × (E ⧸ K))) :=
    hD.linear_preimage (LinearMap.snd ℝ _ _)
  have hDsc := hDc.preimage (continuous_snd (X := Fin (finrank ℝ (LinearMap.range A)) → ℝ))
  have hMcv : Convex ℝ M := hΦP.convex.inter hDs
  have hMcl : IsClosed M := hΦP.isClosed.inter hDsc
  have hPne : P.Nonempty := hne.mono inter_subset_left
  have hMim : ∀ (Q R : Set E) (S : Set (E ⧸ K)), (∀ x, x ∈ R ↔ K.mkQ x ∈ S) →
      Prod.fst '' (Φ '' Q ∩ Prod.snd ⁻¹' S) = A₀ '' (Q ∩ R) := by
    intro Q R S hS
    ext y
    constructor
    · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hx'⟩, rfl⟩
      exact ⟨x, ⟨hx, (hS x).2 hx'⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨Φ x, ⟨⟨x, hx, rfl⟩, (hS x).1 hx'⟩, rfl⟩
  have hM1 : Prod.fst '' M = A₀ '' (P ∩ C) := hMim P C D fun x ↦ by rw [← mem_preimage, hCD]
  have hMne : M.Nonempty := by
    rw [← image_nonempty (f := Prod.fst), hM1]
    exact hne.image _
  have hrecM : recessionCone M = Φ '' recessionCone P ∩ Prod.snd ⁻¹' recessionCone D := by
    rw [Convex.recessionCone_inter hΦP.convex hΦP.isClosed hDs hDsc hMne,
      hP.recessionCone_image hPne]
    congr 1
    exact recessionCone_preimage_of_surjective (q := LinearMap.snd ℝ (Fin _ → ℝ) (E ⧸ K))
      Prod.snd_surjective D
  have h0 : ∀ d ∈ recessionCone M,
      ContinuousLinearMap.fst ℝ (Fin (finrank ℝ (LinearMap.range A)) → ℝ) (E ⧸ K) d = 0 →
        d = 0 := by
    rw [hrecM]
    rintro _ ⟨⟨r, hr, rfl⟩, hr'⟩ (h0 : A₀ r = 0)
    have hrC : r ∈ recessionCone C := (hrec r).2 hr'
    have : r ∈ K := ⟨hrC, h r hr hrC (by rw [← hA, h0, map_zero])⟩
    exact Prod.ext h0 ((Submodule.Quotient.mk_eq_zero K).2 this)
  have hAj : ∀ S : Set E, A '' S = j '' (A₀ '' S) := fun S ↦ by
    rw [image_image]
    simp_rw [hA]
  refine ⟨_, j, A₀ '' (P ∩ C), hj, hM1 ▸ isClosed_image_aux hMcv hMcl h0, hAj _, ?_⟩
  have h2 := recessionCone_image_aux hMcv hMcl hMne h0
  rw [hrecM] at h2
  change recessionCone (Prod.fst '' M) = Prod.fst '' _ at h2
  rw [hM1, hMim _ (recessionCone C) _ hrec] at h2
  rw [hAj, recessionCone_image_of_injective hj (hne.image _), h2, ← hAj]

/-- **The image of `P ∩ C` under a linear map is closed**, more general than [R, Theorem 9.1][R],
for a polyhedral set `P` and a closed convex set `C` in a finite-dimensional space, if every common
direction of recession `d` with `A d = 0` is a lineality direction of `C`: `-d ∈ rec C`. Nothing is
asked of `-d ∈ rec P`; so the constraints that are linear inequalities cost nothing. With `P` the
whole space it is the theorem of the book, and with a map of the product it gives
[R, Theorem 20.3][R]. The sets may be empty or disjoint. -/
theorem IsPolyhedralSet.isClosed_image_inter [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] (hP : IsPolyhedralSet P) (hC : Convex ℝ C)
    (hCc : IsClosed C) (A : E →ₗ[ℝ] F)
    (h : ∀ d ∈ ConvexAnalysis.recessionCone P, d ∈ ConvexAnalysis.recessionCone C → A d = 0 →
      -d ∈ ConvexAnalysis.recessionCone C) :
    IsClosed (A '' (P ∩ C)) := by
  rcases (P ∩ C).eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨m, j, S, hj, hS, hAS, -⟩ := image_inter_aux hP hC hCc A hne h
  rw [hAS]
  exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hj)).isClosedMap _ hS

/-- **The recession cone of the image of `P ∩ C`** is the image of `rec P ∩ rec C`, more general
than [R, Theorem 9.1][R], under the condition of
`ConvexAnalysis.IsPolyhedralSet.isClosed_image_inter`. Here `P ∩ C` must be nonempty; the target is
a vector space without a topology. -/
theorem IsPolyhedralSet.recessionCone_image_inter (hP : IsPolyhedralSet P) (hC : Convex ℝ C)
    (hCc : IsClosed C) (A : E →ₗ[ℝ] F) (hne : (P ∩ C).Nonempty)
    (h : ∀ d ∈ ConvexAnalysis.recessionCone P, d ∈ ConvexAnalysis.recessionCone C → A d = 0 →
      -d ∈ ConvexAnalysis.recessionCone C) :
    ConvexAnalysis.recessionCone (A '' (P ∩ C)) =
      A '' (ConvexAnalysis.recessionCone P ∩ ConvexAnalysis.recessionCone C) :=
  (image_inter_aux hP hC hCc A hne h).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.2.2.2

/-- **The image of a closed convex set under a linear map is closed** [R, Theorem 9.1][R], if every
direction of recession `d` of `C` with `A d = 0` is a lineality direction, `-d ∈ rec C`. The space
`E` is finite-dimensional, the target is any Hausdorff topological vector space. The set may be
empty: then `rec C` is the whole space and the condition holds. -/
theorem Convex.isClosed_image [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] (hC : Convex ℝ C) (hCc : IsClosed C) (A : E →ₗ[ℝ] F)
    (h : ∀ d ∈ recessionCone C, A d = 0 → -d ∈ recessionCone C) : IsClosed (A '' C) := by
  simpa using isPolyhedralSet_univ.isClosed_image_inter hC hCc A fun d _ ↦ h d

/-- **The recession cone of an image is the image of the recession cone**, part of
[R, Theorem 9.1][R], for a nonempty closed convex set under the condition of
`ConvexAnalysis.Convex.isClosed_image`. For `C = ∅` the left side is the whole space and the right
side the range of `A`. -/
theorem Convex.recessionCone_image (hC : Convex ℝ C) (hCc : IsClosed C) (hne : C.Nonempty)
    (A : E →ₗ[ℝ] F) (h : ∀ d ∈ recessionCone C, A d = 0 → -d ∈ recessionCone C) :
    recessionCone (A '' C) = A '' recessionCone C := by
  simpa using isPolyhedralSet_univ.recessionCone_image_inter hC hCc A (by simpa) fun d _ ↦ h d

/-- **The closure of an image is the image of the closure**, part of [R, Theorem 9.1][R], if every
direction of recession of the closure in the kernel of `A` is a lineality direction of it. The
condition concerns the closure: `rec C` can be smaller than `rec (closure C)`. -/
theorem Convex.closure_image [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] (hC : Convex ℝ C) (A : E →ₗ[ℝ] F)
    (h : ∀ d ∈ recessionCone (closure C), A d = 0 → -d ∈ recessionCone (closure C)) :
    closure (A '' C) = A '' closure C := by
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  exact (closure_minimal (image_mono subset_closure)
    (Convex.isClosed_image hC.closure isClosed_closure A h)).antisymm
      (image_closure_subset_closure_image A.continuous_of_finiteDimensional)

end Main

/-! ### Sums and differences -/

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {P C D : Set E}

omit [ProperSpace E] in
private theorem add_eq_image (P C : Set E) :
    P + C = (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) '' (P ×ˢ univ ∩ univ ×ˢ C) := by
  rw [prod_inter_prod, inter_univ, univ_inter]
  exact (image_prod (· + ·)).symm

omit [NormedSpace ℝ E] [ProperSpace E] in
private theorem rec_prod_univ (hP : P.Nonempty) :
    recessionCone (P ×ˢ (univ : Set E)) = recessionCone P ×ˢ univ := by
  rw [recessionCone_prod hP univ_nonempty, recessionCone_univ]

omit [NormedSpace ℝ E] [ProperSpace E] in
private theorem rec_univ_prod (hC : C.Nonempty) :
    recessionCone ((univ : Set E) ×ˢ C) = univ ×ˢ recessionCone C := by
  rw [recessionCone_prod univ_nonempty hC, recessionCone_univ]

omit [ProperSpace E] in
private theorem add_condition (hP : P.Nonempty) (hC : C.Nonempty)
    (h : ∀ d ∈ recessionCone P, -d ∈ recessionCone C → d ∈ recessionCone C) :
    ∀ d ∈ recessionCone (P ×ˢ (univ : Set E)), d ∈ recessionCone ((univ : Set E) ×ˢ C) →
      (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) d = 0 →
        -d ∈ recessionCone ((univ : Set E) ×ˢ C) := by
  rw [rec_prod_univ hP, rec_univ_prod hC]
  rintro ⟨d, e⟩ ⟨hd, -⟩ ⟨-, he⟩ (h0 : d + e = 0)
  obtain rfl := eq_neg_of_add_eq_zero_right h0
  exact ⟨mem_univ _, by simpa using h d hd he⟩

/-- **The sum of a polyhedral and a closed convex set is closed** [R, Theorem 20.3][R], if `d ∈ rec
P` and `-d ∈ rec C` imply `d ∈ rec C`: opposite directions of recession are lineality directions of
`C`. Nothing is asked of `-d ∈ rec P`; compare `ConvexAnalysis.Convex.isClosed_add` for two closed
convex sets. The sets may be empty. -/
theorem IsPolyhedralSet.isClosed_add (hP : IsPolyhedralSet P) (hC : Convex ℝ C)
    (hCc : IsClosed C)
    (h : ∀ d ∈ ConvexAnalysis.recessionCone P, -d ∈ ConvexAnalysis.recessionCone C →
      d ∈ ConvexAnalysis.recessionCone C) : IsClosed (P + C) := by
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · simp
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  rw [add_eq_image]
  exact (hP.prod isPolyhedralSet_univ).isClosed_image_inter (convex_univ.prod hC)
    (isClosed_univ.prod hCc) _ (add_condition hPne hCne h)

/-- The recession cone of the sum of a nonempty polyhedral and a nonempty closed convex set is the
sum of the recession cones, under the condition of
`ConvexAnalysis.IsPolyhedralSet.isClosed_add`. -/
theorem IsPolyhedralSet.recessionCone_add_of_isClosed (hP : IsPolyhedralSet P)
    (hC : Convex ℝ C) (hCc : IsClosed C) (hPne : P.Nonempty) (hCne : C.Nonempty)
    (h : ∀ d ∈ ConvexAnalysis.recessionCone P, -d ∈ ConvexAnalysis.recessionCone C →
      d ∈ ConvexAnalysis.recessionCone C) :
    ConvexAnalysis.recessionCone (P + C) =
      ConvexAnalysis.recessionCone P + ConvexAnalysis.recessionCone C := by
  rw [add_eq_image, add_eq_image, ← rec_prod_univ hPne, ← rec_univ_prod hCne]
  refine (hP.prod isPolyhedralSet_univ).recessionCone_image_inter (convex_univ.prod hC)
    (isClosed_univ.prod hCc) _ ?_ (add_condition hPne hCne h)
  rw [prod_inter_prod, inter_univ, univ_inter]
  exact hPne.prod hCne

/-- The difference of a polyhedral and a closed convex set is closed, variant of
[R, Theorem 20.3][R], if the common directions of recession are lineality directions of `C`. -/
theorem IsPolyhedralSet.isClosed_sub (hP : IsPolyhedralSet P) (hC : Convex ℝ C)
    (hCc : IsClosed C)
    (h : ∀ d ∈ ConvexAnalysis.recessionCone P, d ∈ ConvexAnalysis.recessionCone C →
      -d ∈ ConvexAnalysis.recessionCone C) : IsClosed (P - C) := by
  rw [sub_eq_add_neg]
  exact hP.isClosed_add hC.neg hCc.neg (by simpa using h)

section Family

variable {ι : Type*} [Fintype ι] {C : ι → Set E} {J : Set ι}

private theorem family_aux (hC : ∀ i ∈ J, IsPolyhedralSet (C i))
    (hC' : ∀ i ∉ J, Convex ℝ (C i) ∧ IsClosed (C i)) (hne : ∀ i, (C i).Nonempty)
    (h : ∀ z : ι → E, (∀ i, z i ∈ recessionCone (C i)) → ∑ i, z i = 0 →
      ∀ i ∉ J, -z i ∈ recessionCone (C i)) :
    IsClosed (∑ i, C i) ∧ recessionCone (∑ i, C i) = ∑ i, recessionCone (C i) := by
  classical
  -- the polyhedral conditions and the other ones, on `ι → E`
  set P : Set (ι → E) := univ.pi fun i ↦ if i ∈ J then C i else univ
  set Q : Set (ι → E) := univ.pi fun i ↦ if i ∈ J then univ else C i
  set A : (ι → E) →ₗ[ℝ] E := ∑ i, LinearMap.proj i
  have hA : ∀ z, A z = ∑ i, z i := fun z ↦ by simp [A, LinearMap.sum_apply]
  have hPQ : ∀ D : ι → Set E, (univ.pi fun i ↦ if i ∈ J then D i else univ) ∩
      (univ.pi fun i ↦ if i ∈ J then univ else D i) = univ.pi D := fun D ↦ by
    rw [← pi_inter_distrib]
    congr 1
    funext i
    split_ifs <;> simp
  have hAim : ∀ D : ι → Set E, A '' univ.pi D = ∑ i, D i := fun D ↦ by
    rw [← image_fintype_sum_pi]
    exact image_congr fun z _ ↦ hA z
  have hP : IsPolyhedralSet P := .univ_pi fun i ↦ by
    split_ifs with hi
    · exact hC i hi
    · exact isPolyhedralSet_univ
  have hQ : Convex ℝ Q := convex_pi fun i _ ↦ by
    split_ifs with hi
    · exact convex_univ
    · exact (hC' i hi).1
  have hQc : IsClosed Q := isClosed_set_pi fun i _ ↦ by
    split_ifs with hi
    · exact isClosed_univ
    · exact (hC' i hi).2
  have hrP : recessionCone P = univ.pi fun i ↦ if i ∈ J then recessionCone (C i) else univ := by
    rw [recessionCone_univ_pi fun i ↦ by split_ifs <;> simp [hne]]
    congr 1
    funext i
    split_ifs <;> simp
  have hrQ : recessionCone Q = univ.pi fun i ↦ if i ∈ J then univ else recessionCone (C i) := by
    rw [recessionCone_univ_pi fun i ↦ by split_ifs <;> simp [hne]]
    congr 1
    funext i
    split_ifs <;> simp
  have hcond : ∀ d ∈ recessionCone P, d ∈ recessionCone Q → A d = 0 → -d ∈ recessionCone Q := by
    intro d hdP hdQ h0
    have hd : d ∈ univ.pi fun i ↦ recessionCone (C i) := by
      rw [← hPQ, ← hrP, ← hrQ]
      exact ⟨hdP, hdQ⟩
    rw [hrQ]
    intro i _
    dsimp only
    split_ifs with hi
    · exact mem_univ _
    · exact h d (fun i ↦ hd i (mem_univ i)) (by rw [← hA, h0]) i hi
  rw [← hAim, ← hAim, ← hPQ C, ← hPQ fun i ↦ recessionCone (C i), ← hrP, ← hrQ]
  exact ⟨hP.isClosed_image_inter hQ hQc A hcond, hP.recessionCone_image_inter hQ hQc A
    (by rw [hPQ]; exact univ_pi_nonempty_iff.2 hne) hcond⟩

/-- **The sum of finitely many closed convex sets is closed**, more general than
[R, Corollary 9.1.1][R]: the sets `C i` with `i ∈ J` are polyhedral, and the condition is that
directions of recession `z i ∈ rec (C i)` with sum `0` are lineality directions of `C i` for the
other indices `i ∉ J`. With `J = ∅` it is the result of the book, with `J` everything no condition
is left. The sets may be empty. -/
theorem isClosed_sum_of_recessionCone (hC : ∀ i ∈ J, IsPolyhedralSet (C i))
    (hC' : ∀ i ∉ J, Convex ℝ (C i) ∧ IsClosed (C i))
    (h : ∀ z : ι → E, (∀ i, z i ∈ recessionCone (C i)) → ∑ i, z i = 0 →
      ∀ i ∉ J, -z i ∈ recessionCone (C i)) : IsClosed (∑ i, C i) := by
  by_cases hne : ∀ i, (C i).Nonempty
  · exact (family_aux hC hC' hne h).1
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    convert isClosed_empty
    rw [← image_fintype_sum_pi, univ_pi_eq_empty hi, image_empty]

/-- The recession cone of a finite sum of nonempty closed convex sets is the sum of the recession
cones, more general than [R, Corollary 9.1.1][R] in the same way as
`ConvexAnalysis.isClosed_sum_of_recessionCone`. -/
theorem recessionCone_sum (hC : ∀ i ∈ J, IsPolyhedralSet (C i))
    (hC' : ∀ i ∉ J, Convex ℝ (C i) ∧ IsClosed (C i)) (hne : ∀ i, (C i).Nonempty)
    (h : ∀ z : ι → E, (∀ i, z i ∈ recessionCone (C i)) → ∑ i, z i = 0 →
      ∀ i ∉ J, -z i ∈ recessionCone (C i)) :
    recessionCone (∑ i, C i) = ∑ i, recessionCone (C i) :=
  (family_aux hC hC' hne h).2

/-- The closure of a finite sum of convex sets is the sum of the closures, part of
[R, Corollary 9.1.1][R], if directions of recession of the closures with sum `0` are lineality
directions of the closures. -/
theorem closure_sum_of_recessionCone (hC : ∀ i, Convex ℝ (C i))
    (h : ∀ z : ι → E, (∀ i, z i ∈ recessionCone (closure (C i))) → ∑ i, z i = 0 →
      ∀ i, -z i ∈ recessionCone (closure (C i))) :
    closure (∑ i, C i) = ∑ i, closure (C i) := by
  refine (closure_minimal (Set.finsetSum_subset_finsetSum _ _ _ fun i _ ↦ subset_closure)
    (isClosed_sum_of_recessionCone (J := ∅) (by simp)
      (fun i _ ↦ ⟨(hC i).closure, isClosed_closure⟩) fun z hz h0 i _ ↦ h z hz h0 i)).antisymm ?_
  rw [← image_fintype_sum_pi, ← image_fintype_sum_pi, ← closure_pi_set]
  exact image_closure_subset_closure_image (by fun_prop)

end Family

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- The condition for two sets, as the condition for the family `cond b C D` over `Bool`. -/
private theorem bool_condition (h : ∀ d ∈ recessionCone C, -d ∈ recessionCone D →
      -d ∈ recessionCone C ∧ d ∈ recessionCone D) :
    ∀ z : Bool → E, (∀ b, z b ∈ recessionCone (cond b C D)) → ∑ b, z b = 0 →
      ∀ b ∉ (∅ : Set Bool), -z b ∈ recessionCone (cond b C D) := by
  intro z hz h0 b _
  rw [Fintype.sum_bool] at h0
  have h1 : z false = -z true := eq_neg_of_add_eq_zero_right h0
  have h2 := h (z true) (hz true) (h1 ▸ hz false)
  cases b
  · simpa [h1] using h2.2
  · exact h2.1

/-- **The sum of two closed convex sets is closed**, more general than [R, Corollary 9.1.2][R], if
opposite directions of recession, `d ∈ rec C` and `-d ∈ rec D`, are lineality directions of both
sets. The book asks that there are none except `0`. This is [R, Corollary 9.1.1][R] for two
sets. -/
theorem Convex.isClosed_add (hC : Convex ℝ C) (hCc : IsClosed C) (hD : Convex ℝ D)
    (hDc : IsClosed D) (h : ∀ d ∈ recessionCone C, -d ∈ recessionCone D →
      -d ∈ recessionCone C ∧ d ∈ recessionCone D) : IsClosed (C + D) := by
  rw [show C + D = ∑ b : Bool, cond b C D by simp]
  exact isClosed_sum_of_recessionCone (by simp) (by simp [*]) (bool_condition h)

/-- The difference of two closed convex sets is closed, variant of [R, Corollary 9.1.1][R], if the
common directions of recession are lineality directions of both sets. -/
theorem Convex.isClosed_sub (hC : Convex ℝ C) (hCc : IsClosed C) (hD : Convex ℝ D)
    (hDc : IsClosed D) (h : ∀ d ∈ recessionCone C, d ∈ recessionCone D →
      -d ∈ recessionCone C ∧ -d ∈ recessionCone D) : IsClosed (C - D) := by
  rw [sub_eq_add_neg]
  exact Convex.isClosed_add hC hCc hD.neg hDc.neg (by simpa using h)

/-- The recession cone of the sum of two nonempty closed convex sets is the sum of the recession
cones, more general than [R, Corollary 9.1.2][R], under the condition of
`ConvexAnalysis.Convex.isClosed_add`. -/
theorem Convex.recessionCone_add (hC : Convex ℝ C) (hCc : IsClosed C) (hD : Convex ℝ D)
    (hDc : IsClosed D) (hCne : C.Nonempty) (hDne : D.Nonempty)
    (h : ∀ d ∈ recessionCone C, -d ∈ recessionCone D →
      -d ∈ recessionCone C ∧ d ∈ recessionCone D) :
    recessionCone (C + D) = recessionCone C + recessionCone D := by
  simpa using recessionCone_sum (C := fun b : Bool ↦ cond b C D) (by simp) (by simp [*])
    (by simp [*]) (bool_condition h)

end Sum

/-! ### Strong separation -/

section Separation

/-- **Two convex sets are strongly separated by a continuous linear functional iff `0` is not in the
closure of their difference**, more general than [R, Theorem 11.4][R]: here in every locally convex
space, and the sets may be empty. In a normed space `0 ∉ closure (C - D)` means that the distance of
the sets is positive. -/
theorem zero_notMem_closure_sub_iff_exists_le_lt_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    (0 : E) ∉ closure (C - D) ↔
      ∃ (w : E →L[ℝ] ℝ) (γ δ : ℝ), γ < δ ∧ (∀ x ∈ C, w x ≤ γ) ∧ ∀ x ∈ D, δ ≤ w x := by
  constructor
  · intro h
    rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨0, -1, 0, by norm_num, by simp, by simp⟩
    rcases D.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · exact ⟨0, 0, 1, by norm_num, by simp, by simp⟩
    obtain ⟨w, u, h1, h2⟩ := geometric_hahn_banach_closed_point (hC.sub hD).closure
      isClosed_closure h
    rw [map_zero] at h2
    have h3 : ∀ x ∈ C, ∀ y ∈ D, w x < u + w y := fun x hx y hy ↦ by
      have := h1 _ (subset_closure (sub_mem_sub hx hy))
      rw [map_sub] at this
      linarith
    have hne : (w '' C).Nonempty := ⟨_, mem_image_of_mem w hx₀⟩
    have hle : ∀ y ∈ D, sSup (w '' C) ≤ u + w y := fun y hy ↦
      csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact (h3 x hx y hy).le)
    refine ⟨w, sSup (w '' C), sSup (w '' C) - u, by linarith, fun x hx ↦
      le_csSup ⟨u + w y₀, ?_⟩ (mem_image_of_mem w hx), fun y hy ↦ by linarith [hle y hy]⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (h3 x hx y₀ hy₀).le
  · rintro ⟨w, γ, δ, hγδ, h1, h2⟩ h0
    have h : closure (C - D) ⊆ {x | w x ≤ γ - δ} :=
      closure_minimal (by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        simpa using sub_le_sub (h1 x hx) (h2 y hy)) (isClosed_le w.continuous continuous_const)
    have : w 0 ≤ γ - δ := h h0
    rw [map_zero] at this
    linarith

/-- **Strong separation**: two disjoint convex sets with a closed difference are strongly separated
by a continuous linear functional; the case of
`ConvexAnalysis.zero_notMem_closure_sub_iff_exists_le_lt_le` that the conditions on the recession
cones lead to. The sets may be empty. -/
theorem exists_le_lt_le_of_isClosed_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (hcl : IsClosed (C - D))
    (h : Disjoint C D) :
    ∃ (w : E →L[ℝ] ℝ) (γ δ : ℝ), γ < δ ∧ (∀ x ∈ C, w x ≤ γ) ∧ ∀ x ∈ D, δ ≤ w x := by
  refine (zero_notMem_closure_sub_iff_exists_le_lt_le hC hD).1 ?_
  rw [hcl.closure_eq]
  exact fun ⟨x, hx, y, hy, hxy⟩ ↦ h.le_bot ⟨hx, sub_eq_zero.1 hxy ▸ hy⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {P C D : Set E}

/-- **Strong separation of a polyhedral and a closed convex set** [R, Corollary 20.3.1][R]: if they
are disjoint and every common direction of recession is a lineality direction of `C`, a linear
functional separates them strongly. For two polyhedral sets no condition and no finite dimension are
needed (`ConvexAnalysis.IsPolyhedralSet.exists_le_lt_le_of_disjoint`). -/
theorem IsPolyhedralSet.exists_le_lt_le_of_disjoint_of_isClosed (hP : IsPolyhedralSet P)
    (hC : Convex ℝ C) (hCc : IsClosed C) (hd : Disjoint P C)
    (h : ∀ d ∈ ConvexAnalysis.recessionCone P, d ∈ ConvexAnalysis.recessionCone C →
      -d ∈ ConvexAnalysis.recessionCone C) :
    ∃ (w : E →L[ℝ] ℝ) (γ δ : ℝ), γ < δ ∧ (∀ x ∈ P, w x ≤ γ) ∧ ∀ x ∈ C, δ ≤ w x :=
  exists_le_lt_le_of_isClosed_sub hP.convex hC (hP.isClosed_sub hC hCc h) hd

/-- **Strong separation of two closed convex sets**, more general than [R, Corollary 11.4.1][R]: if
they are disjoint and every common direction of recession is a lineality direction of both, a linear
functional separates them strongly. -/
theorem Convex.exists_le_lt_le_of_disjoint (hC : Convex ℝ C) (hCc : IsClosed C)
    (hD : Convex ℝ D) (hDc : IsClosed D) (hd : Disjoint C D)
    (h : ∀ d ∈ recessionCone C, d ∈ recessionCone D →
      -d ∈ recessionCone C ∧ -d ∈ recessionCone D) :
    ∃ (w : E →L[ℝ] ℝ) (γ δ : ℝ), γ < δ ∧ (∀ x ∈ C, w x ≤ γ) ∧ ∀ x ∈ D, δ ≤ w x :=
  exists_le_lt_le_of_isClosed_sub hC hD (Convex.isClosed_sub hC hCc hD hDc h) hd

end Separation

/-! ### Convex hulls of unions -/

section Homogenization

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}

/-- The cone of the pairs `(t, x)` with `t ≥ 0` and `x ∈ t C + rec C`, for a nonempty convex set
`C`, in the sense of [R, Theorem 8.2][R]. For `t > 0` this is `x ∈ t C`, for `t = 0` it is
`x ∈ rec C`; so the cone generated by `{1} × C` is completed by the directions of recession. For
closed `C` the cone is closed (`ConvexAnalysis.Convex.isClosed_homogenizationCone`). In the book it
is then the closure of the cone generated by `{1} × C`; that this cone is dense is not stated here.
-/
noncomputable def Convex.homogenizationCone (hC : Convex ℝ C) (hne : C.Nonempty) :
    PointedCone ℝ (ℝ × E) where
  carrier := {p | 0 ≤ p.1 ∧ p.2 ∈ p.1 • C + recessionCone C}
  add_mem' := by
    rintro ⟨t, _⟩ ⟨s, _⟩ ⟨ht : 0 ≤ t, x, hx, r, hr, rfl⟩ ⟨hs : 0 ≤ s, y, hy, q, hq, rfl⟩
    refine ⟨add_nonneg ht hs, x + y, ?_, r + q, add_mem_recessionCone hr hq, add_add_add_comm ..⟩
    change x + y ∈ (t + s) • C
    rw [hC.add_smul ht hs]
    exact add_mem_add hx hy
  zero_mem' := ⟨le_rfl, 0, by simp [zero_smul_set hne], 0, zero_mem_recessionCone C, add_zero 0⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ ⟨t, x⟩ ⟨ht : 0 ≤ t, z, hz, r, hr, hx : z + r = x⟩
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨mul_nonneg hc ht, (c * t) • y, smul_mem_smul_set hy, c • r,
      Convex.smul_mem_recessionCone hC hr hc, by
        rw [← hx]
        change (c * t) • y + c • r = c • (t • y + r)
        rw [smul_add, mul_smul]⟩

/-- `(t, x)` lies in the cone over `C` iff `t ≥ 0` and `x ∈ t C + rec C`. -/
theorem Convex.mem_homogenizationCone (hC : Convex ℝ C) (hne : C.Nonempty) {p : ℝ × E} :
    p ∈ Convex.homogenizationCone hC hne ↔ 0 ≤ p.1 ∧ p.2 ∈ p.1 • C + recessionCone C :=
  Iff.rfl

/-- The cone over a nonempty closed convex set is closed, part of [R, Theorem 8.2][R], in every
dimension. -/
theorem Convex.isClosed_homogenizationCone [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (hC : Convex ℝ C) (hCc : IsClosed C) (hne : C.Nonempty) :
    IsClosed (Convex.homogenizationCone hC hne : Set (ℝ × E)) := by
  obtain ⟨c, hc⟩ := id hne
  -- `(t, x)` is in the cone iff `(c + s x) / (1 + s t) ∈ C` for all `s ≥ 0`
  have h : (Convex.homogenizationCone hC hne : Set (ℝ × E)) = {p | 0 ≤ p.1} ∩
      ⋂ s : Ici (0 : ℝ), {p | (1 + s.1 * max p.1 0)⁻¹ • (c + s.1 • p.2) ∈ C} := by
    ext ⟨t, x⟩
    simp only [SetLike.mem_coe, Convex.mem_homogenizationCone, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, Subtype.forall, mem_Ici]
    refine and_congr_right fun ht ↦ ?_
    rw [max_eq_left ht]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, r, hr, rfl⟩ s hs
      have hs' : (0 : ℝ) < 1 + s * t := by positivity
      have h1 := Convex.add_smul_mem_of_mem_recessionCone hC hr
        (hC hc hy (inv_nonneg.2 hs'.le) (by positivity : 0 ≤ (1 + s * t)⁻¹ * (s * t))
          (by field_simp)) (t := (1 + s * t)⁻¹ * s) (by positivity)
      convert h1 using 1
      module
    · intro h
      rcases ht.eq_or_lt with rfl | ht
      · refine ⟨0, by simp [zero_smul_set hne], x, ?_, zero_add x⟩
        exact Convex.mem_recessionCone_of_forall_add_smul_mem hC hCc (x := c) fun s hs ↦ by
          simpa using h s hs
      · refine ⟨x, ?_, 0, zero_mem_recessionCone C, add_zero x⟩
        rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
        have h1 : Tendsto (fun s : ℝ ↦ (s⁻¹ + t)⁻¹ • (s⁻¹ • c + x)) atTop
            (𝓝 (((0 : ℝ) + t)⁻¹ • ((0 : ℝ) • c + x))) :=
          ((tendsto_inv_atTop_zero.add_const t).inv₀ (by simpa using ht.ne')).smul
            ((tendsto_inv_atTop_zero.smul_const c).add_const x)
        rw [zero_smul, zero_add, zero_add] at h1
        refine hCc.mem_of_tendsto h1 ?_
        filter_upwards [eventually_gt_atTop 0] with s hs
        have h2 : (s⁻¹ + t)⁻¹ • (s⁻¹ • c + x) = (1 + s * t)⁻¹ • (c + s • x) := by
          have h3 : (s⁻¹ + t)⁻¹ = (1 + s * t)⁻¹ * s := by field_simp
          rw [h3, mul_smul, smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
        rw [h2]
        exact h s hs.le
  rw [h]
  refine (isClosed_le continuous_const continuous_fst).inter (isClosed_iInter fun s ↦
    hCc.preimage (Continuous.smul (Continuous.inv₀ (by fun_prop) fun p ↦ ?_) (by fun_prop)))
  have : 0 ≤ s.1 * max p.1 0 := mul_nonneg s.2 (le_max_right _ _)
  positivity

/-- The cone over a nonempty polyhedral set is polyhedral, in every dimension: for
`C = {x | ∀ j, c j x ≤ d j}` it consists of the `(t, x)` with `t ≥ 0` and `c j x ≤ d j t` for all
`j`. -/
theorem IsPolyhedralSet.homogenizationCone [TopologicalSpace E] (hC : IsPolyhedralSet C)
    (hne : C.Nonempty) :
    IsPolyhedralSet (Convex.homogenizationCone hC.convex hne : Set (ℝ × E)) := by
  have hcv := hC.convex
  change IsPolyhedralSet (Convex.homogenizationCone hcv hne : Set (ℝ × E))
  obtain ⟨n, c, d, rfl⟩ := hC
  convert (isPolyhedralSet_setOf_le (-ContinuousLinearMap.fst ℝ ℝ E) 0).inter
    (isPolyhedralSet_setOf_forall_le
      (fun j ↦ c j ∘L .snd ℝ ℝ E - d j • ContinuousLinearMap.fst ℝ ℝ E) 0) using 1
  ext ⟨t, x⟩
  have hr := recessionCone_setOf_forall_le (fun j ↦ (c j : E →ₗ[ℝ] ℝ)) d hne
  simp only [ContinuousLinearMap.coe_coe] at hr
  suffices h : 0 ≤ t ∧ x ∈ t • {x | ∀ j, c j x ≤ d j} + {v | ∀ j, c j v ≤ 0} ↔
      0 ≤ t ∧ ∀ j, c j x ≤ d j * t by
    simpa [Convex.mem_homogenizationCone, hr] using h
  refine and_congr_right fun ht ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, r, hr, rfl⟩ j
    have h1 := mul_le_mul_of_nonneg_left (hy j) ht
    have h2 : c j r ≤ 0 := hr j
    simp only [map_add, map_smul, smul_eq_mul]
    linarith
  · rcases ht.eq_or_lt with rfl | ht
    · exact ⟨0, by simp [zero_smul_set hne], x, fun j ↦ by simpa using h j, zero_add x⟩
    · refine ⟨x, (mem_smul_set_iff_inv_smul_mem₀ ht.ne' _ _).2 fun j ↦ ?_, 0, by simp, add_zero x⟩
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ ht, mul_comm t]
      exact h j

end Homogenization

section ConvexHull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {ι : Type*}
  [Fintype ι] {C : ι → Set E} {J : Set ι}

/-- For nonempty closed convex sets as in `closure_convexHull_iUnion_eq_iUnion`, the sum of the
cones over the sets is closed, with the direction of recession `(0, d)` for `d ∈ Σ rec C i`. -/
private theorem isClosed_sum_homogenizationCone (hJ : ∀ i ∈ J, IsPolyhedralSet (C i))
    (hC : ∀ i, Convex ℝ (C i)) (hCc : ∀ i, IsClosed (C i)) (hne : ∀ i, (C i).Nonempty)
    (h : ∀ z : ι → E, (∀ i, z i ∈ recessionCone (C i)) → ∑ i, z i = 0 →
      ∀ i ∉ J, -z i ∈ recessionCone (C i)) :
    IsClosed (∑ i, (Convex.homogenizationCone (hC i) (hne i) : Set (ℝ × E))) := by
  refine isClosed_sum_of_recessionCone (fun i hi ↦ (hJ i hi).homogenizationCone (hne i)) (fun i _ ↦
    ⟨PointedCone.convex _, Convex.isClosed_homogenizationCone (hC i) (hCc i) (hne i)⟩) ?_
  simp only [recessionCone_pointedCone, SetLike.mem_coe]
  intro z hz h0 i hi
  have h1 : ∀ i, (z i).1 = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hz i).1).1
      (by simpa [Prod.fst_sum] using congrArg Prod.fst h0)
    exact fun i ↦ this i (Finset.mem_univ i)
  have h2 : ∀ i, (z i).2 ∈ recessionCone (C i) := fun i ↦ by
    simpa [h1, zero_smul_set (hne i)] using (hz i).2
  refine ⟨by simp [h1], ?_⟩
  simpa [h1, zero_smul_set (hne i)] using
    h (fun i ↦ (z i).2) h2 (by simpa [Prod.snd_sum] using congrArg Prod.snd h0) i hi

omit [ProperSpace E] [Fintype ι] in
private theorem convex_and_isClosed (hC : ∀ i ∈ J, IsPolyhedralSet (C i))
    (hC' : ∀ i ∉ J, Convex ℝ (C i) ∧ IsClosed (C i)) (i : ι) : Convex ℝ (C i) ∧ IsClosed (C i) := by
  by_cases hi : i ∈ J
  · exact ⟨(hC i hi).convex, (hC i hi).isClosed⟩
  · exact hC' i hi

omit [ProperSpace E] in
private theorem one_mem_sum_iff (hC : ∀ i, Convex ℝ (C i)) (hne : ∀ i, (C i).Nonempty) (x : E) :
    ((1 : ℝ), x) ∈ ∑ i, (Convex.homogenizationCone (hC i) (hne i) : Set (ℝ × E)) ↔
      x ∈ ⋃ (t : ι → ℝ) (_ : (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1),
        ∑ i, (t i • C i + recessionCone (C i)) := by
  simp only [mem_iUnion, exists_prop, mem_fintype_sum]
  constructor
  · rintro ⟨g, hg, hgx⟩
    exact ⟨fun i ↦ (g i).1, ⟨fun i ↦ (hg i).1, by simpa [Prod.fst_sum] using congrArg Prod.fst hgx⟩,
      fun i ↦ (g i).2, fun i ↦ (hg i).2, by simpa [Prod.snd_sum] using congrArg Prod.snd hgx⟩
  · rintro ⟨t, ht, g, hg, rfl⟩
    exact ⟨fun i ↦ (t i, g i), fun i ↦ ⟨ht.1 i, hg i⟩, Prod.ext (by simp [Prod.fst_sum, ht.2])
      (by simp [Prod.snd_sum])⟩

omit [ProperSpace E] [Fintype ι] in
private theorem recessionCone_subset_closure (hne : ∀ i, (C i).Nonempty)
    (hC : ∀ i, Convex ℝ (C i)) (i : ι) :
    recessionCone (C i) ⊆ recessionCone (closure (convexHull ℝ (⋃ i, C i))) := by
  obtain ⟨x, hx⟩ := hne i
  exact fun d hd ↦ Convex.mem_recessionCone_of_forall_add_smul_mem (convex_convexHull ℝ _).closure
    isClosed_closure (x := x) fun t ht ↦ subset_closure (subset_convexHull ℝ _
      (mem_iUnion_of_mem i (Convex.add_smul_mem_of_mem_recessionCone (hC i) hd hx ht)))

omit [NormedSpace ℝ E] [ProperSpace E] [Fintype ι] in
private theorem sum_mem_recessionCone {D : Set E} {s : Finset ι} {r : ι → E}
    (hr : ∀ i ∈ s, r i ∈ recessionCone D) : ∑ i ∈ s, r i ∈ recessionCone D :=
  Finset.sum_induction _ (· ∈ recessionCone D) (fun _ _ ↦ add_mem_recessionCone)
    (zero_mem_recessionCone D) hr

/-- **The closed convex hull of a finite union**, more general than [R, Theorem 9.8][R]: let the
`C i` be nonempty closed convex sets, polyhedral for `i ∈ J`, such that directions of recession
`z i` of `C i` with sum `0` are lineality directions of `C i` for `i ∉ J`. Then the closure of the
convex hull of the union consists of the sums `∑ i, (t i • C i + rec (C i))` with convex weights
`t`. For `t i > 0` the term is `t i • C i`, for `t i = 0` it is `rec (C i)`. With `J = ∅` it is the
result of the book. -/
theorem closure_convexHull_iUnion_eq_iUnion (hC : ∀ i ∈ J, IsPolyhedralSet (C i))
    (hC' : ∀ i ∉ J, Convex ℝ (C i) ∧ IsClosed (C i)) (hne : ∀ i, (C i).Nonempty)
    (h : ∀ z : ι → E, (∀ i, z i ∈ recessionCone (C i)) → ∑ i, z i = 0 →
      ∀ i ∉ J, -z i ∈ recessionCone (C i)) :
    closure (convexHull ℝ (⋃ i, C i)) =
      ⋃ (t : ι → ℝ) (_ : (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1),
        ∑ i, (t i • C i + recessionCone (C i)) := by
  classical
  have hcc := convex_and_isClosed hC hC'
  have hcl := isClosed_sum_homogenizationCone hC (fun i ↦ (hcc i).1) (fun i ↦ (hcc i).2) hne h
  replace hC := fun i ↦ (hcc i).1
  refine Subset.antisymm ?_ ?_
  · have e : (⋃ (t : ι → ℝ) (_ : (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1),
        ∑ i, (t i • C i + recessionCone (C i))) =
        (fun x : E ↦ ((1 : ℝ), x)) ⁻¹'
          ∑ i, (Convex.homogenizationCone (hC i) (hne i) : Set (ℝ × E)) :=
      ext fun x ↦ (one_mem_sum_iff hC hne x).symm
    have hcv : Convex ℝ (∑ i, (Convex.homogenizationCone (hC i) (hne i) : Set (ℝ × E))) :=
      convex_sum _ fun i _ ↦ PointedCone.convex _
    rw [e]
    refine closure_minimal (convexHull_min (iUnion_subset fun i x hx ↦ ?_) ?_)
      (hcl.preimage (by fun_prop))
    · refine Set.mem_fintype_sum _ _ |>.2 ⟨Pi.single i (1, x), fun j ↦ ?_, by simp⟩
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same]
        exact ⟨zero_le_one, x, by simpa using hx, 0, zero_mem_recessionCone _, add_zero x⟩
      · rw [Pi.single_eq_of_ne hj]
        exact zero_mem _
    · intro x hx y hy a b ha hb hab
      simpa [hab] using hcv hx hy ha hb hab
  · simp only [iUnion_subset_iff]
    rintro t ht x hx
    obtain ⟨g, hg, rfl⟩ := (mem_fintype_sum _ _).1 hx
    choose y hy r hr hyr using hg
    choose c hc hcy using hy
    simp_rw [← hyr, ← hcy, Finset.sum_add_distrib]
    exact sum_mem_recessionCone (fun i _ ↦ recessionCone_subset_closure hne hC i (hr i)) _
      (subset_closure ((convex_convexHull ℝ _).sum_mem (fun i _ ↦ ht.1 i) ht.2 fun i _ ↦
        subset_convexHull ℝ _ (mem_iUnion_of_mem i (hc i))))

/-- The recession cone of the closed convex hull of a finite union is the sum of the recession
cones, more general than [R, Theorem 9.8][R] in the same way as
`ConvexAnalysis.closure_convexHull_iUnion_eq_iUnion`. -/
theorem recessionCone_closure_convexHull_iUnion [Nonempty ι] (hC : ∀ i ∈ J, IsPolyhedralSet (C i))
    (hC' : ∀ i ∉ J, Convex ℝ (C i) ∧ IsClosed (C i)) (hne : ∀ i, (C i).Nonempty)
    (h : ∀ z : ι → E, (∀ i, z i ∈ recessionCone (C i)) → ∑ i, z i = 0 →
      ∀ i ∉ J, -z i ∈ recessionCone (C i)) :
    recessionCone (closure (convexHull ℝ (⋃ i, C i))) = ∑ i, recessionCone (C i) := by
  classical
  have hcc := convex_and_isClosed hC hC'
  have hcl := isClosed_sum_homogenizationCone hC (fun i ↦ (hcc i).1) (fun i ↦ (hcc i).2) hne h
  have h5 := closure_convexHull_iUnion_eq_iUnion hC hC' hne h
  replace hC := fun i ↦ (hcc i).1
  refine Subset.antisymm (fun d hd ↦ ?_) fun d hd ↦ ?_
  · obtain ⟨x, hx⟩ := hne (Classical.arbitrary ι)
    have hx' := subset_closure (subset_convexHull ℝ _ (mem_iUnion_of_mem _ hx))
    have h1 : ∀ n : ℕ, ((n + 1 : ℝ)⁻¹, (n + 1 : ℝ)⁻¹ • x + d) ∈
        ∑ i, (Convex.homogenizationCone (hC i) (hne i) : Set (ℝ × E)) := fun n ↦ by
      have h2 := nsmul_mem_recessionCone hd (n + 1) x hx'
      rw [h5, ← one_mem_sum_iff hC hne,
        mem_fintype_sum] at h2
      obtain ⟨g, hg, hgx⟩ := h2
      have hn : ((n : ℝ) + 1) ≠ 0 := n.cast_add_one_ne_zero
      refine (mem_fintype_sum _ _).2 ⟨fun i ↦ (n + 1 : ℝ)⁻¹ • g i, fun i ↦
        PointedCone.smul_mem _ (by positivity) (hg i), ?_⟩
      rw [← Finset.smul_sum, hgx]
      ext <;> simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn]
    have h2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹, (n + 1 : ℝ)⁻¹ • x + d)) atTop
        (𝓝 ((0 : ℝ), (0 : ℝ) • x + d)) := by
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simp only [one_div] at h3
      exact h3.prodMk_nhds ((h3.smul_const x).add_const d)
    have h3 := hcl.mem_of_tendsto h2 (.of_forall h1)
    rw [zero_smul, zero_add, mem_fintype_sum] at h3
    obtain ⟨g, hg, hgd⟩ := h3
    have h4 : ∀ i, (g i).1 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hg i).1).1
        (by simpa [Prod.fst_sum] using congrArg Prod.fst hgd)
      exact fun i ↦ this i (Finset.mem_univ i)
    refine (mem_fintype_sum _ _).2 ⟨fun i ↦ (g i).2, fun i ↦ ?_, by
      simpa [Prod.snd_sum] using congrArg Prod.snd hgd⟩
    simpa [h4, zero_smul_set (hne i)] using (hg i).2
  · obtain ⟨r, hr, rfl⟩ := (mem_fintype_sum _ _).1 hd
    exact sum_mem_recessionCone fun i _ ↦ recessionCone_subset_closure hne hC i (hr i)

omit [NormedSpace ℝ E] [ProperSpace E] in
private theorem neg_mem_of_sum_eq_zero {K : Set E} (hK : ∀ i, recessionCone (C i) = K) (z : ι → E)
    (hz : ∀ i, z i ∈ recessionCone (C i)) (h0 : ∑ i, z i = 0) :
    ∀ i ∉ (∅ : Set ι), -z i ∈ recessionCone (C i) := fun i _ ↦ by
  classical
  have h1 : -z i = ∑ k ∈ Finset.univ.erase i, z k := by
    rw [neg_eq_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ i), h0]
  rw [h1]
  exact sum_mem_recessionCone fun k _ ↦ hK i ▸ hK k ▸ hz k

private theorem isClosed_convexHull_aux {K : Set E} (hC : ∀ i, Convex ℝ (C i))
    (hCc : ∀ i, IsClosed (C i)) (hne : ∀ i, (C i).Nonempty)
    (hK : ∀ i, recessionCone (C i) = K) : IsClosed (convexHull ℝ (⋃ i, C i)) := by
  classical
  refine isClosed_of_closure_subset ?_
  rw [closure_convexHull_iUnion_eq_iUnion (by simp) (fun i _ ↦ ⟨hC i, hCc i⟩) hne
    (neg_mem_of_sum_eq_zero hK)]
  simp only [iUnion_subset_iff]
  rintro t ht x hx
  obtain ⟨g, hg, rfl⟩ := (mem_fintype_sum _ _).1 hx
  choose y hy r hr hyr using hg
  choose c hc hcy using hy
  -- the directions of recession are absorbed by one set with a positive weight
  obtain ⟨j, hj⟩ : ∃ j, 0 < t j := by
    by_contra! h
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ h i
    linarith [ht.2]
  have hr' : (t j)⁻¹ • ∑ i, r i ∈ recessionCone (C j) :=
    Convex.smul_mem_recessionCone (hC j)
      (sum_mem_recessionCone fun i _ ↦ hK j ▸ hK i ▸ hr i) (inv_nonneg.2 hj.le)
  have e : ∑ i, g i = ∑ i, t i • (c i + if i = j then (t j)⁻¹ • ∑ i, r i else 0) := by
    simp_rw [← hyr, ← hcy, smul_add, Finset.sum_add_distrib]
    simp [hj.ne']
  rw [e]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ ht.1 i) ht.2 fun i _ ↦
    subset_convexHull ℝ _ (mem_iUnion_of_mem i ?_)
  split_ifs with hi
  · subst hi
    exact hr' _ (hc i)
  · simpa using hc i

private theorem iUnion_eq_iUnion_nonempty {α ι : Type*} (C : ι → Set α) :
    ⋃ i, C i = ⋃ i : {i // (C i).Nonempty}, C i := by
  ext x
  simp only [mem_iUnion, Subtype.exists, exists_prop]
  exact exists_congr fun i ↦ ⟨fun h ↦ ⟨⟨x, h⟩, h⟩, fun h ↦ h.2⟩

/-- **The convex hull of a finite union of closed convex sets with the same recession cone is
closed**, part of [R, Corollary 9.8.1][R]. Empty sets are allowed. The recession cone is in
`ConvexAnalysis.recessionCone_convexHull_iUnion_of_recessionCone_eq`. For compact convex sets the
hull is compact, in every topological vector space
(`ConvexAnalysis.isCompact_convexHull_iUnion`). -/
theorem isClosed_convexHull_iUnion_of_recessionCone_eq {ι : Type*} [Finite ι] {C : ι → Set E}
    {K : Set E} (hC : ∀ i, Convex ℝ (C i)) (hCc : ∀ i, IsClosed (C i))
    (hK : ∀ i, (C i).Nonempty → recessionCone (C i) = K) :
    IsClosed (convexHull ℝ (⋃ i, C i)) := by
  have := Fintype.ofFinite {i // (C i).Nonempty}
  rw [iUnion_eq_iUnion_nonempty]
  exact isClosed_convexHull_aux (fun i ↦ hC i) (fun i ↦ hCc i) (fun i ↦ i.2) fun i ↦ hK i i.2

/-- **The convex hull of a finite union of closed convex sets with the same recession cone `K` has
the recession cone `K`**, part of [R, Corollary 9.8.1][R]. Empty sets are allowed, but not all sets
may be empty. -/
theorem recessionCone_convexHull_iUnion_of_recessionCone_eq {ι : Type*} [Finite ι] {C : ι → Set E}
    {K : Set E} (hC : ∀ i, Convex ℝ (C i)) (hCc : ∀ i, IsClosed (C i))
    (hK : ∀ i, (C i).Nonempty → recessionCone (C i) = K) (hne : ∃ i, (C i).Nonempty) :
    recessionCone (convexHull ℝ (⋃ i, C i)) = K := by
  classical
  have := Fintype.ofFinite {i // (C i).Nonempty}
  obtain ⟨j, hj⟩ := hne
  have : Nonempty {i // (C i).Nonempty} := ⟨⟨j, hj⟩⟩
  have hK' : ∀ i : {i // (C i).Nonempty}, recessionCone (C i) = K := fun i ↦ hK i i.2
  rw [← (isClosed_convexHull_iUnion_of_recessionCone_eq hC hCc hK).closure_eq,
    iUnion_eq_iUnion_nonempty, recessionCone_closure_convexHull_iUnion
      (C := fun i : {i // (C i).Nonempty} ↦ C i) (J := ∅) (by simp)
      (fun i _ ↦ ⟨hC i, hCc i⟩) (fun i ↦ i.2) (neg_mem_of_sum_eq_zero hK')]
  refine Subset.antisymm (fun d hd ↦ ?_) fun d hd ↦ ?_
  · obtain ⟨r, hr, rfl⟩ := (mem_fintype_sum _ _).1 hd
    rw [← hK j hj]
    exact sum_mem_recessionCone fun i _ ↦ (hK j hj).symm ▸ hK' i ▸ hr i
  · refine (mem_fintype_sum _ _).2 ⟨Pi.single ⟨j, hj⟩ d, fun i ↦ ?_, by simp⟩
    rcases eq_or_ne i ⟨j, hj⟩ with rfl | hi
    · rw [Pi.single_eq_same]
      exact (hK j hj).symm ▸ hd
    · rw [Pi.single_eq_of_ne hi]
      exact zero_mem_recessionCone _

end ConvexHull

end ConvexAnalysis
