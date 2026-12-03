/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.KKM
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Ky Fan's minimax inequality and the Fan–Browder fixed point theorem

Two applications of the topological KKM principle in a real topological vector space: Ky Fan's
minimax inequality and the Fan–Browder fixed point theorem for set-valued maps with convex values
and open fibers. Both rest on a form of the KKM lemma inside a compact convex set.

## Main statements

* `ConvexAnalysis.IsKKMMap.inter_iInter_nonempty_of_isCompact`: a KKM map of closed sets whose
  points `a i` lie in a nonempty compact convex set `X` has a common point in `X`. Neither the
  sets nor the space need to be compact or Hausdorff.
* `ConvexAnalysis.exists_forall_le_of_lowerSemicontinuousOn_of_quasiconcaveOn`: **Ky Fan's minimax
  inequality** ([Granas–Dugundji, Theorems (7.1.5) and (7.1.7)][GranasDugundji2003]). For a
  nonempty compact convex set `C` and `φ : E → E → ℝ`, lower semicontinuous on `C` in the second
  and quasiconcave on `C` in the first variable, with `φ x x ≤ c` on `C`, there is `y ∈ C` with
  `φ x y ≤ c` for all `x ∈ C`. If `x ↦ φ x x` is bounded above on `C`, then
  `c = sup_{x ∈ C} φ x x` gives `min_y sup_x φ x y ≤ sup_x φ x x`.
  `ConvexAnalysis.exists_forall_le_of_isClosed_of_convex` is the same at a level `c`, with closed
  sets `{y ∈ C | φ x y ≤ c}` and convex sets `{x ∈ C | c < φ x y}` as hypotheses.
* `ConvexAnalysis.exists_mem_self_of_isOpen_fiber`: the **Fan–Browder fixed point theorem**
  ([Granas–Dugundji, Theorem (7.1.2)][GranasDugundji2003]). A set-valued map `T` on a nonempty
  compact convex set `C` with `T x ∩ C` convex and nonempty and fibers `{x ∈ C | y ∈ T x}` open in
  `C` has a fixed point `x ∈ T x`.
* `ConvexAnalysis.exists_forall_norm_sub_le_of_isCompact`: **Ky Fan's best approximation
  theorem** (the argument of [Granas–Dugundji, Theorem (7.1.9)][GranasDugundji2003]): for `G`
  continuous on a nonempty compact convex set `C` of a real normed space, some `y ∈ C` is a nearest
  point of `C` to `G y`.
* `ConvexAnalysis.exists_isFixedPt_of_isCompact_of_exists_add_smul_mem`: Fan's fixed point
  theorem for maps pointing into `C` ([Granas–Dugundji, Theorem (7.1.9)][GranasDugundji2003],
  Theorem (5.8.4) in Hilbert spaces): if `G` is continuous on a nonempty compact convex set `C` of a
  real normed space and, whenever `G x ≠ x`, some `x + t (G x - x)`, `t > 0`, lies in `C`, then `G`
  has a fixed point. Self-maps satisfy the condition (Schauder's theorem).

## Implementation notes

Granas and Dugundji derive the Fan–Browder theorem from the topological KKM principle and Ky Fan's
inequality from the Fan–Browder theorem. Here both come directly from
`ConvexAnalysis.IsKKMMap.inter_iInter_nonempty_of_isCompact`: the finite KKM lemma
(`ConvexAnalysis.IsKKMMap.convexHull_inter_iInter_nonempty`) gives the finite intersection
property, and the compactness of `X` (not of one of the sets, as in Ky Fan's KKM lemma
`ConvexAnalysis.IsKKMMap.iInter_nonempty_of_isCompact`) the common point. The sets used are
closed in `E`: lower semicontinuity on `C` and openness of fibers in `C` give sets closed or open
relative to `C`, which are written as `C ∩ v` with `v` closed or open in `E`
(Mathlib's `lowerSemicontinuousOn_iff_preimage_Iic`). So no Hausdorff condition is needed, and the
statements hold in every real topological vector space; Granas and Dugundji's linear topological
spaces are Hausdorff.

Quasiconcavity is Mathlib's `QuasiconcaveOn` (convex upper level sets `{x ∈ C | r ≤ f x}`).
Granas and Dugundji define it by convex strict upper level sets `{x ∈ C | r < f x}`; the proof
uses only these, which Mathlib's `QuasiconcaveOn.convex_gt` provides (for real functions the two
definitions are equivalent).

Mathlib has Sion's minimax theorem (`Mathlib.Topology.Sion`), but no KKM lemma, no Ky Fan
inequality and no Fan–Browder theorem; no open pull request covers them (searched 2026-12-03 for
Ky Fan, minimax inequality, Fan Browder, KKM, variational inequality).

## References

* [K. Fan, *A minimax inequality and applications*][Fan1972], in: Inequalities III, Academic
  Press, 1972, 103–113.
* [F. E. Browder, *The fixed point theory of multi-valued mappings in topological vector
  spaces*][Browder1968], Math. Ann. 177 (1968), 283–301.
* [A. Granas, J. Dugundji, *Fixed Point Theory*][GranasDugundji2003], Springer, 2003,
  Section 7.1.

## Tags

Ky Fan minimax inequality, Fan–Browder fixed point theorem, KKM lemma, quasiconcave, lower
semicontinuous, set-valued map
-/

@[expose] public section

open Set Function Metric

namespace ConvexAnalysis

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- The **KKM lemma in a compact convex set**: a KKM map of closed sets `F i` for points `a i` of a
nonempty compact convex set `X` has a common point in `X`. Compare Ky Fan's lemma
(`ConvexAnalysis.IsKKMMap.iInter_nonempty_of_isCompact`), where one of the sets is compact. -/
theorem IsKKMMap.inter_iInter_nonempty_of_isCompact {a : ι → E} {F : ι → Set E} {X : Set E}
    (h : IsKKMMap a F) (hF : ∀ i, IsClosed (F i)) (hX : IsCompact X) (hXc : Convex ℝ X)
    (hne : X.Nonempty) (ha : ∀ i, a i ∈ X) : (X ∩ ⋂ i, F i).Nonempty := by
  classical
  refine hX.inter_iInter_nonempty F hF fun u ↦ ?_
  rcases u.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simpa using hne
  have : Nonempty u := ⟨⟨i₀, hi₀⟩⟩
  obtain ⟨x, hxc, hx⟩ :=
    (h.comp ((↑) : u → ι)).convexHull_inter_iInter_nonempty fun j ↦ hF j
  refine ⟨x, convexHull_min (range_subset_iff.2 fun j ↦ ha _) hXc hxc,
    mem_iInter₂.2 fun i hi ↦ ?_⟩
  exact mem_iInter.1 hx ⟨i, hi⟩

/-- **Ky Fan's minimax inequality** at a level `c`, with the two properties the proof uses: the
sets `{y ∈ C | φ x y ≤ c}` are closed in `C` (written `C ∩ v` with `v` closed) and the sets
`{x ∈ C | c < φ x y}` are convex. If `φ x x ≤ c` for all `x ∈ C`, then some `y ∈ C` has
`φ x y ≤ c` for all `x ∈ C`. The proof is the KKM argument of
[Granas–Dugundji, Theorem (7.1.5)][GranasDugundji2003]. -/
theorem exists_forall_le_of_isClosed_of_convex {C : Set E} (hC : IsCompact C) (hCc : Convex ℝ C)
    (hne : C.Nonempty) {φ : E → E → ℝ} {c : ℝ}
    (hcl : ∀ x ∈ C, ∃ v, IsClosed v ∧ C ∩ {y | φ x y ≤ c} = C ∩ v)
    (hcv : ∀ y ∈ C, Convex ℝ {x ∈ C | c < φ x y}) (hdiag : ∀ x ∈ C, φ x x ≤ c) :
    ∃ y ∈ C, ∀ x ∈ C, φ x y ≤ c := by
  have hv : ∀ x : C, ∃ v, IsClosed v ∧ C ∩ {y | φ x y ≤ c} = C ∩ v := fun x ↦ hcl x x.2
  choose v hvc hv using hv
  have hKKM : IsKKMMap (fun x : C ↦ (x : E)) v := by
    intro J y hy
    have hyC : y ∈ C := convexHull_min (by rintro _ ⟨x, -, rfl⟩; exact x.2) hCc hy
    by_contra hyJ
    -- the points of `J` lie in the convex set `{x ∈ C | c < φ x y}`, and so does `y`
    have hsub : (fun x : C ↦ (x : E)) '' J ⊆ {x ∈ C | c < φ x y} := by
      rintro _ ⟨x, hxJ, rfl⟩
      refine ⟨x.2, lt_of_not_ge fun hle ↦ hyJ (mem_iUnion₂.2 ⟨x, hxJ, ?_⟩)⟩
      have : y ∈ C ∩ {y | φ x y ≤ c} := ⟨hyC, hle⟩
      rw [hv] at this
      exact this.2
    exact (hdiag y hyC).not_gt (convexHull_min hsub (hcv y hyC) hy).2
  obtain ⟨y, hyC, hy⟩ :=
    hKKM.inter_iInter_nonempty_of_isCompact hvc hC hCc hne fun x ↦ x.2
  refine ⟨y, hyC, fun x hx ↦ ?_⟩
  have : y ∈ C ∩ v ⟨x, hx⟩ := ⟨hyC, mem_iInter.1 hy _⟩
  rw [← hv] at this
  exact this.2

/-- **Ky Fan's minimax inequality** [Fan][Fan1972],
[Granas–Dugundji, Theorems (7.1.5) and (7.1.7)][GranasDugundji2003]. Let `C` be a nonempty compact
convex set in a real topological vector space and `φ : E → E → ℝ` lower semicontinuous on `C` in the
second variable and quasiconcave on `C` in the first. If `φ x x ≤ c` for all `x ∈ C`, then some
`y ∈ C` has `φ x y ≤ c` for all `x ∈ C`. If `x ↦ φ x x` is bounded above on `C`, then
`c = sup_{x ∈ C} φ x x` gives Fan's inequality `min_{y ∈ C} sup_{x ∈ C} φ x y ≤ sup_{x ∈ C} φ x x`.
The space need not be Hausdorff. -/
theorem exists_forall_le_of_lowerSemicontinuousOn_of_quasiconcaveOn {C : Set E}
    (hC : IsCompact C) (hCc : Convex ℝ C) (hne : C.Nonempty) {φ : E → E → ℝ} {c : ℝ}
    (hlsc : ∀ x ∈ C, LowerSemicontinuousOn (φ x) C)
    (hqc : ∀ y ∈ C, QuasiconcaveOn ℝ C fun x ↦ φ x y) (hdiag : ∀ x ∈ C, φ x x ≤ c) :
    ∃ y ∈ C, ∀ x ∈ C, φ x y ≤ c :=
  exists_forall_le_of_isClosed_of_convex hC hCc hne
    (fun x hx ↦ lowerSemicontinuousOn_iff_preimage_Iic.1 (hlsc x hx) c)
    (fun y hy ↦ (hqc y hy).convex_gt c) hdiag

/-- The **Fan–Browder fixed point theorem** [Browder][Browder1968],
[Granas–Dugundji, Theorem (7.1.2)][GranasDugundji2003]. Let `C` be a nonempty compact convex set in
a real topological vector space and `T : E → Set E` a set-valued map such that `T x ∩ C` is convex
and nonempty for `x ∈ C`, whose fibers `{x ∈ C | y ∈ T x}` are open in `C` for `y ∈ C` (written
`C ∩ {x | y ∈ T x} = C ∩ U` with `U` open). Then `x ∈ T x` for some `x ∈ C`. Granas and Dugundji
assume `T x ⊆ C`; the space need not be Hausdorff. -/
theorem exists_mem_self_of_isOpen_fiber {C : Set E} (hC : IsCompact C) (hCc : Convex ℝ C)
    (hne : C.Nonempty) {T : E → Set E} (hT : ∀ x ∈ C, (T x ∩ C).Nonempty)
    (hTc : ∀ x ∈ C, Convex ℝ (T x ∩ C))
    (hTo : ∀ y ∈ C, ∃ U, IsOpen U ∧ C ∩ {x | y ∈ T x} = C ∩ U) : ∃ x ∈ C, x ∈ T x := by
  by_contra! hfix
  choose U hUo hU using hTo
  -- the complements of the fibers would form a KKM map
  have hKKM : IsKKMMap (fun y : C ↦ (y : E)) fun y ↦ (U y y.2)ᶜ := by
    intro J z hz
    have hzC : z ∈ C := convexHull_min (by rintro _ ⟨y, -, rfl⟩; exact y.2) hCc hz
    by_contra hzJ
    have hsub : (fun y : C ↦ (y : E)) '' J ⊆ T z ∩ C := by
      rintro _ ⟨y, hyJ, rfl⟩
      have : z ∈ C ∩ U y y.2 :=
        ⟨hzC, not_not.1 fun h ↦ hzJ (mem_iUnion₂.2 ⟨y, hyJ, h⟩)⟩
      rw [← hU] at this
      exact ⟨this.2, y.2⟩
    exact hfix z hzC (convexHull_min hsub (hTc z hzC) hz).1
  obtain ⟨z, hzC, hz⟩ := hKKM.inter_iInter_nonempty_of_isCompact
    (fun y ↦ (hUo y y.2).isClosed_compl) hC hCc hne fun y ↦ y.2
  obtain ⟨y, hyT, hyC⟩ := hT z hzC
  have : z ∈ C ∩ {x | y ∈ T x} := ⟨hzC, hyT⟩
  rw [hU y hyC] at this
  exact mem_iInter.1 hz ⟨y, hyC⟩ this.2

/-! ### Best approximation and fixed points in normed spaces -/

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Ky Fan's best approximation theorem**, the argument in the proof of
[Granas–Dugundji, Theorem (7.1.9)][GranasDugundji2003]: for `G` continuous on a nonempty compact
convex set `C` of a real normed space, some `y ∈ C` satisfies `‖y - G y‖ ≤ ‖x - G y‖` for all
`x ∈ C`, that is, `y` is a nearest point of `C` to `G y`. Ky Fan's inequality for
`φ x y = ‖y - G y‖ - ‖x - G y‖`. -/
theorem exists_forall_norm_sub_le_of_isCompact {C : Set V} (hC : IsCompact C) (hCc : Convex ℝ C)
    (hne : C.Nonempty) {G : V → V} (hG : ContinuousOn G C) :
    ∃ y ∈ C, ∀ x ∈ C, ‖y - G y‖ ≤ ‖x - G y‖ := by
  have hcl : ∀ x ∈ C, ∃ v, IsClosed v ∧
      C ∩ {y | ‖y - G y‖ - ‖x - G y‖ ≤ 0} = C ∩ v := fun x _ ↦ by
    have hc : ContinuousOn (fun y ↦ ‖y - G y‖ - ‖x - G y‖) C :=
      (continuousOn_id.sub hG).norm.sub (continuousOn_const.sub hG).norm
    exact lowerSemicontinuousOn_iff_preimage_Iic.1 hc.lowerSemicontinuousOn 0
  have hcv : ∀ y ∈ C, Convex ℝ {x ∈ C | (0 : ℝ) < ‖y - G y‖ - ‖x - G y‖} := fun y _ ↦ by
    have : {x ∈ C | (0 : ℝ) < ‖y - G y‖ - ‖x - G y‖} = C ∩ ball (G y) ‖y - G y‖ := by
      ext x
      simp [dist_eq_norm, sub_pos]
    rw [this]
    exact hCc.inter (convex_ball _ _)
  obtain ⟨y, hy, h⟩ := exists_forall_le_of_isClosed_of_convex hC hCc hne
    (φ := fun x y ↦ ‖y - G y‖ - ‖x - G y‖) hcl hcv (fun x _ ↦ by simp)
  exact ⟨y, hy, fun x hx ↦ sub_nonpos.1 (h x hx)⟩

/-- **Fan's fixed point theorem for maps pointing into `C`**
([Granas–Dugundji, Theorem (7.1.9)][GranasDugundji2003]; Theorem (5.8.4) there in Hilbert
spaces). Let `G` be continuous on a nonempty compact convex set `C` of a real normed space, and
for every `x ∈ C` with `G x ≠ x` let some point `x + t (G x - x)`, `t > 0`, lie in `C` (Granas and
Dugundji: the segment `[x, G x]` contains a point of `C` other than `x`; by convexity this is the
same). Then `G` has a fixed point in `C`. Self-maps of `C` satisfy the condition with `t = 1`. -/
theorem exists_isFixedPt_of_isCompact_of_exists_add_smul_mem {C : Set V} (hC : IsCompact C)
    (hCc : Convex ℝ C) (hne : C.Nonempty) {G : V → V} (hG : ContinuousOn G C)
    (hin : ∀ x ∈ C, G x ≠ x → ∃ t > (0 : ℝ), x + t • (G x - x) ∈ C) :
    ∃ x ∈ C, IsFixedPt G x := by
  obtain ⟨y, hy, h⟩ := exists_forall_norm_sub_le_of_isCompact hC hCc hne hG
  refine ⟨y, hy, ?_⟩
  by_contra hfix
  obtain ⟨t, ht, htC⟩ := hin y hy hfix
  set s := min t 1
  have hs : 0 < s := lt_min ht one_pos
  -- `y + s (G y - y)` lies on the segment from `y` to `y + t (G y - y)`
  have hsC : y + s • (G y - y) ∈ C := by
    have := hCc.add_smul_sub_mem hy htC (t := s / t)
      ⟨div_nonneg hs.le ht.le, div_le_one_of_le₀ (min_le_left _ _) ht.le⟩
    rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne'] at this
  have h1 := h _ hsC
  have e : y + s • (G y - y) - G y = (1 - s) • (y - G y) := by module
  rw [e, norm_smul, Real.norm_of_nonneg (by linarith [min_le_right t 1] : 0 ≤ 1 - s)] at h1
  have hn : ‖y - G y‖ ≤ 0 := by
    by_contra! hc
    nlinarith [mul_pos hs hc]
  exact hfix (sub_eq_zero.1 (norm_le_zero_iff.1 hn)).symm

end Normed

end ConvexAnalysis
