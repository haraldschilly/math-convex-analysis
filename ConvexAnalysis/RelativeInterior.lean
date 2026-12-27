/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Relative interiors of convex sets in finite dimension

The relative interior of a convex set `C` in `ℝⁿ` is its interior relative to its affine hull
[R, Section 6][R]; in Mathlib it is `intrinsicInterior ℝ C`. This file proves the calculus of
relative interiors of [R, Section 6][R] that Mathlib lacks: the prolongation criterion, closures,
intersections, linear images and preimages, and sums.

## Main statements

* `ConvexAnalysis.Convex.mem_intrinsicInterior_iff`: **the prolongation criterion**
  ([R, Theorem 6.4][R]): `z ∈ ri C` iff `z ∈ C` and every segment from a point `x ∈ C` to `z`
  can be prolonged beyond `z` in `C`, `z + t • (z - x) ∈ C` for some `t > 0`. Rockafellar's
  form with `(1 - μ) • x + μ • z`, `μ > 1`, for nonempty `C` is
  `ConvexAnalysis.Convex.mem_intrinsicInterior_iff_exists_one_lt`.
* `ConvexAnalysis.Convex.closure_intrinsicInterior`,
  `ConvexAnalysis.Convex.intrinsicInterior_closure`: `cl (ri C) = cl C` and `ri (cl C) = ri C`
  ([R, Theorem 6.3][R]), with [R, Corollaries 6.3.1, 6.3.2][R]
  (`ConvexAnalysis.Convex.closure_eq_closure_iff_intrinsicInterior_eq`,
  `ConvexAnalysis.Convex.closure_eq_closure_iff_subset`,
  `ConvexAnalysis.Convex.inter_intrinsicInterior_nonempty`).
* `ConvexAnalysis.intrinsicInterior_iInter`, `ConvexAnalysis.closure_iInter_eq`: if the relative
  interiors of convex sets `C i` meet, then `cl (⋂ C i) = ⋂ cl (C i)`, and for finitely many sets
  `ri (⋂ C i) = ⋂ ri (C i)` ([R, Theorem 6.5][R]); `ConvexAnalysis.Convex.intrinsicInterior_inter`
  is the case of two sets ([BC, Fact 6.14 (v)][BC]).
* `ConvexAnalysis.Convex.intrinsicInterior_inter_affineSubspace`,
  `ConvexAnalysis.Convex.closure_inter_affineSubspace`: the case of an affine subspace that meets
  `ri C` ([R, Corollary 6.5.1][R]).
* `ConvexAnalysis.Convex.intrinsicInterior_subset_intrinsicInterior`: `ri D ⊆ ri C` if `D ⊆ cl C`
  meets `ri C` ([R, Corollary 6.5.2][R]).
* `ConvexAnalysis.intrinsicInterior_setOf_forall_le`: **the relative interior of a polyhedron**
  consists of the points that satisfy strictly every inequality that is not an equation on the
  polyhedron.
* `ConvexAnalysis.Convex.intrinsicInterior_image_linearMap`: `ri (A C) = A (ri C)` for a linear
  map `A` ([R, Theorem 6.6][R], [BC, Corollary 6.15 (i)][BC]).
* `ConvexAnalysis.Convex.intrinsicInterior_add`, `ConvexAnalysis.Convex.intrinsicInterior_sub`:
  `ri (C + D) = ri C + ri D` and `ri (C - D) = ri C - ri D` ([R, Corollary 6.6.2][R],
  [BC, Corollary 6.15 (ii)][BC]).
* `ConvexAnalysis.Convex.intrinsicInterior_preimage_linearMap`,
  `ConvexAnalysis.Convex.closure_preimage_linearMap`: `ri (A⁻¹ C) = A⁻¹ (ri C)` and
  `cl (A⁻¹ C) = A⁻¹ (cl C)` if `A⁻¹ (ri C) ≠ ∅` ([R, Theorem 6.7][R]).

## Implementation notes

The space is a finite-dimensional real normed space, the setting of Mathlib's results on
`intrinsicInterior` (its nonemptiness for nonempty convex sets, `intrinsicClosure = closure`).
Results that hold in every real topological vector space are stated there:
`ConvexAnalysis.eventually_add_smul_mem_of_mem_intrinsicInterior` (a point of `ri C` can be moved a
little in every direction of the affine hull without leaving `C`), the inclusion
`ri (⋂ C i) ⊆ ⋂ ri (C i)` (`ConvexAnalysis.intrinsicInterior_iInter_subset`), the relative interiors
of polyhedra and of `C ∩ M` for an affine subspace `M`, and Corollary 6.5.2 with `intrinsicClosure`
in place of the closure. With the closure this corollary needs finite dimension (hand argument, not
formalized): a dense proper subspace `C` is its own relative interior and has the closure `E`, and a
segment `D` with one end point in `C` and the other one outside has relative interior points outside
`C`.

Most proofs use the prolongation criterion and Mathlib's
`Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior`
([R, Theorem 6.1][R]) instead of Rockafellar's reductions through Corollary 6.3.1, direct sums and
Theorem 6.8. Not formalized, since no result here needs them: Theorem 6.8 (relative interiors of
sections), Theorem 6.9 (the convex hull of a union), Corollary 6.3.3 (a convex subset of the
relative boundary has lower dimension), Corollary 6.6.1 (`ri (λ C) = λ ri C`, the case `A = λ • id`
of `ConvexAnalysis.Convex.intrinsicInterior_image_linearMap`), Corollary 6.8.1 (the cone generated
by `{1} × C`), and the inclusions `A (cl C) ⊆ cl (A C)` of Theorem 6.6 and
`cl C + cl D ⊆ cl (C + D)` of Corollary 6.6.2, which hold for every continuous map.

Mathlib (master, 2026-12-27) has `intrinsicInterior`, `intrinsicClosure`, their images under
affine equivalences and isometries, products, nonemptiness, and Theorem 6.1, but none of the
results above. The open Mathlib pull request #46264 (extreme subsets and intrinsic interiors,
by Bjørn Solheim) proves the prolongation criterion as `Convex.mem_intrinsicInterior_iff`, with
the helper lemmas `eventually_add_smul_mem_of_mem_intrinsicInterior` and
`exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior`; the names and statements here follow it
(with a real normed space in place of a topological vector space for the criterion), so that the
lemmas can be replaced by Mathlib's when it is merged. ReasBook formalizes [R, Section 6][R] on
`Fin n → ℝ` on an older Mathlib; no code was taken from it.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 6.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Section 6.2.

## Tags

relative interior, intrinsic interior, convex set, prolongation, closure, linear image
-/

@[expose] public section

open Set Filter Topology AffineSubspace
open scoped Pointwise

namespace ConvexAnalysis

/-- A point `z` lies in the open segment from `x` to its prolongation `z + t • (z - x)`, `t > 0`
(also for `z = x`). -/
theorem mem_openSegment_add_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {x z : E}
    {t : ℝ} (ht : 0 < t) : z ∈ openSegment ℝ x (z + t • (z - x)) := by
  have h1 : (1 + t) ≠ 0 := by positivity
  refine ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, by field_simp; ring, ?_⟩
  match_scalars <;> field_simp
  ring

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {C : Set E} {x y v : E}

/-- If `x` lies in the relative interior of `C` and `v` is a direction of the affine hull of
`C`, then `x + t • v ∈ C` for all `t` near `0`. The same lemma is in the open Mathlib pull
request #46264. -/
theorem eventually_add_smul_mem_of_mem_intrinsicInterior (hx : x ∈ intrinsicInterior ℝ C)
    (hv : v ∈ vectorSpan ℝ C) : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ C := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [← direction_affineSpan] at hv
  let g : ℝ → affineSpan ℝ C := fun t ↦
    ⟨t • v +ᵥ (p : E), vadd_mem_of_mem_direction (Submodule.smul_mem _ t hv) p.2⟩
  have hg : Continuous g := (by fun_prop : Continuous fun t : ℝ ↦ t • v + (p : E)).subtype_mk _
  have h0 : g 0 = p := by ext; simp [g]
  have := hg.tendsto 0
  rw [h0] at this
  filter_upwards [this (mem_interior_iff_mem_nhds.1 hp)] with t ht
  simpa [g, add_comm] using ht

/-- If `x` lies in the relative interior of `C`, then every segment from a point `y` of the affine
hull of `C` to `x` can be prolonged beyond `x` in `C`. The same lemma is in the open Mathlib pull
request #46264. -/
theorem exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior (hx : x ∈ intrinsicInterior ℝ C)
    (hy : y ∈ affineSpan ℝ C) : ∃ t : ℝ, 0 < t ∧ x + t • (x - y) ∈ C := by
  have h := eventually_add_smul_mem_of_mem_intrinsicInterior hx
    (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (subset_affineSpan ℝ C (intrinsicInterior_subset hx)) hy)
  obtain ⟨t, ht, ht0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨t, ht0, by simpa using ht⟩

/-- The relative interior of an intersection is contained in the intersection of the relative
interiors, if these meet; the inclusion of [R, Theorem 6.5][R] that holds for any family of
convex sets in any real topological vector space. -/
theorem intrinsicInterior_iInter_subset {ι : Sort*} {C : ι → Set E} (hC : ∀ i, Convex ℝ (C i))
    (h : (⋂ i, intrinsicInterior ℝ (C i)).Nonempty) :
    intrinsicInterior ℝ (⋂ i, C i) ⊆ ⋂ i, intrinsicInterior ℝ (C i) := by
  intro z hz
  obtain ⟨x, hx⟩ := h
  rw [mem_iInter] at hx
  obtain ⟨t, ht, hy⟩ := exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior hz
    (subset_affineSpan ℝ _ (mem_iInter.2 fun i ↦ intrinsicInterior_subset (hx i)))
  rw [mem_iInter] at hy ⊢
  exact fun i ↦ (hC i).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    (hx i) (subset_intrinsicClosure (hy i)) (mem_openSegment_add_smul_sub ht)

/-- Part of [R, Corollary 6.5.2][R], in every real topological vector space, with the closure of `C`
in its affine hull, Mathlib's `intrinsicClosure`: if a set `D` in this closure meets the relative
interior of the convex set `C`, then the relative interior of `D` lies in that of `C`. The set `D`
need not be convex. In finite dimension the two closures agree, see
`ConvexAnalysis.Convex.intrinsicInterior_subset_intrinsicInterior`. -/
theorem Convex.intrinsicInterior_subset_intrinsicInterior_of_subset_intrinsicClosure {D : Set E}
    (hC : Convex ℝ C) (hD : D ⊆ intrinsicClosure ℝ C)
    (hne : (D ∩ intrinsicInterior ℝ C).Nonempty) :
    intrinsicInterior ℝ D ⊆ intrinsicInterior ℝ C := by
  intro z hz
  obtain ⟨x, hxD, hx⟩ := hne
  obtain ⟨t, ht, hy⟩ :=
    exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior hz (subset_affineSpan ℝ D hxD)
  exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx (hD hy)
    (mem_openSegment_add_smul_sub ht)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- An affine subspace is its own relative interior. -/
@[simp]
theorem intrinsicInterior_affineSubspace (M : AffineSubspace ℝ E) :
    intrinsicInterior ℝ (M : Set E) = M := by
  refine Subset.antisymm intrinsicInterior_subset fun x hx ↦ ?_
  refine ⟨⟨x, subset_affineSpan ℝ _ hx⟩, ?_, rfl⟩
  have h : ((↑) : affineSpan ℝ (M : Set E) → E) ⁻¹' M = univ :=
    eq_univ_of_forall fun y ↦ by simpa using y.2
  rw [h, interior_univ]
  trivial

/-- Part of [R, Corollary 6.5.1][R], in every real topological vector space: if an affine subspace
`M` meets the relative interior of a convex set `C`, the relative interior of `C ∩ M` is the part of
the relative interior of `C` in `M`. The part on closures is
`ConvexAnalysis.Convex.closure_inter_affineSubspace`. -/
theorem Convex.intrinsicInterior_inter_affineSubspace (hC : Convex ℝ C) (M : AffineSubspace ℝ E)
    (h : (intrinsicInterior ℝ C ∩ M).Nonempty) :
    intrinsicInterior ℝ (C ∩ M) = intrinsicInterior ℝ C ∩ M := by
  refine Subset.antisymm (subset_inter ?_ (intrinsicInterior_subset.trans inter_subset_right)) ?_
  · obtain ⟨x, hx, hxM⟩ := h
    exact Convex.intrinsicInterior_subset_intrinsicInterior_of_subset_intrinsicClosure hC
      (inter_subset_left.trans subset_intrinsicClosure)
      ⟨x, ⟨intrinsicInterior_subset hx, hxM⟩, hx⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hpM⟩
    have hle : affineSpan ℝ (C ∩ M) ≤ affineSpan ℝ C := affineSpan_mono ℝ inter_subset_left
    have hle' : affineSpan ℝ (C ∩ M) ≤ M := affineSpan_le.2 inter_subset_right
    have hpC : (p : E) ∈ C := interior_subset (s := ((↑) : affineSpan ℝ C → E) ⁻¹' C) hp
    let j : affineSpan ℝ (C ∩ M) → affineSpan ℝ C := inclusion hle
    have hj : Continuous j := continuous_inclusion hle
    refine ⟨⟨p, subset_affineSpan ℝ _ ⟨hpC, hpM⟩⟩, ?_, rfl⟩
    refine mem_interior.2 ⟨j ⁻¹' interior (((↑) : affineSpan ℝ C → E) ⁻¹' C), fun y hy ↦
      ⟨?_, hle' y.2⟩, isOpen_interior.preimage hj, hp⟩
    exact interior_subset (s := ((↑) : affineSpan ℝ C → E) ⁻¹' C) hy

/-- **The relative interior of a polyhedron**, in every real topological vector space: a point of
`P = {x | ∀ k, a k x ≤ β k}` lies in the relative interior iff it satisfies strictly every
inequality that is not an equation on all of `P`. -/
theorem intrinsicInterior_setOf_forall_le {κ : Type*} [Finite κ] (a : κ → E →L[ℝ] ℝ) (β : κ → ℝ) :
    intrinsicInterior ℝ {x | ∀ k, a k x ≤ β k} =
      {x | (∀ k, a k x ≤ β k) ∧
        ∀ k, (∃ y, (∀ i, a i y ≤ β i) ∧ a k y < β k) → a k x < β k} := by
  refine Subset.antisymm (fun x hx ↦ ⟨intrinsicInterior_subset hx, ?_⟩) ?_
  · rintro k ⟨y, hy, hk⟩
    obtain ⟨t, ht, hz⟩ := exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior hx
      (subset_affineSpan ℝ {x | ∀ k, a k x ≤ β k} hy)
    have h1 := hz k
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at h1
    refine (intrinsicInterior_subset hx k).lt_of_ne fun h ↦ ?_
    nlinarith [mul_pos ht (sub_pos.2 hk)]
  · rintro x ⟨hx, hlt⟩
    refine ⟨⟨x, subset_affineSpan ℝ _ hx⟩, mem_interior.2 ⟨{y | ∀ k,
      (∃ y, (∀ i, a i y ≤ β i) ∧ a k y < β k) → a k (y : E) < β k}, fun y hy k ↦ ?_, ?_, hlt⟩, rfl⟩
    · by_cases hk : ∃ y, (∀ i, a i y ≤ β i) ∧ a k y < β k
      · exact (hy k hk).le
      · -- the inequality is an equation on `P`, hence on its affine hull
        push Not at hk
        have hle : affineSpan ℝ {x | ∀ k, a k x ≤ β k} ≤
            (AffineSubspace.mk' (β k) (⊥ : Submodule ℝ ℝ)).comap (a k : E →ₗ[ℝ] ℝ).toAffineMap :=
          affineSpan_le.2 fun z hz ↦ by simpa [sub_eq_zero] using (hz k).antisymm (hk z hz)
        have := hle y.2
        simp only [AffineSubspace.mem_comap, AffineSubspace.mem_mk', Submodule.mem_bot] at this
        exact (sub_eq_zero.1 this).le
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt ((a k).continuous.comp continuous_subtypeVal) continuous_const

end TopologicalVectorSpace

section FiniteDimensional

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {C D : Set E} {x y z : E}

/-- [R, Theorem 6.1][R] with the closure: if `x ∈ ri C` and `y ∈ cl C`, the open segment from
`x` to `y` lies in `ri C`. -/
theorem Convex.openSegment_intrinsicInterior_closure_subset_intrinsicInterior (hC : Convex ℝ C)
    (hx : x ∈ intrinsicInterior ℝ C) (hy : y ∈ closure C) :
    openSegment ℝ x y ⊆ intrinsicInterior ℝ C :=
  hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
    (by rwa [intrinsicClosure_eq_closure])

/-- The closure of a set lies in its affine hull (in finite dimension). -/
theorem closure_subset_affineSpan (C : Set E) : closure C ⊆ affineSpan ℝ C :=
  intrinsicClosure_eq_closure ℝ C ▸ intrinsicClosure_subset_affineSpan

/-- **The prolongation criterion** [R, Theorem 6.4][R]: a point `z` lies in the relative interior
of a convex set `C` iff `z ∈ C` and every segment from a point `x ∈ C` to `z` can be prolonged
beyond `z` in `C`. The same statement is in the open Mathlib pull request #46264. -/
theorem Convex.mem_intrinsicInterior_iff (hC : Convex ℝ C) :
    z ∈ intrinsicInterior ℝ C ↔ z ∈ C ∧ ∀ x ∈ C, ∃ t : ℝ, 0 < t ∧ z + t • (z - x) ∈ C := by
  refine ⟨fun hz ↦ ⟨intrinsicInterior_subset hz, fun x hx ↦
    exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior hz (subset_affineSpan ℝ C hx)⟩, ?_⟩
  rintro ⟨hz, h⟩
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hC ⟨z, hz⟩
  obtain ⟨t, ht, hy⟩ := h x (intrinsicInterior_subset hx)
  exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
    (subset_intrinsicClosure hy) (mem_openSegment_add_smul_sub ht)

/-- **The prolongation criterion** in the form of [R, Theorem 6.4][R]: for a nonempty convex set
`C`, `z ∈ ri C` iff for every `x ∈ C` there is `μ > 1` with `(1 - μ) • x + μ • z ∈ C`. -/
theorem Convex.mem_intrinsicInterior_iff_exists_one_lt (hC : Convex ℝ C) (hne : C.Nonempty) :
    z ∈ intrinsicInterior ℝ C ↔ ∀ x ∈ C, ∃ μ : ℝ, 1 < μ ∧ (1 - μ) • x + μ • z ∈ C := by
  have e : ∀ (x : E) (t : ℝ), z + t • (z - x) = (1 - (1 + t)) • x + (1 + t) • z := by
    intro x t; module
  rw [Convex.mem_intrinsicInterior_iff hC]
  refine ⟨fun ⟨_, h⟩ x hx ↦ ?_, fun h ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · obtain ⟨t, ht, hm⟩ := h x hx
    exact ⟨1 + t, by linarith, e x t ▸ hm⟩
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨μ, hμ, hm⟩ := h x hx
    have h0 : (0 : ℝ) < μ := by linarith
    have hz : z = (1 - μ⁻¹) • x + μ⁻¹ • ((1 - μ) • x + μ • z) := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
      match_scalars <;> field_simp
      ring
    rw [hz]
    exact hC hx hm (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hμ.le) (by positivity)
      (by ring)
  · obtain ⟨μ, hμ, hm⟩ := h x hx
    exact ⟨μ - 1, by linarith, by rw [e]; simpa using hm⟩

/-- [R, Theorem 6.3][R]: the closure of the relative interior of a convex set is its
closure. -/
theorem Convex.closure_intrinsicInterior (hC : Convex ℝ C) :
    closure (intrinsicInterior ℝ C) = closure C := by
  refine Subset.antisymm (closure_mono intrinsicInterior_subset) fun y hy ↦ ?_
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp at hy
  obtain ⟨x, hx⟩ := hne.intrinsicInterior hC
  exact closure_mono
    (Convex.openSegment_intrinsicInterior_closure_subset_intrinsicInterior hC hx hy)
    (segment_subset_closure_openSegment (right_mem_segment ℝ x y))

/-- [R, Theorem 6.3][R]: the relative interior of the closure of a convex set is its relative
interior. -/
theorem Convex.intrinsicInterior_closure (hC : Convex ℝ C) :
    intrinsicInterior ℝ (closure C) = intrinsicInterior ℝ C := by
  refine Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · simp at hz
    obtain ⟨x, hx⟩ := hne.intrinsicInterior hC
    obtain ⟨t, ht, hy⟩ := exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior hz
      (subset_affineSpan ℝ _ (subset_closure (intrinsicInterior_subset hx)))
    exact Convex.openSegment_intrinsicInterior_closure_subset_intrinsicInterior hC hx hy
      (mem_openSegment_add_smul_sub ht)
  · rw [Convex.mem_intrinsicInterior_iff hC.closure]
    refine ⟨subset_closure (intrinsicInterior_subset hz), fun x hx ↦ ?_⟩
    obtain ⟨t, ht, h⟩ :=
      exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior hz (closure_subset_affineSpan C hx)
    exact ⟨t, ht, subset_closure h⟩

/-- [R, Corollary 6.3.1][R]: two convex sets have the same closure iff they have the same
relative interior. -/
theorem Convex.closure_eq_closure_iff_intrinsicInterior_eq (hC : Convex ℝ C) (hD : Convex ℝ D) :
    closure C = closure D ↔ intrinsicInterior ℝ C = intrinsicInterior ℝ D := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Convex.intrinsicInterior_closure hC, h, Convex.intrinsicInterior_closure hD]
  · rw [← Convex.closure_intrinsicInterior hC, h, Convex.closure_intrinsicInterior hD]

/-- [R, Corollary 6.3.1][R]: two convex sets `C` and `D` have the same closure iff
`ri C ⊆ D ⊆ cl C`. -/
theorem Convex.closure_eq_closure_iff_subset (hC : Convex ℝ C) (hD : Convex ℝ D) :
    closure C = closure D ↔ intrinsicInterior ℝ C ⊆ D ∧ D ⊆ closure C := by
  refine ⟨fun h ↦ ⟨?_, h ▸ subset_closure⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [(Convex.closure_eq_closure_iff_intrinsicInterior_eq hC hD).1 h]
    exact intrinsicInterior_subset
  · refine Subset.antisymm ?_ (closure_minimal h2 isClosed_closure)
    rw [← Convex.closure_intrinsicInterior hC]
    exact closure_mono h1

/-- [R, Corollary 6.3.2][R]: an open set that meets the closure of a convex set `C` meets its
relative interior. -/
theorem Convex.inter_intrinsicInterior_nonempty (hC : Convex ℝ C) {U : Set E} (hU : IsOpen U)
    (h : (U ∩ closure C).Nonempty) : (U ∩ intrinsicInterior ℝ C).Nonempty := by
  rw [← Convex.closure_intrinsicInterior hC, inter_comm] at h
  rw [inter_comm]
  exact (closure_inter_open_nonempty_iff hU).1 h

/-- [R, Theorem 6.5][R]: if the relative interiors of finitely many convex sets `C i` meet, the
relative interior of their intersection is the intersection of their relative interiors. -/
theorem intrinsicInterior_iInter {ι : Sort*} [Finite ι] {C : ι → Set E}
    (hC : ∀ i, Convex ℝ (C i)) (h : (⋂ i, intrinsicInterior ℝ (C i)).Nonempty) :
    intrinsicInterior ℝ (⋂ i, C i) = ⋂ i, intrinsicInterior ℝ (C i) := by
  refine Subset.antisymm (intrinsicInterior_iInter_subset hC h) fun z hz ↦ ?_
  rw [mem_iInter] at hz
  rw [Convex.mem_intrinsicInterior_iff (convex_iInter hC)]
  refine ⟨mem_iInter.2 fun i ↦ intrinsicInterior_subset (hz i), fun x hx ↦ ?_⟩
  rw [mem_iInter] at hx
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, z + t • (z - x) ∈ C i :=
    eventually_all.2 fun i ↦ eventually_add_smul_mem_of_mem_intrinsicInterior (hz i)
      (vsub_mem_vectorSpan ℝ (intrinsicInterior_subset (hz i)) (hx i))
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨t, ht0, mem_iInter.2 ht⟩

/-- [R, Theorem 6.5][R]: if the relative interiors of convex sets `C i` meet, the closure of
their intersection is the intersection of their closures. -/
theorem closure_iInter_eq {ι : Sort*} {C : ι → Set E} (hC : ∀ i, Convex ℝ (C i))
    (h : (⋂ i, intrinsicInterior ℝ (C i)).Nonempty) :
    closure (⋂ i, C i) = ⋂ i, closure (C i) := by
  refine Subset.antisymm (subset_iInter fun i ↦ closure_mono (iInter_subset _ i)) fun y hy ↦ ?_
  obtain ⟨x, hx⟩ := h
  rw [mem_iInter] at hx hy
  have hseg : openSegment ℝ x y ⊆ ⋂ i, C i := fun w hw ↦ mem_iInter.2 fun i ↦
    intrinsicInterior_subset
      (Convex.openSegment_intrinsicInterior_closure_subset_intrinsicInterior (hC i) (hx i) (hy i)
        hw)
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ x y))

/-- `f C ∩ f D` as an intersection over `Bool`, to apply [R, Theorem 6.5][R] to two sets. -/
private theorem inter_eq_iInter_cond {α : Type*} (f : Set α → Set α) (C D : Set α) :
    f C ∩ f D = ⋂ b : Bool, f (cond b C D) := by
  ext; simp [Bool.forall_bool, and_comm]

/-- [R, Theorem 6.5][R] for two sets, [BC, Fact 6.14 (v)][BC]: if the relative interiors of
convex sets `C` and `D` meet, then `ri (C ∩ D) = ri C ∩ ri D`. -/
theorem Convex.intrinsicInterior_inter (hC : Convex ℝ C) (hD : Convex ℝ D)
    (h : (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D).Nonempty) :
    intrinsicInterior ℝ (C ∩ D) = intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D := by
  have := intrinsicInterior_iInter (C := fun b : Bool ↦ cond b C D) (Bool.forall_bool.2 ⟨hD, hC⟩)
    (by rwa [← inter_eq_iInter_cond (intrinsicInterior ℝ)])
  rwa [← inter_eq_iInter, ← inter_eq_iInter_cond (intrinsicInterior ℝ)] at this

/-- [R, Theorem 6.5][R] for two sets: if the relative interiors of convex sets `C` and `D` meet,
then `cl (C ∩ D) = cl C ∩ cl D`. -/
theorem Convex.closure_inter (hC : Convex ℝ C) (hD : Convex ℝ D)
    (h : (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D).Nonempty) :
    closure (C ∩ D) = closure C ∩ closure D := by
  have := closure_iInter_eq (C := fun b : Bool ↦ cond b C D) (Bool.forall_bool.2 ⟨hD, hC⟩)
    (by rwa [← inter_eq_iInter_cond (intrinsicInterior ℝ)])
  rwa [← inter_eq_iInter, ← inter_eq_iInter_cond closure] at this

/-- [R, Corollary 6.5.2][R]: if a set `D ⊆ cl C` is not contained in the relative boundary of the
convex set `C`, which means that it meets `ri C`, then `ri D ⊆ ri C`. The book assumes that `D` is
convex, which is not needed. -/
theorem Convex.intrinsicInterior_subset_intrinsicInterior (hC : Convex ℝ C) (hD : D ⊆ closure C)
    (hne : (D ∩ intrinsicInterior ℝ C).Nonempty) :
    intrinsicInterior ℝ D ⊆ intrinsicInterior ℝ C :=
  Convex.intrinsicInterior_subset_intrinsicInterior_of_subset_intrinsicClosure hC
    (by rwa [intrinsicClosure_eq_closure]) hne

/-- Part of [R, Corollary 6.5.1][R]: if an affine subspace `M` meets the relative interior of a
convex set `C`, the closure of `C ∩ M` is the part of the closure of `C` in `M`. The part on
relative interiors is `ConvexAnalysis.Convex.intrinsicInterior_inter_affineSubspace`. -/
theorem Convex.closure_inter_affineSubspace (hC : Convex ℝ C) (M : AffineSubspace ℝ E)
    (h : (intrinsicInterior ℝ C ∩ M).Nonempty) : closure (C ∩ M) = closure C ∩ M := by
  rw [Convex.closure_inter hC M.convex (by rwa [intrinsicInterior_affineSubspace]),
    M.isClosed_of_finiteDimensional.closure_eq]

/-- [R, Theorem 6.6][R], [BC, Corollary 6.15 (i)][BC]: the relative interior of the image of a
convex set under a linear map is the image of its relative interior. -/
theorem Convex.intrinsicInterior_image_linearMap (hC : Convex ℝ C) (A : E →ₗ[ℝ] F) :
    intrinsicInterior ℝ (A '' C) = A '' intrinsicInterior ℝ C := by
  refine Subset.antisymm (fun z hz ↦ ?_) ?_
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · simp at hz
    obtain ⟨x, hx⟩ := hne.intrinsicInterior hC
    obtain ⟨t, ht, w, hw, hwz⟩ := exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior hz
      (subset_affineSpan ℝ _ (mem_image_of_mem A (intrinsicInterior_subset hx)))
    have hseg : z ∈ A.toAffineMap '' openSegment ℝ x w := by
      rw [image_openSegment]
      simpa [hwz] using mem_openSegment_add_smul_sub (x := A x) ht
    obtain ⟨p, hp, rfl⟩ := hseg
    exact ⟨p, Convex.openSegment_intrinsicInterior_closure_subset_intrinsicInterior hC hx
      (subset_closure hw) hp, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [Convex.mem_intrinsicInterior_iff (hC.linear_image A)]
    refine ⟨mem_image_of_mem A (intrinsicInterior_subset hz), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, h⟩ := ((Convex.mem_intrinsicInterior_iff hC).1 hz).2 x hx
    exact ⟨t, ht, ⟨_, h, by simp⟩⟩

/-- [R, Corollary 6.6.2][R]: the relative interior of the sum of two convex sets is the sum of
their relative interiors. -/
theorem Convex.intrinsicInterior_add (hC : Convex ℝ C) (hD : Convex ℝ D) :
    intrinsicInterior ℝ (C + D) = intrinsicInterior ℝ C + intrinsicInterior ℝ D := by
  have e : ∀ S T : Set E, (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) '' S ×ˢ T = S + T := by
    intro S T
    rw [← image2_add, ← image_prod]
    rfl
  have h := Convex.intrinsicInterior_image_linearMap (hC.prod hD)
    (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E)
  rwa [intrinsicInterior_prod_eq, e, e] at h

/-- [BC, Corollary 6.15 (ii)][BC]: the relative interior of the difference of two convex sets is
the difference of their relative interiors. -/
theorem Convex.intrinsicInterior_sub (hC : Convex ℝ C) (hD : Convex ℝ D) :
    intrinsicInterior ℝ (C - D) = intrinsicInterior ℝ C - intrinsicInterior ℝ D := by
  have e : ∀ S T : Set E, (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E) '' S ×ˢ T = S - T := by
    intro S T
    rw [← image2_sub, ← image_prod]
    rfl
  have h := Convex.intrinsicInterior_image_linearMap (hC.prod hD)
    (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E)
  rwa [intrinsicInterior_prod_eq, e, e] at h

/-- [R, Theorem 6.7][R]: if the preimage of the relative interior of a convex set `C` under a
linear map `A` is nonempty, then the relative interior of `A⁻¹ C` is `A⁻¹ (ri C)`. -/
theorem Convex.intrinsicInterior_preimage_linearMap {C : Set F} (hC : Convex ℝ C)
    (A : E →ₗ[ℝ] F) (h : (A ⁻¹' intrinsicInterior ℝ C).Nonempty) :
    intrinsicInterior ℝ (A ⁻¹' C) = A ⁻¹' intrinsicInterior ℝ C := by
  obtain ⟨w, hw⟩ := h
  refine Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_
  · obtain ⟨t, ht, hy⟩ := exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior hz
      (subset_affineSpan ℝ _ (intrinsicInterior_subset hw : A w ∈ C))
    refine Convex.openSegment_intrinsicInterior_closure_subset_intrinsicInterior hC hw
      (subset_closure hy) ?_
    simpa using mem_openSegment_add_smul_sub (x := A w) (z := A z) ht
  · rw [Convex.mem_intrinsicInterior_iff (hC.linear_preimage A)]
    refine ⟨intrinsicInterior_subset (s := C) hz, fun x hx ↦ ?_⟩
    obtain ⟨t, ht, hm⟩ := ((Convex.mem_intrinsicInterior_iff hC).1 hz).2 (A x) hx
    exact ⟨t, ht, by simpa using hm⟩

/-- [R, Theorem 6.7][R]: if the preimage of the relative interior of a convex set `C` under a
linear map `A` is nonempty, then the closure of `A⁻¹ C` is `A⁻¹ (cl C)`. -/
theorem Convex.closure_preimage_linearMap {C : Set F} (hC : Convex ℝ C) (A : E →ₗ[ℝ] F)
    (h : (A ⁻¹' intrinsicInterior ℝ C).Nonempty) : closure (A ⁻¹' C) = A ⁻¹' closure C := by
  refine Subset.antisymm (closure_minimal (preimage_mono subset_closure)
    (isClosed_closure.preimage A.continuous_of_finiteDimensional)) fun y hy ↦ ?_
  obtain ⟨x, hx⟩ := h
  have hseg : openSegment ℝ x y ⊆ A ⁻¹' C := fun w hw ↦ by
    have : A w ∈ A.toAffineMap '' openSegment ℝ x y := mem_image_of_mem _ hw
    rw [image_openSegment] at this
    exact show A w ∈ C from intrinsicInterior_subset
      (Convex.openSegment_intrinsicInterior_closure_subset_intrinsicInterior hC hx hy this)
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ x y))

end FiniteDimensional

end ConvexAnalysis
