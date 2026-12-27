/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.PolyhedralCalculus

/-!
# Optimality conditions and normal cones with affine constraints

What the exact calculus of `ConvexAnalysis.PolyhedralCalculus` says about minimizing a convex
function `f : H → [-∞, ∞]` under finitely many affine constraints: multipliers exist as soon as some
relative interior point of `dom f` is feasible, possibly with equality in every constraint. Slater's
condition is not needed.

## Main statements

* `ConvexAnalysis.isMinOn_setOf_inner_le_iff_exists_multipliers`: a feasible `x` minimizes `f` under
  `⟪a k, y⟫ ≤ β k` iff `-∑ λ k • a k ∈ ∂f x` for some `λ ≥ 0` with complementary slackness;
  `ConvexAnalysis.isMinOn_setOf_inner_le_inner_eq_iff_exists_multipliers` allows equations as well,
  and `ConvexAnalysis.isMinOn_setOf_inner_le_iff_exists_neg_mem_normalCone` is the form with the
  normal cone [R, Theorem 27.4][R]. All hold in every real inner product space.
* `ConvexAnalysis.exists_iInf_add_sum_mul_sub_eq_of_mem_algebraicRelativeInterior`: **strong
  Lagrangian duality** with an attained dual value, on every real vector space.
* `ConvexAnalysis.isMinOn_iff_exists_neg_mem_normalCone_of_intrinsicInterior`: minimization over a
  convex set `C` with `ri (dom f) ∩ ri C ≠ ∅` in finite dimension.
* `ConvexAnalysis.subdifferential_add_convexIndicator_setOf_inner_le`: the **sum rule**
  `∂(f + ι_P) x = ∂f x + N_P x` for a polyhedron `P`.
* `ConvexAnalysis.normalCone_inter_setOf_inner_le`,
  `ConvexAnalysis.normalCone_inter_of_intrinsicInterior` and
  `ConvexAnalysis.normalCone_biInter_of_isPolyhedralSet_or_mem_intrinsicInterior`: **normal cones of
  intersections** [R, Corollary 23.8.1][R].
* For a set `P` with `ConvexAnalysis.IsPolyhedralSet P` in a Hilbert space, without a list of
  inequalities: `ConvexAnalysis.isMinOn_iff_exists_neg_mem_normalCone_of_isPolyhedralSet`,
  `ConvexAnalysis.subdifferential_add_convexIndicator_of_isPolyhedralSet`,
  `ConvexAnalysis.normalCone_inter_of_isPolyhedralSet` and
  `ConvexAnalysis.normalCone_inter_of_isPolyhedralSet_of_isPolyhedralSet`.
* `ConvexAnalysis.exists_isPolyhedralFun_subdifferential_add_ne`: a common point of the domains does
  not suffice when only one of the two functions is polyhedral.

## Implementation notes

The hypothesis on `x₀` uses `ConvexAnalysis.algebraicRelativeInterior`, since it needs no topology.
From `x₀ ∈ intrinsicInterior ℝ (dom f)` it follows by
`ConvexAnalysis.Convex.intrinsicInterior_subset_algebraicRelativeInterior`, from
`x₀ ∈ interior (dom f)` by `ConvexAnalysis.interior_subset_algebraicRelativeInterior`. For
real-valued `f` every point qualifies
(`ConvexAnalysis.algebraicRelativeInterior_effectiveDomain_coe`).
Subgradients of `f = φ + ι_C` with a differentiable `φ` are computed by
`ConvexAnalysis.subdifferential_coe_add_convexIndicator_eq_singleton_of_hasGradientAt`.

For real-valued `f` the results overlap with `ConvexAnalysis.PolyhedralDuality`. Special cases of
those here are `ConvexAnalysis.exists_lagrangeMultipliers_of_le_of_linear` and
`ConvexAnalysis.exists_lagrangeMultipliers_of_le_of_affine`, and the strong duality and
Kuhn–Tucker theorems of that file (`ConvexAnalysis.exists_iInf_lagrangian_eq_of_linear`,
`ConvexAnalysis.exists_kkt_of_isMinOn_of_affine`) without convex constraints; with
convex constraints they are not covered here. They are kept, since the separation theorem behind
this file uses Farkas' lemma, which is proved there from the first of them.

The multipliers come directly from
`ConvexAnalysis.exists_lagrangeMultipliers_of_le_of_mem_algebraicRelativeInterior`, and the sum rule
and the normal cone of `C ∩ P` follow from the optimality condition for a tilted function, so none
of them needs completeness of `H`. The versions for `ConvexAnalysis.IsPolyhedralSet` assume it,
because there the inequalities are continuous functionals and have to be written as inner products.

For Mathlib and other projects see `ConvexAnalysis.PolyhedralQualification`.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorem 27.4 and
  Corollaries 23.8.1, 28.2.2, 28.3.1.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Example 16.51.

## Tags

affine constraints, polyhedron, normal cone, Kuhn–Tucker conditions, Lagrange multiplier, optimality
condition, strong duality
-/

public section

open Set Filter Topology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

/-! ### Minimization under affine constraints -/

section Dual

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → EReal} {κ : Type*} [Fintype κ]

/-- **Strong Lagrangian duality for affine constraints without an interior point**, more general
than [R, Corollary 28.2.2][R]: let `f : E → [-∞, ∞]` be convex on a real vector space, and let some
relative interior point `x₀` of `dom f` satisfy `ℓ k x₀ ≤ β k` for all `k`. Then some `λ ≥ 0` has
`inf_y f y + ∑ λ k (ℓ k y - β k) = inf {f y | ∀ k, ℓ k y ≤ β k}`, so the duality gap is zero and the
dual value is attained. [R] works on `ℝⁿ` and assumes that the optimal value is finite. -/
theorem exists_iInf_add_sum_mul_sub_eq_of_mem_algebraicRelativeInterior (hf : ConvexFun f)
    (ℓ : κ → E →ₗ[ℝ] ℝ) (β : κ → ℝ) {x₀ : E}
    (hx₀ : x₀ ∈ algebraicRelativeInterior (effectiveDomain f)) (h₀ : ∀ k, ℓ k x₀ ≤ β k) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧
      ⨅ y, f y + ((∑ k, lam k * (ℓ k y - β k) : ℝ) : EReal) =
        ⨅ (y : E) (_ : ∀ k, ℓ k y ≤ β k), f y := by
  set P := ⨅ (y : E) (_ : ∀ k, ℓ k y ≤ β k), f y
  -- weak duality
  have hweak : ∀ lam : κ → ℝ, (∀ k, 0 ≤ lam k) →
      ⨅ y, f y + ((∑ k, lam k * (ℓ k y - β k) : ℝ) : EReal) ≤ P := fun lam hlam ↦
    le_iInf₂ fun y hy ↦ (iInf_le _ y).trans <| by
      have h1 : ∑ k, lam k * (ℓ k y - β k) ≤ 0 := Finset.sum_nonpos fun k _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hlam k) (sub_nonpos.2 (hy k))
      simpa using add_le_add (le_refl (f y)) (EReal.coe_le_coe_iff.2 h1)
  rcases eq_bot_or_bot_lt P with hP | hP
  · refine ⟨0, fun _ ↦ le_rfl, le_antisymm (hweak 0 fun _ ↦ le_rfl) ?_⟩
    rw [hP]
    exact bot_le
  have htop : P < ⊤ := (iInf₂_le x₀ h₀).trans_lt (algebraicRelativeInterior_subset hx₀)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, P = p := ⟨_, (EReal.coe_toReal htop.ne hP.ne').symm⟩
  obtain ⟨lam, hlam, h⟩ := exists_lagrangeMultipliers_of_le_of_mem_algebraicRelativeInterior hf ℓ β
    hx₀ h₀ (p := p) fun y hy ↦ hp ▸ iInf₂_le y hy
  exact ⟨lam, hlam, le_antisymm (hweak lam hlam) (hp ▸ le_iInf h)⟩

end Dual

section Optimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {C : Set H}
  {κ : Type*} [Fintype κ]

/-- **Optimality conditions for a convex function under affine inequalities, without an interior
point**: let `f : H → [-∞, ∞]` be convex, and let some relative interior point `x₀` of `dom f`
satisfy `⟪a k, x₀⟫ ≤ β k` for all `k`, possibly with equality. A feasible `x` with `f x > ⊥`
minimizes `f` under the constraints `⟪a k, y⟫ ≤ β k` iff there are multipliers `λ ≥ 0` with
complementary slackness, `λ k (⟪a k, x⟫ - β k) = 0`, and `-∑ λ k • a k ∈ ∂f x`. This is the case of
affine constraints of the Kuhn–Tucker theorem [R, Corollary 28.3.1][R], in every real inner product
space. In finite dimension the hypothesis on `x₀` is `x₀ ∈ intrinsicInterior ℝ (dom f)`; in general
that condition is sufficient
(`ConvexAnalysis.Convex.intrinsicInterior_subset_algebraicRelativeInterior`). For `f : H → ℝ` see
also `ConvexAnalysis.exists_kkt_of_isMinOn_of_affine`, which allows convex constraints as well. -/
theorem isMinOn_setOf_inner_le_iff_exists_multipliers (hf : ConvexFun f) (a : κ → H) (β : κ → ℝ)
    {x₀ : H} (hx₀ : x₀ ∈ algebraicRelativeInterior (effectiveDomain f))
    (h₀ : ∀ k, ⟪a k, x₀⟫_ℝ ≤ β k) {x : H} (hx : ∀ k, ⟪a k, x⟫_ℝ ≤ β k) (hbot : ⊥ < f x) :
    IsMinOn f {y | ∀ k, ⟪a k, y⟫_ℝ ≤ β k} x ↔ ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧
      (∀ k, lam k * (⟪a k, x⟫_ℝ - β k) = 0) ∧ -∑ k, lam k • a k ∈ subdifferential f x := by
  constructor
  · intro hmin
    have htop : f x < ⊤ :=
      (isMinOn_iff.1 hmin x₀ h₀).trans_lt (algebraicRelativeInterior_subset hx₀)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨_, (EReal.coe_toReal htop.ne hbot.ne').symm⟩
    obtain ⟨lam, hlam, h⟩ := exists_lagrangeMultipliers_of_le_of_mem_algebraicRelativeInterior hf
      (fun k ↦ (innerSL ℝ (a k) : H →ₗ[ℝ] ℝ)) β hx₀ h₀ (p := r)
      fun y hy ↦ hr ▸ isMinOn_iff.1 hmin y hy
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] at h
    have hterm : ∀ k ∈ Finset.univ, lam k * (⟪a k, x⟫_ℝ - β k) ≤ 0 := fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam k) (sub_nonpos.2 (hx k))
    have hsum : ∑ k, lam k * (⟪a k, x⟫_ℝ - β k) = 0 := by
      have h1 := h x
      rw [hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      exact le_antisymm (Finset.sum_nonpos hterm) (by linarith)
    have hslack := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 hsum
    refine ⟨lam, hlam, fun k ↦ hslack k (Finset.mem_univ k),
      (hasSubgradientAt_iff_of_eq_coe hr).2 fun y ↦ ?_⟩
    have h1 := h y
    have h2 : ⟪y - x, -∑ k, lam k • a k⟫_ℝ = -∑ k, lam k * (⟪a k, y⟫_ℝ - β k) := by
      rw [inner_neg_right, inner_sum, neg_inj, ← sub_zero (∑ k, lam k * (⟪a k, y⟫_ℝ - β k)),
        ← hsum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_right, inner_sub_left, real_inner_comm (a k) y, real_inner_comm (a k) x]
      ring
    rw [h2]
    induction hy : f y with
    | bot => simp [hy] at h1
    | top => exact le_top
    | coe s =>
      rw [hy, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [EReal.coe_le_coe_iff]
      linarith
  · rintro ⟨lam, hlam, hslack, hu⟩
    refine isMinOn_of_mem_subdifferential_neg_mem_normalCone hu ?_
    rw [neg_neg, normalCone_polyhedron a β hx]
    exact ⟨lam, hlam, hslack, rfl⟩

/-- **Optimality conditions for a convex function under affine inequalities and equations, without
an interior point**: let `f : H → [-∞, ∞]` be convex, and let some relative interior point `x₀` of
`dom f` satisfy `⟪a k, x₀⟫ ≤ β k` and `⟪e i, x₀⟫ = b i`. A feasible `x` with `f x > ⊥` minimizes `f`
under these constraints iff there are `λ ≥ 0` and `μ` with `λ k (⟪a k, x⟫ - β k) = 0` and
`-(∑ λ k • a k + ∑ μ i • e i) ∈ ∂f x`. This is the case of affine constraints of the Kuhn–Tucker
theorem [R, Corollary 28.3.1][R], in every real inner product space; it is
`ConvexAnalysis.isMinOn_setOf_inner_le_iff_exists_multipliers` with each equation written as two
inequalities. -/
theorem isMinOn_setOf_inner_le_inner_eq_iff_exists_multipliers {ι : Type*} [Fintype ι]
    (hf : ConvexFun f) (a : κ → H) (β : κ → ℝ) (e : ι → H) (b : ι → ℝ) {x₀ : H}
    (hx₀ : x₀ ∈ algebraicRelativeInterior (effectiveDomain f)) (h₀ : ∀ k, ⟪a k, x₀⟫_ℝ ≤ β k)
    (h₀' : ∀ i, ⟪e i, x₀⟫_ℝ = b i) {x : H} (hx : ∀ k, ⟪a k, x⟫_ℝ ≤ β k)
    (hx' : ∀ i, ⟪e i, x⟫_ℝ = b i) (hbot : ⊥ < f x) :
    IsMinOn f {y | (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, ⟪e i, y⟫_ℝ = b i} x ↔
      ∃ (lam : κ → ℝ) (μ : ι → ℝ), (∀ k, 0 ≤ lam k) ∧ (∀ k, lam k * (⟪a k, x⟫_ℝ - β k) = 0) ∧
        -(∑ k, lam k • a k + ∑ i, μ i • e i) ∈ subdifferential f x := by
  constructor
  · intro hmin
    have hset : {y | (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, ⟪e i, y⟫_ℝ = b i} =
        {y | ∀ k, ⟪Sum.elim a (Sum.elim e fun i ↦ -e i) k, y⟫_ℝ ≤
          Sum.elim β (Sum.elim b fun i ↦ -b i) k} := by
      ext y
      simp only [mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, inner_neg_left,
        neg_le_neg_iff, ← forall_and, le_antisymm_iff]
    rw [hset, isMinOn_setOf_inner_le_iff_exists_multipliers hf _ _ hx₀
      (by rintro (k | i | i) <;> simp [h₀, h₀']) (by rintro (k | i | i) <;> simp [hx, hx'])
      hbot] at hmin
    obtain ⟨lam, hlam, hslack, hu⟩ := hmin
    refine ⟨fun k ↦ lam (.inl k), fun i ↦ lam (.inr (.inl i)) - lam (.inr (.inr i)),
      fun k ↦ hlam _, fun k ↦ hslack (.inl k), ?_⟩
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_neg, sub_smul,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← sub_eq_add_neg] using hu
  · rintro ⟨lam, μ, hlam, hslack, hu⟩
    refine isMinOn_of_mem_subdifferential_neg_mem_normalCone hu ⟨⟨hx, hx'⟩, fun y hy ↦ ?_⟩
    rw [neg_neg, inner_add_right, inner_sum, inner_sum]
    have h1 : ∑ i, ⟪y - x, μ i • e i⟫_ℝ = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [real_inner_smul_right, real_inner_comm, inner_sub_right, hy.2, hx', sub_self, mul_zero]
    rw [h1, add_zero]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    have h2 := mul_le_mul_of_nonneg_left (hy.1 k) (hlam k)
    have h3 := hslack k
    rw [real_inner_smul_right, real_inner_comm, inner_sub_right]
    linarith

/-- **Minimization over a polyhedron with normal cones**, more general than the polyhedral case of
[R, Theorem 27.4][R]: let `f : H → [-∞, ∞]` be convex, and let the polyhedron
`P = {y | ∀ k, ⟪a k, y⟫ ≤ β k}` contain a relative interior point of `dom f`. A point `x ∈ P` with
`f x > ⊥` minimizes `f` on `P` iff some `u ∈ ∂f x` has `-u ∈ N_P x`. In [R] the space is `ℝⁿ` and
`f` is proper. The multipliers are in
`ConvexAnalysis.isMinOn_setOf_inner_le_iff_exists_multipliers`. -/
theorem isMinOn_setOf_inner_le_iff_exists_neg_mem_normalCone (hf : ConvexFun f) (a : κ → H)
    (β : κ → ℝ) {x₀ : H} (hx₀ : x₀ ∈ algebraicRelativeInterior (effectiveDomain f))
    (h₀ : ∀ k, ⟪a k, x₀⟫_ℝ ≤ β k) {x : H} (hx : ∀ k, ⟪a k, x⟫_ℝ ≤ β k) (hbot : ⊥ < f x) :
    IsMinOn f {y | ∀ k, ⟪a k, y⟫_ℝ ≤ β k} x ↔
      ∃ u ∈ subdifferential f x, -u ∈ normalCone {y | ∀ k, ⟪a k, y⟫_ℝ ≤ β k} x := by
  refine ⟨fun hmin ↦ ?_, fun ⟨u, hu, hn⟩ ↦
    isMinOn_of_mem_subdifferential_neg_mem_normalCone hu hn⟩
  obtain ⟨lam, hlam, hslack, hu⟩ :=
    (isMinOn_setOf_inner_le_iff_exists_multipliers hf a β hx₀ h₀ hx hbot).1 hmin
  refine ⟨_, hu, ?_⟩
  rw [neg_neg, normalCone_polyhedron a β hx]
  exact ⟨lam, hlam, hslack, rfl⟩

/-- **Minimization over a polyhedral set with normal cones**, more general than the polyhedral case
of [R, Theorem 27.4][R]: `ConvexAnalysis.isMinOn_setOf_inner_le_iff_exists_neg_mem_normalCone` for a
polyhedral set `P` in a Hilbert space. -/
theorem isMinOn_iff_exists_neg_mem_normalCone_of_isPolyhedralSet [CompleteSpace H]
    (hf : ConvexFun f) {P : Set H} (hP : IsPolyhedralSet P)
    (h : (algebraicRelativeInterior (effectiveDomain f) ∩ P).Nonempty) {x : H} (hx : x ∈ P)
    (hbot : ⊥ < f x) :
    IsMinOn f P x ↔ ∃ u ∈ subdifferential f x, -u ∈ normalCone P x := by
  obtain ⟨n, a, β, rfl⟩ := hP.exists_inner
  obtain ⟨x₀, hx₀, h₀⟩ := h
  exact isMinOn_setOf_inner_le_iff_exists_neg_mem_normalCone hf a β hx₀ h₀ hx hbot

/-- **Minimization over a convex set with normal cones and relative interiors**, the case
`ri (dom f) ∩ ri C ≠ ∅` of [R, Theorem 27.4][R]: for a convex `f` on a finite-dimensional space and
a convex set `C`, a point `x ∈ C` with `f x > ⊥` minimizes `f` on `C` iff some `u ∈ ∂f x` has
`-u ∈ N_C x`. In [R] `f` is proper. The form for a continuity point of `f` in `C`, in every Hilbert
space, is `ConvexAnalysis.isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone`. -/
theorem isMinOn_iff_exists_neg_mem_normalCone_of_intrinsicInterior [FiniteDimensional ℝ H]
    (hf : ConvexFun f) (hC : Convex ℝ C)
    (h : (intrinsicInterior ℝ (effectiveDomain f) ∩ intrinsicInterior ℝ C).Nonempty) {x : H}
    (hx : x ∈ C) (hbot : ⊥ < f x) :
    IsMinOn f C x ↔ ∃ u ∈ subdifferential f x, -u ∈ normalCone C x := by
  refine ⟨fun hmin ↦ ?_, fun ⟨u, hu, hn⟩ ↦
    isMinOn_of_mem_subdifferential_neg_mem_normalCone hu hn⟩
  obtain ⟨x₀, hx₀, hx₀C⟩ := id h
  have hx₀' : f x ≤ f x₀ := isMinOn_iff.1 hmin x₀ (intrinsicInterior_subset hx₀C)
  have hfb : ∀ y, f y ≠ ⊥ := fun y hy ↦ (hbot.trans_le hx₀').ne'
    (hf.eq_bot_of_mem_algebraicRelativeInterior hy
      (Convex.intrinsicInterior_subset_algebraicRelativeInterior hf.convex_effectiveDomain hx₀))
  have hfx : (f + convexIndicator C) x = f x := by simp [hx]
  have h0 : (0 : H) ∈ subdifferential (f + convexIndicator C) x := by
    rw [mem_subdifferential, hasSubgradientAt_zero_iff, mem_effectiveDomain, hfx]
    refine ⟨hx₀'.trans_lt (intrinsicInterior_subset hx₀), hbot, isMinOn_iff.2 fun y _ ↦ ?_⟩
    rw [hfx]
    by_cases hy : y ∈ C
    · simpa [hy] using isMinOn_iff.1 hmin y hy
    · simp [hy, EReal.add_top_of_ne_bot (hfb y)]
  rw [subdifferential_add_of_intrinsicInterior hf (convexFun_convexIndicator_iff.2 hC)
    (by rwa [effectiveDomain_convexIndicator]), subdifferential_convexIndicator] at h0
  obtain ⟨u, hu, v, hv, huv⟩ := h0
  exact ⟨u, hu, by rwa [neg_eq_of_add_eq_zero_right huv]⟩

/-! ### Sum rules and normal cones of intersections -/

/-- **Sum rule with the indicator function of a polyhedron**, without an interior point: for a
convex `f : H → [-∞, ∞]` and a polyhedron `P = {y | ∀ k, ⟪a k, y⟫ ≤ β k}` that contains a relative
interior point of `dom f`, `∂(f + ι_P) x = ∂f x + N_P x` for every `x`, in every real inner product
space. In a Hilbert space it is a special case of
`ConvexAnalysis.subdifferential_add_of_isPolyhedralFun`; for `N_P x` see
`ConvexAnalysis.normalCone_polyhedron`. -/
theorem subdifferential_add_convexIndicator_setOf_inner_le (hf : ConvexFun f)
    (a : κ → H) (β : κ → ℝ) {x₀ : H} (hx₀ : x₀ ∈ algebraicRelativeInterior (effectiveDomain f))
    (h₀ : ∀ k, ⟪a k, x₀⟫_ℝ ≤ β k) (x : H) :
    subdifferential (f + convexIndicator {y | ∀ k, ⟪a k, y⟫_ℝ ≤ β k}) x =
      subdifferential f x + normalCone {y | ∀ k, ⟪a k, y⟫_ℝ ≤ β k} x := by
  set P := {y | ∀ k, ⟪a k, y⟫_ℝ ≤ β k}
  refine Subset.antisymm (fun u hu ↦ ?_) (subdifferential_convexIndicator P x ▸
    subset_subdifferential_add f (convexIndicator P) x)
  -- `x` minimizes `f - ⟪·, u⟫` over `P`
  have h1 : ⊥ < f x + convexIndicator P x := hu.bot_lt
  have hbot : ⊥ < f x := (EReal.bot_lt_add_iff.1 h1).1
  have hx : x ∈ P := by
    by_contra h
    have h1 : f x + convexIndicator P x < ⊤ := hu.1
    simp [convexIndicator_of_notMem h, EReal.add_top_of_ne_bot hbot.ne'] at h1
  have h0 : HasSubgradientAt (fun y ↦ (f + convexIndicator P) y + ((⟪-u, y⟫_ℝ : ℝ) : EReal)) 0 x :=
    hasSubgradientAt_add_inner_iff.2 (by simpa using hu)
  have hmin : IsMinOn (fun y ↦ f y + ((⟪-u, y⟫_ℝ : ℝ) : EReal)) P x := isMinOn_iff.2 fun y hy ↦ by
    simpa [convexIndicator_of_mem hx, convexIndicator_of_mem hy] using
      isMinOn_iff.1 (hasSubgradientAt_zero_iff.1 h0).2.2 y (mem_univ y)
  obtain ⟨v, hv, hn⟩ := (isMinOn_setOf_inner_le_iff_exists_neg_mem_normalCone
    (hf.add_inner (-u)) a β (by rwa [effectiveDomain_add_inner]) h₀ hx
    (EReal.bot_lt_add_iff.2 ⟨hbot, EReal.bot_lt_coe _⟩)).1 hmin
  exact ⟨v - -u, hasSubgradientAt_add_inner_iff.1 hv, -v, hn, by simp⟩

/-- **Sum rule with the indicator function of a polyhedral set**: `∂(f + ι_P) x = ∂f x + N_P x` for
every `x` if the polyhedral set `P` in a Hilbert space contains a relative interior point of the
domain of the convex function `f`, see
`ConvexAnalysis.subdifferential_add_convexIndicator_setOf_inner_le`. -/
theorem subdifferential_add_convexIndicator_of_isPolyhedralSet [CompleteSpace H]
    (hf : ConvexFun f) {P : Set H} (hP : IsPolyhedralSet P)
    (h : (algebraicRelativeInterior (effectiveDomain f) ∩ P).Nonempty) (x : H) :
    subdifferential (f + convexIndicator P) x = subdifferential f x + normalCone P x := by
  obtain ⟨n, a, β, rfl⟩ := hP.exists_inner
  obtain ⟨x₀, hx₀, h₀⟩ := h
  exact subdifferential_add_convexIndicator_setOf_inner_le hf a β hx₀ h₀ x

/-- **Normal cone of the intersection with a polyhedron**, more general than the case of two sets,
one of them polyhedral, in [R, Corollary 23.8.1][R]: if the polyhedron
`P = {y | ∀ k, ⟪a k, y⟫ ≤ β k}` contains a relative interior point of the convex set `C`, then
`N_{C ∩ P} x = N_C x + N_P x` for every `x`. For `N_P x` see `ConvexAnalysis.normalCone_polyhedron`.
In [R] the space is `ℝⁿ`. -/
theorem normalCone_inter_setOf_inner_le (hC : Convex ℝ C) (a : κ → H) (β : κ → ℝ)
    {x₀ : H} (hx₀ : x₀ ∈ algebraicRelativeInterior C) (h₀ : ∀ k, ⟪a k, x₀⟫_ℝ ≤ β k) (x : H) :
    normalCone (C ∩ {y | ∀ k, ⟪a k, y⟫_ℝ ≤ β k}) x =
      normalCone C x + normalCone {y | ∀ k, ⟪a k, y⟫_ℝ ≤ β k} x := by
  rw [← subdifferential_convexIndicator, convexIndicator_inter,
    subdifferential_add_convexIndicator_setOf_inner_le (convexFun_convexIndicator_iff.2 hC) a β
      (by rwa [effectiveDomain_convexIndicator]) h₀, subdifferential_convexIndicator]

/-- **Normal cone of the intersection of a convex and a polyhedral set**, more general than the case
of two sets, one of them polyhedral, in [R, Corollary 23.8.1][R]: `N_{C ∩ P} x = N_C x + N_P x` for
every `x` if the polyhedral set `P` in a Hilbert space contains a relative interior point of the
convex set `C`. -/
theorem normalCone_inter_of_isPolyhedralSet [CompleteSpace H] (hC : Convex ℝ C) {P : Set H}
    (hP : IsPolyhedralSet P) (h : (algebraicRelativeInterior C ∩ P).Nonempty) (x : H) :
    normalCone (C ∩ P) x = normalCone C x + normalCone P x := by
  obtain ⟨n, a, β, rfl⟩ := hP.exists_inner
  obtain ⟨x₀, hx₀, h₀⟩ := h
  exact normalCone_inter_setOf_inner_le hC a β hx₀ h₀ x

/-- **Normal cone of the intersection of two polyhedral sets**, more general than this case of
[R, Corollary 23.8.1][R]: `N_{P ∩ Q} x = N_P x + N_Q x` for every `x` if the polyhedral sets `P` and
`Q` in a Hilbert space have a common point. -/
theorem normalCone_inter_of_isPolyhedralSet_of_isPolyhedralSet [CompleteSpace H] {P Q : Set H}
    (hP : IsPolyhedralSet P) (hQ : IsPolyhedralSet Q) (h : (P ∩ Q).Nonempty) (x : H) :
    normalCone (P ∩ Q) x = normalCone P x + normalCone Q x := by
  simp only [← subdifferential_convexIndicator, convexIndicator_inter]
  exact subdifferential_add_of_isPolyhedralFun_of_isPolyhedralFun hP.isPolyhedralFun_convexIndicator
    hQ.isPolyhedralFun_convexIndicator (by simpa only [effectiveDomain_convexIndicator] using h) x

/-- **Normal cone of the intersection of two convex sets**, the case of two sets without polyhedral
ones in [R, Corollary 23.8.1][R]: `N_{C ∩ D} x = N_C x + N_D x` for every `x` if the relative
interiors of the convex sets `C` and `D` in a finite-dimensional space meet. -/
theorem normalCone_inter_of_intrinsicInterior [FiniteDimensional ℝ H] {D : Set H}
    (hC : Convex ℝ C) (hD : Convex ℝ D)
    (h : (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D).Nonempty) (x : H) :
    normalCone (C ∩ D) x = normalCone C x + normalCone D x := by
  simp only [← subdifferential_convexIndicator, convexIndicator_inter]
  exact subdifferential_add_of_intrinsicInterior (convexFun_convexIndicator_iff.2 hC)
    (convexFun_convexIndicator_iff.2 hD) (by simpa only [effectiveDomain_convexIndicator] using h) x

/-- **Normal cone of a finite intersection** [R, Corollary 23.8.1][R]: let `C i`, `i ∈ s`, be
finitely many convex sets in a finite-dimensional space, and let a point `x₀` lie in each polyhedral
`C i` and in the relative interior of every other `C i`. Then `N_{⋂ C i} x = ∑ N_{C i} x` for every
`x`. -/
theorem normalCone_biInter_of_isPolyhedralSet_or_mem_intrinsicInterior [FiniteDimensional ℝ H]
    {ι : Type*} {s : Finset ι} {C : ι → Set H} (hC : ∀ i ∈ s, Convex ℝ (C i)) {x₀ : H}
    (hx₀ : ∀ i ∈ s, IsPolyhedralSet (C i) ∧ x₀ ∈ C i ∨
      x₀ ∈ intrinsicInterior ℝ (C i)) (x : H) :
    normalCone (⋂ i ∈ s, C i) x = ∑ i ∈ s, normalCone (C i) x := by
  have e : convexIndicator (⋂ i ∈ s, C i) = ∑ i ∈ s, convexIndicator (C i) := by
    classical
    clear hC hx₀
    induction s using Finset.induction_on with
    | empty => ext; simp
    | insert i s hi ih =>
      rw [Finset.set_biInter_insert, convexIndicator_inter, ih, Finset.sum_insert hi]
  rw [← subdifferential_convexIndicator, e,
    subdifferential_sum_of_isPolyhedralFun_or_mem_intrinsicInterior
      (fun i hi ↦ convexFun_convexIndicator_iff.2 (hC i hi)) (x₀ := x₀)
      (by simpa only [effectiveDomain_convexIndicator, isPolyhedralFun_convexIndicator_iff]
        using hx₀)]
  simp only [subdifferential_convexIndicator]

end Optimality

/-! ### Sharpness -/

section Counterexample

/-- The plane `ℝ²` as a Euclidean space. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **A common point of the domains is not enough if only one function is polyhedral**: in `ℝ²`,
the indicator functions `f` of the closed unit disk around `(0, 1)` and `g` of the axis `ξ₂ = 0` are
proper, convex and lower semicontinuous, `g` is polyhedral, and `0 ∈ dom f ∩ dom g`, but
`∂(f + g) 0 = ℝ²` while `∂f 0 + ∂g 0` does not contain `(1, 0)`. The disk meets the axis only in the
boundary point `0`. So the relative interior in
`ConvexAnalysis.subdifferential_add_of_isPolyhedralFun` cannot be replaced by the domain. For two
sets that are not polyhedral compare [BC, Example 16.51][BC], with two disks that touch in one
point. -/
theorem exists_isPolyhedralFun_subdifferential_add_ne :
    ∃ f g : ℝ² → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧ IsPolyhedralFun g ∧
      (0 : ℝ²) ∈ effectiveDomain f ∩ effectiveDomain g ∧ subdifferential (f + g) 0 = univ ∧
      EuclideanSpace.single 0 1 ∉ subdifferential f 0 + subdifferential g 0 := by
  set B : Set ℝ² := Metric.closedBall (EuclideanSpace.single 1 1) 1
  set D : Set ℝ² := {v | (∀ j : Empty, (0 : ℝ² →L[ℝ] ℝ) v ≤ 0) ∧
    ∀ _ : Unit, (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ) v = 0}
  have hB : ∀ v : ℝ², v ∈ B ↔ v 0 ^ 2 + (v 1 - 1) ^ 2 ≤ 1 := fun v ↦ by
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_one]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hD : ∀ v : ℝ², v ∈ D ↔ v 1 = 0 := fun v ↦ by simp [D]
  have hin : ∀ v w : ℝ², ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := fun v w ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have h0B : (0 : ℝ²) ∈ B := (hB 0).2 (by simp)
  have h0D : (0 : ℝ²) ∈ D := (hD 0).2 (by simp)
  refine ⟨convexIndicator B, convexIndicator D,
    convexFun_convexIndicator_iff.2 (convex_closedBall _ _),
    lowerSemicontinuous_convexIndicator_iff.2 Metric.isClosed_closedBall,
    isProper_convexIndicator_iff.2 ⟨0, h0B⟩,
    isPolyhedralFun_convexIndicator_of_eq _ _ _ _, by simp [h0B, h0D], ?_, ?_⟩
  · -- the intersection is `{0}`
    rw [← convexIndicator_inter, subdifferential_convexIndicator]
    refine eq_univ_of_forall fun u ↦ ⟨⟨h0B, h0D⟩, fun y hy ↦ ?_⟩
    have h1 := (hB y).1 hy.1
    have h2 := (hD y).1 hy.2
    have h3 : y 0 = 0 := by
      rw [h2] at h1
      nlinarith
    rw [sub_zero, hin, h2, h3]
    simp
  · rw [subdifferential_convexIndicator, subdifferential_convexIndicator]
    rintro ⟨u, hu, v, hv, huv⟩
    -- `v` is vertical
    have hv0 : v 0 ≤ 0 := by
      have := hv.2 (EuclideanSpace.single 0 1) ((hD _).2 (by simp))
      simpa [hin] using this
    have hu0 : 1 ≤ u 0 := by
      have : u 0 + v 0 = 1 := by simpa using congrArg (fun z : ℝ² ↦ z 0) huv
      linarith
    -- but some point of the disk has a positive product with `u`
    set k : ℝ := 1 / (1 + |u 1|)
    have hk : 0 < k := by positivity
    have hku : 0 < 1 + k * u 1 := by
      have h1 : k * (1 + |u 1|) = 1 := by
        simp only [k]
        field_simp
      nlinarith [neg_abs_le (u 1), mul_le_mul_of_nonneg_left (neg_abs_le (u 1)) hk.le]
    have h1 := hu.2 (!₂[2 * k / (1 + k ^ 2), 2 * k ^ 2 / (1 + k ^ 2)]) ((hB _).2 (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine le_of_eq ?_
      field_simp
      ring))
    rw [sub_zero, hin] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have h2 : 0 < 2 * k / (1 + k ^ 2) * (1 + k * u 1) := by positivity
    have h3 : 2 * k / (1 + k ^ 2) * (1 + k * u 1) =
        2 * k / (1 + k ^ 2) * 1 + 2 * k ^ 2 / (1 + k ^ 2) * u 1 := by ring
    have h4 : 2 * k / (1 + k ^ 2) * 1 ≤ 2 * k / (1 + k ^ 2) * u 0 :=
      mul_le_mul_of_nonneg_left hu0 (by positivity)
    linarith

end Counterexample

end ConvexAnalysis
