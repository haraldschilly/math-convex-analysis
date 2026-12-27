/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.PolyhedralImage
public import ConvexAnalysis.ConjugateCalculus
public import ConvexAnalysis.FenchelMoreau
public import ConvexAnalysis.Polar
import ConvexAnalysis.LinearProgramming

/-!
# Conjugates and local structure of polyhedral functions

In finite dimension the conjugate of a polyhedral function is polyhedral, and so are support
functions and polars of polyhedral sets. In a neighborhood of a point `x` of its domain a polyhedral
function is equal to `P x` plus its directional derivative, and its subdifferential is given by the
active inequalities.

## Main statements

* `ConvexAnalysis.IsPolyhedralFun.exists_generators`,
  `ConvexAnalysis.isPolyhedralFun_of_generators`: **polyhedral functions in terms of generators**
  [R, Corollary 19.1.2][R].
* `ConvexAnalysis.IsPolyhedralFun.fenchelConjugate`: **the conjugate of a polyhedral function is
  polyhedral** [R, Theorem 19.2][R]; `ConvexAnalysis.isPolyhedralFun_fenchelConjugate_iff`: the
  equivalence for closed proper convex functions.
* `ConvexAnalysis.isPolyhedralFun_supportFunction_iff` [R, Corollary 19.2.1][R] and
  `ConvexAnalysis.IsPolyhedralSet.polar` [R, Corollary 19.2.2][R]: support functions and polars;
  `ConvexAnalysis.supportFunction_convexHull_add_hull`: the support function of `conv V + cone U`.
* `ConvexAnalysis.subdifferential_eq_convexHull_add_hull`: **`∂P x` is the convex hull of the active
  slopes plus the cone of the active constraints**, in every inner product space.
* `ConvexAnalysis.IsPolyhedralFun.eventually_add_eq_add_supportFunction`: **`P (x + y)` is equal to
  `P x` plus the support function of `∂P x` at `y`, for all `y` near `0`**;
  `ConvexAnalysis.IsPolyhedralFun.eventually_inv_mul_sub_eq_supportFunction`,
  `ConvexAnalysis.IsPolyhedralFun.tendsto_inv_mul_sub`,
  `ConvexAnalysis.IsPolyhedralFun.supportFunction_subdifferential`,
  `ConvexAnalysis.IsPolyhedralFun.isPolyhedralSet_subdifferential`: **directional derivatives and
  subdifferentials of polyhedral functions** [R, Theorem 23.10][R].

## Implementation notes

*Conjugates.* If `epi P = conv V + cone U`, then `P* u ≤ s` means that the linear functional
`(x, t) ↦ ⟪x, u⟫ - t` is at most `s` on `V` and at most `0` on `U`. This is the form of
`ConvexAnalysis.IsPolyhedralFun`, in every dimension
(`ConvexAnalysis.isPolyhedralFun_fenchelConjugate_of_epigraph_eq`). Finite dimension enters only
through the theorem of Minkowski and Weyl, which gives the generators. It is needed: the conjugate
of `0` is the indicator function of a point
(`ConvexAnalysis.isPolyhedralFun_fenchelConjugate_zero_iff`). In infinite dimension the domain of
the conjugate lies in a subspace of finite dimension; [Luan–Yao–Yen, Theorem 4.12][LuanYaoYen2018]
describes such conjugates with a wider notion of polyhedral function, which is not used here. The
conjugate of the constant `⊤` is `⊥`, so the domain has to be nonempty.

*Directional derivatives.* The library has no separate definition of the directional derivative of
an `EReal`-valued function. The results are stated for the quotient `(P (x + t v) - P x) / t`,
written as in `ConvexAnalysis.Recession`, and for the support function of `∂P x`.

*Relation to other work.* The formula for `∂P x` and the polyhedral directional derivative are known
in locally convex spaces ([Luan–Yao–Yen, Theorems 3.9 and 4.14][LuanYaoYen2018]). PaperLib has
results on conjugates and subdifferentials of polyhedral functions, among them the exact formula for
`(h ∘ K)*`; the conjugate of a polyhedral function as a polyhedral function was not found there.
ReasBook has results of [R, Sections 19 and 23][R] on `Fin n → ℝ`. Nothing is adapted. Mathlib has
no conjugates of extended-valued functions (2026-12-27).

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Sections 19, 23.
* [N. N. Luan, J.-C. Yao, N. D. Yen, *On some generalized polyhedral convex
  constructions*][LuanYaoYen2018], Numer. Funct. Anal. Optim. 39 (2018), 537–570.

## Tags

polyhedral function, Fenchel conjugate, support function, polar set, subdifferential, directional
derivative, active constraints
-/

public section

open Set Filter Topology Module
open scoped Pointwise InnerProductSpace

namespace ConvexAnalysis

/-! ### Generators -/

section Generators

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear functional is at most `t` on `conv V + cone U` iff it is at most `t` on `V` and at most
`0` on `U`, for `V ≠ ∅`. The sets need not be finite. -/
theorem forall_mem_convexHull_add_hull_le_iff {V U : Set E} (hV : V.Nonempty) (ℓ : E →ₗ[ℝ] ℝ)
    (t : ℝ) : (∀ x ∈ convexHull ℝ V + (PointedCone.hull ℝ U : Set E), ℓ x ≤ t) ↔
      (∀ v ∈ V, ℓ v ≤ t) ∧ ∀ u ∈ U, ℓ u ≤ 0 := by
  constructor
  · intro h
    refine ⟨fun v hv ↦ h v (convexHull_subset_convexHull_add_hull V U (subset_convexHull ℝ V hv)),
      fun u hu ↦ ?_⟩
    obtain ⟨v, hv⟩ := hV
    by_contra! hpos
    -- `v + c u` violates the bound for large `c`
    have hc : 0 ≤ (|t - ℓ v| + 1) / ℓ u := by positivity
    have := h (v + ((|t - ℓ v| + 1) / ℓ u) • u) ⟨v, subset_convexHull ℝ V hv, _,
      (PointedCone.hull ℝ U).smul_mem hc (PointedCone.subset_hull hu), rfl⟩
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
    linarith [le_abs_self (t - ℓ v)]
  · rintro ⟨h1, h2⟩ _ ⟨v, hv, u, hu, rfl⟩
    have hv' : ℓ v ≤ t := convexHull_min (fun v hv ↦ h1 v hv) (convex_halfSpace_le ℓ.isLinear t) hv
    have hu' : ℓ u ≤ 0 := by
      induction hu using Submodule.span_induction with
      | mem x hx => exact h2 x hx
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; linarith
      | smul c x _ hx =>
        change ℓ ((c : ℝ) • x) ≤ 0
        rw [map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos c.2 hx
    rw [map_add]
    linarith

end Algebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → EReal}

/-- **A polyhedral function in terms of generators**, part of [R, Corollary 19.1.2][R]: in finite
dimension a polyhedral function `P` has finitely many pairs `(a i, α i)` and `(b j, β j)` such that
`P x ≤ t` iff `x = ∑ r i a i + ∑ s j b j` with `r, s ≥ 0`, `∑ r i = 1` and
`∑ r i α i + ∑ s j β j ≤ t`. So `P x` is the least value of `∑ r i α i + ∑ s j β j` over these
representations of `x`. For `P = ⊤` there are no pairs `(a i, α i)`. The converse is
`ConvexAnalysis.isPolyhedralFun_of_generators`. Finite dimension is needed: the function `0` has no
such representation in infinite dimension. -/
theorem IsPolyhedralFun.exists_generators [FiniteDimensional ℝ E] (hP : IsPolyhedralFun P) :
    ∃ (k m : ℕ) (a : Fin k → E) (α : Fin k → ℝ) (b : Fin m → E) (β : Fin m → ℝ),
      ∀ (x : E) (t : ℝ), P x ≤ t ↔ ∃ (r : Fin k → ℝ) (s : Fin m → ℝ), (∀ i, 0 ≤ r i) ∧
        (∀ j, 0 ≤ s j) ∧ ∑ i, r i = 1 ∧ ∑ i, r i • a i + ∑ j, s j • b j = x ∧
          ∑ i, r i * α i + ∑ j, s j * β j ≤ t := by
  obtain ⟨V, U, h⟩ := hP.isPolyhedralSet_epigraph.exists_finset
  have hV : (V : Set (E × ℝ)) = range fun i ↦ (V.equivFin.symm i : E × ℝ) := by
    rw [range_comp' Subtype.val, V.equivFin.symm.range_eq_univ, image_univ, Subtype.range_coe]
  have hU : (U : Set (E × ℝ)) = range fun i ↦ (U.equivFin.symm i : E × ℝ) := by
    rw [range_comp' Subtype.val, U.equivFin.symm.range_eq_univ, image_univ, Subtype.range_coe]
  refine ⟨V.card, U.card, fun i ↦ (V.equivFin.symm i).1.1, fun i ↦ (V.equivFin.symm i).1.2,
    fun i ↦ (U.equivFin.symm i).1.1, fun i ↦ (U.equivFin.symm i).1.2, fun x t ↦ ?_⟩
  have key : ∀ t : ℝ, P x ≤ t ↔ _ := fun t ↦ Set.ext_iff.1 h (x, t)
  rw [hV, hU, coe_hull_range_eq] at key
  constructor
  · intro hx
    obtain ⟨v, hv, u, ⟨s, hs, rfl⟩, hvu⟩ := (key t).1 hx
    obtain ⟨r, hr, hr1, rfl⟩ := mem_convexHull_range_iff_exists_sum_smul.1 hv
    refine ⟨r, s, hr, hs, hr1, ?_, le_of_eq ?_⟩
    · simpa [Prod.fst_sum] using congrArg Prod.fst hvu
    · simpa [Prod.snd_sum] using congrArg Prod.snd hvu
  · rintro ⟨r, s, hr, hs, hr1, hx, ht⟩
    refine le_trans ((key _).2 ⟨_, mem_convexHull_range_iff_exists_sum_smul.2 ⟨r, hr, hr1, rfl⟩, _,
      ⟨s, hs, rfl⟩, ?_⟩) (EReal.coe_le_coe_iff.2 ht)
    ext
    · simpa [Prod.fst_sum] using hx
    · simp [Prod.snd_sum]

/-- A function given by finitely many generators as in
`ConvexAnalysis.isPolyhedralFun_of_generators` has a polyhedral epigraph; it may take the value
`⊥`. -/
theorem isPolyhedralSet_epigraph_of_generators [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (a : ι → E) (α : ι → ℝ) (b : κ → E) (β : κ → ℝ)
    (h : ∀ (x : E) (t : ℝ), P x ≤ t ↔ ∃ (r : ι → ℝ) (s : κ → ℝ), (∀ i, 0 ≤ r i) ∧
      (∀ j, 0 ≤ s j) ∧ ∑ i, r i = 1 ∧ ∑ i, r i • a i + ∑ j, s j • b j = x ∧
        ∑ i, r i * α i + ∑ j, s j * β j ≤ t) : IsPolyhedralSet (epigraph P) := by
  -- the epigraph has the additional direction `(0, 1)`
  convert isPolyhedralSet_convexHull_add_hull (finite_range fun i ↦ (a i, α i))
    (finite_range fun j : Option κ ↦ j.elim ((0 : E), (1 : ℝ)) fun j ↦ (b j, β j)) using 1
  rw [coe_hull_range_eq]
  ext ⟨x, t⟩
  rw [mem_epigraph, h]
  constructor
  · rintro ⟨r, s, hr, hs, hr1, rfl, ht⟩
    refine ⟨_, mem_convexHull_range_iff_exists_sum_smul.2 ⟨r, hr, hr1, rfl⟩, _,
      ⟨fun j ↦ j.elim (t - (∑ i, r i * α i + ∑ j, s j * β j)) s, ?_, rfl⟩, ?_⟩
    · rintro (_ | j)
      · exact sub_nonneg.2 ht
      · exact hs j
    · ext
      · simp [Fintype.sum_option, Prod.fst_sum]
      · simp only [Fintype.sum_option, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
          Option.elim_none, Option.elim_some, mul_one]
        ring
  · rintro ⟨v, hv, u, ⟨s, hs, rfl⟩, hvu⟩
    obtain ⟨r, hr, hr1, rfl⟩ := mem_convexHull_range_iff_exists_sum_smul.1 hv
    have h1 := congrArg Prod.fst hvu
    have h2 := congrArg Prod.snd hvu
    simp only [Fintype.sum_option, Prod.fst_sum, Prod.snd_sum, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Option.elim_none, Option.elim_some, smul_zero, zero_add,
      smul_eq_mul, mul_one] at h1 h2
    exact ⟨r, fun j ↦ s (some j), hr, fun j ↦ hs _, hr1, h1, by linarith [hs none]⟩

/-- **Functions given by finitely many generators are polyhedral**, the converse half of
[R, Corollary 19.1.2][R]: if `P x ≤ t` iff `x = ∑ r i a i + ∑ s j b j` with `r, s ≥ 0`, `∑ r i = 1`
and `∑ r i α i + ∑ s j β j ≤ t`, and `P` does not take the value `⊥`, then `P` is polyhedral. The
space has finite dimension: in infinite dimension the indicator function of a point, with the
generator `(0, 0)`, is not polyhedral. -/
theorem isPolyhedralFun_of_generators [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → E) (α : ι → ℝ) (b : κ → E) (β : κ → ℝ) (hbot : ∀ x, P x ≠ ⊥)
    (h : ∀ (x : E) (t : ℝ), P x ≤ t ↔ ∃ (r : ι → ℝ) (s : κ → ℝ), (∀ i, 0 ≤ r i) ∧
      (∀ j, 0 ≤ s j) ∧ ∑ i, r i = 1 ∧ ∑ i, r i • a i + ∑ j, s j • b j = x ∧
        ∑ i, r i * α i + ∑ j, s j * β j ≤ t) : IsPolyhedralFun P := by
  exact (isPolyhedralFun_iff_isPolyhedralSet_epigraph fun x ↦ bot_lt_iff_ne_bot.2 (hbot x)).2
    (isPolyhedralSet_epigraph_of_generators a α b β h)

end Generators

/-! ### Conjugates and support functions -/

section Conjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : H → EReal} {C : Set H}

/-- **The support function of `conv V + cone U`** is the support function of `V` plus the indicator
function of the polar cone of `U`, for all sets `V` and `U`, in every dimension. For `V = ∅` both
sides are `⊥`. -/
theorem supportFunction_convexHull_add_hull (V U : Set H) :
    supportFunction (convexHull ℝ V + (PointedCone.hull ℝ U : Set H)) =
      fun u ↦ supportFunction V u + convexIndicator (polarCone U : Set H) u := by
  funext u
  have h : supportFunction (convexHull ℝ V) = supportFunction V := by
    refine le_antisymm ?_ (supportFunction_mono (subset_convexHull ℝ V))
    rw [← supportFunction_closedConvexHull V]
    exact supportFunction_mono (convexHull_subset_closedConvexHull)
  rw [supportFunction_add, h, supportFunction_eq_convexIndicator_polarCone ⟨0, zero_mem _⟩
    fun c hc y hy ↦ (PointedCone.hull ℝ U).smul_mem hc.le hy, polarCone_hull]

/-- If the epigraph of `P` is `conv V + cone U` with `V ≠ ∅`, then the epigraph of `P*` is given by
one inequality for each generator. The sets need not be finite. -/
private theorem fenchelConjugate_le_coe_iff_of_epigraph_eq {V U : Set (H × ℝ)} (hV : V.Nonempty)
    (h : epigraph P = convexHull ℝ V + (PointedCone.hull ℝ U : Set (H × ℝ))) (u : H) (s : ℝ) :
    fenchelConjugate P u ≤ s ↔ (∀ v ∈ V, ⟪v.1, u⟫_ℝ - v.2 ≤ s) ∧
      ∀ w ∈ U, ⟪w.1, u⟫_ℝ - w.2 ≤ 0 := by
  set ℓ : H × ℝ →ₗ[ℝ] ℝ := (innerₗ H u).comp (.fst ℝ H ℝ) - .snd ℝ H ℝ
  have hℓ : ∀ p : H × ℝ, ℓ p = ⟪p.1, u⟫_ℝ - p.2 := fun p ↦ by simp [ℓ, real_inner_comm]
  simp only [← hℓ]
  rw [← forall_mem_convexHull_add_hull_le_iff hV, ← h, fenchelConjugate_le_iff]
  constructor
  · rintro hs ⟨x, t⟩ hx
    have := (EReal.sub_le_sub le_rfl (mem_epigraph.1 hx)).trans (hs x)
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at this
    rwa [hℓ]
  · intro hs x
    rw [ereal_sub_le_comm, ← EReal.coe_sub]
    refine EReal.le_of_forall_lt_iff_le.1 fun t ht ↦ ?_
    have := hs (x, t) (mem_epigraph.2 ht.le)
    rw [hℓ] at this
    exact EReal.coe_le_coe_iff.2 (by linarith)

/-- **The conjugate of a function with finitely generated epigraph is polyhedral**, in every inner
product space: if `epi P = conv V + cone U` with finite sets `V ≠ ∅` and `U`, then `P*` is the
maximum of the affine functions `⟪v, ·⟫ - α` for `(v, α) ∈ V` on the polyhedron given by
`⟪w, ·⟫ ≤ β` for `(w, β) ∈ U`. This is the step behind [R, Theorem 19.2][R]
(`ConvexAnalysis.IsPolyhedralFun.fenchelConjugate`) that does not need finite dimension. -/
theorem isPolyhedralFun_fenchelConjugate_of_epigraph_eq {V U : Set (H × ℝ)} (hV : V.Finite)
    (hU : U.Finite) (hne : V.Nonempty)
    (h : epigraph P = convexHull ℝ V + (PointedCone.hull ℝ U : Set (H × ℝ))) :
    IsPolyhedralFun (fenchelConjugate P) := by
  have := hV.to_subtype
  have := hU.to_subtype
  have := hne.to_subtype
  refine .of_finite (fun v : V ↦ innerSL ℝ v.1.1) (fun v ↦ v.1.2) (fun w : U ↦ innerSL ℝ w.1.1)
    (fun w ↦ w.1.2) fun u s ↦ ?_
  simp [fenchelConjugate_le_coe_iff_of_epigraph_eq hne h]

/-- The conjugate of a function with polyhedral epigraph and nonempty domain is polyhedral, in
finite dimension. The function may take the value `⊥`; then the conjugate is `⊤`. -/
theorem isPolyhedralFun_fenchelConjugate_of_isPolyhedralSet_epigraph [FiniteDimensional ℝ H]
    (hP : IsPolyhedralSet (epigraph P)) (hne : (effectiveDomain P).Nonempty) :
    IsPolyhedralFun (fenchelConjugate P) := by
  obtain ⟨V, U, h⟩ := hP.exists_finset
  refine isPolyhedralFun_fenchelConjugate_of_epigraph_eq V.finite_toSet U.finite_toSet ?_ h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨t, ht⟩ := mem_effectiveDomain_iff_exists_le.1 hx
  have : (epigraph P).Nonempty := ⟨(x, t), ht⟩
  rw [h] at this
  exact convexHull_nonempty_iff.1 this.of_add_left

/-- **The conjugate of a polyhedral function is polyhedral** [R, Theorem 19.2][R], for functions
other than the constant `⊤`, whose conjugate is `⊥`. Finite dimension is needed, by
`ConvexAnalysis.isPolyhedralFun_fenchelConjugate_zero_iff`. -/
theorem IsPolyhedralFun.fenchelConjugate [FiniteDimensional ℝ H] (hP : IsPolyhedralFun P)
    (hne : (effectiveDomain P).Nonempty) : IsPolyhedralFun (fenchelConjugate P) :=
  isPolyhedralFun_fenchelConjugate_of_isPolyhedralSet_epigraph hP.isPolyhedralSet_epigraph hne

/-- **A closed convex function is polyhedral iff its conjugate is**, by [R, Theorem 19.2][R] for `P`
and for `P*`: for a proper, convex and lower semicontinuous `P` on a finite-dimensional space. -/
theorem isPolyhedralFun_fenchelConjugate_iff [FiniteDimensional ℝ H] (hP : ConvexFun P)
    (hlsc : LowerSemicontinuous P) (hproper : IsProper P) :
    IsPolyhedralFun (ConvexAnalysis.fenchelConjugate P) ↔ IsPolyhedralFun P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.fenchelConjugate hproper.2⟩
  have e := hP.fenchelConjugate_fenchelConjugate_eq hlsc fun x ↦ (hproper.1 x).ne'
  rw [← e]
  refine h.fenchelConjugate ?_
  by_contra hne
  obtain ⟨x, hx⟩ := hproper.2
  have htop : ConvexAnalysis.fenchelConjugate P = ⊤ := funext fun u ↦ by
    by_contra hu
    exact hne ⟨u, lt_top_iff_ne_top.2 hu⟩
  have := hproper.1 x
  rw [← e, htop, fenchelConjugate_top] at this
  exact lt_irrefl _ this

/-- Conjugates of polyhedral functions need finite dimension: the function `0` is polyhedral, and
its conjugate, the indicator function of `{0}`, is polyhedral only in finite dimension. -/
theorem isPolyhedralFun_fenchelConjugate_zero_iff :
    IsPolyhedralFun (ConvexAnalysis.fenchelConjugate (0 : H → EReal)) ↔
      FiniteDimensional ℝ H := by
  have h : ConvexAnalysis.fenchelConjugate (0 : H → EReal) = convexIndicator {0} := by
    have h0 : (0 : H → EReal) = convexIndicator ((⊤ : Submodule ℝ H) : Set H) := by
      ext u
      simp [convexIndicator]
    rw [h0, fenchelConjugate_convexIndicator_eq_convexIndicator_polarCone ⟨0, zero_mem _⟩
      fun c _ y hy ↦ Submodule.smul_mem _ c hy, coe_polarCone_submodule]
    simp
  rw [h, isPolyhedralFun_convexIndicator_iff, isPolyhedralSet_singleton_iff]

/-- **The support function of a nonempty polyhedral set is polyhedral**, part of
[R, Corollary 19.2.1][R], in finite dimension. -/
theorem IsPolyhedralSet.isPolyhedralFun_supportFunction [FiniteDimensional ℝ H]
    (hC : IsPolyhedralSet C) (hne : C.Nonempty) : IsPolyhedralFun (supportFunction C) := by
  rw [← fenchelConjugate_convexIndicator]
  exact hC.isPolyhedralFun_convexIndicator.fenchelConjugate
    (by rwa [effectiveDomain_convexIndicator])

/-- **A nonempty closed convex set is polyhedral iff its support function is**
[R, Corollary 19.2.1][R], in finite dimension. For `C = ∅` the support function is `⊥`. Both
directions need finite dimension: in infinite dimension the support function `0` of `{0}` is
polyhedral and `{0}` is not, and the support function of the whole space is not polyhedral. -/
theorem isPolyhedralFun_supportFunction_iff [FiniteDimensional ℝ H] (hne : C.Nonempty)
    (hC : Convex ℝ C) (hcl : IsClosed C) :
    IsPolyhedralFun (supportFunction C) ↔ IsPolyhedralSet C := by
  rw [← isPolyhedralFun_convexIndicator_iff, ← fenchelConjugate_convexIndicator]
  exact isPolyhedralFun_fenchelConjugate_iff (convexFun_convexIndicator_iff.2 hC)
    (lowerSemicontinuous_convexIndicator_iff.2 hcl)
    ⟨fun x ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot C x),
      by rwa [effectiveDomain_convexIndicator]⟩

/-- **The polar of a polyhedral set is polyhedral** [R, Corollary 19.2.2][R], in finite dimension;
also for the empty set, whose polar is the whole space. -/
theorem IsPolyhedralSet.polar [FiniteDimensional ℝ H] (hC : IsPolyhedralSet C) :
    IsPolyhedralSet (polar C) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · convert isPolyhedralSet_univ using 1
    ext u
    simp [mem_polar]
  · rw [polar_eq_setOf_supportFunction_le]
    exact (hC.isPolyhedralFun_supportFunction hne).isPolyhedralSet_setOf_le 1

/-- **A closed convex set that contains `0` is polyhedral iff its polar is**, by
[R, Corollary 19.2.2][R] for `C` and for its polar and the bipolar theorem, in finite dimension. -/
theorem isPolyhedralSet_polar_iff [FiniteDimensional ℝ H] (hcl : IsClosed C) (hC : Convex ℝ C)
    (h0 : 0 ∈ C) : IsPolyhedralSet (ConvexAnalysis.polar C) ↔ IsPolyhedralSet C := by
  have := FiniteDimensional.completeSpace ℝ H
  exact ⟨fun h ↦ polar_polar_eq_self_iff.2 ⟨hcl, hC, h0⟩ ▸ h.polar, fun h ↦ h.polar⟩

/-- The polar cone of a polyhedral set is polyhedral, in finite dimension. In every dimension the
polar cone of a finite set is polyhedral (`ConvexAnalysis.isPolyhedralSet_polarCone_of_finite`). -/
theorem IsPolyhedralSet.polarCone [FiniteDimensional ℝ H] (hC : IsPolyhedralSet C) :
    IsPolyhedralSet (polarCone C : Set H) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · convert (hC.isPolyhedralFun_supportFunction hne).isPolyhedralSet_setOf_le 0 using 1
    ext u
    simp only [SetLike.mem_coe, mem_polarCone, mem_ofPred_eq, supportFunction, iSup₂_le_iff,
      EReal.coe_le_coe_iff]

/-- The polar cone of a finite set is polyhedral, in every inner product space. -/
theorem isPolyhedralSet_polarCone_of_finite {U : Set H} (hU : U.Finite) :
    IsPolyhedralSet (ConvexAnalysis.polarCone U : Set H) := by
  have := hU.to_subtype
  exact .of_finite (fun w : U ↦ innerSL ℝ w.1) (fun _ ↦ 0) fun u ↦ by simp [mem_polarCone]

end Conjugate

/-! ### Local structure -/

section Local

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : H → EReal} {x : H}
  {r : ℝ} {ι κ : Type*} {a : ι → H} {b : ι → ℝ} {c : κ → H} {d : κ → ℝ}

private theorem exists_active [Finite ι]
    (h : ∀ (y : H) (t : ℝ), P y ≤ t ↔ (∀ i, ⟪a i, y⟫_ℝ - b i ≤ t) ∧ ∀ j, ⟪c j, y⟫_ℝ ≤ d j)
    (hr : P x = r) : ∃ i, ⟪a i, x⟫_ℝ - b i = r := by
  have h1 := (h x r).1 hr.le
  have hι : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    have := (h x (r - 1)).2 ⟨hι.elim, h1.2⟩
    rw [hr, EReal.coe_le_coe_iff] at this
    linarith
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ ⟪a i, x⟫_ℝ - b i
  have := (h x _).2 ⟨hi, h1.2⟩
  rw [hr, EReal.coe_le_coe_iff] at this
  exact ⟨i, (h1.1 i).antisymm this⟩

/-- **The subdifferential of a polyhedral function is generated by the active inequalities**, part
of [Luan–Yao–Yen, Theorem 4.14][LuanYaoYen2018] and sharper than [R, Theorem 23.10][R]: if `P` is
the maximum of the functions `⟪a i, ·⟫ - b i` on the polyhedron `{y | ∀ j, ⟪c j, y⟫ ≤ d j}` and
`P x = r` is finite, then `∂P x` is the convex hull of the active `a i` plus the cone generated by
the active `c j`. This holds in every real inner product space; in finite dimension it shows that
`∂P x` is polyhedral, which is the statement of [R] (as is that `∂P x` is not empty). -/
theorem subdifferential_eq_convexHull_add_hull [Finite ι] [Finite κ]
    (h : ∀ (y : H) (t : ℝ), P y ≤ t ↔ (∀ i, ⟪a i, y⟫_ℝ - b i ≤ t) ∧ ∀ j, ⟪c j, y⟫_ℝ ≤ d j)
    (hr : P x = r) :
    subdifferential P x = convexHull ℝ (a '' {i | ⟪a i, x⟫_ℝ - b i = r}) +
      (PointedCone.hull ℝ (c '' {j | ⟪c j, x⟫_ℝ = d j}) : Set H) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hx := (h x r).1 hr.le
  have hne : (a '' {i | ⟪a i, x⟫_ℝ - b i = r}).Nonempty :=
    (exists_active h hr).elim fun i hi ↦ ⟨a i, i, hi, rfl⟩
  have key : ∀ u, u ∈ subdifferential P x ↔ ∀ (y : H) (t : ℝ), P y ≤ t → r + ⟪y - x, u⟫_ℝ ≤ t := by
    intro u
    rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe hr]
    refine forall_congr' fun y ↦ ⟨fun hy t ht ↦ EReal.coe_le_coe_iff.1 (hy.trans ht), fun hy ↦
      EReal.le_of_forall_lt_iff_le.1 fun t ht ↦ EReal.coe_le_coe_iff.2 (hy t ht.le)⟩
  ext u
  rw [key]
  constructor
  · intro hu
    -- Farkas' lemma on `H × ℝ`
    obtain ⟨lam, hlam, hsum, hle⟩ := exists_nonneg_sum_smul_eq_of_forall_le
      (Sum.elim (fun i ↦ (innerₗ H (a i)).comp (.fst ℝ H ℝ) - .snd ℝ H ℝ)
        fun j ↦ (innerₗ H (c j)).comp (.fst ℝ H ℝ)) (Sum.elim b d)
      ⟨(x, r), by
        rintro (i | j)
        · have := hx.1 i
          simp only [Sum.elim_inl, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, innerₗ_apply_apply]
          linarith
        · simpa using hx.2 j⟩
      (ℓ₀ := (innerₗ H u).comp (.fst ℝ H ℝ) - .snd ℝ H ℝ) (δ := ⟪u, x⟫_ℝ - r) (by
        rintro ⟨y, t⟩ hy
        have h1 := hu y t ((h y t).2 ⟨fun i ↦ by
          have := hy (.inl i)
          simp only [Sum.elim_inl, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, innerₗ_apply_apply] at this
          linarith, fun j ↦ by simpa using hy (.inr j)⟩)
        rw [inner_sub_left, real_inner_comm, real_inner_comm u x] at h1
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, innerₗ_apply_apply]
        linarith)
    rw [Fintype.sum_sum_type] at hsum hle
    simp only [Sum.elim_inl, Sum.elim_inr] at hsum hle
    have h1 : ∑ i, lam (.inl i) = 1 := by
      have := LinearMap.congr_fun hsum (0, 1)
      simpa using this
    have h2 : ∑ i, lam (.inl i) • a i + ∑ j, lam (.inr j) • c j = u := by
      refine ext_inner_right ℝ fun y ↦ ?_
      have := LinearMap.congr_fun hsum (y, 0)
      simpa [inner_add_left, sum_inner, real_inner_smul_left] using this
    -- complementary slackness: only active indices have positive multipliers
    have h3 : ∑ i, lam (.inl i) * (r - (⟪a i, x⟫_ℝ - b i)) +
        ∑ j, lam (.inr j) * (d j - ⟪c j, x⟫_ℝ) ≤ 0 := by
      have e : ⟪u, x⟫_ℝ = ∑ i, lam (.inl i) * ⟪a i, x⟫_ℝ + ∑ j, lam (.inr j) * ⟪c j, x⟫_ℝ := by
        rw [← h2]
        simp [inner_add_left, sum_inner, real_inner_smul_left]
      have e' : ∑ i, lam (.inl i) * r = r := by rw [← Finset.sum_mul, h1, one_mul]
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hn1 : ∀ i, 0 ≤ lam (.inl i) * (r - (⟪a i, x⟫_ℝ - b i)) := fun i ↦
      mul_nonneg (hlam _) (sub_nonneg.2 (hx.1 i))
    have hn2 : ∀ j, 0 ≤ lam (.inr j) * (d j - ⟪c j, x⟫_ℝ) := fun j ↦
      mul_nonneg (hlam _) (sub_nonneg.2 (hx.2 j))
    have hs1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hn1 i
    have hs2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hn2 j
    have hz1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hn1 i).1 (by linarith)
    have hz2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hn2 j).1 (by linarith)
    rw [← h2]
    refine add_mem_add ?_ (Submodule.sum_mem _ fun j _ ↦ ?_)
    · classical
      have hact : ∀ i, i ∉ Finset.univ.filter (fun i ↦ ⟪a i, x⟫_ℝ - b i = r) →
          lam (.inl i) = 0 := by
        intro i hi
        refine (mul_eq_zero.1 (hz1 i (Finset.mem_univ i))).resolve_right fun h0 ↦ hi ?_
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ i, by linarith⟩
      rw [← Finset.sum_subset (Finset.filter_subset _ _)
        fun i _ hi ↦ by rw [hact i hi, zero_smul]]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hlam _) ?_ fun i hi ↦
        subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩
      rw [← h1]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hact i hi
    · rcases mul_eq_zero.1 (hz2 j (Finset.mem_univ j)) with h0 | h0
      · rw [h0, zero_smul]
        exact zero_mem _
      · exact (PointedCone.hull ℝ _).smul_mem (hlam _)
          (PointedCone.subset_hull ⟨j, (sub_eq_zero.1 h0).symm, rfl⟩)
  · intro hu y t hy
    obtain ⟨hy1, hy2⟩ := (h y t).1 hy
    have := (forall_mem_convexHull_add_hull_le_iff hne (innerₗ H (y - x)) (t - r)).2 ⟨by
      rintro _ ⟨i, hi, rfl⟩
      rw [mem_ofPred_eq] at hi
      rw [innerₗ_apply_apply, real_inner_comm, inner_sub_right]
      linarith [hy1 i], by
      rintro _ ⟨j, hj, rfl⟩
      rw [mem_ofPred_eq] at hj
      rw [innerₗ_apply_apply, real_inner_comm, inner_sub_right]
      linarith [hy2 j]⟩ u hu
    rw [innerₗ_apply_apply] at this
    linarith

private theorem supportFunction_subdifferential_le_coe_iff [Finite ι] [Finite κ]
    (h : ∀ (y : H) (t : ℝ), P y ≤ t ↔ (∀ i, ⟪a i, y⟫_ℝ - b i ≤ t) ∧ ∀ j, ⟪c j, y⟫_ℝ ≤ d j)
    (hr : P x = r) (v : H) (s : ℝ) : supportFunction (subdifferential P x) v ≤ s ↔
      (∀ i, ⟪a i, x⟫_ℝ - b i = r → ⟪a i, v⟫_ℝ ≤ s) ∧
        ∀ j, ⟪c j, x⟫_ℝ = d j → ⟪c j, v⟫_ℝ ≤ 0 := by
  have hne : (a '' {i | ⟪a i, x⟫_ℝ - b i = r}).Nonempty :=
    (exists_active h hr).elim fun i hi ↦ ⟨a i, i, hi, rfl⟩
  have := forall_mem_convexHull_add_hull_le_iff (U := c '' {j | ⟪c j, x⟫_ℝ = d j}) hne
    (innerₗ H v) s
  rw [← subdifferential_eq_convexHull_add_hull h hr] at this
  simpa [supportFunction, real_inner_comm] using this

private theorem ereal_eq_of_forall_le_coe_iff {y z : EReal} (h : ∀ s : ℝ, y ≤ s ↔ z ≤ s) :
    y = z :=
  le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun s hs ↦ (h s).2 hs.le)
    (EReal.le_of_forall_lt_iff_le.1 fun s hs ↦ (h s).1 hs.le)

private theorem eventually_add_eq [Finite ι] [Finite κ]
    (h : ∀ (y : H) (t : ℝ), P y ≤ t ↔ (∀ i, ⟪a i, y⟫_ℝ - b i ≤ t) ∧ ∀ j, ⟪c j, y⟫_ℝ ≤ d j)
    (hr : P x = r) :
    ∀ᶠ y in 𝓝 (0 : H), P (x + y) = r + supportFunction (subdifferential P x) y := by
  obtain ⟨i₀, hi₀⟩ := exists_active h hr
  have hx := (h x r).1 hr.le
  -- for small `y` only the active indices matter
  have hlt : ∀ (w : H) (δ : ℝ), 0 < δ → ∀ᶠ y in 𝓝 (0 : H), ⟪w, y⟫_ℝ < δ := fun w δ hδ ↦
    (innerSL ℝ w).continuous.continuousAt.eventually_lt_const (by simpa using hδ)
  have h1 : ∀ᶠ y in 𝓝 (0 : H), ∀ i, ⟪a i, x⟫_ℝ - b i ≠ r →
      ⟪a i - a i₀, y⟫_ℝ < r - (⟪a i, x⟫_ℝ - b i) :=
    eventually_all.2 fun i ↦ by
      by_cases hi : ⟪a i, x⟫_ℝ - b i = r
      · simp [hi]
      · filter_upwards [hlt (a i - a i₀) _ (sub_pos.2 (lt_of_le_of_ne (hx.1 i) hi))] with y hy _
          using hy
  have h2 : ∀ᶠ y in 𝓝 (0 : H), ∀ j, ⟪c j, x⟫_ℝ ≠ d j → ⟪c j, y⟫_ℝ < d j - ⟪c j, x⟫_ℝ :=
    eventually_all.2 fun j ↦ by
      by_cases hj : ⟪c j, x⟫_ℝ = d j
      · simp [hj]
      · filter_upwards [hlt (c j) _ (sub_pos.2 (lt_of_le_of_ne (hx.2 j) hj))] with y hy _ using hy
  filter_upwards [h1, h2] with y hy1 hy2
  refine ereal_eq_of_forall_le_coe_iff fun s ↦ ?_
  have e : (r : EReal) + supportFunction (subdifferential P x) y ≤ s ↔
      supportFunction (subdifferential P x) y ≤ ((s - r : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), add_comm]
  rw [e, h, supportFunction_subdifferential_le_coe_iff h hr]
  simp only [inner_add_right]
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨fun i hi ↦ by linarith [h3 i], fun j hj ↦ by linarith [h4 j]⟩
  · rintro ⟨h3, h4⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hi : ⟪a i, x⟫_ℝ - b i = r
      · linarith [h3 i hi]
      · have := hy1 i hi
        rw [inner_sub_left] at this
        linarith [h3 i₀ hi₀]
    · by_cases hj : ⟪c j, x⟫_ℝ = d j
      · linarith [h4 j hj]
      · linarith [hy2 j hj]

/-- A polyhedral function on a Hilbert space in terms of inner products. -/
theorem IsPolyhedralFun.exists_inner [CompleteSpace H] (hP : IsPolyhedralFun P) :
    ∃ (m n : ℕ) (a : Fin (m + 1) → H) (b : Fin (m + 1) → ℝ) (c : Fin n → H) (d : Fin n → ℝ),
      ∀ (y : H) (t : ℝ), P y ≤ t ↔ (∀ i, ⟪a i, y⟫_ℝ - b i ≤ t) ∧ ∀ j, ⟪c j, y⟫_ℝ ≤ d j := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  exact ⟨m, n, fun i ↦ (InnerProductSpace.toDual ℝ H).symm (a i), b,
    fun j ↦ (InnerProductSpace.toDual ℝ H).symm (c j), d, by simpa using h⟩

/-- **A polyhedral function is locally equal to its directional derivative**, sharper than
[R, Theorem 23.10][R], where the directional derivative is a limit: if `P x = r` is
finite, then `P (x + y) = r + σ_{∂P x} y` for all `y` in a neighborhood of `0`, where `σ_{∂P x}` is
the support function of `∂P x`. The space is any real Hilbert space. -/
theorem IsPolyhedralFun.eventually_add_eq_add_supportFunction [CompleteSpace H]
    (hP : IsPolyhedralFun P) (hr : P x = r) :
    ∀ᶠ y in 𝓝 (0 : H), P (x + y) = r + supportFunction (subdifferential P x) y := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP.exists_inner
  exact eventually_add_eq h hr

/-- **The difference quotients of a polyhedral function are constant for small steps**, sharper than
[R, Theorem 23.10][R], where the directional derivative is a limit: if `P x = r` is finite, then for
every direction `v` the quotient `(P (x + t v) - r) / t` is equal to the support function of `∂P x`
at `v` for all small `t > 0`. This is
`ConvexAnalysis.IsPolyhedralFun.eventually_add_eq_add_supportFunction` along a ray. -/
theorem IsPolyhedralFun.eventually_inv_mul_sub_eq_supportFunction [CompleteSpace H]
    (hP : IsPolyhedralFun P) (hr : P x = r) (v : H) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((t⁻¹ : ℝ) : EReal) * (P (x + t • v) - r) = supportFunction (subdifferential P x) v := by
  have h0 : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      tendsto_id.smul_const v
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h0.eventually (hP.eventually_add_eq_add_supportFunction hr),
    self_mem_nhdsWithin] with t ht ht0
  rw [mem_Ioi] at ht0
  rw [ht, supportFunction_smul ht0, EReal.add_sub_cancel_left, ← mul_assoc, ← EReal.coe_mul,
    inv_mul_cancel₀ ht0.ne', EReal.coe_one, one_mul]

/-- **The directional derivative of a polyhedral function** at a point `x` of its domain is the
support function of `∂P x`, part of [R, Theorem 23.10][R], in every real Hilbert space. -/
theorem IsPolyhedralFun.tendsto_inv_mul_sub [CompleteSpace H] (hP : IsPolyhedralFun P)
    (hr : P x = r) (v : H) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (P (x + t • v) - r)) (𝓝[>] 0)
      (𝓝 (supportFunction (subdifferential P x) v)) :=
  tendsto_const_nhds.congr' ((hP.eventually_inv_mul_sub_eq_supportFunction hr v).mono
    fun _ h ↦ h.symm)

/-- **The directional derivative of a polyhedral function is polyhedral**, part of
[R, Theorem 23.10][R]: the support function of `∂P x`, which is the directional derivative by
`ConvexAnalysis.IsPolyhedralFun.tendsto_inv_mul_sub`, is polyhedral at every point `x` of the
domain. The space is any real Hilbert space, as in [Luan–Yao–Yen, Theorem 3.9][LuanYaoYen2018]
for locally convex spaces. -/
theorem IsPolyhedralFun.supportFunction_subdifferential [CompleteSpace H] (hP : IsPolyhedralFun P)
    (hx : P x < ⊤) : IsPolyhedralFun (supportFunction (subdifferential P x)) := by
  have hr : P x = (P x).toReal := (EReal.coe_toReal hx.ne (hP.bot_lt x).ne').symm
  obtain ⟨m, n, a, b, c, d, h⟩ := hP.exists_inner
  obtain ⟨i₀, hi₀⟩ := exists_active h hr
  have : Nonempty {i // ⟪a i, x⟫_ℝ - b i = (P x).toReal} := ⟨⟨i₀, hi₀⟩⟩
  refine .of_finite (fun i : {i // ⟪a i, x⟫_ℝ - b i = (P x).toReal} ↦ innerSL ℝ (a i))
    (fun _ ↦ 0) (fun j : {j // ⟪c j, x⟫_ℝ = d j} ↦ innerSL ℝ (c j)) (fun _ ↦ 0) fun v s ↦ ?_
  rw [supportFunction_subdifferential_le_coe_iff h hr]
  simp

/-- **The subdifferentials of a polyhedral function are polyhedral sets**, part of
[R, Theorem 23.10][R], in finite dimension; outside of the domain the subdifferential is empty. In
infinite dimension this fails for `P = 0`, whose subdifferentials are `{0}`. -/
theorem IsPolyhedralFun.isPolyhedralSet_subdifferential [FiniteDimensional ℝ H]
    (hP : IsPolyhedralFun P) (x : H) : IsPolyhedralSet (subdifferential P x) := by
  by_cases hx : P x = ⊤
  · simp [subdifferential_eq_empty_of_eq_top hx]
  have hr : P x = (P x).toReal := (EReal.coe_toReal hx (hP.bot_lt x).ne').symm
  have := FiniteDimensional.completeSpace ℝ H
  obtain ⟨m, n, a, b, c, d, h⟩ := hP.exists_inner
  rw [subdifferential_eq_convexHull_add_hull h hr]
  exact isPolyhedralSet_convexHull_add_hull (toFinite _) (toFinite _)

end Local

end ConvexAnalysis
