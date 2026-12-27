/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.MinkowskiWeyl
public import ConvexAnalysis.Recession
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# Polyhedral sets

A polyhedral set is the solution set of finitely many linear inequalities. This file contains the
predicate `ConvexAnalysis.IsPolyhedralSet`, constructors that prove it for the usual constraint
sets, the theorem of Minkowski and Weyl (inequalities and generators describe the same sets in
finite dimension) and its consequences: linear images and sums of polyhedral sets are polyhedral,
hence closed.

## Main definitions

* `ConvexAnalysis.IsPolyhedralSet C`: `C = {x | ∀ j, c j x ≤ d j}` for finitely many continuous
  linear functionals `c j`.

## Main statements

* Constructors: half-spaces, finitely many inequalities and equations, boxes, orthants, simplices
  (`ConvexAnalysis.isPolyhedralSet_pi_Icc`, `ConvexAnalysis.isPolyhedralSet_simplex`, …), matrix
  inequalities and the standard form of linear programs
  (`ConvexAnalysis.isPolyhedralSet_setOf_mulVec_le`,
  `ConvexAnalysis.isPolyhedralSet_setOf_mulVec_eq_and_nonneg`), affine subspaces
  (`ConvexAnalysis.isPolyhedralSet_affineSubspace`), intersections, products, preimages, translates,
  multiples.
* `ConvexAnalysis.convex_setOf_forall_le`, `ConvexAnalysis.isClosed_setOf_forall_le`: solution sets
  of any number of linear inequalities are convex, and closed for continuous functionals.
* **`ConvexAnalysis.isPolyhedralSet_iff_exists_finset`**: the theorem of Minkowski and Weyl.
* `ConvexAnalysis.isPolyhedralSet_and_isBounded_iff_exists_finset`: bounded polyhedral sets are the
  convex hulls of finite sets.
* `ConvexAnalysis.isPolyhedralSet_pointedCone_iff_fg`,
  `ConvexAnalysis.isPolyhedralSet_pointedCone_iff_dualFG`: polyhedral cones.
* **`ConvexAnalysis.IsPolyhedralSet.image`**, **`ConvexAnalysis.IsPolyhedralSet.add`**: images and
  sums; `ConvexAnalysis.IsPolyhedralSet.image_snd`, `ConvexAnalysis.IsPolyhedralSet.image_fst`:
  projections of a product, in every dimension.
* `ConvexAnalysis.exists_surjective_forall_eq_preimage`: the reduction to finite dimension.
* `ConvexAnalysis.IsPolyhedralSet.exists_isMinOn`: a linear functional bounded below attains its
  minimum.
* `ConvexAnalysis.IsPolyhedralSet.recessionCone`,
  `ConvexAnalysis.recessionCone_convexHull_add_hull`: the recession cone, from the inequalities and
  from the generators; `ConvexAnalysis.IsPolyhedralSet.recessionCone_image`,
  `ConvexAnalysis.IsPolyhedralSet.recessionCone_image_snd` (projections, in every dimension),
  `ConvexAnalysis.IsPolyhedralSet.recessionCone_add`: of images and sums.
* `ConvexAnalysis.IsPolyhedralSet.closure_convexHull_iUnion`,
  `ConvexAnalysis.IsPolyhedralSet.closure_hull`, `ConvexAnalysis.IsPolyhedralSet.hull_of_zero_mem`:
  convex hulls of unions and generated cones.
* `ConvexAnalysis.isPolyhedralSet_singleton_iff`: a point is polyhedral only in finite dimension.

## Implementation notes

*Definition.* The functionals are continuous and indexed by `Fin n`, as in
`ConvexAnalysis.IsPolyhedralFun`, so a polyhedral set is closed in every dimension.
`ConvexAnalysis.isPolyhedralFun_convexIndicator_iff` and
`ConvexAnalysis.isPolyhedralFun_iff_isPolyhedralSet_epigraph` (in
`ConvexAnalysis.PolyhedralFunction`) connect the two predicates.

*Generators.* A set given by generators is written
`convexHull ℝ V + (PointedCone.hull ℝ U : Set E)`, with no definition of its own. The theorem for
such sets is proved in `ConvexAnalysis.MinkowskiWeyl` over linearly ordered fields. The cones
`{∑ i, l i • u i | l ≥ 0}` of `ConvexAnalysis.LinearProgramming` are of the form
`PointedCone.hull ℝ (range u)` by `ConvexAnalysis.coe_hull_range_eq`.

*Finite dimension.* It is needed for both directions of the theorem of Minkowski and Weyl, for the
target of a linear image and for the constructors with linear maps or functionals that need not be
continuous: by `ConvexAnalysis.isPolyhedralSet_singleton_iff` a point is not polyhedral in an
infinite-dimensional space, although it is the convex hull of a finite set and the image of `{0}`
under a linear map from `ℝ`. For the same reason the multiple `0 • C` and the closed cone generated
by the empty set need it. The other results hold in every dimension, since finitely many polyhedral
sets are preimages of polyhedral sets under one continuous linear map onto some `Fin m → ℝ`
(`ConvexAnalysis.exists_surjective_forall_eq_preimage`): sums, closed convex hulls of unions,
generated cones, recession cones of images and sums. Nonempty bounded polyhedral sets exist only in
finite dimension (`ConvexAnalysis.IsPolyhedralSet.finiteDimensional_of_isBounded`).

*Literature.* Polyhedral sets in locally convex spaces are studied in
[Luan–Yao–Yen][LuanYaoYen2018], among them sums, strong separation, closed convex hulls of unions,
generated cones and faces; the results in every dimension here were proved independently.

*Use.* Separation of polyhedral sets is in `ConvexAnalysis.PolyhedralSeparation`, optimality
conditions over them in `ConvexAnalysis.PolyhedralOptimality`, the attained minimum of a concave
function on them in `ConvexAnalysis.ConcaveSuccessiveApproximation`. The set of right-hand sides
with a solution (`ConvexAnalysis.isPolyhedralSet_setOf_exists_forall_le`) is the form that Hoffman's
bound and the feasibility constraints of a two-stage problem need.

The equivalence with finitely many faces, condition (b) of [R, Theorem 19.1][R], is in
`ConvexAnalysis.Faces` and `ConvexAnalysis.MinkowskiTheorem`.

*Not formalized*: the formulas for the sets in Theorems 19.6 and 19.7 of [R].

*Relation to other libraries* (December 2026). Mathlib has no predicate for these sets, and no open
pull request on them was found. Its `Convexity.IsPolytope` is stated for abstract convex spaces,
with no link to `convexHull` yet, so the results here use `convexHull`. TauCeti has
`IsConvexPolyhedron` (continuous affine functions `g i x ≤ 0`) with the theorem of Minkowski and
Weyl, polytopes and affine images from a source of any dimension; ReasBook has the theorems of
[R, Section 19][R] on `Fin n → ℝ`. TauCeti was known when this file was written, and several
statements have the form they have there; no code was taken from these projects.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Sections 19, 27.
* [N. N. Luan, J.-C. Yao, N. D. Yen, *On some generalized polyhedral convex
  constructions*][LuanYaoYen2018], Numer. Funct. Anal. Optim. 39 (2018), 537–570.

## Tags

polyhedral set, polyhedron, polytope, Minkowski–Weyl theorem, recession cone, linear image,
half-space
-/

@[expose] public section

open Set Filter Topology Bornology Module
open scoped Pointwise InnerProductSpace Matrix

namespace ConvexAnalysis

/-! ### Solution sets of any number of inequalities -/

/-- A polyhedron `{x | ∀ k, ℓ k x ≤ β k}` is convex; the index type need not be finite. -/
theorem convex_setOf_forall_le {κ E : Type*} [AddCommGroup E] [Module ℝ E] (ℓ : κ → E →ₗ[ℝ] ℝ)
    (β : κ → ℝ) : Convex ℝ {x : E | ∀ k, ℓ k x ≤ β k} := by
  simp only [ofPred_forall]
  exact convex_iInter fun k ↦ convex_halfSpace_le (ℓ k).isLinear _

/-- A polyhedron `{x | ∀ k, a k x ≤ b k}` is closed if the functionals `a k` are continuous; the
index type need not be finite. -/
theorem isClosed_setOf_forall_le {κ F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (a : κ → F →L[ℝ] ℝ) (b : κ → ℝ) : IsClosed {x : F | ∀ k, a k x ≤ b k} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun k ↦ isClosed_le (a k).continuous continuous_const

/-! ### Definition and constructors -/

section Constructors

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {C D : Set E}

/-- A **polyhedral set**, in the sense of [R, Section 19][R]: the solution set of finitely many
inequalities `c j x ≤ d j` with continuous linear functionals `c j`. The space may have any
dimension. The empty set and the whole space are polyhedral. To prove that a set is polyhedral, use
the constructors of this file, for example `ConvexAnalysis.IsPolyhedralSet.of_finite` for
inequalities indexed by any finite type. -/
def IsPolyhedralSet (C : Set E) : Prop :=
  ∃ (n : ℕ) (c : Fin n → E →L[ℝ] ℝ) (d : Fin n → ℝ), C = {x | ∀ j, c j x ≤ d j}

/-- The solution set of a finite family of linear inequalities, over any finite index type, is
polyhedral. -/
theorem isPolyhedralSet_setOf_forall_le {κ : Type*} [Finite κ] (c : κ → E →L[ℝ] ℝ) (d : κ → ℝ) :
    IsPolyhedralSet {x | ∀ k, c k x ≤ d k} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  exact ⟨n, c ∘ e.symm, d ∘ e.symm, by ext x; exact e.symm.surjective.forall⟩

/-- A set described by a finite family of linear inequalities is polyhedral. -/
theorem IsPolyhedralSet.of_finite {κ : Type*} [Finite κ] (c : κ → E →L[ℝ] ℝ) (d : κ → ℝ)
    (h : ∀ x, x ∈ C ↔ ∀ k, c k x ≤ d k) : IsPolyhedralSet C :=
  (Set.ext h : C = {x | ∀ k, c k x ≤ d k}) ▸ isPolyhedralSet_setOf_forall_le c d

/-- A half-space `{x | a x ≤ b}` is polyhedral. -/
theorem isPolyhedralSet_setOf_le (a : E →L[ℝ] ℝ) (b : ℝ) : IsPolyhedralSet {x | a x ≤ b} :=
  .of_finite (fun _ : Unit ↦ a) (fun _ ↦ b) (by simp)

/-- A half-space `{x | b ≤ a x}` is polyhedral. -/
theorem isPolyhedralSet_setOf_ge (a : E →L[ℝ] ℝ) (b : ℝ) : IsPolyhedralSet {x | b ≤ a x} :=
  .of_finite (fun _ : Unit ↦ -a) (fun _ ↦ -b) (by simp)

/-- The solution set of finitely many linear inequalities and equations is polyhedral. -/
theorem isPolyhedralSet_setOf_forall_le_and_forall_eq {κ κ' : Type*} [Finite κ] [Finite κ']
    (c : κ → E →L[ℝ] ℝ) (d : κ → ℝ) (e : κ' → E →L[ℝ] ℝ) (f : κ' → ℝ) :
    IsPolyhedralSet {x | (∀ k, c k x ≤ d k) ∧ ∀ i, e i x = f i} :=
  .of_finite (Sum.elim c (Sum.elim e fun i ↦ -e i)) (Sum.elim d (Sum.elim f fun i ↦ -f i))
    fun x ↦ by
      simp only [mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, neg_apply,
        neg_le_neg_iff, ← forall_and, le_antisymm_iff]

/-- The solution set of finitely many linear equations is polyhedral. -/
theorem isPolyhedralSet_setOf_forall_eq {κ : Type*} [Finite κ] (e : κ → E →L[ℝ] ℝ) (f : κ → ℝ) :
    IsPolyhedralSet {x | ∀ i, e i x = f i} := by
  simpa using isPolyhedralSet_setOf_forall_le_and_forall_eq (fun k : Empty ↦ k.elim)
    (fun k ↦ k.elim) e f

/-- A hyperplane `{x | a x = b}` is polyhedral (for `a = 0` it is empty or the whole space). -/
theorem isPolyhedralSet_setOf_eq (a : E →L[ℝ] ℝ) (b : ℝ) : IsPolyhedralSet {x | a x = b} := by
  simpa using isPolyhedralSet_setOf_forall_eq (fun _ : Unit ↦ a) fun _ ↦ b

/-- The whole space is polyhedral. -/
@[simp]
theorem isPolyhedralSet_univ : IsPolyhedralSet (univ : Set E) :=
  .of_finite (fun k : Empty ↦ k.elim) (fun k ↦ k.elim) (by simp)

/-- The empty set is polyhedral. -/
@[simp]
theorem isPolyhedralSet_empty : IsPolyhedralSet (∅ : Set E) :=
  .of_finite (fun _ : Unit ↦ 0) (fun _ ↦ -1) (by simp)

namespace IsPolyhedralSet

/-- A polyhedral set is convex. -/
theorem convex (hC : IsPolyhedralSet C) : Convex ℝ C := by
  obtain ⟨n, c, d, rfl⟩ := hC
  exact convex_setOf_forall_le (fun j ↦ (c j : E →ₗ[ℝ] ℝ)) d

/-- A polyhedral set is closed. -/
theorem isClosed (hC : IsPolyhedralSet C) : IsClosed C := by
  obtain ⟨n, c, d, rfl⟩ := hC
  exact isClosed_setOf_forall_le c d

/-- The intersection of a finite family of polyhedral sets is polyhedral. -/
theorem iInter {ι : Type*} [Finite ι] {C : ι → Set E} (hC : ∀ i, IsPolyhedralSet (C i)) :
    IsPolyhedralSet (⋂ i, C i) := by
  choose n c d h using hC
  exact .of_finite (fun p : Σ i, Fin (n i) ↦ c p.1 p.2) (fun p ↦ d p.1 p.2) fun x ↦ by
    simp only [mem_iInter, h, mem_ofPred_eq, Sigma.forall]

/-- The intersection of polyhedral sets over a finite set of indices is polyhedral. -/
theorem biInter {ι : Type*} {s : Set ι} (hs : s.Finite) {C : ι → Set E}
    (hC : ∀ i ∈ s, IsPolyhedralSet (C i)) : IsPolyhedralSet (⋂ i ∈ s, C i) := by
  have := hs.to_subtype
  rw [biInter_eq_iInter]
  exact iInter fun i ↦ hC i i.2

/-- The intersection of two polyhedral sets is polyhedral. -/
theorem inter (hC : IsPolyhedralSet C) (hD : IsPolyhedralSet D) : IsPolyhedralSet (C ∩ D) := by
  rw [inter_eq_iInter]
  exact iInter (by simp [hC, hD])

/-- The preimage of a polyhedral set under `x ↦ A x + v`, with `A` linear and continuous, is
polyhedral. -/
theorem preimage_add_const (hC : IsPolyhedralSet C) (A : F →L[ℝ] E) (v : E) :
    IsPolyhedralSet {x | A x + v ∈ C} := by
  obtain ⟨n, c, d, rfl⟩ := hC
  exact .of_finite (fun j ↦ c j ∘L A) (fun j ↦ d j - c j v) fun x ↦ by simp [le_sub_iff_add_le]

/-- The preimage of a polyhedral set under a continuous linear map is polyhedral, part of
[R, Theorem 19.3][R], in every dimension. -/
theorem preimage (hC : IsPolyhedralSet C) (A : F →L[ℝ] E) : IsPolyhedralSet (A ⁻¹' C) := by
  convert hC.preimage_add_const A 0 using 1
  ext x
  simp

/-- The preimage of a polyhedral set under a continuous affine map is polyhedral. -/
theorem preimage_continuousAffineMap [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (hC : IsPolyhedralSet C) (f : F →ᴬ[ℝ] E) : IsPolyhedralSet (f ⁻¹' C) := by
  convert hC.preimage_add_const f.contLinear (f 0) using 1
  ext x
  rw [mem_preimage, mem_ofPred_eq, f.decomp]
  simp

/-- The product of two polyhedral sets is polyhedral. -/
theorem prod {D : Set F} (hC : IsPolyhedralSet C) (hD : IsPolyhedralSet D) :
    IsPolyhedralSet (C ×ˢ D) :=
  (hC.preimage (.fst ℝ E F)).inter (hD.preimage (.snd ℝ E F))

/-- The product of a finite family of polyhedral sets is polyhedral. -/
theorem pi {ι : Type*} [Finite ι] {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, TopologicalSpace (E i)] {C : ∀ i, Set (E i)} (hC : ∀ i, IsPolyhedralSet (C i)) :
    IsPolyhedralSet {x : ∀ i, E i | ∀ i, x i ∈ C i} := by
  rw [ofPred_forall]
  exact iInter fun i ↦ (hC i).preimage (.proj i)

/-- The product of a finite family of polyhedral sets, written with `Set.pi`, is polyhedral. -/
theorem univ_pi {ι : Type*} [Finite ι] {E : ι → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)] {C : ∀ i, Set (E i)}
    (hC : ∀ i, IsPolyhedralSet (C i)) : IsPolyhedralSet (Set.pi univ C) := by
  simpa only [Set.pi, mem_univ, true_imp_iff] using IsPolyhedralSet.pi hC

/-- A translate of a polyhedral set is polyhedral. -/
theorem vadd (hC : IsPolyhedralSet C) (v : E) : IsPolyhedralSet (v +ᵥ C) := by
  convert hC.preimage_add_const (.id ℝ E) (-v) using 1
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  simp [add_comm]

/-- A nonzero multiple of a polyhedral set is polyhedral, part of [R, Theorem 19.5][R]. For the
multiple `0` the space must have finite dimension, by
`ConvexAnalysis.isPolyhedralSet_singleton_iff`; see
`ConvexAnalysis.IsPolyhedralSet.smul_of_finiteDimensional`. -/
theorem smul (hC : IsPolyhedralSet C) {t : ℝ} (ht : t ≠ 0) : IsPolyhedralSet (t • C) := by
  obtain ⟨n, c, d, rfl⟩ := hC
  exact .of_finite (fun j ↦ t⁻¹ • c j) d fun x ↦ by simp [mem_smul_set_iff_inv_smul_mem₀ ht]

/-- The reflection of a polyhedral set at the origin is polyhedral. -/
theorem neg (hC : IsPolyhedralSet C) : IsPolyhedralSet (-C) := by
  simpa using hC.smul (neg_ne_zero.2 one_ne_zero)

end IsPolyhedralSet

/-! #### Examples -/

/-- A half-line `(-∞, b]` is polyhedral. -/
theorem isPolyhedralSet_Iic (b : ℝ) : IsPolyhedralSet (Iic b) :=
  isPolyhedralSet_setOf_le (.id ℝ ℝ) b

/-- A half-line `[a, ∞)` is polyhedral. -/
theorem isPolyhedralSet_Ici (a : ℝ) : IsPolyhedralSet (Ici a) :=
  isPolyhedralSet_setOf_ge (.id ℝ ℝ) a

/-- An interval `[a, b]` is polyhedral. -/
theorem isPolyhedralSet_Icc (a b : ℝ) : IsPolyhedralSet (Icc a b) :=
  (isPolyhedralSet_Ici a).inter (isPolyhedralSet_Iic b)

section Pi

variable {ι : Type*}

/-- A box `[l, u]` in `ι → ℝ` is polyhedral. -/
theorem isPolyhedralSet_pi_Icc [Finite ι] (l u : ι → ℝ) : IsPolyhedralSet (Icc l u) := by
  simpa [← Icc_def, Pi.le_def, forall_and, Set.Icc] using
    IsPolyhedralSet.pi fun i ↦ isPolyhedralSet_Icc (l i) (u i)

/-- A translated orthant `{x | l ≤ x}` in `ι → ℝ` is polyhedral; `l = 0` gives the nonnegative
orthant. -/
theorem isPolyhedralSet_pi_Ici [Finite ι] (l : ι → ℝ) : IsPolyhedralSet (Ici l) :=
  IsPolyhedralSet.pi fun i ↦ isPolyhedralSet_Ici (l i)

/-- The probability simplex in `ι → ℝ` is polyhedral. -/
theorem isPolyhedralSet_simplex [Fintype ι] :
    IsPolyhedralSet {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  have h := isPolyhedralSet_setOf_eq (∑ i, .proj i : (ι → ℝ) →L[ℝ] ℝ) 1
  simp only [_root_.sum_apply, ContinuousLinearMap.proj_apply] at h
  exact (isPolyhedralSet_pi_Ici 0).inter h

/-- A box in `EuclideanSpace ℝ ι` is polyhedral. -/
theorem isPolyhedralSet_euclidean_box [Fintype ι] (l u : ι → ℝ) :
    IsPolyhedralSet {x : EuclideanSpace ℝ ι | ∀ i, l i ≤ x i ∧ x i ≤ u i} := by
  rw [ofPred_forall]
  exact .iInter fun i ↦ (isPolyhedralSet_Icc (l i) (u i)).preimage (EuclideanSpace.proj i)

/-- The nonnegative orthant in `EuclideanSpace ℝ ι` is polyhedral. -/
theorem isPolyhedralSet_euclidean_nonneg [Fintype ι] :
    IsPolyhedralSet {x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i} := by
  rw [ofPred_forall]
  exact .iInter fun i ↦ (isPolyhedralSet_Ici 0).preimage (EuclideanSpace.proj i)

/-- The probability simplex in `EuclideanSpace ℝ ι` is polyhedral. -/
theorem isPolyhedralSet_euclidean_simplex [Fintype ι] :
    IsPolyhedralSet {x : EuclideanSpace ℝ ι | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} :=
  isPolyhedralSet_simplex.preimage (EuclideanSpace.equiv ι ℝ : EuclideanSpace ℝ ι →L[ℝ] ι → ℝ)

end Pi

/-- The solution set of finitely many inequalities `⟪a k, x⟫ ≤ β k` is polyhedral. -/
theorem isPolyhedralSet_setOf_forall_inner_le {H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Finite κ] (a : κ → H) (β : κ → ℝ) :
    IsPolyhedralSet {x | ∀ k, ⟪a k, x⟫_ℝ ≤ β k} :=
  isPolyhedralSet_setOf_forall_le (fun k ↦ innerSL ℝ (a k)) β

/-- A half-space `{x | ⟪a, x⟫ ≤ β}` is polyhedral. -/
theorem isPolyhedralSet_setOf_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : H) (β : ℝ) : IsPolyhedralSet {x | ⟪a, x⟫_ℝ ≤ β} :=
  isPolyhedralSet_setOf_le (innerSL ℝ a) β

/-- In a Hilbert space a polyhedral set is the solution set of finitely many inequalities
`⟪a j, x⟫ ≤ β j`. -/
theorem IsPolyhedralSet.exists_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC : IsPolyhedralSet C) :
    ∃ (n : ℕ) (a : Fin n → H) (β : Fin n → ℝ), C = {x | ∀ j, ⟪a j, x⟫_ℝ ≤ β j} := by
  obtain ⟨n, c, d, rfl⟩ := hC
  exact ⟨n, fun j ↦ (InnerProductSpace.toDual ℝ H).symm (c j), d, by simp⟩

end Constructors

/-! ### Finite dimension -/

section FiniteDimensional

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [T2Space F] {C D : Set E}

section Target

variable [FiniteDimensional ℝ F]

/-- In finite dimension the solution set of finitely many linear inequalities is polyhedral, without
a continuity condition on the functionals. -/
theorem isPolyhedralSet_setOf_forall_le_of_linear {κ : Type*} [Finite κ] (c : κ → F →ₗ[ℝ] ℝ)
    (d : κ → ℝ) : IsPolyhedralSet {x | ∀ k, c k x ≤ d k} :=
  isPolyhedralSet_setOf_forall_le (fun k ↦ LinearMap.toContinuousLinearMap (c k)) d

/-- **Weyl's half**, part of [R, Theorem 19.1][R]: in finite dimension the sum of the convex hull of
a finite set and of the cone generated by a finite set is polyhedral. -/
theorem isPolyhedralSet_convexHull_add_hull {V U : Set F} (hV : V.Finite) (hU : U.Finite) :
    IsPolyhedralSet (convexHull ℝ V + (PointedCone.hull ℝ U : Set F)) := by
  obtain ⟨n, c, d, h⟩ := exists_convexHull_add_hull_eq_setOf_forall_le (𝕜 := ℝ) hV hU
  rw [h]
  exact isPolyhedralSet_setOf_forall_le_of_linear c d

/-- In finite dimension the convex hull of a finite set is polyhedral. -/
theorem isPolyhedralSet_convexHull {V : Set F} (hV : V.Finite) :
    IsPolyhedralSet (convexHull ℝ V) := by
  simpa using isPolyhedralSet_convexHull_add_hull hV finite_empty

/-- In finite dimension the cone generated by a finite set is polyhedral. -/
theorem isPolyhedralSet_hull {U : Set F} (hU : U.Finite) :
    IsPolyhedralSet (PointedCone.hull ℝ U : Set F) := by
  simpa using isPolyhedralSet_convexHull_add_hull (finite_singleton (0 : F)) hU

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F] in
/-- **Minkowski's half**, part of [R, Theorem 19.1][R]: in finite dimension a polyhedral set is the
sum of the convex hull of a finite set and of the cone generated by a finite set. -/
theorem IsPolyhedralSet.exists_finset {C : Set F} (hC : IsPolyhedralSet C) :
    ∃ V U : Finset F, C = convexHull ℝ (V : Set F) + (PointedCone.hull ℝ (U : Set F) : Set F) := by
  obtain ⟨n, c, d, rfl⟩ := hC
  exact exists_finset_setOf_forall_le_eq (fun j ↦ (c j : F →ₗ[ℝ] ℝ)) d

/-- **The theorem of Minkowski and Weyl**, part of [R, Theorem 19.1][R]: in finite dimension a set
is polyhedral if and only if it is the sum of the convex hull of a finite set and of the cone
generated by a finite set. Condition (b) of the book, on faces, is
`ConvexAnalysis.isPolyhedralSet_iff_finite_setOf_isExtreme` in `ConvexAnalysis.MinkowskiTheorem`.
Both directions need finite dimension: in an infinite-dimensional space a point is not polyhedral
(`ConvexAnalysis.isPolyhedralSet_singleton_iff`), and the whole space is polyhedral, but not
generated by a finite set. -/
theorem isPolyhedralSet_iff_exists_finset {C : Set F} : IsPolyhedralSet C ↔ ∃ V U : Finset F,
    C = convexHull ℝ (V : Set F) + (PointedCone.hull ℝ (U : Set F) : Set F) :=
  ⟨IsPolyhedralSet.exists_finset, fun ⟨V, U, h⟩ ↦
    h ▸ isPolyhedralSet_convexHull_add_hull V.finite_toSet U.finite_toSet⟩

/-- In finite dimension a point is polyhedral. By `ConvexAnalysis.isPolyhedralSet_singleton_iff`
this characterizes finite dimension. -/
theorem isPolyhedralSet_singleton (x : F) : IsPolyhedralSet {x} := by
  simpa using isPolyhedralSet_convexHull (finite_singleton x)

/-- The preimage of a polyhedral set under a linear map from a space of finite dimension is
polyhedral, without a continuity condition on the map. -/
theorem IsPolyhedralSet.preimage_of_linear (hC : IsPolyhedralSet C) (A : F →ₗ[ℝ] E) :
    IsPolyhedralSet (A ⁻¹' C) := by
  obtain ⟨n, c, d, rfl⟩ := hC
  exact isPolyhedralSet_setOf_forall_le_of_linear (fun j ↦ (c j : E →ₗ[ℝ] ℝ) ∘ₗ A) d

/-- In finite dimension an affine subspace is polyhedral. -/
theorem isPolyhedralSet_affineSubspace (S : AffineSubspace ℝ F) :
    IsPolyhedralSet (S : Set F) := by
  rcases S.eq_bot_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  set b := Module.finBasis ℝ (F ⧸ S.direction)
  convert (isPolyhedralSet_setOf_forall_le_of_linear
    (Sum.elim (fun i ↦ b.coord i ∘ₗ S.direction.mkQ) fun i ↦ -(b.coord i ∘ₗ S.direction.mkQ))
    fun _ ↦ 0).preimage_add_const (.id ℝ F) (-x) using 1
  ext y
  have h : y ∈ S ↔ y - x ∈ S.direction := by
    rw [← vsub_eq_sub, S.vsub_right_mem_direction_iff_mem hx]
  rw [SetLike.mem_coe, h, ← Submodule.Quotient.mk_eq_zero, ← b.forall_coord_eq_zero_iff]
  simp only [mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply,
    Left.neg_nonpos_iff, ← forall_and, le_antisymm_iff, sub_eq_add_neg]
  rfl

/-- In finite dimension a linear subspace is polyhedral. -/
theorem isPolyhedralSet_submodule (S : Submodule ℝ F) : IsPolyhedralSet (S : Set F) := by
  simpa using isPolyhedralSet_affineSubspace S.toAffineSubspace

/-- The solution set of `A x ≤ b`, with a matrix `A`, is polyhedral. -/
theorem isPolyhedralSet_setOf_mulVec_le {ι κ : Type*} [Fintype ι] [Finite κ] (A : Matrix κ ι ℝ)
    (b : κ → ℝ) : IsPolyhedralSet {x : ι → ℝ | A *ᵥ x ≤ b} :=
  isPolyhedralSet_setOf_forall_le_of_linear (fun k ↦ .proj k ∘ₗ A.mulVecLin) b

/-- The feasible set `A x = b`, `x ≥ 0` of a linear program in standard form is polyhedral. -/
theorem isPolyhedralSet_setOf_mulVec_eq_and_nonneg {ι κ : Type*} [Fintype ι] [Finite κ]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) : IsPolyhedralSet {x : ι → ℝ | A *ᵥ x = b ∧ 0 ≤ x} :=
  ((isPolyhedralSet_singleton b).preimage_of_linear A.mulVecLin).inter (isPolyhedralSet_pi_Ici 0)

/-- **Projection of a system of inequalities**, more general than the part of [R, Theorem 19.3][R]
on images: the image in a finite-dimensional space of the solution set of finitely many linear
inequalities is polyhedral. The source is any real vector space, without a topology. -/
theorem isPolyhedralSet_image_setOf_forall_le {X κ : Type*} [AddCommGroup X] [Module ℝ X]
    [Finite κ] (A : X →ₗ[ℝ] F) (c : κ → X →ₗ[ℝ] ℝ) (d : κ → ℝ) :
    IsPolyhedralSet (A '' {x | ∀ k, c k x ≤ d k}) := by
  -- only the values `(A x, c x)` matter; they form a finite-dimensional space `W`
  set Φ := A.prod (LinearMap.pi c)
  set W := LinearMap.range Φ
  obtain ⟨V, U, h⟩ := exists_finset_setOf_forall_le_eq
    (fun k ↦ LinearMap.proj k ∘ₗ LinearMap.snd ℝ F (κ → ℝ) ∘ₗ W.subtype) d
  have e : A '' {x | ∀ k, c k x ≤ d k} = (LinearMap.fst ℝ F (κ → ℝ) ∘ₗ W.subtype) ''
      (convexHull ℝ (V : Set W) + (PointedCone.hull ℝ (U : Set W) : Set W)) := by
    rw [← h]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨Φ x, x, rfl⟩, hx, rfl⟩
    · rintro ⟨⟨_, x, rfl⟩, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [e, image_convexHull_add_hull]
  exact isPolyhedralSet_convexHull_add_hull (V.finite_toSet.image _) (U.finite_toSet.image _)

/-- **A linear image of a polyhedral set is polyhedral**, part of [R, Theorem 19.3][R]. Only the
target must have finite dimension, and the map need not be continuous; in particular the image is
closed. -/
theorem IsPolyhedralSet.image (hC : IsPolyhedralSet C) (A : E →ₗ[ℝ] F) :
    IsPolyhedralSet (A '' C) := by
  obtain ⟨n, c, d, rfl⟩ := hC
  exact isPolyhedralSet_image_setOf_forall_le A (fun j ↦ (c j : E →ₗ[ℝ] ℝ)) d

/-- In finite dimension every multiple of a polyhedral set is polyhedral, also the multiple `0`,
part of [R, Theorem 19.5][R]. For `t ≠ 0` see `ConvexAnalysis.IsPolyhedralSet.smul`, which holds in
every dimension. -/
theorem IsPolyhedralSet.smul_of_finiteDimensional {C : Set F} (hC : IsPolyhedralSet C) (t : ℝ) :
    IsPolyhedralSet (t • C) :=
  hC.image (t • LinearMap.id)

end Target

end FiniteDimensional

/-! ### Every dimension

A polyhedral set is the preimage of a polyhedral set in some `Fin m → ℝ`. So these results need no
finite dimension. -/

section Factorization

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {C D : Set E}

/-- **Reduction to finite dimension**: finitely many polyhedral sets are preimages of polyhedral
sets under one continuous linear map onto some `Fin m → ℝ`. -/
theorem exists_surjective_forall_eq_preimage {ι : Type*} [Finite ι] {C : ι → Set E}
    (hC : ∀ i, IsPolyhedralSet (C i)) :
    ∃ (m : ℕ) (q : E →L[ℝ] Fin m → ℝ), Function.Surjective q ∧
      ∀ i, ∃ D, IsPolyhedralSet D ∧ C i = q ⁻¹' D := by
  choose n c d h using hC
  -- all functionals together, onto their range, in coordinates
  set Φ : E →L[ℝ] (Σ i, Fin (n i)) → ℝ := .pi fun p ↦ c p.1 p.2
  set W := LinearMap.range (Φ : E →ₗ[ℝ] (Σ i, Fin (n i)) → ℝ)
  set e := (Module.finBasis ℝ W).equivFun
  set q : E →L[ℝ] Fin (finrank ℝ W) → ℝ :=
    LinearMap.toContinuousLinearMap (e : W →ₗ[ℝ] _) ∘L Φ.codRestrict W fun x ↦ ⟨x, rfl⟩
  refine ⟨_, q, e.surjective.comp fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩, fun i ↦
    ⟨_, isPolyhedralSet_setOf_forall_le_of_linear
      (fun j ↦ .proj ⟨i, j⟩ ∘ₗ W.subtype ∘ₗ (e.symm : _ →ₗ[ℝ] W)) (d i), ?_⟩⟩
  rw [h i]
  ext x
  have hx : e.symm (q x) = ⟨Φ x, x, rfl⟩ := e.symm_apply_apply _
  simp [hx, Φ]

/-- One polyhedral set is the preimage of a polyhedral set under a continuous linear map onto some
`Fin m → ℝ`. -/
theorem IsPolyhedralSet.exists_surjective_eq_preimage (hC : IsPolyhedralSet C) :
    ∃ (m : ℕ) (q : E →L[ℝ] Fin m → ℝ), Function.Surjective q ∧
      ∃ D, IsPolyhedralSet D ∧ C = q ⁻¹' D := by
  obtain ⟨m, q, hq, h⟩ := exists_surjective_forall_eq_preimage fun _ : Unit ↦ hC
  exact ⟨m, q, hq, h ()⟩

/-- **The sum of two polyhedral sets is polyhedral**, more general than [R, Corollary 19.3.2][R]:
the space may have any dimension. In particular the sum is closed. -/
theorem IsPolyhedralSet.add (hC : IsPolyhedralSet C) (hD : IsPolyhedralSet D) :
    IsPolyhedralSet (C + D) := by
  obtain ⟨m, q, hq, h⟩ := exists_surjective_forall_eq_preimage (C := fun b ↦ cond b C D)
    (Bool.forall_bool.2 ⟨hD, hC⟩)
  obtain ⟨⟨D', hD', rfl : D = _⟩, C', hC', rfl : C = _⟩ := Bool.forall_bool.1 h
  have e : q ⁻¹' C' + q ⁻¹' D' = q ⁻¹' ((LinearMap.fst ℝ (Fin m → ℝ) (Fin m → ℝ) +
      LinearMap.snd ℝ (Fin m → ℝ) (Fin m → ℝ)) '' (C' ×ˢ D')) := by
    ext x
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨(q y, q z), ⟨hy, hz⟩, (map_add q y z).symm⟩
    · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, h : y + z = q x⟩
      obtain ⟨z, rfl⟩ := hq z
      exact ⟨x - z, by simpa [← h] using hy, z, hz, sub_add_cancel x z⟩
  rw [e]
  exact ((hC'.prod hD').image
    (LinearMap.fst ℝ (Fin m → ℝ) (Fin m → ℝ) + LinearMap.snd ℝ (Fin m → ℝ) (Fin m → ℝ))).preimage q

/-- The difference `C - D` of two polyhedral sets is polyhedral, in every dimension. -/
theorem IsPolyhedralSet.sub (hC : IsPolyhedralSet C) (hD : IsPolyhedralSet D) :
    IsPolyhedralSet (C - D) :=
  sub_eq_add_neg C D ▸ hC.add hD.neg

/-- If a point is a polyhedral set, then the space has finite dimension: finitely many functionals
have a common zero other than `0` in an infinite-dimensional space. -/
theorem finiteDimensional_of_isPolyhedralSet_singleton {x : E} (h : IsPolyhedralSet {x}) :
    FiniteDimensional ℝ E := by
  obtain ⟨n, c, d, h⟩ := h
  refine FiniteDimensional.of_injective (LinearMap.pi fun j ↦ (c j : E →ₗ[ℝ] ℝ))
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_))
  have hx : ∀ j, c j x ≤ d j := h.subset rfl
  have h1 : x + v ∈ ({x} : Set E) := by
    rw [h]
    intro j
    have : c j v = 0 := congrFun hv j
    rw [map_add, this, add_zero]
    exact hx j
  simpa using h1

/-- A point is a polyhedral set exactly in the spaces of finite dimension. So finite dimension
cannot be omitted in `ConvexAnalysis.isPolyhedralSet_iff_exists_finset` or, for the target, in
`ConvexAnalysis.IsPolyhedralSet.image`. -/
theorem isPolyhedralSet_singleton_iff [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {x : E} : IsPolyhedralSet {x} ↔ FiniteDimensional ℝ E :=
  ⟨finiteDimensional_of_isPolyhedralSet_singleton, fun _ ↦ isPolyhedralSet_singleton x⟩

/-- The right-hand sides `b` for which the system `ℓ i y ≤ b i` has a solution form a polyhedral
set. The unknown `y` ranges over any real vector space. -/
theorem isPolyhedralSet_setOf_exists_forall_le {ι X : Type*} [Finite ι] [AddCommGroup X]
    [Module ℝ X] (ℓ : ι → X →ₗ[ℝ] ℝ) : IsPolyhedralSet {b : ι → ℝ | ∃ y, ∀ i, ℓ i y ≤ b i} := by
  have := Fintype.ofFinite ι
  convert isPolyhedralSet_image_setOf_forall_le (LinearMap.snd ℝ X (ι → ℝ))
    (fun i ↦ ℓ i ∘ₗ LinearMap.fst ℝ X (ι → ℝ) - LinearMap.proj i ∘ₗ LinearMap.snd ℝ X (ι → ℝ))
    fun _ ↦ 0 using 1
  ext b
  simp

/-- **The projection of a polyhedral set in a product `E × F` onto `F` is polyhedral**, in every
dimension. This is part of [R, Theorem 19.3][R] for the linear map `(x, y) ↦ y`; for a general
linear map the target must have finite dimension (`ConvexAnalysis.IsPolyhedralSet.image`). -/
theorem IsPolyhedralSet.image_snd {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {C : Set (E × F)} (hC : IsPolyhedralSet C) : IsPolyhedralSet (Prod.snd '' C) := by
  obtain ⟨n, c, d, rfl⟩ := hC
  -- `y` is in the projection iff `c j (x, 0) ≤ d j - c j (0, y)` has a solution `x`
  convert (isPolyhedralSet_setOf_exists_forall_le
    fun j ↦ (c j : E × F →ₗ[ℝ] ℝ) ∘ₗ LinearMap.inl ℝ E F).preimage_add_const
      (.pi fun j ↦ -(c j ∘L .inr ℝ E F)) d using 1
  ext y
  have h : ∀ j x, c j (x, y) = c j (x, 0) + c j (0, y) := fun j x ↦ by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simp only [mem_image, mem_ofPred_eq, Prod.exists, exists_eq_right]
  refine exists_congr fun x ↦ forall_congr' fun j ↦ ?_
  have h' : (ContinuousLinearMap.pi fun j ↦ -(c j ∘L .inr ℝ E F)) y j = -c j (0, y) := rfl
  rw [Pi.add_apply, h', h]
  change _ ↔ c j (x, 0) ≤ _
  constructor <;> intro _ <;> linarith

/-- The projection of a polyhedral set in a product `E × F` onto `E` is polyhedral, in every
dimension; see `ConvexAnalysis.IsPolyhedralSet.image_snd`. -/
theorem IsPolyhedralSet.image_fst {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {C : Set (E × F)} (hC : IsPolyhedralSet C) : IsPolyhedralSet (Prod.fst '' C) := by
  convert (hC.preimage (.prod (.snd ℝ F E) (.fst ℝ F E))).image_snd using 1
  ext x
  simp

/-- A linear functional that is bounded below on a nonempty polyhedral set attains its minimum
there, special case of [R, Corollary 27.3.2][R] for linear functions. The space may have any
dimension, and the functional need not be continuous. -/
theorem IsPolyhedralSet.exists_isMinOn (hC : IsPolyhedralSet C) (hne : C.Nonempty)
    (ℓ : E →ₗ[ℝ] ℝ) (hb : BddBelow (ℓ '' C)) : ∃ x ∈ C, IsMinOn ℓ C x := by
  obtain ⟨x, hx, h⟩ := (hC.image ℓ).isClosed.csInf_mem (hne.image ℓ) hb
  exact ⟨x, hx, isMinOn_iff.2 fun y hy ↦ h ▸ csInf_le hb (mem_image_of_mem ℓ hy)⟩

/-- **The recession cone of an image** of a nonempty polyhedral set under a linear map is the image
of the recession cone, for a target of finite dimension. For closed convex sets this fails without
further conditions, compare [R, Theorem 9.1][R]. -/
theorem IsPolyhedralSet.recessionCone_image {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (hC : IsPolyhedralSet C) (hne : C.Nonempty) (A : E →ₗ[ℝ] F) :
    recessionCone (A '' C) = A '' recessionCone C := by
  obtain ⟨n, c, d, rfl⟩ := hC
  obtain ⟨x₀, hx₀⟩ := id hne
  refine Subset.antisymm (fun y hy ↦ ?_) ?_
  · -- in coordinates of `F`, `y = A r` and `c r ≤ 0` are inequalities with consistent right sides
    set b := Module.finBasis ℝ F
    set ℓ : Fin n ⊕ Fin (finrank ℝ F) ⊕ Fin (finrank ℝ F) → E →ₗ[ℝ] ℝ :=
      Sum.elim (fun j ↦ (c j : E →ₗ[ℝ] ℝ)) (Sum.elim (fun i ↦ b.coord i ∘ₗ A)
        fun i ↦ -(b.coord i ∘ₗ A))
    set β : ℝ → Fin n ⊕ Fin (finrank ℝ F) ⊕ Fin (finrank ℝ F) → ℝ := fun t ↦
      Sum.elim (fun j ↦ t * (d j - c j x₀)) (Sum.elim (fun i ↦ b.coord i y) fun i ↦ -b.coord i y)
    have h1 : ∀ᶠ k : ℕ in atTop, β (k : ℝ)⁻¹ ∈ {b | ∃ x, ∀ i, ℓ i x ≤ b i} := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
      obtain ⟨x, hx, hxy⟩ := nsmul_mem_recessionCone hy k (A x₀) (mem_image_of_mem A hx₀)
      have hA : A ((k : ℝ)⁻¹ • (x - x₀)) = y := by
        rw [map_smul, map_sub, hxy, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ hk'.ne', one_smul]
      refine ⟨(k : ℝ)⁻¹ • (x - x₀), ?_⟩
      rintro (j | i | i)
      · change c j _ ≤ (k : ℝ)⁻¹ * (d j - c j x₀)
        rw [map_smul, map_sub, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hx j) _) (inv_nonneg.2 hk'.le)
      · exact (congrArg (b.coord i) hA).le
      · exact (congrArg (fun z ↦ -b.coord i z) hA).le
    have h2 : Tendsto (fun k : ℕ ↦ β (k : ℝ)⁻¹) atTop (𝓝 (β 0)) := by
      have h : Continuous β := continuous_pi fun i ↦ by
        rcases i with j | i | i <;> simp only [β, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
      exact (h.tendsto 0).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨r, hr⟩ := (isPolyhedralSet_setOf_exists_forall_le ℓ).isClosed.mem_of_tendsto h2 h1
    refine ⟨r, ?_, b.ext_elem fun i ↦ le_antisymm (hr (.inr (.inl i)))
      (neg_le_neg_iff.1 (hr (.inr (.inr i))))⟩
    intro x hx j
    have h3 : c j r ≤ 0 * (d j - c j x₀) := hr (.inl j)
    rw [map_add]
    linarith [hx j]
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨x + r, hr x hx, map_add A x r⟩

/-- **The recession cone of a sum** of two nonempty polyhedral sets is the sum of the recession
cones, in every dimension. For closed convex sets this fails without further conditions, compare
[R, Corollary 9.1.2][R]. -/
theorem IsPolyhedralSet.recessionCone_add (hC : IsPolyhedralSet C) (hD : IsPolyhedralSet D)
    (hCne : C.Nonempty) (hDne : D.Nonempty) :
    recessionCone (C + D) = recessionCone C + recessionCone D := by
  obtain ⟨n, c, d, rfl⟩ := hC
  obtain ⟨n', c', d', rfl⟩ := hD
  obtain ⟨x₀, hx₀⟩ := id hCne
  obtain ⟨y₀, hy₀⟩ := id hDne
  refine Subset.antisymm (fun w hw ↦ ?_) ?_
  · -- a splitting `w = r + (w - r)` is a solution of `c r ≤ 0`, `c' (w - r) ≤ 0`
    set ℓ : Fin n ⊕ Fin n' → E →ₗ[ℝ] ℝ :=
      Sum.elim (fun j ↦ (c j : E →ₗ[ℝ] ℝ)) fun j ↦ -(c' j : E →ₗ[ℝ] ℝ)
    set β : ℝ → Fin n ⊕ Fin n' → ℝ := fun t ↦
      Sum.elim (fun j ↦ t * (d j - c j x₀)) fun j ↦ t * (d' j - c' j y₀) - c' j w
    have h1 : ∀ᶠ k : ℕ in atTop, β (k : ℝ)⁻¹ ∈ {b | ∃ x, ∀ i, ℓ i x ≤ b i} := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
      obtain ⟨x, hx, y, hy, hxy : x + y = x₀ + y₀ + k • w⟩ :=
        nsmul_mem_recessionCone hw k (x₀ + y₀) (add_mem_add hx₀ hy₀)
      refine ⟨(k : ℝ)⁻¹ • (x - x₀), ?_⟩
      rintro (j | j)
      · change c j _ ≤ (k : ℝ)⁻¹ * (d j - c j x₀)
        rw [map_smul, map_sub, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hx j) _) (inv_nonneg.2 hk'.le)
      · change -c' j _ ≤ (k : ℝ)⁻¹ * (d' j - c' j y₀) - c' j w
        have h3 := congrArg (c' j) hxy
        rw [map_add, map_add, map_add, map_nsmul, nsmul_eq_mul] at h3
        have h4 : c' j w = (k : ℝ)⁻¹ * (c' j x + c' j y - c' j x₀ - c' j y₀) := by
          rw [h3]
          field_simp
          ring
        rw [h4, map_smul, map_sub, smul_eq_mul]
        have := mul_le_mul_of_nonneg_left (hy j) (inv_nonneg.2 hk'.le)
        linarith
    have h2 : Tendsto (fun k : ℕ ↦ β (k : ℝ)⁻¹) atTop (𝓝 (β 0)) := by
      have h : Continuous β := continuous_pi fun i ↦ by
        rcases i with j | j <;> simp only [β, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
      exact (h.tendsto 0).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨r, hr⟩ := (isPolyhedralSet_setOf_exists_forall_le ℓ).isClosed.mem_of_tendsto h2 h1
    refine ⟨r, fun x hx j ↦ ?_, w - r, fun y hy j ↦ ?_, add_sub_cancel r w⟩
    · have h3 : c j r ≤ 0 * (d j - c j x₀) := hr (.inl j)
      rw [map_add]
      linarith [hx j]
    · have h3 : -c' j r ≤ 0 * (d' j - c' j y₀) - c' j w := hr (.inr j)
      rw [map_add, map_sub]
      linarith [hy j]
  · rintro _ ⟨r, hr, s, hs, rfl⟩ _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x + r, hr x hx, y + s, hs y hy, add_add_add_comm x r y s⟩

/-- **The recession cone of a projection** of a nonempty polyhedral set in a product `E × F` onto
`F` is the projection of the recession cone, in every dimension. For a general linear map the target
must have finite dimension in `ConvexAnalysis.IsPolyhedralSet.recessionCone_image`. -/
theorem IsPolyhedralSet.recessionCone_image_snd {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {C : Set (E × F)}
    (hC : IsPolyhedralSet C) (hne : C.Nonempty) :
    recessionCone (Prod.snd '' C) = Prod.snd '' recessionCone C := by
  obtain ⟨m, q, hq, D, hD, rfl⟩ := hC.exists_surjective_eq_preimage
  -- `y` is in the projection iff `q (0, y) ∈ D + W`, where `W` is the range of `x ↦ q (x, 0)`
  set W := LinearMap.range ((q ∘L .inl ℝ E F : E →L[ℝ] Fin m → ℝ) : E →ₗ[ℝ] Fin m → ℝ)
  have hW : IsPolyhedralSet (W : Set (Fin m → ℝ)) := isPolyhedralSet_submodule W
  have hq' : ∀ x y, q (x, y) = q (x, 0) + q (0, y) := fun x y ↦ by simp [← map_add]
  have key : ∀ S : Set (Fin m → ℝ),
      Prod.snd '' (q ⁻¹' S) = (q ∘L .inr ℝ E F) ⁻¹' (S + (W : Set (Fin m → ℝ))) := fun S ↦ by
    ext y
    constructor
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact ⟨q (x, y), h, q (-x, 0), ⟨-x, rfl⟩, by simp [← map_add]⟩
    · rintro ⟨s, hs, _, ⟨x, rfl⟩, h : s + q (x, 0) = q (0, y)⟩
      refine ⟨(-x, y), ?_, rfl⟩
      have h1 : q (-x, y) = s := by
        have h2 : q (-x, 0) = -q (x, 0) := by rw [← map_neg, Prod.neg_mk, neg_zero]
        rw [hq', ← h, h2]
        abel
      rwa [mem_preimage, h1]
  have hDW := hD.add hW
  have hDne : D.Nonempty := hne.elim fun _ h ↦ ⟨_, h⟩
  have h1 : ((q ∘L .inr ℝ E F) ⁻¹' (D + (W : Set (Fin m → ℝ)))).Nonempty :=
    key D ▸ hne.image _
  have h2 : recessionCone (W : Set (Fin m → ℝ)) = W :=
    recessionCone_pointedCone (PointedCone.ofSubmodule W)
  rw [key, Convex.recessionCone_preimage hDW.convex hDW.isClosed _ h1,
    hD.recessionCone_add hW hDne ⟨0, W.zero_mem⟩, h2]
  have h3 := recessionCone_preimage_of_surjective (q := (q : E × F →ₗ[ℝ] Fin m → ℝ)) hq D
  exact (key _).symm.trans (congrArg (Prod.snd '' ·) h3.symm)

end Factorization

/-! ### Generators and recession cones -/

section Generators

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The convex hull of `V` lies in `conv V + cone U`. -/
theorem convexHull_subset_convexHull_add_hull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V U : Set E) :
    convexHull ℝ V ⊆ convexHull ℝ V + (PointedCone.hull ℝ U : Set E) :=
  fun x hx ↦ ⟨x, hx, 0, zero_mem _, add_zero x⟩

/-- The recession cone of a polyhedral set is polyhedral, part of [R, Theorem 19.5][R], in every
dimension. -/
theorem IsPolyhedralSet.recessionCone {C : Set E} (hC : IsPolyhedralSet C) :
    IsPolyhedralSet (recessionCone C) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨n, c, d, rfl⟩ := hC
  have h := recessionCone_setOf_forall_le (fun j ↦ (c j : E →ₗ[ℝ] ℝ)) d hne
  exact h ▸ isPolyhedralSet_setOf_forall_le c _

/-- The recession cone of a nonempty set given by finitely many generators is the cone generated by
its directions, part of [R, Theorem 19.5][R], in every real vector space. -/
theorem recessionCone_convexHull_add_hull {E : Type*} [AddCommGroup E] [Module ℝ E] {V U : Set E}
    (hV : V.Finite) (hU : U.Finite) (hne : V.Nonempty) :
    recessionCone (convexHull ℝ V + (PointedCone.hull ℝ U : Set E)) = PointedCone.hull ℝ U := by
  refine Subset.antisymm (fun u hu ↦ ?_) ?_
  · set K := PointedCone.hull ℝ (V ×ˢ {(1 : ℝ)} ∪ U ×ˢ {(0 : ℝ)})
    have hK : K.FG := Submodule.fg_span
      ((hV.prod (finite_singleton _)).union (hU.prod (finite_singleton _)))
    obtain ⟨v, hv⟩ := hne
    refine (mem_hull_iff_prod_zero_mem_hull (V := V)).2 ?_
    -- `(v, 1) + n (u, 0)` lies in `K`, so no functional of the dual cone is negative at `(u, 0)`
    change (u, (0 : ℝ)) ∈ K
    rw [← PointedCone.dual_dual_flip_of_fg (p := .id) Function.surjective_id hK]
    intro φ hφ
    by_contra! hneg
    change φ (u, 0) < 0 at hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (φ (v, 1) / -φ (u, 0))
    rw [div_lt_iff₀ (neg_pos.2 hneg)] at hn
    have h1 : 0 ≤ φ (v + n • u, 1) := hφ (mem_convexHull_add_hull_iff.1 (nsmul_mem_recessionCone hu
      n v (convexHull_subset_convexHull_add_hull V U (subset_convexHull ℝ V hv))))
    have h2 : ((v + n • u, 1) : E × ℝ) = (v, 1) + n • (u, 0) := by simp
    rw [h2, map_add, map_nsmul, nsmul_eq_mul] at h1
    linarith
  · rintro u hu _ ⟨v, hv, w, hw, rfl⟩
    exact ⟨v, hv, w + u, add_mem hw hu, (add_assoc _ _ _).symm⟩

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] {V U : Set E}

/-- A set given by finitely many generators is closed, in every Hausdorff topological vector space.
-/
theorem isClosed_convexHull_add_hull (hV : V.Finite) (hU : U.Finite) :
    IsClosed (convexHull ℝ V + (PointedCone.hull ℝ U : Set E)) := by
  have h : convexHull ℝ V + (PointedCone.hull ℝ U : Set E) = (fun x ↦ (x, (1 : ℝ))) ⁻¹'
      (PointedCone.hull ℝ (V ×ˢ {(1 : ℝ)} ∪ U ×ˢ {(0 : ℝ)}) : Set (E × ℝ)) :=
    Set.ext fun x ↦ mem_convexHull_add_hull_iff
  rw [h]
  exact (isClosed_of_fg (Submodule.fg_span ((hV.prod (finite_singleton _)).union
    (hU.prod (finite_singleton _))))).preimage (by fun_prop)

/-- The closed convex hull of the union of finitely many nonempty sets given by generators is given
by all their generators together. This is the step behind [R, Theorem 19.6][R], here in every
Hausdorff topological vector space. -/
theorem closure_convexHull_iUnion_convexHull_add_hull {ι : Type*} [Finite ι] {V U : ι → Set E}
    (hV : ∀ i, (V i).Finite) (hU : ∀ i, (U i).Finite) (hne : ∀ i, (V i).Nonempty) :
    closure (convexHull ℝ (⋃ i, (convexHull ℝ (V i) + (PointedCone.hull ℝ (U i) : Set E)))) =
      convexHull ℝ (⋃ i, V i) + (PointedCone.hull ℝ (⋃ i, U i) : Set E) := by
  refine Subset.antisymm (closure_minimal (convexHull_min (iUnion_subset fun i ↦
    add_subset_add (convexHull_mono (subset_iUnion V i))
      (Submodule.span_mono (subset_iUnion U i))) ((convex_convexHull ℝ _).add
        (PointedCone.convex _))) (isClosed_convexHull_add_hull (finite_iUnion hV)
          (finite_iUnion hU))) ?_
  set K := closure (convexHull ℝ (⋃ i, (convexHull ℝ (V i) + (PointedCone.hull ℝ (U i) : Set E))))
  have hK : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hsub : ∀ i, convexHull ℝ (V i) + (PointedCone.hull ℝ (U i) : Set E) ⊆ K := fun i ↦
    ((subset_iUnion (fun i ↦ convexHull ℝ (V i) + (PointedCone.hull ℝ (U i) : Set E)) i).trans
      (subset_convexHull ℝ _)).trans subset_closure
  have hVK : convexHull ℝ (⋃ i, V i) ⊆ K := convexHull_min (iUnion_subset fun i v hv ↦
    hsub i (convexHull_subset_convexHull_add_hull _ _ (subset_convexHull ℝ _ hv))) hK
  have hUK : PointedCone.hull ℝ (⋃ i, U i) ≤ Convex.recessionPointedCone hK := by
    refine Submodule.span_le.2 (iUnion_subset fun i u hu ↦ ?_)
    obtain ⟨v, hv⟩ := hne i
    exact Convex.mem_recessionCone_of_forall_add_smul_mem hK isClosed_closure (x := v)
      fun t ht ↦ hsub i ⟨v, subset_convexHull ℝ _ hv, t • u,
        PointedCone.smul_mem _ ht (PointedCone.subset_hull hu), rfl⟩
  rintro _ ⟨v, hv, u, hu, rfl⟩
  exact hUK hu v (hVK hv)

/-- The closed cone generated by a nonempty set given by finitely many generators is the cone
generated by its points and directions. This is the step behind [R, Theorem 19.7][R], here in every
Hausdorff topological vector space. -/
theorem closure_hull_convexHull_add_hull (hV : V.Finite) (hU : U.Finite) (hne : V.Nonempty) :
    closure (PointedCone.hull ℝ (convexHull ℝ V + (PointedCone.hull ℝ U : Set E)) : Set E) =
      PointedCone.hull ℝ (V ∪ U) := by
  set C := convexHull ℝ V + (PointedCone.hull ℝ U : Set E)
  have hVC : V ⊆ C := (subset_convexHull ℝ V).trans (convexHull_subset_convexHull_add_hull V U)
  refine Subset.antisymm (closure_minimal ?_ (isClosed_of_fg (Submodule.fg_span (hV.union hU)))) ?_
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, u, hu, rfl⟩
    exact add_mem (convexHull_min (subset_union_left.trans PointedCone.subset_hull)
      (PointedCone.convex _) hv) (Submodule.span_mono subset_union_right hu)
  · set K := Submodule.closure (PointedCone.hull ℝ C)
    change (PointedCone.hull ℝ (V ∪ U) : Set E) ⊆ (K : Set E)
    have hCK : C ⊆ K := PointedCone.subset_hull.trans subset_closure
    refine Submodule.span_le.2 (union_subset (hVC.trans hCK) fun u hu ↦ ?_)
    obtain ⟨v, hv⟩ := hne
    have h := Convex.mem_recessionCone_of_forall_add_smul_mem (x := v) (d := u)
      (C := (K : Set E)) (PointedCone.convex (K : PointedCone ℝ E)) isClosed_closure fun t ht ↦
        hCK ⟨v, subset_convexHull ℝ V hv, t • u,
          PointedCone.smul_mem _ ht (PointedCone.subset_hull hu), rfl⟩
    simpa using h 0 (zero_mem K)

end Generators

/-! ### Convex hulls of unions and generated cones -/

section Hulls

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

namespace IsPolyhedralSet

section Aux

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

private theorem closure_convexHull_iUnion_aux [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] {C : ι → Set E}
    (hC : ∀ i, IsPolyhedralSet (C i)) : IsPolyhedralSet (closure (convexHull ℝ (⋃ i, C i))) := by
  -- empty sets do not contribute
  have e : ⋃ i, C i = ⋃ i : {i // (C i).Nonempty}, C i := by
    ext x
    simp only [mem_iUnion, Subtype.exists, exists_prop]
    exact exists_congr fun i ↦ ⟨fun h ↦ ⟨⟨x, h⟩, h⟩, And.right⟩
  choose V U h using fun i ↦ (hC i).exists_finset
  have hne : ∀ i : {i // (C i).Nonempty}, (V i : Set E).Nonempty := fun ⟨i, hi⟩ ↦ by
    rw [h i] at hi
    exact convexHull_nonempty_iff.1 hi.of_add_left
  rw [e, iUnion_congr fun i : {i // (C i).Nonempty} ↦ h i,
    closure_convexHull_iUnion_convexHull_add_hull
      (V := fun i : {i // (C i).Nonempty} ↦ (V i : Set E)) (U := fun i ↦ (U i : Set E))
      (fun i ↦ (V i).finite_toSet) (fun i ↦ (U i).finite_toSet) hne]
  exact isPolyhedralSet_convexHull_add_hull (finite_iUnion fun i ↦ (V i).finite_toSet)
    (finite_iUnion fun i ↦ (U i).finite_toSet)

/-- The closed convex cone generated by a polyhedral set, possibly empty, is polyhedral in finite
dimension, part of [R, Theorem 19.7][R]. For nonempty sets
`ConvexAnalysis.IsPolyhedralSet.closure_hull_of_nonempty` holds in every dimension. -/
theorem closure_hull [FiniteDimensional ℝ E] {C : Set E} (hC : IsPolyhedralSet C) :
    IsPolyhedralSet (closure (PointedCone.hull ℝ C : Set E)) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simpa using isPolyhedralSet_singleton (0 : E)
  obtain ⟨V, U, rfl⟩ := hC.exists_finset
  rw [closure_hull_convexHull_add_hull V.finite_toSet U.finite_toSet
    (convexHull_nonempty_iff.1 hne.of_add_left)]
  exact isPolyhedralSet_hull (V.finite_toSet.union U.finite_toSet)

private theorem hull_of_zero_mem_aux [FiniteDimensional ℝ E] {C : Set E}
    (hC : IsPolyhedralSet C) (h0 : (0 : E) ∈ C) :
    IsPolyhedralSet (PointedCone.hull ℝ C : Set E) := by
  obtain ⟨V, U, rfl⟩ := hC.exists_finset
  have hne : (V : Set E).Nonempty := convexHull_nonempty_iff.1 (Set.Nonempty.of_add_left ⟨0, h0⟩)
  have e := closure_hull_convexHull_add_hull V.finite_toSet U.finite_toSet hne
  convert isPolyhedralSet_hull (V.finite_toSet.union U.finite_toSet) using 1
  refine Subset.antisymm (subset_closure.trans e.subset) (Submodule.span_le.2 (union_subset
    (fun v hv ↦ PointedCone.subset_hull
      (convexHull_subset_convexHull_add_hull _ _ (subset_convexHull ℝ _ hv)))
    fun u hu ↦ PointedCone.subset_hull ?_))
  have h := (recessionCone_convexHull_add_hull V.finite_toSet U.finite_toSet hne).ge
    (PointedCone.subset_hull hu) 0 h0
  simpa using h

end Aux

/-- Convex hulls commute with preimages under a linear map onto the space. -/
private theorem convexHull_preimage {m : ℕ} {q : E →L[ℝ] Fin m → ℝ} (hq : Function.Surjective q)
    (S : Set (Fin m → ℝ)) : convexHull ℝ (q ⁻¹' S) = q ⁻¹' convexHull ℝ S := by
  refine Subset.antisymm (convexHull_min (preimage_mono (subset_convexHull ℝ S))
    ((convex_convexHull ℝ S).linear_preimage (q : E →ₗ[ℝ] _))) fun x hx ↦ ?_
  have h : (q : E →ₗ[ℝ] Fin m → ℝ) '' convexHull ℝ (q ⁻¹' S) = convexHull ℝ S := by
    rw [LinearMap.image_convexHull]
    exact congrArg _ (image_preimage_eq S hq)
  obtain ⟨y, hy, hyx : q y = q x⟩ := h.ge hx
  have h1 : convexHull ℝ (q ⁻¹' S) ⊆ (fun z ↦ z + (x - y)) ⁻¹' convexHull ℝ (q ⁻¹' S) :=
    convexHull_min (fun z hz ↦ subset_convexHull ℝ _ (by simpa [hyx] using hz))
      ((convex_convexHull ℝ _).translate_preimage_left _)
  simpa using h1 hy

private theorem closure_preimage [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {m : ℕ}
    {q : E →L[ℝ] Fin m → ℝ} (hq : Function.Surjective q) (S : Set (Fin m → ℝ)) :
    closure (q ⁻¹' S) = q ⁻¹' closure S := by
  refine Subset.antisymm (q.continuous.closure_preimage_subset S) fun x hx ↦ ?_
  obtain ⟨g, hg⟩ := (q : E →ₗ[ℝ] Fin m → ℝ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hq)
  have hg' : ∀ w, q (g w) = w := fun w ↦ LinearMap.congr_fun hg w
  have hc : Continuous fun w ↦ x + g (w - q x) := by
    have := g.continuous_of_finiteDimensional
    fun_prop
  simpa using map_mem_closure hc hx fun w hw ↦ by simpa [hg'] using hw

/-- **The closed convex hull of the union of finitely many polyhedral sets is polyhedral**, part of
[R, Theorem 19.6][R], in every real topological vector space. The closure is needed: the convex hull
of a line and a point outside of it is not closed. The book's formula for this set by convex
combinations is not formalized. Some of the sets may be empty. -/
theorem closure_convexHull_iUnion [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {ι : Type*}
    [Finite ι] {C : ι → Set E} (hC : ∀ i, IsPolyhedralSet (C i)) :
    IsPolyhedralSet (closure (convexHull ℝ (⋃ i, C i))) := by
  obtain ⟨m, q, hq, h⟩ := exists_surjective_forall_eq_preimage hC
  choose D hD h using h
  rw [iUnion_congr h, ← preimage_iUnion, convexHull_preimage hq, closure_preimage hq]
  exact (closure_convexHull_iUnion_aux hD).preimage q

/-- The closed convex hull of the union of two polyhedral sets is polyhedral, special case of
[R, Theorem 19.6][R], in every real topological vector space. -/
theorem closure_convexHull_union [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {C D : Set E}
    (hC : IsPolyhedralSet C) (hD : IsPolyhedralSet D) :
    IsPolyhedralSet (closure (convexHull ℝ (C ∪ D))) := by
  rw [union_eq_iUnion]
  exact closure_convexHull_iUnion (Bool.forall_bool.2 ⟨hD, hC⟩)

/-- A cone that contains `q ⁻¹' D` and the kernel of `q` contains the preimage of the cone generated
by `D`. -/
private theorem mem_of_map_mem_hull {m : ℕ} {q : E →L[ℝ] Fin m → ℝ} (hq : Function.Surjective q)
    {D : Set (Fin m → ℝ)} {K : PointedCone ℝ E} (hDK : q ⁻¹' D ⊆ K)
    (hker : ∀ k, q k = 0 → k ∈ K) {x : E} (hx : q x ∈ PointedCone.hull ℝ D) : x ∈ K := by
  have h : PointedCone.hull ℝ D ≤ K.map (q : E →ₗ[ℝ] Fin m → ℝ) :=
    Submodule.span_le.2 fun w hw ↦ by
      obtain ⟨y, rfl⟩ := hq w
      exact ⟨y, hDK hw, rfl⟩
  obtain ⟨y, hy, hyx : q y = q x⟩ := h hx
  simpa using add_mem hy (hker (x - y) (by simp [hyx]))

/-- **The closed convex cone generated by a nonempty polyhedral set is polyhedral**, part of
[R, Theorem 19.7][R], in every real topological vector space. For the empty set the cone is `{0}`,
which is polyhedral only in finite dimension, see `ConvexAnalysis.IsPolyhedralSet.closure_hull`. The
book's formula for this cone as a union is not formalized. -/
theorem closure_hull_of_nonempty [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {C : Set E}
    (hC : IsPolyhedralSet C) (hne : C.Nonempty) :
    IsPolyhedralSet (closure (PointedCone.hull ℝ C : Set E)) := by
  obtain ⟨m, q, hq, D, hD, rfl⟩ := hC.exists_surjective_eq_preimage
  obtain ⟨x₀, hx₀⟩ := hne
  suffices h : closure (PointedCone.hull ℝ (q ⁻¹' D) : Set E) =
      q ⁻¹' closure (PointedCone.hull ℝ D : Set (Fin m → ℝ)) from
    h ▸ (closure_hull hD).preimage q
  refine Subset.antisymm (closure_minimal ?_ (isClosed_closure.preimage q.continuous)) ?_
  · have h : PointedCone.hull ℝ (q ⁻¹' D) ≤ (PointedCone.hull ℝ D).comap (q : E →ₗ[ℝ] _) :=
      Submodule.span_le.2 fun x hx ↦ PointedCone.subset_hull hx
    exact fun x hx ↦ subset_closure (h hx)
  · rw [← closure_preimage hq]
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    refine mem_of_map_mem_hull (K := Submodule.closure (PointedCone.hull ℝ (q ⁻¹' D))) hq
      (PointedCone.subset_hull.trans subset_closure) (fun k hk ↦ ?_) hx
    -- `t (x₀ + t⁻¹ k)` lies in the cone and tends to `k` for `t → 0`
    have h1 : Tendsto (fun t : ℝ ↦ t • x₀ + k) (𝓝[>] 0) (𝓝 k) := by
      have h : Continuous fun t : ℝ ↦ t • x₀ + k := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
    have ht' : (0 : ℝ) < t := ht
    have h2 : t • x₀ + k = t • (x₀ + t⁻¹ • k) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht'.ne', one_smul]
    rw [h2]
    exact PointedCone.smul_mem _ ht'.le (PointedCone.subset_hull (by simpa [hk] using hx₀))

/-- **The convex cone generated by a polyhedral set that contains the origin is polyhedral**,
[R, Corollary 19.7.1][R], in every dimension; in particular it is closed. -/
theorem hull_of_zero_mem {C : Set E} (hC : IsPolyhedralSet C) (h0 : (0 : E) ∈ C) :
    IsPolyhedralSet (PointedCone.hull ℝ C : Set E) := by
  obtain ⟨m, q, hq, D, hD, rfl⟩ := hC.exists_surjective_eq_preimage
  have h0' : (0 : Fin m → ℝ) ∈ D := by simpa using h0
  convert (hull_of_zero_mem_aux hD h0').preimage q using 1
  refine Subset.antisymm ?_ fun x hx ↦ mem_of_map_mem_hull hq PointedCone.subset_hull
    (fun k hk ↦ PointedCone.subset_hull (by simpa [hk] using h0')) hx
  have h : PointedCone.hull ℝ (q ⁻¹' D) ≤ (PointedCone.hull ℝ D).comap (q : E →ₗ[ℝ] _) :=
    Submodule.span_le.2 fun x hx ↦ PointedCone.subset_hull hx
  exact h

end IsPolyhedralSet

end Hulls

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- **Polytopes**, special case of [R, Theorem 19.1][R] for bounded sets: in finite dimension the
bounded polyhedral sets are the convex hulls of finite sets. -/
theorem isPolyhedralSet_and_isBounded_iff_exists_finset [FiniteDimensional ℝ E] :
    IsPolyhedralSet C ∧ IsBounded C ↔ ∃ V : Finset E, C = convexHull ℝ (V : Set E) := by
  constructor
  · rintro ⟨hC, hb⟩
    obtain ⟨V, U, rfl⟩ := hC.exists_finset
    refine ⟨V, ?_⟩
    rcases (V : Set E).eq_empty_or_nonempty with hV | hV
    · simp [hV]
    · have h := recessionCone_subset_singleton_of_isBounded hb
        ((convexHull_nonempty_iff.2 hV).add ⟨0, zero_mem (PointedCone.hull ℝ (U : Set E))⟩)
      rw [recessionCone_convexHull_add_hull V.finite_toSet U.finite_toSet hV] at h
      rw [show (PointedCone.hull ℝ (U : Set E) : Set E) = {0} from
        h.antisymm (singleton_subset_iff.2 (zero_mem _)), add_singleton]
      simp
  · rintro ⟨V, rfl⟩
    exact ⟨isPolyhedralSet_convexHull V.finite_toSet,
      isBounded_convexHull.2 V.finite_toSet.isBounded⟩

/-- A nonempty bounded polyhedral set exists only in finite dimension: the common zeros of its
functionals are directions of recession. -/
theorem IsPolyhedralSet.finiteDimensional_of_isBounded (hC : IsPolyhedralSet C)
    (hne : C.Nonempty) (hb : IsBounded C) : FiniteDimensional ℝ E := by
  obtain ⟨m, q, -, D, -, rfl⟩ := hC.exists_surjective_eq_preimage
  refine FiniteDimensional.of_injective (q : E →ₗ[ℝ] Fin m → ℝ)
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v (hv : q v = 0) ↦ ?_))
  exact recessionCone_subset_singleton_of_isBounded hb hne fun x hx ↦ by simpa [hv] using hx

/-- The convex hull of the union of two bounded polyhedral sets is polyhedral, in every dimension;
no closure is needed. -/
theorem IsPolyhedralSet.convexHull_union {D : Set E} (hC : IsPolyhedralSet C)
    (hD : IsPolyhedralSet D) (hCb : IsBounded C) (hDb : IsBounded D) :
    IsPolyhedralSet (convexHull ℝ (C ∪ D)) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · rwa [empty_union, hD.convex.convexHull_eq]
  have := hC.finiteDimensional_of_isBounded hne hCb
  obtain ⟨V, rfl⟩ := isPolyhedralSet_and_isBounded_iff_exists_finset.1 ⟨hC, hCb⟩
  obtain ⟨W, rfl⟩ := isPolyhedralSet_and_isBounded_iff_exists_finset.1 ⟨hD, hDb⟩
  rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right]
  exact isPolyhedralSet_convexHull (V.finite_toSet.union W.finite_toSet)

end Bounded

/-! ### Cones -/

section Cones

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {K : PointedCone ℝ E}

/-- A cone is a polyhedral set if and only if it is given by finitely many *homogeneous*
inequalities, Mathlib's `PointedCone.DualFG` for the pairing with the continuous dual, in every
dimension. -/
theorem isPolyhedralSet_pointedCone_iff_dualFG :
    IsPolyhedralSet (K : Set E) ↔ K.DualFG (topDualPairing ℝ E) := by
  classical
  constructor
  · rintro ⟨n, c, d, h⟩
    have hd : ∀ j, 0 ≤ d j := fun j ↦ by simpa using h.subset (zero_mem K) j
    refine ⟨Finset.univ.image fun j ↦ -c j, ?_⟩
    have hrec := recessionCone_setOf_forall_le (fun j ↦ (c j : E →ₗ[ℝ] ℝ)) d ⟨0, by simpa using hd⟩
    simp only [ContinuousLinearMap.coe_coe] at hrec
    rw [← h, recessionCone_pointedCone] at hrec
    refine SetLike.coe_injective (hrec ▸ ?_)
    ext x
    simp
  · rintro ⟨s, rfl⟩
    refine .of_finite (fun φ : s ↦ -(φ : E →L[ℝ] ℝ)) (fun _ ↦ 0) fun x ↦ ?_
    simp

/-- In finite dimension a cone is a polyhedral set if and only if it is finitely generated, special
case of [R, Theorem 19.1][R] for cones. -/
theorem isPolyhedralSet_pointedCone_iff_fg [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] : IsPolyhedralSet (K : Set E) ↔ K.FG := by
  rw [isPolyhedralSet_pointedCone_iff_dualFG, PointedCone.fg_iff_dualFG (p := topDualPairing ℝ E)]
  exact fun φ ↦ ⟨LinearMap.toContinuousLinearMap φ, rfl⟩

end Cones

end ConvexAnalysis
