/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.MinkowskiWeyl
public import ConvexAnalysis.PolyhedralDuality
public import ConvexAnalysis.Recession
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
  (`ConvexAnalysis.isPolyhedralSet_pi_Icc`, `ConvexAnalysis.isPolyhedralSet_simplex`, …), affine
  subspaces (`ConvexAnalysis.isPolyhedralSet_affineSubspace`), intersections, products, preimages,
  translates, multiples.
* **`ConvexAnalysis.isPolyhedralSet_iff_exists_finset`**: the theorem of Minkowski and Weyl.
* `ConvexAnalysis.isPolyhedralSet_and_isBounded_iff_exists_finset`: bounded polyhedral sets are the
  convex hulls of finite sets.
* `ConvexAnalysis.isPolyhedralSet_pointedCone_iff_fg`,
  `ConvexAnalysis.isPolyhedralSet_pointedCone_iff_dualFG`: polyhedral cones.
* **`ConvexAnalysis.IsPolyhedralSet.image`**, **`ConvexAnalysis.IsPolyhedralSet.add`**: images and
  sums.
* `ConvexAnalysis.IsPolyhedralSet.exists_isMinOn`: a linear functional bounded below attains its
  minimum.
* `ConvexAnalysis.IsPolyhedralSet.recessionCone`,
  `ConvexAnalysis.recessionCone_convexHull_add_hull`: the recession cone, from the inequalities and
  from the generators.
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

*Finite dimension.* It is needed for both directions of the theorem of Minkowski and Weyl and for
the target of a linear image: by `ConvexAnalysis.isPolyhedralSet_singleton_iff` a point is not
polyhedral in an infinite-dimensional space, although it is the convex hull of a finite set and the
image of `{0}` under a linear map from `ℝ`. It is not needed for the source of an image, nor for
sums, since a polyhedral set is the preimage of a polyhedral set in some `Fin n → ℝ`.

*Use.* Separation of polyhedral sets is in `ConvexAnalysis.PolyhedralSeparation`, optimality
conditions over them in `ConvexAnalysis.PolyhedralOptimality`, the attained minimum of a concave
function on them in `ConvexAnalysis.ConcaveSuccessiveApproximation`. The set of right-hand sides
with a solution (`ConvexAnalysis.isPolyhedralSet_setOf_exists_forall_le`) is the form that Hoffman's
bound and the feasibility constraints of a two-stage problem need.

*Not formalized*: the characterization by finitely many faces in [R, Theorem 19.1][R], and the
formulas for the sets in Theorems 19.6 and 19.7 of the book.

*Relation to other libraries* (December 2026). Mathlib has no predicate for these sets, and no open
pull request on them was found. Its `Convexity.IsPolytope` is stated for abstract convex spaces,
with no link to `convexHull` yet, so the results here use `convexHull`. TauCeti has
`IsConvexPolyhedron` (continuous affine functions `g i x ≤ 0`) with the theorem of Minkowski and
Weyl, polytopes and affine images from a source of any dimension; ReasBook has the theorems of
[R, Section 19][R] on `Fin n → ℝ`. No code was taken from them.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 19.

## Tags

polyhedral set, polyhedron, polytope, Minkowski–Weyl theorem, recession cone, linear image,
half-space
-/

@[expose] public section

open Set Filter Topology Bornology Module
open scoped Pointwise InnerProductSpace

namespace ConvexAnalysis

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

/-- A translate of a polyhedral set is polyhedral. -/
theorem vadd (hC : IsPolyhedralSet C) (v : E) : IsPolyhedralSet (v +ᵥ C) := by
  convert hC.preimage_add_const (.id ℝ E) (-v) using 1
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  simp [add_comm]

/-- A nonzero multiple of a polyhedral set is polyhedral, part of [R, Theorem 19.5][R]. For the
multiple `0` the space must have finite dimension, by
`ConvexAnalysis.isPolyhedralSet_singleton_iff`. -/
theorem smul [ContinuousConstSMul ℝ E] (hC : IsPolyhedralSet C) {t : ℝ} (ht : t ≠ 0) :
    IsPolyhedralSet (t • C) := by
  convert hC.preimage (t⁻¹ • .id ℝ E) using 1
  ext x
  simp [mem_smul_set_iff_inv_smul_mem₀ ht]

/-- The reflection of a polyhedral set at the origin is polyhedral. -/
theorem neg [ContinuousConstSMul ℝ E] (hC : IsPolyhedralSet C) : IsPolyhedralSet (-C) := by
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
generated by a finite set. The third equivalent condition of the book, on faces, is not treated.
Both directions need finite dimension: in an infinite-dimensional space a point is not polyhedral
(`ConvexAnalysis.isPolyhedralSet_singleton_iff`), and the whole space is polyhedral, but not
generated by a finite set. -/
theorem isPolyhedralSet_iff_exists_finset {C : Set F} : IsPolyhedralSet C ↔ ∃ V U : Finset F,
    C = convexHull ℝ (V : Set F) + (PointedCone.hull ℝ (U : Set F) : Set F) :=
  ⟨IsPolyhedralSet.exists_finset, fun ⟨V, U, h⟩ ↦
    h ▸ isPolyhedralSet_convexHull_add_hull V.finite_toSet U.finite_toSet⟩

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

end Target

/-- **The sum of two polyhedral sets is polyhedral**, more general than [R, Corollary 19.3.2][R]:
the space may have any dimension. In particular the sum is closed. -/
theorem IsPolyhedralSet.add (hC : IsPolyhedralSet C) (hD : IsPolyhedralSet D) :
    IsPolyhedralSet (C + D) := by
  -- `C` is the preimage of its image under finitely many functionals, and so is `C + D`
  obtain ⟨n, c, d, rfl⟩ := id hC
  set q : E →L[ℝ] Fin n → ℝ := .pi c
  have h : {x | ∀ j, c j x ≤ d j} + D =
      q ⁻¹' ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 + p.2) ''
        ((q '' {x | ∀ j, c j x ≤ d j}) ×ˢ (q '' D))) := by
    ext x
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨(q y, q z), ⟨mem_image_of_mem q hy, mem_image_of_mem q hz⟩, (map_add q y z).symm⟩
    · rintro ⟨⟨_, _⟩, ⟨⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩⟩, h⟩
      refine ⟨x - z, fun j ↦ ?_, z, hz, sub_add_cancel x z⟩
      have h1 : c j y + c j z = c j x := congrFun h j
      rw [map_sub]
      linarith [hy j]
  rw [h]
  exact (((hC.image (q : E →ₗ[ℝ] Fin n → ℝ)).prod (hD.image (q : E →ₗ[ℝ] Fin n → ℝ))).image
    (LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ) + LinearMap.snd ℝ _ _)).preimage q

/-- The difference `C - D` of two polyhedral sets is polyhedral, in every dimension. -/
theorem IsPolyhedralSet.sub [ContinuousConstSMul ℝ E] (hC : IsPolyhedralSet C)
    (hD : IsPolyhedralSet D) : IsPolyhedralSet (C - D) :=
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
theorem isPolyhedralSet_singleton_iff {x : F} : IsPolyhedralSet {x} ↔ FiniteDimensional ℝ F :=
  ⟨finiteDimensional_of_isPolyhedralSet_singleton, fun _ ↦ by
    simpa using isPolyhedralSet_convexHull (finite_singleton x)⟩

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

/-- A linear functional that is bounded below on a nonempty polyhedral set attains its minimum
there, in every dimension and without continuity of the functional. -/
theorem IsPolyhedralSet.exists_isMinOn (hC : IsPolyhedralSet C) (hne : C.Nonempty)
    (ℓ : E →ₗ[ℝ] ℝ) (hb : BddBelow (ℓ '' C)) : ∃ x ∈ C, IsMinOn ℓ C x := by
  obtain ⟨x, hx, h⟩ := (hC.image ℓ).isClosed.csInf_mem (hne.image ℓ) hb
  exact ⟨x, hx, isMinOn_iff.2 fun y hy ↦ h ▸ csInf_le hb (mem_image_of_mem ℓ hy)⟩

end FiniteDimensional

/-! ### Generators and recession cones -/

section Generators

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The recession cone of a polyhedral set is polyhedral, part of [R, Theorem 19.5][R], in every
dimension. -/
theorem IsPolyhedralSet.recessionCone {C : Set E} (hC : IsPolyhedralSet C) :
    IsPolyhedralSet (recessionCone C) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨n, c, d, rfl⟩ := hC
  have h := recessionCone_setOf_forall_le (fun j ↦ (c j : E →ₗ[ℝ] ℝ)) d hne
  exact h ▸ isPolyhedralSet_setOf_forall_le c _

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

/-- The recession cone of a nonempty set given by finitely many generators is the cone generated by
its directions, part of [R, Theorem 19.5][R], in every Hausdorff topological vector space. -/
theorem recessionCone_convexHull_add_hull (hV : V.Finite) (hU : U.Finite) (hne : V.Nonempty) :
    recessionCone (convexHull ℝ V + (PointedCone.hull ℝ U : Set E)) = PointedCone.hull ℝ U := by
  refine Subset.antisymm (fun u hu ↦ ?_) ?_
  · set K := PointedCone.hull ℝ (V ×ˢ {(1 : ℝ)} ∪ U ×ˢ {(0 : ℝ)})
    have hK : IsClosed (K : Set (E × ℝ)) := isClosed_of_fg (Submodule.fg_span
      ((hV.prod (finite_singleton _)).union (hU.prod (finite_singleton _))))
    obtain ⟨v, hv⟩ := hne
    refine (mem_hull_iff_prod_zero_mem_hull (V := V)).2 ?_
    -- `(v + n u, 1) / n` lies in the closed cone `K` and tends to `(u, 0)`
    have h1 : ∀ᶠ n : ℕ in atTop, ((n : ℝ)⁻¹ • v + u, (n : ℝ)⁻¹) ∈ K := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      have h := mem_convexHull_add_hull_iff.1 (nsmul_mem_recessionCone hu n v
        ⟨v, subset_convexHull ℝ V hv, 0, zero_mem _, add_zero v⟩)
      convert PointedCone.smul_mem K (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) n)) h using 1
      rw [← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_mk, smul_add, smul_smul, inv_mul_cancel₀ hn',
        one_smul, smul_eq_mul, mul_one]
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ • v + u, (n : ℝ)⁻¹)) atTop (𝓝 (u, 0)) := by
      have h := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using ((h.smul_const v).add_const u).prodMk_nhds h
    exact hK.mem_of_tendsto h2 h1
  · rintro u hu _ ⟨v, hv, w, hw, rfl⟩
    exact ⟨v, hv, w + u, add_mem hw hu, (add_assoc _ _ _).symm⟩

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
    hsub i ⟨v, subset_convexHull ℝ _ hv, 0, zero_mem _, add_zero v⟩) hK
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
  have hVC : V ⊆ C := fun v hv ↦ ⟨v, subset_convexHull ℝ V hv, 0, zero_mem _, add_zero v⟩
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

namespace IsPolyhedralSet

variable [FiniteDimensional ℝ E]

/-- The closed convex hull of the union of finitely many polyhedral sets is polyhedral, part of
[R, Theorem 19.6][R]. The closure is needed: the convex hull of a line and a point outside of it is
not closed. The book's formula for this set by convex combinations is not formalized. Some of the
sets may be empty. -/
theorem closure_convexHull_iUnion {ι : Type*} [Finite ι] {C : ι → Set E}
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

/-- The closed convex cone generated by a polyhedral set is polyhedral, part of
[R, Theorem 19.7][R]. The book's formula for this cone as a union is not formalized. -/
theorem closure_hull {C : Set E} (hC : IsPolyhedralSet C) :
    IsPolyhedralSet (closure (PointedCone.hull ℝ C : Set E)) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simpa using isPolyhedralSet_singleton_iff.2 ‹FiniteDimensional ℝ E›
  obtain ⟨V, U, rfl⟩ := hC.exists_finset
  rw [closure_hull_convexHull_add_hull V.finite_toSet U.finite_toSet
    (convexHull_nonempty_iff.1 hne.of_add_left)]
  exact isPolyhedralSet_hull (V.finite_toSet.union U.finite_toSet)

/-- The convex cone generated by a polyhedral set that contains the origin is polyhedral,
[R, Corollary 19.7.1][R]; in particular it is closed. -/
theorem hull_of_zero_mem {C : Set E} (hC : IsPolyhedralSet C) (h0 : (0 : E) ∈ C) :
    IsPolyhedralSet (PointedCone.hull ℝ C : Set E) := by
  obtain ⟨V, U, rfl⟩ := hC.exists_finset
  have hne : (V : Set E).Nonempty := convexHull_nonempty_iff.1 (Set.Nonempty.of_add_left ⟨0, h0⟩)
  have e := closure_hull_convexHull_add_hull V.finite_toSet U.finite_toSet hne
  convert isPolyhedralSet_hull (V.finite_toSet.union U.finite_toSet) using 1
  refine Subset.antisymm (subset_closure.trans e.subset) (Submodule.span_le.2 (union_subset
    (fun v hv ↦ PointedCone.subset_hull ⟨v, subset_convexHull ℝ _ hv, 0, zero_mem _, add_zero v⟩)
    fun u hu ↦ PointedCone.subset_hull ?_))
  have h := (recessionCone_convexHull_add_hull V.finite_toSet U.finite_toSet hne).ge
    (PointedCone.subset_hull hu) 0 h0
  simpa using h

end IsPolyhedralSet

end Generators

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- **Polytopes**, the bounded case of [R, Theorem 19.1][R]: in finite dimension the bounded
polyhedral sets are the convex hulls of finite sets. -/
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

/-- The convex hull of the union of two bounded polyhedral sets is polyhedral; no closure is needed.
-/
theorem IsPolyhedralSet.convexHull_union [FiniteDimensional ℝ E] {D : Set E}
    (hC : IsPolyhedralSet C) (hD : IsPolyhedralSet D) (hCb : IsBounded C) (hDb : IsBounded D) :
    IsPolyhedralSet (convexHull ℝ (C ∪ D)) := by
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

/-- In finite dimension a cone is a polyhedral set if and only if it is finitely generated, the case
of cones of [R, Theorem 19.1][R]. -/
theorem isPolyhedralSet_pointedCone_iff_fg [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] : IsPolyhedralSet (K : Set E) ↔ K.FG := by
  rw [isPolyhedralSet_pointedCone_iff_dualFG, PointedCone.fg_iff_dualFG (p := topDualPairing ℝ E)]
  exact fun φ ↦ ⟨LinearMap.toContinuousLinearMap φ, rfl⟩

end Cones

end ConvexAnalysis
