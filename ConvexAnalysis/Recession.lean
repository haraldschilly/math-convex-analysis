/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.FenchelMoreau
public import ConvexAnalysis.WeakConvergence
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Analysis.Normed.Affine.AsymptoticCone

/-!
# Recession cones, recession functions and existence of minimizers

The recession cone `rec C = {d | C + d ⊆ C}` of a set `C` collects the directions in which `C`
recedes; for a closed convex `C` it is Mathlib's asymptotic cone `asymptoticCone ℝ C`, and one
half-line in `C` already gives a direction of recession. The recession function
`rec f d = ⨆ x ∈ dom f, f (x + d) - f x` of a proper function `f : E → EReal` is the function whose
epigraph is the recession cone of the epigraph of `f`. With them, minimizers of a convex function
exist in finite dimension under a condition at infinity weaker than coercivity: no direction of
recession.

## Main definitions

* `ConvexAnalysis.recessionCone C`: the recession cone `{d | ∀ x ∈ C, x + d ∈ C}` [BC], and
  `ConvexAnalysis.Convex.recessionPointedCone` for a convex `C`, as a `PointedCone`.
* `ConvexAnalysis.Convex.linealitySpace`: the lineality space `rec C ∩ -rec C`, as a subspace.
* `ConvexAnalysis.recessionFunction f`: the recession function
  `rec f d = ⨆ x ∈ dom f, f (x + d) - f x` [BC], written `f0⁺` in [R].

## Main statements

Recession cones:
* `ConvexAnalysis.Convex.mem_recessionCone_iff`: for convex `C`, `d ∈ rec C` iff
  `x + t • d ∈ C` for all `x ∈ C`, `t ≥ 0` (the definition of [R]); `rec C` is a convex cone.
* `ConvexAnalysis.Convex.mem_recessionCone_iff_of_mem`: for closed convex `C` and `x ∈ C`,
  `d ∈ rec C` iff the half-line `x + t • d`, `t ≥ 0`, lies in `C`;
  `ConvexAnalysis.Convex.recessionCone_eq_asymptoticCone`,
  `ConvexAnalysis.Convex.isClosed_recessionCone` and `ConvexAnalysis.Convex.recessionCone_iInter`.
* `ConvexAnalysis.Convex.isBounded_iff_recessionCone_subset`: in finite dimension a nonempty closed
  convex set is bounded iff `rec C = {0}`; in every normed space bounded sets have `rec C ⊆ {0}`.
* `ConvexAnalysis.recessionCone_preimage_of_surjective`,
  `ConvexAnalysis.Convex.recessionCone_preimage`, `ConvexAnalysis.Convex.recessionCone_inter`,
  `ConvexAnalysis.recessionCone_prod`: preimages, intersections and products.
* `ConvexAnalysis.Convex.preimage_mkQ_image_mkQ`, `ConvexAnalysis.Convex.isClosed_image_mkQ` and
  `ConvexAnalysis.Convex.linealitySpace_image_mkQ`: a closed convex set is the preimage of its image
  in the quotient by its lineality space, and this image is closed, convex and contains no line;
  `ConvexAnalysis.Convex.linealitySpace_eq_bot_iff`: the lineality space is `0` iff the set contains
  no line; `ConvexAnalysis.Convex.eq_add_inter_of_codisjoint`: `C = K + (C ∩ L)`.
* `ConvexAnalysis.recessionCone_pointedCone` (`rec K = K` for a convex cone) and
  `ConvexAnalysis.recessionCone_setOf_forall_le` (solution sets of linear inequalities).

Recession functions, for proper `f` except in the first statement:
* `ConvexAnalysis.epigraph_recessionFunction`: `epi (rec f) = rec (epi f)`;
  `ConvexAnalysis.ConvexFun.convexFun_recessionFunction`,
  `ConvexAnalysis.ConvexFun.recessionFunction_smul` (positive homogeneity),
  `ConvexAnalysis.lowerSemicontinuous_recessionFunction`,
  `ConvexAnalysis.IsProper.isProper_recessionFunction`,
  `ConvexAnalysis.recessionFunction_convexIndicator` (`rec ι_C = ι_{rec C}`),
  `ConvexAnalysis.IsProper.recessionFunction_nonneg` (`rec f ≥ 0` if `f` is bounded below).
* `ConvexAnalysis.ConvexFun.recessionFunction_le_coe_iff_of_le`: for lower semicontinuous convex
  `f`, `rec f d ≤ η` iff `f (x + t • d) ≤ ξ + t η` for all `t ≥ 0`, at any point `(x, ξ)` of the
  epigraph; `ConvexAnalysis.ConvexFun.recessionFunction_eq_iSup` and
  `ConvexAnalysis.ConvexFun.tendsto_recessionFunction`: `rec f d` is the supremum and the limit of
  the difference quotients `(f (x + t • d) - f x) / t`.
* `ConvexAnalysis.ConvexFun.recessionFunction_add`,
  `ConvexAnalysis.ConvexFun.recessionFunction_sum`: `rec (f + g) = rec f + rec g`, if the domains
  have a common point.
* `ConvexAnalysis.ConvexFun.recessionCone_setOf_le`: all nonempty sublevel sets have the recession
  cone `{d | rec f d ≤ 0}`.
* `ConvexAnalysis.ConvexFun.recessionFunction_eq_supportFunction`: `rec f = σ_{dom f*}`, and
  `ConvexAnalysis.ConvexFun.recessionFunction_fenchelConjugate`: `rec f* = σ_{dom f}`.

Existence of minimizers:
* `ConvexAnalysis.ConvexFun.exists_isMinOn_of_isBounded_setOf_le`: in a Hilbert space, a lower
  semicontinuous convex function with a nonempty bounded sublevel set has a minimizer (weak
  compactness).
* `ConvexAnalysis.ConvexFun.exists_isMinOn_of_recessionFunction_pos`: **existence of minimizers
  without coercivity**, in finite dimension, if `rec f d > 0` for every `d ≠ 0`; and
  `ConvexAnalysis.ConvexFun.recessionFunction_pos_iff`: this holds iff the set of minimizers is
  nonempty and bounded.
* The existence of minimizers if every direction of recession is a direction of constancy, and over
  closed and polyhedral sets, is in `ConvexAnalysis.ExistenceMinimizers`.

## Implementation notes

The recession cone is defined for every set by the formula of [BC, Definition 6.48][BC], with
`rec ∅ = univ`, and the recession function for every `f` by the formula of
[BC, Definition 9.28][BC]; the results assume convexity, closedness and properness where they need
them. Mathlib's `asymptoticCone` (Attila Gáspár) defines the asymptotic cone of any set by a
filter; for nonempty closed convex sets it agrees with the recession cone, and the boundedness
criterion in finite dimension, `isBounded_iff_asymptoticCone_subset_singleton`, is Mathlib's.

In infinite dimension, `rec f d > 0` for all `d ≠ 0` does not give bounded sublevel sets, and the
existence results there assume a bounded sublevel set instead
(`ConvexAnalysis.ConvexFun.exists_isMinOn_of_isBounded_setOf_le`).

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Sections 6.5, 9.4 and 11.4, Proposition 13.49.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Sections 8, 9,
  13 and 27.

## Tags

recession cone, asymptotic cone, recession function, direction of recession, direction of
constancy, existence of minimizers, coercivity
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped InnerProductSpace

namespace ConvexAnalysis

section Cone

variable {E : Type*} [AddCommGroup E] {C : Set E} {d e x : E}

/-- The **recession cone** `rec C = {d | C + d ⊆ C}` of a set `C` [BC, Definition 6.48][BC]: the
directions `d` with `x + d ∈ C` for every `x ∈ C`. For convex `C` it is the set of `d` with
`x + t • d ∈ C` for all `x ∈ C` and `t ≥ 0` (`ConvexAnalysis.Convex.mem_recessionCone_iff`), the
definition of [R, Section 8][R]. The empty set has `rec ∅ = univ`. -/
def recessionCone (C : Set E) : Set E := {d | ∀ x ∈ C, x + d ∈ C}

/-- `d ∈ rec C` iff `x + d ∈ C` for every `x ∈ C`. -/
theorem mem_recessionCone : d ∈ recessionCone C ↔ ∀ x ∈ C, x + d ∈ C :=
  Iff.rfl

/-- `0` lies in every recession cone. -/
theorem zero_mem_recessionCone (C : Set E) : (0 : E) ∈ recessionCone C := fun x hx ↦ by
  rwa [add_zero]

/-- Recession cones are closed under addition. -/
theorem add_mem_recessionCone (hd : d ∈ recessionCone C) (he : e ∈ recessionCone C) :
    d + e ∈ recessionCone C := fun x hx ↦ by
  rw [← add_assoc]
  exact he _ (hd x hx)

/-- Recession cones are closed under multiplication by natural numbers. -/
theorem nsmul_mem_recessionCone (hd : d ∈ recessionCone C) (n : ℕ) :
    n • d ∈ recessionCone C := by
  induction n with
  | zero => simpa using zero_mem_recessionCone C
  | succ n ih => rw [succ_nsmul]; exact add_mem_recessionCone ih hd

/-- Every direction is a direction of recession of the empty set. -/
@[simp]
theorem recessionCone_empty : recessionCone (∅ : Set E) = univ := by
  ext d
  simp [mem_recessionCone]

/-- The recession cone of the whole space is the whole space. -/
@[simp]
theorem recessionCone_univ : recessionCone (univ : Set E) = univ := by
  ext d
  simp [mem_recessionCone]

/-- The recession cones of a family of sets have their intersection in the recession cone of the
intersection; equality holds for closed convex sets with a common point
(`ConvexAnalysis.Convex.recessionCone_iInter`). -/
theorem iInter_recessionCone_subset {ι : Sort*} (C : ι → Set E) :
    ⋂ i, recessionCone (C i) ⊆ recessionCone (⋂ i, C i) := fun _ hd x hx ↦
  mem_iInter.2 fun i ↦ mem_iInter.1 hd i x (mem_iInter.1 hx i)

variable [Module ℝ E]

/-- In a convex set, every half-line `x + t • d`, `t ≥ 0`, from a point `x ∈ C` in a direction
`d ∈ rec C` stays in `C` [R, Theorem 8.1][R]. -/
theorem Convex.add_smul_mem_of_mem_recessionCone (hC : Convex ℝ C) (hd : d ∈ recessionCone C)
    (hx : x ∈ C) {t : ℝ} (ht : 0 ≤ t) : x + t • d ∈ C := by
  obtain ⟨n, hn⟩ := exists_nat_ge t
  rcases ht.eq_or_lt with rfl | ht'
  · simpa using hx
  have hn0 : (0 : ℝ) < n := ht'.trans_le hn
  have hxn : x + (n : ℝ) • d ∈ C := by
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem_recessionCone hd n x hx
  have h := hC.add_smul_mem hx hxn ⟨div_nonneg ht hn0.le, (div_le_one hn0).2 hn⟩
  rwa [smul_smul, div_mul_cancel₀ t hn0.ne'] at h

/-- For a convex set, `d ∈ rec C` iff `x + t • d ∈ C` for all `x ∈ C` and `t ≥ 0`, the definition
of the recession cone in [R, Section 8][R]; the equivalence is [R, Theorem 8.1][R]. -/
theorem Convex.mem_recessionCone_iff (hC : Convex ℝ C) :
    d ∈ recessionCone C ↔ ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → x + t • d ∈ C :=
  ⟨fun hd _ hx _ ht ↦ Convex.add_smul_mem_of_mem_recessionCone hC hd hx ht,
    fun h x hx ↦ by simpa using h x hx 1 zero_le_one⟩

/-- The recession cone of a convex set is a cone: it is closed under multiplication by `t ≥ 0`
[BC, Proposition 6.49][BC], [R, Theorem 8.1][R]. -/
theorem Convex.smul_mem_recessionCone (hC : Convex ℝ C) (hd : d ∈ recessionCone C) {t : ℝ}
    (ht : 0 ≤ t) : t • d ∈ recessionCone C := fun _ hx ↦
  Convex.add_smul_mem_of_mem_recessionCone hC hd hx ht

/-- The recession cone of a convex set is convex [BC, Proposition 6.49][BC],
[R, Theorem 8.1][R]. -/
theorem Convex.convex_recessionCone (hC : Convex ℝ C) : Convex ℝ (recessionCone C) :=
  fun _ hd _ he _ _ ha hb _ ↦
    add_mem_recessionCone (Convex.smul_mem_recessionCone hC hd ha)
      (Convex.smul_mem_recessionCone hC he hb)

/-- The recession cone of a convex set as a `PointedCone`, a convex cone containing `0`
[BC, Proposition 6.49][BC], [R, Theorem 8.1][R]. -/
def Convex.recessionPointedCone (hC : Convex ℝ C) : PointedCone ℝ E where
  carrier := recessionCone C
  add_mem' := add_mem_recessionCone
  zero_mem' := zero_mem_recessionCone C
  smul_mem' c _ hd := Convex.smul_mem_recessionCone hC hd c.2

/-- The underlying set of `ConvexAnalysis.Convex.recessionPointedCone` is the recession cone. -/
@[simp]
theorem Convex.coe_recessionPointedCone (hC : Convex ℝ C) :
    (Convex.recessionPointedCone hC : Set E) = recessionCone C :=
  rfl

/-- A convex cone containing `0` is its own recession cone. [BC, Corollary 6.50][BC] states this
for nonempty closed convex cones. -/
@[simp]
theorem recessionCone_pointedCone (K : PointedCone ℝ E) : recessionCone (K : Set E) = K := by
  ext d
  refine ⟨fun hd ↦ by simpa using hd 0 K.zero_mem, fun hd x hx ↦ K.add_mem hx hd⟩

end Cone

section ClosedCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {C : Set E} {d x : E}

/-- If a closed convex set contains one half-line `x + t • d`, `t ≥ 0`, then `d ∈ rec C`: the
half-lines in direction `d` from all points of `C` lie in `C`, part of [R, Theorem 8.3][R], which
also has the statement for the relative interior. The proof goes through Mathlib's asymptotic cone
(`Convex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone`). -/
theorem Convex.mem_recessionCone_of_forall_add_smul_mem (hC : Convex ℝ C) (hcl : IsClosed C)
    (h : ∀ t : ℝ, 0 ≤ t → x + t • d ∈ C) : d ∈ recessionCone C := by
  have hd : d ∈ asymptoticCone ℝ C := by
    rw [mem_asymptoticCone_iff]
    refine tendsto_id.atTop_smul_const_tendsto_asymptoticNhds d |>.asymptoticNhds_vadd_const x
      |>.frequently (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    simpa [vadd_eq_add, add_comm] using h t ht
  intro y hy
  simpa [vadd_eq_add, add_comm] using
    hC.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hcl zero_le_one hd hy

/-- For a closed convex set and a point `x ∈ C`, `d ∈ rec C` iff the half-line `x + t • d`,
`t ≥ 0`, lies in `C`: the recession cone does not depend on the base point, part of
[R, Theorem 8.3][R]. -/
theorem Convex.mem_recessionCone_iff_of_mem (hC : Convex ℝ C) (hcl : IsClosed C) (hx : x ∈ C) :
    d ∈ recessionCone C ↔ ∀ t : ℝ, 0 ≤ t → x + t • d ∈ C :=
  ⟨fun hd _ ht ↦ Convex.add_smul_mem_of_mem_recessionCone hC hd hx ht,
    Convex.mem_recessionCone_of_forall_add_smul_mem hC hcl⟩

/-- The recession cone of a nonempty set lies in Mathlib's asymptotic cone: if `x ∈ C` and
`d ∈ rec C`, then `x + n • d ∈ C` for all `n : ℕ`. -/
theorem recessionCone_subset_asymptoticCone (hne : C.Nonempty) :
    recessionCone C ⊆ asymptoticCone ℝ C := by
  obtain ⟨x, hx⟩ := hne
  intro d hd
  rw [mem_asymptoticCone_iff]
  refine tendsto_natCast_atTop_atTop.atTop_smul_const_tendsto_asymptoticNhds d
    |>.asymptoticNhds_vadd_const x |>.frequently (Eventually.of_forall fun n ↦ ?_).frequently
  simpa [vadd_eq_add, add_comm, Nat.cast_smul_eq_nsmul] using nsmul_mem_recessionCone hd n x hx

/-- For a nonempty closed convex set, the recession cone is Mathlib's asymptotic cone
`asymptoticCone ℝ C`. -/
theorem Convex.recessionCone_eq_asymptoticCone (hC : Convex ℝ C) (hcl : IsClosed C)
    (hne : C.Nonempty) : recessionCone C = asymptoticCone ℝ C :=
  (recessionCone_subset_asymptoticCone hne).antisymm fun _ hd y hy ↦ by
    simpa [vadd_eq_add, add_comm] using
      hC.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hcl zero_le_one hd hy

/-- The recession cone of a closed convex set is closed [R, Theorem 8.2][R]. -/
theorem Convex.isClosed_recessionCone (hC : Convex ℝ C) (hcl : IsClosed C) :
    IsClosed (recessionCone C) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  rw [Convex.recessionCone_eq_asymptoticCone hC hcl hne]
  exact isClosed_asymptoticCone

/-- The recession cone of an intersection of closed convex sets with a common point is the
intersection of the recession cones [R, Corollary 8.3.3][R]. -/
theorem Convex.recessionCone_iInter {ι : Sort*} {C : ι → Set E} (hC : ∀ i, Convex ℝ (C i))
    (hcl : ∀ i, IsClosed (C i)) (hne : (⋂ i, C i).Nonempty) :
    recessionCone (⋂ i, C i) = ⋂ i, recessionCone (C i) := by
  refine (iInter_recessionCone_subset C).antisymm' fun d hd ↦ mem_iInter.2 fun i ↦ ?_
  obtain ⟨x, hx⟩ := hne
  refine Convex.mem_recessionCone_of_forall_add_smul_mem (hC i) (hcl i) (x := x) fun t ht ↦ ?_
  exact mem_iInter.1 (Convex.add_smul_mem_of_mem_recessionCone (convex_iInter hC) hd hx ht) i

end ClosedCone

section Operations

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- The recession cone of a preimage under a surjective linear map `q` is the preimage of the
recession cone, for every set `D`. For closed convex `D` surjectivity can be replaced by a nonempty
preimage (`ConvexAnalysis.Convex.recessionCone_preimage`). -/
theorem recessionCone_preimage_of_surjective [Module ℝ E] [Module ℝ F] {q : E →ₗ[ℝ] F}
    (hq : Function.Surjective q) (D : Set F) :
    recessionCone (q ⁻¹' D) = q ⁻¹' recessionCone D := by
  ext d
  simp only [mem_recessionCone, mem_preimage, map_add]
  exact (hq.forall (p := fun y ↦ y ∈ D → y + q d ∈ D)).symm

/-- The recession cone of the image of a nonempty set under an injective linear map is the image of
the recession cone. Without injectivity a condition is needed, see
`ConvexAnalysis.Convex.recessionCone_image`. -/
theorem recessionCone_image_of_injective [Module ℝ E] [Module ℝ F] {j : E →ₗ[ℝ] F}
    (hj : Function.Injective j) {S : Set E} (hS : S.Nonempty) :
    recessionCone (j '' S) = j '' recessionCone S := by
  refine Subset.antisymm (fun d hd ↦ ?_) ?_
  · obtain ⟨s, hs⟩ := hS
    obtain ⟨s', -, h⟩ := hd _ (mem_image_of_mem j hs)
    have hu : j (s' - s) = d := by rw [map_sub, h, add_sub_cancel_left]
    refine ⟨s' - s, fun x hx ↦ ?_, hu⟩
    have := hd _ (mem_image_of_mem j hx)
    rwa [← hu, ← map_add, hj.mem_set_image] at this
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨x + r, hr x hx, map_add j x r⟩

/-- The recession cone of a product of two nonempty sets is the product of the recession cones. -/
theorem recessionCone_prod {C : Set E} {D : Set F} (hC : C.Nonempty) (hD : D.Nonempty) :
    recessionCone (C ×ˢ D) = recessionCone C ×ˢ recessionCone D := by
  ext ⟨d, e⟩
  obtain ⟨x, hx⟩ := hC
  obtain ⟨y, hy⟩ := hD
  simp only [mem_recessionCone, mem_prod, Prod.forall, Prod.mk_add_mk]
  exact ⟨fun h ↦ ⟨fun z hz ↦ (h z y ⟨hz, hy⟩).1, fun z hz ↦ (h x z ⟨hx, hz⟩).2⟩,
    fun h a b hab ↦ ⟨h.1 a hab.1, h.2 b hab.2⟩⟩

open scoped Pointwise in
/-- The recession cone of `-C` is `-rec C`. -/
@[simp]
theorem recessionCone_neg (C : Set E) : recessionCone (-C) = -recessionCone C := by
  ext d
  simp only [mem_recessionCone, Set.mem_neg]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa [add_comm] using h (-x) (by simpa using hx)
  · simpa [add_comm] using h (-x) hx

/-- The recession cone of the intersection of two closed convex sets with a common point is the
intersection of the recession cones, special case of [R, Corollary 8.3.3][R]. -/
theorem Convex.recessionCone_inter [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {C D : Set E} (hC : Convex ℝ C) (hCc : IsClosed C) (hD : Convex ℝ D)
    (hDc : IsClosed D) (hne : (C ∩ D).Nonempty) :
    recessionCone (C ∩ D) = recessionCone C ∩ recessionCone D := by
  rw [inter_eq_iInter] at hne ⊢
  rw [Convex.recessionCone_iInter (by simp [hC, hD]) (by simp [hCc, hDc]) hne, inter_eq_iInter]
  exact iInter_congr fun b ↦ by cases b <;> rfl

/-- The **lineality space** `rec C ∩ -rec C` of a convex set `C` as a subspace: the directions `d`
for which `C` contains with every point `x` the line `x + ℝ d` [R, Section 8][R]. It is Mathlib's
`PointedCone.lineal` of the recession cone. For `C = ∅` it is the whole space. -/
noncomputable def Convex.linealitySpace [Module ℝ E] {C : Set E} (hC : Convex ℝ C) :
    Submodule ℝ E :=
  (Convex.recessionPointedCone hC).lineal

/-- `d` lies in the lineality space of `C` iff `d` and `-d` are directions of recession. -/
@[simp]
theorem Convex.mem_linealitySpace [Module ℝ E] {C : Set E} (hC : Convex ℝ C) {d : E} :
    d ∈ Convex.linealitySpace hC ↔ d ∈ recessionCone C ∧ -d ∈ recessionCone C :=
  Iff.rfl

/-- If a closed convex set contains a line in the direction `d`, then `d` lies in its lineality
space: the lines in the direction `d` through all points of the set lie in it. -/
theorem Convex.mem_linealitySpace_of_forall_add_smul_mem [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {C : Set E} (hC : Convex ℝ C) (hCc : IsClosed C)
    {x d : E} (h : ∀ t : ℝ, x + t • d ∈ C) : d ∈ Convex.linealitySpace hC :=
  ⟨Convex.mem_recessionCone_of_forall_add_smul_mem hC hCc fun t _ ↦ h t,
    Convex.mem_recessionCone_of_forall_add_smul_mem hC hCc (x := x) fun t _ ↦ by simpa using h (-t)⟩

/-- The lineality space of the intersection of two closed convex sets with a common point is the
intersection of the lineality spaces. -/
theorem Convex.linealitySpace_inter [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {C D : Set E} (hC : Convex ℝ C) (hCc : IsClosed C) (hD : Convex ℝ D)
    (hDc : IsClosed D) (hne : (C ∩ D).Nonempty) :
    Convex.linealitySpace (hC.inter hD) = Convex.linealitySpace hC ⊓ Convex.linealitySpace hD := by
  ext d
  simp only [Submodule.mem_inf, Convex.mem_linealitySpace,
    Convex.recessionCone_inter hC hCc hD hDc hne, mem_inter_iff]
  tauto

/-- The directions of recession of a nonempty convex subset of a closed convex set `C` are
directions of recession of `C`. -/
theorem Convex.recessionCone_mono [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {C D : Set E} (hC : Convex ℝ C) (hCc : IsClosed C) (hD : Convex ℝ D)
    (hDC : D ⊆ C) (hne : D.Nonempty) : recessionCone D ⊆ recessionCone C := fun _ hd ↦
  hne.elim fun _ hx ↦ Convex.mem_recessionCone_of_forall_add_smul_mem hC hCc fun _ ht ↦
    hDC (Convex.add_smul_mem_of_mem_recessionCone hD hd hx ht)

/-- The lineality space of a nonempty convex subset of a closed convex set `C` lies in that of
`C`. In particular the subset contains no line if `C` contains none. -/
theorem Convex.linealitySpace_mono [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {C D : Set E} (hC : Convex ℝ C) (hCc : IsClosed C) (hD : Convex ℝ D)
    (hDC : D ⊆ C) (hne : D.Nonempty) : Convex.linealitySpace hD ≤ Convex.linealitySpace hC :=
  fun _ hd ↦ ⟨Convex.recessionCone_mono hC hCc hD hDC hne hd.1,
    Convex.recessionCone_mono hC hCc hD hDC hne hd.2⟩

/-- The recession cone of the part of a closed convex set `C` in a hyperplane `{x | w x = γ}` is the
part of `rec C` in the kernel of `w`, if this part of `C` is nonempty. An example is an exposed face
of `C`. The linear functional `w` need not be continuous. -/
theorem Convex.recessionCone_inter_setOf_eq [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {C : Set E} (hC : Convex ℝ C) (hCc : IsClosed C)
    (w : E →ₗ[ℝ] ℝ) {γ : ℝ} (hne : (C ∩ {x | w x = γ}).Nonempty) :
    recessionCone (C ∩ {x | w x = γ}) = recessionCone C ∩ {d | w d = 0} := by
  refine Subset.antisymm (fun d hd ↦ ⟨?_, ?_⟩) ?_
  · exact Convex.recessionCone_mono hC hCc (hC.inter (convex_hyperplane w.isLinear γ))
      inter_subset_left hne hd
  · obtain ⟨x, hx⟩ := hne
    have h1 : w x = γ := hx.2
    have h2 : w (x + d) = γ := (hd x hx).2
    rw [map_add] at h2
    exact add_eq_left.1 (h2.trans h1.symm)
  · rintro d ⟨hd, h0 : w d = 0⟩ x ⟨hx, h1 : w x = γ⟩
    exact ⟨hd x hx, by simp [h0, h1]⟩

/-- **A nonempty closed convex set contains no line iff its lineality space is `0`**
[R, Section 8][R]; in every dimension. -/
theorem Convex.linealitySpace_eq_bot_iff [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {C : Set E} (hC : Convex ℝ C) (hCc : IsClosed C)
    (hne : C.Nonempty) :
    Convex.linealitySpace hC = ⊥ ↔ ∀ x d, (∀ t : ℝ, x + t • d ∈ C) → d = 0 := by
  rw [Submodule.eq_bot_iff]
  constructor
  · exact fun h x d hd ↦ h d (Convex.mem_linealitySpace_of_forall_add_smul_mem hC hCc hd)
  · obtain ⟨x, hx⟩ := hne
    refine fun h d hd ↦ h x d fun t ↦ ?_
    rcases le_total 0 t with ht | ht
    · exact Convex.add_smul_mem_of_mem_recessionCone hC hd.1 hx ht
    · simpa using Convex.add_smul_mem_of_mem_recessionCone hC hd.2 hx (neg_nonneg.2 ht)

/-- **Division by the lineality space**: a convex set `C` is the preimage of its image in the
quotient by any subspace `K` of its lineality space. -/
theorem Convex.preimage_mkQ_image_mkQ [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    {K : Submodule ℝ E} (hK : K ≤ Convex.linealitySpace hC) : K.mkQ ⁻¹' (K.mkQ '' C) = C := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro x ⟨y, hy, hxy⟩
  have := (hK ((Submodule.Quotient.eq K).1 hxy.symm)).1 y hy
  rwa [add_sub_cancel] at this

/-- The image of a closed convex set in the quotient by a subspace of its lineality space is closed,
in every topological vector space. -/
theorem Convex.isClosed_image_mkQ [Module ℝ E] [TopologicalSpace E] {C : Set E}
    (hC : Convex ℝ C) (hCc : IsClosed C) {K : Submodule ℝ E} (hK : K ≤ Convex.linealitySpace hC) :
    IsClosed (K.mkQ '' C) := by
  rwa [← K.isQuotientMap_mkQ.isClosed_preimage, Convex.preimage_mkQ_image_mkQ hC hK]

/-- The directions of recession of a convex set `C` are those of its image in the quotient by a
subspace `K` of its lineality space. -/
theorem Convex.mkQ_mem_recessionCone_image_iff [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    {K : Submodule ℝ E} (hK : K ≤ Convex.linealitySpace hC) {d : E} :
    K.mkQ d ∈ recessionCone (K.mkQ '' C) ↔ d ∈ recessionCone C := by
  conv_rhs => rw [← Convex.preimage_mkQ_image_mkQ hC hK,
    recessionCone_preimage_of_surjective K.mkQ_surjective]
  rfl

/-- The image of a convex set in the quotient by its lineality space has the lineality space `0`; so
it contains no line if it is closed (`ConvexAnalysis.Convex.linealitySpace_eq_bot_iff`). -/
theorem Convex.linealitySpace_image_mkQ [Module ℝ E] {C : Set E} (hC : Convex ℝ C) :
    Convex.linealitySpace (hC.linear_image (Convex.linealitySpace hC).mkQ) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun d hd ↦ ?_
  obtain ⟨d, rfl⟩ := (Convex.linealitySpace hC).mkQ_surjective d
  obtain ⟨h1, h2⟩ := hd
  have h2 : (Convex.linealitySpace hC).mkQ (-d) ∈ recessionCone _ := h2
  exact (Submodule.Quotient.mk_eq_zero _).2
    ⟨(Convex.mkQ_mem_recessionCone_image_iff hC le_rfl).1 h1,
      (Convex.mkQ_mem_recessionCone_image_iff hC le_rfl).1 h2⟩

open scoped Pointwise in
/-- A convex set `C` is the sum of a subspace `K` of its lineality space and the part of `C` in `L`,
if `K` and `L` span the space. For `L = Kᗮ` and the lineality space `K` this is the decomposition of
[R, Section 8][R]. -/
theorem Convex.eq_add_inter_of_codisjoint [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    {K L : Submodule ℝ E} (hK : K ≤ Convex.linealitySpace hC) (hKL : Codisjoint K L) :
    C = (K : Set E) + C ∩ L := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.1 (hKL.eq_top ▸ Submodule.mem_top (x := x))
    exact ⟨k, hk, l, ⟨by simpa using (hK hk).2 _ hx, hl⟩, rfl⟩
  · rintro _ ⟨k, hk, l, ⟨hl, -⟩, rfl⟩
    simpa [add_comm] using (hK hk).1 l hl

/-- The recession cone of a nonempty preimage of a closed convex set under a continuous linear map
is the preimage of the recession cone [R, Corollary 8.3.4][R], in every dimension. -/
theorem Convex.recessionCone_preimage [Module ℝ E] [Module ℝ F] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {D : Set F} (hD : Convex ℝ D) (hDc : IsClosed D) (A : E →L[ℝ] F)
    (hne : (A ⁻¹' D).Nonempty) : recessionCone (A ⁻¹' D) = A ⁻¹' recessionCone D := by
  obtain ⟨x, hx⟩ := hne
  ext d
  have h := Convex.mem_recessionCone_iff_of_mem (d := d)
    (hD.linear_preimage (A : E →ₗ[ℝ] F)) (hDc.preimage A.continuous) hx
  refine h.trans (.trans ?_ (Convex.mem_recessionCone_iff_of_mem hD hDc hx (d := A d)).symm)
  simp

/-- The recession cone of a product of nonempty sets is the product of the recession cones. -/
theorem recessionCone_univ_pi {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)]
    {C : ∀ i, Set (E i)} (hC : ∀ i, (C i).Nonempty) :
    recessionCone (univ.pi C) = univ.pi fun i ↦ recessionCone (C i) := by
  classical
  choose x hx using hC
  ext d
  simp only [mem_recessionCone, mem_univ_pi, Pi.add_apply]
  refine ⟨fun h i y hy ↦ ?_, fun h y hy i ↦ h i _ (hy i)⟩
  have := h (Function.update x i y) (fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hy
    · simpa [hj] using hx j) i
  simpa using this

end Operations

section Bounded

/-- A nonempty von Neumann bounded set has no direction of recession other than `0`, in every
Hausdorff topological vector space. For normed spaces this is
`ConvexAnalysis.recessionCone_subset_singleton_of_isBounded`. -/
theorem recessionCone_subset_singleton_of_isVonNBounded {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] {C : Set E}
    (hC : Bornology.IsVonNBounded ℝ C) (hne : C.Nonempty) : recessionCone C ⊆ {0} := by
  intro d hd
  obtain ⟨x, hx⟩ := hne
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := hC.smul_tendsto_zero (.of_forall fun n ↦ nsmul_mem_recessionCone hd (n + 1) x hx) h1
  have h3 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x + d) atTop (𝓝 ((0 : ℝ) • x + d)) :=
    (h1.smul_const x).add_const d
  have h4 := tendsto_nhds_unique (h3.congr fun n ↦ ?_) h2
  · simpa using h4
  · have h5 : ((n : ℝ) + 1) ≠ 0 := by positivity
    change _ = ((n : ℝ) + 1)⁻¹ • (x + (n + 1) • d)
    rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ (n + 1), Nat.cast_add_one, inv_smul_smul₀ h5]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- A nonempty bounded set has the recession cone `{0}`, in every real normed space. -/
theorem recessionCone_subset_singleton_of_isBounded (hb : IsBounded C) (hne : C.Nonempty) :
    recessionCone C ⊆ {0} :=
  recessionCone_subset_singleton_of_isVonNBounded (NormedSpace.isVonNBounded_of_isBounded ℝ hb) hne

/-- In finite dimension, a nonempty closed convex set is bounded iff its recession cone is `{0}`
[BC, Corollary 6.52][BC], [R, Theorem 8.4][R]. In infinite dimension only the implication
`ConvexAnalysis.recessionCone_subset_singleton_of_isBounded` holds. -/
theorem Convex.isBounded_iff_recessionCone_subset [ProperSpace E] (hC : Convex ℝ C)
    (hcl : IsClosed C) (hne : C.Nonempty) : IsBounded C ↔ recessionCone C ⊆ {0} := by
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  rw [Convex.recessionCone_eq_asymptoticCone hC hcl hne]
  exact isBounded_iff_asymptoticCone_subset_singleton

end Bounded

section Polyhedral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The recession cone of a nonempty set `{x | ∀ k, c k x ≤ d k}`, `c k` linear functionals on a
real vector space, is the cone `{v | ∀ k, c k v ≤ 0}` of the homogeneous inequalities
[R, Section 8][R]. The index set may be infinite. -/
theorem recessionCone_setOf_forall_le {E : Type*} [AddCommGroup E] [Module ℝ E] {κ : Type*}
    (c : κ → E →ₗ[ℝ] ℝ) (d : κ → ℝ)
    (hne : {x | ∀ k, c k x ≤ d k}.Nonempty) :
    recessionCone {x | ∀ k, c k x ≤ d k} = {v | ∀ k, c k v ≤ 0} := by
  ext v
  refine ⟨fun hv k ↦ ?_, fun hv x hx k ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hne
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt ((d k - c k x) / c k v)
    have h := nsmul_mem_recessionCone hv n x hx k
    rw [map_add, map_nsmul, nsmul_eq_mul] at h
    rw [div_lt_iff₀ hpos] at hn
    linarith
  · rw [map_add]
    linarith [hx k, hv k]

/-- The recession cone of a nonempty polyhedral set `{x | ∀ k, ⟪a k, x⟫ ≤ β k}` is the cone
`{d | ∀ k, ⟪a k, d⟫ ≤ 0}` of the homogeneous inequalities [R, Section 8][R]. The index set may be
infinite. -/
theorem recessionCone_setOf_inner_le_of_affine {ι : Type*} (a : ι → H) (β : ι → ℝ)
    (hne : {x | ∀ k, ⟪a k, x⟫_ℝ ≤ β k}.Nonempty) :
    recessionCone {x | ∀ k, ⟪a k, x⟫_ℝ ≤ β k} = {d | ∀ k, ⟪a k, d⟫_ℝ ≤ 0} :=
  recessionCone_setOf_forall_le (fun k ↦ innerₗ H (a k)) β hne

end Polyhedral

section Function

variable {E : Type*} [AddCommGroup E] {f : E → EReal} {C : Set E} {d x : E}

/-- The **recession function** `rec f d = ⨆ x ∈ dom f, f (x + d) - f x` of `f`
[BC, Definition 9.28][BC], written `f0⁺` in [R, Section 8][R]. Its epigraph is the recession cone of
the epigraph of `f` (`ConvexAnalysis.epigraph_recessionFunction`), which is the definition of [R]
for proper convex `f`; the formula is [R, Theorem 8.5][R]. -/
noncomputable def recessionFunction (f : E → EReal) (d : E) : EReal :=
  ⨆ x ∈ effectiveDomain f, f (x + d) - f x

/-- `f (x + d) - f x ≤ rec f d` for every `x ∈ dom f`. -/
theorem sub_le_recessionFunction (hx : x ∈ effectiveDomain f) (d : E) :
    f (x + d) - f x ≤ recessionFunction f d :=
  le_iSup₂ (f := fun x (_ : x ∈ effectiveDomain f) ↦ f (x + d) - f x) x hx

/-- For a proper `f`, `rec f d ≤ η` iff `f (x + d) ≤ f x + η` for every `x`. -/
theorem IsProper.recessionFunction_le_coe_iff (hp : IsProper f) {η : ℝ} :
    recessionFunction f d ≤ η ↔ ∀ x, f (x + d) ≤ f x + η := by
  refine iSup₂_le_iff.trans (forall_congr' fun x ↦ ?_)
  by_cases hx : f x = ⊤
  · simp [hx, mem_effectiveDomain]
  have hdom : x ∈ effectiveDomain f := lt_top_iff_ne_top.2 hx
  rw [EReal.sub_le_iff_le_add (.inl (hp.ne_bot x)) (.inl hx), add_comm (η : EReal)]
  exact ⟨fun h ↦ h hdom, fun h _ ↦ h⟩

/-- For a proper `f`, `rec f d ≤ 0` iff `f (x + d) ≤ f x` for every `x`. -/
theorem IsProper.recessionFunction_nonpos_iff (hp : IsProper f) :
    recessionFunction f d ≤ 0 ↔ ∀ x, f (x + d) ≤ f x := by
  simpa using hp.recessionFunction_le_coe_iff (d := d) (η := 0)

/-- A direction is no direction of recession of a proper `f`, `rec f d > 0`, iff `f` increases
somewhere by the step `d`: `f x < f (x + d)` for some `x`. -/
theorem IsProper.recessionFunction_pos_iff (hp : IsProper f) :
    0 < recessionFunction f d ↔ ∃ x, f x < f (x + d) := by
  simpa using hp.recessionFunction_nonpos_iff (d := d).not

/-- The recession function of `f ∘ q` for a surjective linear map `q` is `rec f ∘ q`, for every
`f`; compare [R, Theorem 9.5][R], where `q` is any linear map and `f` is closed and convex. -/
theorem recessionFunction_comp_of_surjective {F : Type*} [AddCommGroup F] [Module ℝ E]
    [Module ℝ F] {f : F → EReal} {q : E →ₗ[ℝ] F} (hq : Function.Surjective q) (d : E) :
    recessionFunction (fun x ↦ f (q x)) d = recessionFunction f (q d) := by
  simp only [recessionFunction, map_add]
  exact hq.iSup_comp (g := fun y ↦ ⨆ _ : y ∈ effectiveDomain f, f (y + q d) - f y)

/-- The epigraph of the recession function of `f` is the recession cone of the epigraph of `f`
[BC, Proposition 9.29][BC], for every `f`, also with values `⊥`; for proper convex `f` this is the
definition of the recession function in [R, Section 8][R]. -/
theorem epigraph_recessionFunction (f : E → EReal) :
    epigraph (recessionFunction f) = recessionCone (epigraph f) := by
  ext ⟨d, η⟩
  simp only [mem_epigraph, mem_recessionCone, Prod.forall, Prod.mk_add_mk, EReal.coe_add]
  refine iSup₂_le_iff.trans (forall_congr' fun x ↦ ?_)
  rw [mem_effectiveDomain]
  generalize f (x + d) = b
  induction f x with
  | bot =>
    induction b with
    | bot => simp
    | top => simp
    | coe b =>
      refine iff_of_false (fun h ↦ (EReal.coe_lt_top η).not_ge (by simp at h)) fun h ↦ ?_
      have := h (b - η - 1) bot_le
      norm_cast at this
      linarith
  | top => simp
  | coe a =>
    rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot a)) (.inl (EReal.coe_ne_top a)),
      add_comm (η : EReal)]
    exact ⟨fun h ξ hξ ↦ (h (EReal.coe_lt_top a)).trans (by gcongr), fun h _ ↦ h a le_rfl⟩

/-- The recession function of a real constant is `0`. -/
@[simp]
theorem recessionFunction_const (c : ℝ) (d : E) :
    recessionFunction (fun _ ↦ (c : EReal)) d = 0 := by
  simp [recessionFunction]

/-- The recession function of a proper function vanishes at `0`. -/
theorem IsProper.recessionFunction_zero (hp : IsProper f) : recessionFunction f 0 = 0 := by
  obtain ⟨x, hx⟩ := hp.nonempty_effectiveDomain
  refine le_antisymm (hp.recessionFunction_nonpos_iff.2 fun y ↦ by simp) ?_
  have h := sub_le_recessionFunction hx 0
  rwa [add_zero, EReal.sub_self (lt_top_iff_ne_top.1 hx) (hp.ne_bot x)] at h

/-- The recession function of a proper function never takes the value `⊥`. -/
theorem IsProper.bot_lt_recessionFunction (hp : IsProper f) (d : E) :
    ⊥ < recessionFunction f d := by
  obtain ⟨x, hx⟩ := hp.nonempty_effectiveDomain
  refine lt_of_lt_of_le ?_ (sub_le_recessionFunction hx d)
  have hr := EReal.coe_toReal (lt_top_iff_ne_top.1 hx) (hp.ne_bot x)
  rw [← hr, sub_eq_add_neg, EReal.bot_lt_add_iff, ← EReal.coe_neg]
  exact ⟨hp.bot_lt _, EReal.bot_lt_coe _⟩

/-- The recession function of a proper function is subadditive, compare [R, Theorem 8.5][R]. -/
theorem IsProper.recessionFunction_add_le (hp : IsProper f) (d e : E) :
    recessionFunction f (d + e) ≤ recessionFunction f d + recessionFunction f e := by
  have hd := (hp.bot_lt_recessionFunction d).ne'
  have he := (hp.bot_lt_recessionFunction e).ne'
  by_cases hd' : recessionFunction f d = ⊤
  · rw [hd', EReal.top_add_of_ne_bot he]
    exact le_top
  by_cases he' : recessionFunction f e = ⊤
  · rw [he', EReal.add_top_of_ne_bot hd]
    exact le_top
  rw [← EReal.coe_toReal hd' hd, ← EReal.coe_toReal he' he, ← EReal.coe_add]
  change (d + e, _) ∈ epigraph (recessionFunction f)
  rw [epigraph_recessionFunction]
  refine add_mem_recessionCone (d := (d, (recessionFunction f d).toReal))
    (e := (e, (recessionFunction f e).toReal)) ?_ ?_ <;>
  rw [← epigraph_recessionFunction]
  exacts [EReal.le_coe_toReal hd', EReal.le_coe_toReal he']

/-- The recession function of a proper function is proper [R, Theorem 8.5][R]. -/
theorem IsProper.isProper_recessionFunction (hp : IsProper f) : IsProper (recessionFunction f) :=
  ⟨hp.bot_lt_recessionFunction, ⟨0, by
    rw [mem_effectiveDomain, hp.recessionFunction_zero]
    exact EReal.zero_lt_top⟩⟩

/-- The recession function of the indicator of a nonempty set is the indicator of its recession
cone, `rec ι_C = ι_{rec C}`; this follows from the definition [BC, Definition 9.28][BC]. -/
theorem recessionFunction_convexIndicator (hC : C.Nonempty) :
    recessionFunction (convexIndicator C) = convexIndicator (recessionCone C) := by
  ext d
  have hp : IsProper (convexIndicator C) := isProper_convexIndicator_iff.2 hC
  by_cases hd : d ∈ recessionCone C
  · rw [convexIndicator_of_mem hd]
    refine le_antisymm (hp.recessionFunction_nonpos_iff.2 fun x ↦ ?_) ?_
    · by_cases hx : x ∈ C
      · rw [convexIndicator_of_mem (hd x hx), convexIndicator_of_mem hx]
      · rw [convexIndicator_of_notMem hx]; exact le_top
    · obtain ⟨x, hx⟩ := hC
      have h := sub_le_recessionFunction (f := convexIndicator C)
        (by rw [effectiveDomain_convexIndicator]; exact hx) d
      rwa [convexIndicator_of_mem (hd x hx), convexIndicator_of_mem hx, sub_zero] at h
  · rw [convexIndicator_of_notMem hd, eq_top_iff]
    obtain ⟨x, hx, hxd⟩ : ∃ x ∈ C, x + d ∉ C := by
      simpa [mem_recessionCone] using hd
    have h := sub_le_recessionFunction (f := convexIndicator C)
      (by rw [effectiveDomain_convexIndicator]; exact hx) d
    rwa [convexIndicator_of_notMem hxd, convexIndicator_of_mem hx, sub_zero] at h

/-- The recession function of a proper function that is bounded below is nonnegative
[BC, Proposition 9.30][BC] (stated there for proper lower semicontinuous convex `f`): if
`rec f d < η < 0`, then `f (x + n • d) ≤ f x + n η` for all `n : ℕ`, and this bound tends to
`-∞`. -/
theorem IsProper.recessionFunction_nonneg (hp : IsProper f) {m : ℝ} (hm : ∀ x, (m : EReal) ≤ f x)
    (d : E) : 0 ≤ recessionFunction f d := by
  by_contra h
  obtain ⟨η, hη, hη0⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 h)
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hη0
  have step := (hp.recessionFunction_le_coe_iff (d := d) (η := η)).1 hη.le
  obtain ⟨x, hx⟩ := hp.nonempty_effectiveDomain
  have hr := EReal.coe_toReal (lt_top_iff_ne_top.1 hx) (hp.ne_bot x)
  have hn : ∀ n : ℕ, f (x + n • d) ≤ (((f x).toReal + n * η : ℝ) : EReal) := by
    intro n
    induction n with
    | zero => simp [hr]
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc]
      refine (step _).trans ?_
      calc f (x + n • d) + (η : EReal) ≤ (((f x).toReal + n * η : ℝ) : EReal) + η := by gcongr
        _ = _ := by rw [← EReal.coe_add]; congr 1; push_cast; ring
  obtain ⟨n, hn'⟩ := exists_nat_gt (((f x).toReal - m) / (-η))
  have h1 := (hm _).trans (hn n)
  rw [EReal.coe_le_coe_iff] at h1
  rw [div_lt_iff₀ (by linarith)] at hn'
  nlinarith

/-- For `t > 0`, `(y - r) / t ≤ α` iff `y ≤ r + t α`, in `EReal` with real `r`, `t` and `α`. -/
theorem ereal_inv_mul_sub_le_iff {y : EReal} {r t α : ℝ} (ht : 0 < t) :
    ((t⁻¹ : ℝ) : EReal) * (y - r) ≤ α ↔ y ≤ ((r + t * α : ℝ) : EReal) := by
  rw [← coe_mul_le_coe_mul_iff ht, ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht.ne',
    EReal.coe_one, one_mul, ← EReal.coe_mul,
    EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r)),
    ← EReal.coe_add, add_comm (t * α)]

/-- For `t > 0`, `(y - r) / t < α` iff `y < r + t α`, in `EReal` with real `r`, `t` and `α`. -/
theorem ereal_inv_mul_sub_lt_iff {y : EReal} {r t α : ℝ} (ht : 0 < t) :
    ((t⁻¹ : ℝ) : EReal) * (y - r) < α ↔ y < ((r + t * α : ℝ) : EReal) := by
  rw [← coe_mul_lt_coe_mul_iff ht, ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht.ne',
    EReal.coe_one, one_mul, ← EReal.coe_mul,
    EReal.sub_lt_iff (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r)),
    ← EReal.coe_add, add_comm (t * α)]

variable [Module ℝ E]

/-- The recession function of a convex function is convex [BC, Proposition 9.29][BC],
[R, Theorem 8.5][R]; the function need not be proper. -/
theorem ConvexFun.convexFun_recessionFunction (hf : ConvexFun f) :
    ConvexFun (recessionFunction f) := by
  rw [ConvexFun, epigraph_recessionFunction]
  exact Convex.convex_recessionCone hf

/-- The recession function of a proper convex function is positively homogeneous
[BC, Example 10.6][BC] (stated there for lower semicontinuous `f` and `c > 0`),
[R, Theorem 8.5][R]; for `c = 0` both sides vanish. -/
theorem ConvexFun.recessionFunction_smul (hf : ConvexFun f) (hp : IsProper f) {c : ℝ} (hc : 0 ≤ c)
    (d : E) : recessionFunction f (c • d) = c * recessionFunction f d := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul, hp.recessionFunction_zero, EReal.coe_zero, zero_mul]
  -- `rec f (c • d) ≤ c * rec f d` for all `c > 0` and `d`
  have key : ∀ c : ℝ, 0 < c → ∀ d, recessionFunction f (c • d) ≤ c * recessionFunction f d := by
    intro c hc d
    induction h : recessionFunction f d with
    | bot => exact absurd h (hp.bot_lt_recessionFunction d).ne'
    | top => rw [EReal.coe_mul_top_of_pos hc]; exact le_top
    | coe η =>
      have hmem : (d, η) ∈ recessionCone (epigraph f) := by
        rw [← epigraph_recessionFunction, mem_epigraph, h]
      have := Convex.smul_mem_recessionCone hf hmem hc.le
      rw [← epigraph_recessionFunction, Prod.smul_mk, mem_epigraph, smul_eq_mul] at this
      rwa [← EReal.coe_mul]
  refine le_antisymm (key c hc d) ?_
  have h := key c⁻¹ (inv_pos.2 hc) (c • d)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
  rw [← coe_mul_le_coe_mul_iff hc] at h
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul] at h

/-- The difference quotients `(f (x + t • d) - f x) / t` of a convex `f` at `x ∈ dom f` are
monotone in `t > 0` [BC, Proposition 9.27][BC]. -/
theorem ConvexFun.monotoneOn_inv_mul_sub (hf : ConvexFun f) (hp : IsProper f)
    (hx : x ∈ effectiveDomain f) :
    MonotoneOn (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) (Ioi 0) := by
  intro s hs t ht hst
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r :=
    ⟨_, (EReal.coe_toReal (lt_top_iff_ne_top.1 hx) (hp.ne_bot x)).symm⟩
  dsimp only
  rw [hr]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
  obtain ⟨c, htc, hca⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  rw [ereal_inv_mul_sub_lt_iff ht] at htc
  refine (lt_of_lt_of_le ?_ hca.le).le
  rw [ereal_inv_mul_sub_lt_iff hs]
  exact hf.apply_add_smul_lt_of_lt hr.le hs hst htc

end Function

section FunctionTopology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {f : E → EReal} {d x : E}

omit [Module ℝ E] [ContinuousSMul ℝ E] in
/-- The recession function of a proper lower semicontinuous function is lower semicontinuous
[BC, Proposition 9.30][BC], [R, Theorem 8.5][R]: it is a supremum of the lower semicontinuous
functions `d ↦ f (x + d) - f x`, `x ∈ dom f`. -/
theorem lowerSemicontinuous_recessionFunction (hlsc : LowerSemicontinuous f) (hp : IsProper f) :
    LowerSemicontinuous (recessionFunction f) := by
  refine lowerSemicontinuous_biSup fun x hx ↦ ?_
  have hr := EReal.coe_toReal (lt_top_iff_ne_top.1 hx) (hp.ne_bot x)
  rw [← hr]
  have hg : LowerSemicontinuous fun d ↦ f (x + d) := hlsc.comp (continuous_const_add x)
  have h := (addOrderIso (-(f x).toReal)).continuous.comp_lowerSemicontinuous hg
    (addOrderIso _).monotone
  convert h using 2 with d
  simp [addOrderIso_apply, sub_eq_add_neg]

/-- **Recession function along a half-line** [BC, Proposition 9.30][BC], [R, Theorem 8.5][R]: for a
lower semicontinuous convex `f`, a point `(x, ξ)` of its epigraph and real `η`,
`rec f d ≤ η` iff `f (x + t • d) ≤ ξ + t η` for all `t ≥ 0`. So one half-line of the epigraph in
direction `(d, η)` decides, whatever its starting point. -/
theorem ConvexFun.recessionFunction_le_coe_iff_of_le (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) {ξ η : ℝ} (hx : f x ≤ ξ) :
    recessionFunction f d ≤ η ↔ ∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ ((ξ + t * η : ℝ) : EReal) := by
  have hcl : IsClosed (epigraph f) :=
    ConvexAnalysis.lowerSemicontinuous_iff_isClosed_epigraph.1 hlsc
  have hmem : (x, ξ) ∈ epigraph f := hx
  change (d, η) ∈ epigraph (recessionFunction f) ↔ _
  rw [epigraph_recessionFunction, Convex.mem_recessionCone_iff_of_mem hf hcl hmem]
  simp [mem_epigraph]

/-- For a proper lower semicontinuous convex `f` and `x ∈ dom f`, `rec f d ≤ η` iff
`f (x + t • d) ≤ f x + t η` for all `t ≥ 0` [BC, Proposition 9.30][BC],
[R, Theorem 8.5][R]. -/
theorem ConvexFun.recessionFunction_le_coe_iff (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (hx : x ∈ effectiveDomain f) {η : ℝ} :
    recessionFunction f d ≤ η ↔ ∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ f x + ((t * η : ℝ) : EReal) := by
  have hr := EReal.coe_toReal (lt_top_iff_ne_top.1 hx) (hp.ne_bot x)
  rw [hf.recessionFunction_le_coe_iff_of_le hlsc hr.ge]
  simp_rw [EReal.coe_add, hr]

/-- For a proper lower semicontinuous convex `f`, `d` is a direction of recession, `rec f d ≤ 0`,
iff `t ↦ f (x + t • d)` is bounded above by `f x` on `t ≥ 0` for one `x ∈ dom f`, part of
[R, Theorem 8.6][R]. -/
theorem ConvexFun.recessionFunction_nonpos_iff (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (hx : x ∈ effectiveDomain f) :
    recessionFunction f d ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ f x := by
  simpa using hf.recessionFunction_le_coe_iff hlsc hp hx (d := d) (η := 0)

/-- The nonempty sublevel sets of a proper lower semicontinuous convex function all have the same
recession cone, the **recession cone of `f`**, `{d | rec f d ≤ 0}` [R, Theorem 8.7][R]. -/
theorem ConvexFun.recessionCone_setOf_le (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) {α : ℝ} (hx : f x ≤ α) :
    recessionCone {y | f y ≤ α} = {d | recessionFunction f d ≤ 0} := by
  ext d
  refine ⟨fun hd ↦ ?_, fun hd y hy ↦ (hp.recessionFunction_nonpos_iff.1 hd y).trans hy⟩
  rw [mem_ofPred_eq, ← EReal.coe_zero, hf.recessionFunction_le_coe_iff_of_le hlsc hx]
  intro t ht
  simpa using Convex.add_smul_mem_of_mem_recessionCone (hf.convex_setOf_le_coe α) hd hx ht

/-- **The recession function as a supremum of difference quotients** [BC, Proposition 9.30][BC],
[R, Theorem 8.5][R]: for a proper lower semicontinuous convex `f` and `x ∈ dom f`,
`rec f d = ⨆ t > 0, (f (x + t • d) - f x) / t`. -/
theorem ConvexFun.recessionFunction_eq_iSup (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (hx : x ∈ effectiveDomain f) :
    recessionFunction f d = ⨆ (t : ℝ) (_ : 0 < t), ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x) := by
  have hr := EReal.coe_toReal (lt_top_iff_ne_top.1 hx) (hp.ne_bot x)
  refine le_antisymm ?_ (iSup₂_le fun t ht ↦ ?_)
  · generalize hS : (⨆ (t : ℝ) (_ : 0 < t), ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) = S
    induction S with
    | bot =>
      have h1 := le_iSup₂ (f := fun (t : ℝ) (_ : 0 < t) ↦
        ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) 1 one_pos
      rw [hS, le_bot_iff, ← hr, inv_one, EReal.coe_one, one_mul, sub_eq_add_neg,
        ← EReal.coe_neg] at h1
      exact absurd h1 (EReal.bot_lt_add_iff.2 ⟨hp.bot_lt _, EReal.bot_lt_coe _⟩).ne'
    | top => exact le_top
    | coe σ =>
      rw [hf.recessionFunction_le_coe_iff_of_le hlsc hr.ge]
      intro t ht
      rcases ht.eq_or_lt with rfl | ht
      · simpa using hr.ge
      · have h1 := le_iSup₂ (f := fun (t : ℝ) (_ : 0 < t) ↦
          ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) t ht
        rw [hS, ← hr, ereal_inv_mul_sub_le_iff ht] at h1
        exact h1
  · induction h : recessionFunction f d with
    | bot => exact absurd h (hp.bot_lt_recessionFunction d).ne'
    | top => exact le_top
    | coe η =>
      rw [← hr, ereal_inv_mul_sub_le_iff ht]
      exact (hf.recessionFunction_le_coe_iff_of_le hlsc hr.ge).1 h.le t ht.le

/-- **The recession function as a limit of difference quotients** [BC, Proposition 9.30][BC],
[R, Theorem 8.5][R]: for a proper lower semicontinuous convex `f` and `x ∈ dom f`,
`(f (x + t • d) - f x) / t → rec f d` as `t → ∞`. -/
theorem ConvexFun.tendsto_recessionFunction (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (hx : x ∈ effectiveDomain f) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) atTop
      (𝓝 (recessionFunction f d)) := by
  rw [hf.recessionFunction_eq_iSup hlsc hp hx]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨t, ht'⟩ := lt_iSup_iff.1 ha
    obtain ⟨ht, hat⟩ := lt_iSup_iff.1 ht'
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hat.trans_le (hf.monotoneOn_inv_mul_sub hp hx ht (ht.trans_le hs) hs)
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact lt_of_le_of_lt (le_iSup₂ (f := fun (t : ℝ) (_ : 0 < t) ↦
      ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) t ht) ha

/-- **The recession function of a sum**, part of [R, Theorem 9.3][R]: `rec (f + g) = rec f + rec g`
for proper lower semicontinuous convex functions whose domains have a common point; in every
dimension. -/
theorem ConvexFun.recessionFunction_add {g : E → EReal} (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : ConvexFun g)
    (hlg : LowerSemicontinuous g) (hpg : IsProper g)
    (hx : (effectiveDomain f ∩ effectiveDomain g).Nonempty) (d : E) :
    recessionFunction (fun x ↦ f x + g x) d = recessionFunction f d + recessionFunction g d := by
  obtain ⟨x, hxf, hxg⟩ := hx
  have hp : IsProper fun x ↦ f x + g x :=
    ⟨fun y ↦ EReal.bot_lt_add_iff.2 ⟨hpf.bot_lt y, hpg.bot_lt y⟩, x, EReal.add_lt_top hxf.ne hxg.ne⟩
  have h1 := (hf.add hg hpf.bot_lt).tendsto_recessionFunction (d := d)
    (LowerSemicontinuous.add_ereal hlf hlg) hp (x := x) (EReal.add_lt_top hxf.ne hxg.ne)
  have h2 := (EReal.continuousAt_add (p := (recessionFunction f d, recessionFunction g d))
    (.inr (hpg.bot_lt_recessionFunction d).ne')
    (.inl (hpf.bot_lt_recessionFunction d).ne')).tendsto.comp
    ((hf.tendsto_recessionFunction (d := d) hlf hpf hxf).prodMk_nhds
      (hg.tendsto_recessionFunction (d := d) hlg hpg hxg))
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ha := hpf.bot_lt (x + t • d)
  have hb := hpg.bot_lt (x + t • d)
  have hr := EReal.coe_toReal hxf.ne (hpf.ne_bot x)
  have hs := EReal.coe_toReal hxg.ne (hpg.ne_bot x)
  have ht' : 0 < t⁻¹ := inv_pos.2 ht
  simp only [Function.comp_apply, Pi.add_apply]
  rw [← hr, ← hs]
  generalize f (x + t • d) = a at ha ⊢
  generalize g (x + t • d) = b at hb ⊢
  have key : ∀ r : ℝ, ((t⁻¹ : ℝ) : EReal) * (⊤ - r) = ⊤ := fun r ↦ by
    rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos ht']
  induction a with
  | bot => exact absurd rfl ha.ne
  | top =>
    rw [EReal.top_add_of_ne_bot hb.ne', ← EReal.coe_add, key, key, EReal.top_add_of_ne_bot]
    induction b with
    | bot => exact absurd rfl hb.ne
    | top => rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos ht']; exact top_ne_bot
    | coe b => exact_mod_cast EReal.coe_ne_bot _
  | coe a =>
    induction b with
    | bot => exact absurd rfl hb.ne
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot a), ← EReal.coe_add, key, key,
        EReal.add_top_of_ne_bot]
      exact_mod_cast EReal.coe_ne_bot _
    | coe b =>
      norm_cast
      ring

/-- The recession function of `f + ι_C`: `rec f` on `rec C` and `⊤` outside, if `C` meets the domain
of `f`; special case of [R, Theorem 9.3][R]. -/
theorem ConvexFun.recessionFunction_add_convexIndicator {C : Set E} (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hC : Convex ℝ C) (hCc : IsClosed C)
    (hx : (effectiveDomain f ∩ C).Nonempty) (d : E) :
    recessionFunction (fun x ↦ f x + convexIndicator C x) d =
      recessionFunction f d + convexIndicator (recessionCone C) d := by
  have hne := hx.mono inter_subset_right
  rw [hf.recessionFunction_add hlf hpf (convexFun_convexIndicator_iff.2 hC)
    (lowerSemicontinuous_convexIndicator_iff.2 hCc) (isProper_convexIndicator_iff.2 hne)
    (by rwa [effectiveDomain_convexIndicator]), recessionFunction_convexIndicator hne]

/-- **The recession function of a finite sum** is the sum of the recession functions, part of
[R, Theorem 9.3][R], in every dimension. -/
theorem ConvexFun.recessionFunction_sum {ι : Type*} {s : Finset ι} {f : ι → E → EReal}
    (hf : ∀ i ∈ s, ConvexFun (f i)) (hl : ∀ i ∈ s, LowerSemicontinuous (f i))
    (hp : ∀ i ∈ s, IsProper (f i)) (hx : ∃ x, ∀ i ∈ s, x ∈ effectiveDomain (f i)) (d : E) :
    recessionFunction (fun x ↦ ∑ i ∈ s, f i x) d = ∑ i ∈ s, recessionFunction (f i) d := by
  classical
  obtain ⟨x, hx⟩ := hx
  suffices h : ConvexFun (fun x ↦ ∑ i ∈ s, f i x) ∧ LowerSemicontinuous (fun x ↦ ∑ i ∈ s, f i x) ∧
      IsProper (fun x ↦ ∑ i ∈ s, f i x) ∧ x ∈ effectiveDomain (fun x ↦ ∑ i ∈ s, f i x) ∧
      recessionFunction (fun x ↦ ∑ i ∈ s, f i x) d = ∑ i ∈ s, recessionFunction (f i) d from
    h.2.2.2.2
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ConvexFun fun _ : E ↦ (0 : EReal) := by
      convert (convexFun_convexIndicator_iff (C := (univ : Set E))).2 convex_univ using 1
      simp [funext_iff]
    have hp0 : IsProper fun _ : E ↦ (0 : EReal) := ⟨fun _ ↦ EReal.bot_lt_zero, x, EReal.zero_lt_top⟩
    simp only [Finset.sum_empty]
    exact ⟨h0, lowerSemicontinuous_const, hp0, EReal.zero_lt_top, recessionFunction_const 0 d⟩
  | insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf hl hp hx
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hf.2 hl.2 hp.2 hx.2
    simp only [Finset.sum_insert hi]
    have hlt := EReal.add_lt_top hx.1.ne (mem_effectiveDomain.1 h4).ne
    exact ⟨hf.1.add h1 hp.1.bot_lt, LowerSemicontinuous.add_ereal hl.1 h2,
      ⟨fun y ↦ EReal.bot_lt_add_iff.2 ⟨hp.1.bot_lt y, h3.bot_lt y⟩, x, hlt⟩, hlt,
      h5 ▸ hf.1.recessionFunction_add hl.1 hp.1 h1 h2 h3 ⟨x, hx.1, h4⟩ d⟩

end FunctionTopology

section Existence

/-- A lower semicontinuous function with a nonempty compact sublevel set `{x | f x ≤ a}` has a
global minimizer. -/
theorem LowerSemicontinuous.exists_isMinOn_of_isCompact_setOf_le {X β : Type*}
    [TopologicalSpace X] [LinearOrder β] {f : X → β} (hf : LowerSemicontinuous f) {a : β}
    (hne : {x | f x ≤ a}.Nonempty) (hc : IsCompact {x | f x ≤ a}) : ∃ z, IsMinOn f univ z := by
  obtain ⟨z, hz, hmin⟩ := (hf.lowerSemicontinuousOn _).exists_isMinOn hne hc
  refine ⟨z, isMinOn_univ_iff.2 fun y ↦ ?_⟩
  by_cases hy : f y ≤ a
  · exact hmin hy
  · exact (show f z ≤ a from hz).trans (not_le.1 hy).le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → EReal}

/-- **Existence of minimizers in a Hilbert space** [BC, Theorem 11.10][BC] (there for quasiconvex
`f` and a constraint set `C`; here `C = H` and `f` convex): a lower semicontinuous convex
`f : H → EReal` with a nonempty bounded sublevel set has a global minimizer. The proof uses weak
compactness of bounded closed convex sets and weak lower semicontinuity of `f`. -/
theorem ConvexFun.exists_isMinOn_of_isBounded_setOf_le (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) {α : ℝ} (hne : {x | f x ≤ α}.Nonempty)
    (hb : IsBounded {x | f x ≤ α}) : ∃ z, IsMinOn f univ z := by
  have hK := Convex.isCompact_image_toWeakSpace (hf.convex_setOf_le_coe α)
    (hlsc.isClosed_preimage α) hb
  have himg : {w | (f ∘ (toWeakSpace ℝ H).symm) w ≤ α} = toWeakSpace ℝ H '' {x | f x ≤ α} := by
    ext w
    refine ⟨fun hw ↦ ⟨(toWeakSpace ℝ H).symm w, hw, by simp⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    simpa using hx
  obtain ⟨w, hw⟩ := LowerSemicontinuous.exists_isMinOn_of_isCompact_setOf_le
    (hf.lowerSemicontinuous_comp_toWeakSpace_symm hlsc) (by rw [himg]; exact hne.image _)
    (by rw [himg]; exact hK)
  refine ⟨(toWeakSpace ℝ H).symm w, isMinOn_univ_iff.2 fun y ↦ ?_⟩
  simpa using isMinOn_univ_iff.1 hw (toWeakSpace ℝ H y)

end Existence

section Minimizers

variable {α : Type*} {f : α → EReal}

/-- A minimizer of a proper function has a finite value. -/
theorem IsProper.coe_toReal_of_isMinOn (hp : IsProper f) {z : α} (hz : IsMinOn f univ z) :
    ((f z).toReal : EReal) = f z := by
  obtain ⟨x, hx⟩ := hp.nonempty_effectiveDomain
  exact EReal.coe_toReal ((isMinOn_univ_iff.1 hz x).trans_lt hx).ne (hp.ne_bot z)

/-- The set of minimizers of `f` is the sublevel set at the minimum value. -/
theorem setOf_isMinOn_eq {z : α} (hz : IsMinOn f univ z) :
    {y | IsMinOn f univ y} = {y | f y ≤ f z} := by
  ext y
  simp only [mem_ofPred_eq, isMinOn_univ_iff]
  exact ⟨fun h ↦ h z, fun h w ↦ h.trans (isMinOn_univ_iff.1 hz w)⟩

end Minimizers

section NoRecession

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal}

/-- If one sublevel set `{x | f x ≤ α}` of a proper function is nonempty and bounded, then `f`
has no direction of recession; this holds in every real normed space and needs neither convexity
nor lower semicontinuity. For lower semicontinuous convex `f` in finite dimension all sublevel sets
are then bounded (`ConvexAnalysis.ConvexFun.isBounded_setOf_le`) [R, Corollary 8.7.1][R]; in the
language of [BC, Proposition 11.13][BC], `f` is coercive. -/
theorem IsProper.recessionFunction_pos_of_isBounded_setOf_le (hp : IsProper f) {α : ℝ} {x : E}
    (hx : f x ≤ α) (hb : IsBounded {y | f y ≤ α}) {d : E} (hd : d ≠ 0) :
    0 < recessionFunction f d := by
  by_contra h
  have hmem : d ∈ recessionCone {y | f y ≤ α} := fun y hy ↦
    ((hp.recessionFunction_nonpos_iff.1 (not_lt.1 h)) y).trans hy
  exact hd (recessionCone_subset_singleton_of_isBounded hb ⟨x, hx⟩ hmem)

/-- If a proper function has a nonempty bounded set of minimizers, then it has no direction of
recession: `rec f d > 0` for `d ≠ 0`. This half of [R, Theorem 27.1(d)][R] (there for proper
lower semicontinuous convex `f` on `ℝⁿ`) holds for every proper `f` on a real normed space. -/
theorem IsProper.recessionFunction_pos_of_isBounded (hp : IsProper f) {z : E}
    (hz : IsMinOn f univ z) (hb : IsBounded {y | IsMinOn f univ y}) {d : E} (hd : d ≠ 0) :
    0 < recessionFunction f d := by
  have hr := hp.coe_toReal_of_isMinOn hz
  rw [setOf_isMinOn_eq hz, ← hr] at hb
  exact hp.recessionFunction_pos_of_isBounded_setOf_le hr.ge hb hd

variable [ProperSpace E]

/-- In finite dimension, a proper lower semicontinuous convex function without directions of
recession, `rec f d > 0` for `d ≠ 0`, has bounded sublevel sets ([R, Theorem 8.4][R] and
[R, Theorem 8.7][R]). -/
theorem ConvexFun.isBounded_setOf_le (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (h : ∀ d, d ≠ 0 → 0 < recessionFunction f d) (α : ℝ) :
    IsBounded {x | f x ≤ α} := by
  rcases ({x | f x ≤ α} : Set E).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he]
    exact isBounded_empty
  rw [Convex.isBounded_iff_recessionCone_subset (hf.convex_setOf_le_coe α)
    (hlsc.isClosed_preimage α) ⟨x, hx⟩, hf.recessionCone_setOf_le hlsc hp hx]
  intro d hd
  by_contra hd0
  exact (not_le.2 (h d hd0)) hd

/-- **Existence of minimizers without coercivity** [R, Theorem 27.2][R]: in finite dimension, a
proper lower semicontinuous convex function without directions of recession, `rec f d > 0` for
`d ≠ 0`, has a minimizer. Its set of minimizers is bounded
(`ConvexAnalysis.ConvexFun.recessionFunction_pos_iff`). -/
theorem ConvexFun.exists_isMinOn_of_recessionFunction_pos (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f)
    (h : ∀ d, d ≠ 0 → 0 < recessionFunction f d) : ∃ z, IsMinOn f univ z := by
  obtain ⟨x, hx⟩ := hp.nonempty_effectiveDomain
  have hr := EReal.coe_toReal (lt_top_iff_ne_top.1 hx) (hp.ne_bot x)
  exact LowerSemicontinuous.exists_isMinOn_of_isCompact_setOf_le hlsc ⟨x, hr.ge⟩
    (Metric.isCompact_of_isClosed_isBounded (hlsc.isClosed_preimage _)
      (hf.isBounded_setOf_le hlsc hp h _))

/-- In finite dimension, a proper lower semicontinuous convex function has a nonempty bounded set
of minimizers iff it has no directions of recession, `rec f d > 0` for `d ≠ 0`
[R, Theorem 27.1(d)][R]. -/
theorem ConvexFun.recessionFunction_pos_iff (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) :
    (∀ d, d ≠ 0 → 0 < recessionFunction f d) ↔
      {z | IsMinOn f univ z}.Nonempty ∧ IsBounded {z | IsMinOn f univ z} := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨z, hz⟩, hb⟩ _ hd ↦ hp.recessionFunction_pos_of_isBounded hz hb hd⟩
  obtain ⟨z, hz⟩ := hf.exists_isMinOn_of_recessionFunction_pos hlsc hp h
  refine ⟨⟨z, hz⟩, ?_⟩
  rw [setOf_isMinOn_eq hz, ← hp.coe_toReal_of_isMinOn hz]
  exact hf.isBounded_setOf_le hlsc hp h _

end NoRecession

section Conjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → EReal}

/-- The recession function of a proper lower semicontinuous convex function is the support
function of the domain of its conjugate, `rec f = σ_{dom f*}` [BC, Proposition 13.49][BC],
[R, Theorem 13.3][R]. -/
theorem ConvexFun.recessionFunction_eq_supportFunction (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) :
    recessionFunction f = supportFunction (effectiveDomain (fenchelConjugate f)) := by
  ext d
  refine le_antisymm (iSup₂_le fun x hx ↦ EReal.sub_le_of_le_add' ?_) (iSup₂_le fun u hu ↦ ?_)
  · -- `f (x + d) = f** (x + d) ≤ f x + σ_{dom f*} d`
    have hr := EReal.coe_toReal (lt_top_iff_ne_top.1 hx) (hp.ne_bot x)
    conv_lhs => rw [← hf.fenchelConjugate_fenchelConjugate_eq hlsc hp.ne_bot]
    refine iSup_le fun u ↦ ?_
    by_cases hu : u ∈ effectiveDomain (fenchelConjugate f)
    · have hs := EReal.coe_toReal (lt_top_iff_ne_top.1 hu) (bot_lt_fenchelConjugate hx u).ne'
      have hfy := inner_sub_le_fenchelConjugate f x u
      rw [← hr, ← hs, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
      rw [← hs, ← hr, ← EReal.coe_sub]
      set s := (fenchelConjugate f u).toReal
      calc ((⟪u, x + d⟫_ℝ - s : ℝ) : EReal)
          = ((⟪x, u⟫_ℝ - s : ℝ) : EReal) + ((⟪u, d⟫_ℝ : ℝ) : EReal) := by
            rw [← EReal.coe_add, inner_add_right, real_inner_comm u x]
            ring_nf
        _ ≤ ((f x).toReal : EReal) + supportFunction (effectiveDomain (fenchelConjugate f)) d :=
            add_le_add (EReal.coe_le_coe_iff.2 (by linarith)) (inner_le_supportFunction hu d)
    · rw [mem_effectiveDomain, not_lt_top_iff] at hu
      rw [hu, EReal.sub_top]
      exact bot_le
  · -- `⟪u, d⟫ ≤ rec f d` for `u ∈ dom f*`, by Fenchel–Young along the half-line `x + t • d`
    induction h : recessionFunction f d with
    | bot => exact absurd h (hp.bot_lt_recessionFunction d).ne'
    | top => exact le_top
    | coe η =>
      obtain ⟨x, hx⟩ := hp.nonempty_effectiveDomain
      have hr := EReal.coe_toReal (lt_top_iff_ne_top.1 hx) (hp.ne_bot x)
      have hs := EReal.coe_toReal (lt_top_iff_ne_top.1 hu) (bot_lt_fenchelConjugate hx u).ne'
      have hray := (hf.recessionFunction_le_coe_iff_of_le hlsc hr.ge).1 h.le
      have key : ∀ t : ℝ, 0 ≤ t → ⟪x, u⟫_ℝ + t * ⟪d, u⟫_ℝ ≤
          (fenchelConjugate f u).toReal + ((f x).toReal + t * η) := by
        intro t ht
        have h1 := (EReal.sub_le_sub le_rfl (hray t ht)).trans
          ((inner_sub_le_fenchelConjugate f (x + t • d) u).trans hs.ge)
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff, inner_add_left, real_inner_smul_left] at h1
        linarith
      rw [EReal.coe_le_coe_iff, real_inner_comm]
      by_contra hlt
      have hδ : 0 < ⟪d, u⟫_ℝ - η := by linarith
      set A := (fenchelConjugate f u).toReal + (f x).toReal - ⟪x, u⟫_ℝ + 1
      have hA : A ≤ max 0 (A / (⟪d, u⟫_ℝ - η)) * (⟪d, u⟫_ℝ - η) :=
        (div_le_iff₀ hδ).1 (le_max_right _ _)
      have := key _ (le_max_left 0 (A / (⟪d, u⟫_ℝ - η)))
      rw [mul_sub] at hA
      linarith

/-- The recession function of the conjugate of a proper lower semicontinuous convex function is
the support function of its domain, `rec f* = σ_{dom f}` [BC, Proposition 13.49][BC].
[R, Theorem 13.3][R] proves this for every proper convex `f`. -/
theorem ConvexFun.recessionFunction_fenchelConjugate (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) :
    recessionFunction (fenchelConjugate f) = supportFunction (effectiveDomain f) := by
  have h := (convexFun_fenchelConjugate f).recessionFunction_eq_supportFunction
    (lowerSemicontinuous_fenchelConjugate f) (hp.isProper_fenchelConjugate hf hlsc)
  rwa [hf.fenchelConjugate_fenchelConjugate_eq hlsc hp.ne_bot] at h

end Conjugate

end ConvexAnalysis
