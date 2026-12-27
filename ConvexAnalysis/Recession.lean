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
recession, or every direction of recession a direction of constancy.

## Main definitions

* `ConvexAnalysis.recessionCone C`: the recession cone `{d | ∀ x ∈ C, x + d ∈ C}` [BC], and
  `ConvexAnalysis.Convex.recessionPointedCone` for a convex `C`, as a `PointedCone`.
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
* `ConvexAnalysis.recessionCone_pointedCone` (`rec K = K` for a convex cone) and
  `ConvexAnalysis.recessionCone_setOf_forall_le` (solution sets of linear inequalities).

Recession functions, for proper `f`:
* `ConvexAnalysis.IsProper.epigraph_recessionFunction`: `epi (rec f) = rec (epi f)`;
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
* `ConvexAnalysis.ConvexFun.exists_isMinOn_of_recessionFunction_nonpos_imp`: in finite dimension,
  a minimizer exists if every direction of recession is a direction of constancy,
  `rec f d ≤ 0 → rec f (-d) ≤ 0`.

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
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Sections 8, 13
  and 27.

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
half-lines in direction `d` from all points of `C` lie in `C` [R, Theorem 8.3][R]. The proof goes
through Mathlib's asymptotic cone (`Convex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone`). -/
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
`t ≥ 0`, lies in `C`: the recession cone does not depend on the base point [R, Theorem 8.3][R]. -/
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

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- A nonempty bounded set has the recession cone `{0}`, in every real normed space; from
Mathlib's `asymptoticCone_subset_singleton_of_bounded`. -/
theorem recessionCone_subset_singleton_of_isBounded (hb : IsBounded C) (hne : C.Nonempty) :
    recessionCone C ⊆ {0} :=
  (recessionCone_subset_asymptoticCone hne).trans (asymptoticCone_subset_singleton_of_bounded hb)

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
[BC, Definition 9.28][BC], written `f0⁺` in [R, Section 8][R]. For a proper `f` its epigraph is
the recession cone of the epigraph of `f` (`ConvexAnalysis.IsProper.epigraph_recessionFunction`),
which is the definition of [R]; the formula is [R, Theorem 8.5][R]. -/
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

/-- The epigraph of the recession function of a proper `f` is the recession cone of the epigraph
of `f` [BC, Proposition 9.29][BC]; this is the definition of the recession function in
[R, Section 8][R]. -/
theorem IsProper.epigraph_recessionFunction (hp : IsProper f) :
    epigraph (recessionFunction f) = recessionCone (epigraph f) := by
  ext ⟨d, η⟩
  simp only [mem_epigraph, mem_recessionCone, Prod.forall, Prod.mk_add_mk, EReal.coe_add]
  rw [hp.recessionFunction_le_coe_iff]
  refine ⟨fun h x ξ hx ↦ (h x).trans (by gcongr), fun h x ↦ ?_⟩
  by_cases hx : f x = ⊤
  · simp [hx]
  have hr := EReal.coe_toReal hx (hp.ne_bot x)
  have := h x (f x).toReal hr.ge
  rwa [hr] at this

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

/-- The recession function of a proper convex function is convex [BC, Proposition 9.29][BC],
[R, Theorem 8.5][R]. -/
theorem ConvexFun.convexFun_recessionFunction (hf : ConvexFun f) (hp : IsProper f) :
    ConvexFun (recessionFunction f) := by
  rw [ConvexFun, hp.epigraph_recessionFunction]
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
        rw [← hp.epigraph_recessionFunction, mem_epigraph, h]
      have := Convex.smul_mem_recessionCone hf hmem hc.le
      rw [← hp.epigraph_recessionFunction, Prod.smul_mk, mem_epigraph, smul_eq_mul] at this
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
proper lower semicontinuous convex `f`, a point `(x, ξ)` of its epigraph and real `η`,
`rec f d ≤ η` iff `f (x + t • d) ≤ ξ + t η` for all `t ≥ 0`. So one half-line of the epigraph in
direction `(d, η)` decides, whatever its starting point. -/
theorem ConvexFun.recessionFunction_le_coe_iff_of_le (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) {ξ η : ℝ} (hx : f x ≤ ξ) :
    recessionFunction f d ≤ η ↔ ∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ ((ξ + t * η : ℝ) : EReal) := by
  have hcl : IsClosed (epigraph f) :=
    ConvexAnalysis.lowerSemicontinuous_iff_isClosed_epigraph.1 hlsc
  have hmem : (x, ξ) ∈ epigraph f := hx
  change (d, η) ∈ epigraph (recessionFunction f) ↔ _
  rw [hp.epigraph_recessionFunction, Convex.mem_recessionCone_iff_of_mem hf hcl hmem]
  simp [mem_epigraph]

/-- For a proper lower semicontinuous convex `f` and `x ∈ dom f`, `rec f d ≤ η` iff
`f (x + t • d) ≤ f x + t η` for all `t ≥ 0` [BC, Proposition 9.30][BC],
[R, Theorem 8.5][R]. -/
theorem ConvexFun.recessionFunction_le_coe_iff (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (hx : x ∈ effectiveDomain f) {η : ℝ} :
    recessionFunction f d ≤ η ↔ ∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ f x + ((t * η : ℝ) : EReal) := by
  have hr := EReal.coe_toReal (lt_top_iff_ne_top.1 hx) (hp.ne_bot x)
  rw [hf.recessionFunction_le_coe_iff_of_le hlsc hp hr.ge]
  simp_rw [EReal.coe_add, hr]

/-- For a proper lower semicontinuous convex `f`, `d` is a direction of recession, `rec f d ≤ 0`,
iff `t ↦ f (x + t • d)` is bounded above by `f x` on `t ≥ 0` for one `x ∈ dom f`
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
  rw [mem_ofPred_eq, ← EReal.coe_zero, hf.recessionFunction_le_coe_iff_of_le hlsc hp hx]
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
      rw [hf.recessionFunction_le_coe_iff_of_le hlsc hp hr.ge]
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
      exact (hf.recessionFunction_le_coe_iff_of_le hlsc hp hr.ge).1 h.le t ht.le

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

/-- **Existence of minimizers when every direction of recession is a direction of constancy**
[R, Theorem 27.1(b)][R]: in finite dimension, a proper lower semicontinuous convex function `f`
such that `rec f d ≤ 0` implies `rec f (-d) ≤ 0` has a minimizer. Then `f` is constant along the
subspace `K = {d | rec f d ≤ 0}`, its restriction to a complement of `K` has no direction of
recession, and `ConvexAnalysis.ConvexFun.exists_isMinOn_of_recessionFunction_pos` applies to it.
The hypothesis holds in particular if `rec f ≥ 0` and `rec f d = 0` implies `rec f (-d) = 0`. -/
theorem ConvexFun.exists_isMinOn_of_recessionFunction_nonpos_imp (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f)
    (h : ∀ d, recessionFunction f d ≤ 0 → recessionFunction f (-d) ≤ 0) :
    ∃ z, IsMinOn f univ z := by
  have hK : ∀ d, recessionFunction f d ≤ 0 ↔ ∀ x, f (x + d) ≤ f x := fun d ↦
    hp.recessionFunction_nonpos_iff
  have hsmul : ∀ c : ℝ, 0 ≤ c → ∀ d, recessionFunction f d ≤ 0 →
      recessionFunction f (c • d) ≤ 0 := by
    intro c hc d hd
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_smul, hp.recessionFunction_zero]
    · rw [hf.recessionFunction_smul hp hc.le]
      calc (c : EReal) * recessionFunction f d ≤ c * 0 := (coe_mul_le_coe_mul_iff hc).2 hd
        _ = 0 := mul_zero _
  -- the constancy space of `f`
  let K : Submodule ℝ E :=
    { carrier := {d | recessionFunction f d ≤ 0}
      add_mem' := fun {a b} ha hb ↦ (hK _).2 fun x ↦ by
        rw [← add_assoc]
        exact ((hK b).1 hb _).trans ((hK a).1 ha x)
      zero_mem' := by
        show recessionFunction f 0 ≤ 0
        rw [hp.recessionFunction_zero]
      smul_mem' := fun c d hd ↦ by
        rcases le_or_gt 0 c with hc | hc
        · exact hsmul c hc d hd
        · have := hsmul (-c) (by linarith) (-d) (h d hd)
          rwa [smul_neg, neg_smul, neg_neg] at this }
  have hKeq : ∀ k ∈ K, ∀ x, f (x + k) = f x := fun k hk x ↦
    le_antisymm ((hK k).1 hk x) (by simpa using (hK (-k)).1 (h k hk) (x + k))
  obtain ⟨L, hKL⟩ := Submodule.exists_isCompl K
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  have hdec : ∀ y : E, ∃ l : L, f y = f l := by
    intro y
    have hy : y ∈ K ⊔ L := by rw [hKL.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.1 hy
    exact ⟨⟨l, hl⟩, by rw [add_comm]; exact hKeq k hk l⟩
  -- the restriction of `f` to `L`
  let g : L → EReal := fun y ↦ f y
  have hgc : ConvexFun g := hf.comp_linearMap L.subtype
  have hgl : LowerSemicontinuous g := hlsc.comp continuous_subtypeVal
  have hgp : IsProper g := by
    obtain ⟨x, hx⟩ := hp.nonempty_effectiveDomain
    obtain ⟨l, hl⟩ := hdec x
    refine ⟨fun y ↦ hp.bot_lt _, ⟨l, ?_⟩⟩
    show f l < ⊤
    rw [← hl]
    exact hx
  have hgrec : ∀ d : L, d ≠ 0 → 0 < recessionFunction g d := by
    intro d hd
    by_contra hneg
    obtain ⟨y, hy⟩ := hgp.nonempty_effectiveDomain
    have h1 := (hgc.recessionFunction_nonpos_iff hgl hgp hy).1 (not_lt.1 hneg)
    have h2 : recessionFunction f d ≤ 0 :=
      (hf.recessionFunction_nonpos_iff hlsc hp hy).2 fun t ht ↦ h1 t ht
    have h3 : (d : E) ∈ K ⊓ L := ⟨h2, d.2⟩
    rw [hKL.inf_eq_bot, Submodule.mem_bot] at h3
    exact hd (Subtype.ext h3)
  obtain ⟨z, hz⟩ := hgc.exists_isMinOn_of_recessionFunction_pos hgl hgp hgrec
  refine ⟨z, isMinOn_univ_iff.2 fun y ↦ ?_⟩
  obtain ⟨l, hl⟩ := hdec y
  rw [hl]
  exact isMinOn_univ_iff.1 hz l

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
      have hray := (hf.recessionFunction_le_coe_iff_of_le hlsc hp hr.ge).1 h.le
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
