/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.SimplicialSubdivision
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Conical branch and bound for concave minimization

The conical algorithms of [HT, Section VII.1][HT] minimize a concave function `f` over a compact
set `D` by subdividing a cone with apex `0 ∈ D` that contains `D`. Here the cones are given by
their sections with a fixed hyperplane `ℓ = 1`: a tree `T` of section simplices
(`ConvexAnalysis.Conical.IsSectionTree`) determines the cones `ConvexAnalysis.Conical.coneSet T p`
of a conical subdivision. On the cone of a node, the linear program `max ℓ` over the feasible part
has a value `μ` (`ConvexAnalysis.Conical.coneHeight`), the feasible part lies in the simplex with
vertices `0` and `μ • T p i`, and the least value of `f` at these vertices is a lower bound
(`ConvexAnalysis.Conical.conicalBound`, the bound of the branch and bound variant of
[HT, Section VII.1.8][HT]). If the section simplices are exhaustive, the bound is normal in the
sense of `ConvexAnalysis.BranchAndBound.IsNormal`, and the convergence theory of
`ConvexAnalysis.BranchAndBound` applies; with bisection of the section simplices this is the
algorithm of Thoai and Tuy ([ThoaiTuy1980]).

## Main definitions

* `ConvexAnalysis.Conical.coneSet T p`: the cone over the section simplex of the node `p`, equal
  to `PointedCone.hull ℝ (range (T p))` (`ConvexAnalysis.Conical.coneSet_eq_hull`).
* `ConvexAnalysis.Conical.IsSectionTree ℓ T`: the section simplices form a subdivision tree of the
  root simplex, which lies in the hyperplane `ℓ = 1`.
* `ConvexAnalysis.Conical.coneHeight D ℓ T p`: HT's `μ(Q)`, the supremum of `ℓ` on the feasible
  part of the cone; `ConvexAnalysis.Conical.coneMaxPoint D ℓ T p`: a maximizer, HT's `ω(Q)`.
* `ConvexAnalysis.Conical.conicalBound f D ℓ T p`: the least value of `f` at `0` and at the
  points `μ • T p i`.
* `ConvexAnalysis.Conical.IsConeNormal D ℓ T w`: the normality condition of
  [HT, Definition VII.1][HT] for cones with a fixed section hyperplane.
* `ConvexAnalysis.Conical.conicalPoint f w p`: the better of `0` and `w p`.

## Main statements

* `ConvexAnalysis.Conical.isSubdivision_coneSet`: the cones over a tree of section simplices form
  a subdivision tree of every set in the root cone.
* `ConvexAnalysis.Conical.coneSet_inter_subset_coneRegion`,
  `ConvexAnalysis.Conical.isLowerBound_conicalBound`,
  `ConvexAnalysis.Conical.conicalBound_le_cons`: the feasible part of a cone lies in the simplex
  with vertices `0` and `μ • T p i`, so for `f` concave the conical bound is a lower bound, and it
  does not decrease from a cone to a subcone ([HT, Section VII.1.8][HT]).
* `ConvexAnalysis.Conical.isConeNormal_of_isExhaustive`,
  `ConvexAnalysis.Conical.isNormal_conicalBound`: **exhaustive conical subdivisions are normal**
  ([HT, Corollary VII.1 (1)][HT]), and normality for cones makes the conical bound normal
  (`ConvexAnalysis.Conical.IsConeNormal.isNormal`).
* `ConvexAnalysis.Conical.isRun_conical`: the best-first run with deletion by bound and by
  infeasibility is a branch and bound run.
* `ConvexAnalysis.Conical.exists_isMinOn_and_tendsto_conical`,
  `ConvexAnalysis.Conical.isMinOn_of_mapClusterPt_of_le_incumbent_conical`,
  `ConvexAnalysis.Conical.exists_incumbent_sub_bound_le_conical`: **convergence of conical branch
  and bound** ([HT, Theorem VII.3][HT] in branch and bound form): on an exhaustive tree of section
  simplices, for `f` concave and continuous, the bounds and incumbent values tend to the minimum,
  cluster points of incumbent points are minimizers, and the stopping test with `ε > 0` is met
  after finitely many steps.
* `ConvexAnalysis.Conical.exists_isMinOn_and_tendsto_thoaiTuy`: the same for the best-first run
  with conical bisection, the algorithm of Thoai and Tuy ([HT, Remark VII.2][HT]).

## Implementation notes

* The setting is a real normed space `E` (`ℝⁿ` in HT), a compact `D` (a polytope in HT) with
  `0 ∈ D`, and a continuous linear functional `ℓ`, the hyperplane `eQ₀⁻¹ x = 1` of HT through the
  generators of the initial cone. The section simplices have `n + 1` vertices; the cones need not
  be simplicial in the sense of Mathlib's `PointedCone.IsSimplicial` (the generators need not be
  linearly independent). The value `μ` is a supremum
  over a compact set, not the value of a linear program; for a polytope `D` it is one.
* HT's conical algorithms (Algorithms VII.1 and VII.1*) scale the generators of each cone to the
  level surface `f = γ` of the current incumbent value and use the `γ`-extensions in the bound and
  the subdivision. Here the generators stay on the fixed hyperplane `ℓ = 1`, and the bound adds the
  value `f 0` at the apex; HT assume `f(z) < f(0)` at the generators instead. HT's bound
  `β(Q) = max (β(Q_anc), …)` takes the maximum with the bound of the parent; here the bound of a
  subcone is not smaller anyway (`ConvexAnalysis.Conical.conicalBound_le_cons`). The theorems are
  the branch and bound form of HT's convergence results, not a formalization of the algorithms
  with their phases and restarts.
* HT's Definition VII.1 compares the point `ωˢ` of the linear program with its `γ`-extension on
  the level surface; with a fixed hyperplane the condition becomes that `ωˢ` comes close to all
  points `μ • T p i` (`ConvexAnalysis.Conical.IsConeNormal`). Its consequence used by the
  convergence theory is `ConvexAnalysis.BranchAndBound.IsNormal` for the conical bound, which is
  proved directly from exhaustiveness. Normal subdivision rules that are not exhaustive (HT's
  `ω`-subdivision with the normality test of Section VII.1.3) are not covered.
* Mathlib has simplicial pointed cones (`PointedCone.IsSimplicial`) but no conical subdivisions or
  branch and bound; optlib and ReasBook have neither, and no open Mathlib pull request covers them.
* Checked in the book: in the branch and bound variant ([HT, Section VII.1.8][HT], p. 320),
  `β(Q) = α` when `μ(Q) ≤ 1` and `β(Q) < α` otherwise, so the remark "`β(Q) > α` if and only if
  `μ(Q) ≤ 1`" should read `β(Q) ≥ α`. In Step 2 of Algorithm VII.1* (p. 322) and of Algorithm VII.2
  (p. 325), the set `ℛ_k = {Q ∈ ℳ_k | β(Q) ≥ γ_k - ε}` of cones kept should be defined by
  `β(Q) < γ_k - ε`, as the proof on p. 322 (`γ_s - ε > β(Q_s)`) and the deletion rule show.

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer,
  1996, Section VII.1.
* [N. V. Thoai, H. Tuy, *Convergent algorithms for minimizing a concave function*][ThoaiTuy1980],
  Math. Oper. Res. 5 (1980), 556–566.

## Tags

conical algorithm, conical subdivision, cone splitting, bisection, normal subdivision, branch and
bound, concave minimization, global optimization
-/

@[expose] public section

open Set Function Filter Topology Metric

open scoped Pointwise

namespace ConvexAnalysis

namespace Conical

open BranchAndBound

/-! ### Cones over section simplices -/

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {κ : Type*}
  {T : List κ → Fin (n + 1) → E} {ℓ : StrongDual ℝ E} {p q : List κ} {x : E}

/-- The cone of the node `p` of a tree of section simplices: the union of the multiples `t • M`,
`t ≥ 0`, of the simplex `M` with vertices `T p i`, the cone `con(Q)` of [HT, Section VII.1][HT]
generated by the columns of `Q = (T p 0, …, T p n)` (`ConvexAnalysis.Conical.coneSet_eq_hull`). -/
def coneSet (T : List κ → Fin (n + 1) → E) (p : List κ) : Set E :=
  ⋃ (t : ℝ) (_ : 0 ≤ t), t • convexHull ℝ (range (T p))

/-- The points of the cone of a node are the nonnegative combinations of its generators. -/
theorem mem_coneSet_iff_exists_sum :
    x ∈ coneSet T p ↔ ∃ c : Fin (n + 1) → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • T p i = x := by
  constructor
  · intro hx
    obtain ⟨t, ht, y, hy, rfl⟩ :
        ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ convexHull ℝ (range (T p)), t • y = x := by
      simpa [coneSet, mem_smul_set] using hx
    obtain ⟨w, hw0, -, rfl⟩ := mem_convexHull_range_iff_exists_sum_smul.1 hy
    exact ⟨fun i ↦ t * w i, fun i ↦ mul_nonneg ht (hw0 i), by simp [Finset.smul_sum, mul_smul]⟩
  · rintro ⟨c, hc0, rfl⟩
    set S := ∑ i, c i with hS
    rcases (Finset.sum_nonneg fun i _ ↦ hc0 i : 0 ≤ S).lt_or_eq with hpos | hzero
    · refine mem_iUnion₂.2 ⟨S, hpos.le, mem_smul_set.2 ⟨∑ i, (c i / S) • T p i,
        mem_convexHull_range_iff_exists_sum_smul.2 ⟨fun i ↦ c i / S,
          fun i ↦ div_nonneg (hc0 i) hpos.le, by rw [← Finset.sum_div, div_self hpos.ne'], rfl⟩,
        ?_⟩⟩
      simp only [Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_cancel₀ _ hpos.ne']
    · have hc : ∀ i, c i = 0 := fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg
        fun i _ ↦ hc0 i).1 hzero.symm i (Finset.mem_univ i)
      refine mem_iUnion₂.2 ⟨0, le_rfl, mem_smul_set.2 ⟨T p 0, subset_convexHull ℝ _
        (mem_range_self 0), ?_⟩⟩
      simp [hc]

/-- The cone of a node is the pointed cone `PointedCone.hull ℝ` generated by its vertices. -/
theorem coneSet_eq_hull (T : List κ → Fin (n + 1) → E) (p : List κ) :
    coneSet T p = PointedCone.hull ℝ (range (T p)) := by
  ext x
  rw [mem_coneSet_iff_exists_sum, SetLike.mem_coe, PointedCone.hull,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc0, rfl⟩
    exact ⟨fun i ↦ ⟨c i, hc0 i⟩, by simp []⟩
  · rintro ⟨c, rfl⟩
    exact ⟨fun i ↦ c i, fun i ↦ (c i).2, by simp []⟩

/-- The cone of a node is convex. -/
theorem convex_coneSet (T : List κ → Fin (n + 1) → E) (p : List κ) :
    Convex ℝ (coneSet T p) := by
  rw [coneSet_eq_hull]
  exact (PointedCone.hull ℝ (range (T p))).convex

/-- The apex `0` lies in every cone. -/
theorem zero_mem_coneSet (T : List κ → Fin (n + 1) → E) (p : List κ) : 0 ∈ coneSet T p :=
  mem_coneSet_iff_exists_sum.2 ⟨0, fun _ ↦ le_rfl, by simp⟩

/-- Nonnegative multiples of points of the section simplex lie in the cone. -/
theorem smul_mem_coneSet {t : ℝ} (ht : 0 ≤ t) {y : E} (hy : y ∈ convexHull ℝ (range (T p))) :
    t • y ∈ coneSet T p :=
  mem_iUnion₂.2 ⟨t, ht, smul_mem_smul_set hy⟩

/-- Cones over nested simplices are nested. -/
theorem coneSet_subset_coneSet
    (h : convexHull ℝ (range (T q)) ⊆ convexHull ℝ (range (T p))) : coneSet T q ⊆ coneSet T p :=
  iUnion₂_mono fun _ _ ↦ smul_set_mono h

/-- The cones over a subdivision tree of the root simplex form a subdivision tree of every set
`D` in the root cone ([HT, Section VII.1.1][HT]). -/
theorem isSubdivision_coneSet
    (hT : IsSubdivision (convexHull ℝ (range (T []))) fun p ↦ convexHull ℝ (range (T p)))
    {D : Set E} (hD : D ⊆ coneSet T []) : IsSubdivision D (coneSet T) where
  subset_root := hD
  subset_parent p i := coneSet_subset_coneSet (hT.subset_parent p i)
  inter_subset_iUnion p := by
    rintro x ⟨hx, -⟩
    obtain ⟨t, ht, y, hy, rfl⟩ :
        ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ convexHull ℝ (range (T p)), t • y = x := by
      simpa [coneSet, mem_smul_set] using hx
    have hy0 : y ∈ convexHull ℝ (range (T [])) :=
      (by simpa using hT.subset_append p [] :
        convexHull ℝ (range (T p)) ⊆ convexHull ℝ (range (T []))) hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hT.inter_subset_iUnion p ⟨hy, hy0⟩)
    exact mem_iUnion.2 ⟨i, smul_mem_coneSet ht hi⟩

/-- `IsSectionTree ℓ T`: the simplices with vertices `T p` form a **tree of section simplices**:
a subdivision tree of the root simplex, which lies in the hyperplane `ℓ = 1`. The cones over them
(`ConvexAnalysis.Conical.coneSet`) are the cones of a conical subdivision with apex `0`
([HT, Section VII.1.1][HT]; HT's hyperplane `H₀` through the generators of the initial cone). -/
structure IsSectionTree (ℓ : StrongDual ℝ E) (T : List κ → Fin (n + 1) → E) : Prop where
  /-- The simplices form a subdivision tree of the root simplex. -/
  isSubdivision : IsSubdivision (convexHull ℝ (range (T []))) fun p ↦ convexHull ℝ (range (T p))
  /-- The root simplex lies in the hyperplane `ℓ = 1`. -/
  apply_root : ∀ i, ℓ (T [] i) = 1

namespace IsSectionTree

/-- The functional `ℓ` is `1` on all section simplices. -/
theorem apply_eq_one (hT : IsSectionTree ℓ T) {y : E} (hy : y ∈ convexHull ℝ (range (T p))) :
    ℓ y = 1 := by
  have hy0 : y ∈ convexHull ℝ (range (T [])) :=
    (by simpa using hT.isSubdivision.subset_append p [] :
      convexHull ℝ (range (T p)) ⊆ convexHull ℝ (range (T []))) hy
  obtain ⟨w, -, hw1, rfl⟩ := mem_convexHull_range_iff_exists_sum_smul.1 hy0
  simp [map_sum, hT.apply_root, hw1]

/-- The functional `ℓ` is `1` at all generators. -/
theorem apply_vertex (hT : IsSectionTree ℓ T) (p : List κ) (i : Fin (n + 1)) : ℓ (T p i) = 1 :=
  hT.apply_eq_one (subset_convexHull ℝ _ (mem_range_self i))

/-- **Coordinates in a cone**: `ℓ (∑ c i • T p i) = ∑ c i`. -/
theorem apply_sum (hT : IsSectionTree ℓ T) (p : List κ) (c : Fin (n + 1) → ℝ) :
    ℓ (∑ i, c i • T p i) = ∑ i, c i := by
  simp [map_sum, hT.apply_vertex]

/-- **Membership in a cone**: a point lies in the cone of a node if and only if it is the apex or
`ℓ` is positive at it and its projection `(ℓ x)⁻¹ • x` to the hyperplane `ℓ = 1` lies in the
section simplex. -/
theorem mem_coneSet_iff (hT : IsSectionTree ℓ T) :
    x ∈ coneSet T p ↔
      x = 0 ∨ (0 < ℓ x ∧ (ℓ x)⁻¹ • x ∈ convexHull ℝ (range (T p))) := by
  constructor
  · intro hx
    obtain ⟨t, ht, y, hy, rfl⟩ :
        ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ convexHull ℝ (range (T p)), t • y = x := by
      simpa [coneSet, mem_smul_set] using hx
    rcases ht.lt_or_eq with ht | rfl
    · refine Or.inr ?_
      rw [map_smul, hT.apply_eq_one hy, smul_eq_mul, mul_one, smul_smul, inv_mul_cancel₀ ht.ne',
        one_smul]
      exact ⟨ht, hy⟩
    · exact Or.inl (zero_smul _ _)
  · rintro (rfl | ⟨hpos, hx⟩)
    · exact zero_mem_coneSet T p
    · have := smul_mem_coneSet (T := T) hpos.le hx
      rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at this

/-- The functional `ℓ` is nonnegative on the cones. -/
theorem apply_nonneg (hT : IsSectionTree ℓ T) (hx : x ∈ coneSet T p) : 0 ≤ ℓ x := by
  rcases hT.mem_coneSet_iff.1 hx with rfl | ⟨hpos, -⟩
  · simp
  · exact hpos.le

end IsSectionTree

/-- The bisection tree of a simplex in the hyperplane `ℓ = 1` is a tree of section simplices; its
cones form the **conical bisection** of Thoai and Tuy ([HT, Section VII.1.4][HT]). -/
theorem isSectionTree_bisectionTree {V : Fin (n + 1) → E} (hV : ∀ i, ℓ (V i) = 1) :
    IsSectionTree ℓ (Simplicial.bisectionTree V) where
  isSubdivision := Simplicial.isSubdivision_bisectionSet (subset_refl _)
  apply_root := hV

/-- A multiple `t • y`, `0 ≤ t ≤ μ`, of a point `y` of the simplex with vertices `V` lies in the
simplex with vertices `0` and `μ • V i`. -/
theorem smul_mem_convexHull_insert_zero {V : Fin (n + 1) → E} {μ t : ℝ} (ht : 0 ≤ t)
    (htμ : t ≤ μ) {y : E} (hy : y ∈ convexHull ℝ (range V)) :
    t • y ∈ convexHull ℝ (insert 0 (range (μ • V))) := by
  rcases (ht.trans htμ).lt_or_eq with hμ | hμ
  · have hμy : μ • y ∈ convexHull ℝ (insert 0 (range (μ • V))) := by
      obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_range_iff_exists_sum_smul.1 hy
      refine convexHull_mono (subset_insert _ _)
        (mem_convexHull_range_iff_exists_sum_smul.2 ⟨w, hw0, hw1, ?_⟩)
      simp only [Pi.smul_apply, Finset.smul_sum, smul_comm μ]
    have := (convex_convexHull ℝ _).smul_mem_of_zero_mem
      (subset_convexHull ℝ _ (mem_insert _ _)) hμy ⟨div_nonneg ht hμ.le, (div_le_one hμ).2 htμ⟩
    rwa [smul_smul, div_mul_cancel₀ _ hμ.ne'] at this
  · have ht0 : t = 0 := le_antisymm (hμ ▸ htμ) ht
    rw [ht0, zero_smul]
    exact subset_convexHull ℝ _ (mem_insert _ _)

end Cone

/-! ### The bound of the conical algorithm -/

section Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {κ : Type*}
  {T : List κ → Fin (n + 1) → E} {ℓ : StrongDual ℝ E} {D : Set E} {f : E → ℝ}
  {p q : List κ} {x : E}

/-- The **height** `μ(Q)` of the cone of the node `p` ([HT, Section VII.1.1][HT], (2)): the
supremum of `ℓ` over the feasible part of the cone, the value of the linear program `LP(Q, D)`
when `D` is a polytope. It is `0` if the feasible part is empty. -/
noncomputable def coneHeight (D : Set E) (ℓ : StrongDual ℝ E) (T : List κ → Fin (n + 1) → E)
    (p : List κ) : ℝ :=
  sSup (ℓ '' (coneSet T p ∩ D))

/-- The simplex with vertices `0` and `μ • T p i`, `μ` the height of the cone: it contains the
feasible part of the cone (`ConvexAnalysis.Conical.coneSet_inter_subset_coneRegion`). -/
noncomputable def coneRegion (D : Set E) (ℓ : StrongDual ℝ E) (T : List κ → Fin (n + 1) → E)
    (p : List κ) : Set E :=
  convexHull ℝ (insert 0 (range (coneHeight D ℓ T p • T p)))

/-- The **bound of the conical branch and bound method** ([HT, Section VII.1.8][HT]): the least
value of `f` at the apex `0` and at the points `μ • T p i` where the generators of the cone meet
the hyperplane `ℓ = μ` through the solution of the linear program. -/
noncomputable def conicalBound (f : E → ℝ) (D : Set E) (ℓ : StrongDual ℝ E)
    (T : List κ → Fin (n + 1) → E) (p : List κ) : ℝ :=
  min (f 0) (Finset.univ.inf' Finset.univ_nonempty fun i ↦ f (coneHeight D ℓ T p • T p i))

/-- `ℓ` is bounded above on the feasible part of every cone, for compact `D`. -/
theorem bddAbove_image (hD : IsCompact D) : BddAbove (ℓ '' (coneSet T p ∩ D)) :=
  (hD.bddAbove_image ℓ.continuous.continuousOn).mono (image_mono inter_subset_right)

/-- On the feasible part of a cone, `ℓ` is at most the height. -/
theorem apply_le_coneHeight (hD : IsCompact D) (hx : x ∈ coneSet T p ∩ D) :
    ℓ x ≤ coneHeight D ℓ T p :=
  le_csSup (bddAbove_image hD) ⟨x, hx, rfl⟩

/-- The height is nonnegative. -/
theorem coneHeight_nonneg (hT : IsSectionTree ℓ T) : 0 ≤ coneHeight D ℓ T p :=
  Real.sSup_nonneg fun _ ⟨_, hy, hyx⟩ ↦ hyx ▸ hT.apply_nonneg hy.1

/-- The height does not increase from a cone to a subcone with a feasible point. -/
theorem coneHeight_le_coneHeight (hD : IsCompact D)
    (h : convexHull ℝ (range (T q)) ⊆ convexHull ℝ (range (T p)))
    (hne : (coneSet T q ∩ D).Nonempty) : coneHeight D ℓ T q ≤ coneHeight D ℓ T p :=
  csSup_le_csSup (bddAbove_image hD) (hne.image _)
    (image_mono (inter_subset_inter_left _ (coneSet_subset_coneSet h)))

/-- The **feasible part of a cone lies in the simplex** with vertices `0` and `μ • T p i`. -/
theorem coneSet_inter_subset_coneRegion (hT : IsSectionTree ℓ T) (hD : IsCompact D) :
    coneSet T p ∩ D ⊆ coneRegion D ℓ T p := by
  intro x hx
  rcases hT.mem_coneSet_iff.1 hx.1 with rfl | ⟨hpos, hy⟩
  · exact subset_convexHull ℝ _ (mem_insert _ _)
  · have := smul_mem_convexHull_insert_zero hpos.le (apply_le_coneHeight hD hx) hy
    rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at this

/-- The simplex of a node lies in its cone. -/
theorem coneRegion_subset_coneSet (hT : IsSectionTree ℓ T) :
    coneRegion D ℓ T p ⊆ coneSet T p := by
  refine convexHull_min (insert_subset (zero_mem_coneSet T p) (range_subset_iff.2 fun i ↦ ?_))
    (convex_coneSet T p)
  exact smul_mem_coneSet (coneHeight_nonneg hT) (subset_convexHull ℝ _ (mem_range_self i))

/-- The feasible part of a cone is the feasible part of its simplex. -/
theorem coneSet_inter_eq (hT : IsSectionTree ℓ T) (hD : IsCompact D) :
    coneSet T p ∩ D = coneRegion D ℓ T p ∩ D :=
  Subset.antisymm (subset_inter (coneSet_inter_subset_coneRegion hT hD) inter_subset_right)
    (inter_subset_inter_left _ (coneRegion_subset_coneSet hT))

/-- The feasible part of a cone is compact, for compact `D`. -/
theorem isCompact_coneSet_inter (hT : IsSectionTree ℓ T) (hD : IsCompact D) :
    IsCompact (coneSet T p ∩ D) := by
  rw [coneSet_inter_eq hT hD]
  exact ((Set.toFinite _).isCompact_convexHull ℝ).inter_right hD.isClosed

/-- The simplices of nested cones are nested. -/
theorem coneRegion_subset_coneRegion (hT : IsSectionTree ℓ T) (hD : IsCompact D)
    (h : convexHull ℝ (range (T q)) ⊆ convexHull ℝ (range (T p)))
    (hne : (coneSet T q ∩ D).Nonempty) : coneRegion D ℓ T q ⊆ coneRegion D ℓ T p := by
  refine convexHull_min (insert_subset (subset_convexHull ℝ _ (mem_insert _ _))
    (range_subset_iff.2 fun i ↦ ?_)) (convex_convexHull ℝ _)
  exact smul_mem_convexHull_insert_zero (coneHeight_nonneg hT)
    (coneHeight_le_coneHeight hD h hne) (h (subset_convexHull ℝ _ (mem_range_self i)))

/-- The simplex of a node with a feasible point lies in the simplex of the root. -/
theorem coneRegion_subset_root (hT : IsSectionTree ℓ T) (hD : IsCompact D)
    (hne : (coneSet T p ∩ D).Nonempty) : coneRegion D ℓ T p ⊆ coneRegion D ℓ T [] :=
  coneRegion_subset_coneRegion hT hD (by simpa using hT.isSubdivision.subset_append p []) hne

/-- For `f` concave on the simplex of the root, the conical bound of a node with a feasible point
is at most `f` on the simplex of the node (the minimum of a concave function over a simplex is
attained at a vertex). -/
theorem conicalBound_le (hT : IsSectionTree ℓ T) (hD : IsCompact D)
    (hf : ConcaveOn ℝ (coneRegion D ℓ T []) f) (hne : (coneSet T p ∩ D).Nonempty) {y : E}
    (hy : y ∈ coneRegion D ℓ T p) : conicalBound f D ℓ T p ≤ f y := by
  obtain ⟨v, hv, hvy⟩ := (hf.subset (coneRegion_subset_root hT hD hne)
    (convex_convexHull ℝ _)).exists_le_of_mem_convexHull (subset_convexHull ℝ _) hy
  refine le_trans ?_ hvy
  rcases hv with rfl | ⟨i, rfl⟩
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))

/-- **The conical bound is a lower bound** ([HT, Section VII.1.8][HT]) for `f` concave on the
simplex of the root with vertices `0` and `μ₀ • T [] i`. -/
theorem isLowerBound_conicalBound (hT : IsSectionTree ℓ T) (hD : IsCompact D)
    (hf : ConcaveOn ℝ (coneRegion D ℓ T []) f) :
    IsLowerBound D f (coneSet T) (conicalBound f D ℓ T) :=
  fun _ y hy ↦ conicalBound_le hT hD hf ⟨y, hy⟩ (coneSet_inter_subset_coneRegion hT hD hy)

/-- **The conical bound does not decrease** from a cone to a subcone with a feasible point. -/
theorem conicalBound_le_cons (hT : IsSectionTree ℓ T) (hD : IsCompact D)
    (hf : ConcaveOn ℝ (coneRegion D ℓ T []) f) {i : κ}
    (hne : (coneSet T (i :: p) ∩ D).Nonempty) :
    conicalBound f D ℓ T p ≤ conicalBound f D ℓ T (i :: p) := by
  have hsub : convexHull ℝ (range (T (i :: p))) ⊆ convexHull ℝ (range (T p)) :=
    hT.isSubdivision.subset_parent p i
  have hne' : (coneSet T p ∩ D).Nonempty :=
    hne.mono (inter_subset_inter_left _ (coneSet_subset_coneSet hsub))
  refine le_min (min_le_left _ _) (Finset.le_inf' _ _ fun j _ ↦ conicalBound_le hT hD hf hne' ?_)
  exact coneRegion_subset_coneRegion hT hD hsub hne
    (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self j)))

/-- A point of the feasible part of a cone at which `ℓ` is maximal (HT's `ω(Q)`, the solution of
the linear program) is at distance at most `μ` times the diameter of the section simplex from each
point `μ • T p i`. -/
theorem dist_le_of_isMaxOn (hT : IsSectionTree ℓ T) (hD : IsCompact D) {w : E}
    (hw : w ∈ coneSet T p ∩ D) (hmax : ∀ x ∈ coneSet T p ∩ D, ℓ x ≤ ℓ w) (i : Fin (n + 1)) :
    dist w (coneHeight D ℓ T p • T p i) ≤ coneHeight D ℓ T p * diam (range (T p)) := by
  have hμ : ℓ w = coneHeight D ℓ T p :=
    le_antisymm (apply_le_coneHeight hD hw) (csSup_le ((nonempty_of_mem hw).image ℓ)
      fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hmax x hx)
  rcases hT.mem_coneSet_iff.1 hw.1 with rfl | ⟨hpos, hy⟩
  · rw [map_zero] at hμ
    rw [← hμ, zero_smul, dist_self, zero_mul]
  · have hw' : w = ℓ w • ((ℓ w)⁻¹ • w) := by
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [← hμ]
    nth_rw 1 [hw']
    rw [dist_smul₀, Real.norm_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_left (Simplicial.dist_le_diam_of_mem_convexHull hy
      (subset_convexHull ℝ _ (mem_range_self i))) hpos.le

/-- `IsConeNormal D ℓ T w`: the **normality condition for cones** with the points `w p` (HT's
`ω(Q)`): along every nested sequence of nodes with feasible points, `w (p k)` comes frequently
arbitrarily close to all the points `μ • T (p k) i` that define the bound. It is the form that
[HT, Definition VII.1][HT] (3), `lim inf ‖qˢ - ω̂ˢ‖ = 0`, takes for the bound with a fixed section
hyperplane used here: HT place the generators on the level surface `f = α` and compare the point
`qˢ` of the ray through `ωˢ` on the section with the point `ω̂ˢ` on that surface; with generators
on a fixed hyperplane, `f` differs at the generators, and the condition must bring `ωˢ` close to
all of them. -/
def IsConeNormal (D : Set E) (ℓ : StrongDual ℝ E) (T : List κ → Fin (n + 1) → E)
    (w : List κ → E) : Prop :=
  ∀ p : ℕ → List κ, (∀ k, ∃ i, p (k + 1) = i :: p k) → (∀ k, (coneSet T (p k) ∩ D).Nonempty) →
    ∀ ε > 0, ∃ᶠ k in atTop, ∀ i, dist (w (p k)) (coneHeight D ℓ T (p k) • T (p k) i) < ε

/-- **Exhaustive conical subdivisions are normal** ([HT, Corollary VII.1 (1)][HT]): if the section
simplices of every nested sequence shrink to a point, then the maximizers `w p` of `ℓ` on the
feasible parts satisfy the normality condition for cones; the distances even tend to `0`. -/
theorem isConeNormal_of_isExhaustive (hT : IsSectionTree ℓ T) (hD : IsCompact D)
    (hex : IsExhaustive fun p ↦ convexHull ℝ (range (T p))) {w : List κ → E}
    (hw : ∀ p, (coneSet T p ∩ D).Nonempty →
      w p ∈ coneSet T p ∩ D ∧ ∀ x ∈ coneSet T p ∩ D, ℓ x ≤ ℓ (w p)) :
    IsConeNormal D ℓ T w := by
  intro p hp hne ε hε
  have hd := hex.tendsto_diam hp
  simp only [convexHull_diam] at hd
  have hμ0 := coneHeight_nonneg (D := D) (p := []) hT
  have hlim : Tendsto (fun k ↦ coneHeight D ℓ T [] * diam (range (T (p k)))) atTop (𝓝 0) := by
    simpa using hd.const_mul (coneHeight D ℓ T [])
  refine ((hlim.eventually (gt_mem_nhds hε)).mono fun k hk i ↦ ?_).frequently
  refine ((dist_le_of_isMaxOn hT hD (hw _ (hne k)).1 (hw _ (hne k)).2 i).trans ?_).trans_lt hk
  exact mul_le_mul_of_nonneg_right (coneHeight_le_coneHeight hD
    (by simpa using hT.isSubdivision.subset_append (p k) []) (hne k)) diam_nonneg

/-- **The normality condition for cones makes the conical bound normal** in the sense of
`ConvexAnalysis.BranchAndBound.IsNormal`, for `f` continuous on the simplex of the root, the
maximizers `w p` of `ℓ` on the feasible parts, and evaluated points `pt p` at least as good as `0`
and `w p` (for example the better of the two, `ConvexAnalysis.Conical.conicalPoint`). -/
theorem IsConeNormal.isNormal (hT : IsSectionTree ℓ T) (hD : IsCompact D)
    (hc : ContinuousOn f (coneRegion D ℓ T [])) {w pt : List κ → E}
    (hw : ∀ p, (coneSet T p ∩ D).Nonempty → w p ∈ coneSet T p ∩ D)
    (hpt : ∀ p, (coneSet T p ∩ D).Nonempty → f (pt p) ≤ f 0 ∧ f (pt p) ≤ f (w p))
    (hn : IsConeNormal D ℓ T w) : IsNormal D f (coneSet T) (conicalBound f D ℓ T) pt := by
  intro p hp hne ε hε
  have huc := ((Set.toFinite _).isCompact_convexHull ℝ).uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδε⟩ := huc ε hε
  refine (hn p hp hne δ hδ).mono fun k hk ↦ ?_
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun i ↦ f (coneHeight D ℓ T (p k) • T (p k) i)
  have hsub := coneRegion_subset_root hT hD (hne k)
  have hwR : w (p k) ∈ coneRegion D ℓ T [] :=
    hsub (coneSet_inter_subset_coneRegion hT hD (hw _ (hne k)))
  have hvR : coneHeight D ℓ T (p k) • T (p k) j ∈ coneRegion D ℓ T [] :=
    hsub (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self j)))
  have h1 := hδε _ hwR _ hvR (hk j)
  rw [Real.dist_eq] at h1
  obtain ⟨hp0, hpw⟩ := hpt _ (hne k)
  rw [conicalBound, hj, sub_lt_iff_lt_add', ← sub_lt_iff_lt_add, lt_min_iff]
  constructor <;> linarith [le_abs_self (f (w (p k)) - f (coneHeight D ℓ T (p k) • T (p k) j))]

/-- **Exhaustive conical subdivisions are normal** ([HT, Corollary VII.1 (1)][HT]) for the conical
bound: on a tree of section simplices that is exhaustive, with `f` continuous on the simplex of the
root, the maximizers `w p` of `ℓ` and evaluated points `pt p` at least as good as `0` and `w p`, the
conical bound is normal. -/
theorem isNormal_conicalBound (hT : IsSectionTree ℓ T) (hD : IsCompact D)
    (hex : IsExhaustive fun p ↦ convexHull ℝ (range (T p)))
    (hc : ContinuousOn f (coneRegion D ℓ T [])) {w pt : List κ → E}
    (hw : ∀ p, (coneSet T p ∩ D).Nonempty →
      w p ∈ coneSet T p ∩ D ∧ ∀ x ∈ coneSet T p ∩ D, ℓ x ≤ ℓ (w p))
    (hpt : ∀ p, (coneSet T p ∩ D).Nonempty → f (pt p) ≤ f 0 ∧ f (pt p) ≤ f (w p)) :
    IsNormal D f (coneSet T) (conicalBound f D ℓ T) pt :=
  (isConeNormal_of_isExhaustive hT hD hex hw).isNormal hT hD hc (fun p hp ↦ (hw p hp).1) hpt

end Bound

/-! ### The points of the linear programs and the run -/

section Points

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {κ : Type*}
  {T : List κ → Fin (n + 1) → E} {ℓ : StrongDual ℝ E} {D : Set E} {f : E → ℝ} {p : List κ}

/-- A maximizer of `ℓ` on the feasible part of a cone exists for compact `D`. -/
theorem exists_isMaxOn (hT : IsSectionTree ℓ T) (hD : IsCompact D)
    (hne : (coneSet T p ∩ D).Nonempty) :
    ∃ w ∈ coneSet T p ∩ D, ∀ x ∈ coneSet T p ∩ D, ℓ x ≤ ℓ w := by
  obtain ⟨w, hw, hmax⟩ := (isCompact_coneSet_inter hT hD).exists_isMaxOn hne
    ℓ.continuous.continuousOn
  exact ⟨w, hw, fun x hx ↦ hmax hx⟩

open Classical in
/-- A maximizer of `ℓ` on the feasible part of the cone of `p` (HT's `ω(Q)`, the solution of the
linear program `LP(Q, D)`), if there is one, and `0` otherwise. -/
noncomputable def coneMaxPoint (D : Set E) (ℓ : StrongDual ℝ E) (T : List κ → Fin (n + 1) → E)
    (p : List κ) : E :=
  if h : ∃ w ∈ coneSet T p ∩ D, ∀ x ∈ coneSet T p ∩ D, ℓ x ≤ ℓ w then h.choose else 0

/-- `ConvexAnalysis.Conical.coneMaxPoint` maximizes `ℓ` on the feasible part of the cone. -/
theorem coneMaxPoint_spec (hT : IsSectionTree ℓ T) (hD : IsCompact D)
    (hne : (coneSet T p ∩ D).Nonempty) :
    coneMaxPoint D ℓ T p ∈ coneSet T p ∩ D ∧
      ∀ x ∈ coneSet T p ∩ D, ℓ x ≤ ℓ (coneMaxPoint D ℓ T p) := by
  have h := exists_isMaxOn hT hD hne
  simp only [coneMaxPoint, h, ↓reduceDIte]
  exact h.choose_spec

/-- The better of the apex `0` and the point `w p`: the point at which the conical algorithm
evaluates `f` on the node `p`. -/
noncomputable def conicalPoint (f : E → ℝ) (w : List κ → E) (p : List κ) : E :=
  if f (w p) ≤ f 0 then w p else 0

omit [NormedSpace ℝ E] in
/-- The point `ConvexAnalysis.Conical.conicalPoint` is at least as good as `0` and `w p`. -/
theorem conicalPoint_le (f : E → ℝ) (w : List κ → E) (p : List κ) :
    f (conicalPoint f w p) ≤ f 0 ∧ f (conicalPoint f w p) ≤ f (w p) := by
  unfold conicalPoint
  split_ifs with h
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, (not_le.1 h).le⟩

/-- The point `ConvexAnalysis.Conical.conicalPoint` is feasible if `0 ∈ D` and `w p` is a feasible
point of the cone. -/
theorem conicalPoint_mem (h0 : (0 : E) ∈ D) {w : List κ → E} (hw : w p ∈ coneSet T p ∩ D) :
    conicalPoint f w p ∈ coneSet T p ∩ D := by
  unfold conicalPoint
  split_ifs
  · exact hw
  · exact ⟨zero_mem_coneSet T p, h0⟩

variable [Fintype κ] [DecidableEq κ]

/-- The **conical branch and bound method**: the best-first run that deletes by bound and by
infeasibility (`ConvexAnalysis.BranchAndBound.bestFirstPrunedNode`) with the conical bound is a
branch and bound run, for a compact `D` in the root cone with `0 ∈ D`, `f` concave on the simplex
of the root, and feasible evaluated points `pt p` (for example
`ConvexAnalysis.Conical.conicalPoint f (ConvexAnalysis.Conical.coneMaxPoint D ℓ T)`). -/
theorem isRun_conical (hT : IsSectionTree ℓ T) (hD : IsCompact D) (h0 : (0 : E) ∈ D)
    (hDK : D ⊆ coneSet T []) (hf : ConcaveOn ℝ (coneRegion D ℓ T []) f) {pt : List κ → E}
    (hpt : ∀ p, pt p ∈ coneSet T p ∩ D) :
    IsRun D f (coneSet T) (conicalBound f D ℓ T)
      (bestFirstPrunedPartition D f (coneSet T) (conicalBound f D ℓ T) pt)
      (bestFirstPrunedNode D f (coneSet T) (conicalBound f D ℓ T) pt)
      fun k ↦ pt (bestFirstPrunedNode D f (coneSet T) (conicalBound f D ℓ T) pt k) :=
  isRun_bestFirstPruned (isSubdivision_coneSet hT.isSubdivision hDK)
    (isLowerBound_conicalBound hT hD hf) ⟨0, h0⟩ fun p _ ↦ hpt p

end Points

/-! ### Convergence -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {κ : Type*}
  [Fintype κ] [DecidableEq κ]
  {T : List κ → Fin (n + 1) → E} {ℓ : StrongDual ℝ E} {D : Set E} {f : E → ℝ}
  {P : ℕ → Finset (List κ)} {sel : ℕ → List κ} {x : ℕ → E} {w pt : List κ → E}

/-- The run of the conical algorithm on an exhaustive tree of section simplices is consistent in
the sense of Horst and Tuy. -/
theorem isConsistentRun_conical
    (h : IsRun D f (coneSet T) (conicalBound f D ℓ T) P sel x) (hT : IsSectionTree ℓ T)
    (hex : IsExhaustive fun p ↦ convexHull ℝ (range (T p))) (hD : IsCompact D)
    (hDK : D ⊆ coneSet T []) (hf : ConcaveOn ℝ (coneRegion D ℓ T []) f)
    (hc : ContinuousOn f (coneRegion D ℓ T []))
    (hw : ∀ p, (coneSet T p ∩ D).Nonempty →
      w p ∈ coneSet T p ∩ D ∧ ∀ x ∈ coneSet T p ∩ D, ℓ x ≤ ℓ (w p))
    (hpt : ∀ p, (coneSet T p ∩ D).Nonempty → f (pt p) ≤ f 0 ∧ f (pt p) ≤ f (w p))
    (hx : ∀ k, f (x k) ≤ f (pt (sel k))) : IsConsistentRun f (conicalBound f D ℓ T) sel x :=
  h.isConsistentRun_of_isNormal (isSubdivision_coneSet hT.isSubdivision hDK)
    (isLowerBound_conicalBound hT hD hf) (fun _ _ hne ↦ conicalBound_le_cons hT hD hf hne)
    (isNormal_conicalBound hT hD hex hc hw hpt) hx

/-- **Convergence of conical branch and bound** ([HT, Theorem VII.3][HT] in branch and bound form;
with bisection the algorithm of Thoai and Tuy, [HT, Remark VII.2][HT]): on an exhaustive tree of
section simplices, for `D` compact in the root cone with `0 ∈ D`, and `f` concave and continuous
on the simplex of the root, every run that evaluates `f` at points at least as good as the better
of `0` and a maximizer `w p` of `ℓ` on the feasible part of the selected cone has a minimizer `z`
of `f` on `D`, and the bounds increase and the incumbent values decrease to `f z`. -/
theorem exists_isMinOn_and_tendsto_conical
    (h : IsRun D f (coneSet T) (conicalBound f D ℓ T) P sel x) (hT : IsSectionTree ℓ T)
    (hex : IsExhaustive fun p ↦ convexHull ℝ (range (T p))) (hD : IsCompact D)
    (hDK : D ⊆ coneSet T []) (hf : ConcaveOn ℝ (coneRegion D ℓ T []) f)
    (hc : ContinuousOn f (coneRegion D ℓ T []))
    (hw : ∀ p, (coneSet T p ∩ D).Nonempty →
      w p ∈ coneSet T p ∩ D ∧ ∀ x ∈ coneSet T p ∩ D, ℓ x ≤ ℓ (w p))
    (hpt : ∀ p, (coneSet T p ∩ D).Nonempty → f (pt p) ≤ f 0 ∧ f (pt p) ≤ f (w p))
    (hx : ∀ k, f (x k) ≤ f (pt (sel k))) :
    ∃ z ∈ D, IsMinOn f D z ∧ Tendsto (fun k ↦ conicalBound f D ℓ T (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f x) atTop (𝓝 (f z)) := by
  have hDR : D ⊆ coneRegion D ℓ T [] := fun y hy ↦
    coneSet_inter_subset_coneRegion hT hD ⟨hDK hy, hy⟩
  exact h.exists_isMinOn_and_tendsto_of_isConsistentRun
    (isSubdivision_coneSet hT.isSubdivision hDK) (isLowerBound_conicalBound hT hD hf)
    (isConsistentRun_conical h hT hex hD hDK hf hc hw hpt hx)
    (fun _ _ hne ↦ conicalBound_le_cons hT hD hf hne) hD (hc.mono hDR).lowerSemicontinuousOn

/-- **Cluster points of incumbent points are global minimizers** for the conical algorithm
(compare [HT, Theorem VII.3][HT]): under the hypotheses of
`ConvexAnalysis.Conical.exists_isMinOn_and_tendsto_conical`, every cluster point of feasible points
`y k` with `f (y k) ≤ incumbent f x k` (for example the incumbent points) minimizes `f` on `D`. -/
theorem isMinOn_of_mapClusterPt_of_le_incumbent_conical
    (h : IsRun D f (coneSet T) (conicalBound f D ℓ T) P sel x) (hT : IsSectionTree ℓ T)
    (hex : IsExhaustive fun p ↦ convexHull ℝ (range (T p))) (hD : IsCompact D)
    (hDK : D ⊆ coneSet T []) (hf : ConcaveOn ℝ (coneRegion D ℓ T []) f)
    (hc : ContinuousOn f (coneRegion D ℓ T []))
    (hw : ∀ p, (coneSet T p ∩ D).Nonempty →
      w p ∈ coneSet T p ∩ D ∧ ∀ x ∈ coneSet T p ∩ D, ℓ x ≤ ℓ (w p))
    (hpt : ∀ p, (coneSet T p ∩ D).Nonempty → f (pt p) ≤ f 0 ∧ f (pt p) ≤ f (w p))
    (hx : ∀ k, f (x k) ≤ f (pt (sel k))) {y : ℕ → E} (hyD : ∀ k, y k ∈ D)
    (hy : ∀ k, f (y k) ≤ incumbent f x k) {z : E} (hz : MapClusterPt z atTop y) :
    z ∈ D ∧ IsMinOn f D z := by
  have hDR : D ⊆ coneRegion D ℓ T [] := fun y hy ↦
    coneSet_inter_subset_coneRegion hT hD ⟨hDK hy, hy⟩
  exact h.isMinOn_of_mapClusterPt_of_isConsistentRun
    (isSubdivision_coneSet hT.isSubdivision hDK) (isLowerBound_conicalBound hT hD hf)
    (isConsistentRun_conical h hT hex hD hDK hf hc hw hpt hx) hD.isClosed
    (hc.mono hDR).lowerSemicontinuousOn hyD hy hz

/-- **Finite termination with an `ε`-optimal point** for the conical algorithm (HT's "infinite only
if `ε = 0`" of [HT, Theorem VII.3][HT]): under the hypotheses of
`ConvexAnalysis.Conical.exists_isMinOn_and_tendsto_conical`, for every `ε > 0` the stopping test
`incumbent - bound ≤ ε` holds at some step `k`, and one of the points `x j`, `j ≤ k`, is
`ε`-optimal. -/
theorem exists_incumbent_sub_bound_le_conical
    (h : IsRun D f (coneSet T) (conicalBound f D ℓ T) P sel x) (hT : IsSectionTree ℓ T)
    (hex : IsExhaustive fun p ↦ convexHull ℝ (range (T p))) (hD : IsCompact D)
    (hDK : D ⊆ coneSet T []) (hf : ConcaveOn ℝ (coneRegion D ℓ T []) f)
    (hc : ContinuousOn f (coneRegion D ℓ T []))
    (hw : ∀ p, (coneSet T p ∩ D).Nonempty →
      w p ∈ coneSet T p ∩ D ∧ ∀ x ∈ coneSet T p ∩ D, ℓ x ≤ ℓ (w p))
    (hpt : ∀ p, (coneSet T p ∩ D).Nonempty → f (pt p) ≤ f 0 ∧ f (pt p) ≤ f (w p))
    (hx : ∀ k, f (x k) ≤ f (pt (sel k))) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, incumbent f x k - conicalBound f D ℓ T (sel k) ≤ ε ∧
      ∃ j ≤ k, ∀ y ∈ D, f (x j) ≤ f y + ε :=
  h.exists_incumbent_sub_bound_le_of_isConsistentRun
    (isSubdivision_coneSet hT.isSubdivision hDK) (isLowerBound_conicalBound hT hD hf)
    (isConsistentRun_conical h hT hex hD hDK hf hc hw hpt hx) hε

end Convergence

/-! ### The algorithm of Thoai and Tuy: conical bisection -/

section ThoaiTuy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {V : Fin (n + 1) → E} {ℓ : StrongDual ℝ E} {D : Set E} {f : E → ℝ}
  {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool} {x : ℕ → E}

/-- **Convergence of the conical algorithm with bisection** (the algorithm of Thoai and Tuy,
[HT, Theorem VII.3][HT] and [HT, Remark VII.2][HT] in branch and bound form): for the cones over
the bisection tree of a simplex `V` in the hyperplane `ℓ = 1`, `D` compact in the cone over `V`
with `0 ∈ D`, and `f` concave and continuous on the simplex of the root, the best-first run that
evaluates `f` at the better of `0` and the solution of the linear program has a minimizer `z` of
`f` on `D`, and the bounds increase and the incumbent values decrease to `f z`. -/
theorem exists_isMinOn_and_tendsto_thoaiTuy (hV : ∀ i, ℓ (V i) = 1) (hD : IsCompact D)
    (h0 : (0 : E) ∈ D) (hDK : D ⊆ coneSet (Simplicial.bisectionTree V) [])
    (hf : ConcaveOn ℝ (coneRegion D ℓ (Simplicial.bisectionTree V) []) f)
    (hc : ContinuousOn f (coneRegion D ℓ (Simplicial.bisectionTree V) [])) :
    let T := Simplicial.bisectionTree V
    let pt := conicalPoint f (coneMaxPoint D ℓ T)
    ∃ z ∈ D, IsMinOn f D z ∧
      Tendsto (fun k ↦ conicalBound f D ℓ T
        (bestFirstPrunedNode D f (coneSet T) (conicalBound f D ℓ T) pt k)) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f fun k ↦
        pt (bestFirstPrunedNode D f (coneSet T) (conicalBound f D ℓ T) pt k)) atTop (𝓝 (f z)) := by
  intro T pt
  have hT : IsSectionTree ℓ T := isSectionTree_bisectionTree hV
  have hw : ∀ p, (coneSet T p ∩ D).Nonempty → coneMaxPoint D ℓ T p ∈ coneSet T p ∩ D ∧
      ∀ x ∈ coneSet T p ∩ D, ℓ x ≤ ℓ (coneMaxPoint D ℓ T p) := fun p hp ↦
    coneMaxPoint_spec hT hD hp
  have hpt : ∀ p, pt p ∈ coneSet T p ∩ D := fun p ↦
    conicalPoint_mem h0 (hw p ⟨0, zero_mem_coneSet T p, h0⟩).1
  exact exists_isMinOn_and_tendsto_conical (isRun_conical hT hD h0 hDK hf hpt) hT
    (Simplicial.isExhaustive_bisectionSet V) hD hDK hf hc hw
    (fun p _ ↦ conicalPoint_le f _ p) fun _ ↦ le_rfl

end ThoaiTuy

end Conical

end ConvexAnalysis
