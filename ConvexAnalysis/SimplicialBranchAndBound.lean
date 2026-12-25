/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.BranchAndBound
public import ConvexAnalysis.ConcaveMinimization
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Simplicial bisection and simplicial branch and bound for concave minimization

The simplicial branch and bound method of Horst minimizes a concave function `f` over a compact set
`D` inside an initial simplex `M₀`. The partition sets are simplices, split by **bisection**: the
simplex is cut through the midpoint of a longest edge into two simplices. On a simplex `M`, the
convex envelope of `f` is the affine function that interpolates `f` at the vertices
(`ConvexAnalysis.convexEnvelope_convexHull_sum_smul`), and its minimum over `D ∩ M`, a linear
program when `D` is a polytope, is the lower bound. A cheaper bound is the least vertex value of
`f`. This file proves that bisection is exhaustive, with the rate of [HT, Proposition IV.2][HT],
and that both bounds are valid and consistent, so that the convergence theory of
`ConvexAnalysis.BranchAndBound` applies. The envelope bound and its convergence need only
continuity of `f`; concavity makes the bound computable.

## Main definitions

* `ConvexAnalysis.Simplicial.bisect V c`: the two halves (`c = false`, `c = true`) of the simplex
  with vertices `V : Fin (n + 1) → E`, cut through the midpoint of the longest edge
  `ConvexAnalysis.Simplicial.longestEdge V` ([HT, Section IV.3.1][HT], (11)).
* `ConvexAnalysis.Simplicial.bisectionTree V`, `ConvexAnalysis.Simplicial.bisectionSet V`: the
  vertices and the simplices of the tree of successive bisections of the simplex with vertices `V`.
* `ConvexAnalysis.Simplicial.vertexBound f V`: the least value of `f` at the vertices of a
  simplex of the tree ([HT, Section IV.4.2][HT], (15)).
* `ConvexAnalysis.Simplicial.envelopeBound D f V`: the infimum over the feasible part of a simplex
  of the convex envelope of `f` on the simplex ([HT, Section IV.4.5][HT], (40), and the method of
  [HT, Section VII.2][HT]).
* `ConvexAnalysis.Simplicial.minBound f V`: the infimum of `f` on a simplex, below both bounds.
* `ConvexAnalysis.Simplicial.edgeMax V i`: the length `δ(i, Z)` of the longest edge at the vertex
  `V i` ([HT, Section VII.1.11][HT]).
* `ConvexAnalysis.Simplicial.IsNestedSeq V i w`: the simplex `V (s + 1)` arises from `V s` by
  replacing the vertex `i s` by a point `w s` of the simplex `V s`; such sequences are studied in
  `ConvexAnalysis.SimplicialSubdivision`.

## Main statements

* `ConvexAnalysis.Simplicial.convexHull_subset_iUnion_update`: **radial subdivision**
  ([HT, Proposition IV.1][HT]): the simplices with one vertex `V i`, `c i > 0`, replaced by
  `∑ c j • V j` cover the simplex.
* `ConvexAnalysis.Simplicial.isSubdivision_bisectionSet`: the bisection tree subdivides the simplex.
* `ConvexAnalysis.Simplicial.IsNestedSeq.diam_le_of_card_le`: **[HT, Proposition VII.4][HT] with
  rate**: if every new vertex is within `ρ` times the diameter of all vertices, then after `n`
  steps that replace an endpoint of a longest edge the diameter has shrunk by the factor `ρ`.
* `ConvexAnalysis.Simplicial.diam_bisectionTree_append_le`: `n` bisections of an `n`-simplex shrink
  its diameter by the factor `√3 / 2` ([HT, Proposition IV.2 (i)][HT]), so the simplices at depth
  `k` have diameter at most `(√3 / 2) ^ (k / n)` times the diameter of the initial simplex
  (`ConvexAnalysis.Simplicial.diam_bisectionSet_le`).
* `ConvexAnalysis.Simplicial.isExhaustive_bisectionSet`: **simplicial bisection is exhaustive**
  ([HT, Proposition IV.2 (ii)][HT]).
* `ConvexAnalysis.Simplicial.AffineIndependent.bisectionTree`: the simplices of the tree of a
  nondegenerate simplex are nondegenerate.
* `ConvexAnalysis.Simplicial.isLowerBound_envelopeBound`,
  `ConvexAnalysis.Simplicial.envelopeBound_le_cons`: for `f` bounded below on the initial simplex,
  the envelope bound is a lower bound and does not decrease from a simplex to its halves;
  `ConvexAnalysis.Simplicial.isLowerBound_vertexBound`,
  `ConvexAnalysis.Simplicial.vertexBound_le_cons`,
  `ConvexAnalysis.Simplicial.vertexBound_le_envelopeBound`: for `f` concave, the same for the
  vertex bound, and the envelope bound is the better one.
* `ConvexAnalysis.Simplicial.isGLB_envelopeBound`: for concave `f`, the envelope bound is the value
  of a linear program in the barycentric coordinates.
* `ConvexAnalysis.Simplicial.isConsistent_vertexBound`,
  `ConvexAnalysis.Simplicial.isConsistent_envelopeBound`: for `f` continuous on the initial
  simplex, the bounds are consistent (compare [HT, Proposition IV.3][HT], the cases (38) and (40)).
* `ConvexAnalysis.Simplicial.exists_isMinOn_and_tendsto_envelopeBound`,
  `ConvexAnalysis.Simplicial.isMinOn_of_mapClusterPt_envelopeBound`: **convergence of simplicial
  branch and bound**: for `f` continuous on the initial simplex, on every run with the envelope
  bound `f` has a minimizer `z` on `D`, the least bounds and the incumbent values tend to `f z`,
  and every cluster point of the evaluated points minimizes `f` on `D`; the same for the vertex
  bound of a concave `f` (`ConvexAnalysis.Simplicial.exists_isMinOn_and_tendsto_vertexBound`) and
  every bound between the infimum on the simplex and `f`
  (`ConvexAnalysis.Simplicial.exists_isMinOn_and_tendsto_of_minBound_le`).
  `ConvexAnalysis.Simplicial.isRun_envelopeBound` gives the best-first run of the method.

## Implementation notes

* A simplex is given by its vertex family `V : Fin (n + 1) → E` in a real inner product space,
  and the simplex is `convexHull ℝ (range V)`. The vertices need not be affinely independent: the
  tree, its subdivision property and the diameter bound hold for any `n + 1` points. Affine
  independence is needed only for the affine form of the envelope, which the bounds here do not
  use; it is inherited along the tree. [HT] works with `n`-simplices in `ℝⁿ`; here `n` is the
  number of vertices minus one, and the rate of [HT, Proposition IV.2][HT] holds in this form in
  any inner product space. The tree and the bounds need only a real normed space; the inner
  product enters through the rate (the theorem of Apollonius) and the convergence theorems.
* The names `ConvexAnalysis.Simplicial.bisectionTree`, `ConvexAnalysis.Simplicial.bisectionSet`,
  `ConvexAnalysis.Simplicial.isSubdivision_bisectionSet` and
  `ConvexAnalysis.Simplicial.isExhaustive_bisectionSet` parallel those for boxes in
  `ConvexAnalysis.Box` and `ConvexAnalysis.BranchAndBound`; the namespace distinguishes them.
* Following `ConvexAnalysis.Box.bisectionTree`, a node is a list of choices `c : Bool`, the last
  choice first; `false` replaces the first vertex of the longest edge by the midpoint, `true` the
  second. The longest edge is chosen by `Finset.exists_max_image`; the bound does not depend on
  how ties are broken.
* The proof of the rate is the argument of [HT, Proposition IV.2][HT]: a vertex created by a
  bisection is the midpoint of an edge of length `δ`, the diameter at that step, and by the
  theorem of Apollonius it has distance at most `√3 / 2 · δ` from every point of the later
  simplices. Within `n` bisections, either a bisected longest edge already has a new endpoint, and
  then the diameter has shrunk, or each bisection has replaced an old vertex, and after `n` of
  them at most one vertex is old, so a longest edge has a new endpoint. The argument is
  `ConvexAnalysis.Simplicial.IsNestedSeq.diam_le_of_card_le` for any nested sequence and any
  `ρ`, in a real normed space; the rate of bisection is its case `ρ = √3 / 2`.
* The bounds. [HT, Section VII.2][HT] (the algorithm of Horst 1976) bounds a simplex `M` by the
  minimum of the affine envelope `φ_M` over `D ∩ M`; `envelopeBound` is this infimum, defined for
  any compact `D ⊆ M₀`, convex or not. The evaluated point at a node may be any feasible point of
  its simplex (for example the solution of the linear program); the theory of
  `ConvexAnalysis.BranchAndBound` evaluates `f` at one feasible point of every selected node.
  Consistency needs `f` continuous on `M₀`. For the vertex bound (38), [HT] assumes `f` concave on
  an open set containing `M₀`, which gives continuity in finite dimension; for the envelope bound
  (40), [HT] assumes `f` continuous on `M₀` and no concavity, as here
  (`ConvexAnalysis.Simplicial.isConsistent_envelopeBound` goes through the infimum bound
  `ConvexAnalysis.Simplicial.minBound` and `ConvexAnalysis.BranchAndBound.IsConsistent.of_le`).
* Mathlib has no branch and bound and no simplicial subdivision (no pull request found for
  "simplicial subdivision", "longest edge bisection", "branch and bound" on 2026-12-03).

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996.
  Section IV.3.1 (Definition IV.9, Proposition IV.2), Sections IV.4.2, IV.4.5 (Proposition IV.3),
  Section VII.2.
* [R. Horst, *An algorithm for nonconvex programming problems*][Horst1976], Math. Programming 10
  (1976), 312–321.

## Tags

simplicial branch and bound, bisection, longest edge bisection, exhaustive subdivision, concave
minimization, convex envelope, global optimization
-/

@[expose] public section

open Set Function Filter Topology Metric

namespace ConvexAnalysis

namespace Simplicial

open BranchAndBound

/-! ### Radial subdivision -/

section Radial

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Radial subdivision** ([HT, Proposition IV.1][HT]): if `w = ∑ j, c j • V j` is a convex
combination of the points `V j`, then the simplices obtained by replacing one vertex `V i` with
`c i > 0` by `w` cover the simplex with vertices `V`. -/
theorem convexHull_subset_iUnion_update {V : ι → E} {c : ι → ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∑ i, c i = 1) :
    convexHull ℝ (range V) ⊆
      ⋃ (i) (_ : 0 < c i), convexHull ℝ (range (update V i (∑ j, c j • V j))) := by
  intro x hx
  obtain ⟨a, ha0, ha1, rfl⟩ := mem_convexHull_range_iff_exists_sum_smul.1 hx
  have hne : (Finset.univ.filter fun i ↦ 0 < c i).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have : ∑ i, c i = 0 := Finset.sum_eq_zero fun i _ ↦
      le_antisymm (not_lt.1 (h (Finset.mem_univ i))) (hc0 i)
    linarith
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ (fun i ↦ a i / c i) hne
  have hci : 0 < c i := (Finset.mem_filter.1 hi).2
  set t := a i / c i with ht
  have hti : t * c i = a i := div_mul_cancel₀ _ hci.ne'
  refine mem_iUnion₂.2 ⟨i, hci, ?_⟩
  set b : ι → ℝ := fun j ↦ a j - t * c j + if j = i then t else 0 with hb
  have hupd : update V i (∑ j, c j • V j) =
      fun j ↦ V j + if j = i then (∑ k, c k • V k) - V i else 0 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  refine mem_convexHull_range_iff_exists_sum_smul.2 ⟨b, fun j ↦ ?_, ?_, ?_⟩
  · simp only [hb]
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte]
      rw [hti, sub_self, zero_add]
      exact div_nonneg (ha0 _) hci.le
    · simp only [hj, ↓reduceIte, add_zero]
      rcases (hc0 j).lt_or_eq with hcj | hcj
      · have h1 : t ≤ a j / c j := hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcj⟩)
        have := (le_div_iff₀ hcj).1 h1
        linarith
      · rw [← hcj, mul_zero, sub_zero]
        exact ha0 j
  · simp only [hb, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc1,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ha1]
    ring
  · rw [hupd]
    simp only [smul_add, Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hb, add_smul, sub_smul, Finset.sum_sub_distrib, mul_smul,
      ← Finset.smul_sum, ite_smul, zero_smul]
    have hti' : t • c i • (∑ k, c k • V k - V i) = a i • (∑ k, c k • V k - V i) := by
      rw [smul_smul, hti]
    rw [hti']
    module

omit [Fintype ι] in
/-- A simplex obtained by replacing a vertex by a point of the simplex lies in the simplex. -/
theorem convexHull_update_subset {U : ι → E} {v : E} (hv : v ∈ convexHull ℝ (range U)) (p : ι) :
    convexHull ℝ (range (update U p v)) ⊆ convexHull ℝ (range U) := by
  refine convexHull_min (range_subset_iff.2 fun j ↦ ?_) (convex_convexHull ℝ _)
  rcases eq_or_ne j p with rfl | hj
  · rw [update_self]; exact hv
  · rw [update_of_ne hj]; exact subset_convexHull ℝ _ (mem_range_self j)

/-- The two simplices of a bisection at a point `v` of the edge `[U p, U q]` cover the simplex
(the first assertion of [HT, Proposition VII.11][HT]; a radial subdivision). -/
theorem convexHull_eq_union_update {U : ι → E} {p q : ι} (hpq : p ≠ q) {v : E}
    (hv : v ∈ segment ℝ (U p) (U q)) :
    convexHull ℝ (range U) =
      convexHull ℝ (range (update U p v)) ∪ convexHull ℝ (range (update U q v)) := by
  have hvU : v ∈ convexHull ℝ (range U) :=
    segment_subset_convexHull (mem_range_self p) (mem_range_self q) hv
  refine Subset.antisymm ?_ (union_subset (convexHull_update_subset hvU p)
    (convexHull_update_subset hvU q))
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
  set c : ι → ℝ := fun j ↦ (if j = p then a else 0) + if j = q then b else 0 with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ by
    simp only [hc]
    split_ifs <;> linarith
  have hc1 : ∑ j, c j = 1 := by
    simp [hc, Finset.sum_add_distrib, hab]
  have hcv : ∑ j, c j • U j = a • U p + b • U q := by
    simp [hc, add_smul, Finset.sum_add_distrib, ite_smul]
  intro x hx
  have := convexHull_subset_iUnion_update hc0 hc1 hx
  rw [hcv] at this
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 this
  by_cases hjp : j = p
  · subst hjp; exact Or.inl hxj
  by_cases hjq : j = q
  · subst hjq; exact Or.inr hxj
  simp [hc, hjp, hjq] at hj

end Radial

/-! ### Bisection of simplices -/

section Bisection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- A **longest edge** of the simplex with vertices `V`, as a pair of vertex indices. -/
noncomputable def longestEdge (V : Fin (n + 1) → E) : Fin (n + 1) × Fin (n + 1) :=
  (Finset.univ.exists_max_image (fun e : Fin (n + 1) × Fin (n + 1) ↦ dist (V e.1) (V e.2))
    Finset.univ_nonempty).choose

omit [NormedSpace ℝ E] in
/-- No edge is longer than the longest edge. -/
theorem dist_le_dist_longestEdge (V : Fin (n + 1) → E) (i j : Fin (n + 1)) :
    dist (V i) (V j) ≤ dist (V (longestEdge V).1) (V (longestEdge V).2) :=
  (Finset.univ.exists_max_image (fun e : Fin (n + 1) × Fin (n + 1) ↦ dist (V e.1) (V e.2))
    Finset.univ_nonempty).choose_spec.2 (i, j) (Finset.mem_univ _)

omit [NormedSpace ℝ E] in
/-- The diameter of the vertex set is the length of a longest edge. -/
theorem diam_range_eq_dist_longestEdge (V : Fin (n + 1) → E) :
    diam (range V) = dist (V (longestEdge V).1) (V (longestEdge V).2) :=
  le_antisymm (diam_le_of_forall_dist_le dist_nonneg (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact dist_le_dist_longestEdge V i j))
    (dist_le_diam_of_mem (finite_range V).isBounded (mem_range_self _) (mem_range_self _))

/-- **Bisection** of the simplex with vertices `V` [HT, Section IV.3.1][HT]: the vertices of the
half `c`, in which the first (`c = false`) or the second (`c = true`) vertex of the longest edge
is replaced by the midpoint of the edge. -/
noncomputable def bisect (V : Fin (n + 1) → E) (c : Bool) : Fin (n + 1) → E :=
  update V (if c then (longestEdge V).2 else (longestEdge V).1)
    (midpoint ℝ (V (longestEdge V).1) (V (longestEdge V).2))

/-- The vertices of the simplices of the **bisection tree** of the simplex with vertices `V`. The
node `c :: p` is the half `c` of the node `p`. -/
noncomputable def bisectionTree (V : Fin (n + 1) → E) : List Bool → Fin (n + 1) → E
  | [] => V
  | c :: p => bisect (bisectionTree V p) c

/-- The simplices of the bisection tree of the simplex with vertices `V`. -/
noncomputable def bisectionSet (V : Fin (n + 1) → E) (p : List Bool) : Set E :=
  convexHull ℝ (range (bisectionTree V p))

/-- The root of the bisection tree is the initial simplex. -/
@[simp] theorem bisectionTree_nil (V : Fin (n + 1) → E) : bisectionTree V [] = V := rfl

/-- The node `c :: p` is the half `c` of the node `p`. -/
@[simp] theorem bisectionTree_cons (V : Fin (n + 1) → E) (c : Bool) (p : List Bool) :
    bisectionTree V (c :: p) = bisect (bisectionTree V p) c := rfl

/-- The root simplex of the bisection tree is the initial simplex. -/
@[simp] theorem bisectionSet_nil (V : Fin (n + 1) → E) :
    bisectionSet V [] = convexHull ℝ (range V) := rfl

/-- The midpoint of the longest edge lies in the simplex. -/
theorem midpoint_longestEdge_mem_convexHull (V : Fin (n + 1) → E) :
    midpoint ℝ (V (longestEdge V).1) (V (longestEdge V).2) ∈ convexHull ℝ (range V) :=
  segment_subset_convexHull (mem_range_self _) (mem_range_self _) (midpoint_mem_segment _ _)

/-- A half lies in the simplex. -/
theorem convexHull_bisect_subset (V : Fin (n + 1) → E) (c : Bool) :
    convexHull ℝ (range (bisect V c)) ⊆ convexHull ℝ (range V) :=
  convexHull_update_subset (midpoint_longestEdge_mem_convexHull V) _

/-- The vertices of a half lie in the simplex. -/
theorem bisect_mem_convexHull (V : Fin (n + 1) → E) (c : Bool) (k : Fin (n + 1)) :
    bisect V c k ∈ convexHull ℝ (range V) :=
  convexHull_bisect_subset V c (subset_convexHull ℝ _ (mem_range_self k))

/-- The two halves cover the simplex. -/
theorem convexHull_subset_iUnion_bisect (V : Fin (n + 1) → E) :
    convexHull ℝ (range V) ⊆ ⋃ c, convexHull ℝ (range (bisect V c)) := by
  set i := (longestEdge V).1 with hi
  set j := (longestEdge V).2 with hj
  by_cases hij : i = j
  · have : bisect V false = V := by
      simp only [bisect, Bool.false_eq_true, ↓reduceIte, ← hi, ← hj, ← hij, midpoint_self,
        update_eq_self]
    exact fun x hx ↦ mem_iUnion.2 ⟨false, by rw [this]; exact hx⟩
  rw [convexHull_eq_union_update hij (midpoint_mem_segment (V i) (V j))]
  rintro x (hx | hx)
  · exact mem_iUnion.2 ⟨false, by simpa [bisect, ← hi, ← hj] using hx⟩
  · exact mem_iUnion.2 ⟨true, by simpa [bisect, ← hi, ← hj] using hx⟩

/-- Replacing a point `V r` of an affinely independent family by the midpoint of `V r` and another
point `V s` keeps the family affinely independent. -/
theorem AffineIndependent.update_midpoint {V : Fin (n + 1) → E} (hV : AffineIndependent ℝ V)
    {r s : Fin (n + 1)} (hrs : r ≠ s) :
    AffineIndependent ℝ (update V r (midpoint ℝ (V r) (V s))) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ s] at hV ⊢
  let w : {x // x ≠ s} → ℝˣ := fun i ↦ if (i : Fin (n + 1)) = r then Units.mk0 2⁻¹ (by norm_num)
    else 1
  convert hV.units_smul w using 1
  funext i
  simp only [Pi.smul_apply', update_of_ne hrs.symm, w]
  split_ifs with hi
  · rw [hi, update_self, midpoint_vsub_right, Units.smul_def, Units.val_mk0, invOf_eq_inv]
  · rw [update_of_ne hi, one_smul]

/-- The halves of a simplex with affinely independent vertices have affinely independent
vertices ([HT, Proposition IV.1][HT], for bisection). -/
theorem AffineIndependent.bisect {V : Fin (n + 1) → E} (hV : AffineIndependent ℝ V) (c : Bool) :
    AffineIndependent ℝ (bisect V c) := by
  unfold Simplicial.bisect
  set i := (longestEdge V).1
  set j := (longestEdge V).2
  by_cases hij : i = j
  · rw [← hij, midpoint_self]
    cases c <;> simpa using hV
  cases c
  · exact AffineIndependent.update_midpoint hV hij
  · simpa [midpoint_comm] using AffineIndependent.update_midpoint hV (Ne.symm hij)

/-- All simplices of the bisection tree of a simplex with affinely independent vertices have
affinely independent vertices, so their convex envelopes are affine interpolations
(`ConvexAnalysis.convexEnvelope_convexHull_sum_smul`). -/
theorem AffineIndependent.bisectionTree {V : Fin (n + 1) → E} (hV : AffineIndependent ℝ V)
    (p : List Bool) : AffineIndependent ℝ (bisectionTree V p) := by
  induction p with
  | nil => exact hV
  | cons c p ih => exact AffineIndependent.bisect ih c

/-- The bisection tree is a subdivision tree of every set `D` in the initial simplex. -/
theorem isSubdivision_bisectionSet {V : Fin (n + 1) → E} {D : Set E}
    (hD : D ⊆ convexHull ℝ (range V)) : IsSubdivision D (bisectionSet V) where
  subset_root := hD
  subset_parent _ c := convexHull_bisect_subset _ c
  inter_subset_iUnion _ := inter_subset_left.trans (convexHull_subset_iUnion_bisect _)

/-- The vertices of a descendant are the vertices of a node of the tree of the node. -/
theorem bisectionTree_append (V : Fin (n + 1) → E) (t p : List Bool) :
    bisectionTree V (t ++ p) = bisectionTree (bisectionTree V p) t := by
  induction t with
  | nil => rfl
  | cons c t ih => simp only [List.cons_append, bisectionTree, ih]

/-- The simplex of a descendant lies in the simplex of the node. -/
theorem bisectionSet_append_subset (V : Fin (n + 1) → E) (t p : List Bool) :
    bisectionSet V (t ++ p) ⊆ bisectionSet V p :=
  (isSubdivision_bisectionSet (subset_refl _)).subset_append t p

/-- Every simplex of the tree lies in the initial simplex. -/
theorem bisectionSet_subset (V : Fin (n + 1) → E) (p : List Bool) :
    bisectionSet V p ⊆ convexHull ℝ (range V) := by
  simpa using bisectionSet_append_subset V p []

/-- The diameter of a simplex is the diameter of its vertex set. -/
theorem diam_bisectionSet (V : Fin (n + 1) → E) (p : List Bool) :
    diam (bisectionSet V p) = diam (range (bisectionTree V p)) :=
  convexHull_diam _

/-- The simplices of the tree are compact. -/
theorem isCompact_bisectionSet (V : Fin (n + 1) → E) (p : List Bool) :
    IsCompact (bisectionSet V p) :=
  (finite_range _).isCompact_convexHull ℝ

/-- The diameter does not increase along the tree. -/
theorem diam_bisectionTree_append_le_diam (V : Fin (n + 1) → E) (t p : List Bool) :
    diam (range (bisectionTree V (t ++ p))) ≤ diam (range (bisectionTree V p)) := by
  rw [← diam_bisectionSet, ← diam_bisectionSet]
  exact diam_mono (bisectionSet_append_subset V t p) (isCompact_bisectionSet V p).isBounded

end Bisection

/-! ### Edges at a vertex -/

section EdgeMax

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

/-- `edgeMax V i`: the length of the longest edge at the vertex `V i` of the simplex with vertices
`V`, the number `δ(i, Z)` of [HT, Section VII.1.11][HT]. -/
noncomputable def edgeMax (V : Fin (n + 1) → E) (i : Fin (n + 1)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ dist (V i) (V j)

/-- Every edge at a vertex is at most the longest edge at that vertex. -/
theorem dist_le_edgeMax (V : Fin (n + 1) → E) (i j : Fin (n + 1)) :
    dist (V i) (V j) ≤ edgeMax V i :=
  Finset.le_sup' (fun j ↦ dist (V i) (V j)) (Finset.mem_univ j)

/-- The longest edge at a vertex is attained. -/
theorem exists_dist_eq_edgeMax (V : Fin (n + 1) → E) (i : Fin (n + 1)) :
    ∃ j, dist (V i) (V j) = edgeMax V i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun j ↦ dist (V i) (V j)
  exact ⟨j, hj.symm⟩

/-- The longest edge at a vertex is at most `c` if and only if all edges at it are. -/
theorem edgeMax_le_iff {V : Fin (n + 1) → E} {i : Fin (n + 1)} {c : ℝ} :
    edgeMax V i ≤ c ↔ ∀ j, dist (V i) (V j) ≤ c := by
  simp [edgeMax, Finset.sup'_le_iff]

/-- The longest edge at a vertex has nonnegative length. -/
theorem edgeMax_nonneg (V : Fin (n + 1) → E) (i : Fin (n + 1)) : 0 ≤ edgeMax V i :=
  dist_nonneg.trans (dist_le_edgeMax V i i)

/-- The longest edge at a vertex is at most the diameter. -/
theorem edgeMax_le_diam (V : Fin (n + 1) → E) (i : Fin (n + 1)) : edgeMax V i ≤ diam (range V) :=
  edgeMax_le_iff.2 fun j ↦ dist_le_diam_of_mem (finite_range V).isBounded (mem_range_self i)
    (mem_range_self j)

/-- Some vertex is an endpoint of a longest edge: the diameter is the largest `edgeMax`. -/
theorem exists_edgeMax_eq_diam (V : Fin (n + 1) → E) : ∃ i, edgeMax V i = diam (range V) :=
  ⟨(longestEdge V).1, le_antisymm (edgeMax_le_diam V _)
    ((diam_range_eq_dist_longestEdge V).trans_le (dist_le_edgeMax V _ _))⟩

/-- The diameter is at most `c` if all edges at all vertices are. -/
theorem diam_le_of_forall_edgeMax_le {V : Fin (n + 1) → E} {c : ℝ}
    (h : ∀ i, edgeMax V i ≤ c) : diam (range V) ≤ c := by
  obtain ⟨i, hi⟩ := exists_edgeMax_eq_diam V
  exact hi ▸ h i

end EdgeMax

/-! ### Nested sequences of simplices -/

section Nested

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Two points of a simplex are at most its diameter apart. -/
theorem dist_le_diam_of_mem_convexHull {U : Fin (n + 1) → E} {x y : E}
    (hx : x ∈ convexHull ℝ (range U)) (hy : y ∈ convexHull ℝ (range U)) :
    dist x y ≤ diam (range U) := by
  rw [← convexHull_diam]
  exact dist_le_diam_of_mem ((finite_range U).isCompact_convexHull ℝ).isBounded hx hy

/-- A point within `c` of every vertex of a simplex is within `c` of every point of the simplex. -/
theorem dist_le_of_forall_dist_le {U : Fin (n + 1) → E} {x : E} {c : ℝ}
    (h : ∀ k, dist x (U k) ≤ c) {y : E} (hy : y ∈ convexHull ℝ (range U)) : dist x y ≤ c := by
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := convexHull_exists_dist_ge hy x
  rw [dist_comm]
  exact hk.trans (by rw [dist_comm]; exact h k)

/-- `IsNestedSeq V i w`: the simplices with vertices `V s` form a **nested sequence** in which the
simplex `V (s + 1)` arises from `V s` by replacing the vertex of index `i s` with a point `w s` of
the simplex `V s` ([HT, Proposition VII.4][HT]; the branch of a radial subdivision process followed
by one nested sequence, [HT, Section VII.1.11][HT]). The new vertex keeps the index of the vertex it
replaces. -/
structure IsNestedSeq (V : ℕ → Fin (n + 1) → E) (i : ℕ → Fin (n + 1)) (w : ℕ → E) : Prop where
  /-- The next simplex replaces the vertex `i s` by `w s`. -/
  succ : ∀ s, V (s + 1) = update (V s) (i s) (w s)
  /-- The new vertex lies in the current simplex. -/
  mem : ∀ s, w s ∈ convexHull ℝ (range (V s))

variable {V : ℕ → Fin (n + 1) → E} {i : ℕ → Fin (n + 1)} {w : ℕ → E} {ρ : ℝ}

namespace IsNestedSeq

/-- The simplices of a nested sequence are nested. -/
theorem convexHull_succ_subset (h : IsNestedSeq V i w) (s : ℕ) :
    convexHull ℝ (range (V (s + 1))) ⊆ convexHull ℝ (range (V s)) := by
  rw [h.succ s]
  exact convexHull_update_subset (h.mem s) _

/-- The simplices of a nested sequence are nested. -/
theorem convexHull_subset (h : IsNestedSeq V i w) {s t : ℕ} (hst : s ≤ t) :
    convexHull ℝ (range (V t)) ⊆ convexHull ℝ (range (V s)) := by
  induction t, hst using Nat.le_induction with
  | base => exact subset_rfl
  | succ t _ ih => exact (h.convexHull_succ_subset t).trans ih

/-- The vertices of a later simplex lie in the earlier simplices. -/
theorem mem_convexHull (h : IsNestedSeq V i w) {s t : ℕ} (hst : s ≤ t) (k : Fin (n + 1)) :
    V t k ∈ convexHull ℝ (range (V s)) :=
  h.convexHull_subset hst (subset_convexHull ℝ _ (mem_range_self k))

/-- The diameters of a nested sequence of simplices do not increase. -/
theorem antitone_diam (h : IsNestedSeq V i w) : Antitone fun s ↦ diam (range (V s)) := by
  intro s t hst
  show diam (range (V t)) ≤ diam (range (V s))
  rw [← convexHull_diam (range (V t)), ← convexHull_diam (range (V s))]
  exact diam_mono (h.convexHull_subset hst) ((finite_range _).isCompact_convexHull ℝ).isBounded

/-- **The colouring argument** of [HT, Proposition VII.4][HT]: under HT's condition (4) at every
step, every vertex created at a step `u ∈ [t, s)` (a "white" vertex) is within `ρ` times the
diameter of `V t` from every point of the simplex `V s`. -/
private theorem dist_le_of_mem_image (h : IsNestedSeq V i w) (hρ : 0 ≤ ρ) {t t' : ℕ}
    (h4 : ∀ s, t ≤ s → s < t' → ∀ k, dist (w s) (V s k) ≤ ρ * diam (range (V s))) :
    ∀ s, t ≤ s → s ≤ t' → ∀ k ∈ (Finset.Ico t s).image i, ∀ y ∈ convexHull ℝ (range (V s)),
      dist (V s k) y ≤ ρ * diam (range (V t)) := by
  intro s hts
  induction s, hts using Nat.le_induction with
  | base => simp
  | succ s hts ih =>
    intro hst' k hk y hy
    have hy' := h.convexHull_succ_subset s hy
    rw [h.succ s]
    rw [Finset.mem_image] at hk
    obtain ⟨u, hu, rfl⟩ := hk
    rcases eq_or_ne (i u) (i s) with heq | hne
    · rw [heq, update_self]
      exact (dist_le_of_forall_dist_le (h4 s hts (by omega)) hy').trans
        (mul_le_mul_of_nonneg_left (h.antitone_diam hts) hρ)
    · rw [update_of_ne hne]
      have hu' : u ∈ Finset.Ico t s := by
        rw [Finset.mem_Ico] at hu ⊢
        refine ⟨hu.1, lt_of_le_of_ne (Nat.lt_succ_iff.1 hu.2) ?_⟩
        rintro rfl
        exact hne rfl
      exact ih (by omega) _ (Finset.mem_image_of_mem i hu') y hy'

/-- **Diameter bound for nested sequences with bisection steps** ([HT, Proposition VII.4][HT] with
a rate): if every step in `[t, t')` satisfies HT's condition (4), `dist (w s) (V s k) ≤ ρ * δ s`
for all `k`, where `δ s` is the diameter of `V s`, and if in `[t, t')` there are at least `n` steps
at which the replaced vertex `V s (i s)` is an endpoint of a longest edge (for example bisections,
or any point of a longest edge as in [HT, Remarks VII.1 (i)][HT]), then `δ t' ≤ ρ * δ t`. The
simplices have `n + 1` vertices; any real normed space. -/
theorem diam_le_of_card_le (h : IsNestedSeq V i w) (hρ : 0 ≤ ρ) {t t' : ℕ}
    (h4 : ∀ s, t ≤ s → s < t' → ∀ k, dist (w s) (V s k) ≤ ρ * diam (range (V s))) {B : Finset ℕ}
    (hB : ∀ s ∈ B, t ≤ s ∧ s < t') (hcard : n ≤ B.card)
    (hlong : ∀ s ∈ B, diam (range (V s)) ≤ edgeMax (V s) (i s)) :
    diam (range (V t')) ≤ ρ * diam (range (V t)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    rw [diam_subsingleton (subsingleton_range _)]
    exact mul_nonneg hρ diam_nonneg
  have htt' : t ≤ t' := by
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (lt_of_lt_of_le hn hcard)
    exact (hB s hs).1.trans (hB s hs).2.le
  by_cases hsmall : ∃ s ∈ B, diam (range (V s)) ≤ ρ * diam (range (V t))
  · obtain ⟨s, hs, hle⟩ := hsmall
    exact (h.antitone_diam (hB s hs).2.le).trans hle
  push Not at hsmall
  have hwhite := dist_le_of_mem_image h hρ h4
  -- at a step of `B`, the replaced vertex is black
  have hblack : ∀ s ∈ B, i s ∉ (Finset.Ico t s).image i := by
    intro s hs hmem
    have h1 : edgeMax (V s) (i s) ≤ ρ * diam (range (V t)) :=
      edgeMax_le_iff.2 fun j ↦ hwhite s (hB s hs).1 (hB s hs).2.le _ hmem _
        (subset_convexHull ℝ _ (mem_range_self j))
    exact absurd ((hlong s hs).trans h1) (not_le.2 (hsmall s hs))
  have hinj : Set.InjOn i B := by
    intro s hs s' hs' hss'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hblack s' hs' (Finset.mem_image.2 ⟨s, Finset.mem_Ico.2 ⟨(hB s hs).1, hlt⟩, hss'⟩)
    · exact hblack s hs (Finset.mem_image.2 ⟨s', Finset.mem_Ico.2 ⟨(hB s' hs').1, hlt⟩,
        hss'.symm⟩)
  set W := (Finset.Ico t t').image i
  have hWcard : n ≤ W.card := by
    refine hcard.trans ((Finset.card_image_of_injOn hinj).symm.le.trans
      (Finset.card_le_card ?_))
    intro k hk
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_image_of_mem i (Finset.mem_Ico.2 (hB s hs))
  set U := V t'
  set a := (longestEdge U).1
  set b := (longestEdge U).2
  rw [diam_range_eq_dist_longestEdge U]
  change dist (U a) (U b) ≤ _
  by_cases hab : a = b
  · rw [hab, dist_self]
    exact mul_nonneg hρ diam_nonneg
  have hmem : a ∈ W ∨ b ∈ W := by
    by_contra! hnot
    have hsub : W ⊆ (Finset.univ.erase a).erase b := fun k hk ↦
      Finset.mem_erase.2 ⟨fun h ↦ hnot.2 (h ▸ hk), Finset.mem_erase.2
        ⟨fun h ↦ hnot.1 (h ▸ hk), Finset.mem_univ k⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at hc
    have hn : n = 0 := by omega
    subst hn
    exact hab (Fin.ext (by omega))
  rcases hmem with haW | hbW
  · exact hwhite t' htt' le_rfl a haW _ (subset_convexHull ℝ _ (mem_range_self b))
  · rw [dist_comm]
    exact hwhite t' htt' le_rfl b hbW _ (subset_convexHull ℝ _ (mem_range_self a))
end IsNestedSeq

end Nested

/-! ### Bisection is exhaustive -/

section Exhaustive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- **The midpoint of a longest edge** ([HT, Lemma VII.1][HT]): the midpoint of a segment `[a, b]`
of length `δ` has distance at most `√3 / 2 · δ` from every point `y` within distance `δ` of `a`
and `b` (the theorem of Apollonius). Applied to the vertices of a simplex of diameter `δ` and a
longest edge, it bounds the eccentricity of bisection
(`ConvexAnalysis.Simplicial.dist_midpoint_longestEdge_le`). -/
theorem dist_midpoint_le_sqrt_three_div_two_mul {a b y : E} {δ : ℝ} (ha : dist a y ≤ δ)
    (hb : dist b y ≤ δ) (hab : dist a b = δ) : dist (midpoint ℝ a b) y ≤ √3 / 2 * δ := by
  have hap := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    y a b
  rw [dist_comm y a, dist_comm y b, dist_comm y, hab] at hap
  have hδ : 0 ≤ δ := hab ▸ dist_nonneg
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : dist (midpoint ℝ a b) y ^ 2 ≤ (√3 / 2 * δ) ^ 2 := by
    have h1 : dist a y ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ dist_nonneg ha 2
    have h2 : dist b y ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ dist_nonneg hb 2
    rw [mul_pow, div_pow, h3]
    nlinarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hsq

/-- **The midpoint of a longest edge** of a simplex ([HT, Lemma VII.1][HT]): if `[V a, V b]` is a
longest edge of the simplex with vertices `V`, its midpoint has distance at most `√3 / 2` times the
diameter from every point `y` of the simplex. -/
theorem dist_midpoint_longestEdge_le {V : Fin (n + 1) → E} {a b : Fin (n + 1)}
    (hab : dist (V a) (V b) = diam (range V)) {y : E} (hy : y ∈ convexHull ℝ (range V)) :
    dist (midpoint ℝ (V a) (V b)) y ≤ √3 / 2 * diam (range V) := by
  have hd : ∀ k, dist (V k) y ≤ diam (range V) := fun k ↦
    dist_le_diam_of_mem_convexHull (subset_convexHull ℝ _ (mem_range_self k)) hy
  exact dist_midpoint_le_sqrt_three_div_two_mul (hd a) (hd b) hab

/-- **Diameter bound for simplicial bisection** ([HT, Proposition IV.2 (i)][HT]): `n` successive
bisections of a simplex with `n + 1` vertices shrink its diameter at least by the factor
`√3 / 2`. The bisections form a nested sequence in which every step replaces an endpoint of a
longest edge by a point within `√3 / 2` times the diameter of all vertices, so this is the case
`ρ = √3 / 2` of `ConvexAnalysis.Simplicial.IsNestedSeq.diam_le_of_card_le`. -/
theorem diam_bisectionTree_le_of_length (V : Fin (n + 1) → E) {t : List Bool}
    (ht : t.length = n) : diam (range (bisectionTree V t)) ≤ √3 / 2 * diam (range V) := by
  set L := t.length
  set seq : ℕ → Fin (n + 1) → E := fun s ↦ bisectionTree V (t.drop (L - s)) with hseq
  set c : ℕ → Bool := fun s ↦ t.getD (L - (s + 1)) false
  set a : ℕ → Fin (n + 1) := fun s ↦
    if s < L then (if c s then (longestEdge (seq s)).2 else (longestEdge (seq s)).1) else 0
  set w : ℕ → E := fun s ↦ if s < L then
    midpoint ℝ (seq s (longestEdge (seq s)).1) (seq s (longestEdge (seq s)).2) else seq s 0
  have hdrop : ∀ s < L, t.drop (L - (s + 1)) = c s :: t.drop (L - s) := by
    intro s hs
    have hk : L - (s + 1) < t.length := by omega
    rw [List.drop_eq_getElem_cons hk, show L - (s + 1) + 1 = L - s by omega]
    simp [c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hnest : IsNestedSeq seq a w := by
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · by_cases hs : s < L
      · simp only [seq, hdrop s hs, bisectionTree_cons, bisect, a, w, hs, ↓reduceIte]
      · simp only [seq, a, w, hs, ↓reduceIte, update_eq_self,
          show L - (s + 1) = L - s by omega]
    · by_cases hs : s < L
      · simpa only [w, hs, ↓reduceIte] using midpoint_longestEdge_mem_convexHull (seq s)
      · simpa only [w, hs, ↓reduceIte] using subset_convexHull ℝ _ (mem_range_self 0)
  have key := hnest.diam_le_of_card_le (ρ := √3 / 2) (t := 0) (t' := L) (B := Finset.range L)
    (by positivity) (fun s _ hs k ↦ by
      simpa only [w, hs, ↓reduceIte] using dist_midpoint_longestEdge_le
        (diam_range_eq_dist_longestEdge (seq s)).symm (subset_convexHull ℝ _ (mem_range_self k)))
    (fun s hs ↦ ⟨Nat.zero_le s, Finset.mem_range.1 hs⟩) (by simp [ht]) (fun s hs ↦ by
      have hs' := Finset.mem_range.1 hs
      rw [diam_range_eq_dist_longestEdge]
      simp only [a, hs', ↓reduceIte]
      split_ifs
      · rw [dist_comm]; exact dist_le_edgeMax _ _ _
      · exact dist_le_edgeMax _ _ _)
  have h0 : t.drop L = [] := List.drop_eq_nil_of_le le_rfl
  simpa [seq, h0] using key

/-- **Diameter bound for simplicial bisection** ([HT, Proposition IV.2 (i)][HT]), for any node:
`n` or more further bisections shrink the diameter at least by the factor `√3 / 2`. -/
theorem diam_bisectionTree_append_le (V : Fin (n + 1) → E) {t : List Bool} (p : List Bool)
    (ht : n ≤ t.length) :
    diam (range (bisectionTree V (t ++ p))) ≤
      √3 / 2 * diam (range (bisectionTree V p)) := by
  have hsplit : t = t.take (t.length - n) ++ t.drop (t.length - n) :=
    (List.take_append_drop _ _).symm
  rw [hsplit, List.append_assoc]
  refine (diam_bisectionTree_append_le_diam V _ _).trans ?_
  rw [bisectionTree_append]
  exact diam_bisectionTree_le_of_length _ (by simp; omega)

/-- **Diameter bound for simplicial bisection** ([HT, Proposition IV.2 (i)][HT]) for the simplices
of the tree. -/
theorem diam_bisectionSet_append_le (V : Fin (n + 1) → E) {t : List Bool} (p : List Bool)
    (ht : n ≤ t.length) :
    diam (bisectionSet V (t ++ p)) ≤ √3 / 2 * diam (bisectionSet V p) := by
  rw [diam_bisectionSet, diam_bisectionSet]
  exact diam_bisectionTree_append_le V p ht

/-- **Rate of simplicial bisection**: the simplices at depth `k` of the bisection tree of a
simplex with `n + 1` vertices have diameter at most `(√3 / 2) ^ (k / n)` times the diameter of the
initial simplex (for `n = 0`, `k / n = 0`). -/
theorem diam_bisectionSet_le (V : Fin (n + 1) → E) (p : List Bool) :
    diam (bisectionSet V p) ≤ (√3 / 2) ^ (p.length / n) * diam (range V) := by
  rw [diam_bisectionSet]
  suffices ∀ k, ∀ p : List Bool, p.length = k →
      diam (range (bisectionTree V p)) ≤ (√3 / 2) ^ (k / n) * diam (range V) from this _ p rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp
    by_cases hk : n ≤ k ∧ 0 < n
    · obtain ⟨hnk, hn⟩ := hk
      have hsplit : p = p.take n ++ p.drop n := (List.take_append_drop n p).symm
      have hq : (p.drop n).length = k - n := by simp [hp]
      calc diam (range (bisectionTree V p))
          = diam (range (bisectionTree V (p.take n ++ p.drop n))) := by rw [← hsplit]
        _ ≤ √3 / 2 * diam (range (bisectionTree V (p.drop n))) :=
            diam_bisectionTree_append_le V _ (by simp [hp, hnk])
        _ ≤ √3 / 2 * ((√3 / 2) ^ ((k - n) / n) * diam (range V)) := by
            gcongr
            exact ih (k - n) (by omega) _ hq
        _ = (√3 / 2) ^ (k / n) * diam (range V) := by
            rw [Nat.div_eq_sub_div hn hnk, pow_succ]
            ring
    · have h0 : k / n = 0 := by
        rcases not_and_or.1 hk with h | h
        · exact Nat.div_eq_of_lt (by omega)
        · simp [Nat.eq_zero_of_not_pos h]
      rw [h0, pow_zero, one_mul]
      simpa using diam_bisectionTree_append_le_diam V p []

/-- **Simplicial bisection is exhaustive** ([HT, Proposition IV.2 (ii)][HT]): along every nested
sequence of simplices of the bisection tree, the diameters tend to `0`. -/
theorem isExhaustive_bisectionSet (V : Fin (n + 1) → E) : IsExhaustive (bisectionSet V) := by
  refine (isSubdivision_bisectionSet (subset_refl _)).isExhaustive_of_tendsto_diam
    ((finite_range V).isCompact_convexHull ℝ).isBounded fun p hp ↦ ?_
  have hlen : ∀ k, k ≤ (p k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      obtain ⟨i, hi⟩ := hp k
      rw [hi, List.length_cons]
      omega
  have hc0 : 0 ≤ √3 / 2 := by positivity
  have hc1 : √3 / 2 < 1 := by
    rw [div_lt_one two_pos, Real.sqrt_lt' two_pos]
    norm_num
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- a single vertex: all simplices are points
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have h0 : diam (range V) = 0 := diam_subsingleton (subsingleton_range V)
    refine tendsto_const_nhds.congr fun k ↦ (le_antisymm ?_ diam_nonneg).symm
    simpa [h0] using diam_bisectionSet_le V (p k)
  have hlim : Tendsto (fun k ↦ (√3 / 2) ^ (k / n) * diam (range V)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp
      (Nat.tendsto_div_const_atTop hn.ne')).mul_const (diam (range V))
  refine squeeze_zero (fun _ ↦ diam_nonneg) (fun k ↦ (diam_bisectionSet_le V (p k)).trans ?_) hlim
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc1.le
    (Nat.div_le_div_right (hlen k))) diam_nonneg

end Exhaustive

/-! ### Lower bounds -/

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {V : Fin (n + 1) → E} {D : Set E} {f : E → ℝ} {p : List Bool} {y : E}

/-- The **vertex bound** ([HT, Section IV.4.2][HT], (15) and (38)): the least value of `f` at the
vertices of the simplex of the node `p`. It is a lower bound for concave `f`. -/
noncomputable def vertexBound (f : E → ℝ) (V : Fin (n + 1) → E) (p : List Bool) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ f (bisectionTree V p k)

/-- The infimum of `f` on the simplex of the node `p`, the exact (and in general not computable)
lower bound; every bound used here lies between it and `f`. -/
noncomputable def minBound (f : E → ℝ) (V : Fin (n + 1) → E) (p : List Bool) : ℝ :=
  sInf (f '' bisectionSet V p)

/-- The **convex envelope bound** ([HT, Section IV.4.5][HT], (40); the bound of the simplicial
algorithm of [HT, Section VII.2][HT]): the infimum, over the feasible part `M ∩ D` of the simplex
`M` of the node `p`, of the convex envelope of `f` on `M`. For concave `f` the envelope is the
affine interpolation of the vertex values (`ConvexAnalysis.convexEnvelope_convexHull_sum_smul`),
and the bound is the value of the linear program of `ConvexAnalysis.Simplicial.isGLB_envelopeBound`
when `D` is a polytope. On a node without a feasible point the bound is the junk value
`sInf ∅ = 0`; this is harmless, since a run selects only nodes with a feasible point, the pruned
best-first run deletes the others, and the lower bound and consistency conditions of
`ConvexAnalysis.BranchAndBound` concern feasible points only. The case of [HT] in which the
feasibility of a simplex is uncertain is outside this model. -/
noncomputable def envelopeBound (D : Set E) (f : E → ℝ) (V : Fin (n + 1) → E) (p : List Bool) :
    ℝ :=
  sInf (convexEnvelope (bisectionSet V p) f '' (bisectionSet V p ∩ D))

/-- For `f` concave on the initial simplex, the vertex bound is a lower bound of `f` on the
simplex of the node. -/
theorem vertexBound_le (hf : ConcaveOn ℝ (convexHull ℝ (range V)) f)
    (hy : y ∈ bisectionSet V p) : vertexBound f V p ≤ f y := by
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (hf.subset (bisectionSet_subset V p) (convex_convexHull ℝ _)
    ).exists_le_of_mem_convexHull (subset_convexHull ℝ _) hy
  exact (Finset.inf'_le _ (Finset.mem_univ k)).trans hk

/-- The vertex bound is a valid lower bound for concave `f` ([HT, Section IV.4.2][HT]). -/
theorem isLowerBound_vertexBound (hf : ConcaveOn ℝ (convexHull ℝ (range V)) f) :
    IsLowerBound D f (bisectionSet V) (vertexBound f V) :=
  fun _ _ hy ↦ vertexBound_le hf hy.1

/-- The vertex bound of a concave function does not decrease from a simplex to its halves. -/
theorem vertexBound_le_cons (hf : ConcaveOn ℝ (convexHull ℝ (range V)) f) (c : Bool) :
    vertexBound f V p ≤ vertexBound f V (c :: p) :=
  Finset.le_inf' _ _ fun k _ ↦ vertexBound_le hf
    (bisectionSet_append_subset V [c] p (subset_convexHull ℝ _ (mem_range_self k)))

/-- The vertex bound of a concave function lies below its convex envelope on the simplex. -/
theorem vertexBound_le_convexEnvelope (hf : ConcaveOn ℝ (convexHull ℝ (range V)) f)
    (hy : y ∈ bisectionSet V p) : vertexBound f V p ≤ convexEnvelope (bisectionSet V p) f y :=
  le_convexEnvelope (g := fun _ ↦ vertexBound f V p)
    (const_mem_convexMinorants (convex_convexHull ℝ _) fun _ hz ↦ vertexBound_le hf hz) hy

/-- `f` is bounded below on the simplex of every node if it is on the initial simplex. -/
theorem bddBelow_image_bisectionSet (hb : BddBelow (f '' convexHull ℝ (range V))) :
    BddBelow (f '' bisectionSet V p) :=
  hb.mono (image_mono (bisectionSet_subset V p))

/-- The infimum of `f` on the simplex is a lower bound of `f` there. -/
theorem minBound_le (hb : BddBelow (f '' convexHull ℝ (range V))) (hy : y ∈ bisectionSet V p) :
    minBound f V p ≤ f y :=
  csInf_le (bddBelow_image_bisectionSet hb) ⟨y, hy, rfl⟩

/-- The infimum of `f` on the simplex is a valid lower bound. -/
theorem isLowerBound_minBound (hb : BddBelow (f '' convexHull ℝ (range V))) :
    IsLowerBound D f (bisectionSet V) (minBound f V) :=
  fun _ _ hy ↦ minBound_le hb hy.1

/-- The infimum of `f` on the simplex is at most the vertex bound. -/
theorem minBound_le_vertexBound (hb : BddBelow (f '' convexHull ℝ (range V))) :
    minBound f V p ≤ vertexBound f V p := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun i ↦ f (bisectionTree V p i)
  rw [vertexBound, hk]
  exact minBound_le hb (subset_convexHull ℝ _ (mem_range_self k))

/-- The infimum of `f` on the simplex lies below the convex envelope on the simplex. -/
theorem minBound_le_convexEnvelope (hb : BddBelow (f '' convexHull ℝ (range V)))
    (hy : y ∈ bisectionSet V p) : minBound f V p ≤ convexEnvelope (bisectionSet V p) f y :=
  le_convexEnvelope (g := fun _ ↦ minBound f V p)
    (const_mem_convexMinorants (convex_convexHull ℝ _) fun _ hz ↦ minBound_le hb hz) hy

/-- The convex envelope bound is at most the envelope at every feasible point of the node. -/
theorem envelopeBound_le_convexEnvelope (hb : BddBelow (f '' convexHull ℝ (range V)))
    (hy : y ∈ bisectionSet V p ∩ D) :
    envelopeBound D f V p ≤ convexEnvelope (bisectionSet V p) f y :=
  csInf_le ⟨minBound f V p, by
    rintro _ ⟨z, hz, rfl⟩
    exact minBound_le_convexEnvelope hb hz.1⟩ ⟨y, hy, rfl⟩

/-- The convex envelope bound is a valid lower bound for every `f` bounded below on the initial
simplex ([HT, Section IV.4.3][HT]); no concavity is needed. -/
theorem isLowerBound_envelopeBound (hb : BddBelow (f '' convexHull ℝ (range V))) :
    IsLowerBound D f (bisectionSet V) (envelopeBound D f V) :=
  fun _ _ hy ↦ (envelopeBound_le_convexEnvelope hb hy).trans
    (convexEnvelope_le (convex_convexHull ℝ _) (bddBelow_image_bisectionSet hb) hy.1)

/-- On a node with a feasible point, the convex envelope bound is at least the infimum of `f` on
the simplex. -/
theorem minBound_le_envelopeBound (hb : BddBelow (f '' convexHull ℝ (range V)))
    (hne : (bisectionSet V p ∩ D).Nonempty) : minBound f V p ≤ envelopeBound D f V p :=
  le_csInf (hne.image _) (by
    rintro _ ⟨z, hz, rfl⟩
    exact minBound_le_convexEnvelope hb hz.1)

/-- For concave `f`, on a node with a feasible point, the convex envelope bound is at least the
vertex bound. -/
theorem vertexBound_le_envelopeBound (hf : ConcaveOn ℝ (convexHull ℝ (range V)) f)
    (hne : (bisectionSet V p ∩ D).Nonempty) : vertexBound f V p ≤ envelopeBound D f V p :=
  le_csInf (hne.image _) (by
    rintro _ ⟨z, hz, rfl⟩
    exact vertexBound_le_convexEnvelope hf hz.1)

/-- **The convex envelope bound as a linear program** ([HT, Section VII.2][HT]): for `f` concave
on the initial simplex and a node with a feasible point, the envelope bound is the infimum of
`∑ i, w i * f (vᵢ)` over the weights `w ≥ 0`, `∑ i, w i = 1`, whose point `∑ i, w i • vᵢ` lies in
`D`, where `vᵢ` are the vertices of the simplex of the node. For a polytope `D` this is a linear
program in `w`. -/
theorem isGLB_envelopeBound (hf : ConcaveOn ℝ (convexHull ℝ (range V)) f)
    (hne : (bisectionSet V p ∩ D).Nonempty) :
    IsGLB ((fun w : Fin (n + 1) → ℝ ↦ ∑ i, w i * f (bisectionTree V p i)) ''
      {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • bisectionTree V p i ∈ D})
      (envelopeBound D f V p) := by
  have hfp : ConcaveOn ℝ (bisectionSet V p) f :=
    hf.subset (bisectionSet_subset V p) (convex_convexHull ℝ _)
  have hb : BddBelow (f '' convexHull ℝ (range V)) := ConcaveOn.bddBelow_image_convexHull_range hf
  refine ⟨?_, fun c hc ↦ le_csInf (hne.image _) ?_⟩
  · rintro _ ⟨w, ⟨hw0, hw1, hwD⟩, rfl⟩
    have hx : ∑ i, w i • bisectionTree V p i ∈ bisectionSet V p :=
      mem_convexHull_range_iff_exists_sum_smul.2 ⟨w, hw0, hw1, rfl⟩
    exact (envelopeBound_le_convexEnvelope hb ⟨hx, hwD⟩).trans
      ((isGLB_convexEnvelope_convexHull hfp hx).1 ⟨w, ⟨hw0, hw1, rfl⟩, rfl⟩)
  · rintro _ ⟨x, ⟨hxS, hxD⟩, rfl⟩
    refine (isGLB_convexEnvelope_convexHull hfp hxS).2 ?_
    rintro _ ⟨w, ⟨hw0, hw1, hwx⟩, rfl⟩
    exact hc ⟨w, ⟨hw0, hw1, hwx ▸ hxD⟩, rfl⟩

/-- The convex envelope bound does not decrease from a simplex to a half with a feasible point
(the monotonicity of [HT, Section VII.2.1][HT]); no concavity is needed. -/
theorem envelopeBound_le_cons (hb : BddBelow (f '' convexHull ℝ (range V))) {c : Bool}
    (hne : (bisectionSet V (c :: p) ∩ D).Nonempty) :
    envelopeBound D f V p ≤ envelopeBound D f V (c :: p) := by
  have hsub : bisectionSet V (c :: p) ⊆ bisectionSet V p := by
    simpa using bisectionSet_append_subset V [c] p
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (envelopeBound_le_convexEnvelope hb ⟨hsub hz.1, hz.2⟩).trans
    (convexEnvelope_le_convexEnvelope_of_subset (convex_convexHull ℝ _)
      (bddBelow_image_bisectionSet hb) (convex_convexHull ℝ _) hsub hz.1)

/-- `f` continuous on the initial simplex is bounded below there. -/
theorem bddBelow_of_continuousOn (hc : ContinuousOn f (convexHull ℝ (range V))) :
    BddBelow (f '' convexHull ℝ (range V)) :=
  ((finite_range V).isCompact_convexHull ℝ).bddBelow_image hc

/-- For `f` uniformly continuous on the initial simplex, the values at two points of the simplex
of a node are close when the simplex is small. (The vertex bound is not a lower bound for
nonconcave `f`, so its consistency does not follow from
`ConvexAnalysis.BranchAndBound.IsLowerBound.isConsistent_of_uniformContinuousOn`.) -/
private theorem eventually_abs_sub_lt (hc : ContinuousOn f (convexHull ℝ (range V)))
    {q : ℕ → List Bool} (hd : Tendsto (fun k ↦ ediam (bisectionSet V (q k))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ y ∈ bisectionSet V (q k),
      ∀ z ∈ bisectionSet V (q k), |f y - f z| < ε := by
  have huc := ((finite_range V).isCompact_convexHull ℝ).uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδε⟩ := huc ε hε
  filter_upwards [hd.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))] with k hk y hy z hz
  have hdist : dist y z < δ := edist_lt_ofReal.1 ((edist_le_ediam_of_mem hy hz).trans_lt hk)
  exact Real.dist_eq _ _ ▸ hδε _ (bisectionSet_subset V _ hy) _ (bisectionSet_subset V _ hz) hdist

/-- **Consistency of the vertex bound** (compare [HT, Proposition IV.3][HT], case (38)): for `f`
continuous on the initial simplex, the gap between `f` and the vertex bound tends to `0` along
every sequence of nodes whose simplices shrink. No concavity is needed. -/
theorem isConsistent_vertexBound (hc : ContinuousOn f (convexHull ℝ (range V))) :
    IsConsistent D f (bisectionSet V) (vertexBound f V) := by
  intro q z hz hd
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_abs_sub_lt hc hd hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun i ↦ f (bisectionTree V (q k) i)
  rw [Real.dist_eq, sub_zero, vertexBound, hm]
  exact hN k hk _ (hz k).1 _ (subset_convexHull ℝ _ (mem_range_self m))

/-- **Consistency of the infimum bound**: for `f` continuous on the initial simplex, the gap
between `f` and its infimum on the simplex tends to `0` as the simplices shrink. -/
theorem isConsistent_minBound (hc : ContinuousOn f (convexHull ℝ (range V))) :
    IsConsistent D f (bisectionSet V) (minBound f V) := by
  have hb := bddBelow_of_continuousOn hc
  refine IsLowerBound.isConsistent_of_uniformContinuousOn (E := convexHull ℝ (range V))
    (ω := fun _ ↦ 0) (fun _ _ hy ↦ minBound_le hb hy.1)
    (((finite_range V).isCompact_convexHull ℝ).uniformContinuousOn_of_continuous hc)
    (fun p ↦ inter_subset_left.trans (bisectionSet_subset V p)) tendsto_const_nhds
    fun p _ hne c hc' ↦ ?_
  obtain ⟨y, hy⟩ := hne
  rw [sub_zero]
  exact le_csInf ⟨_, y, hy.1, rfl⟩ (by
    rintro _ ⟨w, hw, rfl⟩
    exact hc' w ⟨hw, bisectionSet_subset V p hw⟩)

/-- **Consistency of the convex envelope bound** ([HT, Proposition IV.3][HT], case (40)): for `f`
continuous on the initial simplex; no concavity is needed. -/
theorem isConsistent_envelopeBound (hc : ContinuousOn f (convexHull ℝ (range V))) :
    IsConsistent D f (bisectionSet V) (envelopeBound D f V) :=
  (isConsistent_minBound hc).of_le (isLowerBound_envelopeBound (bddBelow_of_continuousOn hc))
    fun _ hne ↦ minBound_le_envelopeBound (bddBelow_of_continuousOn hc) hne

variable {β : List Bool → ℝ} {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool} {x : ℕ → E}

/-- On a run with the convex envelope bound, the least bounds increase. -/
theorem monotone_envelopeBound_sel (h : IsRun D f (bisectionSet V) (envelopeBound D f V) P sel x)
    (hb : BddBelow (f '' convexHull ℝ (range V))) :
    Monotone fun k ↦ envelopeBound D f V (sel k) :=
  h.monotone_bound fun _ _ hne ↦ envelopeBound_le_cons hb hne

/-- The **simplicial branch and bound method** with the convex envelope bound: the best-first run
that deletes by bound and by infeasibility (`ConvexAnalysis.BranchAndBound.bestFirstPrunedNode`)
is a branch and bound run, for a nonempty `D` in the initial simplex, `f` bounded below there,
and any choice `pt p` of a feasible point of every node that has one. -/
theorem isRun_envelopeBound (hD : D ⊆ convexHull ℝ (range V)) (hne : D.Nonempty)
    (hb : BddBelow (f '' convexHull ℝ (range V))) {pt : List Bool → E}
    (hpt : ∀ p, (bisectionSet V p ∩ D).Nonempty → pt p ∈ bisectionSet V p ∩ D) :
    IsRun D f (bisectionSet V) (envelopeBound D f V)
      (bestFirstPrunedPartition D f (bisectionSet V) (envelopeBound D f V) pt)
      (bestFirstPrunedNode D f (bisectionSet V) (envelopeBound D f V) pt)
      fun k ↦ pt (bestFirstPrunedNode D f (bisectionSet V) (envelopeBound D f V) pt k) :=
  isRun_bestFirstPruned (isSubdivision_bisectionSet hD) (isLowerBound_envelopeBound hb) hne hpt

end Bounds

/-! ### Convergence of simplicial branch and bound -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {V : Fin (n + 1) → E} {D : Set E} {f : E → ℝ}
  {β : List Bool → ℝ} {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool} {x : ℕ → E}

/-- **Convergence of simplicial branch and bound**, for every lower bound `β` at least the
infimum of `f` on the simplex (`ConvexAnalysis.Simplicial.minBound`): if `f` is continuous on the
initial simplex and `D` is a closed subset of it, then on every run `f` has a minimizer `z` on
`D`, and the least bounds and the incumbent values tend to `f z`. -/
theorem exists_isMinOn_and_tendsto_of_minBound_le (h : IsRun D f (bisectionSet V) β P sel x)
    (hD : D ⊆ convexHull ℝ (range V)) (hDc : IsClosed D)
    (hc : ContinuousOn f (convexHull ℝ (range V))) (hβ : IsLowerBound D f (bisectionSet V) β)
    (hle : ∀ p, (bisectionSet V p ∩ D).Nonempty → minBound f V p ≤ β p) :
    ∃ z ∈ D, IsMinOn f D z ∧ Tendsto (fun k ↦ β (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (bestValue f x) atTop (𝓝 (f z)) :=
  h.exists_isMinOn_and_tendsto (isSubdivision_bisectionSet hD) (isExhaustive_bisectionSet V) hβ
    ((isConsistent_minBound hc).of_le hβ hle)
    (((finite_range V).isCompact_convexHull ℝ).of_isClosed_subset hDc hD)
    (hc.mono hD).lowerSemicontinuousOn

/-- Every cluster point of the points evaluated by simplicial branch and bound minimizes `f` on
`D`, for every lower bound at least the infimum of `f` on the simplex (compare
[HT, Corollary IV.5][HT]). -/
theorem isMinOn_of_mapClusterPt_of_minBound_le (h : IsRun D f (bisectionSet V) β P sel x)
    (hD : D ⊆ convexHull ℝ (range V)) (hDc : IsClosed D)
    (hc : ContinuousOn f (convexHull ℝ (range V))) (hβ : IsLowerBound D f (bisectionSet V) β)
    (hle : ∀ p, (bisectionSet V p ∩ D).Nonempty → minBound f V p ≤ β p) {z : E}
    (hz : MapClusterPt z atTop x) : z ∈ D ∧ IsMinOn f D z :=
  h.isMinOn_of_mapClusterPt (isSubdivision_bisectionSet hD) (isExhaustive_bisectionSet V) hβ
    ((isConsistent_minBound hc).of_le hβ hle) hDc (hc.mono hD).lowerSemicontinuousOn hz

/-- **Convergence of simplicial branch and bound with the vertex bound** for `f` concave and
continuous on the initial simplex. -/
theorem exists_isMinOn_and_tendsto_vertexBound
    (h : IsRun D f (bisectionSet V) (vertexBound f V) P sel x) (hD : D ⊆ convexHull ℝ (range V))
    (hDc : IsClosed D) (hf : ConcaveOn ℝ (convexHull ℝ (range V)) f)
    (hc : ContinuousOn f (convexHull ℝ (range V))) :
    ∃ z ∈ D, IsMinOn f D z ∧ Tendsto (fun k ↦ vertexBound f V (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (bestValue f x) atTop (𝓝 (f z)) :=
  exists_isMinOn_and_tendsto_of_minBound_le h hD hDc hc (isLowerBound_vertexBound hf)
    fun _ _ ↦ minBound_le_vertexBound (bddBelow_of_continuousOn hc)

/-- **Convergence of simplicial branch and bound** with the convex envelope bound, the algorithm
of Horst ([HT, Section VII.2][HT]): if `f` is continuous on the initial simplex and `D` is a
closed subset of it, then on every run `f` has a minimizer `z` on `D`, and the least bounds and
the incumbent values tend to `f z`. Concavity is not needed for convergence (as in case (40) of
[HT, Proposition IV.3][HT]); it makes the envelope affine on each simplex, so that the bound is
computable (`ConvexAnalysis.Simplicial.isGLB_envelopeBound`). -/
theorem exists_isMinOn_and_tendsto_envelopeBound
    (h : IsRun D f (bisectionSet V) (envelopeBound D f V) P sel x)
    (hD : D ⊆ convexHull ℝ (range V)) (hDc : IsClosed D)
    (hc : ContinuousOn f (convexHull ℝ (range V))) :
    ∃ z ∈ D, IsMinOn f D z ∧ Tendsto (fun k ↦ envelopeBound D f V (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (bestValue f x) atTop (𝓝 (f z)) :=
  exists_isMinOn_and_tendsto_of_minBound_le h hD hDc hc
    (isLowerBound_envelopeBound (bddBelow_of_continuousOn hc))
    fun _ hne ↦ minBound_le_envelopeBound (bddBelow_of_continuousOn hc) hne

/-- Every cluster point of the points evaluated by simplicial branch and bound with the convex
envelope bound minimizes `f` on `D` (compare [HT, Corollary IV.5][HT]). -/
theorem isMinOn_of_mapClusterPt_envelopeBound
    (h : IsRun D f (bisectionSet V) (envelopeBound D f V) P sel x)
    (hD : D ⊆ convexHull ℝ (range V)) (hDc : IsClosed D)
    (hc : ContinuousOn f (convexHull ℝ (range V))) {z : E} (hz : MapClusterPt z atTop x) :
    z ∈ D ∧ IsMinOn f D z :=
  isMinOn_of_mapClusterPt_of_minBound_le h hD hDc hc
    (isLowerBound_envelopeBound (bddBelow_of_continuousOn hc))
    (fun _ hne ↦ minBound_le_envelopeBound (bddBelow_of_continuousOn hc) hne) hz

end Convergence

end Simplicial

end ConvexAnalysis
