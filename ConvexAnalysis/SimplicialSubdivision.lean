/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.SimplicialBranchAndBound

/-!
# Exhaustive and finite simplicial subdivision processes

This file treats two kinds of simplicial subdivision processes of [HT, Chapter VII][HT]. The first
are **exhaustive** processes more general than bisection: a nested sequence of simplices in which
each simplex arises from the previous one by replacing a vertex by a point `w` not too far from all
vertices (HT's condition (4)) shrinks to a point if infinitely many of the steps cut a longest
edge ([HT, Proposition VII.4][HT], with an explicit rate), and so does every sequence of the
subdivisions of Utkin, in which `w` has positive barycentric weights exactly at the vertices with a
long incident edge ([HT, Proposition VII.6][HT], with the rate of [HT, Lemma VII.6][HT]). The
second is the **subdivision of a polytope** `D = {x | ∀ i, 0 ≤ g i x}` used by the exact simplicial
algorithm of [HT, Section VII.3][HT]: a simplex is split at a zero `v` of the first constraint that
changes sign on its vertices (a `D`-bisection); after finitely many splits all simplices are
*trivial*, and the feasible part of a trivial simplex is the convex hull of its feasible vertices.

## Main definitions

* `ConvexAnalysis.Simplicial.edgeMax V i`: the length `δ(i, Z)` of the longest edge at the vertex
  `V i`; `ConvexAnalysis.Simplicial.farSet ρ V`: HT's index set `I(Z)` of the vertices with
  `δ(i, Z) > ρ δ(Z)` ([HT, Section VII.1.11][HT], (12)).
* `ConvexAnalysis.Simplicial.IsNestedSeq V i w`: the simplex `V (s + 1)` arises from `V s` by
  replacing the vertex `i s` by a point `w s` of the simplex `V s`.
* `ConvexAnalysis.Simplicial.IsUtkinPoint ρ U w`: Utkin's conditions (11) and (12) of
  [HT, Section VII.1.11][HT]; `ConvexAnalysis.Simplicial.farCentroid ρ U`: the centroid of the far
  vertices ([HT, Example VII.2][HT], p. 335).
* `ConvexAnalysis.Simplicial.IsBisectionStep U k x`: `x` is the midpoint of a longest edge of `U`
  with endpoint `U k`.
* `ConvexAnalysis.Simplicial.IsTrivial g U` ([HT, Definition VII.6][HT]),
  `ConvexAnalysis.Simplicial.IsTestIndex g U s` (the first constraint that is not trivial on `U`),
  `ConvexAnalysis.Simplicial.IsDBisection g U U'` (`U'` is one of the two simplices of a
  `D`-bisection of `U`, [HT, Section VII.3.1][HT]).
* `ConvexAnalysis.Simplicial.htPotential g U s`: HT's `ρ(M) = s + #{j | g_s(uʲ) = 0}`;
  `ConvexAnalysis.Simplicial.dPotential g U s`: the potential `(n + 2) s + #{j | g_s(uʲ) = 0}`
  that does increase.

## Main statements

* `ConvexAnalysis.Simplicial.convexHull_subset_iUnion_update`: **radial subdivision**
  ([HT, Proposition IV.1][HT]): the simplices with one vertex `V i`, `c i > 0`, replaced by
  `∑ c j • V j` cover the simplex.
* `ConvexAnalysis.Simplicial.IsNestedSeq.diam_le_of_card_le`: **[HT, Proposition VII.4][HT] with
  rate**: if every new vertex satisfies (4) with `ρ`, then after `n` steps that replace an endpoint
  of a longest edge the diameter has shrunk by the factor `ρ`;
  `ConvexAnalysis.Simplicial.IsNestedSeq.tendsto_diam`: so the diameters tend to `0` if infinitely
  many steps do, and `ConvexAnalysis.Simplicial.IsNestedSeq.exists_tendsto_of_tendsto_diam`: the
  simplices then shrink to a point in a complete space.
* `ConvexAnalysis.Simplicial.IsNestedSeq.tendsto_diam_of_isBisectionStep`:
  **[HT, Corollary VII.3][HT]** for simplices: a nested sequence of bisections and steps with (4)
  shrinks to a point if it contains infinitely many bisections.
* `ConvexAnalysis.Simplicial.IsNestedSeq.edgeMax_succ_le`,
  `ConvexAnalysis.Simplicial.IsNestedSeq.diam_succ_lt_or_card_farSet_lt`,
  `ConvexAnalysis.Simplicial.IsNestedSeq.diam_add_le`: [HT, Lemma VII.3][HT],
  [HT, Lemma VII.4][HT] and **[HT, Lemma VII.6][HT]**: if each step replaces a far vertex by a
  point with (4) for the far vertices, the diameter shrinks by the factor `ρ` within
  `(n + 1) n / 2` steps.
* `ConvexAnalysis.Simplicial.IsNestedSeq.tendsto_diam_of_isUtkinPoint`:
  **[HT, Proposition VII.6][HT]**: Utkin's subdivision processes are exhaustive;
  `ConvexAnalysis.Simplicial.isUtkinPoint_farCentroid`: [HT, Example VII.2][HT], the centroid of
  the far vertices is an Utkin point for `ρ = 1 - 1 / (n + 1)`.
* `ConvexAnalysis.Simplicial.IsTrivial.convexHull_inter_eq`: **[HT, Proposition VII.10][HT]**: the
  feasible part of a trivial simplex is the convex hull of its feasible vertices.
* `ConvexAnalysis.Simplicial.exists_htPotential_lt`: **[HT, Proposition VII.11][HT] is false as
  stated**: HT's `ρ(M)` can decrease under a `D`-bisection, for both children;
  `ConvexAnalysis.Simplicial.IsDBisection.lt_or_eq_and_lt`: the corrected statement, the pair
  (test index, number of zeros) increases lexicographically.
* `ConvexAnalysis.Simplicial.length_le_of_isDBisection`,
  `ConvexAnalysis.Simplicial.exists_finset_isTrivial`: **[HT, Corollary VII.6][HT] and
  [HT, Corollary VII.7][HT]**: a chain of `D`-bisections has at most `(n + 2) m` steps, and every
  simplex is the union of finitely many trivial simplices obtained from it by `D`-bisections.

## Implementation notes

* Simplices are vertex families `V : Fin (n + 1) → E`; affine independence is never needed. HT
  work in `ℝⁿ` with the `(n - 1)`-simplices of a cone section and `n` vertices, so their
  `n (n - 1) / 2` steps of Lemma VII.6 and their `ρ = 1 - 1 / n` of Example VII.2 are the
  `(n + 1) n / 2` and `1 - 1 / (n + 1)` here. Propositions VII.4 and VII.6 and Lemmas VII.3 to VII.6
  hold in every real normed space (a weaker hypothesis than HT's Euclidean space); only the
  bisection steps of Corollary VII.3 use the inner product, through the bound `√3 / 2` of
  [HT, Lemma VII.1][HT] for the distance of the midpoint of a longest edge to the vertices.
* `ConvexAnalysis.Simplicial.IsNestedSeq.diam_le_of_card_le` lets the steps that count be any
  steps that replace an endpoint of a longest edge by a point satisfying (4), which generalizes
  [HT, Remarks VII.1 (i)][HT] (any point of a longest edge). As in HT, (4) is assumed at every step,
  so with bisection steps `ρ ≥ √3 / 2`; the corollary for bisections uses `max ρ (√3 / 2)`.
* In Lemma VII.6 and Proposition VII.6 only steps on simplices of positive diameter carry
  hypotheses; a simplex of diameter `0` is a point.
* `D`-bisections are formalized as a relation between vertex families. The polytope is given by
  affine functions `g : Fin m → E →ᵃ[ℝ] ℝ`; HT's sign constraints `x ≥ 0` are among them.
  The exact simplicial (ES) algorithm itself, the finite branch and bound procedure of
  [HT, Proposition VII.12][HT], is not formalized.
* Mathlib, optlib and ReasBook have no simplicial subdivision processes, and no open Mathlib pull
  request covers them.
* **[HT, Proposition VII.11][HT] is false as stated.** HT claim that `ρ(M_v) > ρ(M)` for both
  simplices `M_v` of a `D`-bisection of a nontrivial simplex `M`, where `ρ(M) = s + #{j | g_s(uʲ) =
  0}` and `s` is the test index. The proof covers only the case in which the test index does not
  change. When it increases from `s` to `s' > s`, the number of zeros may drop by more than
  `s' - s`. `ConvexAnalysis.Simplicial.exists_htPotential_lt` gives a simplex in `ℝ³₊` with
  `ρ(M) = 3` and `ρ(M_v) = 2` for both children. Corollary VII.6 (finiteness of the process) still
  holds: the pair (test index, zeros) increases lexicographically, so the potential
  `(n + 2) s + zeros` increases, and chains have at most `(n + 2) m` steps instead of HT's
  `m + r`. A brief search found no erratum and no later correction; the method is due to Ban
  (1983, 1986), and the presentation in HT follows [Tuy and Horst][TuyHorst1988] (of which only
  the abstract was checked).
* In the proof of Proposition VII.11 (p. 354), "(21) holds for all `i = 1, …, s - 1`" refers to
  the definition of the test index and should read (28).
* In the proof of Lemma VII.4 (p. 332), "`ρ δ(i, Z_s) > δ(Z_s)`, i.e. `i ∈ I(Z_s)`" should read
  `δ(i, Z_s) > ρ δ(Z_s)`.
* In Example VII.2 (p. 335) the bound `‖vʲ - vⁱ‖ ≤ ρ δ(Z)` for `i, j ∈ I(Z)` is used without
  justification and is false in general; the claim holds, and
  `ConvexAnalysis.Simplicial.isUtkinPoint_farCentroid` proves it, by splitting the sum into the
  term `j = i` and the others. The number Example VII.2 is used twice in the book (pp. 335
  and 377).
* Remark VII.5 obtains `ρ = ((n - 1) / (2 n)) ^ (1 / 2)` from Jung's theorem (called the "Young
  inequality" there); this is not formalized.

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer,
  1996, Sections IV.3 and VII.1.3, VII.1.11, VII.3.
* [H. Tuy, R. Horst, *Convergence and restart in branch-and-bound algorithms for global
  optimization*][TuyHorst1988], Math. Program. 41 (1988), 161–183.

## Tags

simplicial subdivision, exhaustive subdivision, radial subdivision, bisection, Utkin subdivision,
D-bisection, exact simplicial algorithm, concave minimization
-/

@[expose] public section

open Set Function Filter Topology Metric

namespace ConvexAnalysis

namespace Simplicial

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

end Radial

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

/-- `farIdx θ U`: the vertices of the simplex `U` at which some edge is longer than `θ`. -/
noncomputable def farIdx (θ : ℝ) (U : Fin (n + 1) → E) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j ↦ θ < edgeMax U j

/-- `farSet ρ U`: the vertices of the simplex `U` at which some edge is longer than `ρ` times the
diameter, the set `I(Z)` of Utkin's condition (12) in [HT, Section VII.1.11][HT]. -/
noncomputable def farSet (ρ : ℝ) (U : Fin (n + 1) → E) : Finset (Fin (n + 1)) :=
  farIdx (ρ * diam (range U)) U

/-- Membership in `farIdx θ U`. -/
theorem mem_farIdx {θ : ℝ} {U : Fin (n + 1) → E} {j : Fin (n + 1)} :
    j ∈ farIdx θ U ↔ θ < edgeMax U j := by
  simp [farIdx]

/-- Membership in `farSet ρ U`. -/
theorem mem_farSet {ρ : ℝ} {U : Fin (n + 1) → E} {j : Fin (n + 1)} :
    j ∈ farSet ρ U ↔ ρ * diam (range U) < edgeMax U j :=
  mem_farIdx

/-- A nonempty `farIdx θ U` with `θ ≥ 0` has at least two elements: with a vertex it contains the
other end of its longest edge. -/
theorem two_le_card_farIdx {θ : ℝ} {U : Fin (n + 1) → E} (hθ : 0 ≤ θ)
    (hne : (farIdx θ U).Nonempty) : 2 ≤ (farIdx θ U).card := by
  obtain ⟨j, hj⟩ := hne
  rw [mem_farIdx] at hj
  obtain ⟨k, hk⟩ := exists_dist_eq_edgeMax U j
  have hjk : j ≠ k := by
    rintro rfl
    rw [dist_self] at hk
    linarith
  have hkmem : k ∈ farIdx θ U := mem_farIdx.2
    (hj.trans_le (hk ▸ dist_comm (U j) (U k) ▸ dist_le_edgeMax U k j))
  calc 2 = ({j, k} : Finset (Fin (n + 1))).card := (Finset.card_pair hjk).symm
    _ ≤ _ := Finset.card_le_card (Finset.insert_subset (mem_farIdx.2 hj)
        (Finset.singleton_subset_iff.2 hkmem))

/-- If `farIdx θ U` is empty, the diameter is at most `θ`. -/
theorem diam_le_of_farIdx_eq_empty {θ : ℝ} {U : Fin (n + 1) → E} (h : farIdx θ U = ∅) :
    diam (range U) ≤ θ :=
  diam_le_of_forall_edgeMax_le fun j ↦ not_lt.1 fun hj ↦
    (Finset.eq_empty_iff_forall_notMem.1 h j) (mem_farIdx.2 hj)

/-- `farIdx` shrinks as the threshold grows. -/
theorem farIdx_anti {θ θ' : ℝ} (hθ : θ ≤ θ') (U : Fin (n + 1) → E) :
    farIdx θ' U ⊆ farIdx θ U := fun _ hj ↦ mem_farIdx.2 (hθ.trans_lt (mem_farIdx.1 hj))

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
  refine convexHull_min (range_subset_iff.2 fun k ↦ ?_) (convex_convexHull ℝ _)
  rw [h.succ s]
  rcases eq_or_ne k (i s) with rfl | hk
  · rw [update_self]
    exact h.mem s
  · rw [update_of_ne hk]
    exact subset_convexHull ℝ _ (mem_range_self k)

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
private theorem dist_le_of_mem_image (h : IsNestedSeq V i w) (hρ : 0 ≤ ρ)
    (h4 : ∀ s k, dist (w s) (V s k) ≤ ρ * diam (range (V s))) (t : ℕ) :
    ∀ s, t ≤ s → ∀ k ∈ (Finset.Ico t s).image i, ∀ y ∈ convexHull ℝ (range (V s)),
      dist (V s k) y ≤ ρ * diam (range (V t)) := by
  intro s hts
  induction s, hts using Nat.le_induction with
  | base => simp
  | succ s hts ih =>
    intro k hk y hy
    have hy' := h.convexHull_succ_subset s hy
    rw [h.succ s]
    rw [Finset.mem_image] at hk
    obtain ⟨u, hu, rfl⟩ := hk
    rcases eq_or_ne (i u) (i s) with heq | hne
    · rw [heq, update_self]
      exact (dist_le_of_forall_dist_le (h4 s) hy').trans
        (mul_le_mul_of_nonneg_left (h.antitone_diam hts) hρ)
    · rw [update_of_ne hne]
      have hu' : u ∈ Finset.Ico t s := by
        rw [Finset.mem_Ico] at hu ⊢
        refine ⟨hu.1, lt_of_le_of_ne (Nat.lt_succ_iff.1 hu.2) ?_⟩
        rintro rfl
        exact hne rfl
      exact ih _ (Finset.mem_image_of_mem i hu') y hy'

/-- **Diameter bound for nested sequences with bisection steps** ([HT, Proposition VII.4][HT] with
a rate): if every step satisfies HT's condition (4), `dist (w s) (V s k) ≤ ρ * δ s` for all `k`,
where `δ s` is the diameter of `V s`, and if in `[t, t')` there are at least `n` steps at which the
replaced vertex `V s (i s)` is an endpoint of a longest edge (for example bisections, or any point
of a longest edge as in [HT, Remarks VII.1 (i)][HT]), then `δ t' ≤ ρ * δ t`. The simplices have
`n + 1` vertices; any real normed space. -/
theorem diam_le_of_card_le (h : IsNestedSeq V i w) (hρ : 0 ≤ ρ)
    (h4 : ∀ s k, dist (w s) (V s k) ≤ ρ * diam (range (V s))) {t t' : ℕ} {B : Finset ℕ}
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
  have hwhite := dist_le_of_mem_image h hρ h4 t
  -- at a step of `B`, the replaced vertex is black
  have hblack : ∀ s ∈ B, i s ∉ (Finset.Ico t s).image i := by
    intro s hs hmem
    have h1 : edgeMax (V s) (i s) ≤ ρ * diam (range (V t)) :=
      edgeMax_le_iff.2 fun j ↦ hwhite s (hB s hs).1 _ hmem _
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
  · exact hwhite t' htt' a haW _ (subset_convexHull ℝ _ (mem_range_self b))
  · rw [dist_comm]
    exact hwhite t' htt' b hbW _ (subset_convexHull ℝ _ (mem_range_self a))

/-- Infinitely many steps with a property give, after every `t`, `m` such steps in some
`[t, t')`. -/
private theorem exists_finset_of_frequently {P : ℕ → Prop} (hP : ∃ᶠ s in atTop, P s) (t : ℕ) :
    ∀ m : ℕ, ∃ t' : ℕ, ∃ B : Finset ℕ, (∀ s ∈ B, t ≤ s ∧ s < t' ∧ P s) ∧ B.card = m := by
  intro m
  induction m with
  | zero => exact ⟨t, ∅, by simp, rfl⟩
  | succ m ih =>
    obtain ⟨t', B, hB, hcard⟩ := ih
    obtain ⟨s, hs, hPs⟩ := frequently_atTop.1 hP (max t t')
    have hsB : s ∉ B := fun hmem ↦ by
      have := (hB s hmem).2.1
      omega
    refine ⟨s + 1, insert s B, fun u hu ↦ ?_, by rw [Finset.card_insert_of_notMem hsB, hcard]⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact ⟨le_of_max_le_left hs, Nat.lt_succ_self _, hPs⟩
    · obtain ⟨h1, h2, h3⟩ := hB u hu
      exact ⟨h1, by omega, h3⟩

/-- An antitone nonnegative sequence that drops below `ρ` times its value at every `t` later on,
with `ρ < 1`, tends to `0`. -/
private theorem tendsto_zero_of_forall_exists_le {δ : ℕ → ℝ} (hanti : Antitone δ)
    (h0 : ∀ s, 0 ≤ δ s) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (h : ∀ t, ∃ t', δ t' ≤ ρ * δ t) :
    Tendsto δ atTop (𝓝 0) := by
  have hpow : ∀ j : ℕ, ∃ t, δ t ≤ ρ ^ j * δ 0 := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', ht'⟩ := h t
      exact ⟨t', ht'.trans (by rw [pow_succ']; rw [mul_assoc]; gcongr)⟩
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun s ↦ ha.trans_le (h0 s),
    fun ε hε ↦ ?_⟩
  have hlim : Tendsto (fun j : ℕ ↦ ρ ^ j * δ 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (δ 0)
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨t, ht⟩ := hpow j
  filter_upwards [eventually_ge_atTop t] with s hs
  exact ((hanti hs).trans ht).trans_lt hj

/-- **Exhaustiveness of nested sequences with infinitely many bisection steps**
([HT, Proposition VII.4][HT]): if every step satisfies HT's condition (4) with `ρ < 1`, and
infinitely many steps replace an endpoint of a longest edge (for example by its midpoint), then the
diameters tend to `0`. Any real normed space ([HT]: Euclidean space). -/
theorem tendsto_diam (h : IsNestedSeq V i w) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h4 : ∀ s k, dist (w s) (V s k) ≤ ρ * diam (range (V s)))
    (hlong : ∃ᶠ s in atTop, diam (range (V s)) ≤ edgeMax (V s) (i s)) :
    Tendsto (fun s ↦ diam (range (V s))) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_exists_le h.antitone_diam (fun _ ↦ diam_nonneg) hρ0 hρ1
    fun t ↦ ?_
  obtain ⟨t', B, hB, hcard⟩ := exists_finset_of_frequently hlong t n
  exact ⟨t', h.diam_le_of_card_le hρ0 h4 (fun s hs ↦ ⟨(hB s hs).1, (hB s hs).2.1⟩) hcard.ge
    fun s hs ↦ (hB s hs).2.2⟩

/-- **The intersection of a nested sequence of simplices with diameters tending to `0` is a point**
([HT, Proposition VII.4][HT], its conclusion): in a complete space, all vertices converge to a
common point `v`, and `v` is the only point of all simplices. -/
theorem exists_tendsto_of_tendsto_diam [CompleteSpace E] (h : IsNestedSeq V i w)
    (hd : Tendsto (fun s ↦ diam (range (V s))) atTop (𝓝 0)) :
    ∃ v, (∀ k, Tendsto (fun s ↦ V s k) atTop (𝓝 v)) ∧
      ⋂ s, convexHull ℝ (range (V s)) = {v} := by
  have hdist : ∀ k k' {s t u : ℕ}, s ≤ t → s ≤ u → dist (V t k) (V u k') ≤ diam (range (V s)) :=
    fun k k' s t u hst hsu ↦ dist_le_diam_of_mem_convexHull (h.mem_convexHull hst k)
      (h.mem_convexHull hsu k')
  have hc : CauchySeq fun s ↦ V s 0 :=
    cauchySeq_of_le_tendsto_0 _ (fun t u s hst hsu ↦ hdist 0 0 hst hsu) hd
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  have hall : ∀ k, Tendsto (fun s ↦ V s k) atTop (𝓝 v) := by
    intro k
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun s ↦
      dist_triangle _ (V s 0) v) ?_)
    simpa using (squeeze_zero (fun _ ↦ dist_nonneg) (fun s ↦ hdist k 0 le_rfl le_rfl) hd).add
      (tendsto_iff_dist_tendsto_zero.1 hv)
  have hmem : ∀ s, v ∈ convexHull ℝ (range (V s)) := fun s ↦
    ((finite_range _).isCompact_convexHull ℝ).isClosed.mem_of_tendsto (hall 0)
      (eventually_atTop.2 ⟨s, fun t ht ↦ h.mem_convexHull ht 0⟩)
  refine ⟨v, hall, Set.eq_singleton_iff_unique_mem.2 ⟨mem_iInter.2 hmem, fun x hx ↦ ?_⟩⟩
  rw [mem_iInter] at hx
  refine dist_le_zero.1 (le_of_tendsto_of_tendsto' tendsto_const_nhds hd fun s ↦ ?_)
  exact dist_le_diam_of_mem_convexHull (hx s) (hmem s)

end IsNestedSeq

/-! #### Utkin's class of exhaustive radial subdivisions -/

namespace IsNestedSeq

/-- HT's condition (4) holds trivially on a degenerate simplex. -/
private theorem dist_le_of_diam_eq_zero (h : IsNestedSeq V i w) {s : ℕ}
    (hs : ¬ 0 < diam (range (V s))) (k : Fin (n + 1)) :
    dist (w s) (V s k) ≤ ρ * diam (range (V s)) := by
  have h0 : diam (range (V s)) = 0 := le_antisymm (not_lt.1 hs) diam_nonneg
  rw [h0, mul_zero]
  exact (dist_le_diam_of_mem_convexHull (h.mem s) (subset_convexHull ℝ _ (mem_range_self k))).trans
    h0.le

/-- **[HT, Lemma VII.3][HT]**: under HT's condition (4), the new vertex `w s` has no edge longer
than `ρ` times the diameter of `V s` in the next simplex. -/
theorem edgeMax_succ_le (h : IsNestedSeq V i w) (hρ : 0 ≤ ρ) {s : ℕ}
    (h4 : ∀ k, dist (w s) (V s k) ≤ ρ * diam (range (V s))) :
    edgeMax (V (s + 1)) (i s) ≤ ρ * diam (range (V s)) := by
  refine edgeMax_le_iff.2 fun k ↦ ?_
  rw [h.succ s, update_self]
  rcases eq_or_ne k (i s) with rfl | hk
  · rw [update_self, dist_self]
    exact mul_nonneg hρ diam_nonneg
  · rw [update_of_ne hk]
    exact h4 k

/-- The edges at an old vertex grow by at most the edges to the new vertex ([HT, (15)][HT]). -/
private theorem edgeMax_succ_le_max (h : IsNestedSeq V i w) {s : ℕ}
    (h4 : ∀ k, dist (w s) (V s k) ≤ ρ * diam (range (V s))) {j : Fin (n + 1)} (hj : j ≠ i s) :
    edgeMax (V (s + 1)) j ≤ max (edgeMax (V s) j) (ρ * diam (range (V s))) := by
  refine edgeMax_le_iff.2 fun k ↦ ?_
  rw [h.succ s, update_of_ne hj]
  rcases eq_or_ne k (i s) with rfl | hk
  · rw [update_self, dist_comm]
    exact (h4 j).trans (le_max_right _ _)
  · rw [update_of_ne hk]
    exact (dist_le_edgeMax _ _ _).trans (le_max_left _ _)

/-- For a threshold `θ ≥ ρ * δ s`, the vertices with an edge longer than `θ` after the step are
among those before it, without the new one. -/
private theorem farIdx_succ_subset (h : IsNestedSeq V i w) (hρ : 0 ≤ ρ) {s : ℕ}
    (h4 : ∀ k, dist (w s) (V s k) ≤ ρ * diam (range (V s))) {θ : ℝ}
    (hθ : ρ * diam (range (V s)) ≤ θ) :
    farIdx θ (V (s + 1)) ⊆ (farIdx θ (V s)).erase (i s) := by
  intro j hj
  rw [mem_farIdx] at hj
  rcases eq_or_ne j (i s) with rfl | hji
  · exact absurd ((h.edgeMax_succ_le hρ h4).trans hθ) (not_le.2 hj)
  · refine Finset.mem_erase.2 ⟨hji, mem_farIdx.2 ?_⟩
    have := hj.trans_le (h.edgeMax_succ_le_max h4 hji)
    rcases le_total (edgeMax (V s) j) (ρ * diam (range (V s))) with hle | hle
    · rw [max_eq_right hle] at this
      exact absurd hθ (not_le.2 this)
    · rwa [max_eq_left hle] at this

/-- If the diameter drops in a step, the replaced vertex is an endpoint of every longest edge. -/
private theorem diam_le_edgeMax_of_diam_lt (h : IsNestedSeq V i w) {s : ℕ}
    (hlt : diam (range (V (s + 1))) < diam (range (V s))) :
    diam (range (V s)) ≤ edgeMax (V s) (i s) := by
  by_contra! hcon
  set a := (longestEdge (V s)).1
  set b := (longestEdge (V s)).2
  have hab : diam (range (V s)) = dist (V s a) (V s b) := diam_range_eq_dist_longestEdge (V s)
  have ha : a ≠ i s := fun hai ↦ by
    have h1 := dist_le_edgeMax (V s) (i s) b
    have h2 : V s (i s) = V s a := by rw [hai]
    rw [h2] at h1
    linarith
  have hb : b ≠ i s := fun hbi ↦ by
    have h1 := dist_le_edgeMax (V s) (i s) a
    have h2 : V s (i s) = V s b := by rw [hbi]
    rw [h2, dist_comm] at h1
    linarith
  have : diam (range (V s)) ≤ diam (range (V (s + 1))) := by
    rw [hab]
    calc dist (V s a) (V s b) = dist (V (s + 1) a) (V (s + 1) b) := by
          rw [h.succ s, update_of_ne ha, update_of_ne hb]
      _ ≤ _ := dist_le_diam_of_mem (finite_range (V (s + 1))).isBounded (mem_range_self a)
          (mem_range_self b)
  linarith

/-- **[HT, Lemma VII.4][HT]**: under HT's condition (4), if the replaced vertex is in Utkin's set
`I(Z)` (an edge at it is longer than `ρ` times the diameter), then in each step the diameter drops
or `I(Z)` shrinks. -/
theorem diam_succ_lt_or_card_farSet_lt (h : IsNestedSeq V i w) (hρ : 0 ≤ ρ) {s : ℕ}
    (h4 : ∀ k, dist (w s) (V s k) ≤ ρ * diam (range (V s))) (hi : i s ∈ farSet ρ (V s)) :
    diam (range (V (s + 1))) < diam (range (V s)) ∨
      (farSet ρ (V (s + 1))).card < (farSet ρ (V s)).card := by
  have hle : diam (range (V (s + 1))) ≤ diam (range (V s)) := h.antitone_diam (Nat.le_succ s)
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr (lt_of_le_of_lt (Finset.card_le_card ?_) (Finset.card_erase_lt_of_mem hi))
    unfold farSet
    rw [heq]
    exact h.farIdx_succ_subset hρ h4 le_rfl

/-- `∑ m ∈ [1, N), (N - m) = N (N - 1) / 2`, times `2`. -/
private theorem two_mul_sum_Ico_sub (N : ℕ) :
    2 * ∑ m ∈ Finset.Ico 1 N, (N - m) = N * (N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    rw [Finset.sum_Ico_succ_top (Nat.succ_le_of_lt hN)]
    have h1 : ∑ m ∈ Finset.Ico 1 N, (N + 1 - m) = ∑ m ∈ Finset.Ico 1 N, (N - m) + (N - 1) := by
      rw [← Nat.card_Ico 1 N, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      omega
    rw [h1, mul_add, mul_add, ih]
    rcases N with _ | N
    · omega
    · simp only [Nat.add_sub_cancel]
      ring_nf
      omega

/-- The phase argument of [HT, Lemma VII.5][HT]: with `far t` the vertices of `V t` with an edge
longer than `ρ` times the diameter of `V s₀`, if `far t` is nonempty, it shrinks within
`|I(V t)| - |far t| + 1` steps. -/
private theorem exists_card_lt (h : IsNestedSeq V i w) (hρ : 0 ≤ ρ)
    (h4 : ∀ s k, dist (w s) (V s k) ≤ ρ * diam (range (V s)))
    (hfar : ∀ s, 0 < diam (range (V s)) → i s ∈ farSet ρ (V s)) (s₀ : ℕ) :
    ∀ d t, s₀ ≤ t → (farSet ρ (V t)).card - (farIdx (ρ * diam (range (V s₀))) (V t)).card = d →
      (farIdx (ρ * diam (range (V s₀))) (V t)).Nonempty →
      ∃ h, 1 ≤ h ∧ h ≤ (farSet ρ (V t)).card - (farIdx (ρ * diam (range (V s₀))) (V t)).card + 1
        ∧ (farIdx (ρ * diam (range (V s₀))) (V (t + h))).card <
          (farIdx (ρ * diam (range (V s₀))) (V t)).card := by
  set θ := ρ * diam (range (V s₀)) with hθ
  have hθ0 : 0 ≤ θ := mul_nonneg hρ diam_nonneg
  have hle : ∀ t, s₀ ≤ t → ρ * diam (range (V t)) ≤ θ := fun t ht ↦
    mul_le_mul_of_nonneg_left (h.antitone_diam ht) hρ
  have hsub : ∀ t, s₀ ≤ t → farIdx θ (V t) ⊆ farSet ρ (V t) := fun t ht ↦ farIdx_anti (hle t ht) _
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro t ht hd hne
  obtain ⟨j, hj⟩ := hne
  have hpos : 0 < diam (range (V t)) :=
    hθ0.trans_lt ((mem_farIdx.1 hj).trans_le (edgeMax_le_diam _ _))
  have hit := hfar t hpos
  have hstep := h.farIdx_succ_subset hρ (h4 t) (hle t ht)
  have hle' : diam (range (V (t + 1))) ≤ diam (range (V t)) := h.antitone_diam (Nat.le_succ t)
  rcases hle'.lt_or_eq with hlt | heq
  · -- the diameter drops: the replaced vertex is far
    have hmem : i t ∈ farIdx θ (V t) := mem_farIdx.2 ((mem_farIdx.1 hj).trans_le
      ((edgeMax_le_diam _ _).trans (h.diam_le_edgeMax_of_diam_lt hlt)))
    exact ⟨1, le_rfl, by omega, lt_of_le_of_lt (Finset.card_le_card hstep)
      (Finset.card_erase_lt_of_mem hmem)⟩
  · have hcard : (farIdx θ (V (t + 1))).card ≤ (farIdx θ (V t)).card :=
      (Finset.card_le_card hstep).trans (Finset.card_erase_le)
    rcases hcard.lt_or_eq with hlt' | heq'
    · exact ⟨1, le_rfl, by omega, hlt'⟩
    · have hloc : (farSet ρ (V (t + 1))).card < (farSet ρ (V t)).card := by
        refine lt_of_le_of_lt (Finset.card_le_card ?_) (Finset.card_erase_lt_of_mem hit)
        unfold farSet
        rw [heq]
        exact h.farIdx_succ_subset hρ (h4 t) le_rfl
      have hc1 := Finset.card_le_card (hsub (t + 1) (ht.trans (Nat.le_succ t)))
      have hne' : (farIdx θ (V (t + 1))).Nonempty := by
        rw [← Finset.card_pos, heq']
        exact Finset.card_pos.2 ⟨j, hj⟩
      obtain ⟨h', hh'1, hh'2, hh'3⟩ := ih _ (by omega) (t + 1) (ht.trans (Nat.le_succ t)) rfl hne'
      refine ⟨h' + 1, by omega, by omega, ?_⟩
      rw [show t + (h' + 1) = t + 1 + h' by ring, ← heq']
      exact hh'3

/-- **[HT, Lemma VII.6][HT]**, the rate of Utkin's class: if every step satisfies HT's condition
(4) and replaces a vertex of Utkin's set `I(Z)` (an endpoint of an edge longer than `ρ` times the
diameter) whenever the simplex is not a point, then after `p = (n + 1) n / 2` steps the diameter
has dropped by the factor `ρ`. The simplices have `n + 1` vertices ([HT] count `n` vertices and
write `n (n - 1) / 2`); any real normed space, and the condition (12) of HT, that `I(Z)` is exactly
the set of positive weights of `w`, is only used through these two conditions
(`ConvexAnalysis.Simplicial.IsUtkinPoint`). -/
theorem diam_add_le (h : IsNestedSeq V i w) (hρ : 0 ≤ ρ)
    (h4 : ∀ s, 0 < diam (range (V s)) → ∀ k, dist (w s) (V s k) ≤ ρ * diam (range (V s)))
    (hfar : ∀ s, 0 < diam (range (V s)) → i s ∈ farSet ρ (V s)) (s₀ : ℕ) :
    diam (range (V (s₀ + (n + 1) * n / 2))) ≤ ρ * diam (range (V s₀)) := by
  have h4' : ∀ s k, dist (w s) (V s k) ≤ ρ * diam (range (V s)) := fun s k ↦ by
    by_cases hs : 0 < diam (range (V s))
    · exact h4 s hs k
    · exact h.dist_le_of_diam_eq_zero hs k
  set θ := ρ * diam (range (V s₀)) with hθ
  have hθ0 : 0 ≤ θ := mul_nonneg hρ diam_nonneg
  set G : ℕ → ℕ := fun k ↦ ∑ m ∈ Finset.Ico 1 k, (n + 1 - m) with hG
  have hGmono : Monotone G := fun a b hab ↦
    Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hab)
  have hmain : ∀ k t, s₀ ≤ t → (farIdx θ (V t)).card ≤ k →
      ∃ h ≤ G k, farIdx θ (V (t + h)) = ∅ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro t ht hk
    by_cases hemp : farIdx θ (V t) = ∅
    · exact ⟨0, Nat.zero_le _, by simpa using hemp⟩
    have hne := Finset.ne_empty_iff_nonempty.1 hemp
    have hc2' := two_le_card_farIdx hθ0 hne
    have hcN : (farSet ρ (V t)).card ≤ n + 1 :=
      (Finset.card_le_univ (farSet ρ (V t))).trans (by simp)
    obtain ⟨h₁, -, hh₁, hlt⟩ := exists_card_lt h hρ h4' hfar s₀ _ t ht rfl hne
    rw [← hθ] at hh₁ hlt
    have hcL : (farIdx θ (V t)).card ≤ (farSet ρ (V t)).card :=
      Finset.card_le_card (farIdx_anti (mul_le_mul_of_nonneg_left (h.antitone_diam ht) hρ) _)
    obtain ⟨c, hc⟩ : ∃ c, (farIdx θ (V t)).card = c := ⟨_, rfl⟩
    rw [hc] at hh₁ hlt hc2' hk hcL
    obtain ⟨h₂, hh₂, hemp₂⟩ := ih (c - 1) (by omega) (t + h₁) (ht.trans (Nat.le_add_right _ _))
      (by omega)
    refine ⟨h₁ + h₂, ?_, by rw [← add_assoc]; exact hemp₂⟩
    have hGc : G c = G (c - 1) + (n + 1 - (c - 1)) := by
      simp only [hG]
      rw [← Finset.sum_Ico_succ_top (by omega : 1 ≤ c - 1), Nat.sub_add_cancel (by omega)]
    have := hGmono (show c ≤ k from hk)
    omega
  obtain ⟨h₀, hh₀, hemp⟩ := hmain (n + 1) s₀ le_rfl ((Finset.card_le_univ _).trans (by simp))
  have hGN : G (n + 1) = (n + 1) * n / 2 := by
    have := two_mul_sum_Ico_sub (n + 1)
    simp only [hG, Nat.add_sub_cancel] at this ⊢
    omega
  calc diam (range (V (s₀ + (n + 1) * n / 2)))
      ≤ diam (range (V (s₀ + h₀))) := h.antitone_diam (by rw [← hGN]; omega)
    _ ≤ θ := diam_le_of_farIdx_eq_empty hemp

end IsNestedSeq

/-- `IsUtkinPoint ρ U w`: the point `w` satisfies **Utkin's conditions** (11) and (12) of
[HT, Section VII.1.11][HT] for the simplex with vertices `U`: `w = ∑ j, c j • U j` is a convex
combination whose positive weights are exactly at the vertices of `farSet ρ U` (an edge at them
is longer than `ρ` times the diameter), and `w` is within `ρ` times the diameter of each of these
vertices. A radial subdivision with respect to `w` replaces one of these vertices by `w`. -/
def IsUtkinPoint (ρ : ℝ) (U : Fin (n + 1) → E) (w : E) : Prop :=
  ∃ c : Fin (n + 1) → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j = 1 ∧ ∑ j, c j • U j = w ∧
    (∀ j, 0 < c j ↔ j ∈ farSet ρ U) ∧ ∀ j ∈ farSet ρ U, dist w (U j) ≤ ρ * diam (range U)

/-- A point satisfying Utkin's conditions lies in the simplex. -/
theorem IsUtkinPoint.mem_convexHull {U : Fin (n + 1) → E} {x : E} (hw : IsUtkinPoint ρ U x) :
    x ∈ convexHull ℝ (range U) := by
  obtain ⟨c, hc0, hc1, hcx, -⟩ := hw
  exact mem_convexHull_range_iff_exists_sum_smul.2 ⟨c, hc0, hc1, hcx⟩

/-- Utkin's conditions imply HT's condition (4): the point is within `ρ` times the diameter of
every vertex (the proof of [HT, Lemma VII.3][HT]). -/
theorem IsUtkinPoint.dist_le {U : Fin (n + 1) → E} {x : E} (hw : IsUtkinPoint ρ U x)
    (k : Fin (n + 1)) : dist x (U k) ≤ ρ * diam (range U) := by
  by_cases hk : k ∈ farSet ρ U
  · obtain ⟨c, -, -, -, -, h11⟩ := hw
    exact h11 k hk
  · rw [mem_farSet, not_lt] at hk
    rw [dist_comm]
    exact (dist_le_of_forall_dist_le (dist_le_edgeMax U k) hw.mem_convexHull).trans hk

/-- **Utkin's subdivision processes are exhaustive, with a rate** ([HT, Lemma VII.6][HT]): along a
nested sequence in which each simplex `V s` that is not a point is split with respect to a point
`w s` satisfying Utkin's conditions (11), (12), replacing a vertex `i s` with positive weight, the
diameter drops by the factor `ρ` every `(n + 1) n / 2` steps. Any real normed space. -/
theorem IsNestedSeq.diam_add_le_of_isUtkinPoint (h : IsNestedSeq V i w) (hρ : 0 ≤ ρ)
    (hw : ∀ s, 0 < diam (range (V s)) → IsUtkinPoint ρ (V s) (w s) ∧ i s ∈ farSet ρ (V s))
    (s₀ : ℕ) : diam (range (V (s₀ + (n + 1) * n / 2))) ≤ ρ * diam (range (V s₀)) :=
  h.diam_add_le hρ (fun s hs k ↦ (hw s hs).1.dist_le k) (fun s hs ↦ (hw s hs).2) s₀

/-- **Utkin's subdivision processes are exhaustive** ([HT, Proposition VII.6][HT]): for `ρ < 1`, the
diameters of a nested sequence as in
`ConvexAnalysis.Simplicial.IsNestedSeq.diam_add_le_of_isUtkinPoint` tend to `0`. Any real normed
space ([HT]: Euclidean space). -/
theorem IsNestedSeq.tendsto_diam_of_isUtkinPoint (h : IsNestedSeq V i w) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (hw : ∀ s, 0 < diam (range (V s)) → IsUtkinPoint ρ (V s) (w s) ∧ i s ∈ farSet ρ (V s)) :
    Tendsto (fun s ↦ diam (range (V s))) atTop (𝓝 0) :=
  tendsto_zero_of_forall_exists_le h.antitone_diam (fun _ ↦ diam_nonneg) hρ0 hρ1 fun t ↦
    ⟨_, h.diam_add_le_of_isUtkinPoint hρ0 hw t⟩

/-- The point of [HT, Example VII.2][HT] (Section VII.1.11): the average of the vertices of
`farSet ρ U`. -/
noncomputable def farCentroid (ρ : ℝ) (U : Fin (n + 1) → E) : E :=
  ∑ j, (if j ∈ farSet ρ U then ((farSet ρ U).card : ℝ)⁻¹ else 0) • U j

/-- **[HT, Example VII.2][HT]** (Section VII.1.11): on a simplex with `n + 1` vertices that is not a
point, the average of the vertices of `farSet ρ U` satisfies Utkin's conditions with
`ρ = 1 - 1 / (n + 1)`. The distance from the average to a vertex `U i` of `farSet ρ U` is at most
`(1 - 1 / |farSet ρ U|)` times the diameter, since the term of `U i` itself vanishes; HT's proof
bounds every term by `ρ δ(Z)` instead, which is not justified (two vertices of `I(Z)` may be a
diameter apart). -/
theorem isUtkinPoint_farCentroid {U : Fin (n + 1) → E} (hU : 0 < diam (range U)) :
    IsUtkinPoint (1 - 1 / (n + 1 : ℝ)) U (farCentroid (1 - 1 / (n + 1 : ℝ)) U) := by
  set ρ : ℝ := 1 - 1 / (n + 1 : ℝ) with hρ
  set I := farSet ρ U with hI
  have hρ1 : ρ < 1 := by
    rw [hρ]
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith
  have hIne : I.Nonempty := by
    obtain ⟨a, ha⟩ := exists_edgeMax_eq_diam U
    exact ⟨a, mem_farSet.2 (by rw [ha]; nlinarith)⟩
  have hcard : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.2 hIne
  set c : Fin (n + 1) → ℝ := fun j ↦ if j ∈ I then (I.card : ℝ)⁻¹ else 0 with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ by
    simp only [hc]
    split_ifs
    exacts [inv_nonneg.2 hcard.le, le_rfl]
  have hc1 : ∑ j, c j = 1 := by
    simp only [hc, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  refine ⟨c, hc0, hc1, rfl, fun j ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [hc]
    split_ifs with hj
    · exact iff_of_true (inv_pos.2 hcard) hj
    · exact iff_of_false (lt_irrefl 0) hj
  · -- `w - U i = ∑ c j • (U j - U i)`, and the term `j = i` vanishes
    set δ := diam (range U)
    have hw : farCentroid ρ U - U i = ∑ j, c j • (U j - U i) := by
      change ∑ j, c j • U j - U i = _
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc1, one_smul]
    have hd : ∀ j, ‖U j - U i‖ ≤ δ := fun j ↦ by
      rw [← dist_eq_norm]
      exact dist_le_diam_of_mem (finite_range U).isBounded (mem_range_self j) (mem_range_self i)
    have hnorm : ‖farCentroid ρ U - U i‖ ≤ ∑ j, c j * ‖U j - U i‖ := by
      rw [hw]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
      rw [norm_smul, Real.norm_of_nonneg (hc0 j)]
    have hsum : ∑ j, c j * ‖U j - U i‖ ≤ (1 - c i) * δ := by
      have hpos : ∀ j ∈ Finset.univ, 0 ≤ c j * (δ - ‖U j - U i‖) := fun j _ ↦
        mul_nonneg (hc0 j) (sub_nonneg.2 (hd j))
      have := Finset.single_le_sum hpos (Finset.mem_univ i)
      simp only [sub_self, norm_zero, sub_zero] at this
      have heq : ∑ j, c j * ‖U j - U i‖ = δ - ∑ j, c j * (δ - ‖U j - U i‖) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc1, one_mul]
        ring
      rw [heq]
      nlinarith
    have hi' : i ∈ I := hi
    have hci : c i = (I.card : ℝ)⁻¹ := by simp [hc, hi']
    have hIle : (I.card : ℝ) ≤ n + 1 := by
      exact_mod_cast (Finset.card_le_univ I).trans (by simp)
    have hfrac : 1 - c i ≤ ρ := by
      rw [hci, hρ, one_div]
      have : (n + 1 : ℝ)⁻¹ ≤ (I.card : ℝ)⁻¹ := inv_anti₀ hcard hIle
      linarith
    rw [dist_eq_norm]
    exact hnorm.trans (hsum.trans (mul_le_mul_of_nonneg_right hfrac diam_nonneg))

end Nested

/-! ### Bisection and eccentricity: [HT, Corollary VII.3] -/

section Bisection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {V : ℕ → Fin (n + 1) → E} {i : ℕ → Fin (n + 1)} {w : ℕ → E} {ρ : ℝ}

/-- `IsBisectionStep U k x`: the point `x` is the midpoint of a longest edge of the simplex `U` that
has the vertex `U k` as an endpoint, so that replacing `U k` by `x` is a bisection. -/
def IsBisectionStep (U : Fin (n + 1) → E) (k : Fin (n + 1)) (x : E) : Prop :=
  ∃ j, dist (U k) (U j) = diam (range U) ∧ x = midpoint ℝ (U k) (U j)

/-- A bisection step replaces an endpoint of a longest edge. -/
theorem IsBisectionStep.diam_le_edgeMax {U : Fin (n + 1) → E} {k : Fin (n + 1)} {x : E}
    (h : IsBisectionStep U k x) : diam (range U) ≤ edgeMax U k := by
  obtain ⟨j, hj, -⟩ := h
  exact hj ▸ dist_le_edgeMax U k j

/-- The midpoint of a longest edge has eccentricity at most `√3 / 2`
([HT, Lemma VII.1][HT]). -/
theorem IsBisectionStep.dist_le {U : Fin (n + 1) → E} {k : Fin (n + 1)} {x : E}
    (h : IsBisectionStep U k x) (j : Fin (n + 1)) : dist x (U j) ≤ √3 / 2 * diam (range U) := by
  obtain ⟨l, hl, rfl⟩ := h
  exact dist_midpoint_longestEdge_le hl (subset_convexHull ℝ _ (mem_range_self j))

/-- **[HT, Corollary VII.3][HT] with a rate**: in an inner product space, if every step is a
bisection or replaces a vertex by a point of eccentricity at most `ρ` (within `ρ` times the
diameter of every vertex), and in `[t, t')` there are at least `n` bisections, then the diameter
drops by the factor `max ρ (√3 / 2)`. -/
theorem IsNestedSeq.diam_le_of_card_le_of_isBisectionStep (h : IsNestedSeq V i w) (hρ : 0 ≤ ρ)
    (hstep : ∀ s, IsBisectionStep (V s) (i s) (w s) ∨
      ∀ k, dist (w s) (V s k) ≤ ρ * diam (range (V s)))
    {t t' : ℕ} {B : Finset ℕ} (hB : ∀ s ∈ B, t ≤ s ∧ s < t') (hcard : n ≤ B.card)
    (hbis : ∀ s ∈ B, IsBisectionStep (V s) (i s) (w s)) :
    diam (range (V t')) ≤ max ρ (√3 / 2) * diam (range (V t)) := by
  refine h.diam_le_of_card_le (le_max_of_le_left hρ) (fun s k ↦ ?_) hB hcard
    fun s hs ↦ (hbis s hs).diam_le_edgeMax
  rcases hstep s with hb | hρs
  · exact (hb.dist_le k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) diam_nonneg)
  · exact (hρs k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) diam_nonneg)

/-- **[HT, Corollary VII.3][HT]**: in an inner product space, a nested sequence of simplices in
which every step is a bisection or a subdivision with respect to a point of eccentricity at most
`ρ < 1`, with infinitely many bisections, is exhaustive: the diameters tend to `0`. HT state it for
cones; their sections are the simplices here. -/
theorem IsNestedSeq.tendsto_diam_of_isBisectionStep (h : IsNestedSeq V i w) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (hstep : ∀ s, IsBisectionStep (V s) (i s) (w s) ∨
      ∀ k, dist (w s) (V s k) ≤ ρ * diam (range (V s)))
    (hbis : ∃ᶠ s in atTop, IsBisectionStep (V s) (i s) (w s)) :
    Tendsto (fun s ↦ diam (range (V s))) atTop (𝓝 0) := by
  have h3 : √3 / 2 < 1 := by
    rw [div_lt_one two_pos, Real.sqrt_lt' two_pos]
    norm_num
  refine h.tendsto_diam (le_max_of_le_left hρ0) (max_lt hρ1 h3) (fun s k ↦ ?_)
    (hbis.mono fun s hs ↦ hs.diam_le_edgeMax)
  rcases hstep s with hb | hρs
  · exact (hb.dist_le k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) diam_nonneg)
  · exact (hρs k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) diam_nonneg)

end Bisection

/-! ### The subdivision of the exact simplicial algorithm -/

section DBisection

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {m n : ℕ}

/-- An affine function of a convex combination is the convex combination of its values. -/
theorem affineMap_sum_smul {ι : Type*} [Fintype ι] (g : E →ᵃ[ℝ] ℝ) {c : ι → ℝ}
    (hc : ∑ i, c i = 1) (U : ι → E) : g (∑ i, c i • U i) = ∑ i, c i * g (U i) := by
  have hlin : ∀ x, g.linear x = g x - g 0 := fun x ↦ by simpa using g.linear_apply_vsub x 0
  have h1 : g (∑ i, c i • U i) = g.linear (∑ i, c i • U i) + g 0 := by rw [hlin]; ring
  rw [h1, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp only [hlin, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc, one_mul]
  ring

/-- `IsTrivialRow g U`: the affine function `g` has no two values of opposite signs at the
vertices `U p` (one row of [HT, Definition VII.6][HT], (28)). -/
def IsTrivialRow (g : E →ᵃ[ℝ] ℝ) (U : Fin (n + 1) → E) : Prop :=
  ∀ p q, 0 ≤ g (U p) * g (U q)

/-- `IsTrivial g U`: the simplex with vertices `U` is **trivial** with respect to the system
`g i x ≥ 0` ([HT, Definition VII.6][HT]): no constraint takes values of opposite signs at two
vertices. -/
def IsTrivial (g : Fin m → E →ᵃ[ℝ] ℝ) (U : Fin (n + 1) → E) : Prop :=
  ∀ i, IsTrivialRow (g i) U

/-- `IsTestIndex g U s`: `s` is the **test index** of the simplex `U` ([HT, Section VII.3.1][HT]):
the first constraint that takes values of opposite signs at two vertices. -/
def IsTestIndex (g : Fin m → E →ᵃ[ℝ] ℝ) (U : Fin (n + 1) → E) (s : Fin m) : Prop :=
  (∀ i < s, IsTrivialRow (g i) U) ∧ ¬ IsTrivialRow (g s) U

/-- The number of vertices at which the affine function `g` vanishes. -/
noncomputable def zeroCount (g : E →ᵃ[ℝ] ℝ) (U : Fin (n + 1) → E) : ℕ :=
  (Finset.univ.filter fun j ↦ g (U j) = 0).card

/-- HT's function `ρ(M) = s + #{j : g_s(uʲ) = 0}` of [HT, Section VII.3.1][HT], with the test
index counted from `1` as in [HT]. It need not increase under `D`-bisection
(`ConvexAnalysis.Simplicial.exists_htPotential_lt`). -/
noncomputable def htPotential (g : Fin m → E →ᵃ[ℝ] ℝ) (U : Fin (n + 1) → E) (s : Fin m) : ℕ :=
  (s : ℕ) + 1 + zeroCount (g s) U

/-- A lexicographic potential that does increase under `D`-bisection: the test index weighted by
`n + 2`, plus the number of vertices at which the test constraint vanishes (at most `n + 1`). -/
noncomputable def dPotential (g : Fin m → E →ᵃ[ℝ] ℝ) (U : Fin (n + 1) → E) (s : Fin m) : ℕ :=
  (n + 2) * s + zeroCount (g s) U

/-- `IsDBisection g U U'`: the simplex `U'` arises from `U` by a **`D`-bisection**
([HT, Section VII.3.1][HT]): for the test index `s` of `U` and two vertices `U p`, `U q` at which
`g s` has opposite signs, `v` is the zero of `g s` on the edge `[U p, U q]`, and `U'` replaces
`U p` or `U q` by `v`. -/
def IsDBisection (g : Fin m → E →ᵃ[ℝ] ℝ) (U U' : Fin (n + 1) → E) : Prop :=
  ∃ s p q v, IsTestIndex g U s ∧ g s (U p) * g s (U q) < 0 ∧ v ∈ segment ℝ (U p) (U q) ∧
    g s v = 0 ∧ (U' = update U p v ∨ U' = update U q v)

variable {g : Fin m → E →ᵃ[ℝ] ℝ} {U U' : Fin (n + 1) → E} {s s' : Fin m}

/-- A row is trivial if and only if the values at the vertices are all nonnegative or all
nonpositive. -/
theorem isTrivialRow_iff {h : E →ᵃ[ℝ] ℝ} :
    IsTrivialRow h U ↔ (∀ j, 0 ≤ h (U j)) ∨ ∀ j, h (U j) ≤ 0 := by
  constructor
  · intro hU
    by_contra! hcon
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := hcon
    have := hU j k
    nlinarith
  · rintro (hU | hU) p q
    · exact mul_nonneg (hU p) (hU q)
    · exact mul_nonneg_of_nonpos_of_nonpos (hU p) (hU q)

/-- A trivial row stays trivial when a vertex is replaced by a point of the simplex. -/
theorem IsTrivialRow.update {h : E →ᵃ[ℝ] ℝ} (hU : IsTrivialRow h U) {v : E}
    (hv : v ∈ convexHull ℝ (range U)) (p : Fin (n + 1)) : IsTrivialRow h (update U p v) := by
  rw [isTrivialRow_iff] at hU ⊢
  rcases hU with hU | hU
  · have hv' : v ∈ h ⁻¹' Ici 0 := convexHull_min (range_subset_iff.2 hU)
      ((convex_Ici 0).affine_preimage h) hv
    refine Or.inl fun j ↦ ?_
    rcases eq_or_ne j p with rfl | hj
    · rw [update_self]; exact hv'
    · rw [update_of_ne hj]; exact hU j
  · have hv' : v ∈ h ⁻¹' Iic 0 := convexHull_min (range_subset_iff.2 hU)
      ((convex_Iic 0).affine_preimage h) hv
    refine Or.inr fun j ↦ ?_
    rcases eq_or_ne j p with rfl | hj
    · rw [update_self]; exact hv'
    · rw [update_of_ne hj]; exact hU j

/-- A simplex is trivial or has a test index. -/
theorem isTrivial_or_exists_isTestIndex (g : Fin m → E →ᵃ[ℝ] ℝ) (U : Fin (n + 1) → E) :
    IsTrivial g U ∨ ∃ s, IsTestIndex g U s := by
  classical
  by_cases h : IsTrivial g U
  · exact Or.inl h
  have hne : (Finset.univ.filter fun i ↦ ¬ IsTrivialRow (g i) U).Nonempty := by
    unfold IsTrivial at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  refine Or.inr ⟨_, fun i hi ↦ ?_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2⟩
  by_contra hcon
  exact absurd (Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩)) (not_le.2 hi)

/-- The test index is unique. -/
theorem IsTestIndex.unique (hs : IsTestIndex g U s) (hs' : IsTestIndex g U s') : s = s' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hs.2 (hs'.1 s hlt)
  · exact hs'.2 (hs.1 s' hlt)

/-- A simplex with a test index is not trivial. -/
theorem IsTestIndex.not_isTrivial (hs : IsTestIndex g U s) : ¬ IsTrivial g U :=
  fun h ↦ hs.2 (h s)

/-- **[HT, Proposition VII.10][HT]**: if the simplex with vertices `U` is trivial for the
system `g i x ≥ 0`, its part in the feasible set `D = {x | ∀ i, 0 ≤ g i x}` is the convex hull of
the vertices in `D`, a face of the simplex. Any real vector space and any finite system of affine
inequalities ([HT]: a polytope in `ℝⁿ₊`, the nonnegativity constraints being part of the system
here). -/
theorem IsTrivial.convexHull_inter_eq (hU : IsTrivial g U) :
    convexHull ℝ (range U) ∩ {x | ∀ i, 0 ≤ g i x} =
      convexHull ℝ (range U ∩ {x | ∀ i, 0 ≤ g i x}) := by
  have hDc : Convex ℝ {x | ∀ i, 0 ≤ g i x} := by
    have : {x | ∀ i, 0 ≤ g i x} = ⋂ i, g i ⁻¹' Ici 0 := by ext; simp
    rw [this]
    exact convex_iInter fun i ↦ (convex_Ici 0).affine_preimage (g i)
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_min inter_subset_right hDc))
  rintro x ⟨hx, hxD⟩
  classical
  obtain ⟨c, hc0, hc1, rfl⟩ := mem_convexHull_range_iff_exists_sum_smul.1 hx
  -- every vertex with positive weight is feasible
  have hpos : ∀ j, 0 < c j → U j ∈ {x | ∀ i, 0 ≤ g i x} := by
    intro j hj i
    rcases isTrivialRow_iff.1 (hU i) with hi | hi
    · exact hi j
    · have hsum := hxD i
      rw [affineMap_sum_smul (g i) hc1] at hsum
      have hle : ∀ k ∈ Finset.univ, c k * g i (U k) ≤ 0 := fun k _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hc0 k) (hi k)
      have hrest : ∑ k ∈ Finset.univ.erase j, c k * g i (U k) ≤ 0 :=
        Finset.sum_nonpos fun k hk ↦ hle k (Finset.mem_of_mem_erase hk)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
      exact (mul_nonneg_iff_of_pos_left hj).1 (by linarith)
  have hsum : ∑ j, c j • U j = ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < c j), c j • U j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · rw [le_antisymm (not_lt.1 hj) (hc0 j), zero_smul]
  rw [hsum]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hc0 j) ?_ fun j hj ↦
    subset_convexHull ℝ _ ⟨mem_range_self j, hpos j (Finset.mem_filter.1 hj).2⟩
  rw [← hc1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rfl
  · exact (le_antisymm (not_lt.1 hj) (hc0 j)).symm

/-- The **corrected [HT, Proposition VII.11][HT]**, one step: if `s` is the test index of `U`, the
vertex `U p` has `g s (U p) ≠ 0`, and `v` is a point of the simplex with `g s v = 0`, then the test
index `s'` of `update U p v` is at least `s`, and `g s` vanishes at more vertices of
`update U p v` than of `U`. -/
theorem IsTestIndex.le_and_zeroCount_lt (hs : IsTestIndex g U s) {p : Fin (n + 1)} {v : E}
    (hv : v ∈ convexHull ℝ (range U)) (hp : g s (U p) ≠ 0) (hv0 : g s v = 0)
    (hs' : IsTestIndex g (update U p v) s') :
    s ≤ s' ∧ zeroCount (g s) U < zeroCount (g s) (update U p v) := by
  classical
  refine ⟨not_lt.1 fun hlt ↦ hs'.2 ((hs.1 s' hlt).update hv p), ?_⟩
  unfold zeroCount
  have heq : (Finset.univ.filter fun j ↦ g s (update U p v j) = 0) =
      insert p (Finset.univ.filter fun j ↦ g s (U j) = 0) := by
    ext j
    rcases eq_or_ne j p with rfl | hj
    · simp [hv0]
    · simp [hj]
  rw [heq, Finset.card_insert_of_notMem (by simp [hp])]
  exact Nat.lt_succ_self _

/-- The potential `ConvexAnalysis.Simplicial.dPotential` increases strictly when the test index
increases, or stays and the test constraint vanishes at more vertices. -/
theorem dPotential_lt (h : s < s' ∨ (s = s' ∧ zeroCount (g s) U < zeroCount (g s') U')) :
    dPotential g U s < dPotential g U' s' := by
  unfold dPotential
  rcases h with hlt | ⟨rfl, hlt⟩
  · have h1 : zeroCount (g s) U ≤ n + 1 :=
      (Finset.card_le_univ _).trans (by simp)
    have h2 : (n + 2) * ((s : ℕ) + 1) ≤ (n + 2) * s' := Nat.mul_le_mul_left _ hlt
    rw [mul_add, mul_one] at h2
    omega
  · omega

/-- The potential `ConvexAnalysis.Simplicial.dPotential` is less than `(n + 2) m`. -/
theorem dPotential_lt_mul (hs : IsTestIndex g U s) : dPotential g U s < (n + 2) * m := by
  classical
  unfold dPotential
  obtain ⟨p, q, hpq⟩ : ∃ p q, g s (U p) * g s (U q) < 0 := by
    have := hs.2
    unfold IsTrivialRow at this
    push Not at this
    exact this
  have hp : g s (U p) ≠ 0 := fun h ↦ by rw [h, zero_mul] at hpq; exact lt_irrefl 0 hpq
  have h1 : zeroCount (g s) U ≤ n + 1 :=
    (Finset.card_le_univ _).trans (by simp)
  have h1' : zeroCount (g s) U < n + 2 := by omega
  have h2 : (n + 2) * ((s : ℕ) + 1) ≤ (n + 2) * m := Nat.mul_le_mul_left _ s.isLt
  rw [mul_add, mul_one] at h2
  omega

/-- **[HT, Proposition VII.11][HT], corrected**: under a `D`-bisection, the pair (test index,
number of vertices at which the test constraint vanishes) increases lexicographically. HT's claim
that `ρ(M) = s + #{j : g_s(uʲ) = 0}` increases is false
(`ConvexAnalysis.Simplicial.exists_htPotential_lt`): its proof treats only the case of an
unchanged test index. -/
theorem IsDBisection.lt_or_eq_and_lt (h : IsDBisection g U U') (hs : IsTestIndex g U s)
    (hs' : IsTestIndex g U' s') :
    s < s' ∨ (s = s' ∧ zeroCount (g s) U < zeroCount (g s') U') := by
  obtain ⟨s₀, p, q, v, hs₀, hpq, hv, hv0, hU'⟩ := h
  obtain rfl := hs₀.unique hs
  have hp : g s₀ (U p) ≠ 0 := fun h ↦ by rw [h, zero_mul] at hpq; exact lt_irrefl 0 hpq
  have hq : g s₀ (U q) ≠ 0 := fun h ↦ by rw [h, mul_zero] at hpq; exact lt_irrefl 0 hpq
  have hvU : v ∈ convexHull ℝ (range U) :=
    segment_subset_convexHull (mem_range_self p) (mem_range_self q) hv
  have key : s₀ ≤ s' ∧ zeroCount (g s₀) U < zeroCount (g s₀) U' := by
    rcases hU' with rfl | rfl
    · exact hs₀.le_and_zeroCount_lt hvU hp hv0 hs'
    · exact hs₀.le_and_zeroCount_lt hvU hq hv0 hs'
  rcases key.1.lt_or_eq with hlt | rfl
  · exact Or.inl hlt
  · exact Or.inr ⟨rfl, key.2⟩

/-- Under a `D`-bisection, the potential `ConvexAnalysis.Simplicial.dPotential` increases. -/
theorem IsDBisection.dPotential_lt (h : IsDBisection g U U') (hs : IsTestIndex g U s)
    (hs' : IsTestIndex g U' s') : dPotential g U s < dPotential g U' s' :=
  Simplicial.dPotential_lt (h.lt_or_eq_and_lt hs hs')

/-- A `D`-bisection starts from a simplex with a test index. -/
theorem IsDBisection.exists_isTestIndex (h : IsDBisection g U U') : ∃ s, IsTestIndex g U s := by
  obtain ⟨s, -, -, -, hs, -⟩ := h
  exact ⟨s, hs⟩

/-- **[HT, Corollary VII.6][HT]** with a bound: a sequence of `N` successive `D`-bisections of a
simplex with `n + 1` vertices for a system of `m` affine inequalities has `N ≤ (n + 2) m`. -/
theorem length_le_of_isDBisection {U : ℕ → Fin (n + 1) → E} {N : ℕ}
    (h : ∀ k < N, IsDBisection g (U k) (U (k + 1))) : N ≤ (n + 2) * m := by
  have key : ∀ k < N, ∀ s, IsTestIndex g (U k) s → k ≤ dPotential g (U k) s := by
    intro k
    induction k with
    | zero => exact fun _ _ _ ↦ Nat.zero_le _
    | succ k ih =>
      intro hk s hs
      obtain ⟨s₀, hs₀⟩ := (h k (by omega)).exists_isTestIndex
      have := (h k (by omega)).dPotential_lt hs₀ hs
      have := ih (by omega) s₀ hs₀
      omega
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨s, hs⟩ := (h (N - 1) (by omega)).exists_isTestIndex
  have h1 := key (N - 1) (by omega) s hs
  have h2 := dPotential_lt_mul hs
  omega

/-- **[HT, Corollary VII.6][HT]**: every sequence of successive `D`-bisections is finite. -/
theorem not_forall_isDBisection (U : ℕ → Fin (n + 1) → E) :
    ¬ ∀ k, IsDBisection g (U k) (U (k + 1)) := fun h ↦
  absurd (length_le_of_isDBisection (N := (n + 2) * m + 1) fun k _ ↦ h k) (by omega)

/-- On an edge where the affine function `h` takes values of opposite signs, it has a zero. -/
theorem exists_mem_segment_apply_eq_zero {h : E →ᵃ[ℝ] ℝ} {x y : E} (hxy : h x * h y < 0) :
    ∃ v ∈ segment ℝ x y, h v = 0 := by
  have hne : h x - h y ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0] at hxy
    nlinarith
  set t := h x / (h x - h y) with ht
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hx : h x < 0 := by nlinarith
      constructor
      · exact div_nonneg_of_nonpos hx.le hlt.le
      · rw [div_le_one_of_neg hlt]; nlinarith
    · have hx : 0 < h x := by nlinarith
      constructor
      · exact div_nonneg hx.le hlt.le
      · rw [div_le_one hlt]; nlinarith
  refine ⟨AffineMap.lineMap x y t, segment_eq_image_lineMap ℝ x y ▸ ⟨t, ht01, rfl⟩, ?_⟩
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul, ht]
  field_simp
  ring

/-- A simplex obtained by replacing a vertex by a point of the simplex lies in the simplex. -/
theorem convexHull_update_subset {v : E} (hv : v ∈ convexHull ℝ (range U)) (p : Fin (n + 1)) :
    convexHull ℝ (range (update U p v)) ⊆ convexHull ℝ (range U) := by
  refine convexHull_min (range_subset_iff.2 fun j ↦ ?_) (convex_convexHull ℝ _)
  rcases eq_or_ne j p with rfl | hj
  · rw [update_self]; exact hv
  · rw [update_of_ne hj]; exact subset_convexHull ℝ _ (mem_range_self j)

/-- The two simplices of a bisection at a point `v` of the edge `[U p, U q]` cover the simplex
(the first assertion of [HT, Proposition VII.11][HT]; a radial subdivision). -/
theorem convexHull_eq_union_update {p q : Fin (n + 1)} (hpq : p ≠ q) {v : E}
    (hv : v ∈ segment ℝ (U p) (U q)) :
    convexHull ℝ (range U) =
      convexHull ℝ (range (update U p v)) ∪ convexHull ℝ (range (update U q v)) := by
  have hvU : v ∈ convexHull ℝ (range U) :=
    segment_subset_convexHull (mem_range_self p) (mem_range_self q) hv
  refine Subset.antisymm ?_ (union_subset (convexHull_update_subset hvU p)
    (convexHull_update_subset hvU q))
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
  set c : Fin (n + 1) → ℝ := fun j ↦ (if j = p then a else 0) + if j = q then b else 0 with hc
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

/-- **[HT, Corollary VII.7][HT]**: every simplex is the union of finitely many trivial
subsimplices, each obtained from it by finitely many successive `D`-bisections. -/
theorem exists_finset_isTrivial (g : Fin m → E →ᵃ[ℝ] ℝ) (U : Fin (n + 1) → E) :
    ∃ F : Finset (Fin (n + 1) → E), (∀ U' ∈ F, IsTrivial g U' ∧
      Relation.ReflTransGen (IsDBisection g) U U') ∧
      convexHull ℝ (range U) = ⋃ U' ∈ F, convexHull ℝ (range U') := by
  classical
  suffices ∀ N : ℕ, ∀ U : Fin (n + 1) → E,
      (∀ s, IsTestIndex g U s → (n + 2) * m ≤ N + dPotential g U s) →
      ∃ F : Finset (Fin (n + 1) → E), (∀ U' ∈ F, IsTrivial g U' ∧
        Relation.ReflTransGen (IsDBisection g) U U') ∧
        convexHull ℝ (range U) = ⋃ U' ∈ F, convexHull ℝ (range U') from
    this ((n + 2) * m) U fun _ _ ↦ Nat.le_add_right _ _
  intro N
  induction N with
  | zero =>
    intro U hU
    rcases isTrivial_or_exists_isTestIndex g U with htriv | ⟨s, hs⟩
    · exact ⟨{U}, by simpa using ⟨htriv, Relation.ReflTransGen.refl⟩, by simp⟩
    · exact absurd (hU s hs) (by have := dPotential_lt_mul hs; omega)
  | succ N ih =>
    intro U hU
    rcases isTrivial_or_exists_isTestIndex g U with htriv | ⟨s, hs⟩
    · exact ⟨{U}, by simpa using ⟨htriv, Relation.ReflTransGen.refl⟩, by simp⟩
    obtain ⟨p, q, hpq⟩ : ∃ p q, g s (U p) * g s (U q) < 0 := by
      have := hs.2
      unfold IsTrivialRow at this
      push Not at this
      exact this
    have hpq' : p ≠ q := by
      rintro rfl
      nlinarith [mul_self_nonneg (g s (U p))]
    obtain ⟨v, hv, hv0⟩ := exists_mem_segment_apply_eq_zero hpq
    have hchild : ∀ U' : Fin (n + 1) → E, (U' = update U p v ∨ U' = update U q v) →
        ∃ F : Finset (Fin (n + 1) → E), (∀ U'' ∈ F, IsTrivial g U'' ∧
          Relation.ReflTransGen (IsDBisection g) U U'') ∧
          convexHull ℝ (range U') = ⋃ U'' ∈ F, convexHull ℝ (range U'') := by
      intro U' hU'
      have hbis : IsDBisection g U U' := ⟨s, p, q, v, hs, hpq, hv, hv0, hU'⟩
      obtain ⟨F, hF, hcov⟩ := ih U' fun s' hs' ↦ by
        have := hbis.dPotential_lt hs hs'
        have := hU s hs
        omega
      exact ⟨F, fun U'' hU'' ↦ ⟨(hF U'' hU'').1, Relation.ReflTransGen.head hbis
        (hF U'' hU'').2⟩, hcov⟩
    obtain ⟨F₁, hF₁, hcov₁⟩ := hchild _ (Or.inl rfl)
    obtain ⟨F₂, hF₂, hcov₂⟩ := hchild _ (Or.inr rfl)
    refine ⟨F₁ ∪ F₂, fun U' hU' ↦ ?_, ?_⟩
    · rcases Finset.mem_union.1 hU' with h | h
      exacts [hF₁ U' h, hF₂ U' h]
    · rw [convexHull_eq_union_update hpq' hv, hcov₁, hcov₂]
      ext x
      simp only [mem_union, mem_iUnion, Finset.mem_union, exists_prop]
      constructor
      · rintro (⟨U', h, hx⟩ | ⟨U', h, hx⟩)
        exacts [⟨U', Or.inl h, hx⟩, ⟨U', Or.inr h, hx⟩]
      · rintro ⟨U', h | h, hx⟩
        exacts [Or.inl ⟨U', h, hx⟩, Or.inr ⟨U', h, hx⟩]

end DBisection

/-! ### The counterexample to [HT, Proposition VII.11] -/

section Counterexample

/-- The constraints of the counterexample to [HT, Proposition VII.11][HT] in `ℝ³`:
`x₁ - 1 ≥ 0`, `3/2 - x₂ ≥ 0`, `10 - x₁ ≥ 0`, `10 - x₃ ≥ 0` (coordinates numbered from `1`). -/
noncomputable def htCounterexampleG : Fin 4 → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := fun i ↦
  (![1, -1, -1, -1] i : ℝ) • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
    (![0, 1, 0, 2] i)).toAffineMap + AffineMap.const ℝ (Fin 3 → ℝ) (![-1, 3 / 2, 10, 10] i : ℝ)

/-- The vertices `u¹ = (2, 1, 1)`, `u² = (0, 1, 1)`, `u³ = (1, 2, 1)`, `u⁴ = (1, 1, 2)` of the
counterexample to [HT, Proposition VII.11][HT]. -/
def htCounterexampleU : Fin 4 → Fin 3 → ℝ :=
  ![![2, 1, 1], ![0, 1, 1], ![1, 2, 1], ![1, 1, 2]]

/-- The zero `v = (1, 1, 1)` of the first constraint on the edge `[u¹, u²]`. -/
def htCounterexampleV : Fin 3 → ℝ := ![1, 1, 1]

/-- **[HT, Proposition VII.11][HT] is false as stated**: for the simplex of `ℝ³` with vertices
`(2, 1, 1)`, `(0, 1, 1)`, `(1, 2, 1)`, `(1, 1, 2)` (in `ℝ³₊`, affinely independent) and the
polytope `x₁ ≥ 1`, `x₂ ≤ 3/2`, `x₁ ≤ 10`, `x₃ ≤ 10`, `x ≥ 0`, the test index is `1` (counted from
`1`; `0` here) with two zeros, so `ρ(M) = 3`; the `D`-bisection at `v = (1, 1, 1)` gives two
nontrivial simplices, both with test index `2` and no zero, so `ρ(Mᵥ) = 2 < ρ(M)`. The corrected
statement is `ConvexAnalysis.Simplicial.IsDBisection.lt_or_eq_and_lt`. -/
theorem exists_htPotential_lt :
    ∃ (g : Fin 4 → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (U : Fin 4 → Fin 3 → ℝ) (p q : Fin 4) (v : Fin 3 → ℝ),
      AffineIndependent ℝ U ∧ (∀ j k, 0 ≤ U j k) ∧ IsTestIndex g U 0 ∧
      g 0 (U p) * g 0 (U q) < 0 ∧ v ∈ segment ℝ (U p) (U q) ∧ g 0 v = 0 ∧
      IsTestIndex g (update U p v) 1 ∧ IsTestIndex g (update U q v) 1 ∧
      htPotential g (update U p v) 1 < htPotential g U 0 ∧
      htPotential g (update U q v) 1 < htPotential g U 0 := by
  have hg : ∀ i x, htCounterexampleG i x =
      (![1, -1, -1, -1] i : ℝ) * x (![0, 1, 0, 2] i) + (![-1, 3 / 2, 10, 10] i : ℝ) := by
    intro i x
    simp [htCounterexampleG]
  refine ⟨htCounterexampleG, htCounterexampleU, 0, 1, htCounterexampleV, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [affineIndependent_iff_of_fintype]
    intro w hw hwv i
    rw [Finset.univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero w _ hw 0,
      Finset.weightedVSubOfPoint_apply] at hwv
    simp only [vsub_eq_sub, sub_zero] at hwv
    have h0 := congrFun hwv 0
    have h1 := congrFun hwv 1
    have h2 := congrFun hwv 2
    simp [Fin.sum_univ_four, htCounterexampleU] at h0 h1 h2 hw
    fin_cases i <;> simp <;> linarith
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [htCounterexampleU]
  · refine ⟨fun i hi ↦ absurd hi (Fin.not_lt_zero i), fun h ↦ ?_⟩
    have := h 0 1
    simp [hg, htCounterexampleU] at this
  · simp [hg, htCounterexampleU]
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext k
    fin_cases k <;> simp [htCounterexampleU, htCounterexampleV] <;> norm_num
  · simp [hg, htCounterexampleV]
  all_goals
    have hU1 : update htCounterexampleU 0 htCounterexampleV =
        ![![1, 1, 1], ![0, 1, 1], ![1, 2, 1], ![1, 1, 2]] := by
      funext j k
      fin_cases j <;> fin_cases k <;> simp [htCounterexampleU, htCounterexampleV]
    have hU2 : update htCounterexampleU 1 htCounterexampleV =
        ![![2, 1, 1], ![1, 1, 1], ![1, 2, 1], ![1, 1, 2]] := by
      funext j k
      fin_cases j <;> fin_cases k <;> simp [htCounterexampleU, htCounterexampleV]
    have hz0 : zeroCount (htCounterexampleG 0) htCounterexampleU = 2 := by
      unfold zeroCount
      rw [show (Finset.univ.filter fun j ↦ htCounterexampleG 0 (htCounterexampleU j) = 0) =
          {2, 3} by
        ext j
        fin_cases j <;> norm_num [hg, htCounterexampleU]]
      rfl
    have hz1 : ∀ U : Fin 4 → Fin 3 → ℝ, (∀ j, U j 1 ≠ 3 / 2) →
        zeroCount (htCounterexampleG 1) U = 0 := by
      intro U hU
      unfold zeroCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      simp only [hg]
      have := hU j
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      intro h
      exact this (by linarith)
    have htest : ∀ U : Fin 4 → Fin 3 → ℝ, ((∀ j, 1 ≤ U j 0) ∨ ∀ j, U j 0 ≤ 1) → U 0 1 = 1 →
        U 2 1 = 2 → IsTestIndex htCounterexampleG U 1 := by
      intro U hU0 h01 h21
      refine ⟨fun i hi ↦ ?_, fun h ↦ ?_⟩
      · obtain rfl : i = 0 := Fin.ext (by simpa [Fin.lt_def] using hi)
        rw [isTrivialRow_iff]
        simp only [hg, Fin.isValue, Matrix.cons_val_zero]
        rcases hU0 with hU0 | hU0
        · exact Or.inl fun j ↦ by linarith [hU0 j]
        · exact Or.inr fun j ↦ by linarith [hU0 j]
      · have := h 0 2
        simp only [hg, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, h01, h21] at this
        norm_num at this
  · rw [hU1]
    refine htest _ (Or.inr fun j ↦ ?_) rfl rfl
    fin_cases j <;> simp
  · rw [hU2]
    refine htest _ (Or.inl fun j ↦ ?_) rfl rfl
    fin_cases j <;> simp
  · rw [hU1, htPotential, htPotential, hz0, hz1 _ (fun j ↦ by fin_cases j <;> norm_num)]
    norm_num
  · rw [hU2, htPotential, htPotential, hz0, hz1 _ (fun j ↦ by fin_cases j <;> norm_num)]
    norm_num

end Counterexample
end Simplicial

end ConvexAnalysis
