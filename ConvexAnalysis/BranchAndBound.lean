/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IntervalNewton
public import Mathlib.Data.Set.Finite.List

/-!
# Convergence of branch and bound

Branch and bound minimizes `f : X → ℝ` over a feasible set `D` by splitting a set that contains `D`
into smaller and smaller pieces. Every piece carries a lower bound for `f` on its feasible part,
and the piece with the least bound is split next (best-first selection). The values of `f` at the
feasible points found so far give the incumbent, an upper bound for the minimum, and a piece may
be deleted once none of its feasible points can beat the incumbent. The run stops when the
incumbent is within `ε` of the least bound. This file proves the convergence theory of Horst and
Tuy for this scheme [HT, Chapter IV] and applies it to Lipschitz functions on a box with
longest-edge bisection.

## Main definitions

* `ConvexAnalysis.IsSubdivision D S`: the sets `S p`, indexed by the nodes `p : List ι` of a
  finitely branching rooted tree (the children of `p` are the nodes `i :: p`), subdivide `D`.
* `ConvexAnalysis.IsExhaustive S`: every nested sequence of sets of the tree shrinks to a point.
* `ConvexAnalysis.IsLowerBound D f S β`: `β p ≤ f y` for all `y ∈ S p ∩ D`.
* `ConvexAnalysis.IsConsistent D f S β`, `ConvexAnalysis.IsConsistentOnPaths D f S β`: the gap
  between `f` and the bound tends to `0` along every sequence of nodes whose sets shrink (along
  nested sequences only, in the second form).
* `ConvexAnalysis.incumbent f x k`: the least of the values `f (x 0), …, f (x k)`.
* `ConvexAnalysis.IsBranchAndBound D f S β P sel x`: a **branch and bound run** with the
  partitions `P k`, the best-first selected nodes `sel k`, the evaluated feasible points `x k`,
  and deletion of nodes that cannot contain a point better than the incumbent.
* `ConvexAnalysis.bestFirstPartition β`, `ConvexAnalysis.bestFirstNode β`: the best-first run.
* `ConvexAnalysis.bisectionSet a b`: the tree of longest-edge bisections of the box `Icc a b`.
* `ConvexAnalysis.lipschitzBound f K a b`, `ConvexAnalysis.lipschitzNode f K a b`,
  `ConvexAnalysis.lipschitzPoint f K a b`: the **Lipschitz branch and bound method**: the bound
  `f c - K r` at the center `c` of a box of radius `r`, best-first selection, and evaluation at
  the centers.

## Main statements

For a run `h : IsBranchAndBound D f S β P sel x` on a subdivision `S` of `D`:

* `ConvexAnalysis.IsBranchAndBound.injective_sel`: no node is selected twice, so the depth of the
  selected nodes tends to infinity (`ConvexAnalysis.IsBranchAndBound.tendsto_length_sel`).
* `ConvexAnalysis.IsExhaustive.exists_forall_diam_lt`: by **Kőnig's lemma**
  (`ConvexAnalysis.exists_path_of_forall_exists_le_length`), an exhaustive subdivision shrinks
  uniformly in the depth.
* `ConvexAnalysis.IsBranchAndBound.bound_le`: the least bound `β (sel k)` is at most `min_D f`,
  and `ConvexAnalysis.IsBranchAndBound.incumbent_le_add_of_sub_le`: the **stopping test**
  `incumbent - β (sel k) ≤ ε` certifies that the incumbent is `ε`-optimal.
* `ConvexAnalysis.IsBranchAndBound.tendsto_bound`,
  `ConvexAnalysis.IsBranchAndBound.tendsto_incumbent`,
  `ConvexAnalysis.IsBranchAndBound.tendsto_apply`: **convergence of branch and bound**. For an
  exhaustive subdivision and consistent lower bounds, the least bounds and the incumbent values
  tend to `min_D f`, and so do the values at the evaluated points.
  `ConvexAnalysis.IsBranchAndBound.exists_isMinOn_and_tendsto` is the form for a lower
  semicontinuous `f` on a compact `D`.
* `ConvexAnalysis.IsBranchAndBound.isMinOn_of_mapClusterPt`: every cluster point of the evaluated
  points is a global minimizer.
* `ConvexAnalysis.IsBranchAndBound.exists_incumbent_sub_bound_le`: **finite termination**. For
  every `ε > 0`, the stopping test holds at a finite step, with an `ε`-optimal point.
* `ConvexAnalysis.IsBranchAndBound.tendsto_bound_of_isConsistentOnPaths`,
  `ConvexAnalysis.IsBranchAndBound.tendsto_incumbent_of_isConsistentOnPaths`: the same under the
  consistency of Horst and Tuy along nested sequences, for bounds that do not decrease from a
  node to its children (`ConvexAnalysis.IsBranchAndBound.monotone_bound`); Kőnig's lemma gives a
  nested sequence of selected nodes (`ConvexAnalysis.IsBranchAndBound.exists_nested_sel`).
* `ConvexAnalysis.isBranchAndBound_bestFirst`: the best-first run satisfies the hypotheses as soon
  as every node has a feasible point.
* `ConvexAnalysis.isLowerBound_and_isConsistent_of_mem_Icc`: **interval branch and bound**. The
  lower endpoints of an inclusion function whose width tends to `0` with the diameter are
  consistent lower bounds.

For `f` Lipschitz with constant `K` on a box `Icc a b` in `ι → ℝ`:

* `ConvexAnalysis.halveLongest_iterate_card_le`, `ConvexAnalysis.diam_bisectionSet_le`: `n`
  longest-edge bisections of a box in `n` dimensions halve its diameter, so the boxes at depth
  `n m` have diameter at most `‖b - a‖ / 2 ^ m`; hence `ConvexAnalysis.isExhaustive_bisectionSet`.
* `ConvexAnalysis.isLowerBound_lipschitzBound`, `ConvexAnalysis.isConsistent_lipschitzBound`,
  `ConvexAnalysis.isBranchAndBound_lipschitz`: the Lipschitz method is a branch and bound run
  with valid and consistent bounds.
* `ConvexAnalysis.exists_isMinOn_and_tendsto_lipschitz`,
  `ConvexAnalysis.monotone_lipschitzBound_lipschitzNode`: the lower bounds increase to `min f`
  and the incumbent values decrease to `min f`;
  `ConvexAnalysis.isMinOn_of_mapClusterPt_lipschitzPoint`: every cluster point of the evaluated
  centers is a global minimizer.
* `ConvexAnalysis.exists_lt_two_pow_incumbent_sub_lipschitzBound_le`,
  `ConvexAnalysis.exists_lt_incumbent_sub_lipschitzBound_le`: **iteration bound**. The stopping
  test with tolerance `ε` holds after fewer than `max 1 ((2 K ‖b - a‖ / ε) ^ n)` steps, `n` the
  dimension, and the incumbent is then `ε`-optimal.

## Implementation notes

* State of a run. The pieces are the nodes of the tree `List ι`, not sets: two nodes may carry the
  same set (for example a degenerate box), the depth of a node is its length, and each depth has
  finitely many nodes. The partition at step `k` is a finite set of nodes `P k`. The hypotheses of
  `ConvexAnalysis.IsBranchAndBound` describe one step of the algorithm: the selection, the
  evaluation, `P (k + 1) ⊆ (P k \ {sel k}) ∪ children (sel k)`, and the condition under which a
  candidate may be deleted. The invariants (the partitions are antichains, no node is selected
  twice, no feasible point is lost, the ancestors of selected nodes are selected) are proved from
  them. `ConvexAnalysis.isBranchAndBound_bestFirst` and `ConvexAnalysis.isBranchAndBound_lipschitz`
  construct runs, so the hypotheses are not contradictory.
* Deletion. A candidate `q` may be deleted at step `k` if `incumbent f x k < f y` for all
  `y ∈ S q ∩ D`; this covers deletion by bound (`incumbent < β q`) and by infeasibility
  (`S q ∩ D = ∅`). The inequality is strict, so that a minimizer is never deleted and the run never
  runs out of nodes; with the rule `β q ≥ incumbent` of [HT, Chapter IV], a run may end with an
  empty partition, and then the incumbent is optimal. Best-first selection never selects a node
  that the strict rule could delete, so deletion only saves memory.
* Feasible points. Every selected set must contain an evaluated feasible point `x k`. This is the
  setting in which infeasible pieces are recognized and deleted; for the box `D = Icc a b`, the
  centers serve. The incumbent is formed from the points `x k` only; an implementation that also
  evaluates other points has an incumbent between `min_D f` and `ConvexAnalysis.incumbent f x k`,
  which converges as well.
* Consistency. `ConvexAnalysis.IsConsistent` asks for the gap to vanish along every sequence of
  nodes whose diameters tend to `0`; the Lipschitz bound and inclusion functions satisfy it with a
  gap at most `K · diam`. Then the values at all evaluated points converge, and every cluster
  point of them is a minimizer. The weaker `ConvexAnalysis.IsConsistentOnPaths` of Horst and Tuy
  constrains the bounds along nested sequences only; then the theorems need bounds that do not
  decrease from a node to its children, which can always be arranged by taking the maximum with
  the bound of the parent (as `ConvexAnalysis.lipschitzBound` does).
* Diameters. Mathlib's `Metric.diam` is `0` for unbounded sets, so `ConvexAnalysis.IsSubdivision`
  requires a bounded root.
* Boxes. A box is given by its corners `B : (ι → ℝ) × (ι → ℝ)`, and `ι → ℝ` carries the sup norm,
  in which the diameter of `Icc a b` is `‖b - a‖` (`ConvexAnalysis.diam_Icc_eq_norm_sub`) and the
  Lipschitz constant `K` is taken. The longest edge is chosen by `Finset.exists_max_image`; the
  halving argument does not depend on how ties are broken. Both halves of a box have the same edge
  lengths, so the edge lengths depend only on the depth.
* Interval Newton. The exclusion test
  `ConvexAnalysis.not_isLocalMin_of_intervalNewton_inter_eq_empty` shows that a box contains no
  local minimizer of the objective; it does not show that no point of the box beats the
  incumbent, which the deletion rule here needs, and it misses minimizers on the boundary of `D`,
  which need not be local minimizers. It is therefore not used.
* Mathlib has no branch and bound, Lipschitz global optimization or interval global optimization,
  and no Mathlib pull request mentions branch and bound (searched on 2026-11-30); optlib and
  ReasBook have none either. Mathlib's Kőnig lemma (`exists_seq_covby_of_forall_covby_finite`) is
  stated for strongly atomic partial orders; the short direct proof for the tree of lists avoids an
  order instance on a type synonym of `List ι`.

## References

* [HT] R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*, 3rd ed., Springer,
  1996.
* R. Horst, P. M. Pardalos, N. V. Thoai, *Introduction to Global Optimization*, 2nd ed., Kluwer,
  2000.
* S. A. Piyavskii, *An algorithm for finding the absolute extremum of a function*, USSR Comput.
  Math. Math. Phys. 12 (1972), 57–67.
* B. O. Shubert, *A sequential method seeking the global maximum of a function*, SIAM J. Numer.
  Anal. 9 (1972), 379–388.
* S. Skelboe, *Computation of rational interval functions*, BIT 14 (1974), 87–95.
* H. Ratschek, J. Rokne, *New Computer Methods for Global Optimization*, Ellis Horwood, 1988.

## Tags

branch and bound, global optimization, exhaustive subdivision, consistent bounding, Lipschitz
optimization, bisection, interval branch and bound, Moore–Skelboe algorithm, Kőnig's lemma
-/

@[expose] public section

open Set Function Filter Topology Metric

namespace ConvexAnalysis

/-! ### The incumbent value -/

section Incumbent

variable {X : Type*} {f : X → ℝ} {x : ℕ → X} {j k : ℕ}

/-- The **incumbent value** after step `k`: the least of the values `f (x 0), …, f (x k)` at the
feasible points found so far. -/
noncomputable def incumbent (f : X → ℝ) (x : ℕ → X) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one fun j ↦ f (x j)

/-- The incumbent value is at most every value found so far. -/
theorem incumbent_le (h : j ≤ k) : incumbent f x k ≤ f (x j) :=
  Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le h))

/-- The incumbent value is attained at one of the points found so far, the incumbent point. -/
theorem exists_le_and_apply_eq_incumbent (f : X → ℝ) (x : ℕ → X) (k : ℕ) :
    ∃ j ≤ k, f (x j) = incumbent f x k := by
  obtain ⟨j, hj, hjk⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := k))
    fun j ↦ f (x j)
  exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), hjk.symm⟩

/-- The incumbent values decrease. -/
theorem antitone_incumbent (f : X → ℝ) (x : ℕ → X) : Antitone (incumbent f x) :=
  fun _ _ h ↦ Finset.inf'_mono _ (Finset.range_subset_range.2 (Nat.succ_le_succ h)) _

/-- The incumbent value is the value of `f` at a point of `D`, so it is at least the minimum. -/
theorem le_incumbent {D : Set X} {z : X} (hmin : IsMinOn f D z) (hx : ∀ k, x k ∈ D) (k : ℕ) :
    f z ≤ incumbent f x k := by
  obtain ⟨j, -, hj⟩ := exists_le_and_apply_eq_incumbent f x k
  exact hj ▸ hmin (hx j)

end Incumbent

/-! ### Branch and bound runs -/

section Run

variable {X : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The candidates for the partition after a branching step: the partition `P` without the
selected node `p`, and the children of `p`. -/
def candidates (P : Finset (List ι)) (p : List ι) : Finset (List ι) :=
  P.erase p ∪ Finset.univ.image (· :: p)

theorem mem_candidates {P : Finset (List ι)} {p q : List ι} :
    q ∈ candidates P p ↔ (q ≠ p ∧ q ∈ P) ∨ ∃ i, q = i :: p := by
  simp [candidates, eq_comm]

/-- `IsBranchAndBound D f S β P sel x`: a **branch and bound run** for minimizing `f` over `D`
on the subdivision tree `S` with the bounds `β`. At step `k`, the current partition is the finite
set of nodes `P k`, starting with the root, `P 0 = {[]}`. The run selects the node `sel k ∈ P k`
with the least bound (**best-first** or bound improving selection), evaluates `f` at a feasible
point `x k ∈ S (sel k) ∩ D`, and replaces `sel k` by its children. The next partition `P (k + 1)`
consists of candidates (`ConvexAnalysis.candidates`), and a candidate `q` may be deleted only if
no feasible point of `S q` is as good as the incumbent: `incumbent f x k < f y` for all
`y ∈ S q ∩ D`, for example because `incumbent f x k < β q`, or because `S q ∩ D = ∅`. -/
structure IsBranchAndBound (D : Set X) (f : X → ℝ) (S : List ι → Set X) (β : List ι → ℝ)
    (P : ℕ → Finset (List ι)) (sel : ℕ → List ι) (x : ℕ → X) : Prop where
  /-- The run starts with the root. -/
  part_zero : P 0 = {[]}
  /-- The selected node belongs to the current partition. -/
  sel_mem : ∀ k, sel k ∈ P k
  /-- Best-first selection: the selected node has the least bound. -/
  le_of_mem : ∀ k, ∀ q ∈ P k, β (sel k) ≤ β q
  /-- The evaluated point is a feasible point of the selected set. -/
  mem_sel : ∀ k, x k ∈ S (sel k) ∩ D
  /-- The selected node is replaced by its children. -/
  part_succ_subset : ∀ k, P (k + 1) ⊆ candidates (P k) (sel k)
  /-- A candidate is deleted only if none of its feasible points is as good as the incumbent. -/
  lt_of_notMem : ∀ k, ∀ q ∈ candidates (P k) (sel k), q ∉ P (k + 1) →
    ∀ y ∈ S q ∩ D, incumbent f x k < f y

variable {D : Set X} {f : X → ℝ} {S : List ι → Set X} {β : List ι → ℝ}
  {P : ℕ → Finset (List ι)} {sel : ℕ → List ι} {x : ℕ → X}

namespace IsBranchAndBound

/-- The partitions of a run are antichains for the descendant relation, and a node selected
earlier is never a descendant of a node of a later partition. -/
private theorem suffix_invariant (h : IsBranchAndBound D f S β P sel x) (k : ℕ) :
    (∀ p ∈ P k, ∀ q ∈ P k, p <:+ q → p = q) ∧ ∀ j < k, ∀ q ∈ P k, ¬q <:+ sel j := by
  induction k with
  | zero => simp [h.part_zero]
  | succ k ih =>
    obtain ⟨hA, hB⟩ := ih
    have hsel := h.sel_mem k
    have hmem : ∀ q ∈ P (k + 1), (q ≠ sel k ∧ q ∈ P k) ∨ ∃ i, q = i :: sel k :=
      fun q hq ↦ mem_candidates.1 (h.part_succ_subset k hq)
    have hchild : ∀ i, ∀ j < k + 1, ¬(i :: sel k) <:+ sel j := by
      intro i j hj hsuf
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hB j hj _ hsel ((List.suffix_cons i (sel k)).trans hsuf)
      · exact absurd hsuf.length_le (by simp)
    refine ⟨fun p hp q hq hpq ↦ ?_, fun j hj q hq hqj ↦ ?_⟩
    · rcases hmem p hp with ⟨hpne, hp⟩ | ⟨i, rfl⟩ <;>
        rcases hmem q hq with ⟨hqne, hq⟩ | ⟨i', rfl⟩
      · exact hA p hp q hq hpq
      · rcases List.suffix_cons_iff.1 hpq with h' | h'
        · exact h'
        · exact absurd (hA p hp _ hsel h') hpne
      · exact absurd (hA _ hsel q hq ((List.suffix_cons i _).trans hpq)).symm hqne
      · exact hpq.eq_of_length (by simp)
    · rcases hmem q hq with ⟨hqne, hq⟩ | ⟨i, rfl⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hB j hj q hq hqj
        · exact hqne (hA q hq _ hsel hqj)
      · exact hchild i j hj hqj

/-- A run never selects the same node twice. -/
theorem injective_sel (h : IsBranchAndBound D f S β P sel x) : Injective sel := by
  intro j k hjk
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (h.suffix_invariant k).2 j hlt _ (h.sel_mem k) (hjk ▸ List.suffix_refl _)
  · exact (h.suffix_invariant j).2 k hlt _ (h.sel_mem j) (hjk ▸ List.suffix_refl _)

/-- The depth of the selected nodes tends to infinity. -/
theorem tendsto_length_sel (h : IsBranchAndBound D f S β P sel x) :
    Tendsto (fun k ↦ (sel k).length) atTop atTop := by
  have h1 : Tendsto sel atTop cofinite := Nat.cofinite_eq_atTop ▸ h.injective_sel.tendsto_cofinite
  have h2 : Tendsto List.length (cofinite : Filter (List ι)) atTop :=
    tendsto_atTop.2 fun d ↦ eventually_cofinite.2 (by simpa using List.finite_length_lt ι d)
  exact h2.comp h1

/-- Every node of a partition other than the root is a child of a node selected earlier. -/
theorem eq_nil_or_exists_eq_cons_sel (h : IsBranchAndBound D f S β P sel x) {k : ℕ}
    {q : List ι} (hq : q ∈ P k) : q = [] ∨ ∃ i, ∃ j < k, q = i :: sel j := by
  induction k generalizing q with
  | zero =>
    rw [h.part_zero, Finset.mem_singleton] at hq
    exact Or.inl hq
  | succ k ih =>
    rcases mem_candidates.1 (h.part_succ_subset k hq) with ⟨-, hq⟩ | ⟨i, rfl⟩
    · rcases ih hq with h0 | ⟨i, j, hj, rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, j, hj.trans k.lt_succ_self, rfl⟩
    · exact Or.inr ⟨i, k, k.lt_succ_self, rfl⟩

/-- The ancestors of selected nodes are selected. -/
theorem mem_range_sel_of_append_mem (h : IsBranchAndBound D f S β P sel x) {t p : List ι}
    (hp : t ++ p ∈ range sel) : p ∈ range sel := by
  induction t with
  | nil => simpa using hp
  | cons i t ih =>
    obtain ⟨k, hk⟩ := hp
    rcases h.eq_nil_or_exists_eq_cons_sel (hk ▸ h.sel_mem k) with h0 | ⟨i', j, -, hj⟩
    · simp at h0
    · rw [List.cons_append] at hj
      exact ih ⟨j, (List.cons.inj hj).2.symm⟩

/-- If the bounds do not decrease from a node to its children, then the bounds of the selected
nodes increase. -/
theorem monotone_bound (h : IsBranchAndBound D f S β P sel x)
    (hmono : ∀ p i, β p ≤ β (i :: p)) : Monotone fun k ↦ β (sel k) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases mem_candidates.1 (h.part_succ_subset k (h.sel_mem (k + 1))) with ⟨-, hq⟩ | ⟨i, hi⟩
  · exact h.le_of_mem k _ hq
  · rw [hi]
    exact hmono _ i

end IsBranchAndBound

/-- A node of `P` with the least bound `β`, if `P` is nonempty (and `[]` otherwise). -/
noncomputable def argminBound (β : List ι → ℝ) (P : Finset (List ι)) : List ι :=
  if h : P.Nonempty then (P.exists_min_image β h).choose else []

omit [Fintype ι] [DecidableEq ι] in
theorem argminBound_mem {β : List ι → ℝ} {P : Finset (List ι)} (h : P.Nonempty) :
    argminBound β P ∈ P := by
  simp only [argminBound, h, ↓reduceDIte]
  exact (P.exists_min_image β h).choose_spec.1

omit [Fintype ι] [DecidableEq ι] in
theorem argminBound_le {β : List ι → ℝ} {P : Finset (List ι)} {q : List ι} (hq : q ∈ P) :
    β (argminBound β P) ≤ β q := by
  have h : P.Nonempty := ⟨q, hq⟩
  simp only [argminBound, h, ↓reduceDIte]
  exact (P.exists_min_image β h).choose_spec.2 q hq

/-- The partitions of the **best-first** branch and bound run without deletion: start with the
root, and replace a node with the least bound by its children at every step. -/
noncomputable def bestFirstPartition (β : List ι → ℝ) : ℕ → Finset (List ι)
  | 0 => {[]}
  | k + 1 => candidates (bestFirstPartition β k) (argminBound β (bestFirstPartition β k))

/-- The node selected at step `k` of the best-first run. -/
noncomputable def bestFirstNode (β : List ι → ℝ) (k : ℕ) : List ι :=
  argminBound β (bestFirstPartition β k)

theorem nonempty_bestFirstPartition [Nonempty ι] (β : List ι → ℝ) (k : ℕ) :
    (bestFirstPartition β k).Nonempty := by
  cases k with
  | zero => exact Finset.singleton_nonempty _
  | succ k =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i :: _, mem_candidates.2 (Or.inr ⟨i, rfl⟩)⟩

/-- The best-first run is a branch and bound run as soon as every node has a feasible point
`pt p ∈ S p ∩ D`, at which `f` is evaluated. So the hypotheses of the convergence theorems can be
met. -/
theorem isBranchAndBound_bestFirst [Nonempty ι] {pt : List ι → X} (hpt : ∀ p, pt p ∈ S p ∩ D) :
    IsBranchAndBound D f S β (bestFirstPartition β) (bestFirstNode β)
      fun k ↦ pt (bestFirstNode β k) where
  part_zero := rfl
  sel_mem k := argminBound_mem (nonempty_bestFirstPartition β k)
  le_of_mem _ _ hq := argminBound_le hq
  mem_sel _ := hpt _
  part_succ_subset _ := subset_rfl
  lt_of_notMem _ _ hq hnq := absurd hq hnq

end Run

/-! ### Subdivision trees and bounds -/

section Tree

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*}

/-- `IsSubdivision D S`: the sets `S p` form a **subdivision tree** of the feasible set `D`. The
nodes are the lists `p : List ι`, the root is `[]`, and the children of `p` are the nodes `i :: p`
(so `p` lists the branching decisions from the last to the first). The root contains `D` and is
bounded, every child lies in its parent, and the children cover the feasible part of their
parent. -/
structure IsSubdivision (D : Set X) (S : List ι → Set X) : Prop where
  /-- The root contains the feasible set. -/
  subset_root : D ⊆ S []
  /-- The root is bounded. -/
  isBounded_root : Bornology.IsBounded (S [])
  /-- Every child lies in its parent. -/
  subset_parent : ∀ p i, S (i :: p) ⊆ S p
  /-- The children cover the feasible part of their parent. -/
  inter_subset_iUnion : ∀ p, S p ∩ D ⊆ ⋃ i, S (i :: p)

/-- `IsExhaustive S`: the subdivision is **exhaustive** in the sense of Horst and Tuy: every nested
sequence of sets of the tree (each the child of the previous one) shrinks to at most a point,
`diam (S (p n)) → 0`. -/
def IsExhaustive (S : List ι → Set X) : Prop :=
  ∀ p : ℕ → List ι, (∀ n, ∃ i, p (n + 1) = i :: p n) →
    Tendsto (fun n ↦ diam (S (p n))) atTop (𝓝 0)

/-- `IsLowerBound D f S β`: `β p` is a lower bound of `f` on the feasible part `S p ∩ D` of the
node `p`. -/
def IsLowerBound (D : Set X) (f : X → ℝ) (S : List ι → Set X) (β : List ι → ℝ) : Prop :=
  ∀ p, ∀ y ∈ S p ∩ D, β p ≤ f y

/-- `IsConsistent D f S β`: the bounds are **consistent**: along every sequence of nodes whose sets
shrink, `diam (S (p n)) → 0`, the gap `f (y n) - β (p n)` tends to `0` for all feasible points
`y n ∈ S (p n) ∩ D`. -/
def IsConsistent (D : Set X) (f : X → ℝ) (S : List ι → Set X) (β : List ι → ℝ) : Prop :=
  ∀ (p : ℕ → List ι) (y : ℕ → X), (∀ n, y n ∈ S (p n) ∩ D) →
    Tendsto (fun n ↦ diam (S (p n))) atTop (𝓝 0) →
    Tendsto (fun n ↦ f (y n) - β (p n)) atTop (𝓝 0)

/-- `IsConsistentOnPaths D f S β`: the bounds are consistent in the sense of Horst and Tuy, along
nested sequences only: along every nested sequence of nodes (each a child of the previous one)
whose sets shrink, the gap `f (y n) - β (p n)` tends to `0` for all feasible points
`y n ∈ S (p n) ∩ D`. It is weaker than `ConvexAnalysis.IsConsistent`. -/
def IsConsistentOnPaths (D : Set X) (f : X → ℝ) (S : List ι → Set X) (β : List ι → ℝ) : Prop :=
  ∀ (p : ℕ → List ι) (y : ℕ → X), (∀ n, ∃ i, p (n + 1) = i :: p n) →
    (∀ n, y n ∈ S (p n) ∩ D) → Tendsto (fun n ↦ diam (S (p n))) atTop (𝓝 0) →
    Tendsto (fun n ↦ f (y n) - β (p n)) atTop (𝓝 0)

theorem IsConsistent.isConsistentOnPaths {D : Set X} {f : X → ℝ} {S : List ι → Set X}
    {β : List ι → ℝ} (h : IsConsistent D f S β) : IsConsistentOnPaths D f S β :=
  fun p y _ hy hd ↦ h p y hy hd

theorem IsSubdivision.subset_append {D : Set X} {S : List ι → Set X} (hS : IsSubdivision D S)
    (t p : List ι) : S (t ++ p) ⊆ S p := by
  induction t with
  | nil => exact subset_rfl
  | cons i t ih => exact (hS.subset_parent _ i).trans ih

theorem IsSubdivision.isBounded {D : Set X} {S : List ι → Set X} (hS : IsSubdivision D S)
    (p : List ι) : Bornology.IsBounded (S p) :=
  hS.isBounded_root.subset (by simpa using hS.subset_append p [])

/-- **Kőnig's lemma** for the tree of lists: a set `G` of nodes that is closed under taking
ancestors and contains nodes of every depth contains an infinite path from the root. -/
theorem exists_path_of_forall_exists_le_length [Finite ι] {G : Set (List ι)}
    (hG : ∀ t p, t ++ p ∈ G → p ∈ G) (hd : ∀ d, ∃ p ∈ G, d ≤ p.length) :
    ∃ path : ℕ → List ι, path 0 = [] ∧ (∀ n, ∃ i, path (n + 1) = i :: path n) ∧
      ∀ n, path n ∈ G := by
  -- a node is good if it has descendants in `G` of unbounded depth
  let good : List ι → Prop := fun q ↦ ∀ d, ∃ t : List ι, d ≤ t.length ∧ t ++ q ∈ G
  have hroot : good [] := fun d ↦ by
    obtain ⟨p, hp, hpd⟩ := hd d
    exact ⟨p, hpd, by simpa using hp⟩
  have hstep : ∀ q, good q → ∃ i, good (i :: q) := by
    intro q hq
    by_contra! hno
    simp only [good, not_forall, not_exists, not_and] at hno
    choose d hd using hno
    obtain ⟨N, hN⟩ := Finite.exists_le d
    obtain ⟨t, ht, htG⟩ := hq (N + 1)
    rcases List.eq_nil_or_concat t with rfl | ⟨L, i, rfl⟩
    · simp at ht
    · have hL : d i ≤ L.length := (hN i).trans (by simpa using ht)
      exact hd i L hL (by simpa using htG)
  choose next hnext using hstep
  let step : {q // good q} → {q // good q} := fun q ↦ ⟨next q.1 q.2 :: q.1, hnext q.1 q.2⟩
  refine ⟨fun n ↦ (step^[n] ⟨[], hroot⟩).1, rfl,
    fun n ↦ ⟨_, by simp only [iterate_succ_apply']; rfl⟩, fun n ↦ ?_⟩
  obtain ⟨t, -, ht⟩ := (step^[n] ⟨[], hroot⟩).2 0
  exact hG _ _ ht

/-- **Kőnig's lemma** for exhaustive subdivisions: if every nested sequence of sets of a finitely
branching subdivision tree shrinks, then the sets shrink uniformly in the depth: for every
`δ > 0`, all nodes of depth at least some `d` have sets of diameter `< δ`. -/
theorem IsExhaustive.exists_forall_diam_lt [Finite ι] {D : Set X} {S : List ι → Set X}
    (hex : IsExhaustive S) (hS : IsSubdivision D S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d, ∀ p : List ι, d ≤ p.length → diam (S p) < δ := by
  by_contra! hcon
  obtain ⟨path, -, hpath, hdiam⟩ := exists_path_of_forall_exists_le_length
    (G := {p | δ ≤ diam (S p)})
    (fun t p h ↦ le_trans h (diam_mono (hS.subset_append t p) (hS.isBounded p)))
    fun d ↦ by
      obtain ⟨p, hp, hpd⟩ := hcon d
      exact ⟨p, hpd, hp⟩
  obtain ⟨n, hn⟩ := ((hex path hpath).eventually (gt_mem_nhds hδ)).exists
  exact (hdiam n).not_gt hn

/-- Lower bounds whose gap on a node is at most `ω` of the diameter of its set, with `ω t → 0` as
`t → 0`, are consistent. -/
theorem IsLowerBound.isConsistent {D : Set X} {f : X → ℝ} {S : List ι → Set X}
    {β : List ι → ℝ} (hβ : IsLowerBound D f S β) {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (h : ∀ p, ∀ y ∈ S p ∩ D, f y - β p ≤ ω (diam (S p))) : IsConsistent D f S β :=
  fun _ _ hy hd ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω.comp hd)
    (fun n ↦ sub_nonneg.2 (hβ _ _ (hy n))) (fun n ↦ h _ _ (hy n))

/-- **Interval branch and bound**: an inclusion function, which encloses the values of `f` on the
feasible part of each node in an interval `[lo p, hi p]` of width at most `ω (diam (S p))`, with
`ω t → 0` as `t → 0`, gives consistent lower bounds `lo`. This is the setting of the
Moore–Skelboe algorithm, best-first selection by the lower endpoint `lo`. -/
theorem isLowerBound_and_isConsistent_of_mem_Icc {D : Set X} {f : X → ℝ} {S : List ι → Set X}
    {lo hi : List ι → ℝ} (hF : ∀ p, ∀ y ∈ S p ∩ D, f y ∈ Icc (lo p) (hi p)) {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hw : ∀ p, hi p - lo p ≤ ω (diam (S p))) :
    IsLowerBound D f S lo ∧ IsConsistent D f S lo := by
  have hlo : IsLowerBound D f S lo := fun p y hy ↦ (hF p y hy).1
  exact ⟨hlo, hlo.isConsistent hω fun p y hy ↦ (sub_le_sub_right (hF p y hy).2 _).trans (hw p)⟩

end Tree


/-! ### Convergence -/

section Convergence

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : Set X} {f : X → ℝ} {S : List ι → Set X} {β : List ι → ℝ}
  {P : ℕ → Finset (List ι)} {sel : ℕ → List ι} {x : ℕ → X} {z : X}

namespace IsBranchAndBound

/-- No feasible point is lost: every `y ∈ D` lies in a set of the current partition, or was
deleted at an earlier step `j`, at which the incumbent was already better than `f y`. -/
theorem exists_mem_or_exists_incumbent_lt (h : IsBranchAndBound D f S β P sel x)
    (hS : IsSubdivision D S) {y : X} (hy : y ∈ D) (k : ℕ) :
    (∃ q ∈ P k, y ∈ S q) ∨ ∃ j < k, incumbent f x j < f y := by
  induction k with
  | zero => exact Or.inl ⟨[], by simp [h.part_zero], hS.subset_root hy⟩
  | succ k ih =>
    rcases ih with ⟨q, hq, hyq⟩ | ⟨j, hj, hlt⟩
    · obtain ⟨q', hq', hyq'⟩ : ∃ q' ∈ candidates (P k) (sel k), y ∈ S q' := by
        by_cases hqs : q = sel k
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (hS.inter_subset_iUnion _ ⟨hqs ▸ hyq, hy⟩)
          exact ⟨i :: sel k, mem_candidates.2 (Or.inr ⟨i, rfl⟩), hi⟩
        · exact ⟨q, mem_candidates.2 (Or.inl ⟨hqs, hq⟩), hyq⟩
      by_cases hmem : q' ∈ P (k + 1)
      · exact Or.inl ⟨q', hmem, hyq'⟩
      · exact Or.inr ⟨k, k.lt_succ_self, h.lt_of_notMem k q' hq' hmem y ⟨hyq', hy⟩⟩
    · exact Or.inr ⟨j, hj.trans k.lt_succ_self, hlt⟩

/-- The bound of the selected node is at most the minimum of `f` on `D`. -/
theorem bound_le (h : IsBranchAndBound D f S β P sel x) (hS : IsSubdivision D S)
    (hβ : IsLowerBound D f S β) (hz : z ∈ D) (hmin : IsMinOn f D z) (k : ℕ) : β (sel k) ≤ f z := by
  rcases h.exists_mem_or_exists_incumbent_lt hS hz k with ⟨q, hq, hzq⟩ | ⟨j, -, hlt⟩
  · exact (h.le_of_mem k q hq).trans (hβ q z ⟨hzq, hz⟩)
  · exact absurd hlt (not_lt.2 (le_incumbent hmin (fun k ↦ (h.mem_sel k).2) j))

/-- **Soundness of the stopping test**: if the incumbent is within `ε ≥ 0` of the bound of the
selected node, then it is within `ε` of every value of `f` on `D`. -/
theorem incumbent_le_add_of_sub_le (h : IsBranchAndBound D f S β P sel x)
    (hS : IsSubdivision D S) (hβ : IsLowerBound D f S β) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hk : incumbent f x k - β (sel k) ≤ ε) {y : X} (hy : y ∈ D) : incumbent f x k ≤ f y + ε := by
  rcases h.exists_mem_or_exists_incumbent_lt hS hy k with ⟨q, hq, hyq⟩ | ⟨j, hj, hlt⟩
  · linarith [h.le_of_mem k q hq, hβ q y ⟨hyq, hy⟩]
  · linarith [antitone_incumbent f x hj.le]

/-- The diameters of the selected sets tend to `0`. -/
theorem tendsto_diam (h : IsBranchAndBound D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) : Tendsto (fun k ↦ diam (S (sel k))) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le diam_nonneg,
    fun δ hδ ↦ ?_⟩
  obtain ⟨d, hd⟩ := hex.exists_forall_diam_lt hS hδ
  exact (h.tendsto_length_sel.eventually_ge_atTop d).mono fun k hk ↦ hd _ hk

/-- The gap between the value at the evaluated point and the bound of the selected node tends
to `0`. -/
theorem tendsto_sub_bound (h : IsBranchAndBound D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hc : IsConsistent D f S β) :
    Tendsto (fun k ↦ f (x k) - β (sel k)) atTop (𝓝 0) :=
  hc sel x h.mem_sel (h.tendsto_diam hS hex)

/-- **Convergence of the lower bounds**: the bounds `β (sel k)` of the selected nodes, the least
bounds of the current partitions, tend to the minimum of `f` on `D`. -/
theorem tendsto_bound (h : IsBranchAndBound D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hz : z ∈ D) (hmin : IsMinOn f D z) : Tendsto (fun k ↦ β (sel k)) atTop (𝓝 (f z)) := by
  have hlow : Tendsto (fun k ↦ f z - (f (x k) - β (sel k))) atTop (𝓝 (f z)) := by
    simpa using tendsto_const_nhds.sub (h.tendsto_sub_bound hS hex hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k ↦ ?_)
    (h.bound_le hS hβ hz hmin)
  linarith [isMinOn_iff.1 hmin _ (h.mem_sel k).2]

/-- The values at the evaluated points tend to the minimum of `f` on `D`. -/
theorem tendsto_apply (h : IsBranchAndBound D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hz : z ∈ D) (hmin : IsMinOn f D z) : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f z)) := by
  have hup : Tendsto (fun k ↦ f z + (f (x k) - β (sel k))) atTop (𝓝 (f z)) := by
    simpa using tendsto_const_nhds.add (h.tendsto_sub_bound hS hex hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun k ↦ isMinOn_iff.1 hmin _ (h.mem_sel k).2) (fun k ↦ ?_)
  linarith [h.bound_le hS hβ hz hmin k]

/-- **Convergence of the upper bounds**: the incumbent values decrease to the minimum of `f`
on `D`. -/
theorem tendsto_incumbent (h : IsBranchAndBound D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hz : z ∈ D) (hmin : IsMinOn f D z) : Tendsto (incumbent f x) atTop (𝓝 (f z)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_apply hS hex hβ hc hz hmin) (le_incumbent hmin fun k ↦ (h.mem_sel k).2)
    fun _ ↦ incumbent_le le_rfl

/-- **Accumulation points are global minimizers**: if `D` is closed and `f` is lower
semicontinuous on `D`, then every cluster point of the evaluated points minimizes `f` on `D`. -/
theorem isMinOn_of_mapClusterPt (h : IsBranchAndBound D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hz : z ∈ D) (hmin : IsMinOn f D z) (hD : IsClosed D) (hf : LowerSemicontinuousOn f D)
    {y : X} (hy : MapClusterPt y atTop x) : y ∈ D ∧ IsMinOn f D y := by
  have hxD : ∀ k, x k ∈ D := fun k ↦ (h.mem_sel k).2
  have hyD : y ∈ D := hD.mem_of_mapClusterPt hy (Eventually.of_forall hxD)
  refine ⟨hyD, isMinOn_iff.2 fun w hw ↦ le_trans ?_ (isMinOn_iff.1 hmin w hw)⟩
  by_contra! hlt
  obtain ⟨c, hzc, hcy⟩ := exists_between hlt
  have h1 : ∀ᶠ w in 𝓝 y, w ∈ D → c < f w := eventually_nhdsWithin_iff.1 (hf y hyD c hcy)
  have h2 : ∀ᶠ k in atTop, f (x k) < c :=
    (h.tendsto_apply hS hex hβ hc hz hmin).eventually (gt_mem_nhds hzc)
  obtain ⟨k, hk1, hk2⟩ := ((hy.frequently h1).and_eventually h2).exists
  exact (hk1 (hxD k)).not_gt hk2

/-- **Finite termination**: for every `ε > 0`, the stopping test `incumbent - bound ≤ ε` holds
from some step on. -/
theorem eventually_incumbent_sub_bound_le (h : IsBranchAndBound D f S β P sel x)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hc : IsConsistent D f S β) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop, incumbent f x k - β (sel k) ≤ ε :=
  ((h.tendsto_sub_bound hS hex hc).eventually (gt_mem_nhds hε)).mono fun k hk ↦ by
    linarith [incumbent_le (f := f) (x := x) (le_refl k)]

/-- **Finite termination with an `ε`-optimal point**: for every `ε > 0`, the stopping test
`incumbent - bound ≤ ε` holds at some step `k`, and then one of the points `x j`, `j ≤ k`, is
`ε`-optimal. No minimizer of `f` needs to exist. -/
theorem exists_incumbent_sub_bound_le (h : IsBranchAndBound D f S β P sel x)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hβ : IsLowerBound D f S β)
    (hc : IsConsistent D f S β) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, incumbent f x k - β (sel k) ≤ ε ∧ ∃ j ≤ k, ∀ y ∈ D, f (x j) ≤ f y + ε := by
  obtain ⟨k, hk⟩ := (h.eventually_incumbent_sub_bound_le hS hex hc hε).exists
  obtain ⟨j, hjk, hj⟩ := exists_le_and_apply_eq_incumbent f x k
  exact ⟨k, hk, j, hjk, fun y hy ↦ hj ▸ h.incumbent_le_add_of_sub_le hS hβ hε.le hk hy⟩

/-- **Convergence of branch and bound** for a lower semicontinuous function on a compact set: `f`
has a minimizer `z` on `D`, and the lower bounds `β (sel k)` and the incumbent values tend to
`f z`. -/
theorem exists_isMinOn_and_tendsto (h : IsBranchAndBound D f S β P sel x)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hβ : IsLowerBound D f S β)
    (hc : IsConsistent D f S β) (hD : IsCompact D) (hf : LowerSemicontinuousOn f D) :
    ∃ z ∈ D, IsMinOn f D z ∧ Tendsto (fun k ↦ β (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f x) atTop (𝓝 (f z)) := by
  obtain ⟨z, hz, hmin⟩ := hf.exists_isMinOn ⟨x 0, (h.mem_sel 0).2⟩ hD
  exact ⟨z, hz, hmin, h.tendsto_bound hS hex hβ hc hz hmin,
    h.tendsto_incumbent hS hex hβ hc hz hmin⟩

omit [PseudoMetricSpace X] in
/-- **Kőnig's lemma** for a run: the selected nodes contain an infinite nested sequence
`sel (s 0), sel (s 1), …`, each a child of the previous one. -/
theorem exists_nested_sel (h : IsBranchAndBound D f S β P sel x) :
    ∃ s : ℕ → ℕ, ∀ n, ∃ i, sel (s (n + 1)) = i :: sel (s n) := by
  obtain ⟨path, -, hpath, hmem⟩ := exists_path_of_forall_exists_le_length (G := range sel)
    (fun _ _ hp ↦ h.mem_range_sel_of_append_mem hp) fun d ↦ by
      obtain ⟨k, hk⟩ := (h.tendsto_length_sel.eventually_ge_atTop d).exists
      exact ⟨sel k, mem_range_self k, hk⟩
  choose s hs using hmem
  exact ⟨s, fun n ↦ by rw [hs, hs]; exact hpath n⟩

private theorem exists_tendsto_sub_bound_of_isConsistentOnPaths
    (h : IsBranchAndBound D f S β P sel x) (hex : IsExhaustive S)
    (hc : IsConsistentOnPaths D f S β) :
    ∃ s : ℕ → ℕ, Tendsto (fun n ↦ f (x (s n)) - β (sel (s n))) atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := h.exists_nested_sel
  exact ⟨s, hc (fun n ↦ sel (s n)) (fun n ↦ x (s n)) hs (fun _ ↦ h.mem_sel _) (hex _ hs)⟩

/-- **Convergence of the lower bounds** (Horst–Tuy form): if the bounds are consistent along
nested sequences only, and do not decrease from a node to its children, then the bounds of the
selected nodes increase to the minimum of `f` on `D`. -/
theorem tendsto_bound_of_isConsistentOnPaths (h : IsBranchAndBound D f S β P sel x)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hβ : IsLowerBound D f S β)
    (hc : IsConsistentOnPaths D f S β) (hmono : ∀ p i, β p ≤ β (i :: p)) (hz : z ∈ D)
    (hmin : IsMinOn f D z) : Tendsto (fun k ↦ β (sel k)) atTop (𝓝 (f z)) := by
  have hbdd : BddAbove (range fun k ↦ β (sel k)) :=
    ⟨f z, forall_mem_range.2 (h.bound_le hS hβ hz hmin)⟩
  have hlim := tendsto_atTop_ciSup (h.monotone_bound hmono) hbdd
  suffices hL : ⨆ k, β (sel k) = f z by rwa [hL] at hlim
  refine le_antisymm (ciSup_le (h.bound_le hS hβ hz hmin)) (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨s, hs⟩ := h.exists_tendsto_sub_bound_of_isConsistentOnPaths hex hc
  obtain ⟨n, hn⟩ := (hs.eventually (gt_mem_nhds (sub_pos.2 hlt))).exists
  have h1 := isMinOn_iff.1 hmin _ (h.mem_sel (s n)).2
  have h2 : β (sel (s n)) ≤ ⨆ k, β (sel k) := le_ciSup hbdd (s n)
  linarith

/-- **Convergence of the upper bounds** (Horst–Tuy form): if the bounds are consistent along
nested sequences, then the incumbent values decrease to the minimum of `f` on `D`. -/
theorem tendsto_incumbent_of_isConsistentOnPaths (h : IsBranchAndBound D f S β P sel x)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hβ : IsLowerBound D f S β)
    (hc : IsConsistentOnPaths D f S β) (hz : z ∈ D) (hmin : IsMinOn f D z) :
    Tendsto (incumbent f x) atTop (𝓝 (f z)) := by
  obtain ⟨s, hs⟩ := h.exists_tendsto_sub_bound_of_isConsistentOnPaths hex hc
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦
    ha.trans_le (le_incumbent hmin (fun k ↦ (h.mem_sel k).2) k), fun c hzc ↦ ?_⟩
  obtain ⟨n, hn⟩ := (hs.eventually (gt_mem_nhds (sub_pos.2 hzc))).exists
  filter_upwards [eventually_ge_atTop (s n)] with k hk
  have h1 := antitone_incumbent f x hk
  have h2 := incumbent_le (f := f) (x := x) (le_refl (s n))
  have h3 := h.bound_le hS hβ hz hmin (s n)
  linarith

/-- **Finite termination** (Horst–Tuy form): for every `ε > 0`, the stopping test
`incumbent - bound ≤ ε` holds from some step on. -/
theorem eventually_incumbent_sub_bound_le_of_isConsistentOnPaths
    (h : IsBranchAndBound D f S β P sel x) (hS : IsSubdivision D S) (hex : IsExhaustive S)
    (hβ : IsLowerBound D f S β) (hc : IsConsistentOnPaths D f S β)
    (hmono : ∀ p i, β p ≤ β (i :: p)) (hz : z ∈ D) (hmin : IsMinOn f D z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, incumbent f x k - β (sel k) ≤ ε := by
  have := (h.tendsto_incumbent_of_isConsistentOnPaths hS hex hβ hc hz hmin).sub
    (h.tendsto_bound_of_isConsistentOnPaths hS hex hβ hc hmono hz hmin)
  rw [sub_self] at this
  exact (this.eventually (gt_mem_nhds hε)).mono fun _ hk ↦ hk.le

end IsBranchAndBound

end Convergence

/-! ### Longest-edge bisection of boxes -/

section Bisection

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- An index of a largest entry of `w`. For the edge lengths `w = b - a` of a box `Icc a b`, it is
a longest edge. -/
noncomputable def longestEdge (w : ι → ℝ) : ι :=
  (Finset.univ.exists_max_image w Finset.univ_nonempty).choose

omit [DecidableEq ι] in
theorem apply_le_apply_longestEdge (w : ι → ℝ) (j : ι) : w j ≤ w (longestEdge w) :=
  (Finset.univ.exists_max_image w Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

/-- The edge lengths after one longest-edge bisection: the largest entry of `w` is halved. -/
noncomputable def halveLongest (w : ι → ℝ) : ι → ℝ :=
  update w (longestEdge w) (w (longestEdge w) / 2)

/-- **Longest-edge bisection** of the box `Icc B.1 B.2`, given by its corners: the half
`c = false` is the lower and `c = true` the upper half along a longest edge. -/
noncomputable def bisectBox (B : (ι → ℝ) × (ι → ℝ)) (c : Bool) : (ι → ℝ) × (ι → ℝ) :=
  if c then (update B.1 (longestEdge (B.2 - B.1)) ((B.1 (longestEdge (B.2 - B.1)) +
    B.2 (longestEdge (B.2 - B.1))) / 2), B.2)
  else (B.1, update B.2 (longestEdge (B.2 - B.1)) ((B.1 (longestEdge (B.2 - B.1)) +
    B.2 (longestEdge (B.2 - B.1))) / 2))

/-- The **bisection tree** of the box `Icc a b`: the corners of the box at the node `p`, obtained
from `Icc a b` by the longest-edge bisections listed in `p` (the last one first). -/
noncomputable def bisectionTree (a b : ι → ℝ) : List Bool → (ι → ℝ) × (ι → ℝ)
  | [] => (a, b)
  | c :: p => bisectBox (bisectionTree a b p) c

/-- The box at the node `p` of the bisection tree of `Icc a b`. -/
noncomputable def bisectionSet (a b : ι → ℝ) (p : List Bool) : Set (ι → ℝ) :=
  Icc (bisectionTree a b p).1 (bisectionTree a b p).2

/-- The center of the box `Icc B.1 B.2`. -/
noncomputable def boxCenter {ι : Type*} (B : (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
  fun i ↦ (B.1 i + B.2 i) / 2

theorem bisectBox_snd_sub_fst (B : (ι → ℝ) × (ι → ℝ)) (c : Bool) :
    (bisectBox B c).2 - (bisectBox B c).1 = halveLongest (B.2 - B.1) := by
  funext j
  by_cases hj : j = longestEdge (B.2 - B.1)
  · subst hj
    cases c <;> simp [bisectBox, halveLongest] <;> ring
  · cases c <;> simp [bisectBox, halveLongest, hj]

/-- Both halves of a box have the same edge lengths; at depth `d`, they are the `d`-th iterate of
`ConvexAnalysis.halveLongest` on `b - a`. -/
theorem bisectionTree_snd_sub_fst (a b : ι → ℝ) (p : List Bool) :
    (bisectionTree a b p).2 - (bisectionTree a b p).1 = halveLongest^[p.length] (b - a) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [bisectionTree, bisectBox_snd_sub_fst, ih, List.length_cons, iterate_succ_apply']

theorem halveLongest_nonneg {w : ι → ℝ} (hw : 0 ≤ w) : 0 ≤ halveLongest w := by
  intro j
  by_cases hj : j = longestEdge w
  · subst hj
    have h0 : 0 ≤ w (longestEdge w) := hw _
    simp only [halveLongest, update_self, Pi.zero_apply]
    positivity
  · simpa [halveLongest, hj] using hw j

theorem halveLongest_le {w : ι → ℝ} (hw : 0 ≤ w) : halveLongest w ≤ w := by
  intro j
  by_cases hj : j = longestEdge w
  · subst hj
    have h0 : 0 ≤ w (longestEdge w) := hw _
    simp only [halveLongest, update_self]
    linarith
  · simp [halveLongest, hj]

theorem halveLongest_iterate_nonneg {w : ι → ℝ} (hw : 0 ≤ w) (k : ℕ) :
    0 ≤ halveLongest^[k] w := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    rw [iterate_succ_apply']
    exact halveLongest_nonneg ih

theorem halveLongest_iterate_antitone {w : ι → ℝ} (hw : 0 ≤ w) :
    Antitone fun k ↦ halveLongest^[k] w :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [iterate_succ_apply']
    exact halveLongest_le (halveLongest_iterate_nonneg hw k)

/-- One longest-edge bisection decreases the number of edges longer than `W / 2` by one, as long
as there is one. -/
private theorem card_filter_halveLongest_le {v : ι → ℝ} {W : ℝ} (hv : 0 ≤ v)
    (hW : ∀ i, v i ≤ W) :
    (Finset.univ.filter fun i ↦ W / 2 < halveLongest v i).card ≤
      (Finset.univ.filter fun i ↦ W / 2 < v i).card - 1 := by
  by_cases hi : W / 2 < v (longestEdge v)
  · have hsub : (Finset.univ.filter fun j ↦ W / 2 < halveLongest v j) ⊆
        (Finset.univ.filter fun j ↦ W / 2 < v j).erase (longestEdge v) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
      by_cases hji : j = longestEdge v
      · rw [hji, halveLongest, update_self] at hj
        linarith [hW (longestEdge v)]
      · rw [halveLongest, update_of_ne hji] at hj
        exact ⟨hji, hj⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_erase_of_mem ?_).le
    simpa using hi
  · rw [Finset.filter_false_of_mem fun j _ ↦ not_lt.2 ((halveLongest_le hv j).trans
      ((apply_le_apply_longestEdge v j).trans (not_lt.1 hi)))]
    simp

/-- **Longest-edge bisection halves the boxes**: after `n` bisections of a box in `n` dimensions
whose edges have length at most `W`, every edge has length at most `W / 2`. -/
theorem halveLongest_iterate_card_le {w : ι → ℝ} {W : ℝ} (hw : 0 ≤ w) (hW : ∀ i, w i ≤ W)
    (i : ι) : halveLongest^[Fintype.card ι] w i ≤ W / 2 := by
  have key : ∀ k, (Finset.univ.filter fun i ↦ W / 2 < halveLongest^[k] w i).card ≤
      Fintype.card ι - k := by
    intro k
    induction k with
    | zero => exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    | succ k ih =>
      rw [iterate_succ_apply']
      have := card_filter_halveLongest_le (halveLongest_iterate_nonneg hw k)
        fun i ↦ (halveLongest_iterate_antitone hw (Nat.zero_le k) i).trans (hW i)
      omega
  have h0 := key (Fintype.card ι)
  rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact not_lt.1 (h0 (Finset.mem_univ i))

theorem halveLongest_iterate_mul_le {w : ι → ℝ} {W : ℝ} (hw : 0 ≤ w) (hW : ∀ i, w i ≤ W)
    (m : ℕ) (i : ι) : halveLongest^[Fintype.card ι * m] w i ≤ W / 2 ^ m := by
  induction m generalizing w W with
  | zero => simpa using hW i
  | succ m ih =>
    rw [mul_add_one, iterate_add_apply]
    calc _ ≤ W / 2 / 2 ^ m :=
          ih (halveLongest_iterate_nonneg hw _) (halveLongest_iterate_card_le hw hW)
      _ = W / 2 ^ (m + 1) := by rw [pow_succ', div_div]

theorem bisectionTree_fst_le_snd {a b : ι → ℝ} (hab : a ≤ b) (p : List Bool) :
    (bisectionTree a b p).1 ≤ (bisectionTree a b p).2 := by
  have := halveLongest_iterate_nonneg (sub_nonneg.2 hab) p.length
  rw [← bisectionTree_snd_sub_fst] at this
  exact sub_nonneg.1 this

theorem Icc_bisectBox_subset {B : (ι → ℝ) × (ι → ℝ)} (hB : B.1 ≤ B.2) (c : Bool) :
    Icc (bisectBox B c).1 (bisectBox B c).2 ⊆ Icc B.1 B.2 := by
  have hi := hB (longestEdge (B.2 - B.1))
  cases c
  · refine Icc_subset_Icc le_rfl (update_le_iff.2 ⟨?_, fun j _ ↦ le_rfl⟩)
    linarith
  · refine Icc_subset_Icc (le_update_iff.2 ⟨?_, fun j _ ↦ le_rfl⟩) le_rfl
    linarith

theorem Icc_subset_iUnion_bisectBox (B : (ι → ℝ) × (ι → ℝ)) :
    Icc B.1 B.2 ⊆ ⋃ c, Icc (bisectBox B c).1 (bisectBox B c).2 := by
  intro y hy
  rcases le_total (y (longestEdge (B.2 - B.1)))
    ((B.1 (longestEdge (B.2 - B.1)) + B.2 (longestEdge (B.2 - B.1))) / 2) with h | h
  · exact mem_iUnion.2 ⟨false, hy.1, le_update_iff.2 ⟨h, fun j _ ↦ hy.2 j⟩⟩
  · exact mem_iUnion.2 ⟨true, update_le_iff.2 ⟨h, fun j _ ↦ hy.1 j⟩, hy.2⟩

/-- The bisection tree is a subdivision tree of the box `Icc a b`. -/
theorem isSubdivision_bisectionSet {a b : ι → ℝ} (hab : a ≤ b) :
    IsSubdivision (Icc a b) (bisectionSet a b) where
  subset_root := subset_rfl
  isBounded_root := isCompact_Icc.isBounded
  subset_parent p _ := Icc_bisectBox_subset (bisectionTree_fst_le_snd hab p) _
  inter_subset_iUnion _ := inter_subset_left.trans (Icc_subset_iUnion_bisectBox _)

theorem bisectionSet_subset {a b : ι → ℝ} (hab : a ≤ b) (p : List Bool) :
    bisectionSet a b p ⊆ Icc a b := by
  have := (isSubdivision_bisectionSet hab).subset_append p []
  rwa [List.append_nil] at this

theorem diam_bisectionSet {a b : ι → ℝ} (hab : a ≤ b) (p : List Bool) :
    diam (bisectionSet a b p) = ‖halveLongest^[p.length] (b - a)‖ := by
  rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab p),
    bisectionTree_snd_sub_fst]

/-- **Explicit exhaustiveness of longest-edge bisection**: the boxes at depth at least `n m` have
at most `1 / 2 ^ m` times the diameter of `Icc a b`, `n` the dimension. -/
theorem diam_bisectionSet_le {a b : ι → ℝ} (hab : a ≤ b) {m : ℕ} {p : List Bool}
    (hp : Fintype.card ι * m ≤ p.length) : diam (bisectionSet a b p) ≤ ‖b - a‖ / 2 ^ m := by
  have hw : 0 ≤ b - a := sub_nonneg.2 hab
  rw [diam_bisectionSet hab]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (halveLongest_iterate_nonneg hw _ i)]
  refine (halveLongest_iterate_antitone hw hp i).trans
    (halveLongest_iterate_mul_le hw (fun j ↦ ?_) m i)
  exact (le_abs_self _).trans (norm_le_pi_norm (b - a) j)

/-- **Longest-edge bisection is exhaustive.** -/
theorem isExhaustive_bisectionSet {a b : ι → ℝ} (hab : a ≤ b) :
    IsExhaustive (bisectionSet a b) := by
  intro p hp
  have hlen : ∀ n, n ≤ (p n).length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨i, hi⟩ := hp n
      rw [hi, List.length_cons]
      omega
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le diam_nonneg,
    fun δ hδ ↦ ?_⟩
  obtain ⟨m, hm⟩ := ((tendsto_const_nhds (x := ‖b - a‖)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually (gt_mem_nhds hδ) |>.exists
  filter_upwards [eventually_ge_atTop (Fintype.card ι * m)] with n hn
  exact (diam_bisectionSet_le hab (hn.trans (hlen n))).trans_lt hm

end Bisection

/-! ### Branch and bound for Lipschitz functions on a box -/

section Lipschitz

open scoped NNReal

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {K : ℝ≥0}
  {a b : ι → ℝ}

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem boxCenter_mem {B : (ι → ℝ) × (ι → ℝ)} (hB : B.1 ≤ B.2) : boxCenter B ∈ Icc B.1 B.2 :=
  ⟨fun i ↦ by simp only [boxCenter]; linarith [hB i],
    fun i ↦ by simp only [boxCenter]; linarith [hB i]⟩

omit [Nonempty ι] [DecidableEq ι] in
/-- Every point of a box lies within half its width of the center (in the sup norm). -/
theorem norm_sub_boxCenter_le {B : (ι → ℝ) × (ι → ℝ)} {y : ι → ℝ} (hy : y ∈ Icc B.1 B.2) :
    ‖y - boxCenter B‖ ≤ ‖B.2 - B.1‖ / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have h1 := norm_le_pi_norm (B.2 - B.1) i
  rw [Pi.sub_apply, Real.norm_eq_abs] at h1 ⊢
  have h2 := le_abs_self (B.2 i - B.1 i)
  have h3 := hy.1 i
  have h4 := hy.2 i
  rw [abs_sub_le_iff]
  simp only [boxCenter]
  constructor <;> linarith

/-- The **Lipschitz lower bound** on the box `Icc B.1 B.2`: `f c - K r` with the center `c` and the
radius `r = ‖B.2 - B.1‖ / 2` of the box in the sup norm. -/
noncomputable def lipschitzBoxBound (f : (ι → ℝ) → ℝ) (K : ℝ≥0) (B : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  f (boxCenter B) - K * (‖B.2 - B.1‖ / 2)

/-- The bounds of the **Lipschitz branch and bound method** on the bisection tree of `Icc a b`:
the Lipschitz bound of the box, raised to the bound of the parent, so that the bounds do not
decrease from a box to its halves. -/
noncomputable def lipschitzBound (f : (ι → ℝ) → ℝ) (K : ℝ≥0) (a b : ι → ℝ) : List Bool → ℝ
  | [] => lipschitzBoxBound f K (a, b)
  | c :: p => max (lipschitzBound f K a b p) (lipschitzBoxBound f K (bisectionTree a b (c :: p)))

omit [Nonempty ι] [DecidableEq ι] in
theorem lipschitzBoxBound_le (hf : LipschitzOnWith K f (Icc a b)) {B : (ι → ℝ) × (ι → ℝ)}
    (hB : B.1 ≤ B.2) (hBab : Icc B.1 B.2 ⊆ Icc a b) {y : ι → ℝ} (hy : y ∈ Icc B.1 B.2) :
    lipschitzBoxBound f K B ≤ f y := by
  have hc := hf.dist_le_mul _ (hBab (boxCenter_mem hB)) _ (hBab hy)
  rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hc
  have h1 : (K : ℝ) * ‖y - boxCenter B‖ ≤ K * (‖B.2 - B.1‖ / 2) :=
    mul_le_mul_of_nonneg_left (norm_sub_boxCenter_le hy) K.2
  have h2 := le_abs_self (f (boxCenter B) - f y)
  rw [lipschitzBoxBound]
  linarith

omit [Nonempty ι] [DecidableEq ι] in
theorem sub_lipschitzBoxBound_le (hf : LipschitzOnWith K f (Icc a b)) {B : (ι → ℝ) × (ι → ℝ)}
    (hB : B.1 ≤ B.2) (hBab : Icc B.1 B.2 ⊆ Icc a b) {y : ι → ℝ} (hy : y ∈ Icc B.1 B.2) :
    f y - lipschitzBoxBound f K B ≤ K * ‖B.2 - B.1‖ := by
  have hc := hf.dist_le_mul _ (hBab (boxCenter_mem hB)) _ (hBab hy)
  rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hc
  have h1 : (K : ℝ) * ‖y - boxCenter B‖ ≤ K * (‖B.2 - B.1‖ / 2) :=
    mul_le_mul_of_nonneg_left (norm_sub_boxCenter_le hy) K.2
  have h2 := neg_abs_le (f (boxCenter B) - f y)
  rw [lipschitzBoxBound]
  linarith

/-- The Lipschitz bounds are lower bounds. -/
theorem isLowerBound_lipschitzBound (hab : a ≤ b) (hf : LipschitzOnWith K f (Icc a b)) :
    IsLowerBound (Icc a b) f (bisectionSet a b) (lipschitzBound f K a b) := by
  intro p
  induction p with
  | nil => exact fun y hy ↦ lipschitzBoxBound_le hf hab subset_rfl hy.1
  | cons c p ih =>
    intro y hy
    refine max_le (ih y ⟨(isSubdivision_bisectionSet hab).subset_parent p c hy.1, hy.2⟩) ?_
    exact lipschitzBoxBound_le hf (bisectionTree_fst_le_snd hab _) (bisectionSet_subset hab _) hy.1

theorem lipschitzBoxBound_le_lipschitzBound (p : List Bool) :
    lipschitzBoxBound f K (bisectionTree a b p) ≤ lipschitzBound f K a b p := by
  cases p with
  | nil => exact le_rfl
  | cons c p => exact le_max_right _ _

theorem lipschitzBound_le_cons (p : List Bool) (c : Bool) :
    lipschitzBound f K a b p ≤ lipschitzBound f K a b (c :: p) :=
  le_max_left _ _

/-- The gap of the Lipschitz bound on a box is at most `K` times its diameter. -/
theorem sub_lipschitzBound_le (hab : a ≤ b) (hf : LipschitzOnWith K f (Icc a b)) {p : List Bool}
    {y : ι → ℝ} (hy : y ∈ bisectionSet a b p) :
    f y - lipschitzBound f K a b p ≤ K * diam (bisectionSet a b p) := by
  rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab p)]
  exact (sub_le_sub_left (lipschitzBoxBound_le_lipschitzBound p) _).trans
    (sub_lipschitzBoxBound_le hf (bisectionTree_fst_le_snd hab p) (bisectionSet_subset hab p) hy)

/-- The Lipschitz bounds are consistent. -/
theorem isConsistent_lipschitzBound (hab : a ≤ b) (hf : LipschitzOnWith K f (Icc a b)) :
    IsConsistent (Icc a b) f (bisectionSet a b) (lipschitzBound f K a b) :=
  (isLowerBound_lipschitzBound hab hf).isConsistent (ω := fun t ↦ K * t)
    (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (K : ℝ))
    fun _ _ hy ↦ sub_lipschitzBound_le hab hf hy.1

/-- The node selected at step `k` of the **Lipschitz branch and bound method** on `Icc a b`:
best-first selection on the bisection tree with the bounds `ConvexAnalysis.lipschitzBound`. -/
noncomputable def lipschitzNode (f : (ι → ℝ) → ℝ) (K : ℝ≥0) (a b : ι → ℝ) (k : ℕ) : List Bool :=
  bestFirstNode (lipschitzBound f K a b) k

/-- The point at which the Lipschitz method evaluates `f` at step `k`: the center of the selected
box. -/
noncomputable def lipschitzPoint (f : (ι → ℝ) → ℝ) (K : ℝ≥0) (a b : ι → ℝ) (k : ℕ) : ι → ℝ :=
  boxCenter (bisectionTree a b (lipschitzNode f K a b k))

/-- The Lipschitz method is a branch and bound run. -/
theorem isBranchAndBound_lipschitz (hab : a ≤ b) :
    IsBranchAndBound (Icc a b) f (bisectionSet a b) (lipschitzBound f K a b)
      (bestFirstPartition (lipschitzBound f K a b)) (lipschitzNode f K a b)
      (lipschitzPoint f K a b) :=
  isBranchAndBound_bestFirst (pt := fun p ↦ boxCenter (bisectionTree a b p)) fun p ↦
    ⟨boxCenter_mem (bisectionTree_fst_le_snd hab p),
      bisectionSet_subset hab p (boxCenter_mem (bisectionTree_fst_le_snd hab p))⟩

/-- The lower bounds of the Lipschitz method increase. -/
theorem monotone_lipschitzBound_lipschitzNode (hab : a ≤ b) :
    Monotone fun k ↦ lipschitzBound f K a b (lipschitzNode f K a b k) :=
  (isBranchAndBound_lipschitz hab).monotone_bound fun p c ↦ lipschitzBound_le_cons p c

/-- **Convergence of the Lipschitz branch and bound method**: for `f` Lipschitz with constant `K`
on `Icc a b` (in the sup norm), `f` has a minimizer `z` on the box, and the lower bounds
`lipschitzBound f K a b (lipschitzNode f K a b k)` (which increase) and the incumbent values
(which decrease) tend to `f z`. -/
theorem exists_isMinOn_and_tendsto_lipschitz (hab : a ≤ b) (hf : LipschitzOnWith K f (Icc a b)) :
    ∃ z ∈ Icc a b, IsMinOn f (Icc a b) z ∧
      Tendsto (fun k ↦ lipschitzBound f K a b (lipschitzNode f K a b k)) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f (lipschitzPoint f K a b)) atTop (𝓝 (f z)) :=
  (isBranchAndBound_lipschitz hab).exists_isMinOn_and_tendsto (isSubdivision_bisectionSet hab)
    (isExhaustive_bisectionSet hab) (isLowerBound_lipschitzBound hab hf)
    (isConsistent_lipschitzBound hab hf) isCompact_Icc hf.continuousOn.lowerSemicontinuousOn

/-- Every cluster point of the points evaluated by the Lipschitz method minimizes `f` on the
box. -/
theorem isMinOn_of_mapClusterPt_lipschitzPoint (hab : a ≤ b)
    (hf : LipschitzOnWith K f (Icc a b)) {y : ι → ℝ}
    (hy : MapClusterPt y atTop (lipschitzPoint f K a b)) : y ∈ Icc a b ∧ IsMinOn f (Icc a b) y := by
  obtain ⟨z, hz, hmin, -⟩ := exists_isMinOn_and_tendsto_lipschitz hab hf
  exact (isBranchAndBound_lipschitz hab).isMinOn_of_mapClusterPt
    (isSubdivision_bisectionSet hab) (isExhaustive_bisectionSet hab)
    (isLowerBound_lipschitzBound hab hf) (isConsistent_lipschitzBound hab hf) hz hmin isClosed_Icc
    hf.continuousOn.lowerSemicontinuousOn hy

/-- The heap index of a node of the binary tree: `1` at the root, and `2 n`, `2 n + 1` at the
children of a node of index `n`. -/
private def heapIndex : List Bool → ℕ
  | [] => 1
  | c :: p => 2 * heapIndex p + c.toNat

private theorem one_le_heapIndex (p : List Bool) : 1 ≤ heapIndex p := by
  induction p with
  | nil => exact le_rfl
  | cons c p ih =>
    simp only [heapIndex]
    omega

private theorem heapIndex_lt (p : List Bool) : heapIndex p < 2 ^ (p.length + 1) := by
  induction p with
  | nil => simp [heapIndex]
  | cons c p ih =>
    simp only [heapIndex, List.length_cons, pow_succ]
    have := Bool.toNat_le c
    omega

private theorem heapIndex_injective : Injective heapIndex := by
  intro p q h
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons c q =>
      simp only [heapIndex] at h
      have := one_le_heapIndex q
      omega
  | cons c p ih =>
    cases q with
    | nil =>
      simp only [heapIndex] at h
      have := one_le_heapIndex p
      omega
    | cons c' q =>
      simp only [heapIndex] at h
      have hc := Bool.toNat_le c
      have hc' := Bool.toNat_le c'
      have h1 : c.toNat = c'.toNat := by omega
      have h2 : heapIndex p = heapIndex q := by omega
      rw [ih h2]
      cases c <;> cases c' <;> simp_all

/-- Among `2 ^ d` distinct nodes of the binary tree, one has depth at least `d`. -/
theorem exists_lt_two_pow_le_length {s : ℕ → List Bool} (hs : Injective s) (d : ℕ) :
    ∃ k < 2 ^ d, d ≤ (s k).length := by
  by_contra! h
  have hmaps : Set.MapsTo (fun k ↦ heapIndex (s k)) (Finset.range (2 ^ d))
      (Finset.Ico 1 (2 ^ d)) := by
    intro k hk
    have hk' := h k (Finset.mem_range.1 (Finset.mem_coe.1 hk))
    exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨one_le_heapIndex _,
      (heapIndex_lt _).trans_le (Nat.pow_le_pow_right two_pos hk')⟩)
  have := Finset.card_le_card_of_injOn _ hmaps fun i _ j _ hij ↦ hs (heapIndex_injective hij)
  simp only [Finset.card_range, Nat.card_Ico] at this
  have := Nat.one_le_two_pow (n := d)
  omega

/-- **Iteration bound for the Lipschitz method**: if `K ‖b - a‖ ≤ 2 ^ m ε`, then at some step
`k < 2 ^ (n m)`, `n` the dimension, the stopping test `incumbent - bound ≤ ε` holds, and the
incumbent value is then within `ε` of every value of `f` on the box. -/
theorem exists_lt_two_pow_incumbent_sub_lipschitzBound_le (hab : a ≤ b)
    (hf : LipschitzOnWith K f (Icc a b)) {ε : ℝ} {m : ℕ} (hm : K * ‖b - a‖ ≤ 2 ^ m * ε) :
    ∃ k < 2 ^ (Fintype.card ι * m),
      incumbent f (lipschitzPoint f K a b) k - lipschitzBound f K a b (lipschitzNode f K a b k) ≤
        ε ∧ ∀ y ∈ Icc a b, incumbent f (lipschitzPoint f K a b) k ≤ f y + ε := by
  have h := isBranchAndBound_lipschitz (f := f) (K := K) hab
  obtain ⟨k, hk, hlen⟩ := exists_lt_two_pow_le_length h.injective_sel (Fintype.card ι * m)
  have hε : 0 ≤ ε :=
    nonneg_of_mul_nonneg_right ((mul_nonneg K.2 (norm_nonneg _)).trans hm) (by positivity)
  have hgap : incumbent f (lipschitzPoint f K a b) k -
      lipschitzBound f K a b (lipschitzNode f K a b k) ≤ ε := by
    have h1 := incumbent_le (f := f) (x := lipschitzPoint f K a b) (le_refl k)
    have h2 := sub_lipschitzBound_le hab hf (h.mem_sel k).1
    have h3 : (K : ℝ) * diam (bisectionSet a b (lipschitzNode f K a b k)) ≤ ε := by
      calc _ ≤ K * (‖b - a‖ / 2 ^ m) :=
            mul_le_mul_of_nonneg_left (diam_bisectionSet_le hab hlen) K.2
        _ = K * ‖b - a‖ / 2 ^ m := by ring
        _ ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          linarith
    linarith
  exact ⟨k, hk, hgap, fun y hy ↦ h.incumbent_le_add_of_sub_le (isSubdivision_bisectionSet hab)
    (isLowerBound_lipschitzBound hab hf) hε hgap hy⟩

/-- **Iteration bound for the Lipschitz method**, explicit form: for `ε > 0`, the stopping test
`incumbent - bound ≤ ε` holds at some step `k < max 1 ((2 K ‖b - a‖ / ε) ^ n)`, `n` the dimension,
and the incumbent value is then within `ε` of every value of `f` on the box. -/
theorem exists_lt_incumbent_sub_lipschitzBound_le (hab : a ≤ b)
    (hf : LipschitzOnWith K f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (k : ℝ) < max 1 ((2 * K * ‖b - a‖ / ε) ^ Fintype.card ι) ∧
      incumbent f (lipschitzPoint f K a b) k - lipschitzBound f K a b (lipschitzNode f K a b k) ≤
        ε ∧ ∀ y ∈ Icc a b, incumbent f (lipschitzPoint f K a b) k ≤ f y + ε := by
  by_cases hx : K * ‖b - a‖ ≤ ε
  · obtain ⟨k, hk, hgap⟩ :=
      exists_lt_two_pow_incumbent_sub_lipschitzBound_le hab hf (m := 0) (by simpa using hx)
    refine ⟨k, lt_max_of_lt_left ?_, hgap⟩
    simp only [mul_zero, pow_zero, Nat.lt_one_iff] at hk
    simp [hk]
  · rw [not_le] at hx
    have hx1 : 1 ≤ K * ‖b - a‖ / ε := by
      rw [le_div_iff₀ hε]
      linarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx1 one_lt_two
    rw [div_lt_iff₀ hε] at hn2
    obtain ⟨k, hk, hgap⟩ :=
      exists_lt_two_pow_incumbent_sub_lipschitzBound_le hab hf (m := n + 1) hn2.le
    refine ⟨k, lt_max_of_lt_right ?_, hgap⟩
    calc (k : ℝ) < 2 ^ (Fintype.card ι * (n + 1)) := by exact_mod_cast hk
      _ = (2 ^ (n + 1)) ^ Fintype.card ι := by rw [← pow_mul, mul_comm]
      _ ≤ (2 * K * ‖b - a‖ / ε) ^ Fintype.card ι := by
        gcongr
        calc (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
          _ ≤ 2 * (K * ‖b - a‖ / ε) := by gcongr
          _ = 2 * K * ‖b - a‖ / ε := by ring

end Lipschitz

end ConvexAnalysis
