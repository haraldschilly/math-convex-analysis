/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Box
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.List
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Convergence of branch and bound

Branch and bound minimizes `f : X → ℝ` over a feasible set `D` by splitting a set that contains `D`
into smaller and smaller pieces. Every piece carries a lower bound for `f` on its feasible part,
and the piece with the least bound is split next (best-first selection). The values of `f` at the
feasible points found so far give the incumbent, an upper bound for the infimum, and a piece may
be deleted once none of its feasible points can beat the incumbent. The run stops when the
incumbent is within `ε` of the least bound. This file proves the convergence theory of Horst and
Tuy for this scheme ([HT, Theorem IV.3][HT] and [HT, Section IV.2][HT]) and applies it to
Lipschitz functions on a box, with the bound (IV.14') of [HT, Section IV.4.1][HT] and the
bisection of rectangles of [HT, Section IV.3.2][HT]; Horst and Tuy prove convergence of such
methods in [HT, Proposition XI.3][HT] with [HT, Remark XI.1 (i)][HT].

The declarations are in the namespaces `ConvexAnalysis.BranchAndBound` and `ConvexAnalysis.Box`
(boxes and their bisection).

## Main definitions

* `ConvexAnalysis.BranchAndBound.IsSubdivision D S`: the sets `S p`, indexed by the nodes
  `p : List ι` of a finitely branching rooted tree (the children of `p` are the nodes `i :: p`),
  subdivide `D`.
* `ConvexAnalysis.BranchAndBound.IsExhaustive S`: every nested sequence of sets of the tree shrinks
  to a point [HT, Definition IV.10][HT], in the extended diameter `Metric.ediam`; for a bounded root
  this is the condition on `Metric.diam`
  (`ConvexAnalysis.BranchAndBound.IsSubdivision.isExhaustive_of_tendsto_diam`).
* `ConvexAnalysis.BranchAndBound.IsLowerBound D f S β`: `β p ≤ f y` for all `y ∈ S p ∩ D`.
* `ConvexAnalysis.BranchAndBound.incumbent f x k`: the least of the values `f (x 0), …, f (x k)`.
* `ConvexAnalysis.BranchAndBound.IsRun D f S β P sel x`: a **branch and bound run** with the
  partitions `P k`, the best-first selected nodes `sel k`, the evaluated feasible points `x k`, and
  deletion of nodes that cannot contain a point better than the incumbent.
* `ConvexAnalysis.BranchAndBound.IsConsistentRun f β sel x`: the **consistency** of Horst and Tuy
  [HT, Definition IV.4][HT]: along every nested sequence of selected nodes, the gap between the
  incumbent and the bound tends to `0`. It depends on the run.
  `ConvexAnalysis.BranchAndBound.IsConsistent D f S β` and
  `ConvexAnalysis.BranchAndBound.IsConsistentOnPaths D f S β` are run-independent conditions on the
  bounds: the gap between `f` and the bound tends to `0` along every sequence of nodes whose sets
  shrink in `Metric.ediam` (along nested sequences only, in the second form).
* `ConvexAnalysis.BranchAndBound.bestFirstPartition β`,
  `ConvexAnalysis.BranchAndBound.bestFirstNode β`: the best-first run without deletion;
  `ConvexAnalysis.BranchAndBound.bestFirstPrunedPartition D f S β pt`,
  `ConvexAnalysis.BranchAndBound.bestFirstPrunedNode D f S β pt`: the best-first run that deletes by
  bound and by infeasibility.
* `ConvexAnalysis.Box.bisectionSet a b`: the tree of longest-edge bisections of the box `Icc a b`.
* `ConvexAnalysis.BranchAndBound.IsBoxRelaxation f a b R ω`: a **box relaxation** of `f` on
  `Icc a b`, a function `R B` below `f` on every subbox `Icc B.1 B.2` with a gap at most `ω` of its
  diameter; `ConvexAnalysis.BranchAndBound.relaxationBoxBound D R B`: the infimum of `R B` over the
  feasible part of the box, its **relaxation bound**.
* `ConvexAnalysis.BranchAndBound.IsCutoffList D f S β U L`: `L` is a **breadth-first list with
  the cut-off test**, generation by generation: the nodes of the list `k + 1` are children of
  nodes of the list `k` with `β q ≤ U (k + 1)`, and every such child whose feasible part contains
  a global minimizer is kept (the list of Algorithm 11.1 of
  [Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009]; the cut-off idea is from
  [Ichida–Fujii][IchidaFujii1979]). Instances: `ConvexAnalysis.BranchAndBound.cutoffList β U`,
  which keeps all children that pass the test, and the method
  `ConvexAnalysis.BranchAndBound.cutoffNodes D S β u` with the upper bounds
  `ConvexAnalysis.BranchAndBound.cutoffUpper D S β u`, the least of the upper bounds `u q` of the
  feasible nodes generated so far, which also deletes the children without a feasible point.
* `ConvexAnalysis.BranchAndBound.lipschitzBound f K a b`,
  `ConvexAnalysis.BranchAndBound.lipschitzNode f K a b`,
  `ConvexAnalysis.BranchAndBound.lipschitzPoint f K a b`: the **Lipschitz branch and bound method**:
  the bound `f c - K r` at the center `c` of a box of radius `r` (the bound (IV.14') of
  [HT, Section IV.4.1][HT], there with the Euclidean norm), best-first selection, and evaluation at
  the centers.
* `ConvexAnalysis.BranchAndBound.IsNormal D f S β pt`: the subdivision with the bounds `β` is
  **normal** for the points `pt` at which the nodes evaluate `f`: along every nested sequence of
  nodes with feasible points, the gap `f (pt (p n)) - β (p n)` is frequently less than every
  `ε > 0`: the one-sided form of [HT, Definition VII.4][HT] and [HT, Definition VII.7][HT], which
  agrees with their form `lim inf |f (ω) - β| = 0` for lower bounds.

## Main statements

For a run `h : IsRun D f S β P sel x` on a subdivision `S` of `D`, with lower bounds `β`, and the
infimum `m` of `f` on `D` (`IsGLB (f '' D) m`; no minimizer needs to exist):

* `ConvexAnalysis.BranchAndBound.IsRun.injective_sel`: no node is selected twice, so the depth of
  the selected nodes tends to infinity (`ConvexAnalysis.BranchAndBound.IsRun.tendsto_length_sel`).
* `ConvexAnalysis.BranchAndBound.IsRun.bound_le`,
  `ConvexAnalysis.BranchAndBound.IsRun.bound_le_incumbent`: the least bound `β (sel k)` is at most
  every value of `f` on `D`, and at most the incumbent;
  `ConvexAnalysis.BranchAndBound.IsRun.incumbent_le_add_of_sub_le`: the **stopping test**
  `incumbent - β (sel k) ≤ ε` certifies that the incumbent is `ε`-optimal.
* `ConvexAnalysis.BranchAndBound.IsRun.tendsto_incumbent_of_isConsistentRun`,
  `ConvexAnalysis.BranchAndBound.IsRun.tendsto_bound_of_isConsistentRun`: **convergence of branch
  and bound** in the form of Horst and Tuy [HT, Theorem IV.3][HT], for best-first selection and with
  the infimum in place of a minimum. If the bounds are consistent along the run, the incumbent
  values decrease to `m`, and if moreover the bounds do not decrease from a node to its children,
  the least bounds increase to `m`. The subdivision need not be exhaustive. By **Kőnig's lemma**
  (`ConvexAnalysis.BranchAndBound.exists_path_of_forall_exists_le_length`), the selected nodes
  contain an infinite nested sequence (`ConvexAnalysis.BranchAndBound.IsRun.exists_nested_sel`).
* `ConvexAnalysis.BranchAndBound.IsConsistentOnPaths.isConsistentRun`: for an exhaustive
  subdivision, bounds that are consistent along nested sequences are consistent along every run
  (compare [HT, Lemma IV.5][HT], which assumes `f` continuous); hence
  `ConvexAnalysis.BranchAndBound.IsRun.tendsto_bound_of_isConsistentOnPaths` and
  `ConvexAnalysis.BranchAndBound.IsRun.tendsto_incumbent_of_isConsistentOnPaths`.
* `ConvexAnalysis.BranchAndBound.IsRun.tendsto_bound`,
  `ConvexAnalysis.BranchAndBound.IsRun.tendsto_incumbent`,
  `ConvexAnalysis.BranchAndBound.IsRun.tendsto_apply`: for an exhaustive subdivision and consistent
  lower bounds (`ConvexAnalysis.BranchAndBound.IsConsistent`), the least bounds, the incumbent
  values and the values at all evaluated points tend to `m`, with no monotonicity of the bounds
  (compare [HT, Proposition IV.3][HT], [HT, Lemma IV.5][HT] and [HT, Corollary IV.3][HT]);
  `ConvexAnalysis.BranchAndBound.IsRun.exists_isMinOn_and_tendsto` is the form for a lower
  semicontinuous `f` on a compact `D`. By **Kőnig's lemma**, an exhaustive subdivision shrinks
  uniformly in the depth (`ConvexAnalysis.BranchAndBound.IsExhaustive.exists_forall_ediam_lt`,
  `ConvexAnalysis.BranchAndBound.IsExhaustive.exists_forall_diam_lt`).
* `ConvexAnalysis.BranchAndBound.IsRun.isMinOn_of_mapClusterPt`: every cluster point of the
  evaluated points is a global minimizer (compare [HT, Corollary IV.5][HT]);
  `ConvexAnalysis.BranchAndBound.IsRun.isMinOn_of_mapClusterPt_of_isConsistentRun`: under the
  consistency of Horst and Tuy, every cluster point of points whose values are at most the incumbent
  (for example the incumbent points) is a global minimizer ([HT, Corollary IV.2][HT], there for
  continuous `f` with a bounded level set);
  `ConvexAnalysis.BranchAndBound.IsRun.isMinOn_of_mapClusterPt_of_le_incumbent` is the form for
  consistent bounds on an exhaustive subdivision.
* `ConvexAnalysis.BranchAndBound.IsRun.exists_incumbent_sub_bound_le`,
  `ConvexAnalysis.BranchAndBound.IsRun.exists_incumbent_sub_bound_le_of_isConsistentRun`: **finite
  termination**. For every `ε > 0`, the stopping test holds at a finite step, with an
  `ε`-optimal point; with the stopping rule of [HT, Remark IV.1 (iv)][HT], a consequence of
  [HT, Theorem IV.3][HT] that Horst and Tuy do not state separately.
* `ConvexAnalysis.BranchAndBound.isRun_bestFirst`,
  `ConvexAnalysis.BranchAndBound.isRun_bestFirstPruned`: the best-first runs without and with
  deletion satisfy the hypotheses, so the hypotheses are not contradictory;
  `ConvexAnalysis.BranchAndBound.IsLowerBound.forall_lt_of_lt` gives the deletion condition from a
  bound.
* `ConvexAnalysis.BranchAndBound.isLowerBound_and_isConsistent_of_mem_Icc`: **interval branch and
  bound**. The lower endpoints of an inclusion function whose width on bounded nodes tends to `0`
  with the diameter are consistent lower bounds.
* `ConvexAnalysis.BranchAndBound.IsLowerBound.isConsistent_of_uniformContinuousOn`: **bounds near
  the infimum**. For `f` uniformly continuous on a set containing the feasible parts of the nodes,
  lower bounds within `ω (diam)` of the infimum of `f` on each node, `ω t → 0`, are consistent.
* `ConvexAnalysis.BranchAndBound.isLowerBound_relaxationBoxBound`,
  `ConvexAnalysis.BranchAndBound.isConsistent_relaxationBoxBound`: **relaxation bounds on boxes**.
  On every tree of boxes, the bounds of a box relaxation are valid and, for `ω t → 0`, consistent;
  `ConvexAnalysis.BranchAndBound.relaxationBoxBound_le_relaxationBoxBound`: they increase from a
  box to a subbox if the relaxations do;
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_relaxationBoxBound` and its companions:
  convergence of best-first branch and bound with them on the bisection tree. The McCormick bounds
  of `ConvexAnalysis.McCormick` are an instance.
* `ConvexAnalysis.BranchAndBound.IsRun.eventually_forall_infDist_lt`: **the selected sets converge
  to the set of global minimizers**. For consistent bounds on an exhaustive subdivision, a compact
  `D` and a lower semicontinuous `f`, eventually every feasible point of the selected set is
  within `ε` of the set `M` of minimizers; from the level set lemma
  `ConvexAnalysis.BranchAndBound.exists_pos_forall_infDist_lt` (points of value at most
  `min f + δ` are within `ε` of `M`) and the uniform consistency
  `ConvexAnalysis.BranchAndBound.IsConsistent.exists_forall_sub_lt`. The other sets of the
  partition need not converge
  (`ConvexAnalysis.BranchAndBound.exists_isRun_not_tendsto_hausdorffDist`).
* `ConvexAnalysis.BranchAndBound.IsCutoffList.subset_iUnion`,
  `ConvexAnalysis.BranchAndBound.IsCutoffList.tendsto_hausdorffDist`: **the breadth-first list
  with the cut-off test**. If `U k` is at least the minimum, no global minimizer is lost (as
  stated after Algorithm 11.1 of [Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009]),
  and if moreover `U k` tends to the minimum, the union of the feasible parts of the listed sets
  converges to the set of minimizers in the Hausdorff distance;
  `ConvexAnalysis.BranchAndBound.IsCutoffList.tendsto_hausdorffDist_of_nonempty`: so do the whole
  sets if every listed set has a feasible point;
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_cutoffUpper`: the upper bounds
  `ConvexAnalysis.BranchAndBound.cutoffUpper` from upper bounds `u` that are consistent from above
  (`ConvexAnalysis.BranchAndBound.isConsistent_neg_comp` for values at points) decrease and
  satisfy both, and the lists `ConvexAnalysis.BranchAndBound.cutoffNodes` converge as a whole.
* `ConvexAnalysis.BranchAndBound.IsRun.bound_eq_of_eventually_mem`: a set that stays in the
  partition of a best-first run with the cut-off rule has bound equal to the minimum, if the
  least bounds and the incumbent values converge to it.
* `ConvexAnalysis.BranchAndBound.IsRun.isConsistentRun_of_isNormal_of_incumbent_le`,
  `ConvexAnalysis.BranchAndBound.IsRun.isConsistentRun_of_isNormal`: **normal subdivisions give
  consistent runs**. For lower bounds that do not decrease from a node to its children, a run on a
  normal subdivision whose incumbent at step `k` is at most `f (pt (sel k))` is consistent in the
  sense of Horst and Tuy, so the convergence theorems above apply (the step from normality to
  convergence in [HT, Theorem VII.8][HT] and [HT, Theorem VII.11][HT]);
  `ConvexAnalysis.BranchAndBound.IsRun.exists_isMinOn_and_tendsto_of_isConsistentRun` is the
  form for a lower semicontinuous `f` on a compact `D`;
  `ConvexAnalysis.BranchAndBound.IsNormal.of_tendsto`: a gap that tends to `0` along nested
  sequences gives normality; `ConvexAnalysis.BranchAndBound.IsConsistentOnPaths.isNormal`: on an
  exhaustive subdivision, bounds consistent along nested sequences are normal
  ([HT, Corollary VII.5 (1)][HT]; the conical [HT, Corollary VII.1 (1)][HT] is not covered, as
  cones do not shrink). The normal rectangular algorithm is in `RectangularBranchAndBound.lean`.

For `f` Lipschitz with constant `K` on a box `Icc a b` in `ι → ℝ`:

* `ConvexAnalysis.Box.halveLongest_iterate_card_le`, `ConvexAnalysis.Box.diam_bisectionSet_le`: `n`
  longest-edge bisections of a box in `n` dimensions halve its diameter, so the boxes at depth `n m`
  have diameter at most `‖b - a‖ / 2 ^ m`; hence
  `ConvexAnalysis.BranchAndBound.isExhaustive_bisectionSet`. Horst and Tuy state the exhaustiveness
  without proof and without a rate [HT, Section IV.3.2][HT].
* `ConvexAnalysis.BranchAndBound.isLowerBound_lipschitzBound`,
  `ConvexAnalysis.BranchAndBound.isConsistent_lipschitzBound`,
  `ConvexAnalysis.BranchAndBound.isRun_lipschitz`: the Lipschitz method is a branch and bound run
  with valid and consistent bounds;
  `ConvexAnalysis.BranchAndBound.isNormal_lipschitzBound`: the bisection tree with the Lipschitz
  bounds is normal for the centers.
* `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_lipschitz`,
  `ConvexAnalysis.BranchAndBound.monotone_lipschitzBound_lipschitzNode`: the lower bounds increase
  to `min f` and the incumbent values decrease to `min f`;
  `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_lipschitzPoint`: every cluster point of the
  evaluated centers is a global minimizer (compare [HT, Proposition XI.3][HT] and
  [HT, Remark XI.1 (i)][HT]).
* `ConvexAnalysis.BranchAndBound.exists_lt_two_pow_incumbent_sub_lipschitzBound_le`,
  `ConvexAnalysis.BranchAndBound.exists_lt_incumbent_sub_lipschitzBound_le`: **iteration bound**.
  The stopping test with tolerance `ε` holds after fewer than `max 1 ((K ‖b - a‖ / ε) ^ n)` steps,
  `n` the dimension, and the incumbent is then `ε`-optimal. This bound is not in [HT][HT], which has
  only [HT, Theorem XI.1][HT] and the passive grid (XI.4) in dimension one.

For any bounds on the bisection tree of a box in `n` dimensions:

* `ConvexAnalysis.BranchAndBound.exists_lt_two_pow_le_length`: among `2 ^ d` distinct nodes of the
  binary tree, one has depth at least `d`.
* `ConvexAnalysis.BranchAndBound.IsRun.exists_lt_two_pow_incumbent_sub_bound_le`,
  `ConvexAnalysis.BranchAndBound.IsRun.exists_lt_incumbent_sub_bound_le_rpow`: **iteration bound**
  for a gap `f (x k) - β (sel k) ≤ ω (diam)` with a monotone `ω`; for `ω t = C t ^ α`, the stopping
  test holds after fewer than `max 1 (2 ^ n (C ‖b - a‖ ^ α / ε) ^ (n / α))` steps. The Lipschitz
  iteration bounds are the case `ω t = K t / 2`.
* `ConvexAnalysis.BranchAndBound.IsRun.sub_bound_le`,
  `ConvexAnalysis.BranchAndBound.IsRun.sub_bound_le_rpow`: **rate of the lower bounds**. If the
  bounds do not decrease from a node to its children and `f y - β p ≤ C diam (S p) ^ α` at some
  feasible `y` of every feasible node, then `m - β (sel k) ≤ C (2 ‖b - a‖) ^ α (k + 1) ^ (-α / n)`.
  The convergence speed of the Moore–Skelboe algorithm is a topic of
  [Ratschek–Rokne][RatschekRokne1988]; the form here is proved from first principles.

## Implementation notes

* State of a run. The pieces are the nodes of the tree `List ι`, not sets: two nodes may carry the
  same set (for example a degenerate box), the depth of a node is its length, and each depth has
  finitely many nodes. The partition at step `k` is a finite set of nodes `P k`. The hypotheses of
  `ConvexAnalysis.BranchAndBound.IsRun` describe one step of the algorithm: the selection, the
  evaluation, `P (k + 1) ⊆ (P k \ {sel k}) ∪ children (sel k)`, and the condition under which a
  candidate may be deleted. The invariants (the partitions are antichains, no node is selected
  twice, no feasible point is lost, the ancestors of selected nodes are selected) are proved from
  them.
* Selection. Best-first selection is a special case of the bound improving selection of
  [HT, Definition IV.6][HT], which only asks that a piece with the least bound be selected after
  finitely many steps, and which may refine several pieces in one step. Every selected set contains
  a known feasible point (`ConvexAnalysis.BranchAndBound.IsRun.point_mem`), the point at which `f`
  is evaluated; the pieces of uncertain feasibility of [HT, Definition IV.2][HT] are outside this
  model. For the box `D = Icc a b`, the centers serve. The incumbent is formed from the points `x k`
  only; an implementation that also evaluates other points has an incumbent between the infimum and
  `ConvexAnalysis.BranchAndBound.incumbent f x k`, which converges as well.
* Deletion. A candidate `q` may be deleted at step `k` if `incumbent f x k < f y` for all
  `y ∈ S q ∩ D`; this covers deletion by bound (`incumbent < β q`) and by infeasibility
  (`S q ∩ D = ∅`). The inequality is strict, so that a minimizer is never deleted and the run never
  runs out of nodes; with the rule `β q ≥ incumbent` of Step k.1 of the prototype method of
  [HT, Section IV.1][HT], a run may end with an empty partition, and then the incumbent is optimal
  ([HT, Remark IV.1 (i)][HT]). The selected bound is at most the incumbent
  (`ConvexAnalysis.BranchAndBound.IsRun.bound_le_incumbent`), so best-first selection never selects
  a node that could have been deleted by bound, and deletion by bound only saves memory. Deletion by
  infeasibility is different: an infeasible node may have the least bound, and it cannot be
  selected, since every selected node must contain a feasible point, so it has to be deleted. The
  run without deletion, `ConvexAnalysis.BranchAndBound.isRun_bestFirst`, needs a feasible point in
  every node.
* Consistency. The theorems of Horst and Tuy assume `ConvexAnalysis.BranchAndBound.IsConsistentRun`,
  a condition on the run, and need no exhaustiveness: the ω-subdivisions of cones and simplices that
  Horst and Tuy use for concave minimization need not be exhaustive ([HT, Section VII.1][HT]). Horst
  and Tuy take the incumbent at the step where a piece enters the partition; here it is taken at the
  later step where the piece is selected, and since the incumbent decreases, the condition here is
  at most as strong (compare [HT, Definition IV.4][HT] and [HT, Remark IV.3 (i)][HT]). Bounds that
  do not decrease from a node to its children are the requirement of Step k.4 of
  [HT, Section IV.1][HT]; it is asked only for children with a feasible point, since the others
  are never selected. `ConvexAnalysis.BranchAndBound.IsConsistent` asks for the gap to vanish
  along every sequence of nodes whose extended diameters tend to `0`; the Lipschitz bound and
  inclusion functions satisfy it with a gap at most `K · diam`
  (`ConvexAnalysis.BranchAndBound.IsLowerBound.isConsistent`), and every lower bound above a
  consistent one is consistent (`ConvexAnalysis.BranchAndBound.IsConsistent.of_le`, the remark of
  [HT, Section IV.4.5][HT]). With an exhaustive subdivision, the
  values at all evaluated points converge, and every cluster point of them is a minimizer.
  `ConvexAnalysis.BranchAndBound.IsConsistentOnPaths` constrains the bounds along nested sequences
  only; it is a run-independent sufficient condition for
  `ConvexAnalysis.BranchAndBound.IsConsistentRun` when the subdivision is exhaustive. The
  convergence of the least bounds then needs bounds that do not decrease from a node to its
  children, which can always be arranged by taking the maximum with the bound of the parent (as
  `ConvexAnalysis.BranchAndBound.lipschitzBound` does).
* Diameters. Mathlib's `Metric.diam` is `0` for unbounded sets, so
  `ConvexAnalysis.BranchAndBound.IsExhaustive`, `ConvexAnalysis.BranchAndBound.IsConsistent` and
  `ConvexAnalysis.BranchAndBound.IsConsistentOnPaths` are stated with the extended diameter
  `Metric.ediam`, and a subdivision need not have a bounded root. With `Metric.diam`, consistency
  would test constant sequences of unbounded nodes, for example `p n = []`, and on an unbounded root
  it would force `f` to be constant on `D`. For a bounded root, both forms agree
  (`ConvexAnalysis.BranchAndBound.IsSubdivision.isExhaustive_of_tendsto_diam`,
  `ConvexAnalysis.BranchAndBound.IsSubdivision.isConsistent_iff_of_isBounded`,
  `ConvexAnalysis.BranchAndBound.IsSubdivision.isConsistentOnPaths_iff_of_isBounded`). The theorems
  that do not assume exhaustiveness (the form of Horst and Tuy, the stopping test, the best-first
  runs) need no metric on `X`, and a topology only for cluster points.
* Boxes. A box is given by its corners `B : (ι → ℝ) × (ι → ℝ)`, and `ι → ℝ` carries the sup norm,
  in which the diameter of `Icc a b` is `‖b - a‖` (`ConvexAnalysis.diam_Icc_eq_norm_sub`) and the
  Lipschitz constant `K` is taken. The center is Mathlib's `midpoint ℝ B.1 B.2`. The longest edge
  is chosen by `Finset.exists_max_image`; the halving argument does not depend on how ties are
  broken. Both halves of a box have the same edge lengths, so the edge lengths depend only on the
  depth.
* Lipschitz optimization. The method here is branch and bound with boxes, longest-edge bisection
  and the bound at the center: the bound (IV.14') of [HT, Section IV.4.1][HT] in the sup norm, the
  bisection of [HT, Section IV.3.2][HT], and the maximum with the bound of the parent of
  [HT, Section IV.4.5][HT]. It is not literally an algorithm of [HT, Chapter XI][HT], whose box
  method, Algorithm XI.4, uses another bound; [HT, Remark XI.1 (i)][HT] extends its convergence,
  [HT, Proposition XI.3][HT], to other bounds such as this one. The method of Piyavskii and
  Shubert ([HT, Section XI.1][HT]), which minimizes the saw-tooth lower envelope
  `max_j (f (x j) - K |t - x j|)` of a function of one variable, is formalized in
  `LipschitzOptimization.lean`, with direct proofs instead of its branch and bound
  interpretation ([HT, Section XI.2.1][HT]); the implementation notes there say why.
* Interval Newton. The exclusion test
  `ConvexAnalysis.not_isLocalMin_of_intervalNewton_inter_eq_empty` shows that a box contains no
  local minimizer of the objective; it does not show that no point of the box beats the
  incumbent, which the deletion rule here needs, and it misses minimizers on the boundary of `D`,
  which need not be local minimizers. It is therefore not used.
* Cut-off test. A queue processed first in, first out, as in Algorithm 11.1 of
  [Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009], handles the nodes of any tree
  generation by generation; on the bisection tree all boxes of one depth have the same edge
  lengths, so this is also the order of largest width first. For a fixed sequence `U` of upper
  bounds, one per generation, the generations are exactly `cutoffList β U`
  (`ConvexAnalysis.BranchAndBound.cutoffList`). Algorithm 11.1 updates its upper bound `UF*` box
  by box, so that a child may be tested against an earlier, larger value; its lists are still
  breadth-first lists with the cut-off test in the sense of
  `ConvexAnalysis.BranchAndBound.IsCutoffList`, with `U (k + 1)` the value of `UF*` before the
  boxes of generation `k` are processed (every value a child of generation `k + 1` is tested
  against is at most that, and at least the minimum), which only asks that no child that contains
  a global minimizer and passes the test is deleted. This also admits the deletion of infeasible
  children (test 1 (b) there) and later deletion tests that keep the global minimizers. A child is
  kept if its bound is at most `U`, so the test is not strict, unlike the deletion rule of
  `ConvexAnalysis.BranchAndBound.IsRun`; both keep every minimizer.
  `ConvexAnalysis.BranchAndBound.cutoffUpper` updates the upper bound once per generation with any
  upper bounds `u q` of the feasible nodes, which covers both the upper endpoints of an inclusion
  function (MKC use those of boxes with a feasible center) and the values at feasible points.
* Deletion of boxes without a global minimizer (monotonicity and interval Newton tests) is not
  formalized for `ConvexAnalysis.BranchAndBound.IsRun`, whose deletion rule asks that no point of
  a deleted set beats the incumbent. The lower bounds of a run stay below the minimum under such
  deletions when `f` attains its minimum (a minimizer stays in the partition), so
  `ConvexAnalysis.BranchAndBound.IsRun.bound_le` would survive; for breadth-first lists,
  `ConvexAnalysis.BranchAndBound.IsCutoffList` already admits them.
* Rates. The counting step of all rates is
  `ConvexAnalysis.BranchAndBound.exists_lt_two_pow_le_length`, through the injective heap index of
  a node; with `ConvexAnalysis.Box.diam_bisectionSet_le`, a node of depth `d` has diameter at most
  `‖b - a‖ / 2 ^ ⌊d / n⌋`.
* Mathlib has no branch and bound, Lipschitz global optimization or interval global optimization,
  and no Mathlib pull request mentions branch and bound (searched on 2026-11-30); optlib and
  ReasBook have none either; searched again on 2026-12-16 (also "Hausdorff distance", "inclusion
  function", "Moore Skelboe", "interval branch and bound", "cut-off"), with the same result, and
  on 2026-12-17 (also "normal subdivision", "exhaustive subdivision", "conical subdivision",
  "rectangular subdivision"), again with the same result.
  Mathlib has `Metric.infDist` and `Metric.hausdorffDist`, but no lemma that points of nearly
  minimal value are near the minimizers. Mathlib's Kőnig lemma
  (`exists_seq_covby_of_forall_covby_finite`) is stated for strongly atomic partial orders; the
  short direct proof for the tree of lists avoids an order instance on a type synonym of
  `List ι`.

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996.
  Chapter IV (branch and bound: Sections IV.1–IV.4, Definitions IV.2, IV.4, IV.6, IV.10,
  Theorem IV.3), Chapter VII (normal subdivisions: Definitions VII.4, VII.7, Corollary
  VII.5), Chapter XI (Lipschitz and continuous optimization: Proposition XI.3).
* [R. Horst, P. M. Pardalos, N. V. Thoai, *Introduction to Global
  Optimization*][HorstPardalosThoai2000], 2nd ed., Kluwer, 2000.
* [S. Skelboe, *Computation of rational interval functions*][Skelboe1974], BIT 14 (1974), 87–95.
* [H. Ratschek, J. Rokne, *New Computer Methods for Global Optimization*][RatschekRokne1988], Ellis
  Horwood, 1988.
* [R. E. Moore, R. B. Kearfott, M. J. Cloud, *Introduction to Interval
  Analysis*][MooreKearfottCloud2009], SIAM, 2009, Section 11.2.1 (Algorithm 11.1).
* [K. Ichida, Y. Fujii, *An interval arithmetic method for global optimization*][IchidaFujii1979],
  Computing 23 (1979), 85–97.

Related work, formalized in `LipschitzOptimization.lean`:

* [S. A. Piyavskii, *An algorithm for finding the absolute extremum of a function*][Piyavskii1972],
  USSR Comput. Math. Math. Phys. 12 (1972), 57–67.
* [B. O. Shubert, *A sequential method seeking the global maximum of a function*][Shubert1972], SIAM
  J. Numer. Anal. 9 (1972), 379–388.

## Tags

branch and bound, global optimization, exhaustive subdivision, consistent bounding, Lipschitz
optimization, bisection, interval branch and bound, Moore–Skelboe algorithm, Kőnig's lemma,
cut-off test, Hausdorff distance, rate of convergence
-/

@[expose] public section

open Set Function Filter Topology Metric
open scoped ENNReal

namespace ConvexAnalysis

namespace BranchAndBound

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

/-- The first incumbent value is the first value. -/
theorem incumbent_zero (f : X → ℝ) (x : ℕ → X) : incumbent f x 0 = f (x 0) := by
  obtain ⟨j, hj, hjk⟩ := exists_le_and_apply_eq_incumbent f x 0
  rw [← hjk, Nat.le_zero.1 hj]

/-- The incumbent value after step `k + 1` is the least of the incumbent value after step `k` and
the new value. -/
theorem incumbent_succ (f : X → ℝ) (x : ℕ → X) (k : ℕ) :
    incumbent f x (k + 1) = min (incumbent f x k) (f (x (k + 1))) := by
  refine le_antisymm (le_min (antitone_incumbent f x k.le_succ) (incumbent_le le_rfl)) ?_
  obtain ⟨j, hj, hjk⟩ := exists_le_and_apply_eq_incumbent f x (k + 1)
  rw [← hjk]
  rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj | rfl
  · exact (min_le_left _ _).trans (incumbent_le (Nat.lt_succ_iff.1 hj))
  · exact min_le_right _ _

/-- The incumbent value is the value of `f` at a point of `D`, so it is at least every lower bound
`m` of `f` on `D`. -/
theorem le_incumbent {D : Set X} {m : ℝ} (hm : ∀ y ∈ D, m ≤ f y) (hx : ∀ k, x k ∈ D) (k : ℕ) :
    m ≤ incumbent f x k := by
  obtain ⟨j, -, hj⟩ := exists_le_and_apply_eq_incumbent f x k
  exact hj ▸ hm _ (hx j)

end Incumbent

/-! ### Kőnig's lemma for the tree of lists -/

section Koenig

variable {ι : Type*}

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

end Koenig

/-! ### Branch and bound runs -/

section Run

variable {X : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The candidates for the partition after a branching step: the partition `P` without the
selected node `p`, and the children of `p`. -/
def candidates (P : Finset (List ι)) (p : List ι) : Finset (List ι) :=
  P.erase p ∪ Finset.univ.image (· :: p)

/-- The candidates are the other nodes of the partition and the children of the selected node. -/
theorem mem_candidates {P : Finset (List ι)} {p q : List ι} :
    q ∈ candidates P p ↔ (q ≠ p ∧ q ∈ P) ∨ ∃ i, q = i :: p := by
  simp [candidates, eq_comm]

/-- `IsLowerBound D f S β`: `β p` is a lower bound of `f` on the feasible part `S p ∩ D` of the
node `p`. -/
def IsLowerBound (D : Set X) (f : X → ℝ) (S : List ι → Set X) (β : List ι → ℝ) : Prop :=
  ∀ p, ∀ y ∈ S p ∩ D, β p ≤ f y

omit [Fintype ι] [DecidableEq ι] in
/-- **Deletion by bound**: if a value `c` (for example the incumbent value) is less than the lower
bound `β q`, then it is less than every value of `f` on the feasible part of `q`, so the
deletion condition of `ConvexAnalysis.BranchAndBound.IsRun` holds for `q`. -/
theorem IsLowerBound.forall_lt_of_lt {D : Set X} {f : X → ℝ} {S : List ι → Set X}
    {β : List ι → ℝ} (hβ : IsLowerBound D f S β) {c : ℝ} {q : List ι} (h : c < β q) :
    ∀ y ∈ S q ∩ D, c < f y :=
  fun y hy ↦ h.trans_le (hβ q y hy)

/-- `IsRun D f S β P sel x`: a **branch and bound run** for minimizing `f` over `D` on the
subdivision tree `S` with the bounds `β`. At step `k`, the current partition is the finite set of
nodes `P k`, starting with the root, `P 0 = {[]}`. The run selects a node `sel k ∈ P k` with the
least bound (**best-first selection**), evaluates `f` at a feasible point `x k ∈ S (sel k) ∩ D`,
and replaces `sel k` by its children. The next partition `P (k + 1)` consists of candidates
(`ConvexAnalysis.BranchAndBound.candidates`), and a candidate `q` may be deleted only if no
feasible point of `S q` is as good as the incumbent: `incumbent f x k < f y` for all
`y ∈ S q ∩ D`, for example because `incumbent f x k < β q`
(`ConvexAnalysis.BranchAndBound.IsLowerBound.forall_lt_of_lt`), or because `S q ∩ D = ∅`.

Best-first selection is a special case of the bound improving selection of
[HT, Definition IV.6][HT], which only asks that a piece with the least bound be selected after
finitely many steps, and which may refine several pieces in one step. Every selected set contains
a known feasible point (`point_mem`); the pieces of uncertain feasibility of
[HT, Definition IV.2][HT] are outside this model. -/
structure IsRun (D : Set X) (f : X → ℝ) (S : List ι → Set X) (β : List ι → ℝ)
    (P : ℕ → Finset (List ι)) (sel : ℕ → List ι) (x : ℕ → X) : Prop where
  /-- The run starts with the root. -/
  part_zero : P 0 = {[]}
  /-- The selected node belongs to the current partition. -/
  sel_mem : ∀ k, sel k ∈ P k
  /-- Best-first selection: the selected node has the least bound. -/
  le_of_mem : ∀ k, ∀ q ∈ P k, β (sel k) ≤ β q
  /-- The evaluated point is a feasible point of the selected set. -/
  point_mem : ∀ k, x k ∈ S (sel k) ∩ D
  /-- The selected node is replaced by its children. -/
  part_succ_subset : ∀ k, P (k + 1) ⊆ candidates (P k) (sel k)
  /-- A candidate is deleted only if none of its feasible points is as good as the incumbent. -/
  lt_of_notMem : ∀ k, ∀ q ∈ candidates (P k) (sel k), q ∉ P (k + 1) →
    ∀ y ∈ S q ∩ D, incumbent f x k < f y

/-- No feasible point is lost, from the deletion rule alone: every `y ∈ D` lies in a set of the
current partition, or was deleted at an earlier step `j`, at which `c j < f y`. -/
private theorem exists_mem_or_exists_lt_of_forall_notMem {D : Set X} {f : X → ℝ}
    {S : List ι → Set X} {P : ℕ → Finset (List ι)} {sel : ℕ → List ι} {c : ℕ → ℝ}
    (h0 : P 0 = {[]})
    (hdel : ∀ k, ∀ q ∈ candidates (P k) (sel k), q ∉ P (k + 1) → ∀ y ∈ S q ∩ D, c k < f y)
    (hroot : D ⊆ S []) (hcover : ∀ p, S p ∩ D ⊆ ⋃ i, S (i :: p)) {y : X} (hy : y ∈ D)
    (k : ℕ) : (∃ q ∈ P k, y ∈ S q) ∨ ∃ j < k, c j < f y := by
  induction k with
  | zero => exact Or.inl ⟨[], by simp [h0], hroot hy⟩
  | succ k ih =>
    rcases ih with ⟨q, hq, hyq⟩ | ⟨j, hj, hlt⟩
    · obtain ⟨q', hq', hyq'⟩ : ∃ q' ∈ candidates (P k) (sel k), y ∈ S q' := by
        by_cases hqs : q = sel k
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover _ ⟨hqs ▸ hyq, hy⟩)
          exact ⟨i :: sel k, mem_candidates.2 (Or.inr ⟨i, rfl⟩), hi⟩
        · exact ⟨q, mem_candidates.2 (Or.inl ⟨hqs, hq⟩), hyq⟩
      by_cases hmem : q' ∈ P (k + 1)
      · exact Or.inl ⟨q', hmem, hyq'⟩
      · exact Or.inr ⟨k, k.lt_succ_self, hdel k q' hq' hmem y ⟨hyq', hy⟩⟩
    · exact Or.inr ⟨j, hj.trans k.lt_succ_self, hlt⟩

variable {D : Set X} {f : X → ℝ} {S : List ι → Set X} {β : List ι → ℝ}
  {P : ℕ → Finset (List ι)} {sel : ℕ → List ι} {x : ℕ → X}

namespace IsRun

/-- The partitions of a run are antichains for the descendant relation, and a node selected
earlier is never a descendant of a node of a later partition. -/
private theorem suffix_invariant (h : IsRun D f S β P sel x) (k : ℕ) :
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
theorem injective_sel (h : IsRun D f S β P sel x) : Injective sel := by
  intro j k hjk
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (h.suffix_invariant k).2 j hlt _ (h.sel_mem k) (hjk ▸ List.suffix_refl _)
  · exact (h.suffix_invariant j).2 k hlt _ (h.sel_mem j) (hjk ▸ List.suffix_refl _)

/-- The depth of the selected nodes tends to infinity. -/
theorem tendsto_length_sel (h : IsRun D f S β P sel x) :
    Tendsto (fun k ↦ (sel k).length) atTop atTop := by
  have h1 : Tendsto sel atTop cofinite := Nat.cofinite_eq_atTop ▸ h.injective_sel.tendsto_cofinite
  have h2 : Tendsto List.length (cofinite : Filter (List ι)) atTop :=
    tendsto_atTop.2 fun d ↦ eventually_cofinite.2 (by simpa using List.finite_length_lt ι d)
  exact h2.comp h1

/-- Every node of a partition other than the root is a child of a node selected earlier. -/
theorem eq_nil_or_exists_eq_cons_sel (h : IsRun D f S β P sel x) {k : ℕ}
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
theorem mem_range_sel_of_append_mem (h : IsRun D f S β P sel x) {t p : List ι}
    (hp : t ++ p ∈ range sel) : p ∈ range sel := by
  induction t with
  | nil => simpa using hp
  | cons i t ih =>
    obtain ⟨k, hk⟩ := hp
    rcases h.eq_nil_or_exists_eq_cons_sel (hk ▸ h.sel_mem k) with h0 | ⟨i', j, -, hj⟩
    · simp at h0
    · rw [List.cons_append] at hj
      exact ih ⟨j, (List.cons.inj hj).2.symm⟩

/-- **Kőnig's lemma** for a run: the selected nodes contain an infinite nested sequence
`sel (s 0), sel (s 1), …`, each a child of the previous one. -/
theorem exists_nested_sel (h : IsRun D f S β P sel x) :
    ∃ s : ℕ → ℕ, ∀ n, ∃ i, sel (s (n + 1)) = i :: sel (s n) := by
  obtain ⟨path, -, hpath, hmem⟩ := exists_path_of_forall_exists_le_length (G := range sel)
    (fun _ _ hp ↦ h.mem_range_sel_of_append_mem hp) fun d ↦ by
      obtain ⟨k, hk⟩ := (h.tendsto_length_sel.eventually_ge_atTop d).exists
      exact ⟨sel k, mem_range_self k, hk⟩
  choose s hs using hmem
  exact ⟨s, fun n ↦ by rw [hs, hs]; exact hpath n⟩

/-- If the bounds do not decrease from a node to its children with a feasible point, then the
bounds of the selected nodes increase. -/
theorem monotone_bound (h : IsRun D f S β P sel x)
    (hmono : ∀ p i, (S (i :: p) ∩ D).Nonempty → β p ≤ β (i :: p)) : Monotone fun k ↦ β (sel k) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases mem_candidates.1 (h.part_succ_subset k (h.sel_mem (k + 1))) with ⟨-, hq⟩ | ⟨i, hi⟩
  · exact h.le_of_mem k _ hq
  · rw [hi]
    exact hmono _ i ⟨x (k + 1), hi ▸ h.point_mem (k + 1)⟩

end IsRun

/-- `IsConsistentRun f β sel x`: the bounds are **consistent** along the run in the sense of Horst
and Tuy [HT, Definition IV.4][HT]: along every nested sequence of selected nodes
`sel (s 0), sel (s 1), …` (each a child of the previous one), the gap
`incumbent f x (s n) - β (sel (s n))` between the incumbent value and the bound tends to `0`. Unlike
`ConvexAnalysis.BranchAndBound.IsConsistent` and
`ConvexAnalysis.BranchAndBound.IsConsistentOnPaths`, it depends on the run, and it does not ask the
sets to shrink. Horst and Tuy take the incumbent at the step where the piece enters the partition,
here at the later step where it is selected; their requirement that every unfathomed piece can be
refined holds automatically in the tree. -/
def IsConsistentRun (f : X → ℝ) (β : List ι → ℝ) (sel : ℕ → List ι) (x : ℕ → X) : Prop :=
  ∀ s : ℕ → ℕ, (∀ n, ∃ i, sel (s (n + 1)) = i :: sel (s n)) →
    Tendsto (fun n ↦ incumbent f x (s n) - β (sel (s n))) atTop (𝓝 0)

/-- A node of `P` with the least bound `β`, if `P` is nonempty (and `[]` otherwise). -/
noncomputable def argminBound (β : List ι → ℝ) (P : Finset (List ι)) : List ι :=
  if h : P.Nonempty then (P.exists_min_image β h).choose else []

omit [Fintype ι] [DecidableEq ι] in
/-- A node with the least bound belongs to `P`, if `P` is nonempty. -/
theorem argminBound_mem {β : List ι → ℝ} {P : Finset (List ι)} (h : P.Nonempty) :
    argminBound β P ∈ P := by
  simp only [argminBound, h, ↓reduceDIte]
  exact (P.exists_min_image β h).choose_spec.1

omit [Fintype ι] [DecidableEq ι] in
/-- A node with the least bound has the least bound. -/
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

/-- The partitions of the best-first run without deletion are nonempty. -/
theorem nonempty_bestFirstPartition [Nonempty ι] (β : List ι → ℝ) (k : ℕ) :
    (bestFirstPartition β k).Nonempty := by
  cases k with
  | zero => exact Finset.singleton_nonempty _
  | succ k =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i :: _, mem_candidates.2 (Or.inr ⟨i, rfl⟩)⟩

/-- The best-first run without deletion is a branch and bound run as soon as every node has a
feasible point `pt p ∈ S p ∩ D`, at which `f` is evaluated. -/
theorem isRun_bestFirst [Nonempty ι] {pt : List ι → X} (hpt : ∀ p, pt p ∈ S p ∩ D) :
    IsRun D f S β (bestFirstPartition β) (bestFirstNode β) fun k ↦ pt (bestFirstNode β k) where
  part_zero := rfl
  sel_mem k := argminBound_mem (nonempty_bestFirstPartition β k)
  le_of_mem _ _ hq := argminBound_le hq
  point_mem _ := hpt _
  part_succ_subset _ := subset_rfl
  lt_of_notMem _ _ hq hnq := absurd hq hnq

open scoped Classical in
/-- The state of the **best-first run with deletion** after step `k`: the partition, and the
incumbent value at the points `pt (sel j)`, `j ≤ k`. At every step, a node with the least bound is
selected, and a candidate `q` is deleted if the incumbent value is less than `β q` (deletion by
bound) or if `S q ∩ D = ∅` (deletion by infeasibility). -/
noncomputable def bestFirstPrunedState (D : Set X) (f : X → ℝ) (S : List ι → Set X)
    (β : List ι → ℝ) (pt : List ι → X) : ℕ → Finset (List ι) × ℝ
  | 0 => ({[]}, f (pt []))
  | k + 1 =>
    let s := bestFirstPrunedState D f S β pt k
    let P := (candidates s.1 (argminBound β s.1)).filter fun q ↦ β q ≤ s.2 ∧ (S q ∩ D).Nonempty
    (P, min s.2 (f (pt (argminBound β P))))

/-- The partitions of the best-first run that deletes by bound and by infeasibility. -/
noncomputable def bestFirstPrunedPartition (D : Set X) (f : X → ℝ) (S : List ι → Set X)
    (β : List ι → ℝ) (pt : List ι → X) (k : ℕ) : Finset (List ι) :=
  (bestFirstPrunedState D f S β pt k).1

/-- The node selected at step `k` of the best-first run that deletes by bound and by
infeasibility. -/
noncomputable def bestFirstPrunedNode (D : Set X) (f : X → ℝ) (S : List ι → Set X)
    (β : List ι → ℝ) (pt : List ι → X) (k : ℕ) : List ι :=
  argminBound β (bestFirstPrunedPartition D f S β pt k)

/-- The second component of `ConvexAnalysis.BranchAndBound.bestFirstPrunedState` is the incumbent
value. -/
theorem bestFirstPrunedState_snd (pt : List ι → X) (k : ℕ) :
    (bestFirstPrunedState D f S β pt k).2 =
      incumbent f (fun j ↦ pt (bestFirstPrunedNode D f S β pt j)) k := by
  induction k with
  | zero =>
    rw [incumbent_zero]
    have h0 : bestFirstPrunedNode D f S β pt 0 ∈ ({[]} : Finset (List ι)) :=
      argminBound_mem (Finset.singleton_nonempty _)
    rw [Finset.mem_singleton.1 h0]
    rfl
  | succ k ih =>
    rw [incumbent_succ, ← ih]
    rfl

/-- A node of the partition after step `k + 1` of the best-first run with deletion is a
candidate whose bound is at most the incumbent value and whose set contains a feasible point. -/
theorem mem_bestFirstPrunedPartition_succ {pt : List ι → X} {k : ℕ} {q : List ι} :
    q ∈ bestFirstPrunedPartition D f S β pt (k + 1) ↔
      q ∈ candidates (bestFirstPrunedPartition D f S β pt k) (bestFirstPrunedNode D f S β pt k) ∧
        β q ≤ incumbent f (fun j ↦ pt (bestFirstPrunedNode D f S β pt j)) k ∧
          (S q ∩ D).Nonempty := by
  classical
  rw [← bestFirstPrunedState_snd]
  exact Finset.mem_filter

end Run

/-! ### Subdivision trees and bounds -/

section Tree

variable {X : Type*} {ι : Type*}

/-- `IsSubdivision D S`: the sets `S p` form a **subdivision tree** of the feasible set `D`. The
nodes are the lists `p : List ι`, the root is `[]`, and the children of `p` are the nodes `i :: p`
(so `p` lists the branching decisions from the last to the first). The root contains `D`, every
child lies in its parent, and the children cover the feasible part of their parent. No metric is
needed. -/
structure IsSubdivision (D : Set X) (S : List ι → Set X) : Prop where
  /-- The root contains the feasible set. -/
  subset_root : D ⊆ S []
  /-- Every child lies in its parent. -/
  subset_parent : ∀ p i, S (i :: p) ⊆ S p
  /-- The children cover the feasible part of their parent. -/
  inter_subset_iUnion : ∀ p, S p ∩ D ⊆ ⋃ i, S (i :: p)

/-- The set of a descendant lies in the set of the node. -/
theorem IsSubdivision.subset_append {D : Set X} {S : List ι → Set X} (hS : IsSubdivision D S)
    (t p : List ι) : S (t ++ p) ⊆ S p := by
  induction t with
  | nil => exact subset_rfl
  | cons i t ih => exact (hS.subset_parent _ i).trans ih

/-- A subdivision tree of `D` is a subdivision tree of every subset of `D`, for example of `D`
intersected with a feasible set. -/
theorem IsSubdivision.mono {D D' : Set X} {S : List ι → Set X} (hS : IsSubdivision D S)
    (h : D' ⊆ D) : IsSubdivision D' S where
  subset_root := h.trans hS.subset_root
  subset_parent := hS.subset_parent
  inter_subset_iUnion p := (inter_subset_inter_right _ h).trans (hS.inter_subset_iUnion p)

/-- Every cluster point of points `y k ∈ D` whose values tend to the infimum `m` of `f` on the
closed set `D` minimizes the lower semicontinuous `f` on `D`. -/
private theorem isMinOn_of_mapClusterPt_of_tendsto [TopologicalSpace X] {D : Set X} {f : X → ℝ}
    {y : ℕ → X} {m : ℝ}
    (hm : IsGLB (f '' D) m) (hyD : ∀ k, y k ∈ D) (hy : Tendsto (fun k ↦ f (y k)) atTop (𝓝 m))
    (hD : IsClosed D) (hf : LowerSemicontinuousOn f D) {z : X} (hz : MapClusterPt z atTop y) :
    z ∈ D ∧ IsMinOn f D z := by
  have hzD : z ∈ D := hD.mem_of_mapClusterPt hz (Eventually.of_forall hyD)
  refine ⟨hzD, isMinOn_iff.2 fun w hw ↦ le_trans ?_ (hm.1 ⟨w, hw, rfl⟩)⟩
  by_contra! hlt
  obtain ⟨c, hmc, hcz⟩ := exists_between hlt
  have h1 : ∀ᶠ w in 𝓝 z, w ∈ D → c < f w := eventually_nhdsWithin_iff.1 (hf z hzD c hcz)
  have h2 : ∀ᶠ k in atTop, f (y k) < c := hy.eventually (gt_mem_nhds hmc)
  obtain ⟨k, hk1, hk2⟩ := ((hz.frequently h1).and_eventually h2).exists
  exact (hk1 (hyD k)).not_gt hk2

end Tree

section Metric

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*}

/-- `IsExhaustive S`: the subdivision is **exhaustive** in the sense of Horst and Tuy
[HT, Definition IV.10][HT]: every nested sequence of sets of the tree (each the child of the
previous one) shrinks to at most a point, `ediam (S (p n)) → 0`. Horst and Tuy use the Euclidean
diameter of subsets of `ℝⁿ`; here `X` is any pseudometric space. The extended diameter
`Metric.ediam` is used because `Metric.diam` is `0` for unbounded sets; for a tree with a bounded
root the condition is `diam (S (p n)) → 0`
(`ConvexAnalysis.BranchAndBound.IsSubdivision.isExhaustive_of_tendsto_diam`), and it implies this
(`ConvexAnalysis.BranchAndBound.IsExhaustive.tendsto_diam`). -/
def IsExhaustive (S : List ι → Set X) : Prop :=
  ∀ p : ℕ → List ι, (∀ n, ∃ i, p (n + 1) = i :: p n) →
    Tendsto (fun n ↦ ediam (S (p n))) atTop (𝓝 0)

/-- `IsConsistent D f S β`: the bounds are **consistent** along every sequence of nodes whose sets
shrink: if `ediam (S (p n)) → 0`, then the gap `f (y n) - β (p n)` tends to `0` for all feasible
points `y n ∈ S (p n) ∩ D`. It does not depend on a run. The extended diameter `Metric.ediam` is
used for the reason given at `ConvexAnalysis.BranchAndBound.IsExhaustive`; for a tree with a bounded
root this is the condition on `Metric.diam`
(`ConvexAnalysis.BranchAndBound.IsSubdivision.isConsistent_iff_of_isBounded`). -/
def IsConsistent (D : Set X) (f : X → ℝ) (S : List ι → Set X) (β : List ι → ℝ) : Prop :=
  ∀ (p : ℕ → List ι) (y : ℕ → X), (∀ n, y n ∈ S (p n) ∩ D) →
    Tendsto (fun n ↦ ediam (S (p n))) atTop (𝓝 0) →
    Tendsto (fun n ↦ f (y n) - β (p n)) atTop (𝓝 0)

/-- `IsConsistentOnPaths D f S β`: the bounds are consistent along nested sequences: along every
nested sequence of nodes (each a child of the previous one) whose sets shrink,
`ediam (S (p n)) → 0`, the gap `f (y n) - β (p n)` tends to `0` for all feasible points
`y n ∈ S (p n) ∩ D`. It is weaker than `ConvexAnalysis.BranchAndBound.IsConsistent`, and it is a
run-independent sufficient condition for the consistency of Horst and Tuy
(`ConvexAnalysis.BranchAndBound.IsConsistentRun`) on an exhaustive subdivision
(`ConvexAnalysis.BranchAndBound.IsConsistentOnPaths.isConsistentRun`). For a tree with a bounded
root, `Metric.diam` may replace `Metric.ediam`
(`ConvexAnalysis.BranchAndBound.IsSubdivision.isConsistentOnPaths_iff_of_isBounded`). -/
def IsConsistentOnPaths (D : Set X) (f : X → ℝ) (S : List ι → Set X) (β : List ι → ℝ) : Prop :=
  ∀ (p : ℕ → List ι) (y : ℕ → X), (∀ n, ∃ i, p (n + 1) = i :: p n) →
    (∀ n, y n ∈ S (p n) ∩ D) → Tendsto (fun n ↦ ediam (S (p n))) atTop (𝓝 0) →
    Tendsto (fun n ↦ f (y n) - β (p n)) atTop (𝓝 0)

/-- Consistent bounds are consistent along nested sequences. -/
theorem IsConsistent.isConsistentOnPaths {D : Set X} {f : X → ℝ} {S : List ι → Set X}
    {β : List ι → ℝ} (h : IsConsistent D f S β) : IsConsistentOnPaths D f S β :=
  fun p y _ hy hd ↦ h p y hy hd

/-- The sets of a subdivision tree with a bounded root are bounded. -/
theorem IsSubdivision.isBounded {D : Set X} {S : List ι → Set X} (hS : IsSubdivision D S)
    (hb : Bornology.IsBounded (S [])) (p : List ι) : Bornology.IsBounded (S p) :=
  hb.subset (by simpa using hS.subset_append p [])

/-- If the extended diameters tend to `0`, so do the diameters. -/
private theorem tendsto_diam_of_tendsto_ediam {s : ℕ → Set X}
    (h : Tendsto (fun n ↦ ediam (s n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ diam (s n)) atTop (𝓝 0) :=
  (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- For bounded sets, the extended diameters tend to `0` if and only if the diameters do. -/
private theorem tendsto_ediam_iff_of_isBounded {s : ℕ → Set X}
    (hb : ∀ n, Bornology.IsBounded (s n)) :
    Tendsto (fun n ↦ ediam (s n)) atTop (𝓝 0) ↔ Tendsto (fun n ↦ diam (s n)) atTop (𝓝 0) := by
  refine ⟨tendsto_diam_of_tendsto_ediam, fun h ↦ ?_⟩
  have e : ∀ n, ediam (s n) = ENNReal.ofReal (diam (s n)) := fun n ↦
    (ENNReal.ofReal_toReal (hb n).ediam_ne_top).symm
  simp_rw [e]
  simpa using ENNReal.tendsto_ofReal h

/-- On a subdivision tree with a bounded root, `ConvexAnalysis.BranchAndBound.IsConsistent` may be
stated with `Metric.diam` in place of `Metric.ediam`. -/
theorem IsSubdivision.isConsistent_iff_of_isBounded {D : Set X} {f : X → ℝ}
    {S : List ι → Set X} {β : List ι → ℝ} (hS : IsSubdivision D S)
    (hb : Bornology.IsBounded (S [])) :
    IsConsistent D f S β ↔ ∀ (p : ℕ → List ι) (y : ℕ → X), (∀ n, y n ∈ S (p n) ∩ D) →
      Tendsto (fun n ↦ diam (S (p n))) atTop (𝓝 0) →
      Tendsto (fun n ↦ f (y n) - β (p n)) atTop (𝓝 0) := by
  refine forall_congr' fun p ↦ forall_congr' fun y ↦ forall_congr' fun _ ↦ ?_
  rw [tendsto_ediam_iff_of_isBounded fun n ↦ hS.isBounded hb (p n)]

/-- On a subdivision tree with a bounded root, `ConvexAnalysis.BranchAndBound.IsConsistentOnPaths`
may be stated with `Metric.diam` in place of `Metric.ediam`. -/
theorem IsSubdivision.isConsistentOnPaths_iff_of_isBounded {D : Set X} {f : X → ℝ}
    {S : List ι → Set X} {β : List ι → ℝ} (hS : IsSubdivision D S)
    (hb : Bornology.IsBounded (S [])) :
    IsConsistentOnPaths D f S β ↔ ∀ (p : ℕ → List ι) (y : ℕ → X),
      (∀ n, ∃ i, p (n + 1) = i :: p n) → (∀ n, y n ∈ S (p n) ∩ D) →
      Tendsto (fun n ↦ diam (S (p n))) atTop (𝓝 0) →
      Tendsto (fun n ↦ f (y n) - β (p n)) atTop (𝓝 0) := by
  refine forall_congr' fun p ↦ forall_congr' fun y ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ ?_
  rw [tendsto_ediam_iff_of_isBounded fun n ↦ hS.isBounded hb (p n)]

/-- Along a nested sequence of an exhaustive subdivision, the diameters tend to `0`. -/
theorem IsExhaustive.tendsto_diam {S : List ι → Set X} (hex : IsExhaustive S) {p : ℕ → List ι}
    (hp : ∀ n, ∃ i, p (n + 1) = i :: p n) :
    Tendsto (fun n ↦ diam (S (p n))) atTop (𝓝 0) :=
  tendsto_diam_of_tendsto_ediam (hex p hp)

/-- A subdivision tree with a bounded root is exhaustive if the diameters tend to `0` along every
nested sequence. -/
theorem IsSubdivision.isExhaustive_of_tendsto_diam {D : Set X} {S : List ι → Set X}
    (hS : IsSubdivision D S) (hb : Bornology.IsBounded (S []))
    (h : ∀ p : ℕ → List ι, (∀ n, ∃ i, p (n + 1) = i :: p n) →
      Tendsto (fun n ↦ diam (S (p n))) atTop (𝓝 0)) : IsExhaustive S :=
  fun p hp ↦ (tendsto_ediam_iff_of_isBounded fun n ↦ hS.isBounded hb (p n)).2 (h p hp)

/-- **Kőnig's lemma** for exhaustive subdivisions: if every nested sequence of sets of a finitely
branching subdivision tree shrinks, then the sets shrink uniformly in the depth: for every
`δ > 0`, all nodes of depth at least some `d` have sets of extended diameter `< δ`. -/
theorem IsExhaustive.exists_forall_ediam_lt [Finite ι] {D : Set X} {S : List ι → Set X}
    (hex : IsExhaustive S) (hS : IsSubdivision D S) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ d, ∀ p : List ι, d ≤ p.length → ediam (S p) < δ := by
  by_contra! hcon
  obtain ⟨path, -, hpath, hdiam⟩ := exists_path_of_forall_exists_le_length
    (G := {p | δ ≤ ediam (S p)})
    (fun t p h ↦ le_trans h (ediam_mono (hS.subset_append t p)))
    fun d ↦ (hcon d).imp fun p hp ↦ ⟨hp.2, hp.1⟩
  obtain ⟨n, hn⟩ := ((hex path hpath).eventually (gt_mem_nhds hδ)).exists
  exact (hdiam n).not_gt hn

/-- **Kőnig's lemma** for exhaustive subdivisions, with `Metric.diam`: for every `δ > 0`, all
nodes of depth at least some `d` have sets of diameter `< δ`
(`ConvexAnalysis.BranchAndBound.IsExhaustive.exists_forall_ediam_lt`). -/
theorem IsExhaustive.exists_forall_diam_lt [Finite ι] {D : Set X} {S : List ι → Set X}
    (hex : IsExhaustive S) (hS : IsSubdivision D S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d, ∀ p : List ι, d ≤ p.length → diam (S p) < δ :=
  (hex.exists_forall_ediam_lt hS (ENNReal.ofReal_pos.2 hδ)).imp fun _ hd p hp ↦
    ENNReal.toReal_lt_of_lt_ofReal (hd p hp)

/-- On an exhaustive subdivision, the extended diameters of the sets of nodes whose depth tends to
infinity tend to `0`, nested or not. -/
theorem IsExhaustive.tendsto_ediam_of_tendsto_length [Finite ι] {D : Set X} {S : List ι → Set X}
    (hex : IsExhaustive S) (hS : IsSubdivision D S) {p : ℕ → List ι}
    (hp : Tendsto (fun k ↦ (p k).length) atTop atTop) :
    Tendsto (fun k ↦ ediam (S (p k))) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ (ENNReal.not_lt_zero ha).elim, fun δ hδ ↦ ?_⟩
  obtain ⟨d, hd⟩ := hex.exists_forall_ediam_lt hS hδ
  exact (hp.eventually_ge_atTop d).mono fun k hk ↦ hd _ hk

/-- **Uniform consistency**: on an exhaustive subdivision, consistent bounds are uniformly
consistent in the depth: for every `η > 0`, the gap `f y - β p` is less than `η` at all feasible
points of all nodes of depth at least some `d`. -/
theorem IsConsistent.exists_forall_sub_lt [Finite ι] {D : Set X} {f : X → ℝ}
    {S : List ι → Set X} {β : List ι → ℝ} (hc : IsConsistent D f S β) (hex : IsExhaustive S)
    (hS : IsSubdivision D S) {η : ℝ} (hη : 0 < η) :
    ∃ d, ∀ p : List ι, d ≤ p.length → ∀ y ∈ S p ∩ D, f y - β p < η := by
  by_contra! h
  choose p hp y hy hle using h
  obtain ⟨d, hd⟩ := ((hc p y hy (hex.tendsto_ediam_of_tendsto_length hS
    (tendsto_atTop_mono hp tendsto_id))).eventually (gt_mem_nhds hη)).exists
  exact (hle d).not_gt hd

/-- Lower bounds whose gap on a bounded node is at most `ω` of the diameter of its set, with
`ω t → 0` as `t → 0`, are consistent. Nothing is asked of unbounded nodes, since the sets of a
sequence of nodes with `ediam (S (p n)) → 0` are eventually bounded. -/
theorem IsLowerBound.isConsistent {D : Set X} {f : X → ℝ} {S : List ι → Set X}
    {β : List ι → ℝ} (hβ : IsLowerBound D f S β) {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (h : ∀ p, Bornology.IsBounded (S p) → ∀ y ∈ S p ∩ D, f y - β p ≤ ω (diam (S p))) :
    IsConsistent D f S β := by
  intro p y hy hd
  have hb : ∀ᶠ n in atTop, Bornology.IsBounded (S (p n)) :=
    (hd.eventually (gt_mem_nhds ENNReal.zero_lt_top)).mono fun _ hn ↦
      isBounded_iff_ediam_ne_top.2 hn.ne
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hω.comp (tendsto_diam_of_tendsto_ediam hd))
    (Eventually.of_forall fun n ↦ sub_nonneg.2 (hβ _ _ (hy n)))
    (hb.mono fun n hn ↦ h _ hn _ (hy n))

/-- Lower bounds that are at least consistent lower bounds on the nodes with a feasible point are
consistent: the gap `f y - β' p` lies between `0` and `f y - β p`. This is the remark of
[HT, Section IV.4.5][HT] that a strongly consistent bound `β` may be replaced by any bound `β'`
with `β ≤ β' ≤ f`. -/
theorem IsConsistent.of_le {D : Set X} {f : X → ℝ} {S : List ι → Set X} {β β' : List ι → ℝ}
    (hc : IsConsistent D f S β) (hβ' : IsLowerBound D f S β')
    (hle : ∀ p, (S p ∩ D).Nonempty → β p ≤ β' p) : IsConsistent D f S β' := by
  intro p y hy hd
  exact squeeze_zero (fun n ↦ sub_nonneg.2 (hβ' _ _ (hy n)))
    (fun n ↦ sub_le_sub_left (hle _ ⟨_, hy n⟩) _) (hc p y hy hd)

/-- **Bounds near the infimum are consistent**: for `f` uniformly continuous on a set `E` that
contains the feasible part of every node, lower bounds `β p` that are at least the infimum of `f`
on `S p ∩ E` minus `ω (diam (S p))`, with `ω t → 0` as `t → 0`, are consistent. The infimum enters
through its lower bounds `c`, so that it need not be attained. With `E` the root box this covers
the optimal value of a relaxation whose gap to `f` on a node is at most `ω` of its diameter, such
as the relaxation bounds `ConvexAnalysis.BranchAndBound.relaxationBoxBound` (McCormick, αBB); with
`E` the root and `ω = 0`, the infimum of `f` on the whole node
(`ConvexAnalysis.Simplicial.isConsistent_minBound`). Nothing is asked of unbounded nodes or of
nodes without a feasible point. -/
theorem IsLowerBound.isConsistent_of_uniformContinuousOn {D E : Set X} {f : X → ℝ}
    {S : List ι → Set X} {β : List ι → ℝ} (hβ : IsLowerBound D f S β)
    (hf : UniformContinuousOn f E) (hSE : ∀ p, S p ∩ D ⊆ E) {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (h : ∀ p, Bornology.IsBounded (S p) → (S p ∩ D).Nonempty →
      ∀ c : ℝ, (∀ y ∈ S p ∩ E, c ≤ f y) → c - ω (diam (S p)) ≤ β p) :
    IsConsistent D f S β := by
  intro q y hy hd
  rw [Metric.uniformContinuousOn_iff] at hf
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (sub_nonneg.2 (hβ _ _ (hy n))), fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := hf (ε / 2) (half_pos hε)
  have hb : ∀ᶠ n in atTop, Bornology.IsBounded (S (q n)) :=
    (hd.eventually (gt_mem_nhds ENNReal.zero_lt_top)).mono fun _ hn ↦
      isBounded_iff_ediam_ne_top.2 hn.ne
  have hωε : ∀ᶠ n in atTop, ω (diam (S (q n))) < ε / 2 :=
    (hω.comp (tendsto_diam_of_tendsto_ediam hd)).eventually (gt_mem_nhds (half_pos hε))
  have hδn : ∀ᶠ n in atTop, ediam (S (q n)) < ENNReal.ofReal δ :=
    hd.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))
  filter_upwards [hb, hωε, hδn] with n hbn hωn hδn
  have hc : ∀ w ∈ S (q n) ∩ E, f (y n) - ε / 2 ≤ f w := by
    intro w hw
    have hdist : dist (y n) w < δ :=
      edist_lt_ofReal.1 ((edist_le_ediam_of_mem (hy n).1 hw.1).trans_lt hδn)
    have := hδε _ (hSE _ (hy n)) _ hw.2 hdist
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  linarith [h _ hbn ⟨_, hy n⟩ _ hc]

/-- **Interval branch and bound**: an inclusion function, which encloses the values of `f` on the
feasible part of each node in an interval `[lo p, hi p]`, of width at most `ω (diam (S p))` on
bounded nodes, with `ω t → 0` as `t → 0`, gives consistent lower bounds `lo`. This is the setting
of the [Moore][Moore1966]–[Skelboe][Skelboe1974] algorithm, best-first selection by the lower
endpoint `lo`. -/
theorem isLowerBound_and_isConsistent_of_mem_Icc {D : Set X} {f : X → ℝ} {S : List ι → Set X}
    {lo hi : List ι → ℝ} (hF : ∀ p, ∀ y ∈ S p ∩ D, f y ∈ Icc (lo p) (hi p)) {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (hw : ∀ p, Bornology.IsBounded (S p) → hi p - lo p ≤ ω (diam (S p))) :
    IsLowerBound D f S lo ∧ IsConsistent D f S lo := by
  have hlo : IsLowerBound D f S lo := fun p y hy ↦ (hF p y hy).1
  exact ⟨hlo, hlo.isConsistent hω fun p hp y hy ↦
    (sub_le_sub_right (hF p y hy).2 _).trans (hw p hp)⟩

/-- **Consistent point values**: for `f` uniformly continuous on a set `E` that contains the
feasible part of every node, the values `f (pt p)` at feasible points `pt p` of the nodes are
consistent from above: `IsConsistent` holds for `-f` and the bounds `-f (pt p)`. They are not
lower bounds; this is the form in which the upper bounds of the cut-off test
(`ConvexAnalysis.BranchAndBound.cutoffUpper`) enter, as the values at the centers of
[Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009]. -/
theorem isConsistent_neg_comp {D E : Set X} {f : X → ℝ} {S : List ι → Set X}
    (hf : UniformContinuousOn f E) (hSE : ∀ p, S p ∩ D ⊆ E) {pt : List ι → X}
    (hpt : ∀ p, (S p ∩ D).Nonempty → pt p ∈ S p ∩ D) :
    IsConsistent D (fun y ↦ -f y) S fun p ↦ -f (pt p) := by
  intro q y hy hd
  rw [Metric.uniformContinuousOn_iff] at hf
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := hf ε hε
  filter_upwards [hd.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))] with n hn
  have hp := hpt _ ⟨_, hy n⟩
  have hdist : dist (pt (q n)) (y n) < δ :=
    edist_lt_ofReal.1 ((edist_le_ediam_of_mem hp.1 (hy n).1).trans_lt hn)
  have := hδε _ (hSE _ hp) _ (hSE _ (hy n)) hdist
  rw [Real.dist_eq] at this
  rw [Real.dist_eq, sub_zero, neg_sub_neg]
  exact this

/-- **Points of nearly minimal value are near the minimizers**: for `f` lower semicontinuous on a
compact set `D` with infimum `m`, and `ε > 0`, there is `δ > 0` such that every `y ∈ D` with
`f y ≤ m + δ` lies within `ε` of the set of minimizers of `f` on `D`. (The hypothesis `hm`
implies that `D` is nonempty, so the minimizers form a nonempty compact set.) -/
theorem exists_pos_forall_infDist_lt {D : Set X} {f : X → ℝ} (hD : IsCompact D)
    (hf : LowerSemicontinuousOn f D) {m : ℝ} (hm : IsGLB (f '' D) m) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ D, f y ≤ m + δ → infDist y {z | z ∈ D ∧ IsMinOn f D z} < ε := by
  set M := {z | z ∈ D ∧ IsMinOn f D z}
  set K := D ∩ {y | ε ≤ infDist y M}
  have hK : IsCompact K :=
    hD.inter_right (isClosed_le continuous_const (continuous_infDist_pt M))
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · refine ⟨1, one_pos, fun y hy _ ↦ not_le.1 fun hle ↦ ?_⟩
    exact (Set.eq_empty_iff_forall_notMem.1 hK0) y ⟨hy, hle⟩
  obtain ⟨y₀, hy₀, hmin⟩ := (hf.mono inter_subset_left).exists_isMinOn hKne hK
  have hlt : m < f y₀ := by
    refine lt_of_le_of_ne (hm.1 ⟨y₀, hy₀.1, rfl⟩) fun heq ↦ ?_
    have hM : y₀ ∈ M := ⟨hy₀.1, fun w hw ↦ heq ▸ hm.1 ⟨w, hw, rfl⟩⟩
    have := hy₀.2
    simp only [mem_ofPred_eq, infDist_zero_of_mem hM] at this
    linarith
  refine ⟨(f y₀ - m) / 2, by linarith, fun y hy hfy ↦ not_le.1 fun hle ↦ ?_⟩
  have := hmin ⟨hy, hle⟩
  simp only [mem_ofPred_eq] at this
  linarith

end Metric

/-! ### Convergence -/

section Convergence

variable {X : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : Set X} {f : X → ℝ} {S : List ι → Set X} {β : List ι → ℝ}
  {P : ℕ → Finset (List ι)} {sel : ℕ → List ι} {x : ℕ → X} {z : X} {m : ℝ}

namespace IsRun

/-- No feasible point is lost: every `y ∈ D` lies in a set of the current partition, or was
deleted at an earlier step `j`, at which the incumbent was already better than `f y`. -/
theorem exists_mem_or_exists_incumbent_lt (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) {y : X} (hy : y ∈ D) (k : ℕ) :
    (∃ q ∈ P k, y ∈ S q) ∨ ∃ j < k, incumbent f x j < f y :=
  exists_mem_or_exists_lt_of_forall_notMem h.part_zero h.lt_of_notMem hS.subset_root
    hS.inter_subset_iUnion hy k

/-- The bound of the selected node is at most the incumbent values of the earlier steps, by
strong induction on `k - j`: follow the incumbent points to the steps at which they were
deleted. -/
private theorem bound_le_incumbent_of_lt (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hβ : IsLowerBound D f S β) (k : ℕ) : ∀ n j, k - j = n → j < k →
      β (sel k) ≤ incumbent f x j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hn hj
    obtain ⟨i, hij, hi⟩ := exists_le_and_apply_eq_incumbent f x j
    rcases h.exists_mem_or_exists_incumbent_lt hS (h.point_mem i).2 k with
      ⟨q, hq, hxq⟩ | ⟨j', hj', hlt⟩
    · rw [← hi]
      exact (h.le_of_mem k q hq).trans (hβ q (x i) ⟨hxq, (h.point_mem i).2⟩)
    · rw [hi] at hlt
      have hjj : j < j' := by
        by_contra hc
        exact absurd (antitone_incumbent f x (not_lt.1 hc)) (not_le.2 hlt)
      exact (ih (k - j') (by omega) j' rfl hj').trans hlt.le

/-- The bound of the selected node is at most every value of `f` on `D`. No minimizer needs to
exist. -/
theorem bound_le (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hβ : IsLowerBound D f S β) (k : ℕ) {y : X} (hy : y ∈ D) : β (sel k) ≤ f y := by
  rcases h.exists_mem_or_exists_incumbent_lt hS hy k with ⟨q, hq, hyq⟩ | ⟨j, hj, hlt⟩
  · exact (h.le_of_mem k q hq).trans (hβ q y ⟨hyq, hy⟩)
  · exact (h.bound_le_incumbent_of_lt hS hβ k _ j rfl hj).trans hlt.le

/-- The bound of the selected node is at most the incumbent value. Hence best-first selection
never selects a node that could have been deleted by bound. -/
theorem bound_le_incumbent (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hβ : IsLowerBound D f S β) (k : ℕ) : β (sel k) ≤ incumbent f x k := by
  obtain ⟨j, -, hj⟩ := exists_le_and_apply_eq_incumbent f x k
  exact hj ▸ h.bound_le hS hβ k (h.point_mem j).2

/-- The bound of the selected node is a lower bound of the infimum of `f` on `D`. -/
theorem bound_le_of_isGLB (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hβ : IsLowerBound D f S β) (hm : IsGLB (f '' D) m) (k : ℕ) : β (sel k) ≤ m :=
  hm.2 (by rintro _ ⟨y, hy, rfl⟩; exact h.bound_le hS hβ k hy)

/-- Along a run, `f` is bounded below on the nonempty set `D`, so its infimum on `D` exists. -/
theorem isGLB_csInf_image (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hβ : IsLowerBound D f S β) : IsGLB (f '' D) (sInf (f '' D)) :=
  isGLB_csInf ⟨f (x 0), x 0, (h.point_mem 0).2, rfl⟩
    ⟨β (sel 0), by rintro _ ⟨y, hy, rfl⟩; exact h.bound_le hS hβ 0 hy⟩

/-- **Soundness of the stopping test**: if the incumbent is within `ε` of the bound of the
selected node, then it is within `ε` of every value of `f` on `D`. -/
theorem incumbent_le_add_of_sub_le (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hβ : IsLowerBound D f S β) {ε : ℝ} {k : ℕ}
    (hk : incumbent f x k - β (sel k) ≤ ε) {y : X} (hy : y ∈ D) : incumbent f x k ≤ f y + ε := by
  linarith [h.bound_le hS hβ k hy]

/-! #### The form of Horst and Tuy -/

/-- **Convergence of the upper bounds** in the form of Horst and Tuy [HT, Theorem IV.3][HT]: if the
bounds are consistent along the run, then the incumbent values decrease to the infimum `m` of `f`
on `D`. The subdivision need not be exhaustive, and the bounds need not increase. Horst and Tuy
assume a bound improving selection and a minimizer; here the selection is best-first and `m` is
the infimum. -/
theorem tendsto_incumbent_of_isConsistentRun (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hβ : IsLowerBound D f S β) (hc : IsConsistentRun f β sel x)
    (hm : IsGLB (f '' D) m) : Tendsto (incumbent f x) atTop (𝓝 m) := by
  obtain ⟨s, hs⟩ := h.exists_nested_sel
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le
    (le_incumbent (fun y hy ↦ hm.1 ⟨y, hy, rfl⟩) (fun k ↦ (h.point_mem k).2) k), fun c hmc ↦ ?_⟩
  obtain ⟨n, hn⟩ := ((hc s hs).eventually (gt_mem_nhds (sub_pos.2 hmc))).exists
  filter_upwards [eventually_ge_atTop (s n)] with k hk
  linarith [antitone_incumbent f x hk, h.bound_le_of_isGLB hS hβ hm (s n)]

/-- **Convergence of the lower bounds** in the form of Horst and Tuy [HT, Theorem IV.3][HT]: if the
bounds are consistent along the run and do not decrease from a node to its children (the
monotonicity of Step k.4 of [HT, Section IV.1][HT]), then the bounds of the selected nodes
increase to the infimum `m` of `f` on `D`. The subdivision need not be exhaustive. -/
theorem tendsto_bound_of_isConsistentRun (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hβ : IsLowerBound D f S β) (hc : IsConsistentRun f β sel x)
    (hmono : ∀ p i, (S (i :: p) ∩ D).Nonempty → β p ≤ β (i :: p)) (hm : IsGLB (f '' D) m) :
    Tendsto (fun k ↦ β (sel k)) atTop (𝓝 m) := by
  have hbm := h.bound_le_of_isGLB hS hβ hm
  have hbdd : BddAbove (range fun k ↦ β (sel k)) := ⟨m, forall_mem_range.2 hbm⟩
  have hlim := tendsto_atTop_ciSup (h.monotone_bound hmono) hbdd
  suffices hL : ⨆ k, β (sel k) = m by rwa [hL] at hlim
  refine le_antisymm (ciSup_le hbm) (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨s, hs⟩ := h.exists_nested_sel
  obtain ⟨n, hn⟩ := ((hc s hs).eventually (gt_mem_nhds (sub_pos.2 hlt))).exists
  have h1 := le_incumbent (fun y hy ↦ hm.1 ⟨y, hy, rfl⟩) (fun k ↦ (h.point_mem k).2) (s n)
  have h2 : β (sel (s n)) ≤ ⨆ k, β (sel k) := le_ciSup hbdd (s n)
  linarith

/-- **Finite termination with an `ε`-optimal point** in the form of Horst and Tuy: for every
`ε > 0`, the stopping test `incumbent - bound ≤ ε` of [HT, Remark IV.1 (iv)][HT] holds at some
step `k`, and then one of the points `x j`, `j ≤ k`, is `ε`-optimal. Neither exhaustiveness nor
increasing bounds are needed. Horst and Tuy do not state this consequence of
[HT, Theorem IV.3][HT] separately. -/
theorem exists_incumbent_sub_bound_le_of_isConsistentRun (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hβ : IsLowerBound D f S β) (hc : IsConsistentRun f β sel x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k, incumbent f x k - β (sel k) ≤ ε ∧ ∃ j ≤ k, ∀ y ∈ D, f (x j) ≤ f y + ε := by
  obtain ⟨s, hs⟩ := h.exists_nested_sel
  obtain ⟨n, hn⟩ := ((hc s hs).eventually (gt_mem_nhds hε)).exists
  obtain ⟨j, hjk, hj⟩ := exists_le_and_apply_eq_incumbent f x (s n)
  exact ⟨s n, hn.le, j, hjk, fun y hy ↦ hj ▸ h.incumbent_le_add_of_sub_le hS hβ hn.le hy⟩

/-- **Finite termination** in the form of Horst and Tuy: for every `ε > 0`, the stopping test
`incumbent - bound ≤ ε` holds from some step on, if the bounds are consistent along the run and
do not decrease from a node to its children; a consequence of [HT, Theorem IV.3][HT]. -/
theorem eventually_incumbent_sub_bound_le_of_isConsistentRun (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hβ : IsLowerBound D f S β) (hc : IsConsistentRun f β sel x)
    (hmono : ∀ p i, (S (i :: p) ∩ D).Nonempty → β p ≤ β (i :: p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, incumbent f x k - β (sel k) ≤ ε := by
  have hm := h.isGLB_csInf_image hS hβ
  have := (h.tendsto_incumbent_of_isConsistentRun hS hβ hc hm).sub
    (h.tendsto_bound_of_isConsistentRun hS hβ hc hmono hm)
  rw [sub_self] at this
  exact (this.eventually (gt_mem_nhds hε)).mono fun _ hk ↦ hk.le

/-- **Cluster points of incumbent points are global minimizers** in the form of Horst and Tuy: if
the bounds are consistent along the run, `D` is closed and `f` is lower semicontinuous on `D`,
then every cluster point of points `y k ∈ D` with `f (y k) ≤ incumbent f x k` (for example the
incumbent points) minimizes `f` on `D`. The evaluated points themselves need not have this
property. [HT, Corollary IV.2][HT] assumes `f` continuous, `D` closed and a bounded level set;
here `f` is lower semicontinuous and a cluster point is assumed instead. -/
theorem isMinOn_of_mapClusterPt_of_isConsistentRun [TopologicalSpace X]
    (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hβ : IsLowerBound D f S β) (hc : IsConsistentRun f β sel x)
    (hD : IsClosed D) (hf : LowerSemicontinuousOn f D) {y : ℕ → X} (hyD : ∀ k, y k ∈ D)
    (hy : ∀ k, f (y k) ≤ incumbent f x k) {z : X} (hz : MapClusterPt z atTop y) :
    z ∈ D ∧ IsMinOn f D z := by
  have hm := h.isGLB_csInf_image hS hβ
  exact isMinOn_of_mapClusterPt_of_tendsto hm hyD
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.tendsto_incumbent_of_isConsistentRun hS hβ hc hm) (fun k ↦ hm.1 ⟨y k, hyD k, rfl⟩) hy)
    hD hf hz

/-- **Convergence of branch and bound** in the form of Horst and Tuy for a lower semicontinuous
function on a compact set: if the bounds are consistent along the run and do not decrease from a
node to its children, then `f` has a minimizer `z` on `D`, the bounds of the selected nodes
increase to `f z` (`ConvexAnalysis.BranchAndBound.IsRun.monotone_bound`), and the incumbent values
decrease to `f z` (`ConvexAnalysis.BranchAndBound.antitone_incumbent`). -/
theorem exists_isMinOn_and_tendsto_of_isConsistentRun (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hβ : IsLowerBound D f S β) (hc : IsConsistentRun f β sel x)
    (hmono : ∀ p i, (S (i :: p) ∩ D).Nonempty → β p ≤ β (i :: p)) [TopologicalSpace X]
    (hD : IsCompact D) (hf : LowerSemicontinuousOn f D) :
    ∃ z ∈ D, IsMinOn f D z ∧ Tendsto (fun k ↦ β (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f x) atTop (𝓝 (f z)) := by
  obtain ⟨z, hz, hmin⟩ := hf.exists_isMinOn ⟨x 0, (h.point_mem 0).2⟩ hD
  have hm := hmin.isGLB hz
  exact ⟨z, hz, hmin, h.tendsto_bound_of_isConsistentRun hS hβ hc hmono hm,
    h.tendsto_incumbent_of_isConsistentRun hS hβ hc hm⟩

end IsRun

/-- The best-first run that deletes by bound and by infeasibility
(`ConvexAnalysis.BranchAndBound.bestFirstPrunedPartition`) is a branch and bound run, for lower
bounds `β` on a subdivision of a nonempty `D`, if `f` is evaluated at a feasible point
`pt p ∈ S p ∩ D` of every node `p` that has one. -/
theorem isRun_bestFirstPruned (hS : IsSubdivision D S) (hβ : IsLowerBound D f S β)
    (hD : D.Nonempty) {pt : List ι → X} (hpt : ∀ p, (S p ∩ D).Nonempty → pt p ∈ S p ∩ D) :
    IsRun D f S β (bestFirstPrunedPartition D f S β pt) (bestFirstPrunedNode D f S β pt)
      fun k ↦ pt (bestFirstPrunedNode D f S β pt k) := by
  set P := bestFirstPrunedPartition D f S β pt
  set sel := bestFirstPrunedNode D f S β pt
  set x : ℕ → X := fun k ↦ pt (sel k)
  have hP0 : P 0 = {[]} := rfl
  have hdel : ∀ k, ∀ q ∈ candidates (P k) (sel k), q ∉ P (k + 1) →
      ∀ y ∈ S q ∩ D, incumbent f x k < f y := by
    intro k q hq hnq y hy
    by_contra! hle
    exact hnq (mem_bestFirstPrunedPartition_succ.2 ⟨hq, (hβ q y hy).trans hle, y, hy⟩)
  have key : ∀ k, sel k ∈ P k ∧ x k ∈ S (sel k) ∩ D := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero =>
        have h0 : sel 0 ∈ P 0 := argminBound_mem (Finset.singleton_nonempty _)
        refine ⟨h0, hpt _ ?_⟩
        rw [hP0, Finset.mem_singleton] at h0
        obtain ⟨y, hy⟩ := hD
        exact h0 ▸ ⟨y, hS.subset_root hy, hy⟩
      | succ k =>
        obtain ⟨i, hik, hi⟩ := exists_le_and_apply_eq_incumbent f x k
        have hne : (P (k + 1)).Nonempty := by
          rcases exists_mem_or_exists_lt_of_forall_notMem hP0 hdel hS.subset_root
              hS.inter_subset_iUnion (ih i (Nat.lt_succ_of_le hik)).2.2 (k + 1) with
            ⟨q, hq, -⟩ | ⟨j, hj, hlt⟩
          · exact ⟨q, hq⟩
          · rw [hi] at hlt
            exact absurd (antitone_incumbent f x (Nat.lt_succ_iff.1 hj)) (not_le.2 hlt)
        have hsel : sel (k + 1) ∈ P (k + 1) := argminBound_mem hne
        exact ⟨hsel, hpt _ (mem_bestFirstPrunedPartition_succ.1 hsel).2.2⟩
  exact
    { part_zero := hP0
      sel_mem := fun k ↦ (key k).1
      le_of_mem := fun _ _ hq ↦ argminBound_le hq
      point_mem := fun k ↦ (key k).2
      part_succ_subset := fun _ _ hq ↦ (mem_bestFirstPrunedPartition_succ.1 hq).1
      lt_of_notMem := hdel }

end Convergence

/-! ### Convergence on exhaustive subdivisions -/

section Exhaustive

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : Set X} {f : X → ℝ} {S : List ι → Set X} {β : List ι → ℝ}
  {P : ℕ → Finset (List ι)} {sel : ℕ → List ι} {x : ℕ → X} {z : X} {m : ℝ}

namespace IsRun

/-- The extended diameters of the selected sets tend to `0`. -/
theorem tendsto_ediam (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) : Tendsto (fun k ↦ ediam (S (sel k))) atTop (𝓝 0) :=
  hex.tendsto_ediam_of_tendsto_length hS h.tendsto_length_sel

/-- The diameters of the selected sets tend to `0`. -/
theorem tendsto_diam (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) : Tendsto (fun k ↦ diam (S (sel k))) atTop (𝓝 0) :=
  (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.tendsto_ediam hS hex)

/-- The gap between the value at the evaluated point and the bound of the selected node tends
to `0`. -/
theorem tendsto_sub_bound (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hc : IsConsistent D f S β) :
    Tendsto (fun k ↦ f (x k) - β (sel k)) atTop (𝓝 0) :=
  hc sel x h.point_mem (h.tendsto_ediam hS hex)

/-- **Convergence of the lower bounds**: the bounds `β (sel k)` of the selected nodes, the least
bounds of the current partitions, tend to the infimum `m` of `f` on `D`. -/
theorem tendsto_bound (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hm : IsGLB (f '' D) m) : Tendsto (fun k ↦ β (sel k)) atTop (𝓝 m) := by
  have hlow : Tendsto (fun k ↦ m - (f (x k) - β (sel k))) atTop (𝓝 m) := by
    simpa using tendsto_const_nhds.sub (h.tendsto_sub_bound hS hex hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k ↦ ?_)
    (h.bound_le_of_isGLB hS hβ hm)
  linarith [hm.1 ⟨x k, (h.point_mem k).2, rfl⟩]

/-- The values at the evaluated points tend to the infimum `m` of `f` on `D`. -/
theorem tendsto_apply (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hm : IsGLB (f '' D) m) : Tendsto (fun k ↦ f (x k)) atTop (𝓝 m) := by
  have hup : Tendsto (fun k ↦ m + (f (x k) - β (sel k))) atTop (𝓝 m) := by
    simpa using tendsto_const_nhds.add (h.tendsto_sub_bound hS hex hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun k ↦ hm.1 ⟨x k, (h.point_mem k).2, rfl⟩) (fun k ↦ ?_)
  linarith [h.bound_le_of_isGLB hS hβ hm k]

/-- **Convergence of the upper bounds**: the incumbent values decrease to the infimum `m` of `f`
on `D`. -/
theorem tendsto_incumbent (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hm : IsGLB (f '' D) m) : Tendsto (incumbent f x) atTop (𝓝 m) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_apply hS hex hβ hc hm)
    (le_incumbent (fun y hy ↦ hm.1 ⟨y, hy, rfl⟩) fun k ↦ (h.point_mem k).2)
    fun _ ↦ incumbent_le le_rfl

/-- `ConvexAnalysis.BranchAndBound.IsRun.tendsto_bound` for a minimizer `z` of `f` on `D`. -/
theorem tendsto_bound_of_isMinOn (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hz : z ∈ D) (hmin : IsMinOn f D z) : Tendsto (fun k ↦ β (sel k)) atTop (𝓝 (f z)) :=
  h.tendsto_bound hS hex hβ hc (hmin.isGLB hz)

/-- `ConvexAnalysis.BranchAndBound.IsRun.tendsto_apply` for a minimizer `z` of `f` on `D`. -/
theorem tendsto_apply_of_isMinOn (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hz : z ∈ D) (hmin : IsMinOn f D z) : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f z)) :=
  h.tendsto_apply hS hex hβ hc (hmin.isGLB hz)

/-- `ConvexAnalysis.BranchAndBound.IsRun.tendsto_incumbent` for a minimizer `z` of `f` on `D`. -/
theorem tendsto_incumbent_of_isMinOn (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hz : z ∈ D) (hmin : IsMinOn f D z) : Tendsto (incumbent f x) atTop (𝓝 (f z)) :=
  h.tendsto_incumbent hS hex hβ hc (hmin.isGLB hz)

/-- **Accumulation points are global minimizers**: if `D` is closed and `f` is lower
semicontinuous on `D`, then every cluster point of the evaluated points minimizes `f` on `D`.
Compare [HT, Corollary IV.5][HT], for continuous `f` and strongly consistent bounds. -/
theorem isMinOn_of_mapClusterPt (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hD : IsClosed D) (hf : LowerSemicontinuousOn f D) {y : X} (hy : MapClusterPt y atTop x) :
    y ∈ D ∧ IsMinOn f D y :=
  have hm := h.isGLB_csInf_image hS hβ
  isMinOn_of_mapClusterPt_of_tendsto hm (fun k ↦ (h.point_mem k).2)
    (h.tendsto_apply hS hex hβ hc hm) hD hf hy

/-- **Finite termination**: for every `ε > 0`, the stopping test `incumbent - bound ≤ ε` holds
from some step on. -/
theorem eventually_incumbent_sub_bound_le (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hc : IsConsistent D f S β) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop, incumbent f x k - β (sel k) ≤ ε :=
  ((h.tendsto_sub_bound hS hex hc).eventually (gt_mem_nhds hε)).mono fun k hk ↦ by
    linarith [incumbent_le (f := f) (x := x) (le_refl k)]

/-- **Finite termination with an `ε`-optimal point**: for every `ε > 0`, the stopping test
`incumbent - bound ≤ ε` holds at some step `k`, and then one of the points `x j`, `j ≤ k`, is
`ε`-optimal. No minimizer of `f` needs to exist. -/
theorem exists_incumbent_sub_bound_le (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hβ : IsLowerBound D f S β)
    (hc : IsConsistent D f S β) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, incumbent f x k - β (sel k) ≤ ε ∧ ∃ j ≤ k, ∀ y ∈ D, f (x j) ≤ f y + ε := by
  obtain ⟨k, hk⟩ := (h.eventually_incumbent_sub_bound_le hS hex hc hε).exists
  obtain ⟨j, hjk, hj⟩ := exists_le_and_apply_eq_incumbent f x k
  exact ⟨k, hk, j, hjk, fun y hy ↦ hj ▸ h.incumbent_le_add_of_sub_le hS hβ hk hy⟩

/-- **Convergence of branch and bound** for a lower semicontinuous function on a compact set: `f`
has a minimizer `z` on `D`, and the lower bounds `β (sel k)` and the incumbent values tend to
`f z`. Compare [HT, Proposition IV.3][HT], [HT, Lemma IV.5][HT], [HT, Theorem IV.3][HT] and
[HT, Corollary IV.3][HT]; no monotonicity of the bounds is needed here. -/
theorem exists_isMinOn_and_tendsto (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hβ : IsLowerBound D f S β)
    (hc : IsConsistent D f S β) (hD : IsCompact D) (hf : LowerSemicontinuousOn f D) :
    ∃ z ∈ D, IsMinOn f D z ∧ Tendsto (fun k ↦ β (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f x) atTop (𝓝 (f z)) := by
  obtain ⟨z, hz, hmin⟩ := hf.exists_isMinOn ⟨x 0, (h.point_mem 0).2⟩ hD
  exact ⟨z, hz, hmin, h.tendsto_bound_of_isMinOn hS hex hβ hc hz hmin,
    h.tendsto_incumbent_of_isMinOn hS hex hβ hc hz hmin⟩

/-- **The selected sets converge to the set of global minimizers**: for a lower semicontinuous `f`
on a compact set `D`, consistent bounds on an exhaustive subdivision, and every `ε > 0`, from some
step on every feasible point of the selected set lies within `ε` of the set of minimizers of `f`
on `D`. The other sets of the partition need not converge: with deletion by bound, a set of the
partition may never be selected and never be deleted
(`ConvexAnalysis.BranchAndBound.exists_isRun_not_tendsto_hausdorffDist`); the breadth-first list
with the cut-off test converges as a whole
(`ConvexAnalysis.BranchAndBound.IsCutoffList.tendsto_hausdorffDist`). A set that stays in the
partition has bound equal to the minimum
(`ConvexAnalysis.BranchAndBound.IsRun.bound_eq_of_eventually_mem`). -/
theorem eventually_forall_infDist_lt (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hex : IsExhaustive S) (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hD : IsCompact D) (hf : LowerSemicontinuousOn f D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y ∈ S (sel k) ∩ D, infDist y {z | z ∈ D ∧ IsMinOn f D z} < ε := by
  have hm := h.isGLB_csInf_image hS hβ
  obtain ⟨δ, hδ, hlev⟩ := exists_pos_forall_infDist_lt hD hf hm hε
  obtain ⟨d, hd⟩ := hc.exists_forall_sub_lt hex hS hδ
  filter_upwards [h.tendsto_length_sel.eventually_ge_atTop d] with k hk y hy
  exact hlev y hy.2 (by linarith [hd _ hk y hy, h.bound_le_of_isGLB hS hβ hm k])

omit [PseudoMetricSpace X] in
/-- **A set that stays in the partition has bound equal to the minimum**: if a node `q` is in the
partition from some step on, a candidate is kept only if its bound is at most the incumbent (the
cut-off rule of `ConvexAnalysis.BranchAndBound.bestFirstPrunedPartition`), and the least bounds
and the incumbent values tend to `m`, then `β q = m`. The bound of a node that is never selected
and never deleted is therefore the minimum itself, as in
`ConvexAnalysis.BranchAndBound.exists_isRun_not_tendsto_hausdorffDist`. -/
theorem bound_eq_of_eventually_mem (h : IsRun D f S β P sel x) {m : ℝ}
    (hb : Tendsto (fun k ↦ β (sel k)) atTop (𝓝 m)) (hinc : Tendsto (incumbent f x) atTop (𝓝 m))
    {q : List ι} (hq : ∀ᶠ k in atTop, q ∈ P k)
    (hcut : ∀ k, q ∈ P (k + 1) → β q ≤ incumbent f x k) : β q = m := by
  refine le_antisymm (ge_of_tendsto hinc ?_) (le_of_tendsto hb ?_)
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually hq] with k hk using hcut k hk
  · filter_upwards [hq] with k hk using h.le_of_mem k q hk

end IsRun

/-- On an exhaustive subdivision, lower bounds that are consistent along nested sequences are
consistent along every run in the sense of Horst and Tuy. Compare [HT, Lemma IV.5][HT], which
derives consistency from strong consistency for continuous `f`; no continuity is needed here. -/
theorem IsConsistentOnPaths.isConsistentRun (hc : IsConsistentOnPaths D f S β)
    (h : IsRun D f S β P sel x) (hS : IsSubdivision D S) (hex : IsExhaustive S)
    (hβ : IsLowerBound D f S β) : IsConsistentRun f β sel x := by
  intro s hs
  have hgap := hc (fun n ↦ sel (s n)) (fun n ↦ x (s n)) hs (fun _ ↦ h.point_mem _) (hex _ hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap
    (fun n ↦ sub_nonneg.2 (h.bound_le_incumbent hS hβ (s n))) fun n ↦ ?_
  exact sub_le_sub_right (incumbent_le le_rfl) _

namespace IsRun

/-- **Convergence of the lower bounds** for bounds consistent along nested sequences on an
exhaustive subdivision, if they do not decrease from a node to its children: the bounds of the
selected nodes increase to the infimum `m` of `f` on `D`. -/
theorem tendsto_bound_of_isConsistentOnPaths (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hβ : IsLowerBound D f S β)
    (hc : IsConsistentOnPaths D f S β) (hmono : ∀ p i, (S (i :: p) ∩ D).Nonempty → β p ≤ β (i :: p))
    (hm : IsGLB (f '' D) m) : Tendsto (fun k ↦ β (sel k)) atTop (𝓝 m) :=
  h.tendsto_bound_of_isConsistentRun hS hβ (hc.isConsistentRun h hS hex hβ) hmono hm

/-- **Convergence of the upper bounds** for bounds consistent along nested sequences on an
exhaustive subdivision: the incumbent values decrease to the infimum `m` of `f` on `D`. -/
theorem tendsto_incumbent_of_isConsistentOnPaths (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hβ : IsLowerBound D f S β)
    (hc : IsConsistentOnPaths D f S β) (hm : IsGLB (f '' D) m) :
    Tendsto (incumbent f x) atTop (𝓝 m) :=
  h.tendsto_incumbent_of_isConsistentRun hS hβ (hc.isConsistentRun h hS hex hβ) hm

/-- **Finite termination** for bounds consistent along nested sequences on an exhaustive
subdivision, if they do not decrease from a node to its children: for every `ε > 0`, the
stopping test `incumbent - bound ≤ ε` holds from some step on. -/
theorem eventually_incumbent_sub_bound_le_of_isConsistentOnPaths
    (h : IsRun D f S β P sel x) (hS : IsSubdivision D S) (hex : IsExhaustive S)
    (hβ : IsLowerBound D f S β) (hc : IsConsistentOnPaths D f S β)
    (hmono : ∀ p i, (S (i :: p) ∩ D).Nonempty → β p ≤ β (i :: p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, incumbent f x k - β (sel k) ≤ ε :=
  h.eventually_incumbent_sub_bound_le_of_isConsistentRun hS hβ
    (hc.isConsistentRun h hS hex hβ) hmono hε

/-- **Accumulation points of the incumbent points are global minimizers**: if `D` is closed and
`f` is lower semicontinuous on `D`, then every cluster point of feasible points `y k` with
`f (y k) ≤ incumbent f x k` (for example the incumbent points, the best points found so far)
minimizes `f` on `D`. This is the form of [HT, Corollary IV.2][HT] and of the convergence
statements of [HT, Chapters VII, X][HT], for bounds consistent along nested sequences on an
exhaustive subdivision. -/
theorem isMinOn_of_mapClusterPt_of_le_incumbent_of_isConsistentOnPaths
    (h : IsRun D f S β P sel x) (hS : IsSubdivision D S) (hex : IsExhaustive S)
    (hβ : IsLowerBound D f S β) (hc : IsConsistentOnPaths D f S β) (hD : IsClosed D)
    (hf : LowerSemicontinuousOn f D) {y : ℕ → X} (hyD : ∀ k, y k ∈ D)
    (hy : ∀ k, f (y k) ≤ incumbent f x k) (hz : MapClusterPt z atTop y) :
    z ∈ D ∧ IsMinOn f D z :=
  h.isMinOn_of_mapClusterPt_of_isConsistentRun hS hβ (hc.isConsistentRun h hS hex hβ) hD hf hyD
    hy hz

/-- **Accumulation points of the incumbent points are global minimizers**, for consistent bounds
(`ConvexAnalysis.BranchAndBound.IsConsistent`) on an exhaustive subdivision: the form of
`ConvexAnalysis.BranchAndBound.IsRun.isMinOn_of_mapClusterPt_of_le_incumbent_of_isConsistentOnPaths`
for the stronger consistency. -/
theorem isMinOn_of_mapClusterPt_of_le_incumbent (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hβ : IsLowerBound D f S β)
    (hc : IsConsistent D f S β) (hD : IsClosed D) (hf : LowerSemicontinuousOn f D)
    {y : ℕ → X} (hyD : ∀ k, y k ∈ D) (hy : ∀ k, f (y k) ≤ incumbent f x k)
    (hz : MapClusterPt z atTop y) : z ∈ D ∧ IsMinOn f D z :=
  h.isMinOn_of_mapClusterPt_of_le_incumbent_of_isConsistentOnPaths hS hex hβ
    hc.isConsistentOnPaths hD hf hyD hy hz

end IsRun

end Exhaustive

/-! ### Normal subdivisions -/

section Normal

variable {X : Type*} {ι : Type*}

/-- `IsNormal D f S β pt`: the subdivision `S` with the bounds `β` is **normal** for the points
`pt` at which the nodes evaluate `f`: along every nested sequence of nodes with feasible points,
`lim inf (f (pt (p n)) - β (p n)) ≤ 0`, that is, the gap is frequently less than every `ε > 0`.
The condition is one-sided. [HT, Definition VII.4][HT] (simplices) and
[HT, Definition VII.7][HT] (rectangles) ask `lim inf |f (ωₕ) - β(Mₕ)| = 0`, with `ω` the solution
of the linear program of the node; for lower bounds `β` and feasible points `pt p` the gap is
nonnegative and the two forms agree. Without lower bounds (for example for the Falk–Soland
relaxation of summands that are not concave) the one-sided form may hold while the absolute one
fails. [HT, Definition VII.1][HT] (cones) is a geometric condition on the same points; that it
implies this form is left to the conical algorithm. Unlike
`ConvexAnalysis.BranchAndBound.IsConsistentOnPaths`, it does not ask the sets to
shrink, and it asks the gap to be small only infinitely often along each sequence. With bounds that
do not decrease from a node to its children, it makes every run that evaluates `f` at the points
`pt` consistent in the sense of Horst and Tuy
(`ConvexAnalysis.BranchAndBound.IsRun.isConsistentRun_of_isNormal`). -/
def IsNormal (D : Set X) (f : X → ℝ) (S : List ι → Set X) (β : List ι → ℝ) (pt : List ι → X) :
    Prop :=
  ∀ p : ℕ → List ι, (∀ n, ∃ i, p (n + 1) = i :: p n) → (∀ n, (S (p n) ∩ D).Nonempty) →
    ∀ ε > 0, ∃ᶠ n in atTop, f (pt (p n)) - β (p n) < ε

section Metric

variable [PseudoMetricSpace X] {D : Set X} {f : X → ℝ} {S : List ι → Set X} {β : List ι → ℝ}
  {pt : List ι → X}

omit [PseudoMetricSpace X] in
/-- A subdivision along whose nested sequences of nodes with feasible points the gap
`f (pt (p n)) - β (p n)` tends to `0` is normal. -/
theorem IsNormal.of_tendsto (h : ∀ p : ℕ → List ι, (∀ n, ∃ i, p (n + 1) = i :: p n) →
    (∀ n, (S (p n) ∩ D).Nonempty) → Tendsto (fun n ↦ f (pt (p n)) - β (p n)) atTop (𝓝 0)) :
    IsNormal D f S β pt := fun p hp hne _ hε ↦
  ((h p hp hne).eventually (gt_mem_nhds hε)).frequently

/-- **Exhaustive subdivisions are normal** ([HT, Corollary VII.5 (1)][HT] for simplices; its
conical analogue [HT, Corollary VII.1 (1)][HT] concerns cones, whose sets do not shrink, and is
not covered here): on an exhaustive subdivision, bounds that are consistent along nested sequences
are normal for every choice of feasible points `pt p ∈ S p ∩ D` of the nodes with a feasible
point; the gap even tends to `0`. -/
theorem IsConsistentOnPaths.isNormal (hc : IsConsistentOnPaths D f S β) (hex : IsExhaustive S)
    (hpt : ∀ p, (S p ∩ D).Nonempty → pt p ∈ S p ∩ D) : IsNormal D f S β pt :=
  IsNormal.of_tendsto fun p hp hne ↦
    hc p (fun n ↦ pt (p n)) hp (fun n ↦ hpt _ (hne n)) (hex p hp)

/-- Consistent bounds on an exhaustive subdivision are normal
(`ConvexAnalysis.BranchAndBound.IsConsistentOnPaths.isNormal`). -/
theorem IsConsistent.isNormal (hc : IsConsistent D f S β) (hex : IsExhaustive S)
    (hpt : ∀ p, (S p ∩ D).Nonempty → pt p ∈ S p ∩ D) : IsNormal D f S β pt :=
  hc.isConsistentOnPaths.isNormal hex hpt

end Metric

variable [Fintype ι] [DecidableEq ι] {D : Set X} {f : X → ℝ} {S : List ι → Set X}
  {β : List ι → ℝ} {P : ℕ → Finset (List ι)} {sel : ℕ → List ι} {x : ℕ → X}

namespace IsRun

/-- Along a nested sequence of selected nodes, a child is selected after its parent: the steps
increase. -/
theorem strictMono_of_nested (h : IsRun D f S β P sel x) {s : ℕ → ℕ}
    (hs : ∀ n, ∃ i, sel (s (n + 1)) = i :: sel (s n)) : StrictMono s := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  obtain ⟨i, hi⟩ := hs n
  rcases h.eq_nil_or_exists_eq_cons_sel (h.sel_mem (s (n + 1))) with h0 | ⟨i', j, hj, hq⟩
  · rw [hi] at h0
    exact absurd h0 (List.cons_ne_nil _ _)
  · rw [hi] at hq
    rw [h.injective_sel (List.cons.inj hq).2]
    exact hj

/-- **Normal subdivisions give consistent runs** (the step from normality to convergence in the
proofs of [HT, Theorem VII.8][HT] and [HT, Theorem VII.11][HT]): if the bounds are lower bounds
that do not decrease from a node to its children with a feasible point, the subdivision is normal
for the points `pt`, and the incumbent at step `k` is at most `f (pt (sel k))` (for example
because the run evaluates `f` at a point at least as good as `pt (sel k)`, or because the
incumbent is also updated from other points), then the bounds are consistent along the run in the
sense of Horst and Tuy. Along a nested sequence of
selected nodes, the gap between the incumbent and the bound does not increase (children are
selected after their parents), it is nonnegative, and normality makes it frequently small. Hence
the convergence theorems of the form of Horst and Tuy apply
(`ConvexAnalysis.BranchAndBound.IsRun.tendsto_bound_of_isConsistentRun`,
`ConvexAnalysis.BranchAndBound.IsRun.tendsto_incumbent_of_isConsistentRun`,
`ConvexAnalysis.BranchAndBound.IsRun.exists_incumbent_sub_bound_le_of_isConsistentRun`,
`ConvexAnalysis.BranchAndBound.IsRun.isMinOn_of_mapClusterPt_of_isConsistentRun`). -/
theorem isConsistentRun_of_isNormal_of_incumbent_le (h : IsRun D f S β P sel x)
    (hS : IsSubdivision D S) (hβ : IsLowerBound D f S β)
    (hmono : ∀ p i, (S (i :: p) ∩ D).Nonempty → β p ≤ β (i :: p)) {pt : List ι → X}
    (hn : IsNormal D f S β pt) (hx : ∀ k, incumbent f x k ≤ f (pt (sel k))) :
    IsConsistentRun f β sel x := by
  intro s hs
  have hsm := h.strictMono_of_nested hs
  set g : ℕ → ℝ := fun n ↦ incumbent f x (s n) - β (sel (s n)) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n ↦ sub_nonneg.2 (h.bound_le_incumbent hS hβ (s n))
  have hanti : Antitone g := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    obtain ⟨i, hi⟩ := hs n
    have h1 := antitone_incumbent f x (hsm (Nat.lt_succ_self n)).le
    have h2 : β (sel (s n)) ≤ β (sel (s (n + 1))) := by
      have hmem := h.point_mem (s (n + 1))
      rw [hi] at hmem ⊢
      exact hmono _ _ ⟨_, hmem⟩
    simp only [hg]
    linarith
  refine tendsto_order.2 ⟨fun c hc ↦ Eventually.of_forall fun n ↦ hc.trans_le (hg0 n),
    fun ε hε ↦ ?_⟩
  obtain ⟨n, hn'⟩ := (hn (fun n ↦ sel (s n)) hs (fun n ↦ ⟨x (s n), h.point_mem _⟩) ε hε).exists
  filter_upwards [eventually_ge_atTop n] with m hm
  refine (hanti hm).trans_lt ?_
  simp only [hg]
  linarith [hx (s n)]

/-- **Normal subdivisions give consistent runs**, for a run that evaluates `f` at points at least
as good as `pt (sel k)`
(`ConvexAnalysis.BranchAndBound.IsRun.isConsistentRun_of_isNormal_of_incumbent_le`). -/
theorem isConsistentRun_of_isNormal (h : IsRun D f S β P sel x) (hS : IsSubdivision D S)
    (hβ : IsLowerBound D f S β) (hmono : ∀ p i, (S (i :: p) ∩ D).Nonempty → β p ≤ β (i :: p))
    {pt : List ι → X} (hn : IsNormal D f S β pt) (hx : ∀ k, f (x k) ≤ f (pt (sel k))) :
    IsConsistentRun f β sel x :=
  h.isConsistentRun_of_isNormal_of_incumbent_le hS hβ hmono hn fun k ↦
    (incumbent_le le_rfl).trans (hx k)

end IsRun

end Normal

/-! ### Breadth-first lists with the cut-off test -/

section Cutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The children of the nodes of `L`. -/
def children (L : Finset (List ι)) : Finset (List ι) :=
  L.biUnion fun p ↦ Finset.univ.image (· :: p)

/-- The children of the nodes of `L` are the nodes `i :: p`, `p ∈ L`. -/
theorem mem_children {L : Finset (List ι)} {q : List ι} :
    q ∈ children L ↔ ∃ p ∈ L, ∃ i, q = i :: p := by
  simp [children, eq_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- `L` is a **breadth-first list with the cut-off test** for the lower bounds `β` and the upper
bounds `U`: the list `0` is the root; the nodes of the list `k + 1` are children of nodes of the
list `k` whose bound is at most `U (k + 1)`; and a child of a listed node whose feasible part
contains a global minimizer of `f` on `D` is kept if its bound is at most `U (k + 1)`. Any other
child may be deleted, for example a child without a feasible point or a child that another test
shows to contain no global minimizer. The list of Algorithm 11.1 of
[Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009], generation by generation, is an
instance, with the upper bound `U (k + 1)` the value of their bound `UF*` when the last box of
generation `k` was split; the theorems below hold for every such list. -/
structure IsCutoffList {X : Type*} (D : Set X) (f : X → ℝ) (S : List ι → Set X)
    (β : List ι → ℝ) (U : ℕ → ℝ) (L : ℕ → Finset (List ι)) : Prop where
  /-- The first list is the root. -/
  zero : L 0 = {[]}
  /-- A listed node is a child of a node of the previous list and passes the cut-off test. -/
  mem_succ : ∀ k q, q ∈ L (k + 1) → (∃ p ∈ L k, ∃ i, q = i :: p) ∧ β q ≤ U (k + 1)
  /-- A child that contains a feasible global minimizer and passes the cut-off test is kept. -/
  mem_succ_of_isMinOn : ∀ k, ∀ p ∈ L k, ∀ i, ∀ z ∈ S (i :: p) ∩ D, IsMinOn f D z →
    β (i :: p) ≤ U (k + 1) → i :: p ∈ L (k + 1)

open scoped Classical in
/-- The **breadth-first list with the cut-off test**, generation by generation: the list `k + 1`
consists of the children of the nodes of the list `k` whose lower bound `β q` is at most the
upper bound `U (k + 1)` of the minimum; the others are deleted. For a fixed sequence `U`, a
queue processed first in, first out gives exactly these generations; Algorithm 11.1 of
[Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009] updates its upper bound box by
box, which `ConvexAnalysis.BranchAndBound.IsCutoffList` covers. The cut-off idea is from
[Ichida and Fujii][IchidaFujii1979]. `ConvexAnalysis.BranchAndBound.cutoffNodes` also deletes
the children without a feasible point and computes the upper bounds. -/
noncomputable def cutoffList (β : List ι → ℝ) (U : ℕ → ℝ) : ℕ → Finset (List ι)
  | 0 => {[]}
  | k + 1 => (children (cutoffList β U k)).filter fun q ↦ β q ≤ U (k + 1)

/-- The first list is the root. -/
@[simp]
theorem cutoffList_zero (β : List ι → ℝ) (U : ℕ → ℝ) : cutoffList β U 0 = {[]} := rfl

/-- The nodes of the list `k + 1` are the children of the nodes of the list `k` that pass the
cut-off test. -/
theorem mem_cutoffList_succ {β : List ι → ℝ} {U : ℕ → ℝ} {k : ℕ} {q : List ι} :
    q ∈ cutoffList β U (k + 1) ↔
      (∃ p ∈ cutoffList β U k, ∃ i, q = i :: p) ∧ β q ≤ U (k + 1) := by
  classical
  simp only [cutoffList, Finset.mem_filter, mem_children]

variable {X : Type*} {D : Set X} {f : X → ℝ} {S : List ι → Set X} {β : List ι → ℝ}
  {U : ℕ → ℝ} {L : ℕ → Finset (List ι)}

/-- `ConvexAnalysis.BranchAndBound.cutoffList` is a breadth-first list with the cut-off test, for
every feasible set and objective. -/
theorem isCutoffList_cutoffList : IsCutoffList D f S β U (cutoffList β U) where
  zero := rfl
  mem_succ _ _ hq := mem_cutoffList_succ.1 hq
  mem_succ_of_isMinOn _ p hp i _ _ _ hb := mem_cutoffList_succ.2 ⟨⟨p, hp, i, rfl⟩, hb⟩

/-- **No point is lost** by the cut-off test of `ConvexAnalysis.BranchAndBound.cutoffList`: a
feasible point `z` whose value is at most every upper bound `U k` lies in a set of every list. -/
theorem exists_mem_cutoffList (hS : IsSubdivision D S) (hβ : IsLowerBound D f S β) {z : X}
    (hz : z ∈ D) (hU : ∀ k, f z ≤ U k) (k : ℕ) : ∃ p ∈ cutoffList β U k, z ∈ S p := by
  induction k with
  | zero => exact ⟨[], by simp, hS.subset_root hz⟩
  | succ k ih =>
    obtain ⟨p, hp, hzp⟩ := ih
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hS.inter_subset_iUnion p ⟨hzp, hz⟩)
    exact ⟨i :: p, mem_cutoffList_succ.2 ⟨⟨p, hp, i, rfl⟩,
      (hβ _ z ⟨hi, hz⟩).trans (hU (k + 1))⟩, hi⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The nodes of the list `k` have depth `k`. -/
theorem IsCutoffList.length_of_mem (hL : IsCutoffList D f S β U L) {k : ℕ} {p : List ι}
    (hp : p ∈ L k) : p.length = k := by
  induction k generalizing p with
  | zero => rw [hL.zero] at hp; simpa using hp
  | succ k ih =>
    obtain ⟨⟨p', hp', i, rfl⟩, -⟩ := hL.mem_succ k p hp
    simp [ih hp']

omit [Fintype ι] [DecidableEq ι] in
/-- A set whose image has a greatest lower bound in `ℝ` is nonempty. -/
private theorem nonempty_of_isGLB {m : ℝ} (hm : IsGLB (f '' D) m) : D.Nonempty := by
  by_contra hD
  rw [not_nonempty_iff_eq_empty] at hD
  subst hD
  have := hm.2 (show m + 1 ∈ lowerBounds (f '' ∅) by simp)
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- **No global minimizer is lost**: if the upper bounds `U k` are at least the infimum `m` of `f`
on `D`, the feasible parts of the sets of every list cover the global minimizers
([Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009] state this after
Algorithm 11.1). -/
theorem IsCutoffList.subset_iUnion (hL : IsCutoffList D f S β U L) (hS : IsSubdivision D S)
    (hβ : IsLowerBound D f S β) {m : ℝ} (hm : IsGLB (f '' D) m) (hU : ∀ k, m ≤ U k) (k : ℕ) :
    {z | z ∈ D ∧ IsMinOn f D z} ⊆ ⋃ p ∈ L k, S p ∩ D := by
  rintro z ⟨hz, hmin⟩
  have hfz : f z = m := le_antisymm (hm.2 fun _ ⟨w, hw, hw'⟩ ↦ hw' ▸ hmin hw)
    (hm.1 ⟨z, hz, rfl⟩)
  induction k with
  | zero => exact mem_biUnion (x := []) (by rw [hL.zero]; simp) ⟨hS.subset_root hz, hz⟩
  | succ k ih =>
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 ih
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hS.inter_subset_iUnion p hzp)
    exact mem_biUnion (hL.mem_succ_of_isMinOn k p hp i z ⟨hi, hz⟩ hmin
      ((hβ _ z ⟨hi, hz⟩).trans (hfz ▸ hU (k + 1)))) ⟨hi, hz⟩

variable [PseudoMetricSpace X]

omit [DecidableEq ι] in
/-- **The list converges to the set of global minimizers**: for a lower semicontinuous `f` on a
compact set `D`, consistent lower bounds on an exhaustive subdivision, upper bounds `U k` that
tend to the infimum `m` of `f` on `D`, and every `ε > 0`, from some generation on every feasible
point of every set of the list lies within `ε` of the set of minimizers. Only the limit of `U`
enters, not `m ≤ U k`. -/
theorem IsCutoffList.eventually_forall_infDist_lt (hL : IsCutoffList D f S β U L)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hc : IsConsistent D f S β) (hD : IsCompact D)
    (hf : LowerSemicontinuousOn f D) {m : ℝ} (hm : IsGLB (f '' D) m)
    (hU : Tendsto U atTop (𝓝 m)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ p ∈ L k, ∀ y ∈ S p ∩ D, infDist y {z | z ∈ D ∧ IsMinOn f D z} < ε := by
  obtain ⟨δ, hδ, hlev⟩ := exists_pos_forall_infDist_lt hD hf hm hε
  obtain ⟨d, hd⟩ := hc.exists_forall_sub_lt hex hS (half_pos hδ)
  filter_upwards [eventually_ge_atTop (d + 1),
    hU.eventually (gt_mem_nhds (show m < m + δ / 2 by linarith))] with k hk hUk p hp y hy
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hlen := hL.length_of_mem hp
  have h1 := hd p (by omega) y hy
  have h2 := (hL.mem_succ k p hp).2
  exact hlev y hy.2 (by linarith)

omit [DecidableEq ι] in
/-- **The list converges to the set of global minimizers in the Hausdorff distance**: under the
hypotheses of `ConvexAnalysis.BranchAndBound.IsCutoffList.eventually_forall_infDist_lt` and
`m ≤ U k` for all `k`, the Hausdorff distance between the union of the feasible parts of the sets
of the list and the set of minimizers tends to `0`. -/
theorem IsCutoffList.tendsto_hausdorffDist (hL : IsCutoffList D f S β U L)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hβ : IsLowerBound D f S β)
    (hc : IsConsistent D f S β) (hD : IsCompact D) (hf : LowerSemicontinuousOn f D) {m : ℝ}
    (hm : IsGLB (f '' D) m) (hUm : ∀ k, m ≤ U k) (hU : Tendsto U atTop (𝓝 m)) :
    Tendsto (fun k ↦ hausdorffDist (⋃ p ∈ L k, S p ∩ D) {z | z ∈ D ∧ IsMinOn f D z}) atTop
      (𝓝 0) := by
  obtain ⟨z, hz, hmin⟩ := hf.exists_isMinOn (nonempty_of_isGLB hm) hD
  have hM : ({z | z ∈ D ∧ IsMinOn f D z} : Set X).Nonempty := ⟨z, hz, hmin⟩
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le
    hausdorffDist_nonneg, fun ε hε ↦ ?_⟩
  filter_upwards [hL.eventually_forall_infDist_lt hS hex hc hD hf hm hU (half_pos hε)] with k hk
  refine (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_).trans_lt (half_lt_self hε)
  · intro y hy
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
    obtain ⟨w, hw, hdist⟩ := (infDist_lt_iff hM).1 (hk p hp y hyp)
    exact ⟨w, hw, hdist.le⟩
  · intro w hw
    exact ⟨w, hL.subset_iUnion hS hβ hm hUm k hw, by simp [(half_pos hε).le]⟩

omit [DecidableEq ι] in
/-- **The whole sets of the list converge** to the set of global minimizers in the Hausdorff
distance if the list contains only nodes with a feasible point, as when the test for
infeasibility of Algorithm 11.1 of [Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009]
is exact (`ConvexAnalysis.BranchAndBound.cutoffNodes`). Without it, sets without feasible points
may stay in the list. -/
theorem IsCutoffList.tendsto_hausdorffDist_of_nonempty (hL : IsCutoffList D f S β U L)
    (hS : IsSubdivision D S) (hex : IsExhaustive S) (hβ : IsLowerBound D f S β)
    (hc : IsConsistent D f S β) (hD : IsCompact D) (hf : LowerSemicontinuousOn f D) {m : ℝ}
    (hm : IsGLB (f '' D) m) (hUm : ∀ k, m ≤ U k) (hU : Tendsto U atTop (𝓝 m))
    (hfeas : ∀ k, ∀ p ∈ L k, (S p ∩ D).Nonempty) :
    Tendsto (fun k ↦ hausdorffDist (⋃ p ∈ L k, S p) {z | z ∈ D ∧ IsMinOn f D z}) atTop
      (𝓝 0) := by
  obtain ⟨z, hz, hmin⟩ := hf.exists_isMinOn (nonempty_of_isGLB hm) hD
  have hM : ({z | z ∈ D ∧ IsMinOn f D z} : Set X).Nonempty := ⟨z, hz, hmin⟩
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le
    hausdorffDist_nonneg, fun ε hε ↦ ?_⟩
  obtain ⟨d, hd⟩ := hex.exists_forall_ediam_lt hS
    (ENNReal.ofReal_pos.2 (show 0 < ε / 4 by positivity))
  filter_upwards [hL.eventually_forall_infDist_lt hS hex hc hD hf hm hU
    (show 0 < ε / 4 by positivity), eventually_ge_atTop d] with k hk hkd
  refine (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_).trans_lt (half_lt_self hε)
  · intro y hy
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
    obtain ⟨w, hwp⟩ := hfeas k p hp
    obtain ⟨v, hv, hdist⟩ := (infDist_lt_iff hM).1 (hk p hp w hwp)
    have hyw : dist y w < ε / 4 := edist_lt_ofReal.1 ((edist_le_ediam_of_mem hyp hwp.1).trans_lt
      (hd p (by rw [hL.length_of_mem hp]; exact hkd)))
    exact ⟨v, hv, ((dist_triangle y w v).trans_lt (by linarith)).le⟩
  · intro w hw
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 (hL.subset_iUnion hS hβ hm hUm k hw)
    exact ⟨w, mem_biUnion hp hwp.1, by simp [(half_pos hε).le]⟩

end Cutoff

/-! ### The breadth-first method with the cut-off test -/

section CutoffUpper

variable {X : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- The state of the **breadth-first method with the cut-off test**: the list of generation `k`
and the upper bound `U k`. The children of the list with a feasible point are generated; the
upper bound of the next generation is the least of `U k` and their values `u q`; and those whose
lower bound exceeds it are deleted. With `u q` the upper endpoint of an inclusion function on the
box of `q`, this is the update of `UF*` in Algorithm 11.1 of
[Moore–Kearfott–Cloud, Section 11.2.1][MooreKearfottCloud2009], which asks for a feasible center
of the box instead of a feasible point (either makes `u q` an upper bound of the minimum); with
`u q = f (pt q)` at a feasible point `pt q`, it is the bound from point values of test 2 there.
The deletion of children without a feasible point is their test 1 (b), here exact. Algorithm 11.1
updates `UF*` box by box, so that a box may be tested against an earlier, larger value; here all
children of a generation are tested against the same value. Both are breadth-first lists with the
cut-off test (`ConvexAnalysis.BranchAndBound.IsCutoffList`). -/
noncomputable def cutoffState (D : Set X) (S : List ι → Set X) (β u : List ι → ℝ) :
    ℕ → Finset (List ι) × ℝ
  | 0 => ({[]}, u [])
  | k + 1 =>
    let s := cutoffState D S β u k
    let C := (children s.1).filter fun q ↦ (S q ∩ D).Nonempty
    let U := C.fold min s.2 u
    (C.filter fun q ↦ β q ≤ U, U)

/-- The **lists of the breadth-first method with the cut-off test**: the children with a feasible
point of the nodes of the list `k` whose bound is at most
`ConvexAnalysis.BranchAndBound.cutoffUpper D S β u (k + 1)`. -/
noncomputable def cutoffNodes (D : Set X) (S : List ι → Set X) (β u : List ι → ℝ) (k : ℕ) :
    Finset (List ι) :=
  (cutoffState D S β u k).1

/-- The **upper bounds of the cut-off test**: `U 0 = u []`, and `U (k + 1)` is the least of `U k`
and the values `u q` of the children `q` with a feasible point of the list `k`. -/
noncomputable def cutoffUpper (D : Set X) (S : List ι → Set X) (β u : List ι → ℝ) (k : ℕ) : ℝ :=
  (cutoffState D S β u k).2

variable {D : Set X} {S : List ι → Set X} {β u : List ι → ℝ}

/-- The first list is the root. -/
theorem cutoffNodes_zero : cutoffNodes D S β u 0 = {[]} := rfl

/-- The first upper bound is `u` at the root. -/
theorem cutoffUpper_zero : cutoffUpper D S β u 0 = u [] := rfl

/-- The recursion of the upper bounds of the cut-off test. -/
theorem cutoffUpper_succ (k : ℕ) [DecidablePred fun q : List ι ↦ (S q ∩ D).Nonempty] :
    cutoffUpper D S β u (k + 1) =
      ((children (cutoffNodes D S β u k)).filter
        fun q ↦ (S q ∩ D).Nonempty).fold min (cutoffUpper D S β u k) u := by
  simp only [cutoffUpper, cutoffNodes, cutoffState]
  congr

/-- The nodes of the list `k + 1` are the children with a feasible point of the nodes of the list
`k` that pass the cut-off test. -/
theorem mem_cutoffNodes_succ {k : ℕ} {q : List ι} :
    q ∈ cutoffNodes D S β u (k + 1) ↔ (∃ p ∈ cutoffNodes D S β u k, ∃ i, q = i :: p) ∧
      (S q ∩ D).Nonempty ∧ β q ≤ cutoffUpper D S β u (k + 1) := by
  classical
  simp only [cutoffNodes, cutoffUpper, cutoffState, Finset.mem_filter, mem_children, and_assoc]

/-- **The upper bounds of the cut-off test decrease.** -/
theorem antitone_cutoffUpper : Antitone (cutoffUpper D S β u) := by
  classical
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [cutoffUpper_succ, Finset.fold_min_le]
  exact Or.inl le_rfl

/-- The listed nodes have a feasible point, if `D` is nonempty. -/
theorem nonempty_of_mem_cutoffNodes (hS : IsSubdivision D S) (hD : D.Nonempty) {k : ℕ}
    {p : List ι} (hp : p ∈ cutoffNodes D S β u k) : (S p ∩ D).Nonempty := by
  cases k with
  | zero =>
    obtain rfl : p = [] := Finset.mem_singleton.1 hp
    obtain ⟨y, hy⟩ := hD
    exact ⟨y, hS.subset_root hy, hy⟩
  | succ k => exact (mem_cutoffNodes_succ.1 hp).2.1

/-- The breadth-first method with the cut-off test gives a breadth-first list with the cut-off
test, for every objective. -/
theorem isCutoffList_cutoffNodes {f : X → ℝ} :
    IsCutoffList D f S β (cutoffUpper D S β u) (cutoffNodes D S β u) where
  zero := rfl
  mem_succ _ _ hq := ⟨(mem_cutoffNodes_succ.1 hq).1, (mem_cutoffNodes_succ.1 hq).2.2⟩
  mem_succ_of_isMinOn _ p hp i z hz _ hb :=
    mem_cutoffNodes_succ.2 ⟨⟨p, hp, i, rfl⟩, ⟨z, hz⟩, hb⟩

/-- The upper bounds of the cut-off test are at least every common lower bound `m` of the values
`u q` of the nodes with a feasible point. -/
theorem le_cutoffUpper (hS : IsSubdivision D S) (hD : D.Nonempty) {m : ℝ}
    (hu : ∀ q, (S q ∩ D).Nonempty → m ≤ u q) (k : ℕ) : m ≤ cutoffUpper D S β u k := by
  classical
  induction k with
  | zero =>
    obtain ⟨y, hy⟩ := hD
    exact hu [] ⟨y, hS.subset_root hy, hy⟩
  | succ k ih =>
    rw [cutoffUpper_succ, Finset.le_fold_min]
    exact ⟨ih, fun q hq ↦ hu q (Finset.mem_filter.1 hq).2⟩

/-- **No point is lost** by the breadth-first method: a feasible point `z` whose value is at most
every upper bound lies in a set of every list. -/
theorem exists_mem_cutoffNodes {f : X → ℝ} (hS : IsSubdivision D S) (hβ : IsLowerBound D f S β)
    {z : X} (hz : z ∈ D) (hU : ∀ k, f z ≤ cutoffUpper D S β u k) (k : ℕ) :
    ∃ p ∈ cutoffNodes D S β u k, z ∈ S p := by
  induction k with
  | zero => exact ⟨[], Finset.mem_singleton_self _, hS.subset_root hz⟩
  | succ k ih =>
    obtain ⟨p, hp, hzp⟩ := ih
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hS.inter_subset_iUnion p ⟨hzp, hz⟩)
    exact ⟨i :: p, mem_cutoffNodes_succ.2 ⟨⟨p, hp, i, rfl⟩, ⟨z, hi, hz⟩,
      (hβ _ z ⟨hi, hz⟩).trans (hU (k + 1))⟩, hi⟩

variable [PseudoMetricSpace X] {f : X → ℝ}

/-- **The upper bounds of the cut-off test converge**: if `u q` is at least the value `f z` of a
feasible point `z` for every node `q` with a feasible point (so `z` is a minimizer, and it stays
in the list), and the values `u` are consistent from above (`IsConsistent` for `-f` and `-u`),
then `U k → f z`. -/
theorem tendsto_cutoffUpper (hS : IsSubdivision D S) (hex : IsExhaustive S)
    (hβ : IsLowerBound D f S β) (hu : IsConsistent D (fun y ↦ -f y) S fun p ↦ -u p) {z : X}
    (hz : z ∈ D) (hum : ∀ q, (S q ∩ D).Nonempty → f z ≤ u q) :
    Tendsto (cutoffUpper D S β u) atTop (𝓝 (f z)) := by
  classical
  have hle := le_cutoffUpper (β := β) hS ⟨z, hz⟩ hum
  choose p hp hzp using exists_mem_cutoffNodes hS hβ hz hle
  have hlen : ∀ k, (p k).length = k := fun k ↦
    (isCutoffList_cutoffNodes (f := f)).length_of_mem (hp k)
  have hdiam := hex.tendsto_ediam_of_tendsto_length hS (p := p)
    (by simp only [hlen]; exact tendsto_id)
  have hup : Tendsto (fun k ↦ u (p k)) atTop (𝓝 (f z)) := by
    have := (hu p (fun _ ↦ z) (fun k ↦ ⟨hzp k, hz⟩) hdiam).const_add (f z)
    simp only [neg_sub_neg, add_sub_cancel, add_zero] at this
    exact this
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_add_atTop_iff_nat 1).2 hup) (fun k ↦ hle (k + 1)) fun k ↦ ?_
  rw [cutoffUpper_succ, Finset.fold_min_le]
  refine Or.inr ⟨p (k + 1), Finset.mem_filter.2 ⟨?_, z, hzp _, hz⟩, le_rfl⟩
  obtain ⟨p', hp', i, he⟩ := (mem_cutoffNodes_succ.1 (hp (k + 1))).1
  exact mem_children.2 ⟨p', hp', i, he⟩

/-- **Convergence of the breadth-first method with the cut-off test**: for a lower semicontinuous
`f` on a nonempty compact set `D`, an exhaustive subdivision, consistent lower bounds `β`, and
values `u q` that are at least the value of `f` at some feasible point of every node `q` with one
and are consistent from above, `f` has a minimizer `z` on `D`; the upper bounds
`ConvexAnalysis.BranchAndBound.cutoffUpper` decrease, are at least `f z` and tend to `f z`; the
feasible parts of the sets of every list cover the minimizers; and the union of the sets of the
list (all of which have a feasible point) converges to the set of minimizers in the Hausdorff
distance. The values `u` may be the upper endpoints of an inclusion function, or the values of
`f` at feasible points (`ConvexAnalysis.BranchAndBound.isConsistent_neg_comp`). -/
theorem exists_isMinOn_and_tendsto_cutoffUpper (hS : IsSubdivision D S) (hex : IsExhaustive S)
    (hβ : IsLowerBound D f S β) (hc : IsConsistent D f S β)
    (hu : IsConsistent D (fun y ↦ -f y) S fun p ↦ -u p) (hD : IsCompact D) (hDne : D.Nonempty)
    (hf : LowerSemicontinuousOn f D) (hum : ∀ q, (S q ∩ D).Nonempty → ∃ y ∈ S q ∩ D, f y ≤ u q) :
    ∃ z ∈ D, IsMinOn f D z ∧ Antitone (cutoffUpper D S β u) ∧
      (∀ k, f z ≤ cutoffUpper D S β u k) ∧ Tendsto (cutoffUpper D S β u) atTop (𝓝 (f z)) ∧
      (∀ k, {z | z ∈ D ∧ IsMinOn f D z} ⊆ ⋃ p ∈ cutoffNodes D S β u k, S p ∩ D) ∧
      Tendsto (fun k ↦ hausdorffDist (⋃ p ∈ cutoffNodes D S β u k, S p)
        {z | z ∈ D ∧ IsMinOn f D z}) atTop (𝓝 0) := by
  obtain ⟨z, hz, hmin⟩ := hf.exists_isMinOn hDne hD
  have hum' : ∀ q, (S q ∩ D).Nonempty → f z ≤ u q := fun q hq ↦ by
    obtain ⟨y, hy, hyu⟩ := hum q hq
    exact (hmin hy.2).trans hyu
  have hle := le_cutoffUpper (β := β) hS hDne hum'
  have hU := tendsto_cutoffUpper hS hex hβ hu hz hum'
  have hm := hmin.isGLB hz
  have hL : IsCutoffList D f S β (cutoffUpper D S β u) (cutoffNodes D S β u) :=
    isCutoffList_cutoffNodes
  exact ⟨z, hz, hmin, antitone_cutoffUpper, hle, hU, hL.subset_iUnion hS hβ hm hle,
    hL.tendsto_hausdorffDist_of_nonempty hS hex hβ hc hD hf hm hle hU
      fun _ _ hp ↦ nonempty_of_mem_cutoffNodes hS hDne hp⟩

end CutoffUpper

end BranchAndBound

/-! ### Longest-edge bisection of boxes -/

namespace Box

section Bisection

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- An index of a largest entry of `w`. For the edge lengths `w = b - a` of a box `Icc a b`, it is
a longest edge. -/
noncomputable def longestEdge (w : ι → ℝ) : ι :=
  (Finset.univ.exists_max_image w Finset.univ_nonempty).choose

omit [DecidableEq ι] in
/-- The longest edge is at least as long as every edge. -/
theorem apply_le_apply_longestEdge (w : ι → ℝ) (j : ι) : w j ≤ w (longestEdge w) :=
  (Finset.univ.exists_max_image w Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

/-- The edge lengths after one longest-edge bisection: the largest entry of `w` is halved. -/
noncomputable def halveLongest (w : ι → ℝ) : ι → ℝ :=
  update w (longestEdge w) (w (longestEdge w) / 2)

/-- **Longest-edge bisection** of the box `Icc B.1 B.2`, given by its corners: the half
`c = false` is the lower and `c = true` the upper half along a longest edge. -/
noncomputable def bisect (B : (ι → ℝ) × (ι → ℝ)) (c : Bool) : (ι → ℝ) × (ι → ℝ) :=
  if c then (update B.1 (longestEdge (B.2 - B.1)) ((B.1 (longestEdge (B.2 - B.1)) +
    B.2 (longestEdge (B.2 - B.1))) / 2), B.2)
  else (B.1, update B.2 (longestEdge (B.2 - B.1)) ((B.1 (longestEdge (B.2 - B.1)) +
    B.2 (longestEdge (B.2 - B.1))) / 2))

/-- The **bisection tree** of the box `Icc a b`: the corners of the box at the node `p`, obtained
from `Icc a b` by the longest-edge bisections listed in `p` (the last one first). -/
noncomputable def bisectionTree (a b : ι → ℝ) : List Bool → (ι → ℝ) × (ι → ℝ)
  | [] => (a, b)
  | c :: p => bisect (bisectionTree a b p) c

/-- The box at the node `p` of the bisection tree of `Icc a b`. -/
noncomputable def bisectionSet (a b : ι → ℝ) (p : List Bool) : Set (ι → ℝ) :=
  Icc (bisectionTree a b p).1 (bisectionTree a b p).2

/-- Both halves of a box have the edge lengths of the box, with the longest edge halved. -/
theorem bisect_snd_sub_fst (B : (ι → ℝ) × (ι → ℝ)) (c : Bool) :
    (bisect B c).2 - (bisect B c).1 = halveLongest (B.2 - B.1) := by
  funext j
  by_cases hj : j = longestEdge (B.2 - B.1)
  · subst hj
    cases c <;> simp [bisect, halveLongest] <;> ring
  · cases c <;> simp [bisect, halveLongest, hj]

/-- Both halves of a box have the same edge lengths; at depth `d`, they are the `d`-th iterate of
`ConvexAnalysis.Box.halveLongest` on `b - a`. -/
theorem bisectionTree_snd_sub_fst (a b : ι → ℝ) (p : List Bool) :
    (bisectionTree a b p).2 - (bisectionTree a b p).1 = halveLongest^[p.length] (b - a) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [bisectionTree, bisect_snd_sub_fst, ih, List.length_cons, iterate_succ_apply']

/-- Halving the longest edge keeps the edge lengths nonnegative. -/
theorem halveLongest_nonneg {w : ι → ℝ} (hw : 0 ≤ w) : 0 ≤ halveLongest w := by
  intro j
  by_cases hj : j = longestEdge w
  · subst hj
    have h0 : 0 ≤ w (longestEdge w) := hw _
    simp only [halveLongest, update_self, Pi.zero_apply]
    positivity
  · simpa [halveLongest, hj] using hw j

/-- Halving the longest edge does not increase the edge lengths. -/
theorem halveLongest_le {w : ι → ℝ} (hw : 0 ≤ w) : halveLongest w ≤ w := by
  intro j
  by_cases hj : j = longestEdge w
  · subst hj
    have h0 : 0 ≤ w (longestEdge w) := hw _
    simp only [halveLongest, update_self]
    linarith
  · simp [halveLongest, hj]

/-- Repeated halving keeps the edge lengths nonnegative. -/
theorem halveLongest_iterate_nonneg {w : ι → ℝ} (hw : 0 ≤ w) (k : ℕ) :
    0 ≤ halveLongest^[k] w := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    rw [iterate_succ_apply']
    exact halveLongest_nonneg ih

/-- Halving the longest edge keeps the edge lengths positive. -/
theorem halveLongest_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) (i : ι) : 0 < halveLongest w i := by
  by_cases hi : i = longestEdge w
  · subst hi
    simpa [halveLongest] using hw _
  · simpa [halveLongest, hi] using hw i

/-- Repeated halving keeps the edge lengths positive. -/
theorem halveLongest_iterate_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) (k : ℕ) (i : ι) :
    0 < halveLongest^[k] w i := by
  induction k generalizing i with
  | zero => exact hw i
  | succ k ih =>
    rw [iterate_succ_apply']
    exact halveLongest_pos ih i

/-- Repeated halving decreases the edge lengths. -/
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

/-- After `n m` longest-edge bisections of a box in `n` dimensions whose edges have length at most
`W`, every edge has length at most `W / 2 ^ m`. -/
theorem halveLongest_iterate_mul_le {w : ι → ℝ} {W : ℝ} (hw : 0 ≤ w) (hW : ∀ i, w i ≤ W)
    (m : ℕ) (i : ι) : halveLongest^[Fintype.card ι * m] w i ≤ W / 2 ^ m := by
  induction m generalizing w W with
  | zero => simpa using hW i
  | succ m ih =>
    rw [mul_add_one, iterate_add_apply]
    calc _ ≤ W / 2 / 2 ^ m :=
          ih (halveLongest_iterate_nonneg hw _) (halveLongest_iterate_card_le hw hW)
      _ = W / 2 ^ (m + 1) := by rw [pow_succ', div_div]

/-- The corners of the boxes of the bisection tree of `Icc a b`, `a ≤ b`, are ordered. -/
theorem bisectionTree_fst_le_snd {a b : ι → ℝ} (hab : a ≤ b) (p : List Bool) :
    (bisectionTree a b p).1 ≤ (bisectionTree a b p).2 := by
  have := halveLongest_iterate_nonneg (sub_nonneg.2 hab) p.length
  rw [← bisectionTree_snd_sub_fst] at this
  exact sub_nonneg.1 this

/-- The boxes of the bisection tree of a box with positive edge lengths have positive edge
lengths. -/
theorem bisectionTree_fst_lt_snd {a b : ι → ℝ} (hab : ∀ i, a i < b i) (p : List Bool) (i : ι) :
    (bisectionTree a b p).1 i < (bisectionTree a b p).2 i := by
  have := halveLongest_iterate_pos (w := b - a) (fun i ↦ sub_pos.2 (hab i)) p.length i
  rw [← bisectionTree_snd_sub_fst] at this
  exact sub_pos.1 this

/-- Both halves of a box lie in the box. -/
theorem Icc_bisect_subset {B : (ι → ℝ) × (ι → ℝ)} (hB : B.1 ≤ B.2) (c : Bool) :
    Icc (bisect B c).1 (bisect B c).2 ⊆ Icc B.1 B.2 := by
  have hi := hB (longestEdge (B.2 - B.1))
  cases c
  · refine Icc_subset_Icc le_rfl (update_le_iff.2 ⟨?_, fun j _ ↦ le_rfl⟩)
    linarith
  · refine Icc_subset_Icc (le_update_iff.2 ⟨?_, fun j _ ↦ le_rfl⟩) le_rfl
    linarith

/-- The two halves of a box cover the box. -/
theorem Icc_subset_iUnion_bisect (B : (ι → ℝ) × (ι → ℝ)) :
    Icc B.1 B.2 ⊆ ⋃ c, Icc (bisect B c).1 (bisect B c).2 := by
  intro y hy
  rcases le_total (y (longestEdge (B.2 - B.1)))
    ((B.1 (longestEdge (B.2 - B.1)) + B.2 (longestEdge (B.2 - B.1))) / 2) with h | h
  · exact mem_iUnion.2 ⟨false, hy.1, le_update_iff.2 ⟨h, fun j _ ↦ hy.2 j⟩⟩
  · exact mem_iUnion.2 ⟨true, update_le_iff.2 ⟨h, fun j _ ↦ hy.1 j⟩, hy.2⟩

/-- The boxes of the bisection tree of `Icc a b` lie in `Icc a b`. -/
theorem bisectionSet_subset {a b : ι → ℝ} (hab : a ≤ b) (p : List Bool) :
    bisectionSet a b p ⊆ Icc a b := by
  induction p with
  | nil => exact subset_rfl
  | cons c p ih => exact (Icc_bisect_subset (bisectionTree_fst_le_snd hab p) c).trans ih

/-- The diameter of a box of the bisection tree depends only on its depth. -/
theorem diam_bisectionSet {a b : ι → ℝ} (hab : a ≤ b) (p : List Bool) :
    diam (bisectionSet a b p) = ‖halveLongest^[p.length] (b - a)‖ := by
  rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab p),
    bisectionTree_snd_sub_fst]

/-- **Explicit exhaustiveness of longest-edge bisection**: the boxes at depth at least `n m` have
at most `1 / 2 ^ m` times the diameter of `Icc a b`, `n` the dimension. [HT, Section IV.3.2][HT]
states the exhaustiveness without proof and without a rate. -/
theorem diam_bisectionSet_le {a b : ι → ℝ} (hab : a ≤ b) {m : ℕ} {p : List Bool}
    (hp : Fintype.card ι * m ≤ p.length) : diam (bisectionSet a b p) ≤ ‖b - a‖ / 2 ^ m := by
  have hw : 0 ≤ b - a := sub_nonneg.2 hab
  rw [diam_bisectionSet hab]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (halveLongest_iterate_nonneg hw _ i)]
  refine (halveLongest_iterate_antitone hw hp i).trans
    (halveLongest_iterate_mul_le hw (fun j ↦ ?_) m i)
  exact (le_abs_self _).trans (norm_le_pi_norm (b - a) j)

end Bisection

section Midpoint

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The center of a box lies in the box. -/
theorem midpoint_mem_Icc {a b : ι → ℝ} (hab : a ≤ b) : midpoint ℝ a b ∈ Icc a b :=
  segment_subset_Icc hab (midpoint_mem_segment a b)

/-- Every point of a box lies within half its width of the center (in the sup norm). -/
theorem norm_sub_midpoint_le {a b y : ι → ℝ} (hy : y ∈ Icc a b) :
    ‖y - midpoint ℝ a b‖ ≤ ‖b - a‖ / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have h1 := norm_le_pi_norm (b - a) i
  rw [Pi.sub_apply, Real.norm_eq_abs] at h1 ⊢
  have h2 := le_abs_self (b i - a i)
  have h3 := hy.1 i
  have h4 := hy.2 i
  rw [midpoint_eq_smul_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, invOf_eq_inv,
    abs_sub_le_iff]
  constructor <;> linarith

end Midpoint

end Box

namespace BranchAndBound

open Box

section Bisection

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- The bisection tree is a subdivision tree of the box `Icc a b`. -/
theorem isSubdivision_bisectionSet {a b : ι → ℝ} (hab : a ≤ b) :
    IsSubdivision (Icc a b) (bisectionSet a b) where
  subset_root := subset_rfl
  subset_parent p _ := Icc_bisect_subset (bisectionTree_fst_le_snd hab p) _
  inter_subset_iUnion _ := inter_subset_left.trans (Icc_subset_iUnion_bisect _)

/-- **Longest-edge bisection is exhaustive** [HT, Section IV.3.2][HT]. -/
theorem isExhaustive_bisectionSet {a b : ι → ℝ} (hab : a ≤ b) :
    IsExhaustive (bisectionSet a b) := by
  refine (isSubdivision_bisectionSet hab).isExhaustive_of_tendsto_diam isCompact_Icc.isBounded
    fun p hp ↦ ?_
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

/-- The boxes of the `k`-th list of a breadth-first list with the cut-off test on the bisection
tree have diameter at most `‖b - a‖ / 2 ^ ⌊k / n⌋`, `n` the dimension: they all have depth
`k`. -/
theorem IsCutoffList.diam_le {X : Type*} {D : Set X} {f : X → ℝ} {S : List Bool → Set X}
    {a b : ι → ℝ} (hab : a ≤ b) {β : List Bool → ℝ} {U : ℕ → ℝ} {L : ℕ → Finset (List Bool)}
    (hL : IsCutoffList D f S β U L) {k : ℕ} {p : List Bool} (hp : p ∈ L k) :
    diam (bisectionSet a b p) ≤ ‖b - a‖ / 2 ^ (k / Fintype.card ι) :=
  diam_bisectionSet_le hab (by rw [hL.length_of_mem hp]; exact Nat.mul_div_le k _)

end Bisection

/-! ### Relaxation bounds on boxes -/

section Relaxation

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)} {a b : ι → ℝ}
  {R : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) → ℝ} {ω : ℝ → ℝ}

/-- `IsBoxRelaxation f a b R ω`: `R` is a **box relaxation** of `f` on `Icc a b` with gap `ω`:
for every box `Icc B.1 B.2` in `Icc a b`, the function `R B` lies below `f` on the box, and
`f - R B` is at most `ω ‖B.2 - B.1‖` there, `‖B.2 - B.1‖` being the diameter of the box in the sup
norm. The McCormick relaxation (`ConvexAnalysis.BranchAndBound.isBoxRelaxation_mcCormick`) and
the αBB underestimators are examples; `R B` is typically convex, but this is not asked. -/
structure IsBoxRelaxation (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) (R : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) → ℝ)
    (ω : ℝ → ℝ) : Prop where
  /-- The relaxation lies below `f` on the box. -/
  le : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
    ∀ y ∈ Icc B.1 B.2, R B y ≤ f y
  /-- The gap is at most `ω` of the diameter of the box. -/
  sub_le : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
    ∀ y ∈ Icc B.1 B.2, f y - R B y ≤ ω ‖B.2 - B.1‖

/-- The **relaxation bound** of the box `Icc B.1 B.2`: the infimum of its relaxation `R B` over its
feasible part, the optimal value of the relaxed problem. On a box without a feasible point it is
the junk value `sInf ∅ = 0`. No theorem depends on it, since lower bounds and consistency concern
feasible points only; runs delete such boxes
(`ConvexAnalysis.BranchAndBound.bestFirstPrunedPartition` does), and a run that kept one would
have to respect its bound `0` in the best-first selection. -/
noncomputable def relaxationBoxBound (D : Set (ι → ℝ))
    (R : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) → ℝ) (B : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  sInf (R B '' (Icc B.1 B.2 ∩ D))

/-- The gap of a box relaxation in terms of the diameter of the box. -/
theorem IsBoxRelaxation.sub_le_diam (hR : IsBoxRelaxation f a b R ω) {B : (ι → ℝ) × (ι → ℝ)}
    (hB : B.1 ≤ B.2) (hBab : Icc B.1 B.2 ⊆ Icc a b) {y : ι → ℝ} (hy : y ∈ Icc B.1 B.2) :
    f y - R B y ≤ ω (diam (Icc B.1 B.2)) := by
  rw [diam_Icc_eq_norm_sub hB]
  exact hR.sub_le B hB hBab y hy

/-- A box relaxation of a function `f` continuous on `Icc a b` is bounded below on every box in
`Icc a b`. -/
theorem IsBoxRelaxation.bddBelow_image (hR : IsBoxRelaxation f a b R ω)
    (hf : ContinuousOn f (Icc a b)) {B : (ι → ℝ) × (ι → ℝ)} (hB : B.1 ≤ B.2)
    (hBab : Icc B.1 B.2 ⊆ Icc a b) : BddBelow (R B '' (Icc B.1 B.2 ∩ D)) := by
  obtain ⟨m, hm⟩ := isCompact_Icc.bddBelow_image hf
  refine ⟨m - ω ‖B.2 - B.1‖, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have h1 := hm (mem_image_of_mem f (hBab hw.1))
  have h2 := hR.sub_le B hB hBab w hw.1
  linarith

/-- The relaxation bound of a box in `Icc a b` is a lower bound of `f` on its feasible part, for
`f` continuous on `Icc a b`. -/
theorem relaxationBoxBound_le (hR : IsBoxRelaxation f a b R ω) (hf : ContinuousOn f (Icc a b))
    {B : (ι → ℝ) × (ι → ℝ)} (hB : B.1 ≤ B.2) (hBab : Icc B.1 B.2 ⊆ Icc a b) {y : ι → ℝ}
    (hy : y ∈ Icc B.1 B.2 ∩ D) : relaxationBoxBound D R B ≤ f y :=
  (csInf_le (hR.bddBelow_image hf hB hBab) (mem_image_of_mem (R B) hy)).trans
    (hR.le B hB hBab y hy.1)

/-- The relaxation bound of a box with a feasible point is at least every lower bound `c` of `f`
on the feasible part of the box minus `ω` of its diameter. -/
theorem sub_le_relaxationBoxBound (hR : IsBoxRelaxation f a b R ω) {B : (ι → ℝ) × (ι → ℝ)}
    (hB : B.1 ≤ B.2) (hBab : Icc B.1 B.2 ⊆ Icc a b) (hne : (Icc B.1 B.2 ∩ D).Nonempty) {c : ℝ}
    (hc : ∀ y ∈ Icc B.1 B.2 ∩ D, c ≤ f y) : c - ω ‖B.2 - B.1‖ ≤ relaxationBoxBound D R B := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  linarith [hc y hy, hR.sub_le B hB hBab y hy.1]

/-- **Monotonicity of relaxation bounds**: if the relaxation of a box `B'` inside `B` lies above
that of `B` on the feasible part of `B'` (relaxations built from convex envelopes on the box
increase as the box shrinks), then the bound of `B'` is at least that of `B`, provided `B'` has a
feasible point. -/
theorem relaxationBoxBound_le_relaxationBoxBound (hR : IsBoxRelaxation f a b R ω)
    (hf : ContinuousOn f (Icc a b)) {B B' : (ι → ℝ) × (ι → ℝ)} (hB : B.1 ≤ B.2)
    (hBab : Icc B.1 B.2 ⊆ Icc a b) (hsub : Icc B'.1 B'.2 ⊆ Icc B.1 B.2)
    (hne : (Icc B'.1 B'.2 ∩ D).Nonempty) (hle : ∀ y ∈ Icc B'.1 B'.2 ∩ D, R B y ≤ R B' y) :
    relaxationBoxBound D R B ≤ relaxationBoxBound D R B' := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (csInf_le (hR.bddBelow_image hf hB hBab)
    (mem_image_of_mem (R B) ⟨hsub hy.1, hy.2⟩)).trans (hle y hy)

variable {κ : Type*} {T : List κ → (ι → ℝ) × (ι → ℝ)}

/-- On every tree of boxes `T` in `Icc a b`, the relaxation bounds are **lower bounds**, for `f`
continuous on `Icc a b`. -/
theorem isLowerBound_relaxationBoxBound (hR : IsBoxRelaxation f a b R ω)
    (hf : ContinuousOn f (Icc a b)) (hT : ∀ p, (T p).1 ≤ (T p).2)
    (hTab : ∀ p, Icc (T p).1 (T p).2 ⊆ Icc a b) :
    IsLowerBound D f (fun p ↦ Icc (T p).1 (T p).2) fun p ↦ relaxationBoxBound D R (T p) :=
  fun p _ hy ↦ relaxationBoxBound_le hR hf (hT p) (hTab p) hy

/-- On every tree of boxes `T` in `Icc a b`, the relaxation bounds are **consistent**, for `f`
continuous on `Icc a b` and a gap `ω t → 0` as `t → 0`: they are within `ω (diam)` of the
infimum of `f` on the box. -/
theorem isConsistent_relaxationBoxBound (hR : IsBoxRelaxation f a b R ω)
    (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hf : ContinuousOn f (Icc a b)) (hT : ∀ p, (T p).1 ≤ (T p).2)
    (hTab : ∀ p, Icc (T p).1 (T p).2 ⊆ Icc a b) :
    IsConsistent D f (fun p ↦ Icc (T p).1 (T p).2) fun p ↦ relaxationBoxBound D R (T p) := by
  refine (isLowerBound_relaxationBoxBound hR hf hT hTab).isConsistent_of_uniformContinuousOn
    (IsCompact.uniformContinuousOn_of_continuous isCompact_Icc hf)
    (fun p ↦ inter_subset_left.trans (hTab p)) hω fun p _ hne c hc ↦ ?_
  rw [diam_Icc_eq_norm_sub (hT p)]
  exact sub_le_relaxationBoxBound hR (hT p) (hTab p) hne fun y hy ↦ hc y ⟨hy.1, hTab p hy.1⟩

variable [Nonempty ι] [DecidableEq ι] {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool}
  {x : ℕ → ι → ℝ}

/-- **Branch and bound with relaxation bounds** on the bisection tree of `Icc a b` is a branch
and bound run: the best-first run that deletes by bound and by infeasibility, for a nonempty
`D` in the box, `f` continuous on the box, and a feasible point `pt p` of every node that has
one. -/
theorem isRun_relaxationBoxBound (hR : IsBoxRelaxation f a b R ω) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hne : D.Nonempty) (hf : ContinuousOn f (Icc a b))
    {pt : List Bool → ι → ℝ}
    (hpt : ∀ p, (bisectionSet a b p ∩ D).Nonempty → pt p ∈ bisectionSet a b p ∩ D) :
    IsRun D f (bisectionSet a b) (fun p ↦ relaxationBoxBound D R (bisectionTree a b p))
      (bestFirstPrunedPartition D f (bisectionSet a b)
        (fun p ↦ relaxationBoxBound D R (bisectionTree a b p)) pt)
      (bestFirstPrunedNode D f (bisectionSet a b)
        (fun p ↦ relaxationBoxBound D R (bisectionTree a b p)) pt)
      fun k ↦ pt (bestFirstPrunedNode D f (bisectionSet a b)
        (fun p ↦ relaxationBoxBound D R (bisectionTree a b p)) pt k) :=
  isRun_bestFirstPruned ((isSubdivision_bisectionSet hab).mono hD)
    (isLowerBound_relaxationBoxBound hR hf (bisectionTree_fst_le_snd hab)
      (bisectionSet_subset hab)) hne hpt

/-- **Convergence of branch and bound with relaxation bounds** on the bisection tree of
`Icc a b`: for `f` continuous on the box, a box relaxation with gap `ω t → 0` and a closed
feasible set `D` in the box, on every run `f` has a minimizer `z` on `D`, and the bounds of the
selected boxes and the incumbent values tend to `f z`. -/
theorem exists_isMinOn_and_tendsto_relaxationBoxBound
    (h : IsRun D f (bisectionSet a b) (fun p ↦ relaxationBoxBound D R (bisectionTree a b p)) P
      sel x)
    (hR : IsBoxRelaxation f a b R ω) (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hf : ContinuousOn f (Icc a b)) :
    ∃ z ∈ D, IsMinOn f D z ∧
      Tendsto (fun k ↦ relaxationBoxBound D R (bisectionTree a b (sel k))) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f x) atTop (𝓝 (f z)) :=
  h.exists_isMinOn_and_tendsto ((isSubdivision_bisectionSet hab).mono hD)
    (isExhaustive_bisectionSet hab)
    (isLowerBound_relaxationBoxBound hR hf (bisectionTree_fst_le_snd hab)
      (bisectionSet_subset hab))
    (isConsistent_relaxationBoxBound hR hω hf (bisectionTree_fst_le_snd hab)
      (bisectionSet_subset hab))
    (isCompact_Icc.of_isClosed_subset hDc hD) (hf.mono hD).lowerSemicontinuousOn

/-- Every cluster point of the points evaluated by branch and bound with relaxation bounds
minimizes `f` on the closed set `D`. -/
theorem isMinOn_of_mapClusterPt_relaxationBoxBound
    (h : IsRun D f (bisectionSet a b) (fun p ↦ relaxationBoxBound D R (bisectionTree a b p)) P
      sel x)
    (hR : IsBoxRelaxation f a b R ω) (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hf : ContinuousOn f (Icc a b)) {z : ι → ℝ}
    (hz : MapClusterPt z atTop x) : z ∈ D ∧ IsMinOn f D z :=
  h.isMinOn_of_mapClusterPt ((isSubdivision_bisectionSet hab).mono hD)
    (isExhaustive_bisectionSet hab)
    (isLowerBound_relaxationBoxBound hR hf (bisectionTree_fst_le_snd hab)
      (bisectionSet_subset hab))
    (isConsistent_relaxationBoxBound hR hω hf (bisectionTree_fst_le_snd hab)
      (bisectionSet_subset hab)) hDc (hf.mono hD).lowerSemicontinuousOn hz

/-- Every cluster point of feasible points `y k` with `f (y k) ≤ incumbent f x k`, for example
the incumbent points, minimizes `f` on the closed set `D`, for branch and bound with relaxation
bounds; and such cluster points exist. -/
theorem isMinOn_of_mapClusterPt_of_le_incumbent_relaxationBoxBound
    (h : IsRun D f (bisectionSet a b) (fun p ↦ relaxationBoxBound D R (bisectionTree a b p)) P
      sel x)
    (hR : IsBoxRelaxation f a b R ω) (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hf : ContinuousOn f (Icc a b)) {y : ℕ → ι → ℝ}
    (hyD : ∀ k, y k ∈ D) (hy : ∀ k, f (y k) ≤ incumbent f x k) :
    (∃ z, MapClusterPt z atTop y) ∧
      ∀ z, MapClusterPt z atTop y → z ∈ D ∧ IsMinOn f D z := by
  refine ⟨?_, fun z hz ↦ h.isMinOn_of_mapClusterPt_of_le_incumbent
    ((isSubdivision_bisectionSet hab).mono hD) (isExhaustive_bisectionSet hab)
    (isLowerBound_relaxationBoxBound hR hf (bisectionTree_fst_le_snd hab)
      (bisectionSet_subset hab))
    (isConsistent_relaxationBoxBound hR hω hf (bisectionTree_fst_le_snd hab)
      (bisectionSet_subset hab)) hDc (hf.mono hD).lowerSemicontinuousOn hyD hy hz⟩
  obtain ⟨z, -, hz⟩ := (isCompact_Icc.of_isClosed_subset hDc hD).exists_mapClusterPt
    (u := y) (f := atTop) (tendsto_principal.2 (Eventually.of_forall hyD))
  exact ⟨z, hz⟩

/-- **Finite termination of branch and bound with relaxation bounds**: for every `ε > 0`, the
stopping test `incumbent - bound ≤ ε` holds at some step, and then one of the evaluated points is
`ε`-optimal. -/
theorem exists_incumbent_sub_bound_le_relaxationBoxBound
    (h : IsRun D f (bisectionSet a b) (fun p ↦ relaxationBoxBound D R (bisectionTree a b p)) P
      sel x)
    (hR : IsBoxRelaxation f a b R ω) (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b)
    (hD : D ⊆ Icc a b) (hf : ContinuousOn f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, incumbent f x k - relaxationBoxBound D R (bisectionTree a b (sel k)) ≤ ε ∧
      ∃ j ≤ k, ∀ y ∈ D, f (x j) ≤ f y + ε :=
  h.exists_incumbent_sub_bound_le ((isSubdivision_bisectionSet hab).mono hD)
    (isExhaustive_bisectionSet hab)
    (isLowerBound_relaxationBoxBound hR hf (bisectionTree_fst_le_snd hab)
      (bisectionSet_subset hab))
    (isConsistent_relaxationBoxBound hR hω hf (bisectionTree_fst_le_snd hab)
      (bisectionSet_subset hab)) hε

end Relaxation

/-! ### Iteration bounds and rates on the bisection tree -/

section Rates

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
  {D : Set (ι → ℝ)} {a b : ι → ℝ} {β : List Bool → ℝ} {P : ℕ → Finset (List Bool)}
  {sel : ℕ → List Bool} {x : ℕ → ι → ℝ}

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

/-- **Counting nodes of the binary tree**: among `2 ^ d` distinct nodes, one has depth at least
`d`, since there are only `2 ^ d - 1` nodes of depth less than `d`. This is the counting step of
the iteration bounds and rates below. -/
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

/-- **Iteration bound for branch and bound on the bisection tree**: if the gap between the value at
the evaluated point and the bound of the selected box is at most `ω` of its diameter, `ω`
monotone on `[0, ∞)`, and `ω (‖b - a‖ / 2 ^ m) ≤ ε`, then the stopping test
`incumbent - bound ≤ ε` holds at some step `k < 2 ^ (n m)`, `n` the dimension, and the incumbent
value is then within `ε` of every value of `f` on `D`. Among the first `2 ^ (n m)` selected boxes
one has depth at least `n m` (`ConvexAnalysis.BranchAndBound.exists_lt_two_pow_le_length`), so
diameter at most `‖b - a‖ / 2 ^ m` (`ConvexAnalysis.Box.diam_bisectionSet_le`). -/
theorem IsRun.exists_lt_two_pow_incumbent_sub_bound_le
    (h : IsRun D f (bisectionSet a b) β P sel x) (hab : a ≤ b) (hD : D ⊆ Icc a b)
    (hβ : IsLowerBound D f (bisectionSet a b) β) {ω : ℝ → ℝ} (hω : MonotoneOn ω (Ici 0))
    (hgap : ∀ k, f (x k) - β (sel k) ≤ ω (diam (bisectionSet a b (sel k)))) {ε : ℝ} {m : ℕ}
    (hm : ω (‖b - a‖ / 2 ^ m) ≤ ε) :
    ∃ k < 2 ^ (Fintype.card ι * m), incumbent f x k - β (sel k) ≤ ε ∧
      ∀ y ∈ D, incumbent f x k ≤ f y + ε := by
  obtain ⟨k, hk, hlen⟩ := exists_lt_two_pow_le_length h.injective_sel (Fintype.card ι * m)
  have hgapk : incumbent f x k - β (sel k) ≤ ε := by
    have h1 := incumbent_le (f := f) (x := x) (le_refl k)
    have h2 := hω diam_nonneg (div_nonneg (norm_nonneg _) (by positivity))
      (diam_bisectionSet_le hab hlen)
    linarith [hgap k]
  exact ⟨k, hk, hgapk, fun y hy ↦ h.incumbent_le_add_of_sub_le
    ((isSubdivision_bisectionSet hab).mono hD) hβ hgapk hy⟩

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
/-- The gap `t ↦ C t ^ α` of an approximation of order `α` is monotone on `[0, ∞)`. -/
theorem monotoneOn_mul_rpow {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) :
    MonotoneOn (fun t ↦ C * t ^ α) (Ici 0) :=
  fun _ hs _ _ hst ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hst hα) hC

/-- **Iteration bound for bounds of order `α`**: if the gap between the value at the evaluated
point and the bound of the selected box is at most `C d ^ α`, `d` its diameter, `C ≥ 0`,
`α > 0`, then for every `ε > 0` the stopping test `incumbent - bound ≤ ε` holds at some step
`k < max 1 (2 ^ n (C ‖b - a‖ ^ α / ε) ^ (n / α))`, `n` the dimension, and the incumbent value is
then within `ε` of every value of `f` on `D`. For `C = K / 2`, `α = 1` this is the bound
`max 1 ((K ‖b - a‖ / ε) ^ n)` of the Lipschitz method
(`ConvexAnalysis.BranchAndBound.exists_lt_incumbent_sub_lipschitzBound_le`). -/
theorem IsRun.exists_lt_incumbent_sub_bound_le_rpow
    (h : IsRun D f (bisectionSet a b) β P sel x) (hab : a ≤ b) (hD : D ⊆ Icc a b)
    (hβ : IsLowerBound D f (bisectionSet a b) β) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hgap : ∀ k, f (x k) - β (sel k) ≤ C * diam (bisectionSet a b (sel k)) ^ α) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k : ℕ, (k : ℝ) < max 1 ((2 : ℝ) ^ (Fintype.card ι : ℕ) *
        (C * ‖b - a‖ ^ α / ε) ^ ((Fintype.card ι : ℝ) / α)) ∧
      incumbent f x k - β (sel k) ≤ ε ∧ ∀ y ∈ D, incumbent f x k ≤ f y + ε := by
  set n := Fintype.card ι
  set W := ‖b - a‖
  set R := C * W ^ α / ε with hR
  have hW : 0 ≤ W := norm_nonneg _
  by_cases hR1 : R ≤ 1
  · obtain ⟨k, hk, hgapk⟩ := h.exists_lt_two_pow_incumbent_sub_bound_le hab hD hβ
      (monotoneOn_mul_rpow hC hα.le) hgap (m := 0) (by
        simpa [hR, div_le_one hε] using hR1)
    refine ⟨k, lt_max_of_lt_left ?_, hgapk⟩
    simp only [mul_zero, pow_zero, Nat.lt_one_iff] at hk
    simp [hk]
  · rw [not_le] at hR1
    have hs : 1 < R ^ (1 / α) := Real.one_lt_rpow hR1 (by positivity)
    obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near hs.le one_lt_two
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have hsα : (R ^ (1 / α)) ^ α = R := by
      rw [← Real.rpow_mul hR0.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hlt : R < ((2 : ℝ) ^ (N + 1)) ^ α := by
      rw [← hsα]
      exact Real.rpow_lt_rpow (by positivity) hN2 hα
    have hCW : C * W ^ α = R * ε := by rw [hR]; field_simp
    obtain ⟨k, hk, hgapk⟩ := h.exists_lt_two_pow_incumbent_sub_bound_le hab hD hβ
      (monotoneOn_mul_rpow hC hα.le) hgap (m := N + 1) (by
        show C * (W / 2 ^ (N + 1)) ^ α ≤ ε
        rw [Real.div_rpow hW (by positivity), mul_div_assoc', hCW,
          div_le_iff₀ (by positivity)]
        nlinarith)
    refine ⟨k, lt_max_of_lt_right ?_, hgapk⟩
    calc (k : ℝ) < 2 ^ (n * (N + 1)) := by exact_mod_cast hk
      _ = (2 : ℝ) ^ (n : ℕ) * ((2 : ℝ) ^ N) ^ (n : ℕ) := by
        rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ (n : ℕ) * (R ^ (1 / α)) ^ (n : ℕ) := by gcongr
      _ = (2 : ℝ) ^ (n : ℕ) * R ^ ((n : ℝ) / α) := by
        rw [← Real.rpow_natCast (R ^ (1 / α)), ← Real.rpow_mul hR0.le, one_div_mul_eq_div]

/-- **Rate of the lower bounds of branch and bound on the bisection tree**: if the bounds do not
decrease from a box to its halves, and on every box with a feasible point some feasible value is
within `ω (diam)` of the bound (`ω` monotone on `[0, ∞)`; the excess form of an inclusion
function of order `α` has `ω t = C t ^ α`), then after step `k` the bound of the selected box is
within `ω (‖b - a‖ / 2 ^ ⌊⌊log₂ (k + 1)⌋ / n⌋)` of every lower bound `m` of `f` on `D` (for example
its infimum), `n` the dimension: among the boxes selected up to step `k`, one has depth at least
`⌊log₂ (k + 1)⌋`, and the bounds increase along the run. The convergence speed of the
Moore–Skelboe algorithm is studied in [Ratschek–Rokne][RatschekRokne1988]; this form is proved
from first principles. -/
theorem IsRun.sub_bound_le (h : IsRun D f (bisectionSet a b) β P sel x) (hab : a ≤ b)
    (hmono : ∀ p i, (bisectionSet a b (i :: p) ∩ D).Nonempty → β p ≤ β (i :: p))
    {ω : ℝ → ℝ} (hω : MonotoneOn ω (Ici 0))
    (hexc : ∀ p, (bisectionSet a b p ∩ D).Nonempty →
      ∃ y ∈ bisectionSet a b p ∩ D, f y - β p ≤ ω (diam (bisectionSet a b p)))
    {m : ℝ} (hm : ∀ y ∈ D, m ≤ f y) (k : ℕ) :
    m - β (sel k) ≤ ω (‖b - a‖ / 2 ^ (Nat.log 2 (k + 1) / Fintype.card ι)) := by
  set d := Nat.log 2 (k + 1)
  obtain ⟨j, hj, hlen⟩ := exists_lt_two_pow_le_length h.injective_sel d
  have hjk : j ≤ k := by
    have : 2 ^ d ≤ k + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
    omega
  obtain ⟨y, hy, hfy⟩ := hexc (sel j) ⟨x j, h.point_mem j⟩
  have h1 := hω diam_nonneg (div_nonneg (norm_nonneg _) (by positivity))
    (diam_bisectionSet_le hab ((Nat.mul_div_le d (Fintype.card ι)).trans hlen))
  have h2 := h.monotone_bound hmono hjk
  linarith [hm y hy.2]

/-- **Rate `O(k ^ (-α / n))` of the lower bounds** for bounds of order `α`: under the hypotheses
of `ConvexAnalysis.BranchAndBound.IsRun.sub_bound_le` with `ω t = C t ^ α`, `C ≥ 0`, `α > 0`,
the bound of the box selected at step `k` is within `C (2 ‖b - a‖) ^ α (k + 1) ^ (-α / n)` of
every lower bound `m` of `f` on `D`, `n` the dimension. -/
theorem IsRun.sub_bound_le_rpow (h : IsRun D f (bisectionSet a b) β P sel x) (hab : a ≤ b)
    (hmono : ∀ p i, (bisectionSet a b (i :: p) ∩ D).Nonempty → β p ≤ β (i :: p))
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hexc : ∀ p, (bisectionSet a b p ∩ D).Nonempty →
      ∃ y ∈ bisectionSet a b p ∩ D, f y - β p ≤ C * diam (bisectionSet a b p) ^ α)
    {m : ℝ} (hm : ∀ y ∈ D, m ≤ f y) (k : ℕ) :
    m - β (sel k) ≤ C * (2 * ‖b - a‖) ^ α * ((k : ℝ) + 1) ^ (-(α / Fintype.card ι)) := by
  set n := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  set d := Nat.log 2 (k + 1)
  set q := d / n
  set W := ‖b - a‖
  have hW : 0 ≤ W := norm_nonneg _
  refine (h.sub_bound_le hab hmono (monotoneOn_mul_rpow hC hα.le) hexc hm k).trans ?_
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hpow : ((k : ℝ) + 1) ^ ((n : ℝ)⁻¹) ≤ 2 ^ (q + 1) := by
    have h1 : k + 1 < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self one_lt_two (k + 1)
    have h2 : d + 1 ≤ n * (q + 1) := Nat.lt_mul_div_succ d hn
    have h3 : ((k : ℝ) + 1) ≤ ((2 : ℝ) ^ (q + 1)) ^ n := by
      rw [← pow_mul, mul_comm]
      exact_mod_cast h1.le.trans (Nat.pow_le_pow_right two_pos h2)
    calc ((k : ℝ) + 1) ^ ((n : ℝ)⁻¹) ≤ (((2 : ℝ) ^ (q + 1)) ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow hk1.le h3 (by positivity)
      _ = 2 ^ (q + 1) := Real.pow_rpow_inv_natCast (by positivity) hn.ne'
  have hbase : W / 2 ^ q ≤ 2 * W * ((k : ℝ) + 1) ^ (-(n : ℝ)⁻¹) := by
    rw [Real.rpow_neg hk1.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
      (by positivity)]
    calc W * ((k : ℝ) + 1) ^ ((n : ℝ)⁻¹) ≤ W * 2 ^ (q + 1) := by gcongr
      _ = 2 * W * 2 ^ q := by ring
  calc C * (W / 2 ^ q) ^ α ≤ C * (2 * W * ((k : ℝ) + 1) ^ (-(n : ℝ)⁻¹)) ^ α := by
        gcongr
    _ = C * (2 * W) ^ α * ((k : ℝ) + 1) ^ (-(α / n)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk1.le]
      ring_nf

end Rates

/-! ### Branch and bound for Lipschitz functions on a box -/

section Lipschitz

open scoped NNReal

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {K : ℝ≥0}
  {a b : ι → ℝ}

/-- The **Lipschitz lower bound** on the box `Icc B.1 B.2`: `f c - K r` with the center
`c = midpoint ℝ B.1 B.2` and the radius `r = ‖B.2 - B.1‖ / 2` of the box in the sup norm. This is
the bound (IV.14') of [HT, Section IV.4.1][HT], there with the Euclidean diagonal and Lipschitz
constant. -/
noncomputable def lipschitzBoxBound (f : (ι → ℝ) → ℝ) (K : ℝ≥0) (B : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  f (midpoint ℝ B.1 B.2) - K * (‖B.2 - B.1‖ / 2)

/-- The bounds of the **Lipschitz branch and bound method** on the bisection tree of `Icc a b`:
the Lipschitz bound of the box, raised to the bound of the parent, so that the bounds do not
decrease from a box to its halves, as in [HT, Section IV.4.5][HT]. -/
noncomputable def lipschitzBound (f : (ι → ℝ) → ℝ) (K : ℝ≥0) (a b : ι → ℝ) : List Bool → ℝ
  | [] => lipschitzBoxBound f K (a, b)
  | c :: p => max (lipschitzBound f K a b p) (lipschitzBoxBound f K (bisectionTree a b (c :: p)))

omit [Nonempty ι] [DecidableEq ι] in
/-- The Lipschitz bound of a box in `Icc a b` is a lower bound of `f` on the box. -/
theorem lipschitzBoxBound_le (hf : LipschitzOnWith K f (Icc a b)) {B : (ι → ℝ) × (ι → ℝ)}
    (hB : B.1 ≤ B.2) (hBab : Icc B.1 B.2 ⊆ Icc a b) {y : ι → ℝ} (hy : y ∈ Icc B.1 B.2) :
    lipschitzBoxBound f K B ≤ f y := by
  have hc := hf.dist_le_mul _ (hBab (midpoint_mem_Icc hB)) _ (hBab hy)
  rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hc
  have h1 : (K : ℝ) * ‖y - midpoint ℝ B.1 B.2‖ ≤ K * (‖B.2 - B.1‖ / 2) :=
    mul_le_mul_of_nonneg_left (norm_sub_midpoint_le hy) K.2
  have h2 := le_abs_self (f (midpoint ℝ B.1 B.2) - f y)
  rw [lipschitzBoxBound]
  linarith

omit [Nonempty ι] [DecidableEq ι] in
/-- The gap of the Lipschitz bound of a box in `Icc a b` is at most `K` times the width. -/
theorem sub_lipschitzBoxBound_le (hf : LipschitzOnWith K f (Icc a b)) {B : (ι → ℝ) × (ι → ℝ)}
    (hB : B.1 ≤ B.2) (hBab : Icc B.1 B.2 ⊆ Icc a b) {y : ι → ℝ} (hy : y ∈ Icc B.1 B.2) :
    f y - lipschitzBoxBound f K B ≤ K * ‖B.2 - B.1‖ := by
  have hc := hf.dist_le_mul _ (hBab (midpoint_mem_Icc hB)) _ (hBab hy)
  rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hc
  have h1 : (K : ℝ) * ‖y - midpoint ℝ B.1 B.2‖ ≤ K * (‖B.2 - B.1‖ / 2) :=
    mul_le_mul_of_nonneg_left (norm_sub_midpoint_le hy) K.2
  have h2 := neg_abs_le (f (midpoint ℝ B.1 B.2) - f y)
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

/-- The bound of a node is at least the Lipschitz bound of its box. -/
theorem lipschitzBoxBound_le_lipschitzBound (p : List Bool) :
    lipschitzBoxBound f K (bisectionTree a b p) ≤ lipschitzBound f K a b p := by
  cases p with
  | nil => exact le_rfl
  | cons c p => exact le_max_right _ _

/-- The bounds do not decrease from a node to its children. -/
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

/-- At the center of a box, the gap of the Lipschitz bound is at most `K` times half the
diameter. No Lipschitz condition is needed. -/
theorem apply_midpoint_sub_lipschitzBound_le (hab : a ≤ b) (p : List Bool) :
    f (midpoint ℝ (bisectionTree a b p).1 (bisectionTree a b p).2) - lipschitzBound f K a b p ≤
      K * diam (bisectionSet a b p) / 2 := by
  have h := lipschitzBoxBound_le_lipschitzBound (f := f) (K := K) (a := a) (b := b) p
  rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab p)]
  rw [lipschitzBoxBound] at h
  linarith

/-- The Lipschitz bounds are consistent. Compare [HT, Proposition IV.3][HT], which proves the
strong consistency of a vertex bound under exhaustive subdivision. -/
theorem isConsistent_lipschitzBound (hab : a ≤ b) (hf : LipschitzOnWith K f (Icc a b)) :
    IsConsistent (Icc a b) f (bisectionSet a b) (lipschitzBound f K a b) :=
  (isLowerBound_lipschitzBound hab hf).isConsistent (ω := fun t ↦ K * t)
    (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (K : ℝ))
    fun _ _ _ hy ↦ sub_lipschitzBound_le hab hf hy.1

/-- The Lipschitz bounds on the bisection tree are **normal** for the centers of the boxes, as
longest-edge bisection is exhaustive (`ConvexAnalysis.BranchAndBound.IsConsistent.isNormal`). -/
theorem isNormal_lipschitzBound (hab : a ≤ b) (hf : LipschitzOnWith K f (Icc a b)) :
    IsNormal (Icc a b) f (bisectionSet a b) (lipschitzBound f K a b)
      fun p ↦ midpoint ℝ (bisectionTree a b p).1 (bisectionTree a b p).2 :=
  (isConsistent_lipschitzBound hab hf).isNormal (isExhaustive_bisectionSet hab) fun p _ ↦
    ⟨midpoint_mem_Icc (bisectionTree_fst_le_snd hab p),
      bisectionSet_subset hab p (midpoint_mem_Icc (bisectionTree_fst_le_snd hab p))⟩

/-- The node selected at step `k` of the **Lipschitz branch and bound method** on `Icc a b`:
best-first selection on the bisection tree with the bounds
`ConvexAnalysis.BranchAndBound.lipschitzBound`. -/
noncomputable def lipschitzNode (f : (ι → ℝ) → ℝ) (K : ℝ≥0) (a b : ι → ℝ) (k : ℕ) : List Bool :=
  bestFirstNode (lipschitzBound f K a b) k

/-- The point at which the Lipschitz method evaluates `f` at step `k`: the center of the selected
box. -/
noncomputable def lipschitzPoint (f : (ι → ℝ) → ℝ) (K : ℝ≥0) (a b : ι → ℝ) (k : ℕ) : ι → ℝ :=
  midpoint ℝ (bisectionTree a b (lipschitzNode f K a b k)).1
    (bisectionTree a b (lipschitzNode f K a b k)).2

/-- The Lipschitz method is a branch and bound run. -/
theorem isRun_lipschitz (hab : a ≤ b) :
    IsRun (Icc a b) f (bisectionSet a b) (lipschitzBound f K a b)
      (bestFirstPartition (lipschitzBound f K a b)) (lipschitzNode f K a b)
      (lipschitzPoint f K a b) :=
  isRun_bestFirst (pt := fun p ↦ midpoint ℝ (bisectionTree a b p).1 (bisectionTree a b p).2)
    fun p ↦ ⟨midpoint_mem_Icc (bisectionTree_fst_le_snd hab p),
      bisectionSet_subset hab p (midpoint_mem_Icc (bisectionTree_fst_le_snd hab p))⟩

/-- The lower bounds of the Lipschitz method increase. -/
theorem monotone_lipschitzBound_lipschitzNode (hab : a ≤ b) :
    Monotone fun k ↦ lipschitzBound f K a b (lipschitzNode f K a b k) :=
  (isRun_lipschitz hab).monotone_bound fun p c _ ↦ lipschitzBound_le_cons p c

/-- **Convergence of the Lipschitz branch and bound method**: for `f` Lipschitz with constant `K`
on `Icc a b` (in the sup norm), `f` has a minimizer `z` on the box, and the lower bounds
`lipschitzBound f K a b (lipschitzNode f K a b k)` (which increase) and the incumbent values
(which decrease) tend to `f z`. This is [HT, Proposition XI.3][HT] for this method, which
[HT, Remark XI.1 (i)][HT] covers. -/
theorem exists_isMinOn_and_tendsto_lipschitz (hab : a ≤ b) (hf : LipschitzOnWith K f (Icc a b)) :
    ∃ z ∈ Icc a b, IsMinOn f (Icc a b) z ∧
      Tendsto (fun k ↦ lipschitzBound f K a b (lipschitzNode f K a b k)) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f (lipschitzPoint f K a b)) atTop (𝓝 (f z)) :=
  (isRun_lipschitz hab).exists_isMinOn_and_tendsto (isSubdivision_bisectionSet hab)
    (isExhaustive_bisectionSet hab) (isLowerBound_lipschitzBound hab hf)
    (isConsistent_lipschitzBound hab hf) isCompact_Icc hf.continuousOn.lowerSemicontinuousOn

/-- Every cluster point of the points evaluated by the Lipschitz method minimizes `f` on the
box ([HT, Proposition XI.3][HT] with [HT, Remark XI.1 (i)][HT]). -/
theorem isMinOn_of_mapClusterPt_lipschitzPoint (hab : a ≤ b)
    (hf : LipschitzOnWith K f (Icc a b)) {y : ι → ℝ}
    (hy : MapClusterPt y atTop (lipschitzPoint f K a b)) : y ∈ Icc a b ∧ IsMinOn f (Icc a b) y :=
  (isRun_lipschitz hab).isMinOn_of_mapClusterPt (isSubdivision_bisectionSet hab)
    (isExhaustive_bisectionSet hab) (isLowerBound_lipschitzBound hab hf)
    (isConsistent_lipschitzBound hab hf) isClosed_Icc hf.continuousOn.lowerSemicontinuousOn hy

/-- **Iteration bound for the Lipschitz method**: if `K ‖b - a‖ ≤ 2 ^ (m + 1) ε`, then at some
step `k < 2 ^ (n m)`, `n` the dimension, the stopping test `incumbent - bound ≤ ε` holds, and the
incumbent value is then within `ε` of every value of `f` on the box. The gap at the center of a
box is half the gap `K · diam` of `ConvexAnalysis.BranchAndBound.sub_lipschitzBound_le`
(`ConvexAnalysis.BranchAndBound.apply_midpoint_sub_lipschitzBound_le`). -/
theorem exists_lt_two_pow_incumbent_sub_lipschitzBound_le (hab : a ≤ b)
    (hf : LipschitzOnWith K f (Icc a b)) {ε : ℝ} {m : ℕ} (hm : K * ‖b - a‖ ≤ 2 ^ (m + 1) * ε) :
    ∃ k < 2 ^ (Fintype.card ι * m),
      incumbent f (lipschitzPoint f K a b) k - lipschitzBound f K a b (lipschitzNode f K a b k) ≤
        ε ∧ ∀ y ∈ Icc a b, incumbent f (lipschitzPoint f K a b) k ≤ f y + ε :=
  (isRun_lipschitz hab).exists_lt_two_pow_incumbent_sub_bound_le hab subset_rfl
    (isLowerBound_lipschitzBound hab hf) (ω := fun t ↦ K * t / 2)
    (fun _ _ _ _ hst ↦ by dsimp only; gcongr)
    (fun _ ↦ apply_midpoint_sub_lipschitzBound_le hab _) (by
      show (K : ℝ) * (‖b - a‖ / 2 ^ m) / 2 ≤ ε
      rw [mul_div_assoc', div_div, ← pow_succ, div_le_iff₀ (by positivity)]
      linarith)

/-- **Iteration bound for the Lipschitz method**, explicit form: for `ε > 0`, the stopping test
`incumbent - bound ≤ ε` holds at some step `k < max 1 ((K ‖b - a‖ / ε) ^ n)`, `n` the dimension,
and the incumbent value is then within `ε` of every value of `f` on the box; the case `C = K / 2`,
`α = 1` of `ConvexAnalysis.BranchAndBound.IsRun.exists_lt_incumbent_sub_bound_le_rpow`. Horst
and Tuy give no such bound; compare the passive grid (XI.4) of [HT, Section XI.1][HT] in
dimension one. -/
theorem exists_lt_incumbent_sub_lipschitzBound_le (hab : a ≤ b)
    (hf : LipschitzOnWith K f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (k : ℝ) < max 1 ((K * ‖b - a‖ / ε) ^ Fintype.card ι) ∧
      incumbent f (lipschitzPoint f K a b) k - lipschitzBound f K a b (lipschitzNode f K a b k) ≤
        ε ∧ ∀ y ∈ Icc a b, incumbent f (lipschitzPoint f K a b) k ≤ f y + ε := by
  obtain ⟨k, hk, hgap⟩ := (isRun_lipschitz hab).exists_lt_incumbent_sub_bound_le_rpow hab
    subset_rfl (isLowerBound_lipschitzBound hab hf) (C := K / 2) (α := 1) (by positivity)
    one_pos (fun k ↦ by
      have h := apply_midpoint_sub_lipschitzBound_le (f := f) (K := K) hab (lipschitzNode f K a b k)
      rw [Real.rpow_one]
      exact h.trans_eq (by ring)) hε
  refine ⟨k, hk.trans_eq ?_, hgap⟩
  rw [Real.rpow_one, div_one, Real.rpow_natCast, ← mul_pow]
  congr 2
  field_simp

end Lipschitz

end BranchAndBound

end ConvexAnalysis
