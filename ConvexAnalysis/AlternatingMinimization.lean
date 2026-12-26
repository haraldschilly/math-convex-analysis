/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.SeparableSum
public import ConvexAnalysis.NonEuclideanGradient
public import ConvexAnalysis.Cocoercive
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Alternating minimization

Alternating minimization (block coordinate minimization in cyclic order, the nonlinear Gauss–Seidel
method) minimizes a function `F (x₁, …, x_p)` over one block after the other, each time with the
newest values of the other blocks. This file treats the method for functions with values in `EReal`
[Beck, Chapter 14][Beck]: limit points are coordinate-wise minima, stationary points in the
composite model `f + ∑ j, g j`, and minimizers for convex `f`; and the values have the rate
`O(1 / k)` for convex `f` with a Lipschitz gradient.

The basic convergence theorem, [Beck, Theorem 14.3][Beck], is false as stated. It holds if the
domain of `F` is a product, and more generally under the condition
`ConvexAnalysis.HasBlockDecreaseAt`. Counterexamples, one of them convex, are in
`ConvexAnalysis.AlternatingMinimizationExamples`.

## Main definitions

* `ConvexAnalysis.altMinIter a b i`: the first `i` blocks of `b` and the other blocks of `a`; for
  consecutive iterates `a`, `b` the point reached after `i` updates.
* `ConvexAnalysis.IsAltMinRun F x`: `x : ℕ → ∀ j, E j` is a run of alternating minimization.
* `ConvexAnalysis.IsAltMinPairRun F u v`: a run for two blocks and a function of a pair.
* `ConvexAnalysis.IsBlockMin F i x`, `ConvexAnalysis.IsCoordMin F x`: minimality in one block, and
  coordinate-wise minima.
* `ConvexAnalysis.HasBlockDecreaseAt F i x`: if a change of the block `i` decreases `F` at `x`, then
  such changes decrease `F` near `x` by at least a fixed amount.

## Main statements

* `ConvexAnalysis.exists_isAltMinRun`, `ConvexAnalysis.exists_isMinOn_update`: runs exist.
* `ConvexAnalysis.isAltMinRun_coe_add_sum_convexIndicator`,
  `ConvexAnalysis.isAltMinPairRun_coe_add_convexIndicator`: runs for a real function over a product
  of sets are runs in the sense of this file; `ConvexAnalysis.IsAltMinRun.shift`,
  `ConvexAnalysis.IsAltMinPairRun.shift`: runs without their first steps.
* `ConvexAnalysis.IsAltMinRun.isCoordMin_of_mapClusterPt`: **cluster points of bounded runs are
  coordinate-wise minima** under `ConvexAnalysis.HasBlockDecreaseAt`, if at the cluster point the
  minimizers in all blocks other than two consecutive ones are unique;
  `ConvexAnalysis.IsAltMinRun.isCoordMin_of_mapClusterPt_of_eq_pi`: the case of a function that is
  continuous on its domain, a product.
* `ConvexAnalysis.hasBlockDecreaseAt_of_continuousWithinAt`,
  `ConvexAnalysis.hasBlockDecreaseAt_coe_add_sum`: two cases in which the condition holds.
* `ConvexAnalysis.IsCoordMin.hasSubgradientAt`: in the composite model coordinate-wise minima are
  stationary; `ConvexAnalysis.IsCoordMin.isMinOn`: for convex `f` they are minimizers.
* `ConvexAnalysis.IsAltMinRun.hasSubgradientAt_of_mapClusterPt`: **cluster points are stationary**
  in the composite model; `ConvexAnalysis.IsAltMinRun.isMinOn_of_mapClusterPt`: **they are
  minimizers** for convex `f`, without uniqueness.
* `ConvexAnalysis.IsAltMinRun.apply_succ_le_add`: the **rate for `p` blocks**,
  `F (x (k + 1)) ≤ F z + 2 L p (p - 1) R² / (k + 2)`; `ConvexAnalysis.IsAltMinRun.apply_le_add_max`:
  a version with the distance to the set of minimizers.
* `ConvexAnalysis.IsAltMinPairRun.apply_succ_le_add`: the **rate for two blocks**,
  `F (u (k + 1), v (k + 1)) ≤ m + 2 min (L₁ R₁²) (L₂ R₂²) / (k + 4)`, which only depends on the
  better of the two blocks; `ConvexAnalysis.altMin_half_norm_sq_le`: least squares with two blocks
  over convex sets.

## Implementation notes

**The gap in the convergence theorem.** The proof passes to the limit in
`F (x (k + 1) 0, x k 1, …) ≤ F (y, x k 1, …)` for a fixed `y`. If the domain is not a product, the
right side can be `⊤` for all `k` and finite at the limit, and then nothing follows for the limit.
Continuity of `F` on its domain does not help. `ConvexAnalysis.HasBlockDecreaseAt` is what the proof
needs, in the spirit of the closed maps of Zangwill's convergence theory; for `F` continuous on its
domain it suffices that the slices of the domain depend lower semicontinuously on the other blocks.
The results on the composite model [Beck, Section 14.3][Beck] are not affected, since the domain of
`f + ∑ j, g j` is a product.

**Continuity on the sublevel set.** The theorems use the continuity of `F` only at the points `w`
with `F w ≤ F (x 0)`, but as continuity within the whole domain. Continuity of the restriction of
`F` to this sublevel set is weaker and does not suffice, not even for a real-valued `F` on the
whole space (`ConvexAnalysis.exists_altMin_coe_tendsto_not_isCoordMin`). `FINDINGS.md` compares this
with the assumptions in the literature.

**Uniqueness.** The proof follows the chain of the blocks forward from the limit of the iterates
and backward to it, so two consecutive blocks are exempt from the uniqueness condition. In
particular two blocks need none. This is known: [Tseng, Theorem 4.1 (c)][Tseng2001] exempts the two
blocks that are updated next after the position in the cycle at which the limit is taken, without a
convexity assumption, and so do the lecture notes [Yu, Section 9][Yu2021], which also assume a
product domain. For three blocks uniqueness cannot be dropped entirely, and the two exempt blocks
must be consecutive in the order `0, …, p - 1`: in Powell's example
(`ConvexAnalysis.tendsto_powellSeq`) only the first and the last block have several minimizers at
the limit points.

**Rates.** The constants are better than those of [Beck], and there is no term
`(1 / 2)^((k - 1) / 2)` for a comparison point that does not depend on `k`. For `p` blocks the sum
of the squared changes of the gradient within a cycle is compared with the decrease of `F`. For two
blocks an exact step is compared with a step towards the comparison point, so gradient mappings and
inner products are not needed. The recursion lemmas are in `ConvexAnalysis.NonEuclideanGradient`.

**Types.** The general theory uses `∀ j : Fin p, E j` with `Function.update`. The rate for `p`
blocks needs the Euclidean norm of the product and takes `f` on `PiLp 2 E`. Two blocks are a pair,
with an arbitrary norm on each of the two spaces.

**Mathlib and other libraries.** Mathlib has no alternating minimization or block coordinate
descent, and we found no open pull request on it (2026-12-26). optlib has the *proximal linearized*
method for two blocks (`ConvexAnalysis.PALM` here), not exact minimization. ReasBook has
[Beck, Chapter 14][Beck] in finite dimension with Beck's constants. Its version of
[Beck, Theorem 14.3][Beck] requires uniqueness in every block and has an additional hypothesis at
every point of the domain: a strictly better value in one block can be approximated from all nearby
base points, also from those outside the domain. For continuous `F` this is stronger than
`ConvexAnalysis.HasBlockDecreaseAt`, and it excludes, for example, `a + b` on the box `[0, 1]²`. No
code was adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapter 14.
* [A. Beck, *On the convergence of alternating minimization for convex programming with applications
  to iteratively reweighted least squares and decomposition schemes*][Beck2015], the source of the
  rate for two blocks.
* [M. Hong, X. Wang, M. Razaviyayn, Z.-Q. Luo, *Iteration complexity analysis of block coordinate
  descent methods*][HongWangRazaviyaynLuo2017], to which [Beck] attributes the proof of the rate for
  `p` blocks.
* [P. Tseng, *Convergence of a block coordinate descent method for nondifferentiable
  minimization*][Tseng2001].
* [Y. Yu, *Alternating Minimization*][Yu2021], lecture notes.

## Tags

alternating minimization, block coordinate descent, nonlinear Gauss–Seidel method, coordinate-wise
minimum, convergence rate
-/

@[expose] public section

open Set Filter Topology WithLp
open scoped InnerProductSpace

namespace ConvexAnalysis

section General

variable {p : ℕ} {E : Fin p → Type*} {F : (∀ j, E j) → EReal} {x : ℕ → ∀ j, E j}

/-! ### Runs and coordinate-wise minima -/

/-- The point whose first `i` blocks are those of `b` and whose other blocks are those of `a`. For
the iterates `a = x k` and `b = x (k + 1)` of alternating minimization it is the point `x^{k, i}`
that the method has reached after the updates of the first `i` blocks. -/
def altMinIter (a b : ∀ j, E j) (i : ℕ) : ∀ j, E j := fun j ↦ if (j : ℕ) < i then b j else a j

/-- `x` is a run of **alternating minimization** (block coordinate minimization with cyclic order,
the nonlinear Gauss–Seidel method) for `F` on a product of `p` blocks: in the step from `x k` to
`x (k + 1)`, the block `x (k + 1) i` minimizes `F` over the block `i`, where the blocks `j < i` have
their new values `x (k + 1) j` and the blocks `j > i` their old values `x k j`. The start `x 0` is
arbitrary; most results assume that `F (x 0)` is finite. -/
def IsAltMinRun (F : (∀ j, E j) → EReal) (x : ℕ → ∀ j, E j) : Prop :=
  ∀ k (i : Fin p), IsMinOn
    (fun y ↦ F (Function.update (altMinIter (x k) (x (k + 1)) i) i y)) univ (x (k + 1) i)

/-- The block `i` of `x` cannot be changed so that `F` becomes smaller. -/
def IsBlockMin (F : (∀ j, E j) → EReal) (i : Fin p) (x : ∀ j, E j) : Prop :=
  ∀ y, F x ≤ F (Function.update x i y)

/-- `x` is a **coordinate-wise minimum** of `F` [Beck, Definition 14.2][Beck]: `F x` is finite or
`⊥`, and changing a single block does not decrease `F`. -/
def IsCoordMin (F : (∀ j, E j) → EReal) (x : ∀ j, E j) : Prop :=
  x ∈ effectiveDomain F ∧ ∀ i, IsBlockMin F i x

/-- Before the first update the point is the old iterate. -/
@[simp]
theorem altMinIter_zero (a b : ∀ j, E j) : altMinIter a b 0 = a := by
  funext j
  simp [altMinIter]

/-- After the last update the point is the new iterate. -/
theorem altMinIter_of_le {i : ℕ} (hi : p ≤ i) (a b : ∀ j, E j) : altMinIter a b i = b := by
  funext j
  simp [altMinIter, j.2.trans_le hi]

/-- At a fixed point of the method all intermediate points agree. -/
@[simp]
theorem altMinIter_self (a : ∀ j, E j) (i : ℕ) : altMinIter a a i = a := by
  funext j
  simp [altMinIter]

/-- One update of a block. -/
theorem altMinIter_succ (a b : ∀ j, E j) (i : Fin p) :
    altMinIter a b (i + 1) = Function.update (altMinIter a b i) i (b i) := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [altMinIter]
  · have : (j : ℕ) ≠ i := fun h ↦ hj (Fin.ext h)
    rw [Function.update_of_ne hj]
    simp only [altMinIter]
    congr 1
    simp only [eq_iff_iff]
    omega

/-- The block `i` of the point reached before its update is the old one. -/
theorem altMinIter_apply_self (a b : ∀ j, E j) (i : Fin p) : altMinIter a b i i = a i := by
  simp [altMinIter]

/-- Going back by one update. -/
theorem update_altMinIter_succ (a b : ∀ j, E j) (i : Fin p) :
    Function.update (altMinIter a b (i + 1)) i (a i) = altMinIter a b i := by
  rw [altMinIter_succ, Function.update_idem, ← altMinIter_apply_self a b i,
    Function.update_eq_self]

/-- A run in terms of the points reached after each update: each of them is minimal with respect to
the block that was updated last. -/
theorem isAltMinRun_iff :
    IsAltMinRun F x ↔ ∀ k (i : Fin p), IsBlockMin F i (altMinIter (x k) (x (k + 1)) (i + 1)) := by
  simp only [IsAltMinRun, IsBlockMin, isMinOn_univ_iff, altMinIter_succ, Function.update_idem]

/-- An update does not increase `F`. -/
theorem IsAltMinRun.apply_altMinIter_succ_le (h : IsAltMinRun F x) (k i : ℕ) :
    F (altMinIter (x k) (x (k + 1)) (i + 1)) ≤ F (altMinIter (x k) (x (k + 1)) i) := by
  rcases lt_or_ge i p with hi | hi
  · have := isAltMinRun_iff.1 h k ⟨i, hi⟩ (x k ⟨i, hi⟩)
    rwa [update_altMinIter_succ] at this
  · rw [altMinIter_of_le hi, altMinIter_of_le (hi.trans i.le_succ)]

/-- Within one cycle the values of `F` do not increase. -/
theorem IsAltMinRun.antitone_apply_altMinIter (h : IsAltMinRun F x) (k : ℕ) :
    Antitone fun i ↦ F (altMinIter (x k) (x (k + 1)) i) :=
  antitone_nat_of_succ_le (h.apply_altMinIter_succ_le k)

/-- Within a cycle the values are at most that of the old iterate. -/
theorem IsAltMinRun.apply_altMinIter_le (h : IsAltMinRun F x) (k i : ℕ) :
    F (altMinIter (x k) (x (k + 1)) i) ≤ F (x k) := by
  simpa using h.antitone_apply_altMinIter k (Nat.zero_le i)

/-- Within a cycle the values are at least that of the new iterate. -/
theorem IsAltMinRun.apply_succ_le_altMinIter (h : IsAltMinRun F x) (k i : ℕ) :
    F (x (k + 1)) ≤ F (altMinIter (x k) (x (k + 1)) i) := by
  have := h.antitone_apply_altMinIter k (le_max_left i p)
  simpa only [altMinIter_of_le (le_max_right i p)] using this

/-- The values `F (x k)` of a run do not increase. In particular the run stays in the sublevel set
of `x 0`, so bounds on this set apply to the run. -/
theorem IsAltMinRun.antitone (h : IsAltMinRun F x) : Antitone fun k ↦ F (x k) :=
  antitone_nat_of_succ_le fun k ↦ (h.apply_succ_le_altMinIter k 0).trans (h.apply_altMinIter_le k 0)

/-- A run from a point with a finite value stays in the domain of `F`. -/
theorem IsAltMinRun.mem_effectiveDomain (h : IsAltMinRun F x) (h0 : x 0 ∈ effectiveDomain F)
    (k : ℕ) : x k ∈ effectiveDomain F := (h.antitone (Nat.zero_le k)).trans_lt h0

/-- A run is bounded if the sublevel set of its first point is. -/
theorem IsAltMinRun.isBounded_range [∀ j, PseudoMetricSpace (E j)] (h : IsAltMinRun F x)
    (hb : Bornology.IsBounded {y | F y ≤ F (x 0)}) : Bornology.IsBounded (range x) :=
  hb.subset (range_subset_iff.2 fun k ↦ h.antitone (Nat.zero_le k))

/-- A run without its first `n` steps is a run. -/
theorem IsAltMinRun.shift (h : IsAltMinRun F x) (n : ℕ) : IsAltMinRun F fun k ↦ x (k + n) := by
  intro k
  simpa only [Nat.add_right_comm] using h (k + n)

/-- **Constrained problems**: a run for `f + ∑ j, ι_(C j)` is a sequence in `∏ j, C j` for which
each new block minimizes the real function `f` over the set `C i`. -/
theorem isAltMinRun_coe_add_sum_convexIndicator {f : (∀ j, E j) → ℝ} {C : ∀ j, Set (E j)}
    (hx : ∀ k j, x k j ∈ C j)
    (hmin : ∀ k (i : Fin p), ∀ y ∈ C i,
      f (Function.update (altMinIter (x k) (x (k + 1)) i) i (x (k + 1) i)) ≤
        f (Function.update (altMinIter (x k) (x (k + 1)) i) i y)) :
    IsAltMinRun (fun y ↦ (f y : EReal) + ∑ j, convexIndicator (C j) (y j)) x := by
  intro k i
  rw [isMinOn_univ_iff]
  intro y
  have h0 : ∑ j, convexIndicator (C j)
      (Function.update (altMinIter (x k) (x (k + 1)) i) i (x (k + 1) i) j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ convexIndicator_of_mem ?_
    rw [← altMinIter_succ]
    simp only [altMinIter]
    split_ifs
    exacts [hx _ j, hx _ j]
  simp only
  rw [h0, add_zero]
  by_cases hy : y ∈ C i
  · exact (EReal.coe_le_coe_iff.2 (hmin k i y hy)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ convexIndicator_nonneg _ _))
  · have h1 : ∑ j, convexIndicator (C j)
        (Function.update (altMinIter (x k) (x (k + 1)) i) i y j) = ⊤ := by
      refine top_le_iff.1 (le_trans ?_ (Finset.single_le_sum
        (fun j _ ↦ convexIndicator_nonneg (C j) _) (Finset.mem_univ i)))
      rw [Function.update_self, convexIndicator_of_notMem hy]
    rw [h1, EReal.coe_add_top]
    exact le_top

/-- **Runs exist** from every point with a finite value if each block problem has a solution;
`ConvexAnalysis.exists_isMinOn_update` gives such solutions. -/
theorem exists_isAltMinRun
    (hF : ∀ z ∈ effectiveDomain F, ∀ i, ∃ y, IsMinOn (fun y ↦ F (Function.update z i y)) univ y)
    {x₀ : ∀ j, E j} (h0 : x₀ ∈ effectiveDomain F) : ∃ x, x 0 = x₀ ∧ IsAltMinRun F x := by
  have step : ∀ a ∈ effectiveDomain F, ∃ b ∈ effectiveDomain F,
      ∀ i : Fin p, IsBlockMin F i (altMinIter a b (i + 1)) := by
    intro a ha
    have : ∀ n ≤ p, ∃ b : ∀ j, E j, altMinIter a b n ∈ effectiveDomain F ∧
        ∀ i : Fin p, (i : ℕ) < n → IsBlockMin F i (altMinIter a b (i + 1)) := by
      intro n
      induction n with
      | zero => exact fun _ ↦ ⟨a, by simpa using ha, by simp⟩
      | succ n ih =>
        intro hn
        obtain ⟨b, hb, hmin⟩ := ih (by omega)
        obtain ⟨y, hy⟩ := hF _ hb ⟨n, hn⟩
        rw [isMinOn_univ_iff] at hy
        have hsame : ∀ m ≤ n, altMinIter a (Function.update b ⟨n, hn⟩ y) m = altMinIter a b m := by
          intro m hm
          funext j
          simp only [altMinIter]
          split_ifs with hj
          · rw [Function.update_of_ne (fun h ↦ by rw [h] at hj; simp only at hj; omega)]
          · rfl
        have hlast : altMinIter a (Function.update b ⟨n, hn⟩ y) (n + 1)
            = Function.update (altMinIter a b n) ⟨n, hn⟩ y := by
          have := altMinIter_succ a (Function.update b ⟨n, hn⟩ y) ⟨n, hn⟩
          simpa [hsame n le_rfl] using this
        refine ⟨Function.update b ⟨n, hn⟩ y, ?_, fun i hi ↦ ?_⟩
        · rw [hlast]
          refine (hy (altMinIter a b n ⟨n, hn⟩)).trans_lt ?_
          rwa [Function.update_eq_self]
        · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | h
          · rw [hsame _ h]
            exact hmin i h
          · obtain rfl : i = ⟨n, hn⟩ := Fin.ext h
            intro z
            simp only [hlast, Function.update_idem]
            exact hy z
    obtain ⟨b, hb, hmin⟩ := this p le_rfl
    rw [altMinIter_of_le le_rfl] at hb
    exact ⟨b, hb, fun i ↦ hmin i i.2⟩
  choose! s hs hs' using step
  refine ⟨fun k ↦ s^[k] x₀, rfl, isAltMinRun_iff.2 fun k i ↦ ?_⟩
  have hk : s^[k] x₀ ∈ effectiveDomain F := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hs _ ih
  simp only [Function.iterate_succ_apply']
  exact hs' _ hk i

/-- **The block problems have solutions** [Beck, Lemma 14.1][Beck]: if `F` is lower semicontinuous
and the sublevel set of `x` is compact, then `F` has a minimizer over the block `i` with the other
blocks fixed at `x`. In [Beck] all sublevel sets are bounded and the blocks are Euclidean spaces, so
closed bounded sets are compact. -/
theorem exists_isMinOn_update [∀ j, TopologicalSpace (E j)] (hF : LowerSemicontinuous F)
    {x : ∀ j, E j} (hc : IsCompact {z | F z ≤ F x}) (i : Fin p) :
    ∃ y, IsMinOn (fun y ↦ F (Function.update x i y)) univ y := by
  have hu : Continuous fun y : E i ↦ Function.update x i y :=
    continuous_const.update i continuous_id
  have hφ : LowerSemicontinuous fun y ↦ F (Function.update x i y) := hF.comp hu
  have hS : IsCompact {y | F (Function.update x i y) ≤ F x} := by
    refine (hc.image (continuous_apply i)).of_isClosed_subset (hφ.isClosed_preimage (F x))
      fun y hy ↦ ⟨Function.update x i y, hy, by simp⟩
  obtain ⟨y, hy, hmin⟩ := (hφ.lowerSemicontinuousOn _).exists_isMinOn ⟨x i, by simp⟩ hS
  refine ⟨y, isMinOn_univ_iff.2 fun z ↦ ?_⟩
  rcases le_total (F (Function.update x i z)) (F x) with h | h
  · exact hmin h
  · exact le_trans hy h

/-! ### Limits of runs -/

/-- **Uniform decrease in one block near `x`**: if the block `i` of `x` can be changed so that `F`
becomes smaller, then at all points of the domain near `x` a change of the block `i` decreases `F`
by at least some fixed `δ > 0`. This is the condition under which limit points of alternating
minimization are minimal in the block `i`. It holds if `F` is continuous on its domain and the
domain is a product (`ConvexAnalysis.hasBlockDecreaseAt_of_eq_pi`) and for `f + ∑ g j` with
continuous `f` (`ConvexAnalysis.hasBlockDecreaseAt_coe_add_sum`). -/
def HasBlockDecreaseAt [∀ j, TopologicalSpace (E j)] (F : (∀ j, E j) → EReal) (i : Fin p)
    (x : ∀ j, E j) : Prop :=
  ∀ y, F (Function.update x i y) < F x → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ x' in 𝓝[effectiveDomain F] x, ∃ y', F (Function.update x' i y') + δ ≤ F x'

/-- If points `u n` of the domain tend to `x` and the values after the best change of the block `i`
tend to the same real number as the values `F (u n)`, then `x` is minimal in the block `i`. -/
theorem HasBlockDecreaseAt.isBlockMin_of_tendsto [∀ j, TopologicalSpace (E j)] {i : Fin p}
    {x : ∀ j, E j} (h : HasBlockDecreaseAt F i x) {κ : Type*} {l : Filter κ} [l.NeBot]
    {u v : κ → ∀ j, E j} (hu : Tendsto u l (𝓝 x)) (hdom : ∀ n, u n ∈ effectiveDomain F)
    (hv : ∀ n y, F (v n) ≤ F (Function.update (u n) i y)) {r : ℝ}
    (h1 : Tendsto (fun n ↦ F (u n)) l (𝓝 r)) (h2 : Tendsto (fun n ↦ F (v n)) l (𝓝 r)) :
    IsBlockMin F i x := by
  intro y
  by_contra! hy
  obtain ⟨δ, hδ, hev⟩ := h y hy
  have h3 : ∀ᶠ n in l, F (v n) + (δ : EReal) ≤ F (u n) := by
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hu, .of_forall hdom⟩).eventually hev] with n hn
    obtain ⟨y', hy'⟩ := hn
    exact (add_le_add_left (hv n y') _).trans hy'
  have h4 := le_of_tendsto_of_tendsto (tendsto_add_coe h2 (tendsto_const_nhds (x := δ))) h1 h3
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h4
  linarith

/-- The points within a cycle depend continuously on the two iterates. -/
theorem tendsto_altMinIter [∀ j, TopologicalSpace (E j)] {κ : Type*} {l : Filter κ}
    {u v : κ → ∀ j, E j} {a b : ∀ j, E j} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (i : ℕ) : Tendsto (fun n ↦ altMinIter (u n) (v n) i) l (𝓝 (altMinIter a b i)) := by
  rw [tendsto_pi_nhds] at hu hv ⊢
  intro j
  simp only [altMinIter]
  split_ifs
  exacts [hv j, hu j]

/-- Limits of a run along a subsequence: if `x (ψ n) → a` and `x (ψ n + 1) → b`, then for every
block `i` both the limit of the points before the update of the block `i` and the limit after it are
minimal in this block. This is the common core of the convergence theorems; it needs neither
uniqueness nor convexity. -/
theorem IsAltMinRun.isBlockMin_of_tendsto [∀ j, TopologicalSpace (E j)] (h : IsAltMinRun F x)
    (hF : LowerSemicontinuous F) (hbot : ∀ z, F z ≠ ⊥) (h0 : x 0 ∈ effectiveDomain F)
    (hdec : ∀ i w, F w ≤ F (x 0) → HasBlockDecreaseAt F i w) {κ : Type*} {l : Filter κ}
    [l.NeBot] {ψ : κ → ℕ} (hψ : Tendsto ψ l atTop) {a b : ∀ j, E j}
    (ha : Tendsto (fun n ↦ x (ψ n)) l (𝓝 a)) (hb : Tendsto (fun n ↦ x (ψ n + 1)) l (𝓝 b)) :
    (∀ i, altMinIter a b i ∈ effectiveDomain F) ∧ ∀ i : Fin p,
      IsBlockMin F i (altMinIter a b i) ∧ IsBlockMin F i (altMinIter a b (i + 1)) := by
  set r := ⨅ k, F (x k)
  have hr : Tendsto (fun k ↦ F (x k)) atTop (𝓝 r) := tendsto_atTop_iInf h.antitone
  have hw : ∀ i, Tendsto (fun n ↦ altMinIter (x (ψ n)) (x (ψ n + 1)) i) l (𝓝 (altMinIter a b i)) :=
    fun i ↦ tendsto_altMinIter ha hb i
  have hv : ∀ i, Tendsto (fun n ↦ F (altMinIter (x (ψ n)) (x (ψ n + 1)) i)) l (𝓝 r) := fun i ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hr.comp ((tendsto_add_atTop_nat 1).comp hψ)) (hr.comp hψ)
      (fun n ↦ h.apply_succ_le_altMinIter _ i) (fun n ↦ h.apply_altMinIter_le _ i)
  have hle : ∀ i, F (altMinIter a b i) ≤ r := fun i ↦ by
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨c', h1, h2⟩ := exists_between hc
    exact h1.trans_le
      (ge_of_tendsto (hv i) (((hw i).eventually (hF _ c' h2)).mono fun _ ↦ le_of_lt))
  have hrtop : r < ⊤ := (iInf_le _ 0).trans_lt h0
  have hrbot : r ≠ ⊥ := fun hb ↦ hbot _ (le_bot_iff.1 (hb ▸ hle 0))
  have hr' : ((r.toReal : ℝ) : EReal) = r := EReal.coe_toReal hrtop.ne hrbot
  have hdom : ∀ i, altMinIter a b i ∈ effectiveDomain F := fun i ↦ (hle i).trans_lt hrtop
  have hsub : ∀ i, F (altMinIter a b i) ≤ F (x 0) := fun i ↦ (hle i).trans (iInf_le _ 0)
  have hdom' : ∀ i n, altMinIter (x (ψ n)) (x (ψ n + 1)) i ∈ effectiveDomain F := fun i n ↦
    (h.apply_altMinIter_le _ i).trans_lt (h.mem_effectiveDomain h0 _)
  refine ⟨hdom, fun i ↦ ⟨?_, ?_⟩⟩
  · refine (hdec i _ (hsub i)).isBlockMin_of_tendsto (hw i) (hdom' i) (fun n y ↦ ?_)
      (by rw [hr']; exact hv i) (by rw [hr']; exact hv (i + 1))
    have := isAltMinRun_iff.1 h (ψ n) i y
    simpa only [altMinIter_succ, Function.update_idem] using this
  · exact (hdec i _ (hsub _)).isBlockMin_of_tendsto (hw _) (hdom' _)
      (fun n y ↦ isAltMinRun_iff.1 h (ψ n) i y)
      (by rw [hr']; exact hv _) (by rw [hr']; exact hv _)

/-- **Limit points of alternating minimization are coordinate-wise minima**, corrected form of
[Beck, Theorem 14.3][Beck]. Let `F` be lower semicontinuous and never `⊥`, with uniform decrease in
each block (`ConvexAnalysis.HasBlockDecreaseAt`) at the points `w` with `F w ≤ F (x 0)`, let the
blocks be proper metric spaces, and let `x` be a bounded run from a point with a finite value. A
cluster point `z` of `x` is a coordinate-wise minimum if at `z` the minimizers in the blocks other
than two consecutive ones, `m` and `m + 1`, are unique. For `p ≤ 2` blocks no uniqueness is needed
(`m = 0`).

[Beck] assumes uniqueness in every block at every point of the domain and, in place of the uniform
decrease, that `F` is continuous on its domain. This does not suffice
(`ConvexAnalysis.exists_altMin_tendsto_not_isCoordMin`), but it does if the domain is a product
(`ConvexAnalysis.IsAltMinRun.isCoordMin_of_mapClusterPt_of_eq_pi`). -/
theorem IsAltMinRun.isCoordMin_of_mapClusterPt [∀ j, MetricSpace (E j)] [∀ j, ProperSpace (E j)]
    (h : IsAltMinRun F x) (hF : LowerSemicontinuous F) (hbot : ∀ z, F z ≠ ⊥)
    (h0 : x 0 ∈ effectiveDomain F) (hb : Bornology.IsBounded (range x))
    (hdec : ∀ i w, F w ≤ F (x 0) → HasBlockDecreaseAt F i w) (m : ℕ)
    {z : ∀ j, E j} (hz : MapClusterPt z atTop x)
    (huniq : ∀ i : Fin p, (i : ℕ) ≠ m → (i : ℕ) ≠ m + 1 → IsBlockMin F i z →
      ∀ y, F (Function.update z i y) ≤ F z → y = z i) : IsCoordMin F z := by
  obtain ⟨φ, hφ, hlim⟩ := hz.tendsto_subseq
  -- the next iterates converge along a subsequence
  obtain ⟨b, -, φ₁, hφ₁, hb1⟩ := tendsto_subseq_of_bounded hb
    (fun n ↦ mem_range_self (φ n + 1) : ∀ n, x (φ n + 1) ∈ range x)
  have A := h.isBlockMin_of_tendsto hF hbot h0 hdec
    (hφ.tendsto_atTop.comp hφ₁.tendsto_atTop) (hlim.comp hφ₁.tendsto_atTop) hb1
  -- the previous iterates converge along a subsequence
  obtain ⟨a, -, φ₂, hφ₂, ha2⟩ := tendsto_subseq_of_bounded hb
    (fun n ↦ mem_range_self (φ (n + 1) - 1) : ∀ n, x (φ (n + 1) - 1) ∈ range x)
  have hshift : ∀ n, φ (n + 1) - 1 + 1 = φ (n + 1) := fun n ↦
    Nat.sub_add_cancel ((Nat.succ_pos n).trans_le (hφ.id_le (n + 1)))
  have hsub : Tendsto (fun n ↦ φ (n + 1) - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  have B := h.isBlockMin_of_tendsto hF hbot h0 hdec (a := a) (b := z)
    (hsub.comp hφ₂.tendsto_atTop) ha2 (by
      simp only [Function.comp_apply, hshift]
      exact (hlim.comp (tendsto_add_atTop_nat 1)).comp hφ₂.tendsto_atTop)
  have hzdom : z ∈ effectiveDomain F := by simpa using A.1 0
  -- forward: blocks `i ≤ m`
  have hfwd : ∀ i ≤ m, i ≤ p → altMinIter z b i = z := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro him hip
      have h1 := ih (by omega) (by omega)
      have h2 := A.2 ⟨i, hip⟩
      have h3 := altMinIter_succ z b ⟨i, hip⟩
      simp only at h2 h3
      rw [h1] at h2 h3
      rw [h3] at h2 ⊢
      have h4 := h2.2 (z ⟨i, hip⟩)
      rw [Function.update_idem, Function.update_eq_self] at h4
      rw [huniq ⟨i, hip⟩ (by simp only; omega) (by simp only; omega) h2.1 _ h4,
        Function.update_eq_self]
  -- backward: blocks `i ≥ m + 1`
  have hbwd : ∀ n i, i + n = p → m + 2 ≤ i → altMinIter a z i = z := by
    intro n
    induction n with
    | zero => exact fun i hi _ ↦ altMinIter_of_le (by omega) a z
    | succ n ih =>
      intro i hi him
      have hip : i < p := by omega
      have h1 := ih (i + 1) (by omega) (by omega)
      have h2 := B.2 ⟨i, hip⟩
      have h3 := update_altMinIter_succ a z ⟨i, hip⟩
      simp only at h2 h3
      rw [h1] at h2 h3
      rw [← h3] at h2 ⊢
      have h4 := h2.1 (z ⟨i, hip⟩)
      rw [Function.update_idem, Function.update_eq_self] at h4
      rw [huniq ⟨i, hip⟩ (by simp only; omega) (by simp only; omega) h2.2 _ h4,
        Function.update_eq_self]
  refine ⟨hzdom, fun i ↦ ?_⟩
  rcases le_or_gt (i : ℕ) m with him | him
  · have := (A.2 i).1
    rwa [hfwd i him i.2.le] at this
  · have := (B.2 i).2
    rcases (Nat.succ_le_iff.2 i.2).eq_or_lt with hp | hp
    · rwa [altMinIter_of_le hp.ge] at this
    · rwa [hbwd (p - (i + 1)) (i + 1) (by omega) (by omega)] at this

/-! ### Conditions for the uniform decrease -/

/-- **Uniform decrease from continuity on the domain**: it suffices that `F` is continuous within
its domain at the points `w` with `F w ≤ F x`, and that the slices of the domain depend lower
semicontinuously on the other blocks: if `F (update x i y)` is finite, then for `x'` in the domain
near `x` there is a `y'` near `y` with `F (update x' i y')` finite. -/
theorem hasBlockDecreaseAt_of_continuousWithinAt [∀ j, TopologicalSpace (E j)] {i : Fin p}
    {x : ∀ j, E j} (hF : ∀ w, F w ≤ F x → ContinuousWithinAt F (effectiveDomain F) w)
    (hx : x ∈ effectiveDomain F)
    (hs : ∀ y, Function.update x i y ∈ effectiveDomain F → ∀ V ∈ 𝓝 y,
      ∀ᶠ x' in 𝓝[effectiveDomain F] x, ∃ y' ∈ V, Function.update x' i y' ∈ effectiveDomain F) :
    HasBlockDecreaseAt F i x := by
  intro y hy
  obtain ⟨a, ha, hax⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  obtain ⟨b, hab, hbx⟩ := EReal.lt_iff_exists_real_btwn.1 hax
  rw [EReal.coe_lt_coe_iff] at hab
  have hydom : Function.update x i y ∈ effectiveDomain F := hy.trans hx
  have h1 : ∀ᶠ x' in 𝓝[effectiveDomain F] x, (b : EReal) < F x' :=
    (hF x le_rfl).eventually_const_lt hbx
  have h2 : ∀ᶠ w in 𝓝 (Function.update x i y), w ∈ effectiveDomain F → F w < a :=
    eventually_nhdsWithin_iff.1 ((hF _ hy.le).eventually_lt_const ha)
  have h3 : Tendsto (fun q : (∀ j, E j) × E i ↦ Function.update q.1 i q.2) (𝓝 x ×ˢ 𝓝 y)
      (𝓝 (Function.update x i y)) := by
    rw [← nhds_prod_eq]
    exact (continuous_fst.update i continuous_snd).tendsto (x, y)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (h3.eventually h2)
  refine ⟨b - a, sub_pos.2 hab, ?_⟩
  filter_upwards [h1, hs y hydom V hV, mem_nhdsWithin_of_mem_nhds hU] with x' hx1 ⟨y', hy', hd⟩ hx2
  refine ⟨y', ?_⟩
  have h5 : F (Function.update x' i y') < a := hUV (mk_mem_prod hx2 hy') hd
  calc F (Function.update x' i y') + ((b - a : ℝ) : EReal) ≤ a + ((b - a : ℝ) : EReal) := by gcongr
    _ = b := by rw [← EReal.coe_add]; congr 1; ring
    _ ≤ F x' := hx1.le

/-- Uniform decrease for a function that is continuous within its domain at the points `w` with
`F w ≤ F x`, if the domain is a product. -/
theorem hasBlockDecreaseAt_of_eq_pi [∀ j, TopologicalSpace (E j)] {i : Fin p} {x : ∀ j, E j}
    {C : ∀ j, Set (E j)} (hF : ∀ w, F w ≤ F x → ContinuousWithinAt F (effectiveDomain F) w)
    (hC : effectiveDomain F = univ.pi C) (hx : x ∈ effectiveDomain F) :
    HasBlockDecreaseAt F i x := by
  refine hasBlockDecreaseAt_of_continuousWithinAt hF hx fun y hy V hV ↦ ?_
  filter_upwards [self_mem_nhdsWithin] with x' hx'
  refine ⟨y, mem_of_mem_nhds hV, ?_⟩
  rw [hC, mem_univ_pi] at hy hx' ⊢
  intro j
  rcases eq_or_ne j i with rfl | hj
  · simpa using hy j
  · simpa [Function.update_of_ne hj] using hx' j

/-- **[Beck, Theorem 14.3][Beck], corrected** by the hypothesis that the domain of `F` is a product:
let `F` be lower semicontinuous and never `⊥`, let its domain be `∏ j, C j`, let `F` be continuous
within the domain at the points `w` with `F w ≤ F (x 0)`, and let `x` be a bounded run from a point
with a finite value. A cluster point `z` of `x` is a coordinate-wise minimum if at `z` the
minimizers in the blocks other than `m` and `m + 1` are unique. Bounded sublevel sets give a bounded
run (`ConvexAnalysis.IsAltMinRun.isBounded_range`). If `F` is continuous on its domain, `hc` is
`fun w hw ↦ hF w (hw.trans_lt h0)`.

[Beck] assumes that all minimizers are unique and does not assume a product; the counterexample to
that version is `ConvexAnalysis.exists_altMin_tendsto_not_isCoordMin`. It does not suffice that the
restriction of `F` to the sublevel set of `x 0` is continuous, not even for a real-valued `F`
(`ConvexAnalysis.exists_altMin_coe_tendsto_not_isCoordMin`). -/
theorem IsAltMinRun.isCoordMin_of_mapClusterPt_of_eq_pi [∀ j, MetricSpace (E j)]
    [∀ j, ProperSpace (E j)] (h : IsAltMinRun F x) (hF : LowerSemicontinuous F)
    (hbot : ∀ z, F z ≠ ⊥)
    (hc : ∀ w, F w ≤ F (x 0) → ContinuousWithinAt F (effectiveDomain F) w) {C : ∀ j, Set (E j)}
    (hC : effectiveDomain F = univ.pi C) (h0 : x 0 ∈ effectiveDomain F)
    (hb : Bornology.IsBounded (range x)) (m : ℕ)
    {z : ∀ j, E j} (hz : MapClusterPt z atTop x)
    (huniq : ∀ i : Fin p, (i : ℕ) ≠ m → (i : ℕ) ≠ m + 1 → IsBlockMin F i z →
      ∀ y, F (Function.update z i y) ≤ F z → y = z i) : IsCoordMin F z :=
  h.isCoordMin_of_mapClusterPt hF hbot h0 hb (fun _ _ hw ↦
    hasBlockDecreaseAt_of_eq_pi (fun w' hw' ↦ hc w' (hw'.trans hw)) hC (hw.trans_lt h0)) m hz huniq

end General

/-! ### First-order conditions -/

section Smooth

/-- **First-order condition for `φ + G`** [Beck, Theorem 3.72 (a)][Beck]: if `x` minimizes `φ + G`,
where `G` is proper and convex and `φ` has the derivative `φ'` at `x` within `dom G`, then
`G x ≤ G y + φ' (y - x)` for all `y`, so `-φ'` is a subgradient of `G` at `x`. The function `φ` need
not be convex. -/
theorem le_add_of_isMinOn_coe_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V → ℝ}
    {φ' : V →L[ℝ] ℝ} {G : V → EReal} {x : V} (hG : ConvexFun G) (hGp : IsProper G)
    (hφ : HasFDerivWithinAt φ φ' (effectiveDomain G) x)
    (hmin : IsMinOn (fun y ↦ (φ y : EReal) + G y) univ x) (y : V) :
    G x ≤ G y + (φ' (y - x) : ℝ) := by
  obtain ⟨y₀, hy₀⟩ := hGp.nonempty_effectiveDomain
  have hco : ∀ w ∈ effectiveDomain G, G w = ((G w).toReal : EReal) := fun w hw ↦
    (EReal.coe_toReal (ne_of_lt hw) (hGp.ne_bot w)).symm
  have hx : x ∈ effectiveDomain G := by
    by_contra hx
    have h1 := isMinOn_univ_iff.1 hmin y₀
    rw [mem_effectiveDomain, not_lt, top_le_iff] at hx
    rw [hx, EReal.coe_add_top, top_le_iff, hco _ hy₀, ← EReal.coe_add] at h1
    exact EReal.coe_ne_top _ h1
  by_cases hy : y ∈ effectiveDomain G
  swap
  · rw [mem_effectiveDomain, not_lt, top_le_iff] at hy
    rw [hy, EReal.top_add_coe]
    exact le_top
  have hconv := hG.convexOn_toReal hG.convex_effectiveDomain subset_rfl fun y _ ↦ hGp.bot_lt y
  set d := y - x
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ effectiveDomain G := fun t ht ↦
    hG.convex_effectiveDomain.add_smul_sub_mem hx hy ht
  have hline : ∀ t₀ : ℝ, t₀ = 0 →
      HasDerivWithinAt (fun t : ℝ ↦ φ (x + t • d)) (φ' d) (Icc 0 1) t₀ := by
    intro t₀ ht₀
    have h0 : HasDerivWithinAt (fun t : ℝ ↦ x + t • d) d (Icc 0 1) t₀ := by
      simpa using (((hasDerivAt_id t₀).smul_const d).const_add x).hasDerivWithinAt
    have h1 : HasFDerivWithinAt φ φ' (effectiveDomain G) (x + t₀ • d) := by simpa [ht₀] using hφ
    exact h1.comp_hasDerivWithinAt t₀ h0 fun t ht ↦ hmem t ht
  have hder : HasDerivWithinAt (fun t : ℝ ↦ φ (x + t • d) + t * ((G y).toReal - (G x).toReal))
      (φ' d + ((G y).toReal - (G x).toReal)) (Icc 0 1) 0 := by
    have h1 := (hline 0 rfl).add ((hasDerivAt_id (0 : ℝ)).mul_const
      ((G y).toReal - (G x).toReal)).hasDerivWithinAt
    rw [one_mul] at h1
    exact h1
  have hloc : IsMinOn (fun t : ℝ ↦ φ (x + t • d) + t * ((G y).toReal - (G x).toReal))
      (Icc 0 1) 0 := by
    intro t ht
    have h1 : (φ x : EReal) + G x ≤ (φ (x + t • d) : EReal) + G (x + t • d) :=
      isMinOn_univ_iff.1 hmin (x + t • d)
    rw [hco _ hx, hco _ (hmem t ht), ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have h2 := hconv.2 hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
    rw [show (1 - t) • x + t • y = x + t • d by simp only [d]; module] at h2
    simp only [smul_eq_mul] at h2
    simp only [mem_ofPred_eq, zero_smul, add_zero, zero_mul]
    linarith
  have h3 := hloc.isLocalMinOn.hasFDerivWithinAt_nonneg hder.hasFDerivWithinAt
    (y := 1) (mem_posTangentConeAt_of_segment_subset (by simp [segment_eq_Icc]))
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h3
  rw [hco _ hx, hco _ hy, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

end Smooth

section Composite

variable {p : ℕ} {E : Fin p → Type*} {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → EReal}

/-! ### The composite model -/

/-- The domain of `f + ∑ g j` is the product of the domains of the functions `g j`. -/
theorem effectiveDomain_coe_add_sum (hg : ∀ j y, ⊥ < g j y) :
    effectiveDomain (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j))
      = univ.pi fun j ↦ effectiveDomain (g j) := by
  ext x
  rw [mem_univ_pi, ← mem_effectiveDomain_sum_piLp_iff hg (x := toLp 2 x), mem_effectiveDomain,
    mem_effectiveDomain]
  constructor
  · intro h
    by_contra h1
    rw [not_lt, top_le_iff] at h1
    simp only at h1
    rw [h1, EReal.coe_add_top] at h
    exact h.false
  · exact fun h ↦ EReal.add_lt_top (EReal.coe_ne_top _) h.ne

private theorem coe_toReal_of_mem (hg : ∀ j y, ⊥ < g j y) {j : Fin p} {y : E j}
    (hy : y ∈ effectiveDomain (g j)) : g j y = ((g j y).toReal : EReal) :=
  (EReal.coe_toReal (ne_of_lt hy) (hg j y).ne').symm

/-- At a point of the domain, `f + ∑ g j` in real numbers. -/
theorem coe_add_sum_eq_coe (hg : ∀ j y, ⊥ < g j y) {x : ∀ j, E j}
    (hx : ∀ j, x j ∈ effectiveDomain (g j)) :
    (f x : EReal) + ∑ j, g j (x j) = ((f x + ∑ j, (g j (x j)).toReal : ℝ) : EReal) := by
  rw [EReal.coe_add, EReal.coe_finsetSum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ coe_toReal_of_mem hg (hx j))

private theorem ne_bot_coe_add_sum (hg : ∀ j y, ⊥ < g j y) (x : ∀ j, E j) :
    (f x : EReal) + ∑ j, g j (x j) ≠ ⊥ := by
  have := bot_lt_sum_apply (f := fun j (_ : Unit) ↦ g j (x j)) (s := Finset.univ)
    (x := ()) fun j _ ↦ hg j (x j)
  rw [Finset.sum_apply] at this
  exact (EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_coe _, this⟩).ne'

/-- The sum `∑ g j` as a function of the block `i`. -/
private theorem exists_sum_update (hg : ∀ j y, ⊥ < g j y) {x : ∀ j, E j}
    (hx : ∀ j, x j ∈ effectiveDomain (g j)) (i : Fin p) :
    ∃ c : ℝ, ∀ y, ∑ j, g j (Function.update x i y j) = g i y + c := by
  refine ⟨∑ j ∈ Finset.univ.erase i, (g j (x j)).toReal, fun y ↦ ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, EReal.coe_finsetSum]
  refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), ← coe_toReal_of_mem hg (hx j)]

/-- For the composite model, minimality in the block `i` concerns only `f` and `g i`: the general
step of the method is `x (k + 1) i ∈ argmin f + g i` in the block `i`. -/
theorem isBlockMin_coe_add_sum_iff (hg : ∀ j y, ⊥ < g j y) {x : ∀ j, E j}
    (hx : ∀ j, x j ∈ effectiveDomain (g j)) (i : Fin p) :
    IsBlockMin (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) i x ↔
      IsMinOn (fun y ↦ (f (Function.update x i y) : EReal) + g i y) univ (x i) := by
  obtain ⟨c, hc⟩ := exists_sum_update hg hx i
  rw [isMinOn_univ_iff]
  have h1 := hc (x i)
  rw [Function.update_eq_self] at h1
  refine forall_congr' fun y ↦ ?_
  simp only [hc, h1, Function.update_eq_self, ← add_assoc]
  exact (addOrderIso c).le_iff_le

/-- `f + ∑ g j` is lower semicontinuous for continuous `f` and lower semicontinuous `g j`. -/
theorem lowerSemicontinuous_coe_add_sum [∀ j, TopologicalSpace (E j)] (hf : Continuous f)
    (hg : ∀ j, LowerSemicontinuous (g j)) :
    LowerSemicontinuous fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j) :=
  LowerSemicontinuous.add_ereal (Continuous.lowerSemicontinuous_coe hf)
    (lowerSemicontinuous_sum_ereal fun j _ ↦ (hg j).comp (continuous_apply j))

/-- **Uniform decrease for the composite model**: if `f` is continuous on the product of the
domains of the functions `g j`, and these are lower semicontinuous, then `f + ∑ g j` satisfies
`ConvexAnalysis.HasBlockDecreaseAt` at each point of its domain. The functions `g j` need not be
continuous on their domains, which [Beck, Assumption 14.6][Beck] assumes. -/
theorem hasBlockDecreaseAt_coe_add_sum [∀ j, TopologicalSpace (E j)]
    (hf : ContinuousOn f (univ.pi fun j ↦ effectiveDomain (g j)))
    (hg : ∀ j, LowerSemicontinuous (g j)) (hbot : ∀ j y, ⊥ < g j y) {x : ∀ j, E j}
    (hx : ∀ j, x j ∈ effectiveDomain (g j)) (i : Fin p) :
    HasBlockDecreaseAt (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) i x := by
  intro y hy
  obtain ⟨c, hc⟩ := exists_sum_update hbot hx i
  have h1 := hc (x i)
  rw [Function.update_eq_self] at h1
  simp only [hc, h1, ← add_assoc] at hy
  replace hy := (addOrderIso c).lt_iff_lt.1 hy
  have hyd : y ∈ effectiveDomain (g i) := by
    by_contra h
    rw [mem_effectiveDomain, not_lt, top_le_iff] at h
    rw [h, EReal.coe_add_top] at hy
    exact not_top_lt hy
  rw [coe_toReal_of_mem hbot hyd, coe_toReal_of_mem hbot (hx i), ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
  set A := (g i y).toReal
  set B := (g i (x i)).toReal
  set ε := (f x + B - f (Function.update x i y) - A) / 4 with hε
  have hε0 : 0 < ε := by simp only [hε]; linarith
  have hupd : ∀ x' ∈ univ.pi (fun j ↦ effectiveDomain (g j)),
      Function.update x' i y ∈ univ.pi fun j ↦ effectiveDomain (g j) := by
    intro x' hx' j _
    rcases eq_or_ne j i with rfl | hj
    · simpa using hyd
    · simpa [Function.update_of_ne hj] using hx' j (mem_univ j)
  have hxD : x ∈ univ.pi fun j ↦ effectiveDomain (g j) := fun j _ ↦ hx j
  have e1 : ∀ᶠ x' in 𝓝[univ.pi fun j ↦ effectiveDomain (g j)] x, f x - ε < f x' :=
    (hf x hxD).eventually_const_lt (by linarith)
  have e2 : ∀ᶠ x' in 𝓝[univ.pi fun j ↦ effectiveDomain (g j)] x,
      ((B - ε : ℝ) : EReal) < g i (x' i) := by
    refine mem_nhdsWithin_of_mem_nhds (((hg i).comp (continuous_apply i)) x _ ?_)
    change ((B - ε : ℝ) : EReal) < g i (x i)
    rw [coe_toReal_of_mem hbot (hx i), EReal.coe_lt_coe_iff]
    linarith
  have e3 : ∀ᶠ x' in 𝓝[univ.pi fun j ↦ effectiveDomain (g j)] x,
      f (Function.update x' i y) < f (Function.update x i y) + ε := by
    refine ((hf _ (hupd x hxD)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.update i continuous_const).tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩)
      ).eventually_lt_const (by linarith)
    filter_upwards [self_mem_nhdsWithin] with x' hx' using hupd x' hx'
  refine ⟨ε, hε0, ?_⟩
  rw [effectiveDomain_coe_add_sum hbot]
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with x' h1 h2 h3 hx'
  have hx'' : ∀ j, x' j ∈ effectiveDomain (g j) := fun j ↦ hx' j (mem_univ j)
  obtain ⟨c', hc'⟩ := exists_sum_update hbot hx'' i
  have h4 := hc' (x' i)
  rw [Function.update_eq_self] at h4
  refine ⟨y, ?_⟩
  rw [coe_toReal_of_mem hbot (hx'' i), EReal.coe_lt_coe_iff] at h2
  simp only [hc', h4]
  rw [coe_toReal_of_mem hbot (hx'' i), coe_toReal_of_mem hbot hyd]
  norm_cast
  linarith

/-- A point whose value is at most a finite one lies in the product of the domains. -/
private theorem mem_of_coe_add_sum_le (hg : ∀ j y, ⊥ < g j y) {w x : ∀ j, E j}
    (hx : ∀ j, x j ∈ effectiveDomain (g j))
    (h : (f w : EReal) + ∑ j, g j (w j) ≤ (f x : EReal) + ∑ j, g j (x j)) (j : Fin p) :
    w j ∈ effectiveDomain (g j) := by
  have h1 : w ∈ effectiveDomain fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j) :=
    h.trans_lt (by rw [coe_add_sum_eq_coe hg hx]; exact EReal.coe_lt_top _)
  rw [effectiveDomain_coe_add_sum hg] at h1
  exact h1 j (mem_univ j)

/-- **Limit points in the composite model**, part of [Beck, Corollary 14.8][Beck]: let `f` be
continuous on the product of the domains of the lower semicontinuous functions `g j`, let
`F = f + ∑ g j` be lower semicontinuous, and let `x` be a bounded run. A cluster point `z` of `x` is
a coordinate-wise minimum if at `z` the minimizers in the blocks other than `m` and `m + 1` are
unique. The `g j` need not be convex or continuous on their domains. For the stationarity of `z` see
`ConvexAnalysis.IsAltMinRun.hasSubgradientAt_of_mapClusterPt`. -/
theorem IsAltMinRun.isCoordMin_coe_add_sum_of_mapClusterPt [∀ j, MetricSpace (E j)]
    [∀ j, ProperSpace (E j)] {x : ℕ → ∀ j, E j}
    (h : IsAltMinRun (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) x)
    (hf : ContinuousOn f (univ.pi fun j ↦ effectiveDomain (g j)))
    (hgl : ∀ j, LowerSemicontinuous (g j)) (hbot : ∀ j y, ⊥ < g j y)
    (hF : LowerSemicontinuous fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j))
    (h0 : ∀ j, x 0 j ∈ effectiveDomain (g j)) (hb : Bornology.IsBounded (range x)) (m : ℕ)
    {z : ∀ j, E j} (hz : MapClusterPt z atTop x)
    (huniq : ∀ i : Fin p, (i : ℕ) ≠ m → (i : ℕ) ≠ m + 1 → ∀ y,
      IsMinOn (fun w ↦ (f (Function.update z i w) : EReal) + g i w) univ (z i) →
      IsMinOn (fun w ↦ (f (Function.update z i w) : EReal) + g i w) univ y → y = z i) :
    IsCoordMin (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) z := by
  have hD := effectiveDomain_coe_add_sum (f := f) hbot
  have h0' : x 0 ∈ effectiveDomain fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j) := by
    rw [hD]
    exact fun j _ ↦ h0 j
  have hz' : ∀ j, z j ∈ effectiveDomain (g j) := mem_of_coe_add_sum_le hbot h0
    (((hF.isClosed_preimage _).mem_of_mapClusterPt hz
      (.of_forall fun k ↦ h.antitone (Nat.zero_le k)) : _ ≤ _))
  refine h.isCoordMin_of_mapClusterPt hF (fun z ↦ ne_bot_coe_add_sum hbot z) h0' hb
    (fun i w hw ↦ hasBlockDecreaseAt_coe_add_sum hf hgl hbot (mem_of_coe_add_sum_le hbot h0 hw) i)
    m hz (fun i h1 h2 hmin y hy ↦ ?_)
  have h3 := (isBlockMin_coe_add_sum_iff hbot hz' i).1 hmin
  refine huniq i h1 h2 y h3 (isMinOn_univ_iff.2 fun v ↦ le_trans ?_ (isMinOn_univ_iff.1 h3 v))
  obtain ⟨c, hc⟩ := exists_sum_update hbot hz' i
  have h4 := hc (z i)
  rw [Function.update_eq_self] at h4
  simp only [hc, h4, ← add_assoc] at hy
  simp only [Function.update_eq_self]
  exact (addOrderIso c).le_iff_le.1 hy

variable [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]

/-- **First-order condition in one block**: if `x` is minimal for `f + ∑ g j` in the block `i`,
`g i` is convex and `f` has the derivative `f'` at `x` within the domain, then
`g i (x i) ≤ g i y + f' (0, …, y - x i, …, 0)` for all `y`. -/
theorem IsBlockMin.le_add (hg : ∀ j, ConvexFun (g j)) (hbot : ∀ j y, ⊥ < g j y) {x : ∀ j, E j}
    (hx : ∀ j, x j ∈ effectiveDomain (g j)) {f' : (∀ j, E j) →L[ℝ] ℝ}
    (hf' : HasFDerivWithinAt f f' (univ.pi fun j ↦ effectiveDomain (g j)) x) {i : Fin p}
    (h : IsBlockMin (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) i x) (y : E i) :
    g i (x i) ≤ g i y + (f' (Pi.single i (y - x i)) : ℝ) := by
  have h1 := (isBlockMin_coe_add_sum_iff hbot hx i).1 h
  have h2 : HasFDerivWithinAt (fun y ↦ f (Function.update x i y))
      (f'.comp (ContinuousLinearMap.single ℝ E i)) (effectiveDomain (g i)) (x i) := by
    have h3 : HasFDerivWithinAt f f' (univ.pi fun j ↦ effectiveDomain (g j))
        (Function.update x i (x i)) := by rwa [Function.update_eq_self]
    refine h3.comp (x i) ((hasFDerivAt_update x (x i)).hasFDerivWithinAt.congr_fderiv ?_) ?_
    · ext y j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    · intro y hy j _
      rcases eq_or_ne j i with rfl | hj
      · simpa using hy
      · simpa [Function.update_of_ne hj] using hx j
  exact le_add_of_isMinOn_coe_add (hg i) ⟨hbot i, x i, hx i⟩ h2 h1 y

/-- **A coordinate-wise minimum is a minimum for convex `f` that is differentiable at the point**
(within the domain) and convex `g j`. For nonsmooth `f` this is false, see
`ConvexAnalysis.isCoordMin_absAltMin`. Without convexity of `f` the point is stationary, see
`ConvexAnalysis.IsCoordMin.hasSubgradientAt`. -/
theorem IsCoordMin.isMinOn (hf : ConvexOn ℝ (univ.pi fun j ↦ effectiveDomain (g j)) f)
    (hg : ∀ j, ConvexFun (g j)) (hbot : ∀ j y, ⊥ < g j y) {x : ∀ j, E j}
    (hf' : DifferentiableWithinAt ℝ f (univ.pi fun j ↦ effectiveDomain (g j)) x)
    (h : IsCoordMin (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) x) :
    IsMinOn (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) univ x := by
  have hxD := h.1
  rw [effectiveDomain_coe_add_sum hbot] at hxD
  have hx : ∀ j, x j ∈ effectiveDomain (g j) := fun j ↦ hxD j (mem_univ j)
  refine isMinOn_univ_iff.2 fun z ↦ ?_
  by_cases hz : z ∈ effectiveDomain fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)
  swap
  · rw [mem_effectiveDomain, not_lt, top_le_iff] at hz
    rw [hz]
    exact le_top
  rw [effectiveDomain_coe_add_sum hbot] at hz
  have hz' : ∀ j, z j ∈ effectiveDomain (g j) := fun j ↦ hz j (mem_univ j)
  set f' := fderivWithin ℝ f (univ.pi fun j ↦ effectiveDomain (g j)) x
  have h1 : f x + f' (z - x) ≤ f z := ConvexOn.add_hasLineDerivWithinAt_le hf hxD hz
    (hf'.hasFDerivWithinAt.hasLineDerivWithinAt (z - x))
  have h2 : ∀ j, (g j (x j)).toReal ≤ (g j (z j)).toReal + f' (Pi.single j (z j - x j)) := by
    intro j
    have := (h.2 j).le_add hg hbot hx hf'.hasFDerivWithinAt (z j)
    rwa [coe_toReal_of_mem hbot (hx j), coe_toReal_of_mem hbot (hz' j), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at this
  have h3 : ∑ j, f' (Pi.single j (z j - x j)) = f' (z - x) := by
    rw [← map_sum]
    congr 1
    exact Finset.univ_sum_single (z - x)
  rw [coe_add_sum_eq_coe hbot hx, coe_add_sum_eq_coe hbot hz', EReal.coe_le_coe_iff]
  have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h2 j
  rw [Finset.sum_add_distrib, h3] at h4
  linarith

/-- The key step of the proof of [Beck, Theorem 14.9][Beck], the implication (14.12): let
`F = f + ∑ g j` with convex `f` and `g j`, and let `u` be minimal in the blocks `l` and `i`. If `w`
differs from `u` only in the block `l` and `F w ≤ F u`, then `w` is minimal in the block `i` as
well. -/
theorem IsBlockMin.of_update (hf : ConvexOn ℝ (univ.pi fun j ↦ effectiveDomain (g j)) f)
    (hg : ∀ j, ConvexFun (g j)) (hbot : ∀ j y, ⊥ < g j y) {u : ∀ j, E j}
    (hu : ∀ j, u j ∈ effectiveDomain (g j))
    (hf' : DifferentiableWithinAt ℝ f (univ.pi fun j ↦ effectiveDomain (g j)) u) {i l : Fin p}
    (hl : IsBlockMin (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) l u)
    (hi : IsBlockMin (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) i u) {y : E l}
    (hw : (f (Function.update u l y) : EReal) + ∑ j, g j (Function.update u l y j)
      ≤ (f u : EReal) + ∑ j, g j (u j)) :
    IsBlockMin (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) i (Function.update u l y) := by
  intro η
  refine hw.trans ?_
  set z := Function.update (Function.update u l y) i η with hzdef
  by_cases hz : z ∈ effectiveDomain fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)
  swap
  · rw [mem_effectiveDomain, not_lt, top_le_iff] at hz
    simp only at hz ⊢
    rw [hz]
    exact le_top
  rw [effectiveDomain_coe_add_sum hbot] at hz
  have hz' : ∀ j, z j ∈ effectiveDomain (g j) := fun j ↦ hz j (mem_univ j)
  have huD : u ∈ univ.pi fun j ↦ effectiveDomain (g j) := fun j _ ↦ hu j
  set f' := fderivWithin ℝ f (univ.pi fun j ↦ effectiveDomain (g j)) u
  have h1 : f u + f' (z - u) ≤ f z := ConvexOn.add_hasLineDerivWithinAt_le hf huD hz
    (hf'.hasFDerivWithinAt.hasLineDerivWithinAt (z - u))
  have h2 : ∀ j, (g j (u j)).toReal ≤ (g j (z j)).toReal + f' (Pi.single j (z j - u j)) := by
    intro j
    have h3 : IsBlockMin (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) j u ∨ z j = u j := by
      by_cases h : j = i
      · exact .inl (h ▸ hi)
      · by_cases h' : j = l
        · exact .inl (h' ▸ hl)
        · exact .inr (by simp [z, h, h'])
    rcases h3 with h3 | h3
    · have := h3.le_add hg hbot hu hf'.hasFDerivWithinAt (z j)
      rwa [coe_toReal_of_mem hbot (hu j), coe_toReal_of_mem hbot (hz' j), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at this
    · simp [h3]
  have h3 : ∑ j, f' (Pi.single j (z j - u j)) = f' (z - u) := by
    rw [← map_sum]
    congr 1
    exact Finset.univ_sum_single (z - u)
  simp only
  rw [coe_add_sum_eq_coe hbot hu, coe_add_sum_eq_coe hbot hz', EReal.coe_le_coe_iff]
  have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h2 j
  rw [Finset.sum_add_distrib, h3] at h4
  linarith

/-- **Convergence in the convex case without uniqueness** [Beck, Theorem 14.9][Beck]: let `f` be
convex and differentiable on the product of the domains of the convex lower semicontinuous functions
`g j`, on proper normed spaces, let `F = f + ∑ g j` be lower semicontinuous, and let `x` be a
bounded run from a point with a finite value. Then every cluster point of `x` is a minimizer of `F`.

[Beck] assumes also that the `g j` are continuous on their domains and that `f` is continuously
differentiable on an open set around the domain; neither is needed. The method of proof, due to
Grippo and Sciandrone, is that of [Beck]. -/
theorem IsAltMinRun.isMinOn_of_mapClusterPt [∀ j, ProperSpace (E j)] {x : ℕ → ∀ j, E j}
    (h : IsAltMinRun (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) x)
    (hf : ConvexOn ℝ (univ.pi fun j ↦ effectiveDomain (g j)) f)
    (hf' : DifferentiableOn ℝ f (univ.pi fun j ↦ effectiveDomain (g j)))
    (hg : ∀ j, ConvexFun (g j)) (hgl : ∀ j, LowerSemicontinuous (g j)) (hbot : ∀ j y, ⊥ < g j y)
    (hF : LowerSemicontinuous fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j))
    (h0 : ∀ j, x 0 j ∈ effectiveDomain (g j)) (hb : Bornology.IsBounded (range x))
    {z : ∀ j, E j} (hz : MapClusterPt z atTop x) :
    IsMinOn (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) univ z := by
  obtain ⟨φ, hφ, hlim⟩ := hz.tendsto_subseq
  obtain ⟨b, -, φ₁, hφ₁, hb1⟩ := tendsto_subseq_of_bounded hb
    (fun n ↦ mem_range_self (φ n + 1) : ∀ n, x (φ n + 1) ∈ range x)
  have hD := effectiveDomain_coe_add_sum (f := f) hbot
  obtain ⟨hdom, A⟩ := h.isBlockMin_of_tendsto hF
    (fun z ↦ ne_bot_coe_add_sum hbot z) (by rw [hD]; exact fun j _ ↦ h0 j)
    (fun i z hz ↦ hasBlockDecreaseAt_coe_add_sum hf'.continuousOn hgl hbot
      (mem_of_coe_add_sum_le hbot h0 hz) i)
    (hφ.tendsto_atTop.comp hφ₁.tendsto_atTop) (hlim.comp hφ₁.tendsto_atTop) hb1
  simp only [hD] at hdom
  -- minimality in the block `i` is passed from the limit after `i` updates down to `z`
  have key : ∀ (i : Fin p) (n l : ℕ), l + n = i →
      IsBlockMin (fun y : ∀ j, E j ↦ (f y : EReal) + ∑ j, g j (y j)) i (altMinIter z b l) := by
    intro i n
    induction n with
    | zero =>
      intro l hl
      obtain rfl : l = i := by simpa using hl
      exact (A i).1
    | succ n ih =>
      intro l hl
      have hlp : l < p := by omega
      have h1 := ih (l + 1) (by omega)
      have h2 := A ⟨l, hlp⟩
      have h3 := update_altMinIter_succ z b ⟨l, hlp⟩
      simp only at h2 h3
      rw [← h3]
      refine IsBlockMin.of_update hf hg hbot (fun j ↦ hdom (l + 1) j (mem_univ j))
        (hf' _ (hdom (l + 1))) h2.2 h1 ?_
      rw [h3]
      have h4 := h2.1 (b ⟨l, hlp⟩)
      rwa [← altMinIter_succ z b ⟨l, hlp⟩] at h4
  have hzD := hdom 0
  rw [altMinIter_zero] at hzD
  refine IsCoordMin.isMinOn hf hg hbot (hf' z hzD) ⟨by rwa [hD], fun i ↦ ?_⟩
  simpa using key i i 0 (by simp)


end Composite

section Hilbert

variable {p : ℕ} {E : Fin p → Type*} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, InnerProductSpace ℝ (E j)] [∀ j, CompleteSpace (E j)] {f : PiLp 2 E → ℝ}
  {f' : PiLp 2 E → PiLp 2 E} {g : ∀ j, E j → EReal}

/-! ### Euclidean products: stationary points and the rate for `p` blocks -/

/-- The first-order condition in the block `i`, with the block `i` of the gradient. -/
private theorem IsBlockMin.le_add_inner (hg : ∀ j, ConvexFun (g j)) (hbot : ∀ j y, ⊥ < g j y)
    {u x : PiLp 2 E} (hx : ∀ j, x j ∈ effectiveDomain (g j)) (hu : HasGradientAt f u x) {i : Fin p}
    (h : IsBlockMin (fun y : ∀ j, E j ↦ (f (toLp 2 y) : EReal) + ∑ j, g j (y j)) i (ofLp x))
    (y : E i) : g i (x i) ≤ g i y + (⟪u i, y - x i⟫_ℝ : ℝ) := by
  have h1 : HasFDerivAt (fun y : ∀ j, E j ↦ f (toLp 2 y))
      ((InnerProductSpace.toDual ℝ (PiLp 2 E) u).comp
        (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap) (ofLp x) := by
    have h2 : HasFDerivAt f (InnerProductSpace.toDual ℝ (PiLp 2 E) u) (toLp 2 (ofLp x)) := hu
    exact h2.comp (ofLp x) (PiLp.hasFDerivAt_toLp 2 (ofLp x))
  have h2 := IsBlockMin.le_add (f := fun y : ∀ j, E j ↦ f (toLp 2 y)) hg hbot hx
    h1.hasFDerivWithinAt h y
  convert h2 using 3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_symm_continuousLinearEquiv, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- **Coordinate-wise minima of `f + ∑ g j` are stationary points** [Beck, Lemma 14.7][Beck]: if `f`
has the gradient `u` at `x` and the `g j` are convex and never `⊥`, then a coordinate-wise minimum
`x` satisfies `-u ∈ ∂(∑ g j) x`, or `-u j ∈ ∂(g j) (x j)` for all `j`
(`ConvexAnalysis.hasSubgradientAt_sum_piLp_iff`). `f` need not be convex. -/
theorem IsCoordMin.hasSubgradientAt (hg : ∀ j, ConvexFun (g j)) (hbot : ∀ j y, ⊥ < g j y)
    {u x : PiLp 2 E} (hu : HasGradientAt f u x)
    (h : IsCoordMin (fun y : ∀ j, E j ↦ (f (toLp 2 y) : EReal) + ∑ j, g j (y j)) (ofLp x)) :
    HasSubgradientAt (fun y : PiLp 2 E ↦ ∑ j, g j (y j)) (-u) x := by
  have hxD := h.1
  rw [effectiveDomain_coe_add_sum hbot] at hxD
  have hx : ∀ j, x j ∈ effectiveDomain (g j) := fun j ↦ hxD j (mem_univ j)
  refine hasSubgradientAt_sum_piLp fun i ↦ ⟨hx i, hbot i _, fun y ↦ ?_⟩
  have h1 := (h.2 i).le_add_inner hg hbot hx hu y
  calc g i (x i) + ((⟪y - x i, (-u : PiLp 2 E) i⟫_ℝ : ℝ) : EReal)
      ≤ g i y + (⟪u i, y - x i⟫_ℝ : ℝ) + ((⟪y - x i, (-u : PiLp 2 E) i⟫_ℝ : ℝ) : EReal) := by gcongr
    _ = g i y := by
      rw [add_assoc, ← EReal.coe_add, PiLp.neg_apply, inner_neg_right, real_inner_comm,
        add_neg_cancel, EReal.coe_zero, add_zero]

/-- **Limit points in the composite model are stationary** [Beck, Corollary 14.8][Beck]: let
`F = f + ∑ g j` be lower semicontinuous with convex lower semicontinuous `g j`, let `f` be
continuous on the product of their domains, and let `x` be a bounded run. If `f` has the gradient
`u` at the cluster point `z` of `x`, and if at `z` the minimizers in the blocks other than `m` and
`m + 1` are unique, then `-u ∈ ∂(∑ g j) z`. [Beck] assumes uniqueness in every block at every point
of the domain, and that the `g j` are continuous on their domains. -/
theorem IsAltMinRun.hasSubgradientAt_of_mapClusterPt [∀ j, ProperSpace (E j)] {x : ℕ → PiLp 2 E}
    (h : IsAltMinRun (fun y : ∀ j, E j ↦ (f (toLp 2 y) : EReal) + ∑ j, g j (y j))
      fun k ↦ ofLp (x k))
    (hf : ContinuousOn f {y | ∀ j, y j ∈ effectiveDomain (g j)}) (hg : ∀ j, ConvexFun (g j))
    (hgl : ∀ j, LowerSemicontinuous (g j)) (hbot : ∀ j y, ⊥ < g j y)
    (hF : LowerSemicontinuous fun y : PiLp 2 E ↦ (f y : EReal) + ∑ j, g j (y j))
    (h0 : ∀ j, x 0 j ∈ effectiveDomain (g j)) (hb : Bornology.IsBounded (range x)) (m : ℕ)
    {z u : PiLp 2 E} (hu : HasGradientAt f u z) (hz : MapClusterPt z atTop x)
    (huniq : ∀ i : Fin p, (i : ℕ) ≠ m → (i : ℕ) ≠ m + 1 → ∀ y,
      IsMinOn (fun w ↦ (f (toLp 2 (Function.update (ofLp z) i w)) : EReal) + g i w) univ (z i) →
      IsMinOn (fun w ↦ (f (toLp 2 (Function.update (ofLp z) i w)) : EReal) + g i w) univ y →
        y = z i) :
    HasSubgradientAt (fun y : PiLp 2 E ↦ ∑ j, g j (y j)) (-u) z := by
  have ht : Continuous (toLp 2 : (∀ j, E j) → PiLp 2 E) := PiLp.continuous_toLp 2 _
  have ho : Continuous (ofLp : PiLp 2 E → ∀ j, E j) := PiLp.continuous_ofLp 2 _
  refine IsCoordMin.hasSubgradientAt hg hbot hu ?_
  refine h.isCoordMin_coe_add_sum_of_mapClusterPt (hf.comp ht.continuousOn fun y hy j ↦
    hy j (mem_univ j)) hgl hbot (hF.comp ht) h0 ?_ m (hz.continuousAt_comp ho.continuousAt) huniq
  have := (PiLp.lipschitzWith_ofLp 2 E).isBounded_image hb
  rwa [← range_comp] at this

omit [∀ j, InnerProductSpace ℝ (E j)] [∀ j, CompleteSpace (E j)] in
/-- The Cauchy–Schwarz step of the rate: `c i ≤ √((p - 1 - i) S)` gives
`∑ i, c i ‖v i‖ ≤ √(p (p - 1) / 2) √S ‖v‖`. -/
private theorem sum_mul_le_sqrt_mul {c : Fin p → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hc : ∀ i : Fin p, c i ^ 2 ≤ ((p : ℝ) - 1 - (i : ℕ)) * S) (v : PiLp 2 E) :
    ∑ i, c i * ‖v i‖ ≤ √((p : ℝ) * (p - 1) / 2) * √S * ‖v‖ := by
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  rw [← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul' _ hS]
  gcongr
  refine (Finset.sum_le_sum fun i _ ↦ hc i).trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ)) p,
    hsum p]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A bound for sums over the blocks other than the last one. -/
private theorem sum_mul_le_of_last_eq_zero {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i, c i ≤ C) (hp : c p = 0) (v : PiLp 2 E) :
    ∑ i : Fin p, c (i + 1) * ‖v i‖ ≤ C * (√((p : ℝ) - 1) * ‖v‖) := by
  rcases p with _ | q
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, hp, zero_mul, add_zero, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right]
  have h1 : (∑ i : Fin q, ‖v i.castSucc‖) ≤ √q * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), Finset.card_univ, Fintype.card_fin,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    gcongr
    exact le_add_of_nonneg_right (sq_nonneg _)
  calc ∑ i : Fin q, c (i + 1) * ‖v i.castSucc‖ ≤ ∑ i : Fin q, C * ‖v i.castSucc‖ := by
        gcongr with i
        exact hc _
    _ = C * ∑ i : Fin q, ‖v i.castSucc‖ := by rw [Finset.mul_sum]
    _ ≤ _ := by gcongr

variable {L R : ℝ} {x : ℕ → PiLp 2 E}

/-- The two estimates behind the rate for `p` blocks: for a run with finite values, in real numbers,
`Φ (x k) - Φ (x (k + 1)) ≥ S / (2 L)` and
`Φ (x (k + 1)) - Φ z ≤ √(p (p - 1) / 2) √S ‖x (k + 1) - z‖`, where `S` is the sum of the squares of
the changes of the gradient in the `k`-th cycle; and a bound with the length of the step for the
start of the recursion. -/
private theorem altMin_estimates (hf : ConvexOn ℝ univ f) (hf' : ∀ y, HasGradientAt f (f' y) y)
    (hL0 : 0 < L) (hL : ∀ y z, ‖f' y - f' z‖ ≤ L * ‖y - z‖) (hg : ∀ j, ConvexFun (g j))
    (hbot : ∀ j y, ⊥ < g j y)
    (h : IsAltMinRun (fun y : ∀ j, E j ↦ (f (toLp 2 y) : EReal) + ∑ j, g j (y j))
      fun k ↦ ofLp (x k))
    (h0 : ∀ j, x 0 j ∈ effectiveDomain (g j)) (k : ℕ) {z : PiLp 2 E}
    (hz : ∀ j, z j ∈ effectiveDomain (g j)) {a : ℕ → ℝ}
    (ha : ∀ k, a k = f (x k) + ∑ j, (g j (x k j)).toReal - (f z + ∑ j, (g j (z j)).toReal)) :
    ∃ S : ℝ, 0 ≤ S ∧ S ≤ 2 * L * (a k - a (k + 1)) ∧
      a (k + 1) ≤ √((p : ℝ) * (p - 1) / 2) * √S * ‖x (k + 1) - z‖ ∧
      a (k + 1) ≤ L * ‖x (k + 1) - x k‖ * (√((p : ℝ) - 1) * ‖x (k + 1) - z‖) := by
  classical
  have hD := effectiveDomain_coe_add_sum (f := fun y : ∀ j, E j ↦ f (toLp 2 y)) hbot
  have hxk : ∀ k j, x k j ∈ effectiveDomain (g j) := fun k j ↦ by
    have := h.mem_effectiveDomain (by rw [hD]; exact fun j _ ↦ h0 j) k
    rw [hD] at this
    exact this j (mem_univ j)
  -- the points within the cycle
  set w : ℕ → PiLp 2 E := fun i ↦ toLp 2 (altMinIter (ofLp (x k)) (ofLp (x (k + 1))) i) with hwdef
  have hw0 : w 0 = x k := by simp [w]
  have hwp : ∀ i, p ≤ i → w i = x (k + 1) := fun i hi ↦ by simp [w, altMinIter_of_le hi]
  have hwd : ∀ i j, w i j ∈ effectiveDomain (g j) := fun i j ↦ by
    simp only [w, altMinIter]
    split_ifs
    exacts [hxk _ j, hxk _ j]
  have hws : ∀ i : Fin p, w (i + 1) i = x (k + 1) i := fun i ↦ by simp [w, altMinIter]
  have hwi : ∀ i : Fin p, w i i = x k i := fun i ↦ by simp [w, altMinIter]
  have hwo : ∀ i j : Fin p, j ≠ i → w (i + 1) j = w i j := fun i j hj ↦ by
    have := congrFun (altMinIter_succ (ofLp (x k)) (ofLp (x (k + 1))) i) j
    rwa [Function.update_of_ne hj] at this
  -- the first-order condition after the update of the block `i`
  have hfo : ∀ (i : Fin p) (y : E i), y ∈ effectiveDomain (g i) →
      (g i (x (k + 1) i)).toReal ≤ (g i y).toReal + ⟪f' (w (i + 1)) i, y - x (k + 1) i⟫_ℝ := by
    intro i y hy
    have h1 := IsBlockMin.le_add_inner (x := w (i + 1)) hg hbot (hwd _) (hf' _)
      (isAltMinRun_iff.1 h k i) y
    rw [hws, coe_toReal_of_mem hbot (hxk _ i), coe_toReal_of_mem hbot hy, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
    exact h1
  set δ : ℕ → ℝ := fun i ↦ ‖f' (w i) - f' (w (i + 1))‖ with hδ
  set Φ : ℕ → ℝ := fun i ↦ f (w i) + ∑ j, (g j (w i j)).toReal with hΦ
  have hdec : ∀ i ∈ Finset.range p, δ i ^ 2 ≤ 2 * L * (Φ i - Φ (i + 1)) := by
    intro i hi
    lift i to Fin p using Finset.mem_range.1 hi
    have h1 := add_inner_add_norm_sub_sq_div_le hf hf' hL0 hL (w (i + 1)) (w i)
    have h2 := hfo i (x k i) (hxk k i)
    have h3 : ⟪f' (w (i + 1)), w i - w (i + 1)⟫_ℝ
        = ⟪f' (w (i + 1)) i, x k i - x (k + 1) i⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · rw [PiLp.sub_apply, hws, hwi]
      · intro j _ hj
        rw [PiLp.sub_apply, hwo i j hj, sub_self, inner_zero_right]
      · simp
    have h4 : ∑ j, (g j (w i j)).toReal - ∑ j, (g j (w (i + 1) j)).toReal
        = (g i (x k i)).toReal - (g i (x (k + 1) i)).toReal := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [hws, hwi]
      · intro j _ hj
        rw [hwo i j hj, sub_self]
      · simp
    have h5 : δ i ^ 2 / (2 * L) ≤ Φ i - Φ (i + 1) := by
      simp only [hδ, hΦ]
      rw [h3] at h1
      linarith
    rwa [div_le_iff₀' (by positivity)] at h5
  have hsum : ∑ i ∈ Finset.range p, δ i ^ 2 ≤ 2 * L * (a k - a (k + 1)) := by
    refine (Finset.sum_le_sum hdec).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub', ha, ha]
    simp only [hΦ, hw0, hwp p le_rfl]
    ring
  -- the bound of the value at `x (k + 1)`
  have hval : a (k + 1) ≤ ∑ i : Fin p, ‖f' (x (k + 1)) - f' (w (i + 1))‖ * ‖(x (k + 1) - z) i‖ := by
    have h1 := ConvexOn.add_hasGradientAt_le hf (mem_univ (x (k + 1))) (mem_univ z) (hf' _)
    rw [PiLp.inner_apply] at h1
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hfo i (z i) (hz i)
    rw [Finset.sum_add_distrib] at h2
    have h3 : ∑ i : Fin p, ⟪f' (w (i + 1)) i, z i - x (k + 1) i⟫_ℝ
          - ∑ i, ⟪f' (x (k + 1)) i, (z - x (k + 1)) i⟫_ℝ
        ≤ ∑ i : Fin p, ‖f' (x (k + 1)) - f' (w (i + 1))‖ * ‖(x (k + 1) - z) i‖ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [PiLp.sub_apply, PiLp.sub_apply, ← inner_sub_left, ← neg_sub (x (k + 1) i) (z i),
        inner_neg_right, ← inner_neg_left, neg_sub]
      refine (real_inner_le_norm _ _).trans ?_
      gcongr
      exact PiLp.norm_apply_le (f' (x (k + 1)) - f' (w (i + 1))) i
    rw [ha]
    linarith
  refine ⟨∑ i ∈ Finset.range p, δ i ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, hsum, ?_, ?_⟩
  · refine hval.trans (sum_mul_le_sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun i ↦ ?_) (x (k + 1) - z))
    have hip : (i : ℕ) + 1 ≤ p := i.2
    have h1 : ‖f' (x (k + 1)) - f' (w (i + 1))‖ ≤ ∑ t ∈ Finset.Ico ((i : ℕ) + 1) p, δ t := by
      have h2 := dist_le_Ico_sum_dist (fun t ↦ f' (w t)) hip
      rw [dist_comm, dist_eq_norm, hwp p le_rfl] at h2
      simpa only [dist_eq_norm] using h2
    calc ‖f' (x (k + 1)) - f' (w (i + 1))‖ ^ 2 ≤ (∑ t ∈ Finset.Ico ((i : ℕ) + 1) p, δ t) ^ 2 := by
          gcongr
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
      _ = ((p : ℝ) - 1 - (i : ℕ)) * ∑ t ∈ Finset.Ico ((i : ℕ) + 1) p, δ t ^ 2 := by
          rw [Nat.card_Ico, Nat.cast_sub hip]
          push_cast
          ring
      _ ≤ _ := by
          have : ((i : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast hip
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun t ht ↦ Finset.mem_range.2 (Finset.mem_Ico.1 ht).2) fun _ _ _ ↦ sq_nonneg _
  · refine hval.trans (sum_mul_le_of_last_eq_zero (c := fun i ↦ ‖f' (x (k + 1)) - f' (w i)‖)
      (by positivity) (fun i ↦ ?_) (by simp [hwp p le_rfl]) (x (k + 1) - z))
    refine (hL _ _).trans ?_
    gcongr
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [PiLp.sub_apply, w, altMinIter]
    split_ifs
    · simp
    · rfl

private theorem mul_sub_one_nonneg (p : ℕ) : 0 ≤ (p : ℝ) * (p - 1) := by
  rcases p with _ | q
  · simp
  · push_cast
    rw [add_sub_cancel_right]
    positivity

private theorem altMin_recursion {p : ℕ} {a₀ a₁ S d : ℝ} (hR : d ≤ R) (hd : 0 ≤ d) (hS : 0 ≤ S)
    (h1 : S ≤ 2 * L * (a₀ - a₁)) (h2 : a₁ ≤ √((p : ℝ) * (p - 1) / 2) * √S * d) (h : 0 ≤ a₁) :
    a₁ ^ 2 ≤ L * (p * (p - 1)) * R ^ 2 * (a₀ - a₁) := by
  have hp := mul_sub_one_nonneg p
  have h4 : 0 ≤ 2 * L * (a₀ - a₁) := hS.trans h1
  calc a₁ ^ 2 ≤ (√((p : ℝ) * (p - 1) / 2) * √S * d) ^ 2 := by gcongr
    _ = (p : ℝ) * (p - 1) / 2 * (S * d ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hS]
      ring
    _ ≤ (p : ℝ) * (p - 1) / 2 * ((2 * L * (a₀ - a₁)) * R ^ 2) := by gcongr
    _ = _ := by ring

/-- **The `O(1 / k)` rate of alternating minimization for `p` blocks** [Beck, Theorem 14.11][Beck],
with a better constant and for every comparison point: let `f` be convex with an `L`-Lipschitz
gradient on a product of `p` Hilbert spaces, `g j` convex and never `⊥`, and `x` a run for
`F = f + ∑ g j` from a point with a finite value. If all iterates have distance at most `R` from
`z`, then `F (x (k + 1)) ≤ F z + 2 L p (p - 1) R² / (k + 2)`.

[Beck] has for a minimizer `z` and `k ≥ 2` the bound
`max ((1 / 2)^((k - 1) / 2) (F (x 0) - F z)) (8 L p² R² / (k - 1))` of the `k`-th iterate. The first
term is not needed, since already `F (x 1) - F z ≤ L p (p - 1) R²`. For `p = 1` one step gives a
minimizer. A bound `R` for the sublevel set of `x 0`, as in [Beck], applies to the run by
`ConvexAnalysis.IsAltMinRun.antitone`. -/
theorem IsAltMinRun.apply_succ_le_add (hf : ConvexOn ℝ univ f)
    (hf' : ∀ y, HasGradientAt f (f' y) y) (hL0 : 0 < L)
    (hL : ∀ y z, ‖f' y - f' z‖ ≤ L * ‖y - z‖) (hg : ∀ j, ConvexFun (g j))
    (hbot : ∀ j y, ⊥ < g j y)
    (h : IsAltMinRun (fun y : ∀ j, E j ↦ (f (toLp 2 y) : EReal) + ∑ j, g j (y j))
      fun k ↦ ofLp (x k))
    (h0 : ∀ j, x 0 j ∈ effectiveDomain (g j)) {z : PiLp 2 E} (hR : ∀ k, ‖x k - z‖ ≤ R) (k : ℕ) :
    (f (x (k + 1)) : EReal) + ∑ j, g j (x (k + 1) j) ≤
      (f z + ∑ j, g j (z j)) + (2 * L * (p * (p - 1)) * R ^ 2 / (k + 2) : ℝ) := by
  have hD := effectiveDomain_coe_add_sum (f := fun y : ∀ j, E j ↦ f (toLp 2 y)) hbot
  have hxk : ∀ k j, x k j ∈ effectiveDomain (g j) := fun k j ↦ by
    have := h.mem_effectiveDomain (by rw [hD]; exact fun j _ ↦ h0 j) k
    rw [hD] at this
    exact this j (mem_univ j)
  by_cases hz : ∀ j, z j ∈ effectiveDomain (g j)
  swap
  · have h1 : ofLp z ∉ effectiveDomain
        fun y : ∀ j, E j ↦ (f (toLp 2 y) : EReal) + ∑ j, g j (y j) := by
      rw [hD, mem_univ_pi]
      exact hz
    rw [ConvexAnalysis.mem_effectiveDomain, not_lt, top_le_iff] at h1
    simp only [toLp_ofLp] at h1
    rw [h1, EReal.top_add_coe]
    exact le_top
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  set a : ℕ → ℝ := fun k ↦
    f (x k) + ∑ j, (g j (x k j)).toReal - (f z + ∑ j, (g j (z j)).toReal) with ha
  have key := fun k ↦ altMin_estimates hf hf' hL0 hL hg hbot h h0 k hz (a := a) fun _ ↦ rfl
  have hp := mul_sub_one_nonneg p
  have hγ : 0 ≤ L * ((p : ℝ) * (p - 1)) * R ^ 2 := by positivity
  have h1 : a 1 ≤ L * ((p : ℝ) * (p - 1)) * R ^ 2 := by
    obtain ⟨S, -, -, -, h1⟩ := key 0
    have h2 : ‖x (0 + 1) - x 0‖ ≤ 2 * R := by
      have := norm_sub_le_norm_sub_add_norm_sub (x (0 + 1)) z (x 0)
      rw [norm_sub_rev z] at this
      linarith [hR 0, hR (0 + 1)]
    have h3 : 2 * √((p : ℝ) - 1) ≤ p * (p - 1) := by
      rcases p with _ | _ | q
      · simp [Real.sqrt_eq_zero_of_nonpos]
      · simp
      · have h4 : (0 : ℝ) ≤ q := q.cast_nonneg
        have h5 : √(((q + 1 + 1 : ℕ) : ℝ) - 1) ≤ q + 1 := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          push_cast
          nlinarith
        push_cast at h5 ⊢
        nlinarith
    calc a 1 ≤ L * (2 * R) * (√((p : ℝ) - 1) * R) := by
          refine h1.trans ?_
          gcongr
          exact hR _
      _ = L * (2 * √((p : ℝ) - 1)) * R ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h2 := le_div_of_sq_succ_le_mul_sub (a := fun k ↦ a (k + 1)) hγ h1 (fun k hk ↦ by
    obtain ⟨S, hS, hS1, hS2, -⟩ := key (k + 1)
    exact altMin_recursion (hR _) (norm_nonneg _) hS hS1 hS2 hk) k
  have h3 := coe_add_sum_eq_coe (f := fun y : ∀ j, E j ↦ f (toLp 2 y)) hbot (hxk (k + 1))
  have h4 := coe_add_sum_eq_coe (f := fun y : ∀ j, E j ↦ f (toLp 2 y)) hbot hz
  simp only [toLp_ofLp] at h3 h4
  rw [h3, h4, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [ha] at h2
  have h5 : 2 * (L * ((p : ℝ) * (p - 1)) * R ^ 2) / ((k : ℝ) + 2)
      = 2 * L * (p * (p - 1)) * R ^ 2 / (k + 2) := by ring
  linarith

/-- **The rate for `p` blocks with the distance to the set of minimizers** (variant of [Beck,
Theorem 14.11][Beck]): in `ConvexAnalysis.IsAltMinRun.apply_succ_le_add` let the comparison point
depend on the iterate: for each `k` there is a point `z` with `F z ≤ m` and `‖x (k + 1) - z‖ ≤ R`.
Then `F (x k) ≤ m + max ((1 / 2)^(k / 2) (F (x 0) - m)) (4 L p (p - 1) R² / (k + 2))`. With the
minimum `m`, the number `R` bounds the distances of the iterates to the set of minimizers, which can
be unbounded. -/
theorem IsAltMinRun.apply_le_add_max (hf : ConvexOn ℝ univ f)
    (hf' : ∀ y, HasGradientAt f (f' y) y) (hL0 : 0 < L)
    (hL : ∀ y z, ‖f' y - f' z‖ ≤ L * ‖y - z‖) (hg : ∀ j, ConvexFun (g j))
    (hbot : ∀ j y, ⊥ < g j y)
    (h : IsAltMinRun (fun y : ∀ j, E j ↦ (f (toLp 2 y) : EReal) + ∑ j, g j (y j))
      fun k ↦ ofLp (x k))
    (h0 : ∀ j, x 0 j ∈ effectiveDomain (g j)) {m : ℝ}
    (hR : ∀ k, ∃ z : PiLp 2 E, (f z : EReal) + ∑ j, g j (z j) ≤ m ∧ ‖x (k + 1) - z‖ ≤ R) (k : ℕ) :
    (f (x k) : EReal) + ∑ j, g j (x k j) ≤ (m + max ((1 / 2 : ℝ) ^ ((k : ℝ) / 2) *
      (((f (x 0) : EReal) + ∑ j, g j (x 0 j)).toReal - m))
      (4 * L * (p * (p - 1)) * R ^ 2 / (k + 2)) : ℝ) := by
  have hD := effectiveDomain_coe_add_sum (f := fun y : ∀ j, E j ↦ f (toLp 2 y)) hbot
  have hxk : ∀ k j, x k j ∈ effectiveDomain (g j) := fun k j ↦ by
    have := h.mem_effectiveDomain (by rw [hD]; exact fun j _ ↦ h0 j) k
    rw [hD] at this
    exact this j (mem_univ j)
  set a : ℕ → ℝ := fun k ↦ f (x k) + ∑ j, (g j (x k j)).toReal - m with ha
  have hco : ∀ k, (f (x k) : EReal) + ∑ j, g j (x k j)
      = ((f (x k) + ∑ j, (g j (x k j)).toReal : ℝ) : EReal) := fun k ↦
    coe_add_sum_eq_coe (f := fun y : ∀ j, E j ↦ f (toLp 2 y)) hbot (hxk k)
  have hanti : Antitone a := fun i j hij ↦ by
    have := h.antitone hij
    simp only [toLp_ofLp] at this
    rw [hco, hco, EReal.coe_le_coe_iff] at this
    simp only [ha]
    linarith
  have hp := mul_sub_one_nonneg p
  have h2 := le_max_of_sq_succ_le_mul_sub (γ := L * (p * (p - 1)) * R ^ 2) (by positivity)
    hanti (fun k hk ↦ by
      obtain ⟨z, hzm, hzR⟩ := hR k
      have hz : ∀ j, z j ∈ effectiveDomain (g j) := by
        have h1 : ofLp z ∈ effectiveDomain
            fun y : ∀ j, E j ↦ (f (toLp 2 y) : EReal) + ∑ j, g j (y j) :=
          hzm.trans_lt (EReal.coe_lt_top m)
        rw [hD] at h1
        exact fun j ↦ h1 j (mem_univ j)
      have h4 := coe_add_sum_eq_coe (f := fun y : ∀ j, E j ↦ f (toLp 2 y)) hbot hz
      simp only [toLp_ofLp] at h4
      rw [h4, EReal.coe_le_coe_iff] at hzm
      obtain ⟨S, hS, hS1, hS2, -⟩ := altMin_estimates hf hf' hL0 hL hg hbot h h0 k hz
        (a := fun k ↦ f (x k) + ∑ j, (g j (x k j)).toReal - (f z + ∑ j, (g j (z j)).toReal))
        fun _ ↦ rfl
      refine altMin_recursion hzR (norm_nonneg _) hS (hS1.trans_eq ?_) (le_trans ?_ hS2) hk
      · simp only [ha]
        ring
      · simp only [ha]
        linarith) k
  rw [hco k, hco 0, EReal.toReal_coe, EReal.coe_le_coe_iff]
  simp only [ha] at h2
  rw [show 4 * (L * ((p : ℝ) * (p - 1)) * R ^ 2) / ((k : ℝ) + 2)
    = 4 * L * (p * (p - 1)) * R ^ 2 / (k + 2) by ring] at h2
  linarith

end Hilbert

section TwoBlocks

/-! ### Two blocks -/

variable {E₁ E₂ : Type*}

/-- A run of **alternating minimization for two blocks**: `u (k + 1)` minimizes `F (·, v k)` and
`v (k + 1)` minimizes `F (u (k + 1), ·)`. It is the case `p = 2` of `ConvexAnalysis.IsAltMinRun`
(`ConvexAnalysis.isAltMinRun_fin_two_iff`), for a function of a pair. -/
def IsAltMinPairRun (F : E₁ × E₂ → EReal) (u : ℕ → E₁) (v : ℕ → E₂) : Prop :=
  ∀ k, IsMinOn (fun a ↦ F (a, v k)) univ (u (k + 1)) ∧
    IsMinOn (fun b ↦ F (u (k + 1), b)) univ (v (k + 1))

/-- Runs for two blocks are the case `p = 2` of runs for `p` blocks. -/
theorem isAltMinRun_fin_two_iff {E : Fin 2 → Type*} {F : E 0 × E 1 → EReal} {x : ℕ → ∀ j, E j} :
    IsAltMinRun (fun y ↦ F (y 0, y 1)) x ↔
      IsAltMinPairRun F (fun k ↦ x k 0) (fun k ↦ x k 1) := by
  simp [IsAltMinRun, IsAltMinPairRun, Fin.forall_fin_two, altMinIter]

/-- The values of a run for two blocks do not increase. -/
theorem IsAltMinPairRun.antitone {F : E₁ × E₂ → EReal} {u : ℕ → E₁} {v : ℕ → E₂}
    (h : IsAltMinPairRun F u v) : Antitone fun k ↦ F (u k, v k) :=
  antitone_nat_of_succ_le fun k ↦ (isMinOn_univ_iff.1 (h k).2 (v k)).trans
    (isMinOn_univ_iff.1 (h k).1 (u k))

/-- A run for two blocks without its first `n` steps is a run. For `n ≥ 1` its start is minimal in
the second block, since `v (k + 1)` minimizes `F (u (k + 1), ·)`. -/
theorem IsAltMinPairRun.shift {F : E₁ × E₂ → EReal} {u : ℕ → E₁} {v : ℕ → E₂}
    (h : IsAltMinPairRun F u v) (n : ℕ) :
    IsAltMinPairRun F (fun k ↦ u (k + n)) fun k ↦ v (k + n) := by
  intro k
  simpa only [Nat.add_right_comm] using h (k + n)

/-- **Constrained problems with two blocks**: sequences in `C` and `D` for which `u (k + 1)`
minimizes the real function `f (·, v k)` over `C` and `v (k + 1)` minimizes `f (u (k + 1), ·)` over
`D` are a run for `f + ι_C + ι_D`. -/
theorem isAltMinPairRun_coe_add_convexIndicator {f : E₁ × E₂ → ℝ} {C : Set E₁} {D : Set E₂}
    {u : ℕ → E₁} {v : ℕ → E₂} (hu : ∀ k, u k ∈ C) (hv : ∀ k, v k ∈ D)
    (h₁ : ∀ k, ∀ a ∈ C, f (u (k + 1), v k) ≤ f (a, v k))
    (h₂ : ∀ k, ∀ b ∈ D, f (u (k + 1), v (k + 1)) ≤ f (u (k + 1), b)) :
    IsAltMinPairRun (fun q ↦ (f q : EReal) + (convexIndicator C q.1 + convexIndicator D q.2))
      u v := by
  refine fun k ↦ ⟨isMinOn_univ_iff.2 fun a ↦ ?_, isMinOn_univ_iff.2 fun b ↦ ?_⟩
  · by_cases ha : a ∈ C
    · simpa [hu, hv, ha] using h₁ k a ha
    · simp [hv, ha]
  · by_cases hb : b ∈ D
    · simpa [hu, hv, hb] using h₂ k b hb
    · simp [hu, hb]

/-- **Runs for two blocks exist** if the block problems have solutions. The start `v 0` is a
minimizer for `u 0`, as the rate with the constant of the first block requires. -/
theorem exists_isAltMinPairRun {F : E₁ × E₂ → EReal}
    (h1 : ∀ b, (∃ a, F (a, b) < ⊤) → ∃ a, IsMinOn (fun a ↦ F (a, b)) univ a)
    (h2 : ∀ a, (∃ b, F (a, b) < ⊤) → ∃ b, IsMinOn (fun b ↦ F (a, b)) univ b)
    {a₀ : E₁} (h0 : ∃ b, F (a₀, b) < ⊤) :
    ∃ u v, u 0 = a₀ ∧ F (u 0, v 0) < ⊤ ∧ IsMinOn (fun b ↦ F (u 0, b)) univ (v 0) ∧
      IsAltMinPairRun F u v := by
  have step : ∀ q : E₁ × E₂, F q < ⊤ → ∃ q' : E₁ × E₂, F q' < ⊤ ∧
      IsMinOn (fun a ↦ F (a, q.2)) univ q'.1 ∧ IsMinOn (fun b ↦ F (q'.1, b)) univ q'.2 := by
    intro q hq
    obtain ⟨a, ha⟩ := h1 q.2 ⟨q.1, hq⟩
    have ha' : F (a, q.2) < ⊤ := (isMinOn_univ_iff.1 ha q.1).trans_lt hq
    obtain ⟨b, hb⟩ := h2 a ⟨q.2, ha'⟩
    exact ⟨(a, b), (isMinOn_univ_iff.1 hb q.2).trans_lt ha', ha, hb⟩
  choose! s hs using step
  obtain ⟨b₀, hb₀⟩ := h2 a₀ h0
  have hq₀ : F (a₀, b₀) < ⊤ := by
    obtain ⟨b, hb⟩ := h0
    exact (isMinOn_univ_iff.1 hb₀ b).trans_lt hb
  have hk : ∀ k, F (s^[k] (a₀, b₀)) < ⊤ := by
    intro k
    induction k with
    | zero => exact hq₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hs _ ih).1
  refine ⟨fun k ↦ (s^[k] (a₀, b₀)).1, fun k ↦ (s^[k] (a₀, b₀)).2, rfl, hq₀, hb₀, fun k ↦ ?_⟩
  simp only [Function.iterate_succ_apply']
  exact (hs _ (hk k)).2

variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {f : E₁ × E₂ → ℝ} {f' : E₁ × E₂ → E₁ × E₂ →L[ℝ] ℝ} {g₁ : E₁ → EReal} {g₂ : E₂ → EReal}

/-- One half step, for the block that is updated (`a` to `a'`, with the function `φ` of this block)
and the derivatives `ℓ₁`, `ℓ₂` of `f` in the two blocks at the point before the update. -/
private theorem altMin_half_step (hg₁ : ConvexFun g₁) (hbot : ∀ a, ⊥ < g₁ a) {φ : E₁ → ℝ}
    {φ' : E₁ → E₁ →L[ℝ] ℝ} {L R : ℝ} {a a' z₁ : E₁}
    (hφ : ∀ y ∈ effectiveDomain g₁, HasFDerivWithinAt φ (φ' y) (effectiveDomain g₁) y)
    (hL : ∀ y ∈ effectiveDomain g₁, ‖φ' y - φ' a‖ ≤ L * ‖y - a‖) (hL0 : 0 ≤ L)
    (ha : a ∈ effectiveDomain g₁) (hz : z₁ ∈ effectiveDomain g₁)
    (hmin : IsMinOn (fun y ↦ (φ y : EReal) + g₁ y) univ a') (hR : ‖a - z₁‖ ≤ R) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    φ a' + (g₁ a').toReal ≤ φ a + (g₁ a).toReal
      + θ * (φ' a (z₁ - a) + (g₁ z₁).toReal - (g₁ a).toReal) + θ ^ 2 / 2 * (L * R ^ 2) := by
  have hco : ∀ w ∈ effectiveDomain g₁, g₁ w = ((g₁ w).toReal : EReal) := fun w hw ↦
    (EReal.coe_toReal (ne_of_lt hw) (hbot w).ne').symm
  have hdc := hg₁.convex_effectiveDomain
  have hy : a + θ • (z₁ - a) ∈ effectiveDomain g₁ := hdc.add_smul_sub_mem ha hz hθ
  have hle : (φ a' : EReal) + g₁ a' ≤
      ((φ (a + θ • (z₁ - a)) + (g₁ (a + θ • (z₁ - a))).toReal : ℝ) : EReal) := by
    rw [EReal.coe_add, ← hco _ hy]
    exact isMinOn_univ_iff.1 hmin _
  have ha' : a' ∈ effectiveDomain g₁ := by
    by_contra h
    rw [mem_effectiveDomain, not_lt, top_le_iff] at h
    rw [h, EReal.coe_add_top, top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  rw [hco _ ha', ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have h1 := Convex.descent_lemma_fderiv hdc hφ hL ha hy
  have h2 := (hg₁.convexOn_toReal hdc subset_rfl fun y _ ↦ hbot y).2 ha hz
    (sub_nonneg.2 hθ.2) hθ.1 (by ring)
  rw [show (1 - θ) • a + θ • z₁ = a + θ • (z₁ - a) by module] at h2
  simp only [smul_eq_mul] at h2
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_sub_rev] at h1
  have h3 : ‖a - z₁‖ ^ 2 ≤ R ^ 2 := by gcongr
  have h4 : L / 2 * (θ ^ 2 * ‖a - z₁‖ ^ 2) ≤ L / 2 * (θ ^ 2 * R ^ 2) := by gcongr
  nlinarith

omit [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] in
/-- The value of `f + g₁ + g₂` in real numbers. -/
private theorem coe_pair_eq (hb₁ : ∀ a, ⊥ < g₁ a) (hb₂ : ∀ b, ⊥ < g₂ b) {a : E₁} {b : E₂}
    (ha : a ∈ effectiveDomain g₁) (hb : b ∈ effectiveDomain g₂) :
    (f (a, b) : EReal) + (g₁ a + g₂ b)
      = ((f (a, b) + ((g₁ a).toReal + (g₂ b).toReal) : ℝ) : EReal) := by
  rw [EReal.coe_add, EReal.coe_add, EReal.coe_toReal ha.ne (hb₁ a).ne',
    EReal.coe_toReal hb.ne (hb₂ b).ne']

omit [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] in
private theorem mem_of_pair_lt_top (hb₁ : ∀ a, ⊥ < g₁ a) (hb₂ : ∀ b, ⊥ < g₂ b) {a : E₁} {b : E₂}
    (h : (f (a, b) : EReal) + (g₁ a + g₂ b) < ⊤) :
    a ∈ effectiveDomain g₁ ∧ b ∈ effectiveDomain g₂ := by
  constructor <;> by_contra h1 <;> rw [mem_effectiveDomain, not_lt, top_le_iff] at h1
  · rw [h1, EReal.top_add_of_ne_bot (hb₂ b).ne', EReal.coe_add_top] at h
    exact h.false
  · rw [h1, EReal.add_top_of_ne_bot (hb₁ a).ne', EReal.coe_add_top] at h
    exact h.false

omit [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] in
/-- Optimality of the block `a` for the other block fixed, without the constant term. -/
private theorem isMinOn_pair_fst (hb₂ : ∀ b, ⊥ < g₂ b) {a : E₁} {b : E₂}
    (hb : b ∈ effectiveDomain g₂)
    (h : IsMinOn (fun a ↦ (f (a, b) : EReal) + (g₁ a + g₂ b)) univ a) :
    IsMinOn (fun a ↦ (f (a, b) : EReal) + g₁ a) univ a := by
  refine isMinOn_univ_iff.2 fun y ↦ ?_
  have h1 := isMinOn_univ_iff.1 h y
  simp only [← add_assoc] at h1
  rw [← EReal.coe_toReal hb.ne (hb₂ b).ne'] at h1
  exact (addOrderIso (g₂ b).toReal).le_iff_le.1 h1

omit [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] in
private theorem isMinOn_pair_snd (hb₁ : ∀ a, ⊥ < g₁ a) {a : E₁} {b : E₂}
    (ha : a ∈ effectiveDomain g₁)
    (h : IsMinOn (fun b ↦ (f (a, b) : EReal) + (g₁ a + g₂ b)) univ b) :
    IsMinOn (fun b ↦ (f (a, b) : EReal) + g₂ b) univ b := by
  refine isMinOn_univ_iff.2 fun y ↦ ?_
  have h1 := isMinOn_univ_iff.1 h y
  simp only [add_comm (g₁ a), ← add_assoc] at h1
  rw [← EReal.coe_toReal ha.ne (hb₁ a).ne'] at h1
  exact (addOrderIso (g₁ a).toReal).le_iff_le.1 h1

private theorem hasFDerivWithinAt_fst
    (hf' : ∀ q ∈ effectiveDomain g₁ ×ˢ effectiveDomain g₂,
      HasFDerivWithinAt f (f' q) (effectiveDomain g₁ ×ˢ effectiveDomain g₂) q) {a : E₁} {b : E₂}
    (ha : a ∈ effectiveDomain g₁) (hb : b ∈ effectiveDomain g₂) :
    HasFDerivWithinAt (fun a ↦ f (a, b)) ((f' (a, b)).comp (ContinuousLinearMap.inl ℝ E₁ E₂))
      (effectiveDomain g₁) a :=
  HasFDerivWithinAt.comp (t := effectiveDomain g₁ ×ˢ effectiveDomain g₂) a (hf' (a, b) ⟨ha, hb⟩)
    (hasFDerivAt_prodMk_left a b).hasFDerivWithinAt
    fun _ hy ↦ ⟨hy, hb⟩

private theorem hasFDerivWithinAt_snd
    (hf' : ∀ q ∈ effectiveDomain g₁ ×ˢ effectiveDomain g₂,
      HasFDerivWithinAt f (f' q) (effectiveDomain g₁ ×ˢ effectiveDomain g₂) q) {a : E₁} {b : E₂}
    (ha : a ∈ effectiveDomain g₁) (hb : b ∈ effectiveDomain g₂) :
    HasFDerivWithinAt (fun b ↦ f (a, b)) ((f' (a, b)).comp (ContinuousLinearMap.inr ℝ E₁ E₂))
      (effectiveDomain g₂) b :=
  HasFDerivWithinAt.comp (t := effectiveDomain g₁ ×ˢ effectiveDomain g₂) b (hf' (a, b) ⟨ha, hb⟩)
    (hasFDerivAt_prodMk_right a b).hasFDerivWithinAt
    fun _ hy ↦ ⟨ha, hy⟩

private theorem gradient_inequality_pair
    (hf : ConvexOn ℝ (effectiveDomain g₁ ×ˢ effectiveDomain g₂) f)
    (hf' : ∀ q ∈ effectiveDomain g₁ ×ˢ effectiveDomain g₂,
      HasFDerivWithinAt f (f' q) (effectiveDomain g₁ ×ˢ effectiveDomain g₂) q) {q z : E₁ × E₂}
    (hq : q ∈ effectiveDomain g₁ ×ˢ effectiveDomain g₂)
    (hz : z ∈ effectiveDomain g₁ ×ˢ effectiveDomain g₂) :
    f q + (f' q).comp (ContinuousLinearMap.inl ℝ E₁ E₂) (z.1 - q.1)
      + (f' q).comp (ContinuousLinearMap.inr ℝ E₁ E₂) (z.2 - q.2) ≤ f z := by
  have h1 := ConvexOn.add_hasLineDerivWithinAt_le hf hq hz
    ((hf' q hq).hasLineDerivWithinAt (z - q))
  have h2 : f' q (z - q) = f' q (z.1 - q.1, 0) + f' q (0, z.2 - q.2) := by
    rw [← map_add]
    congr 1
    simp [Prod.ext_iff]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  linarith

variable {u : ℕ → E₁} {v : ℕ → E₂} {L₁ L₂ R₁ R₂ m : ℝ}

/-- **The rate of alternating minimization for two blocks with the constant of the first block**
(part of [Beck, Theorem 14.15][Beck], with a better constant): let `f` be convex and differentiable
on the product of the domains of the convex functions `g₁`, `g₂`, on normed spaces, let the
derivative in the first block be `L₁`-Lipschitz in the first block, and let `(u, v)` be a run for
`f + g₁ + g₂` whose start `v 0` is a minimizer for `u 0`. If for every `k` there is a `z` with
`F z ≤ m` and `‖u k - z.1‖ ≤ R₁`, then `F (u (k + 1), v (k + 1)) ≤ m + 2 L₁ R₁² / (k + 4)`.

Nothing is assumed about the second block of the derivative or the distances in the second block. -/
theorem IsAltMinPairRun.apply_succ_le_add_fst
    (hf : ConvexOn ℝ (effectiveDomain g₁ ×ˢ effectiveDomain g₂) f)
    (hf' : ∀ q ∈ effectiveDomain g₁ ×ˢ effectiveDomain g₂,
      HasFDerivWithinAt f (f' q) (effectiveDomain g₁ ×ˢ effectiveDomain g₂) q)
    (hg₁ : ConvexFun g₁) (hg₂ : ConvexFun g₂) (hb₁ : ∀ a, ⊥ < g₁ a) (hb₂ : ∀ b, ⊥ < g₂ b)
    (hL0 : 0 ≤ L₁) (hL : ∀ a ∈ effectiveDomain g₁, ∀ a' ∈ effectiveDomain g₁,
      ∀ b ∈ effectiveDomain g₂, ‖(f' (a, b)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)
        - (f' (a', b)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)‖ ≤ L₁ * ‖a - a'‖)
    (h : IsAltMinPairRun (fun q ↦ (f q : EReal) + (g₁ q.1 + g₂ q.2)) u v)
    (h0 : u 0 ∈ effectiveDomain g₁ ∧ v 0 ∈ effectiveDomain g₂)
    (hv0 : IsMinOn (fun b ↦ (f (u 0, b) : EReal) + (g₁ (u 0) + g₂ b)) univ (v 0))
    (hR : ∀ k, ∃ z : E₁ × E₂, (f z : EReal) + (g₁ z.1 + g₂ z.2) ≤ m ∧ ‖u k - z.1‖ ≤ R₁) (k : ℕ) :
    (f (u (k + 1), v (k + 1)) : EReal) + (g₁ (u (k + 1)) + g₂ (v (k + 1))) ≤
      (m + 2 * (L₁ * R₁ ^ 2) / (k + 4) : ℝ) := by
  have hco₂ : ∀ b ∈ effectiveDomain g₂, g₂ b = ((g₂ b).toReal : EReal) := fun b hb ↦
    (EReal.coe_toReal hb.ne (hb₂ b).ne').symm
  have h00 : (f (u 0, v 0) : EReal) + (g₁ (u 0) + g₂ (v 0)) < ⊤ := by
    rw [coe_pair_eq hb₁ hb₂ h0.1 h0.2]
    exact EReal.coe_lt_top _
  have hD : ∀ k, u k ∈ effectiveDomain g₁ ∧ v k ∈ effectiveDomain g₂ := fun k ↦
    mem_of_pair_lt_top hb₁ hb₂ ((h.antitone (Nat.zero_le k)).trans_lt h00)
  have hv : ∀ k, IsMinOn (fun b ↦ (f (u k, b) : EReal) + (g₁ (u k) + g₂ b)) univ (v k) := by
    rintro (_ | k)
    exacts [hv0, (h k).2]
  set a : ℕ → ℝ := fun k ↦ f (u k, v k) + ((g₁ (u k)).toReal + (g₂ (v k)).toReal) - m with ha
  have key := le_div_of_forall_le_add_sq (a := a) (M := L₁ * R₁ ^ 2) (by positivity)
    (fun k θ hθ ↦ by
      obtain ⟨z, hzm, hzR⟩ := hR k
      have hz := mem_of_pair_lt_top (a := z.1) (b := z.2) hb₁ hb₂
        (hzm.trans_lt (EReal.coe_lt_top m))
      rw [show f z = f (z.1, z.2) from rfl, coe_pair_eq hb₁ hb₂ hz.1 hz.2,
        EReal.coe_le_coe_iff] at hzm
      have hmid : u (k + 1) ∈ effectiveDomain g₁ := (hD (k + 1)).1
      have h1 := altMin_half_step hg₁ hb₁
        (fun y hy ↦ hasFDerivWithinAt_fst hf' hy (hD k).2)
        (fun y hy ↦ hL y hy _ (hD k).1 _ (hD k).2)
        hL0 (hD k).1 hz.1 (isMinOn_pair_fst hb₂ (hD k).2 (h k).1) hzR hθ
      have h2 := le_add_of_isMinOn_coe_add hg₂ ⟨hb₂, _, (hD k).2⟩
        (hasFDerivWithinAt_snd hf' (hD k).1 (hD k).2) (isMinOn_pair_snd hb₁ (hD k).1 (hv k)) z.2
      rw [hco₂ _ (hD k).2, hco₂ _ hz.2, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
      have h3 := gradient_inequality_pair hf hf' (q := (u k, v k)) (z := z) (hD k) hz
      have h4 := isMinOn_univ_iff.1 (h k).2 (v k)
      simp only at h4
      rw [coe_pair_eq hb₁ hb₂ (hD (k + 1)).1 (hD (k + 1)).2, coe_pair_eq hb₁ hb₂ hmid (hD k).2,
        EReal.coe_le_coe_iff] at h4
      simp only [ha]
      simp only at h3
      have h5 := mul_le_mul_of_nonneg_left (show (f' (u k, v k)).comp
        (ContinuousLinearMap.inl ℝ E₁ E₂) (z.1 - u k) + (g₁ z.1).toReal - (g₁ (u k)).toReal ≤
        m - (f (u k, v k) + ((g₁ (u k)).toReal + (g₂ (v k)).toReal)) by
          have : f (z.1, z.2) = f z := rfl
          linarith) hθ.1
      linarith) k
  rw [coe_pair_eq hb₁ hb₂ (hD (k + 1)).1 (hD (k + 1)).2, EReal.coe_le_coe_iff]
  simp only [ha] at key
  linarith

/-- **The rate of alternating minimization for two blocks with the constant of the second block**
(part of [Beck, Theorem 14.15][Beck], with a better constant): as
`ConvexAnalysis.IsAltMinPairRun.apply_succ_le_add_fst`, with the derivative in the second block
`L₂`-Lipschitz in the second block and `‖v k - z.2‖ ≤ R₂`. Here `v 0` need not be a minimizer for
`u 0`. -/
theorem IsAltMinPairRun.apply_succ_le_add_snd
    (hf : ConvexOn ℝ (effectiveDomain g₁ ×ˢ effectiveDomain g₂) f)
    (hf' : ∀ q ∈ effectiveDomain g₁ ×ˢ effectiveDomain g₂,
      HasFDerivWithinAt f (f' q) (effectiveDomain g₁ ×ˢ effectiveDomain g₂) q)
    (hg₁ : ConvexFun g₁) (hg₂ : ConvexFun g₂) (hb₁ : ∀ a, ⊥ < g₁ a) (hb₂ : ∀ b, ⊥ < g₂ b)
    (hL0 : 0 ≤ L₂) (hL : ∀ a ∈ effectiveDomain g₁, ∀ b ∈ effectiveDomain g₂,
      ∀ b' ∈ effectiveDomain g₂, ‖(f' (a, b)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)
        - (f' (a, b')).comp (ContinuousLinearMap.inr ℝ E₁ E₂)‖ ≤ L₂ * ‖b - b'‖)
    (h : IsAltMinPairRun (fun q ↦ (f q : EReal) + (g₁ q.1 + g₂ q.2)) u v)
    (h0 : u 0 ∈ effectiveDomain g₁ ∧ v 0 ∈ effectiveDomain g₂)
    (hR : ∀ k, ∃ z : E₁ × E₂, (f z : EReal) + (g₁ z.1 + g₂ z.2) ≤ m ∧ ‖v k - z.2‖ ≤ R₂) (k : ℕ) :
    (f (u (k + 1), v (k + 1)) : EReal) + (g₁ (u (k + 1)) + g₂ (v (k + 1))) ≤
      (m + 2 * (L₂ * R₂ ^ 2) / (k + 4) : ℝ) := by
  have hco₁ : ∀ a ∈ effectiveDomain g₁, g₁ a = ((g₁ a).toReal : EReal) := fun a ha ↦
    (EReal.coe_toReal ha.ne (hb₁ a).ne').symm
  have h00 : (f (u 0, v 0) : EReal) + (g₁ (u 0) + g₂ (v 0)) < ⊤ := by
    rw [coe_pair_eq hb₁ hb₂ h0.1 h0.2]
    exact EReal.coe_lt_top _
  have hD : ∀ k, u k ∈ effectiveDomain g₁ ∧ v k ∈ effectiveDomain g₂ := fun k ↦
    mem_of_pair_lt_top hb₁ hb₂ ((h.antitone (Nat.zero_le k)).trans_lt h00)
  set a : ℕ → ℝ := fun k ↦ f (u k, v k) + ((g₁ (u k)).toReal + (g₂ (v k)).toReal) - m with ha
  have key := le_div_of_forall_le_add_sq (a := a) (M := L₂ * R₂ ^ 2) (by positivity)
    (fun k θ hθ ↦ by
      obtain ⟨z, hzm, hzR⟩ := hR k
      have hz := mem_of_pair_lt_top (a := z.1) (b := z.2) hb₁ hb₂
        (hzm.trans_lt (EReal.coe_lt_top m))
      rw [show f z = f (z.1, z.2) from rfl, coe_pair_eq hb₁ hb₂ hz.1 hz.2,
        EReal.coe_le_coe_iff] at hzm
      have hu : u (k + 1) ∈ effectiveDomain g₁ := (hD (k + 1)).1
      have h1 := altMin_half_step hg₂ hb₂
        (fun y hy ↦ hasFDerivWithinAt_snd hf' hu hy) (fun y hy ↦ hL _ hu y hy _ (hD k).2)
        hL0 (hD k).2 hz.2 (isMinOn_pair_snd hb₁ hu (h k).2) hzR hθ
      have h2 := le_add_of_isMinOn_coe_add hg₁ ⟨hb₁, _, hu⟩
        (hasFDerivWithinAt_fst hf' hu (hD k).2) (isMinOn_pair_fst hb₂ (hD k).2 (h k).1) z.1
      rw [hco₁ _ hu, hco₁ _ hz.1, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
      have h3 := gradient_inequality_pair hf hf' (q := (u (k + 1), v k)) (z := z) ⟨hu, (hD k).2⟩ hz
      have h4 := isMinOn_univ_iff.1 (h k).1 (u k)
      simp only at h4
      rw [coe_pair_eq hb₁ hb₂ hu (hD k).2, coe_pair_eq hb₁ hb₂ (hD k).1 (hD k).2,
        EReal.coe_le_coe_iff] at h4
      simp only [ha]
      simp only at h3
      have h5 := mul_le_mul_of_nonneg_left (show (f' (u (k + 1), v k)).comp
        (ContinuousLinearMap.inr ℝ E₁ E₂) (z.2 - v k) + (g₂ z.2).toReal - (g₂ (v k)).toReal ≤
        m - (f (u (k + 1), v k) + ((g₁ (u (k + 1))).toReal + (g₂ (v k)).toReal)) by
          have : f (z.1, z.2) = f z := rfl
          linarith) hθ.1
      have h6 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hθ.2)
      linarith) k
  rw [coe_pair_eq hb₁ hb₂ (hD (k + 1)).1 (hD (k + 1)).2, EReal.coe_le_coe_iff]
  simp only [ha] at key
  linarith

/-- **The `O(1 / k)` rate of alternating minimization for two blocks** [Beck, Theorem 14.15][Beck],
with a better constant and blockwise distances: let `f` be convex and differentiable on the product
of the domains of the convex functions `g₁`, `g₂`, on normed spaces, with derivatives in the block
`i` that are `Lᵢ`-Lipschitz in the block `i`, and let `(u, v)` be a run for `F = f + g₁ + g₂` whose
start `v 0` is a minimizer for `u 0`. If for every `k` there is a `z` with `F z ≤ m`,
`‖u k - z.1‖ ≤ R₁` and `‖v k - z.2‖ ≤ R₂`, then
`F (u (k + 1), v (k + 1)) ≤ m + 2 min (L₁ R₁²) (L₂ R₂²) / (k + 4)`.

[Beck] has for `k ≥ 2` and a bound `R` of the distances between the sublevel set and the set of
minimizers `max ((1 / 2)^((k - 1) / 2) (F (x 0) - F_opt)) (8 min L₁ L₂ R² / (k - 1))` for the `k`-th
iterate, in Euclidean spaces. Here `m` can be the minimum and `R₁`, `R₂` bounds for the distances to
minimizers that depend on `k`. The proof compares the exact step in one block with a step towards
`z`; it uses no gradient mapping.

[Beck] assumes the same about the start `v 0`. For a run from any other start, apply the theorem to
`h.shift 1` (`ConvexAnalysis.IsAltMinPairRun.shift`) with `(h 0).2` for `hv0`; this gives the bound
for the iterate `k + 2`. -/
theorem IsAltMinPairRun.apply_succ_le_add
    (hf : ConvexOn ℝ (effectiveDomain g₁ ×ˢ effectiveDomain g₂) f)
    (hf' : ∀ q ∈ effectiveDomain g₁ ×ˢ effectiveDomain g₂,
      HasFDerivWithinAt f (f' q) (effectiveDomain g₁ ×ˢ effectiveDomain g₂) q)
    (hg₁ : ConvexFun g₁) (hg₂ : ConvexFun g₂) (hb₁ : ∀ a, ⊥ < g₁ a) (hb₂ : ∀ b, ⊥ < g₂ b)
    (hL₁0 : 0 ≤ L₁) (hL₁ : ∀ a ∈ effectiveDomain g₁, ∀ a' ∈ effectiveDomain g₁,
      ∀ b ∈ effectiveDomain g₂, ‖(f' (a, b)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)
        - (f' (a', b)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)‖ ≤ L₁ * ‖a - a'‖)
    (hL₂0 : 0 ≤ L₂) (hL₂ : ∀ a ∈ effectiveDomain g₁, ∀ b ∈ effectiveDomain g₂,
      ∀ b' ∈ effectiveDomain g₂, ‖(f' (a, b)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)
        - (f' (a, b')).comp (ContinuousLinearMap.inr ℝ E₁ E₂)‖ ≤ L₂ * ‖b - b'‖)
    (h : IsAltMinPairRun (fun q ↦ (f q : EReal) + (g₁ q.1 + g₂ q.2)) u v)
    (h0 : u 0 ∈ effectiveDomain g₁ ∧ v 0 ∈ effectiveDomain g₂)
    (hv0 : IsMinOn (fun b ↦ (f (u 0, b) : EReal) + (g₁ (u 0) + g₂ b)) univ (v 0))
    (hR : ∀ k, ∃ z : E₁ × E₂, (f z : EReal) + (g₁ z.1 + g₂ z.2) ≤ m ∧ ‖u k - z.1‖ ≤ R₁ ∧
      ‖v k - z.2‖ ≤ R₂) (k : ℕ) :
    (f (u (k + 1), v (k + 1)) : EReal) + (g₁ (u (k + 1)) + g₂ (v (k + 1))) ≤
      (m + 2 * min (L₁ * R₁ ^ 2) (L₂ * R₂ ^ 2) / (k + 4) : ℝ) := by
  have h1 := h.apply_succ_le_add_fst hf hf' hg₁ hg₂ hb₁ hb₂ hL₁0 hL₁ h0 hv0
    (fun k ↦ (hR k).imp fun _ hz ↦ ⟨hz.1, hz.2.1⟩) k
  have h2 := h.apply_succ_le_add_snd hf hf' hg₁ hg₂ hb₁ hb₂ hL₂0 hL₂ h0
    (fun k ↦ (hR k).imp fun _ hz ↦ ⟨hz.1, hz.2.2⟩) k
  rcases min_choice (L₁ * R₁ ^ 2) (L₂ * R₂ ^ 2) with hm | hm <;> rw [hm]
  exacts [h1, h2]

/-- **Two-block least squares over convex sets** (special case of [Beck, Theorem 14.15][Beck], with
a better constant): let `C`, `D` be convex sets in normed spaces and `A`, `B` continuous linear
maps to an inner product space, and let `(u, v)` be a run of alternating minimization for
`½ ‖A a + B b - c‖²` over `C × D` whose start `v 0` is a minimizer over `D` for `u 0`. If for every
`k` there are `a ∈ C`, `b ∈ D` with value at most `m`, `‖u k - a‖ ≤ R₁` and `‖v k - b‖ ≤ R₂`, then
`½ ‖A u (k + 1) + B v (k + 1) - c‖² ≤ m + 2 min (‖A‖² R₁²) (‖B‖² R₂²) / (k + 4)`. -/
theorem altMin_half_norm_sq_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (A : E₁ →L[ℝ] G) (B : E₂ →L[ℝ] G) (c : G) {C : Set E₁} {D : Set E₂} (hC : Convex ℝ C)
    (hD : Convex ℝ D) (hu : ∀ k, u k ∈ C) (hv : ∀ k, v k ∈ D)
    (h₁ : ∀ k, ∀ a ∈ C, ‖A (u (k + 1)) + B (v k) - c‖ ≤ ‖A a + B (v k) - c‖)
    (h₂ : ∀ k, ∀ b ∈ D, ‖A (u k) + B (v k) - c‖ ≤ ‖A (u k) + B b - c‖)
    (hR : ∀ k, ∃ a ∈ C, ∃ b ∈ D, ‖A a + B b - c‖ ^ 2 / 2 ≤ m ∧ ‖u k - a‖ ≤ R₁ ∧ ‖v k - b‖ ≤ R₂)
    (k : ℕ) :
    ‖A (u (k + 1)) + B (v (k + 1)) - c‖ ^ 2 / 2 ≤
      m + 2 * min (‖A‖ ^ 2 * R₁ ^ 2) (‖B‖ ^ 2 * R₂ ^ 2) / (k + 4) := by
  set T : E₁ × E₂ →L[ℝ] G := A.coprod B with hT
  have hTa : ∀ q : E₁ × E₂, T q = A q.1 + B q.2 := fun q ↦ by simp [hT]
  set f : E₁ × E₂ → ℝ := fun q ↦ ‖A q.1 + B q.2 - c‖ ^ 2 / 2 with hf
  set f' : E₁ × E₂ → E₁ × E₂ →L[ℝ] ℝ := fun q ↦ (innerSL ℝ (A q.1 + B q.2 - c)).comp T with hf'
  have hder : ∀ q, HasFDerivAt f (f' q) q := fun q ↦ by
    have h1 := ((T.hasFDerivAt (x := q)).sub_const c).norm_sq.mul_const (1 / 2 : ℝ)
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    · ext w <;> simp [hf', hTa]
    · simp only [hf, hTa]
      ring
  have hconv : ConvexOn ℝ univ f := by
    have h1 : ConvexOn ℝ univ fun w : G ↦ ‖w - c‖ ^ 2 := by
      have := ((convexOn_norm (convex_univ (𝕜 := ℝ) (E := G))).translate_left (-c)).pow
        (fun _ _ ↦ norm_nonneg _) 2
      refine this.congr fun w _ ↦ ?_
      simp [sub_eq_add_neg]
    have h2 := (h1.comp_linearMap (T : E₁ × E₂ →ₗ[ℝ] G)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine h2.congr fun q _ ↦ ?_
    simp [hf, hTa]
    ring
  have hsq : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a ^ 2 / 2 ≤ b ^ 2 / 2 := fun ha h ↦ by gcongr
  have hrun : IsAltMinPairRun
      (fun q ↦ (f q : EReal) + (convexIndicator C q.1 + convexIndicator D q.2)) u v :=
    isAltMinPairRun_coe_add_convexIndicator hu hv (fun k a ha ↦ hsq (norm_nonneg _) (h₁ k a ha))
      fun k b hb ↦ hsq (norm_nonneg _) (h₂ (k + 1) b hb)
  have key := hrun.apply_succ_le_add (L₁ := ‖A‖ ^ 2) (L₂ := ‖B‖ ^ 2) (R₁ := R₁) (R₂ := R₂) (m := m)
    (hconv.subset (subset_univ _) (by simpa using hC.prod hD))
    (fun q _ ↦ (hder q).hasFDerivWithinAt) (convexFun_convexIndicator_iff.2 hC)
    (convexFun_convexIndicator_iff.2 hD) (fun _ ↦ (convexIndicator_ne_bot _ _).bot_lt)
    (fun _ ↦ (convexIndicator_ne_bot _ _).bot_lt) (by positivity) ?_ (by positivity) ?_
    (by simpa using ⟨hu 0, hv 0⟩) ?_ ?_ k
  · simp only [convexIndicator_of_mem (hu _), convexIndicator_of_mem (hv _), add_zero] at key
    exact EReal.coe_le_coe_iff.1 key
  · intro a _ a' _ b _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have h1 : ((f' (a, b)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)
        - (f' (a', b)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) w = ⟪A (a - a'), A w⟫_ℝ := by
      simp [hf', hTa, ← inner_sub_left]
    rw [h1]
    calc ‖⟪A (a - a'), A w⟫_ℝ‖ ≤ ‖A (a - a')‖ * ‖A w‖ := norm_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖a - a'‖) * (‖A‖ * ‖w‖) := by
        gcongr
        exacts [A.le_opNorm _, A.le_opNorm _]
      _ = _ := by ring
  · intro a _ b _ b' _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have h1 : ((f' (a, b)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)
        - (f' (a, b')).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) w = ⟪B (b - b'), B w⟫_ℝ := by
      simp [hf', hTa, ← inner_sub_left]
    rw [h1]
    calc ‖⟪B (b - b'), B w⟫_ℝ‖ ≤ ‖B (b - b')‖ * ‖B w‖ := norm_inner_le_norm _ _
      _ ≤ (‖B‖ * ‖b - b'‖) * (‖B‖ * ‖w‖) := by
        gcongr
        exacts [B.le_opNorm _, B.le_opNorm _]
      _ = _ := by ring
  · refine isMinOn_univ_iff.2 fun b ↦ ?_
    by_cases hb : b ∈ D
    · simpa [hu, hv, hb] using hsq (norm_nonneg _) (h₂ 0 b hb)
    · simp [hu, hb]
  · intro k
    obtain ⟨a, ha, b, hb, hm, hRa, hRb⟩ := hR k
    refine ⟨(a, b), ?_, hRa, hRb⟩
    simpa [ha, hb] using hm

end TwoBlocks

end ConvexAnalysis
