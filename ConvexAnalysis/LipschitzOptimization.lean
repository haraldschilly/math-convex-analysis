/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.BranchAndBound
public import Mathlib.Topology.Order.Lattice

/-!
# Univariate Lipschitz optimization: saw-tooth covers and Piyavskii's algorithm

The global minimization of a function `f` that is Lipschitz on an interval `[a, b]`, from its
values at finitely many points [HT, Section XI.1][HT]. The values at `x 0, …, x k` and a Lipschitz
constant `L` give the **saw-tooth cover** `F_k t = max_j (f (x j) - L |t - x j|)`, the least
`L`-Lipschitz function with these values and a minorant of `f`, and **Piyavskii's algorithm**
(Piyavskii 1972, rediscovered by Shubert 1972; [HT, Algorithm XI.3][HT]) evaluates `f` next at a
minimizer of `F_k`. This file proves the properties of saw-tooth covers, the convergence of
Piyavskii's algorithm with a bound on the number of steps until its stopping test holds, and the
one-step optimality of [HT, Proposition XI.1][HT] (under the standing assumption of the paragraph
before it, which the statement omits and without which it fails at the third point of Horst and
Tuy's own algorithm). [HT, Theorem XI.1][HT] (no algorithm minimizes every Lipschitz function
exactly with finitely many evaluations) is in `GlobalComplexity.lean`.

## Main definitions

* `ConvexAnalysis.sawtooth f L x k`: the saw-tooth cover of the points `x 0, …, x k`
  [HT, Section XI.1.1][HT], (7).
* `ConvexAnalysis.toothPoint f L y y'`, `ConvexAnalysis.toothValue f L y y'`: the downward peak
  `(y + y') / 2 + (f y - f y') / (2 L)` of the tooth on `[y, y']` and its value
  `(f y + f y') / 2 - L (y' - y) / 2`, (8) and (9) of [HT, Section XI.1.1][HT].
* `ConvexAnalysis.IsPiyavskiiRun f L a b x`: a run of Piyavskii's algorithm on `[a, b]`.
* `ConvexAnalysis.lipschitzInterpolants f L a b x k`: the functions that are `L`-Lipschitz on
  `[a, b]` and agree with `f` at `x 0, …, x k`, the class `Φ_k (f)` of
  [HT, Section XI.1.2][HT].

## Main statements

For `f` Lipschitz on `[a, b]` with constant `K` and the method's constant `L ≥ K`:

* `ConvexAnalysis.sawtooth_le`, `ConvexAnalysis.sawtooth_apply_eq`,
  `ConvexAnalysis.lipschitzWith_sawtooth`: the saw-tooth cover is an `L`-Lipschitz minorant of
  `f` that agrees with `f` at the points ([HT, Section XI.1.1][HT], (6), (7)).
* `ConvexAnalysis.sawtooth_eq_max`, `ConvexAnalysis.exists_eq_toothPoint_of_isMinOn`,
  `ConvexAnalysis.sawtooth_le_toothValue_of_isMinOn`: **the teeth**. Between neighbouring points
  the cover is the larger of two cones; if there are points on both sides of a minimizer `p` of
  the cover (for example once `a` and `b` are among the points), then `p` is the downward peak of
  the tooth around it, and the minimum of the cover is the least value of the teeth
  ([HT, Section XI.1.2][HT], (15), (16)).
* `ConvexAnalysis.toothPoint_sub_le`: the downward peak cuts a tooth into parts of length at most
  `(1 + K / L) / 2` times its length ([HT, Section XI.2.1][HT], (33)).

For a run `h : IsPiyavskiiRun f L a b x` with the lower bounds `min F_k = F_k (x (k + 1))` and the
incumbent values `ConvexAnalysis.BranchAndBound.incumbent f x k = min_{j ≤ k} f (x j)`:

* `ConvexAnalysis.exists_isPiyavskiiRun`: runs exist, from every starting point, for every `f`.
* `ConvexAnalysis.IsPiyavskiiRun.monotone_bound`, `ConvexAnalysis.IsPiyavskiiRun.bound_le`,
  `ConvexAnalysis.IsPiyavskiiRun.bound_le_incumbent`: the lower bounds increase and stay below
  `min f`, which is at most the incumbent value;
  `ConvexAnalysis.IsPiyavskiiRun.incumbent_le_add_of_sub_le`: the stopping test certifies an
  `ε`-optimal incumbent.
* `ConvexAnalysis.IsPiyavskiiRun.exists_incumbent_sub_bound_le`: **an iteration bound**: the
  stopping test `incumbent - min F_k ≤ ε` of [HT, Algorithm XI.3][HT] holds at some
  `k ≤ ⌊L (b - a) / ε⌋₊`, for every `f`.
* `ConvexAnalysis.IsPiyavskiiRun.tendsto_bound`, `ConvexAnalysis.IsPiyavskiiRun.tendsto_incumbent`,
  `ConvexAnalysis.IsPiyavskiiRun.exists_isMinOn_and_tendsto`,
  `ConvexAnalysis.IsPiyavskiiRun.isMinOn_of_mapClusterPt_of_incumbent`: **convergence**
  ([HT, Proposition XI.2][HT]): the lower bounds increase and the incumbent values decrease to
  `min f`, and every cluster point of incumbent points is a global minimizer;
  `ConvexAnalysis.IsPiyavskiiRun.isMinOn_of_mapClusterPt`: so is every cluster point of the
  evaluation points, a stronger statement.
* `ConvexAnalysis.IsPiyavskiiRun.mapClusterPt_of_isMinOn`: for `L > K`, **every global minimizer
  is a cluster point** of the evaluation points;
  `ConvexAnalysis.exists_isPiyavskiiRun_not_mapClusterPt` shows that `L > K` is needed for runs
  that continue after the gap has closed.
* `ConvexAnalysis.exists_error_le_of_isMinOn`, `ConvexAnalysis.IsPiyavskiiRun.exists_error_le`:
  **one-step optimality** ([HT, Proposition XI.1][HT]) when the minimizer of the cover lies
  between two points, in particular along a run once `a` and `b` have been evaluated;
  `ConvexAnalysis.not_oneStepOptimal_third_point`: without this assumption the statement fails at
  the third point of Horst and Tuy's algorithm.

## Implementation notes

* Setting. `f : ℝ → ℝ` is Lipschitz on `Icc a b` with a constant `K : ℝ≥0`
  (`LipschitzOnWith`), and the method uses `L : ℝ` with `K ≤ L`; Horst and Tuy use the constant
  of `f` itself, and after [HT, Proposition XI.2][HT] any `L' > L` (their `L` is `K` here). Points
  are indexed from `0`: `x 0` is the `x¹` of Horst and Tuy, and the cover `sawtooth f L x k` of
  `x 0, …, x k` is their `F_{k+1}`. The incumbent value is the one of `BranchAndBound.lean`. The
  constant of the cover and of runs is real, since no sign is needed for the iteration bound; the
  class `ConvexAnalysis.lipschitzInterpolants` and the one-step results take `L : ℝ≥0`, the type
  of the constant of `LipschitzOnWith`, and use the run with its coercion to `ℝ`.
* Runs. A run may start anywhere in `[a, b]` (Horst and Tuy start at the midpoint), does not stop,
  and breaks ties in the minimization of the cover arbitrarily. Horst and Tuy stop when the
  incumbent value is within `ε` of the minimum of the cover. That this happens follows from
  [HT, Proposition XI.2][HT], but they give no bound on the number of iterations;
  `ConvexAnalysis.IsPiyavskiiRun.exists_incumbent_sub_bound_le` gives the bound
  `⌊L (b - a) / ε⌋₊ + 1` on the number of evaluations, for every `f`, about twice the number
  `⌈L (b - a) / (2 ε)⌉` of the passive grid (4) of [HT, Section XI.1.1][HT]. The bound is not
  claimed to be optimal. A computable version on sorted lists is left out: real arithmetic is not
  executable, and the predicate covers every way of breaking ties.
* Direct proofs instead of branch and bound. Horst and Tuy prove [HT, Proposition XI.2][HT] by
  reading Piyavskii's algorithm as a branch and bound method whose partition sets are the teeth
  ([HT, Section XI.2.1][HT]) and checking the hypotheses of [HT, Theorem IV.3][HT]. As an
  instance of `ConvexAnalysis.BranchAndBound.IsRun` this would need the teeth as a fixed tree of
  nodes (possible, since the cut point of a tooth depends only on `f`, `L` and its endpoints), a
  root split first at the starting point, the partitions as finite sets of nodes, and a proof of
  consistency. The direct proofs are shorter and give more. They rest on one inequality,
  `ConvexAnalysis.incumbent_sub_sawtooth_le`: the gap between the incumbent value and the cover
  at the new point is at most `L` times the distance of the new point to every earlier one. So
  while the stopping test fails, the points are `ε / L`-separated, which bounds their number
  (the iteration bound, hence the convergence of the gap), and two points close to a cluster
  point make it a minimizer. The general theory gives neither the iteration bound nor the
  converse statement for `L > K`, and needs no exhaustiveness here; the exhaustiveness factor
  (33) of Horst and Tuy is `ConvexAnalysis.toothPoint_sub_le`.
* Cluster points. [HT, Proposition XI.2][HT] speaks of the accumulation points of the current
  iteration points `xᵏ` of (24), points with the incumbent value
  (`ConvexAnalysis.IsPiyavskiiRun.isMinOn_of_mapClusterPt_of_incumbent`); its proof works with the
  evaluation points, and `ConvexAnalysis.IsPiyavskiiRun.isMinOn_of_mapClusterPt` states the
  result for them. The converse for `L > K` is not stated by Horst and Tuy; no novelty is
  claimed for it. For `L = K` a run may stay at an optimal point forever
  (`ConvexAnalysis.exists_isPiyavskiiRun_not_mapClusterPt`); Horst and Tuy's algorithm stops
  there, since the gap is `0`.
* One-step optimality. [HT, Proposition XI.1][HT] (p. 615) states that Piyavskii's point
  minimizes the worst-case error `Δ_k = sup_φ (min_j φ (x j) - min φ)` over the class `Φ_{k-1}`
  (17), (18). The statement here avoids suprema: every pair of a function `φ ∈ Φ` and a point
  `t` with error `min_j φ (x j) ⊓ φ p - φ t` after the evaluation at `p` is matched by a pair
  `ψ ∈ Φ`, `s` with at least this error after an evaluation at any other `y`; the comparison
  point need not lie in `[a, b]`. The adversary `ψ` is the saw-tooth cover with one more cone at
  `y`. The paragraph before the proposition (p. 614) assumes that `a` and `b` are among the
  points for `k ≥ 3` (the remark on p. 613 that the second and third points are `a` and `b` holds
  up to ties: after `x¹ = (a + b) / 2` and `x² = a`, the cover is also minimal inside `(a, x¹)`
  if `f a = f x¹ - L (x¹ - a)`), and the proof (pp. 615–616) uses evaluated points on both sides
  of the minimizer of the cover; the proposition does not repeat this assumption. Without it the
  statement fails at the third point of Algorithm XI.3, a step of Horst and Tuy's own algorithm:
  after `x¹ = (a + b) / 2` and `x² = a`, the minimizer of the cover can be `b`, which has no point
  on its right (`ConvexAnalysis.not_oneStepOptimal_third_point`: for `f t = |t - 1/2|` on
  `[0, 1]` and `L = 1`, `Δ = 1/4` at Piyavskii's point `1`, and `Δ ≤ 1/6` at `5/6`). This is
  known in substance: Sukharev's one-step optimal rule
  ([Sukharev, Chapter 4, Subsection 4.2][Sukharev1992], pp. 172–173) takes, at an unevaluated end
  gap, a point inside the gap (here `5/6`), and coincides from the third step on with the
  polygonal method started at the endpoint `x₁ = 0` (his (4.11)), not with Piyavskii's rule as
  such. With points on both sides of the
  minimizer, as from the fourth point on, the statement holds
  (`ConvexAnalysis.exists_error_le_of_isMinOn`). The second point, where every choice has the
  same worst-case error, is not formalized.
* No finite exact algorithm. [HT, Theorem XI.1][HT] is
  `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_lt_output` and, for a number of evaluations
  chosen by a stopping rule, `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_lt_output_find`, in
  `GlobalComplexity.lean`, for `[0, 1]ⁿ` (`n = 1` is the interval `[0, 1]`; an interval `[a, b]`
  is an affine change of variables, not carried out). Like Horst and Tuy's definition (1), they
  assume `L > 0`; for `L = 0` the class consists of the constants. The proof of Horst and Tuy
  (p. 605) lowers `f` between the answer `x*` and its left neighbour `xʲ` (the right one only if
  there is no left one) under the condition `f (x*) > f (xʲ) - L (xʲ - x*)`, which can never hold
  for `xʲ < x*`; `x* - xʲ` is meant. The intended condition fails when `f` falls with slope `L`
  from `xʲ` to `x*`, so the proof needs a suitable `f`, for example a constant one.
* Left out: the reference cover and Evtushenko's method (Algorithms XI.1, XI.2), for which Horst
  and Tuy give no theorem; Strongin's estimates of `L`; the multivariate extension (13'), (14'),
  which Horst and Tuy do not pursue (the Lipschitz branch and bound method on boxes of
  `BranchAndBound.lean` covers the multivariate case).
* Mathlib (master, searched 2026-12-10 for Piyavskii, Shubert, saw-tooth, sawtooth, Lipschitz
  global optimization) has no Lipschitz global optimization, and no open pull request proposes
  it; optlib has none, and ReasBook (all branches) has none (its formalization of Nesterov's book
  has the uniform grid method only, which `GlobalComplexity.lean` covers).

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer,
  1996, Chapter XI: Section XI.1 ((4), (6)–(9), Algorithm XI.3, (15)–(18), Proposition XI.1)
  and Section XI.2.1 ((22)–(26), Proposition XI.2, (33), (34)); Theorem XI.1 is in
  `GlobalComplexity.lean`.
* [S. A. Piyavskii, *An algorithm for finding the absolute extremum of a function*][Piyavskii1972],
  USSR Comput. Math. Math. Phys. 12 (1972), 57–67.
* [B. O. Shubert, *A sequential method seeking the global maximum of a function*][Shubert1972], SIAM
  J. Numer. Anal. 9 (1972), 379–388.
* [A. G. Sukharev, *Minimax Models in the Theory of Numerical Methods*][Sukharev1992], Kluwer,
  1992, Chapter 4, Subsection 4.2.

## Tags

Lipschitz optimization, global optimization, Piyavskii's algorithm, Shubert's algorithm,
saw-tooth cover, univariate, one-step optimality, branch and bound
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace ConvexAnalysis

open BranchAndBound (incumbent incumbent_le exists_le_and_apply_eq_incumbent antitone_incumbent)

/-! ### Saw-tooth covers -/

section Sawtooth

variable {f g : ℝ → ℝ} {L : ℝ} {x y : ℕ → ℝ} {k : ℕ} {t s : ℝ}

/-- The **saw-tooth cover** `F_k t = max_{j ≤ k} (f (x j) - L |t - x j|)` of `f` built from the
values at the points `x 0, …, x k` [HT, Section XI.1.1][HT], (7). It lies below every
`L`-Lipschitz function with these values (`ConvexAnalysis.sawtooth_le_of_eq`), and if `f` is
`L`-Lipschitz it is one of them, a minorant of `f`. -/
noncomputable def sawtooth (f : ℝ → ℝ) (L : ℝ) (x : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun j ↦ f (x j) - L * |t - x j|

/-- Every cone `f (x j) - L |t - x j|`, `j ≤ k`, lies below the saw-tooth cover. -/
theorem sub_mul_abs_le_sawtooth {j : ℕ} (hj : j ≤ k) :
    f (x j) - L * |t - x j| ≤ sawtooth f L x k t :=
  Finset.le_sup' (fun j ↦ f (x j) - L * |t - x j|) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- The saw-tooth cover is at most `c` iff each of its cones is. -/
theorem sawtooth_le_iff {c : ℝ} :
    sawtooth f L x k t ≤ c ↔ ∀ j ≤ k, f (x j) - L * |t - x j| ≤ c := by
  simp [sawtooth, Finset.sup'_le_iff]

/-- The saw-tooth cover is attained by one of its cones. -/
theorem exists_eq_sawtooth (f : ℝ → ℝ) (L : ℝ) (x : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    ∃ j ≤ k, sawtooth f L x k t = f (x j) - L * |t - x j| := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    fun j ↦ f (x j) - L * |t - x j|
  exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), h⟩

/-- The first saw-tooth cover is a single cone. -/
theorem sawtooth_zero : sawtooth f L x 0 t = f (x 0) - L * |t - x 0| :=
  le_antisymm (sawtooth_le_iff.2 fun _ hj ↦ by rw [Nat.le_zero.1 hj])
    (sub_mul_abs_le_sawtooth le_rfl)

/-- A new point adds one cone to the saw-tooth cover. -/
theorem sawtooth_succ :
    sawtooth f L x (k + 1) t = max (sawtooth f L x k t) (f (x (k + 1)) - L * |t - x (k + 1)|) := by
  refine le_antisymm (sawtooth_le_iff.2 fun j hj ↦ ?_) (max_le ?_ (sub_mul_abs_le_sawtooth le_rfl))
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj | rfl
    · exact (sub_mul_abs_le_sawtooth (Nat.lt_succ_iff.1 hj)).trans (le_max_left _ _)
    · exact le_max_right _ _
  · exact sawtooth_le_iff.2 fun _ hj ↦ sub_mul_abs_le_sawtooth (hj.trans k.le_succ)

/-- The saw-tooth covers increase with the number of points. -/
theorem sawtooth_mono {m : ℕ} (hkm : k ≤ m) : sawtooth f L x k t ≤ sawtooth f L x m t :=
  sawtooth_le_iff.2 fun _ hj ↦ sub_mul_abs_le_sawtooth (hj.trans hkm)

/-- The saw-tooth cover depends only on the points `x 0, …, x k` and the values there. -/
theorem sawtooth_congr (h : ∀ j ≤ k, x j = y j) (hf : ∀ j ≤ k, f (x j) = g (y j)) :
    sawtooth f L x k = sawtooth g L y k := by
  funext t
  refine Finset.sup'_congr _ rfl fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [hf j hj', h j hj']

/-- Reflection `t ↦ -t` of the saw-tooth cover. -/
theorem sawtooth_neg :
    sawtooth (fun t ↦ f (-t)) L (fun n ↦ -x n) k t = sawtooth f L x k (-t) := by
  refine Finset.sup'_congr _ rfl fun j _ ↦ ?_
  have : -t - x j = -(t - -x j) := by ring
  simp only [neg_neg, this, abs_neg]

/-- The saw-tooth cover is `L`-Lipschitz, in the form of a one-sided bound. -/
theorem sawtooth_le_add (hL : 0 ≤ L) (t s : ℝ) :
    sawtooth f L x k t ≤ sawtooth f L x k s + L * |t - s| :=
  sawtooth_le_iff.2 fun j hj ↦ by
    have h1 := sub_mul_abs_le_sawtooth (f := f) (L := L) (x := x) (t := s) hj
    have h2 : |s - x j| ≤ |t - s| + |t - x j| := by
      have := abs_sub_le s t (x j); rwa [abs_sub_comm s t] at this
    nlinarith [mul_le_mul_of_nonneg_left h2 hL]

/-- For `L ≥ 0`, the saw-tooth cover is `L`-Lipschitz, whatever `f` is. -/
theorem lipschitzWith_sawtooth (hL : 0 ≤ L) :
    LipschitzWith ⟨L, hL⟩ (sawtooth f L x k) :=
  LipschitzWith.of_le_add_mul _ fun t s ↦ by
    rw [Real.dist_eq]; exact sawtooth_le_add (f := f) (x := x) (k := k) hL t s

/-- The saw-tooth cover is continuous, for every `L` and every `f`. -/
theorem continuous_sawtooth : Continuous (sawtooth f L x k) :=
  Continuous.finset_sup'_apply _ fun _ _ ↦ continuous_const.sub
    (continuous_const.mul ((continuous_id.sub continuous_const).abs))

/-- The saw-tooth cover of a `K`-Lipschitz function with `K ≤ L` is a **minorant**: (6) of
[HT, Section XI.1.1][HT]. -/
theorem sawtooth_le {K : ℝ≥0} {D : Set ℝ} (hf : LipschitzOnWith K f D) (hKL : (K : ℝ) ≤ L)
    (hx : ∀ j ≤ k, x j ∈ D) (ht : t ∈ D) : sawtooth f L x k t ≤ f t :=
  sawtooth_le_iff.2 fun j hj ↦ by
    have h1 := hf.dist_le_mul t ht (x j) (hx j hj)
    rw [Real.dist_eq, Real.dist_eq] at h1
    have h2 : f (x j) - f t ≤ |f t - f (x j)| := by rw [abs_sub_comm]; exact le_abs_self _
    have h3 : (K : ℝ) * |t - x j| ≤ L * |t - x j| := mul_le_mul_of_nonneg_right hKL (abs_nonneg _)
    linarith

/-- The saw-tooth cover lies below every `K`-Lipschitz function `g`, `K ≤ L`, with the same values
at the points: it is the least `L`-Lipschitz function with these values. -/
theorem sawtooth_le_of_eq {K : ℝ≥0} {D : Set ℝ} (hg : LipschitzOnWith K g D) (hKL : (K : ℝ) ≤ L)
    (hx : ∀ j ≤ k, x j ∈ D) (hgf : ∀ j ≤ k, g (x j) = f (x j)) (ht : t ∈ D) :
    sawtooth f L x k t ≤ g t := by
  rw [sawtooth_congr (g := g) (y := x) (fun _ _ ↦ rfl) fun j hj ↦ (hgf j hj).symm]
  exact sawtooth_le hg hKL hx ht

/-- The saw-tooth cover of a `K`-Lipschitz function with `K ≤ L` agrees with `f` at the points
`x j`, `j ≤ k`. -/
theorem sawtooth_apply_eq {K : ℝ≥0} {D : Set ℝ} (hf : LipschitzOnWith K f D) (hKL : (K : ℝ) ≤ L)
    (hx : ∀ j ≤ k, x j ∈ D) {j : ℕ} (hj : j ≤ k) : sawtooth f L x k (x j) = f (x j) :=
  le_antisymm (sawtooth_le hf hKL hx (hx j hj))
    (by simpa using sub_mul_abs_le_sawtooth (f := f) (L := L) (x := x) (t := x j) hj)

/-- The incumbent value exceeds the saw-tooth cover at `t` by at most `L` times the distance from
`t` to every point `x i`, `i ≤ k`. -/
theorem incumbent_sub_sawtooth_le {i : ℕ} (hi : i ≤ k) (t : ℝ) :
    incumbent f x k - sawtooth f L x k t ≤ L * |t - x i| := by
  have h1 := sub_mul_abs_le_sawtooth (f := f) (L := L) (x := x) (t := t) hi
  have h2 := incumbent_le (f := f) (x := x) hi
  linarith

end Sawtooth

/-! ### Teeth -/

section Tooth

variable {f : ℝ → ℝ} {L : ℝ} {x : ℕ → ℝ} {k : ℕ} {t : ℝ}

/-- The **downward peak** `(y + y') / 2 + (f y - f y') / (2 L)` of the tooth on `[y, y']`
[HT, Section XI.1.1][HT], (8): the crossing point of the cones `f y - L (t - y)` and
`f y' - L (y' - t)`. -/
noncomputable def toothPoint (f : ℝ → ℝ) (L y y' : ℝ) : ℝ :=
  (y + y') / 2 + (f y - f y') / (2 * L)

/-- The **value of the tooth** on `[y, y']`, `(f y + f y') / 2 - L (y' - y) / 2`
[HT, Section XI.1.1][HT], (9): the least value of the saw-tooth cover between two neighbouring
points, and the lower bound (22) of [HT, Section XI.2.1][HT]. -/
noncomputable def toothValue (f : ℝ → ℝ) (L y y' : ℝ) : ℝ :=
  (f y + f y') / 2 - L * (y' - y) / 2

/-- The larger of the two cones of a tooth is at least the value of the tooth, at every `t`. -/
theorem toothValue_le_max (f : ℝ → ℝ) (L y y' t : ℝ) :
    toothValue f L y y' ≤ max (f y - L * (t - y)) (f y' - L * (y' - t)) := by
  unfold toothValue
  have := le_max_left (f y - L * (t - y)) (f y' - L * (y' - t))
  have := le_max_right (f y - L * (t - y)) (f y' - L * (y' - t))
  linarith

/-- At the downward peak, both cones of a tooth take the value of the tooth. -/
theorem sub_mul_toothPoint_eq (hL : L ≠ 0) (y y' : ℝ) :
    f y - L * (toothPoint f L y y' - y) = toothValue f L y y' ∧
      f y' - L * (y' - toothPoint f L y y') = toothValue f L y y' := by
  unfold toothPoint toothValue
  constructor <;> field_simp <;> ring

/-- At the downward peak, the larger of the two cones of a tooth is the value of the tooth. -/
theorem max_toothPoint (hL : L ≠ 0) (y y' : ℝ) :
    max (f y - L * (toothPoint f L y y' - y)) (f y' - L * (y' - toothPoint f L y y')) =
      toothValue f L y y' := by
  rw [(sub_mul_toothPoint_eq hL y y').1, (sub_mul_toothPoint_eq hL y y').2, max_self]

/-- The downward peak lies in `[y, y']` if the slope of `f` between `y` and `y'` is at most `L`
in absolute value. -/
theorem toothPoint_mem_Icc (hL : 0 < L) {y y' : ℝ} (h : |f y - f y'| ≤ L * (y' - y)) :
    toothPoint f L y y' ∈ Icc y y' := by
  have hd : 2 * L * ((f y - f y') / (2 * L)) = f y - f y' := by field_simp
  rw [abs_le] at h
  unfold toothPoint
  constructor <;> nlinarith

/-- **Shrinking of the teeth** ([HT, Section XI.2.1][HT], (33)): if `f` is `K`-Lipschitz between
`y` and `y'` and the method uses `L > 0`, both parts of `[y, y']` cut at the downward peak have
length at most `(1 + K / L) / 2 · (y' - y)`; for `L > K` the factor is less than `1`, so the
subdivision of Piyavskii's algorithm is exhaustive. -/
theorem toothPoint_sub_le {K : ℝ} (hL : 0 < L) {y y' : ℝ} (h : |f y - f y'| ≤ K * (y' - y)) :
    max (y' - toothPoint f L y y') (toothPoint f L y y' - y) ≤ (1 + K / L) / 2 * (y' - y) := by
  have hd : |(f y - f y') / (2 * L)| ≤ K / L * (y' - y) / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * L), div_le_iff₀ (by positivity)]
    have : K / L * (y' - y) / 2 * (2 * L) = K * (y' - y) := by field_simp
    linarith
  rw [abs_le] at hd
  unfold toothPoint
  refine max_le ?_ ?_ <;> nlinarith

/-- The slope of a `K`-Lipschitz function between two points is at most `L ≥ K`. -/
theorem abs_sub_le_of_lipschitzOnWith {K : ℝ≥0} {D : Set ℝ} (hf : LipschitzOnWith K f D)
    (hKL : (K : ℝ) ≤ L) {u v : ℝ} (hu : u ∈ D) (hv : v ∈ D) (huv : u ≤ v) :
    |f u - f v| ≤ L * (v - u) := by
  have := hf.dist_le_mul u hu v hv
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 huv), neg_sub] at this
  nlinarith [mul_le_mul_of_nonneg_right hKL (sub_nonneg.2 huv)]

/-- **The saw-tooth cover on a tooth**: between two points `x i ≤ x i'` with no point `x j`
strictly between them, the saw-tooth cover of a `K`-Lipschitz `f`, `K ≤ L`, is the larger of the
two cones from `x i` and `x i'`. -/
theorem sawtooth_eq_max {K : ℝ≥0} {D : Set ℝ} (hf : LipschitzOnWith K f D) (hKL : (K : ℝ) ≤ L)
    (hx : ∀ j ≤ k, x j ∈ D) {i i' : ℕ} (hi : i ≤ k) (hi' : i' ≤ k) (hti : x i ≤ t)
    (hti' : t ≤ x i') (hgap : ∀ j ≤ k, x j ∉ Ioo (x i) (x i')) :
    sawtooth f L x k t = max (f (x i) - L * (t - x i)) (f (x i') - L * (x i' - t)) := by
  refine le_antisymm (sawtooth_le_iff.2 fun j hj ↦ ?_) (max_le ?_ ?_)
  · have hlip : ∀ u ∈ D, ∀ v ∈ D, f u ≤ f v + K * |u - v| := fun u hu v hv ↦ by
      have := hf.dist_le_mul u hu v hv
      rw [Real.dist_eq, Real.dist_eq] at this
      linarith [le_abs_self (f u - f v)]
    rcases le_or_gt (x j) (x i) with h | h
    · refine le_max_of_le_left ?_
      have h1 := hlip _ (hx j hj) _ (hx i hi)
      have e1 : |t - x j| = t - x j := abs_of_nonneg (by linarith)
      have e2 : |x j - x i| = x i - x j := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [e1]
      rw [e2] at h1
      nlinarith [mul_le_mul_of_nonneg_right hKL (by linarith : (0 : ℝ) ≤ x i - x j)]
    · have h' : x i' ≤ x j := by
        by_contra! h'
        exact hgap j hj ⟨h, h'⟩
      refine le_max_of_le_right ?_
      have h1 := hlip _ (hx j hj) _ (hx i' hi')
      have e1 : |t - x j| = x j - t := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      have e2 : |x j - x i'| = x j - x i' := abs_of_nonneg (by linarith)
      rw [e1]
      rw [e2] at h1
      nlinarith [mul_le_mul_of_nonneg_right hKL (by linarith : (0 : ℝ) ≤ x j - x i')]
  · have := sub_mul_abs_le_sawtooth (f := f) (L := L) (x := x) (t := t) hi
    rwa [abs_of_nonneg (sub_nonneg.2 hti)] at this
  · have := sub_mul_abs_le_sawtooth (f := f) (L := L) (x := x) (t := t) hi'
    rwa [abs_of_nonpos (sub_nonpos.2 hti'), neg_sub] at this

/-- Neighbouring points around `t`: if some `x i ≤ t` and some `x i' ≥ t`, `i, i' ≤ k`, there are
such `i, i'` with no point `x j`, `j ≤ k`, strictly between `x i` and `x i'`. -/
theorem exists_bracket (hl : ∃ i ≤ k, x i ≤ t) (hr : ∃ i ≤ k, t ≤ x i) :
    ∃ i ≤ k, ∃ i' ≤ k, x i ≤ t ∧ t ≤ x i' ∧ ∀ j ≤ k, x j ∉ Ioo (x i) (x i') := by
  classical
  obtain ⟨i₀, hi₀, hti₀⟩ := hl
  obtain ⟨i₁, hi₁, hti₁⟩ := hr
  obtain ⟨i, hiS, himax⟩ := ((Finset.range (k + 1)).filter fun j ↦ x j ≤ t).exists_max_image x
    ⟨i₀, by simp [Nat.lt_succ_of_le hi₀, hti₀]⟩
  obtain ⟨i', hiS', himin⟩ := ((Finset.range (k + 1)).filter fun j ↦ t ≤ x j).exists_min_image x
    ⟨i₁, by simp [Nat.lt_succ_of_le hi₁, hti₁]⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hiS hiS' himax himin
  refine ⟨i, Nat.lt_succ_iff.1 hiS.1, i', Nat.lt_succ_iff.1 hiS'.1, hiS.2, hiS'.2,
    fun j hj hji ↦ ?_⟩
  rcases le_total (x j) t with h | h
  · exact (himax j ⟨Nat.lt_succ_of_le hj, h⟩).not_gt hji.1
  · exact (himin j ⟨Nat.lt_succ_of_le hj, h⟩).not_gt hji.2

/-- **The minimum of the saw-tooth cover is at a downward peak** ([HT, Section XI.1.2][HT], (15)
and (16)): if `p` minimizes the saw-tooth cover of a `K`-Lipschitz `f`, `K ≤ L`, over `[a, b]` and
there are points `x j` on both sides of `p`, then `p` is the downward peak of the tooth on
`[x i, x i']` for neighbouring points `x i ≤ p ≤ x i'`, and the minimum is the value of this tooth.
With `ConvexAnalysis.sawtooth_le_toothValue_of_isMinOn`, the minimum is the least value of the
teeth. -/
theorem exists_eq_toothPoint_of_isMinOn {K : ℝ≥0} {a b p : ℝ} (hL : 0 < L)
    (hf : LipschitzOnWith K f (Icc a b)) (hKL : (K : ℝ) ≤ L) (hx : ∀ j ≤ k, x j ∈ Icc a b)
    (hl : ∃ i ≤ k, x i ≤ p) (hr : ∃ i ≤ k, p ≤ x i)
    (hmin : IsMinOn (sawtooth f L x k) (Icc a b) p) :
    ∃ i ≤ k, ∃ i' ≤ k, x i ≤ p ∧ p ≤ x i' ∧ (∀ j ≤ k, x j ∉ Ioo (x i) (x i')) ∧
      p = toothPoint f L (x i) (x i') ∧ sawtooth f L x k p = toothValue f L (x i) (x i') := by
  obtain ⟨i, hi, i', hi', hip, hpi', hgap⟩ := exists_bracket hl hr
  have hslope := abs_sub_le_of_lipschitzOnWith hf hKL (hx i hi) (hx i' hi') (by linarith)
  have hq := toothPoint_mem_Icc hL hslope
  have hFq : sawtooth f L x k (toothPoint f L (x i) (x i')) = toothValue f L (x i) (x i') := by
    rw [sawtooth_eq_max hf hKL hx hi hi' hq.1 hq.2 hgap, max_toothPoint hL.ne']
  have hFp := sawtooth_eq_max hf hKL hx hi hi' hip hpi' hgap
  have hle : sawtooth f L x k p ≤ toothValue f L (x i) (x i') :=
    hFq ▸ isMinOn_iff.1 hmin _ ⟨(hx i hi).1.trans hq.1, hq.2.trans (hx i' hi').2⟩
  have hge := toothValue_le_max f L (x i) (x i') p
  have hval : sawtooth f L x k p = toothValue f L (x i) (x i') := le_antisymm hle (hFp ▸ hge)
  refine ⟨i, hi, i', hi', hip, hpi', hgap, ?_, hval⟩
  -- both cones agree at `p`, so `p` is their crossing point
  have h1 := le_max_left (f (x i) - L * (p - x i)) (f (x i') - L * (x i' - p))
  have h2 := le_max_right (f (x i) - L * (p - x i)) (f (x i') - L * (x i' - p))
  rw [← hFp, hval] at h1 h2
  unfold toothValue at h1 h2
  have heq : f (x i) - L * (p - x i) = f (x i') - L * (x i' - p) := by linarith
  unfold toothPoint
  field_simp
  linarith

/-- The minimum of the saw-tooth cover over `[a, b]` is at most the value of every tooth between
neighbouring points of `[a, b]`. -/
theorem sawtooth_le_toothValue_of_isMinOn {K : ℝ≥0} {a b p : ℝ} (hL : 0 < L)
    (hf : LipschitzOnWith K f (Icc a b)) (hKL : (K : ℝ) ≤ L) (hx : ∀ j ≤ k, x j ∈ Icc a b)
    (hmin : IsMinOn (sawtooth f L x k) (Icc a b) p) {i i' : ℕ} (hi : i ≤ k) (hi' : i' ≤ k)
    (hii' : x i ≤ x i') (hgap : ∀ j ≤ k, x j ∉ Ioo (x i) (x i')) :
    sawtooth f L x k p ≤ toothValue f L (x i) (x i') := by
  have hslope := abs_sub_le_of_lipschitzOnWith hf hKL (hx i hi) (hx i' hi') (by linarith)
  have hq := toothPoint_mem_Icc hL hslope
  have hFq : sawtooth f L x k (toothPoint f L (x i) (x i')) = toothValue f L (x i) (x i') := by
    rw [sawtooth_eq_max hf hKL hx hi hi' hq.1 hq.2 hgap, max_toothPoint hL.ne']
  exact hFq ▸ isMinOn_iff.1 hmin _ ⟨(hx i hi).1.trans hq.1, hq.2.trans (hx i' hi').2⟩

end Tooth

/-! ### Piyavskii's algorithm -/

/-- A **run of Piyavskii's algorithm** [HT, Algorithm XI.3][HT] with the constant `L` on
`[a, b]`: every point lies in `[a, b]`, and the point `x (k + 1)` minimizes the saw-tooth cover
`ConvexAnalysis.sawtooth f L x k` of the points `x 0, …, x k` over `[a, b]`. Horst and Tuy start
at the midpoint `x 0 = (a + b) / 2` and stop as soon as the incumbent value is within `ε` of the
minimum of the cover; here any start in `[a, b]` is allowed and the run does not stop, and ties
in the minimization may be broken arbitrarily. -/
structure IsPiyavskiiRun (f : ℝ → ℝ) (L a b : ℝ) (x : ℕ → ℝ) : Prop where
  /-- The points lie in `[a, b]`. -/
  mem_Icc (k : ℕ) : x k ∈ Icc a b
  /-- The next point minimizes the saw-tooth cover over `[a, b]`. -/
  isMinOn (k : ℕ) : IsMinOn (sawtooth f L x k) (Icc a b) (x (k + 1))

section Run

variable {f : ℝ → ℝ} {L a b : ℝ} {x : ℕ → ℝ} {k : ℕ}

/-- **Piyavskii's algorithm is well defined**: for every `f`, every `L` and every start
`x₀ ∈ [a, b]` there is a run, since the saw-tooth covers are continuous. -/
theorem exists_isPiyavskiiRun (f : ℝ → ℝ) (L : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) :
    ∃ x : ℕ → ℝ, x 0 = x₀ ∧ IsPiyavskiiRun f L a b x := by
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  have hex : ∀ (g : ℕ → ℝ) (k : ℕ), ∃ p ∈ Icc a b, IsMinOn (sawtooth f L g k) (Icc a b) p :=
    fun g k ↦ isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) continuous_sawtooth.continuousOn
  choose next hnext_mem hnext using hex
  let seq : ℕ → ℕ → ℝ := fun n ↦
    Nat.rec (fun _ ↦ x₀) (fun k g ↦ Function.update g (k + 1) (next g k)) n
  have hseq : ∀ k, seq (k + 1) = Function.update (seq k) (k + 1) (next (seq k) k) := fun _ ↦ rfl
  have hstable : ∀ k m, k ≤ m → seq m k = seq k k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hkm ih => rw [hseq, Function.update_of_ne (by omega), ih]
  have hsaw : ∀ k, sawtooth f L (fun n ↦ seq n n) k = sawtooth f L (seq k) k := fun k ↦
    sawtooth_congr (fun j hj ↦ (hstable j k hj).symm) fun j hj ↦ by rw [hstable j k hj]
  have hsucc : ∀ k, seq (k + 1) (k + 1) = next (seq k) k := fun k ↦ by
    rw [hseq, Function.update_self]
  refine ⟨fun n ↦ seq n n, rfl, ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · cases k with
    | zero => exact hx₀
    | succ k => exact (hsucc k).symm ▸ hnext_mem _ _
  · simp only [hsaw k, hsucc k]
    exact hnext _ _

namespace IsPiyavskiiRun

variable (h : IsPiyavskiiRun f L a b x)
include h

/-- The interval of a run is nonempty. -/
theorem le_right : a ≤ b := (h.mem_Icc 0).1.trans (h.mem_Icc 0).2

/-- The **lower bound** of step `k`, the minimum `sawtooth f L x k (x (k + 1))` of the saw-tooth
cover, is at most the cover anywhere in `[a, b]`. -/
theorem bound_le_sawtooth {y : ℝ} (hy : y ∈ Icc a b) :
    sawtooth f L x k (x (k + 1)) ≤ sawtooth f L x k y :=
  isMinOn_iff.1 (h.isMinOn k) y hy

/-- The lower bounds `min F_k` increase. -/
theorem monotone_bound : Monotone fun k ↦ sawtooth f L x k (x (k + 1)) :=
  monotone_nat_of_le_succ fun k ↦
    (h.bound_le_sawtooth (h.mem_Icc (k + 2))).trans (sawtooth_mono k.le_succ)

/-- The lower bound is at most every value of a `K`-Lipschitz `f`, `K ≤ L`, on `[a, b]`:
`min F_k ≤ min f`. -/
theorem bound_le {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b)) (hKL : (K : ℝ) ≤ L) {y : ℝ}
    (hy : y ∈ Icc a b) : sawtooth f L x k (x (k + 1)) ≤ f y :=
  (h.bound_le_sawtooth hy).trans (sawtooth_le hf hKL (fun j _ ↦ h.mem_Icc j) hy)

/-- `min F_k ≤ min_{j ≤ k} f (x j)`. -/
theorem bound_le_incumbent {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b))
    (hKL : (K : ℝ) ≤ L) : sawtooth f L x k (x (k + 1)) ≤ incumbent f x k := by
  obtain ⟨j, -, hj⟩ := exists_le_and_apply_eq_incumbent f x k
  exact hj ▸ h.bound_le hf hKL (h.mem_Icc j)

/-- **The stopping test** of [HT, Algorithm XI.3][HT]: if the incumbent value is within `ε` of the
lower bound, it is within `ε` of every value of `f` on `[a, b]`. -/
theorem incumbent_le_add_of_sub_le {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b))
    (hKL : (K : ℝ) ≤ L) {ε : ℝ} (hk : incumbent f x k - sawtooth f L x k (x (k + 1)) ≤ ε)
    {y : ℝ} (hy : y ∈ Icc a b) : incumbent f x k ≤ f y + ε := by
  linarith [h.bound_le (k := k) hf hKL hy]

end IsPiyavskiiRun

/-- Points of `[a, b]` at mutual distance at least `δ`: there are at most `(b - a) / δ + 1`. -/
private theorem card_sub_one_mul_le {δ : ℝ} (s : Finset ℝ) :
    ∀ a b : ℝ, (∀ u ∈ s, u ∈ Icc a b) → (∀ u ∈ s, ∀ v ∈ s, u < v → δ ≤ v - u) → s.Nonempty →
      ((s.card : ℝ) - 1) * δ ≤ b - a := by
  classical
  induction s using Finset.induction_on_max with
  | empty => intro a b _ _ h; exact absurd h Finset.not_nonempty_empty
  | insert m s hlt ih =>
    intro a b hmem hsep _
    have hm : m ∉ s := fun hm ↦ (hlt m hm).false
    rw [Finset.card_insert_of_notMem hm]
    have hmab := hmem m (Finset.mem_insert_self m s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp; linarith [hmab.1, hmab.2]
    · have := ih a (m - δ) (fun u hu ↦ ⟨(hmem u (Finset.mem_insert_of_mem hu)).1, by
        linarith [hsep u (Finset.mem_insert_of_mem hu) m (Finset.mem_insert_self m s)
          (hlt u hu)]⟩) (fun u hu v hv ↦ hsep u (Finset.mem_insert_of_mem hu) v
          (Finset.mem_insert_of_mem hv)) hs
      push_cast
      linarith [hmab.2]

namespace IsPiyavskiiRun

variable (h : IsPiyavskiiRun f L a b x)
include h

/-- **Finite `ε`-termination of Piyavskii's algorithm, with an iteration bound**: for every
`ε > 0`, the stopping test `incumbent f x k - min F_k ≤ ε` of [HT, Algorithm XI.3][HT] holds at
some `k ≤ ⌊L (b - a) / ε⌋₊`, that is after at most `⌊L (b - a) / ε⌋₊ + 1` evaluations of `f`. As
long as the test fails, the new points keep a distance more than `ε / L` from all earlier ones.
No Lipschitz condition on `f` and no sign of `L` is needed for this; for `f` Lipschitz with a
constant at most `L`, the incumbent is then `ε`-optimal
(`ConvexAnalysis.IsPiyavskiiRun.incumbent_le_add_of_sub_le`). For such `f`, that the stopping test
holds eventually also follows from [HT, Proposition XI.2][HT]
(`ConvexAnalysis.IsPiyavskiiRun.tendsto_bound`, `ConvexAnalysis.IsPiyavskiiRun.tendsto_incumbent`);
Horst and Tuy give no bound on the number of iterations. -/
theorem exists_incumbent_sub_bound_le {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≤ ⌊L * (b - a) / ε⌋₊, incumbent f x k - sawtooth f L x k (x (k + 1)) ≤ ε := by
  by_contra! H
  rcases le_or_gt L 0 with hL | hL
  · have h1 := incumbent_sub_sawtooth_le (f := f) (L := L) (x := x) (k := 0) le_rfl (x 1)
    have h2 := H 0 (Nat.zero_le _)
    nlinarith [abs_nonneg (x 1 - x 0)]
  set n := ⌊L * (b - a) / ε⌋₊ + 1
  -- the points `x 0, …, x n` are `ε / L`-separated
  have hsep : ∀ i j, i < j → j ≤ n → ε / L < |x j - x i| := by
    intro i j hij hjn
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have h1 := incumbent_sub_sawtooth_le (f := f) (L := L) (x := x) (k := m) (i := i) (by omega)
      (x (m + 1))
    have h2 := H m (by omega)
    rw [div_lt_iff₀ hL]
    linarith
  have hinj : Set.InjOn x (Finset.range (n + 1) : Set ℕ) := by
    intro i hi j hj hij
    by_contra hne
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hsep i j hlt (by omega)
      rw [hij, sub_self, abs_zero] at this
      exact (div_pos hε hL).not_ge this.le
    · have := hsep j i hlt (by omega)
      rw [hij, sub_self, abs_zero] at this
      exact (div_pos hε hL).not_ge this.le
  have hcard := card_sub_one_mul_le (δ := ε / L) ((Finset.range (n + 1)).image x) a b
    (fun u hu ↦ by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu; exact h.mem_Icc j)
    (fun u hu v hv huv ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      simp only [Finset.mem_range] at hi hj
      rcases lt_trichotomy i j with hij | rfl | hij
      · have := hsep i j hij (by omega)
        rw [abs_of_pos (by linarith)] at this
        linarith
      · exact absurd huv (lt_irrefl _)
      · have := hsep j i hij (by omega)
        rw [abs_of_neg (by linarith)] at this
        linarith)
    ⟨x 0, Finset.mem_image_of_mem x (by simp)⟩
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  push_cast at hcard
  have hfl := Nat.lt_floor_add_one (L * (b - a) / ε)
  rw [add_sub_cancel_right, ← le_div_iff₀ (div_pos hε hL), div_div_eq_mul_div] at hcard
  simp only [n] at hcard
  push_cast at hcard
  have : (b - a) * L / ε = L * (b - a) / ε := by ring
  linarith

/-- The gap between the incumbent value and the lower bound tends to `0`. -/
theorem tendsto_incumbent_sub_bound {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b))
    (hKL : (K : ℝ) ≤ L) :
    Tendsto (fun k ↦ incumbent f x k - sawtooth f L x k (x (k + 1))) atTop (𝓝 0) := by
  have hanti : Antitone fun k ↦ incumbent f x k - sawtooth f L x k (x (k + 1)) :=
    fun i j hij ↦ sub_le_sub (antitone_incumbent f x hij) (h.monotone_bound hij)
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun k ↦ ?_, fun c hc ↦ ?_⟩
  · linarith [h.bound_le_incumbent (k := k) hf hKL]
  · obtain ⟨k, -, hk⟩ := h.exists_incumbent_sub_bound_le (half_pos hc)
    exact eventually_atTop.2 ⟨k, fun m hm ↦ (hanti hm).trans_lt (by linarith)⟩

/-- **Convergence of the lower bounds** ([HT, Proposition XI.2][HT]): for a `K`-Lipschitz `f`
and `L ≥ K`, the minima of the saw-tooth covers increase to the minimum `f z` of `f` on `[a, b]`.
-/
theorem tendsto_bound {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b)) (hKL : (K : ℝ) ≤ L)
    {z : ℝ} (hz : z ∈ Icc a b) (hmin : IsMinOn f (Icc a b) z) :
    Tendsto (fun k ↦ sawtooth f L x k (x (k + 1))) atTop (𝓝 (f z)) := by
  have hg := h.tendsto_incumbent_sub_bound hf hKL
  have hlow : Tendsto (fun k ↦ f z - (incumbent f x k - sawtooth f L x k (x (k + 1)))) atTop
      (𝓝 (f z)) := by simpa using tendsto_const_nhds.sub hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k ↦ ?_)
    fun k ↦ h.bound_le hf hKL hz
  have := BranchAndBound.le_incumbent (fun y hy ↦ isMinOn_iff.1 hmin y hy) h.mem_Icc k
  simp only
  linarith

/-- **Convergence of the incumbent values** ([HT, Proposition XI.2][HT]): they decrease to the
minimum `f z` of `f` on `[a, b]`. -/
theorem tendsto_incumbent {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b)) (hKL : (K : ℝ) ≤ L)
    {z : ℝ} (hz : z ∈ Icc a b) (hmin : IsMinOn f (Icc a b) z) :
    Tendsto (incumbent f x) atTop (𝓝 (f z)) := by
  have hg := h.tendsto_incumbent_sub_bound hf hKL
  have hup : Tendsto (fun k ↦ f z + (incumbent f x k - sawtooth f L x k (x (k + 1)))) atTop
      (𝓝 (f z)) := by simpa using tendsto_const_nhds.add hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (BranchAndBound.le_incumbent (fun y hy ↦ isMinOn_iff.1 hmin y hy) h.mem_Icc) fun k ↦ ?_
  have := h.bound_le (k := k) hf hKL hz
  simp only
  linarith

/-- **Convergence of Piyavskii's algorithm** ([HT, Proposition XI.2][HT]): `f` has a minimizer
`z` on `[a, b]`, the lower bounds increase to `f z` and the incumbent values decrease to `f z`. -/
theorem exists_isMinOn_and_tendsto {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b))
    (hKL : (K : ℝ) ≤ L) :
    ∃ z ∈ Icc a b, IsMinOn f (Icc a b) z ∧
      Tendsto (fun k ↦ sawtooth f L x k (x (k + 1))) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f x) atTop (𝓝 (f z)) := by
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h.le_right)
    hf.continuousOn
  exact ⟨z, hz, hmin, h.tendsto_bound hf hKL hz hmin, h.tendsto_incumbent hf hKL hz hmin⟩

/-- **Every cluster point of Piyavskii's evaluation points is a global minimizer**. This is
stronger than the statement of [HT, Proposition XI.2][HT], which is about the incumbent points
(24) (`ConvexAnalysis.IsPiyavskiiRun.isMinOn_of_mapClusterPt_of_incumbent`); its proof works
with the evaluation points. -/
theorem isMinOn_of_mapClusterPt {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b))
    (hKL : (K : ℝ) ≤ L) {z : ℝ} (hz : MapClusterPt z atTop x) :
    z ∈ Icc a b ∧ IsMinOn f (Icc a b) z := by
  have hL : 0 ≤ L := K.2.trans hKL
  have hzI : z ∈ Icc a b := by
    by_contra hzI
    obtain ⟨n, -, hn⟩ := (mapClusterPt_iff_frequently.1 hz _
      (isClosed_Icc.isOpen_compl.mem_nhds hzI)).forall_exists_of_atTop 0
    exact hn (h.mem_Icc n)
  refine ⟨hzI, isMinOn_iff.2 fun y hy ↦ le_of_forall_pos_lt_add fun η hη ↦ ?_⟩
  set δ := η / (2 * L + K + 1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hfreq := mapClusterPt_iff_frequently.1 hz _ (Metric.ball_mem_nhds z hδ)
  obtain ⟨i, -, hi⟩ := hfreq.forall_exists_of_atTop 0
  obtain ⟨j, hij, hj⟩ := hfreq.forall_exists_of_atTop (i + 1)
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Metric.mem_ball, Real.dist_eq] at hi hj
  have h1 := sub_mul_abs_le_sawtooth (f := f) (L := L) (x := x) (t := x (m + 1))
    (show i ≤ m by omega)
  have h2 := h.bound_le (k := m) hf hKL hy
  have h3 := hf.dist_le_mul z hzI (x i) (h.mem_Icc i)
  rw [Real.dist_eq, Real.dist_eq] at h3
  have h4 : |x (m + 1) - x i| ≤ 2 * δ := by
    calc |x (m + 1) - x i| = |(x (m + 1) - z) + (z - x i)| := by ring_nf
      _ ≤ |x (m + 1) - z| + |z - x i| := abs_add_le _ _
      _ ≤ 2 * δ := by rw [abs_sub_comm z]; linarith
  have h5 : (K : ℝ) * |z - x i| ≤ K * δ :=
    mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hi.le) K.2
  have h6 : (2 * L + K) * δ < η := by
    have hd : (2 * L + K + 1 : ℝ) ≠ 0 := by positivity
    have : (2 * L + K + 1) * δ = η := mul_div_cancel₀ η hd
    nlinarith
  nlinarith [le_abs_self (f z - f (x i)), mul_le_mul_of_nonneg_left h4 hL]

/-- **Every cluster point of incumbent points is a global minimizer** ([HT, Proposition XI.2][HT]
as stated there, for the current iteration points `xᵏ` of (24)): if `z k ∈ [a, b]` has the
incumbent value `f (z k) = min_{j ≤ k} f (x j)`, for example an evaluation point of least value,
then every cluster point of `z` minimizes `f` on `[a, b]`. A corollary of the convergence of the
incumbent values and the continuity of `f`. -/
theorem isMinOn_of_mapClusterPt_of_incumbent {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b))
    (hKL : (K : ℝ) ≤ L) {z : ℕ → ℝ} (hz : ∀ k, z k ∈ Icc a b ∧ f (z k) = incumbent f x k)
    {c : ℝ} (hc : MapClusterPt c atTop z) : c ∈ Icc a b ∧ IsMinOn f (Icc a b) c := by
  obtain ⟨w, -, hmin, -, hinc⟩ := h.exists_isMinOn_and_tendsto hf hKL
  obtain ⟨φ, hφ, hlim⟩ := hc.tendsto_subseq
  have hmem : ∀ᶠ k in atTop, (z ∘ φ) k ∈ Icc a b := Eventually.of_forall fun k ↦ (hz (φ k)).1
  have hcI : c ∈ Icc a b := isClosed_Icc.mem_of_tendsto hlim hmem
  have h1 : Tendsto (f ∘ z ∘ φ) atTop (𝓝 (f c)) :=
    (hf.continuousOn c hcI).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hmem⟩)
  have h2 : Tendsto (f ∘ z ∘ φ) atTop (𝓝 (f w)) := by
    have : f ∘ z ∘ φ = incumbent f x ∘ φ := funext fun k ↦ (hz (φ k)).2
    rw [this]
    exact hinc.comp hφ.tendsto_atTop
  have hcw := tendsto_nhds_unique h1 h2
  exact ⟨hcI, isMinOn_iff.2 fun y hy ↦ hcw ▸ isMinOn_iff.1 hmin y hy⟩

/-- Reflection: `t ↦ f (-t)` on `[-b, -a]` with the points `-x k`. -/
theorem neg : IsPiyavskiiRun (fun t ↦ f (-t)) L (-b) (-a) (fun n ↦ -x n) where
  mem_Icc k := ⟨neg_le_neg (h.mem_Icc k).2, neg_le_neg (h.mem_Icc k).1⟩
  isMinOn k := isMinOn_iff.2 fun u hu ↦ by
    simp only [sawtooth_neg, neg_neg]
    exact h.bound_le_sawtooth ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩

end IsPiyavskiiRun

/-- Reflection of a function that is Lipschitz on `[a, b]`. -/
theorem lipschitzOnWith_comp_neg_Icc {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b)) :
    LipschitzOnWith K (fun t ↦ f (-t)) (Icc (-b) (-a)) :=
  LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
    have := hf.dist_le_mul (-u) ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩ (-v) ⟨le_neg.1 hv.2, neg_le.1 hv.1⟩
    rwa [Real.dist_eq (-u), show -u - -v = -(u - v) by ring, abs_neg, ← Real.dist_eq] at this

/-- A sequence with points in every interval `(z, z + δ)` has points with arbitrarily large
indices there. -/
private theorem frequently_mem_Ioo {z : ℝ} (hx : ∀ δ > 0, ∃ j, x j ∈ Ioo z (z + δ)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ᶠ n in atTop, x n ∈ Ioo z (z + δ) := by
  classical
  rw [Filter.frequently_atTop]
  intro N
  by_contra! H
  set S := ((Finset.range N).filter fun j ↦ z < x j).image fun j ↦ x j - z
  set δ' := (insert δ S).min' (Finset.insert_nonempty _ _)
  have hδ' : 0 < δ' := by
    rw [Finset.lt_min'_iff]
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hδ
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
      simp only [Finset.mem_filter] at hj
      linarith [hj.2]
  have hδ'δ : δ' ≤ δ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  obtain ⟨j, hj⟩ := hx δ' hδ'
  rcases lt_or_ge j N with hjN | hjN
  · have hmem : x j - z ∈ S := Finset.mem_image.2 ⟨j, by simp [hjN, hj.1], rfl⟩
    have := Finset.min'_le (insert δ S) _ (Finset.mem_insert_of_mem hmem)
    linarith [hj.2]
  · exact H j hjN ⟨hj.1, hj.2.trans_le (by linarith)⟩

namespace IsPiyavskiiRun

variable (h : IsPiyavskiiRun f L a b x)
include h

/-- For `L > K`, a minimizer `z < b` has points of the run in every interval `(z, z + δ)`. -/
private theorem exists_mem_Ioo_of_isMinOn {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b))
    (hKL : (K : ℝ) < L) {z : ℝ} (hz : z ∈ Icc a b) (hzb : z < b) (hmin : IsMinOn f (Icc a b) z)
    {δ : ℝ} (hδ : 0 < δ) : ∃ j, x j ∈ Ioo z (z + δ) := by
  by_contra! H
  have hL : 0 < L := K.2.trans_lt hKL
  set δ' := min δ (b - z)
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  set s := (L - K) * δ' / (2 * L)
  have hs : 0 < s := div_pos (mul_pos (by linarith) hδ') (by linarith)
  have hs2 : 2 * L * s = (L - K) * δ' := mul_div_cancel₀ _ (by positivity)
  have hsδ : s ≤ δ' / 2 := by
    by_contra! hlt
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : 0 < 2 * L), mul_nonneg K.coe_nonneg hδ'.le]
  have hy : z + s ∈ Icc a b := ⟨by linarith [hz.1], by linarith [min_le_right δ (b - z)]⟩
  have hbound : ∀ k, sawtooth f L x k (x (k + 1)) ≤ f z - L * s := fun k ↦
    (h.bound_le_sawtooth hy).trans <| sawtooth_le_iff.2 fun j _ ↦ by
      have hlip := hf.dist_le_mul (x j) (h.mem_Icc j) z hz
      rw [Real.dist_eq, Real.dist_eq] at hlip
      have hfx := (le_abs_self (f (x j) - f z)).trans hlip
      rcases le_or_gt (x j) z with hj | hj
      · rw [abs_of_nonpos (by linarith : x j - z ≤ 0)] at hfx
        rw [abs_of_nonneg (by linarith : 0 ≤ z + s - x j)]
        nlinarith [mul_le_mul_of_nonneg_right hKL.le (by linarith : (0 : ℝ) ≤ z - x j)]
      · have hj' : z + δ ≤ x j := by
          by_contra! hj'
          exact H j ⟨hj, hj'⟩
        have hδ'δ : δ' ≤ δ := min_le_left _ _
        rw [abs_of_nonneg (by linarith : 0 ≤ x j - z)] at hfx
        rw [abs_of_nonpos (by linarith : z + s - x j ≤ 0)]
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : δ' ≤ x j - z)
          (by linarith : (0 : ℝ) ≤ L - K)]
  have := le_of_tendsto' (h.tendsto_bound hf hKL.le hz hmin) hbound
  nlinarith

/-- The case `z < b` of `ConvexAnalysis.IsPiyavskiiRun.mapClusterPt_of_isMinOn`. -/
private theorem mapClusterPt_of_isMinOn_of_lt {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b))
    (hKL : (K : ℝ) < L) {z : ℝ} (hz : z ∈ Icc a b) (hzb : z < b) (hmin : IsMinOn f (Icc a b) z) :
    MapClusterPt z atTop x := by
  refine mapClusterPt_iff_frequently.2 fun U hU ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine (frequently_mem_Ioo (fun δ hδ ↦ h.exists_mem_Ioo_of_isMinOn hf hKL hz hzb hmin hδ)
    hδ).mono fun n hn ↦ hball ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hn.1, hn.2]

/-- **With `L > K`, every global minimizer is a cluster point of Piyavskii's points.** Horst and
Tuy ([HT, Section XI.2.1][HT], after Proposition XI.2) use `L > K` only to derive
[HT, Proposition XI.2][HT] from exhaustiveness; this converse is not stated there. It fails for
`L = K` (`ConvexAnalysis.exists_isPiyavskiiRun_not_mapClusterPt`). -/
theorem mapClusterPt_of_isMinOn {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b))
    (hKL : (K : ℝ) < L) {z : ℝ} (hz : z ∈ Icc a b) (hmin : IsMinOn f (Icc a b) z) :
    MapClusterPt z atTop x := by
  rcases hz.2.lt_or_eq with hzb | hzb
  · exact h.mapClusterPt_of_isMinOn_of_lt hf hKL hz hzb hmin
  · rcases hz.1.lt_or_eq with haz | haz
    · have hn := h.neg.mapClusterPt_of_isMinOn_of_lt (lipschitzOnWith_comp_neg_Icc hf) hKL
        ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩ (neg_lt_neg haz)
        (isMinOn_iff.2 fun u hu ↦ by
          simpa using isMinOn_iff.1 hmin _ ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩)
      simpa [Function.comp_def] using hn.tendsto_comp (continuous_neg.tendsto _)
    · have : x = fun _ ↦ z := funext fun n ↦
        le_antisymm (hzb ▸ (h.mem_Icc n).2) (haz ▸ (h.mem_Icc n).1)
      rw [this]
      exact tendsto_const_nhds.mapClusterPt

end IsPiyavskiiRun

end Run

/-- **`L > K` is needed** in `ConvexAnalysis.IsPiyavskiiRun.mapClusterPt_of_isMinOn`: for the
`1`-Lipschitz function `f t = min t (1 - t)` on `[0, 1]` and `L = 1`, the run `1/2, 0, 0, …` of
Piyavskii's algorithm from the midpoint never comes near the global minimizer `1`. From the
second point on the gap between the incumbent value and the lower bound is `0`, and
[HT, Algorithm XI.3][HT] stops there with the optimal point `0`. -/
theorem exists_isPiyavskiiRun_not_mapClusterPt :
    ∃ f : ℝ → ℝ, ∃ x : ℕ → ℝ, LipschitzWith 1 f ∧ IsPiyavskiiRun f 1 0 1 x ∧ x 0 = 1 / 2 ∧
      IsMinOn f (Icc 0 1) 1 ∧ ¬MapClusterPt (1 : ℝ) atTop x := by
  refine ⟨fun t ↦ min t (1 - t), fun n ↦ if n = 0 then 1 / 2 else 0, ?_, ⟨fun k ↦ ?_, fun k ↦ ?_⟩,
    rfl, ?_, ?_⟩
  · refine LipschitzWith.of_le_add_mul 1 fun t s ↦ ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    rcases min_cases s (1 - s) with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs]
    · linarith [min_le_left t (1 - t), le_abs_self (t - s)]
    · linarith [min_le_right t (1 - t), neg_abs_le (t - s)]
  · split_ifs <;> norm_num
  · refine isMinOn_iff.2 fun u hu ↦ ?_
    have h0 : (0 : ℝ) ≤ sawtooth (fun t ↦ min t (1 - t)) 1
        (fun n ↦ if n = 0 then 1 / 2 else 0) k u := by
      refine le_trans ?_ (sub_mul_abs_le_sawtooth (Nat.zero_le k))
      have : |u - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      norm_num
      linarith
    refine le_trans (sawtooth_le_iff.2 fun j _ ↦ ?_) h0
    by_cases hj : j = 0 <;> simp [hj]
  · exact isMinOn_iff.2 fun u hu ↦ by
      simp only [sub_self, min_eq_right zero_le_one]
      exact le_min hu.1 (by linarith [hu.2])
  · intro hc
    obtain ⟨n, hn⟩ := (mapClusterPt_iff_frequently.1 hc _
      (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))).exists
    rw [Metric.mem_ball, Real.dist_eq] at hn
    split_ifs at hn <;> norm_num [abs_of_neg] at hn

/-! ### One-step optimality -/

/-- The class `Φ_k (f)` of [HT, Section XI.1.2][HT]: the functions that are `L`-Lipschitz on
`[a, b]` and agree with `f` at the points `x 0, …, x k`. A method that has evaluated `f` at these
points cannot tell `f` from the other members of the class. -/
def lipschitzInterpolants (f : ℝ → ℝ) (L : ℝ≥0) (a b : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    Set (ℝ → ℝ) :=
  {φ | LipschitzOnWith L φ (Icc a b) ∧ ∀ j ≤ k, φ (x j) = f (x j)}

section OneStep

variable {f φ : ℝ → ℝ} {L : ℝ≥0} {a b : ℝ} {x : ℕ → ℝ} {k : ℕ}

/-- The incumbent value is invariant under the reflection `t ↦ -t`. -/
theorem incumbent_neg : incumbent (fun t ↦ f (-t)) (fun n ↦ -x n) k = incumbent f x k := by
  simp only [incumbent, neg_neg]

/-- Reflection `t ↦ -t` of the class `Φ`. -/
theorem comp_neg_mem_lipschitzInterpolants (hφ : φ ∈ lipschitzInterpolants f L a b x k) :
    (fun t ↦ φ (-t)) ∈ lipschitzInterpolants (fun t ↦ f (-t)) L (-b) (-a) (fun n ↦ -x n) k :=
  ⟨lipschitzOnWith_comp_neg_Icc hφ.1, fun j hj ↦ by simp [hφ.2 j hj]⟩

/-- The case `p ≤ y` of `ConvexAnalysis.exists_error_le_of_isMinOn`. -/
private theorem exists_error_le_aux (hL : (0 : ℝ) < L) (hf : LipschitzOnWith L f (Icc a b))
    (hx : ∀ j ≤ k, x j ∈ Icc a b) {p : ℝ} (hp : p ∈ Icc a b)
    (hmin : IsMinOn (sawtooth f L x k) (Icc a b) p) (hl : ∃ i ≤ k, x i ≤ p)
    (hr : ∃ i ≤ k, p ≤ x i) (hφ : φ ∈ lipschitzInterpolants f L a b x k) {t y : ℝ}
    (ht : t ∈ Icc a b) (hpy : p ≤ y) :
    ∃ ψ ∈ lipschitzInterpolants f L a b x k, ∃ s ∈ Icc a b,
      min (incumbent f x k) (φ p) - φ t ≤ min (incumbent f x k) (ψ y) - ψ s := by
  set F := sawtooth f L x k with hFdef
  set fh := incumbent f x k
  set M := F p
  have hLn : (0 : ℝ) ≤ L := L.coe_nonneg
  have hFφ : ∀ u ∈ Icc a b, F u ≤ φ u := fun u hu ↦ sawtooth_le_of_eq hφ.1 le_rfl hx hφ.2 hu
  have hFlip : ∀ u v, F u ≤ F v + L * |u - v| := fun u v ↦ sawtooth_le_add hLn u v
  have hFx : ∀ j ≤ k, F (x j) = f (x j) := fun j hj ↦ sawtooth_apply_eq hf le_rfl hx hj
  have hfh : ∀ j ≤ k, fh ≤ f (x j) := fun j hj ↦ incumbent_le hj
  have hMF : ∀ u ∈ Icc a b, M ≤ F u := isMinOn_iff.1 hmin
  have hMfh : M ≤ fh := by
    obtain ⟨j, hj, hjeq⟩ := exists_le_and_apply_eq_incumbent f x k
    have := hFx j hj ▸ hMF _ (hx j hj)
    rw [hjeq] at this
    exact this
  have hφt : φ p - L * |t - p| ≤ φ t := by
    have := hφ.1.dist_le_mul t ht p hp
    rw [Real.dist_eq, Real.dist_eq] at this
    linarith [neg_abs_le (φ t - φ p)]
  set T := fh - min fh (φ p) + φ t with hT
  have hT1 : F t ≤ T := by linarith [hFφ t ht, min_le_left fh (φ p)]
  have hT2 : fh - L * |t - p| ≤ T := by linarith [min_le_right fh (φ p)]
  -- the adversary: the saw-tooth cover with the value `max (F y) fh` added at `y`
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℝ → ℝ, ∀ u, ψ u = max (F u) (max (F y) fh - L * |u - y|) :=
    ⟨_, fun _ ↦ rfl⟩
  have hψlip : ∀ u v, ψ u ≤ ψ v + L * |u - v| := fun u v ↦ by
    have h1 : |v - y| ≤ |u - v| + |u - y| := by
      have := abs_sub_le v u y; rwa [abs_sub_comm v u] at this
    have h2 := le_max_left (F v) (max (F y) fh - L * |v - y|)
    have h3 := le_max_right (F v) (max (F y) fh - L * |v - y|)
    rw [hψdef, hψdef]
    refine max_le (by linarith [hFlip u v]) ?_
    nlinarith [mul_le_mul_of_nonneg_left h1 hLn]
  have hψ : ψ ∈ lipschitzInterpolants f L a b x k := by
    refine ⟨(LipschitzWith.of_le_add_mul L fun u v ↦ by
      rw [Real.dist_eq]; exact hψlip u v).lipschitzOnWith, fun j hj ↦ ?_⟩
    rw [hψdef, max_eq_left, hFx j hj]
    rw [sub_le_iff_le_add]
    refine max_le ?_ ?_
    · have := hFlip y (x j); rwa [abs_sub_comm] at this
    · linarith [hfh j hj, hFx j hj, mul_nonneg hLn (abs_nonneg (x j - y))]
  have hψy : min fh (ψ y) = fh := min_eq_left <| by
    rw [hψdef, sub_self, abs_zero, mul_zero, sub_zero]
    exact (le_max_right _ _).trans (le_max_right _ _)
  suffices hs : ∃ s ∈ Icc a b, ψ s ≤ T by
    obtain ⟨s, hs, hψs⟩ := hs
    exact ⟨ψ, hψ, s, hs, by rw [hψy]; linarith⟩
  by_cases hA : fh ≤ F y
  · refine ⟨t, ht, (hψdef t).trans_le (max_le hT1 ?_)⟩
    rw [max_eq_left hA]
    have := hFlip y t
    rw [abs_sub_comm] at this
    linarith
  push Not at hA
  have hc : max (F y) fh = fh := max_eq_right hA.le
  by_cases hB1 : |t - p| ≤ |t - y|
  · refine ⟨t, ht, (hψdef t).trans_le (max_le hT1 ?_)⟩
    rw [hc]
    nlinarith [mul_le_mul_of_nonneg_left hB1 hLn]
  by_cases hB2 : |t - p| ≤ |p - y|
  · refine ⟨p, hp, (hψdef p).trans_le (max_le ((hMF t ht).trans hT1) ?_)⟩
    rw [hc]
    nlinarith [mul_le_mul_of_nonneg_left hB2 hLn]
  push Not at hB1 hB2
  -- now `p < y < t`
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hpy)] at hB2
  have hpt : p < t := by
    by_contra! htp
    rw [abs_of_nonpos (by linarith : t - p ≤ 0)] at hB1 hB2
    rw [abs_of_nonpos (by linarith : t - y ≤ 0)] at hB1
    linarith
  rw [abs_of_pos (sub_pos.2 hpt)] at hB1 hB2
  have hyt : y < t := by linarith
  rw [abs_of_pos (sub_pos.2 hyt)] at hB1
  have hpy' : p < y := by linarith
  set r := (fh - M) / (2 * L)
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (by positivity)
  have h2r : 2 * L * r = fh - M := mul_div_cancel₀ _ (by positivity)
  obtain ⟨i, hi, hip⟩ := hl
  have hpi : 2 * r ≤ p - x i := by
    have h1 := hFlip (x i) p
    rw [hFx i hi, abs_of_nonpos (sub_nonpos.2 hip), neg_sub] at h1
    have h2 := hfh i hi
    by_contra! hlt
    nlinarith [mul_lt_mul_of_pos_left hlt hL]
  have hsI : p - r ∈ Icc a b := ⟨by linarith [(hx i hi).1], by linarith [hp.2]⟩
  have hψs : ψ (p - r) ≤ (M + fh) / 2 := by
    rw [hψdef]
    refine max_le ?_ ?_
    · have := hFlip (p - r) p
      rw [show p - r - p = -r by ring, abs_neg, abs_of_nonneg hr0] at this
      linarith
    · rw [hc, abs_of_nonpos (by linarith : p - r - y ≤ 0)]
      nlinarith
  suffices hTM : (M + fh) / 2 ≤ T ∨ ∃ s ∈ Icc a b, ψ s ≤ T by
    rcases hTM with hTM | hs'
    · exact ⟨p - r, hsI, hψs.trans hTM⟩
    · exact hs'
  by_cases hC : t - p ≤ r
  · left
    rw [abs_of_pos (sub_pos.2 hpt)] at hT2
    nlinarith [mul_le_mul_of_nonneg_left hC hLn]
  push Not at hC
  obtain ⟨il, hil, ir, hir, hlp, hpr, hgap⟩ := exists_bracket ⟨i, hi, hip⟩ hr
  rcases le_or_gt (x ir) t with hdt | htd
  · right
    have h2 := hfh ir hir
    rcases le_or_gt y (x ir) with hyd | hdy
    · refine ⟨t, ht, (hψdef t).trans_le (max_le hT1 ?_)⟩
      rw [hc, abs_of_pos (sub_pos.2 hyt)]
      have h1 := hFlip (x ir) t
      rw [hFx ir hir, abs_of_nonpos (sub_nonpos.2 hdt), neg_sub] at h1
      nlinarith [mul_le_mul_of_nonneg_left hyd hLn]
    · refine ⟨p, hp, (hψdef p).trans_le (max_le ((hMF t ht).trans hT1) ?_)⟩
      rw [hc, abs_of_neg (sub_neg.2 hpy'), neg_sub]
      have h1 := hFlip (x ir) p
      rw [hFx ir hir, abs_of_nonneg (sub_nonneg.2 hpr)] at h1
      have := (hMF t ht).trans hT1
      nlinarith [mul_le_mul_of_nonneg_left hdy.le hLn]
  · left
    -- on the tooth `[x il, x ir]`, the right cone passes through `(p, M)`
    have hB : M ≤ f (x ir) - L * (x ir - p) := by
      by_contra! hBlt
      set ε := min ((M - (f (x ir) - L * (x ir - p))) / (2 * L)) (t - p)
      have hε : 0 < ε := lt_min (div_pos (by linarith) (by positivity)) (by linarith)
      have hεt : ε ≤ t - p := min_le_right _ _
      have hεL : 2 * L * ε ≤ M - (f (x ir) - L * (x ir - p)) := by
        have := min_le_left ((M - (f (x ir) - L * (x ir - p))) / (2 * L)) (t - p)
        rwa [le_div_iff₀ (by positivity), mul_comm] at this
      have hu : p + ε ∈ Icc a b := ⟨by linarith [hp.1], by linarith [ht.2]⟩
      have hFu := sawtooth_eq_max hf le_rfl hx hil hir (t := p + ε) (by linarith) (by linarith)
        hgap
      have hA' : f (x il) - L * (p - x il) ≤ M := by
        have := sub_mul_abs_le_sawtooth (f := f) (L := L) (x := x) (t := p) hil
        rwa [abs_of_nonneg (sub_nonneg.2 hlp)] at this
      have := hMF _ hu
      rw [hFdef, hFu] at this
      rcases le_max_iff.1 this with h' | h' <;> nlinarith
    have := sub_mul_abs_le_sawtooth (f := f) (L := L) (x := x) (t := t) hir
    rw [abs_of_nonpos (by linarith : t - x ir ≤ 0), neg_sub] at this
    nlinarith [mul_le_mul_of_nonneg_left hC.le hLn]

/-- `ConvexAnalysis.exists_error_le_of_isMinOn` for a Lipschitz `f`. -/
private theorem exists_error_le_of_isMinOn_aux (hL : (0 : ℝ) < L)
    (hf : LipschitzOnWith L f (Icc a b))
    (hx : ∀ j ≤ k, x j ∈ Icc a b) {p : ℝ} (hp : p ∈ Icc a b)
    (hmin : IsMinOn (sawtooth f L x k) (Icc a b) p) (hl : ∃ i ≤ k, x i ≤ p)
    (hr : ∃ i ≤ k, p ≤ x i) (hφ : φ ∈ lipschitzInterpolants f L a b x k) {t : ℝ}
    (ht : t ∈ Icc a b) (y : ℝ) :
    ∃ ψ ∈ lipschitzInterpolants f L a b x k, ∃ s ∈ Icc a b,
      min (incumbent f x k) (φ p) - φ t ≤ min (incumbent f x k) (ψ y) - ψ s := by
  rcases le_total p y with hpy | hyp
  · exact exists_error_le_aux hL hf hx hp hmin hl hr hφ ht hpy
  have hneg : ∀ u ∈ Icc a b, -u ∈ Icc (-b) (-a) := fun u hu ↦ ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩
  have hmin' : IsMinOn (sawtooth (fun t ↦ f (-t)) L (fun n ↦ -x n) k) (Icc (-b) (-a)) (-p) :=
    isMinOn_iff.2 fun u hu ↦ by
      rw [sawtooth_neg, sawtooth_neg, neg_neg]
      exact isMinOn_iff.1 hmin _ ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩
  obtain ⟨i, hi, hip⟩ := hl
  obtain ⟨i', hi', hpi'⟩ := hr
  obtain ⟨ψ', hψ', s', hs', hle⟩ := exists_error_le_aux hL (lipschitzOnWith_comp_neg_Icc hf)
    (fun j hj ↦ hneg _ (hx j hj)) (hneg p hp) hmin' ⟨i', hi', neg_le_neg hpi'⟩
    ⟨i, hi, neg_le_neg hip⟩ (comp_neg_mem_lipschitzInterpolants hφ) (hneg t ht) (y := -y)
    (neg_le_neg hyp)
  refine ⟨fun u ↦ ψ' (-u), ?_, -s', ⟨le_neg.1 hs'.2, neg_le.1 hs'.1⟩, ?_⟩
  · simpa using comp_neg_mem_lipschitzInterpolants hψ'
  · simpa [incumbent_neg] using hle

/-- **One-step optimality of Piyavskii's choice** ([HT, Proposition XI.1][HT], under the
standing assumption of the paragraph before it): let `L > 0` and let `p` minimize the saw-tooth
cover of `x 0, …, x k` over `[a, b]`, with points `x j` on both sides of `p`. Evaluating at `p`
is optimal in the worst case over the class `Φ` of functions that are `L`-Lipschitz on `[a, b]`
and agree with `f` at the points: whatever error `min_{j ≤ k} φ (x j) ⊓ φ p - φ t` a function
`φ ∈ Φ` causes after the evaluation at `p`, some `ψ ∈ Φ` causes at least as large an error after
an evaluation at any `y`, in `[a, b]` or not. In terms of suprema, `Δ (p) ≤ Δ (y)` for the
worst-case errors (17), (18) of [HT, Section XI.1.2][HT]. Only the values of `f` at the points
matter, so `f` itself need not be Lipschitz. The points on both sides are needed:
`ConvexAnalysis.not_oneStepOptimal_third_point` is a counterexample at the third point of
[HT, Algorithm XI.3][HT], where the minimizer `b` of the cover is not yet bracketed. -/
theorem exists_error_le_of_isMinOn (hL : (0 : ℝ) < L) (hx : ∀ j ≤ k, x j ∈ Icc a b) {p : ℝ}
    (hp : p ∈ Icc a b) (hmin : IsMinOn (sawtooth f L x k) (Icc a b) p) (hl : ∃ i ≤ k, x i ≤ p)
    (hr : ∃ i ≤ k, p ≤ x i) (hφ : φ ∈ lipschitzInterpolants f L a b x k) {t : ℝ}
    (ht : t ∈ Icc a b) (y : ℝ) :
    ∃ ψ ∈ lipschitzInterpolants f L a b x k, ∃ s ∈ Icc a b,
      min (incumbent f x k) (φ p) - φ t ≤ min (incumbent f x k) (ψ y) - ψ s := by
  have hsaw : sawtooth φ L x k = sawtooth f L x k := sawtooth_congr (fun _ _ ↦ rfl) hφ.2
  have hinc : incumbent φ x k = incumbent f x k :=
    Finset.inf'_congr _ rfl fun j hj ↦ hφ.2 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hcl : lipschitzInterpolants φ L a b x k = lipschitzInterpolants f L a b x k := by
    ext ψ
    exact and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ by rw [hφ.2 j hj]
  have := exists_error_le_of_isMinOn_aux hL hφ.1 hx hp (hsaw ▸ hmin) hl hr
    ⟨hφ.1, fun _ _ ↦ rfl⟩ ht y
  rwa [hcl, hinc] at this

/-- One-step optimality along a run of Piyavskii's algorithm once `a` and `b` have been evaluated
([HT, Proposition XI.1][HT] for the points after the third one of [HT, Algorithm XI.3][HT]). -/
theorem IsPiyavskiiRun.exists_error_le (h : IsPiyavskiiRun f L a b x) (hL : (0 : ℝ) < L)
    (ha : ∃ i ≤ k, x i = a) (hb : ∃ i ≤ k, x i = b)
    (hφ : φ ∈ lipschitzInterpolants f L a b x k) {t : ℝ} (ht : t ∈ Icc a b) (y : ℝ) :
    ∃ ψ ∈ lipschitzInterpolants f L a b x k, ∃ s ∈ Icc a b,
      min (incumbent f x k) (φ (x (k + 1))) - φ t ≤ min (incumbent f x k) (ψ y) - ψ s := by
  obtain ⟨i, hi, hia⟩ := ha
  obtain ⟨i', hi', hib⟩ := hb
  exact exists_error_le_of_isMinOn hL (fun j _ ↦ h.mem_Icc j) (h.mem_Icc (k + 1))
    (h.isMinOn k) ⟨i, hi, hia ▸ (h.mem_Icc (k + 1)).1⟩ ⟨i', hi', hib ▸ (h.mem_Icc (k + 1)).2⟩
    hφ ht y

end OneStep

/-- **[HT, Proposition XI.1][HT] fails at the third point of [HT, Algorithm XI.3][HT].** Take
the `1`-Lipschitz function `f t = |t - 1/2|` on `[0, 1]`, `L = 1`, and the first two points
`x 0 = 1/2` (the midpoint) and `x 1 = 0` (a minimizer of the first cover) of the algorithm. The
second cover `max (-|t - 1/2|, 1/2 - |t|)` has the unique minimizer `1` on `[0, 1]`, so
Piyavskii's third point is `b = 1`. With it, the function `φ t = max (1/2 - t, t - 1)` of the
class `Φ` causes the error `1/4`, while after an evaluation at `5/6` every function of `Φ` causes
an error of at most `1/6`. So `Δ (1) = 1/4 > 1/6 ≥ Δ (5/6)` for the worst-case errors (17), (18):
Piyavskii's choice is not optimal in one step. The point `5/6`, a third of the end gap
`[1/2, 1]` away from the unevaluated end `1`, is the choice of the one-step optimal rule of
[Sukharev, Chapter 4, Subsection 4.2][Sukharev1992] (stated there for maximization), with
`Δ (5/6) = 1/6`. The paragraph before the
proposition assumes that `a` and `b` are among the points, and the proof uses points on both sides
of the minimizer of the cover; `ConvexAnalysis.exists_error_le_of_isMinOn` is the statement under
this assumption. -/
theorem not_oneStepOptimal_third_point :
    LipschitzWith 1 (fun t : ℝ ↦ |t - 1 / 2|) ∧
    IsMinOn (sawtooth (fun t ↦ |t - 1 / 2|) 1 (fun n ↦ if n = 0 then 1 / 2 else 0) 0)
        (Icc 0 1) 0 ∧
      (∀ p ∈ Icc (0 : ℝ) 1, IsMinOn (sawtooth (fun t ↦ |t - 1 / 2|) 1
        (fun n ↦ if n = 0 then 1 / 2 else 0) 1) (Icc 0 1) p ↔ p = 1) ∧
      ∃ φ ∈ lipschitzInterpolants (fun t ↦ |t - 1 / 2|) 1 0 1
          (fun n ↦ if n = 0 then 1 / 2 else 0) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        ∀ ψ ∈ lipschitzInterpolants (fun t ↦ |t - 1 / 2|) 1 0 1
          (fun n ↦ if n = 0 then 1 / 2 else 0) 1, ∀ s ∈ Icc (0 : ℝ) 1,
          min (incumbent (fun t ↦ |t - 1 / 2|) (fun n ↦ if n = 0 then 1 / 2 else 0) 1)
              (ψ (5 / 6)) - ψ s + 1 / 12 ≤
            min (incumbent (fun t ↦ |t - 1 / 2|) (fun n ↦ if n = 0 then 1 / 2 else 0) 1)
              (φ 1) - φ t := by
  have hF1 : ∀ u ∈ Icc (0 : ℝ) 1, sawtooth (fun t ↦ |t - 1 / 2|) 1
      (fun n ↦ if n = 0 then 1 / 2 else 0) 1 u = 1 / 2 - u := by
    intro u hu
    refine le_antisymm (sawtooth_le_iff.2 fun j hj ↦ ?_) ?_
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · norm_num
        linarith [le_abs_self (u - 1 / 2)]
      · norm_num
        linarith [le_abs_self u]
    · have := sub_mul_abs_le_sawtooth (f := fun t ↦ |t - 1 / 2|) (L := 1)
        (x := fun n ↦ if n = 0 then 1 / 2 else 0) (t := u) (le_refl 1)
      norm_num [abs_of_nonneg hu.1] at this
      linarith
  have hinc : incumbent (fun t ↦ |t - 1 / 2|) (fun n ↦ if n = 0 then 1 / 2 else 0) 1 = 0 := by
    rw [BranchAndBound.incumbent_succ, BranchAndBound.incumbent_zero]
    norm_num
  refine ⟨LipschitzWith.of_le_add_mul 1 fun u v ↦ ?_, isMinOn_iff.2 fun u hu ↦ ?_,
    fun p hp ↦ ⟨fun hmin ↦ ?_, ?_⟩, ?_⟩
  · simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    linarith [abs_sub_le u v (1 / 2)]
  · simp only [sawtooth_zero, ↓reduceIte, sub_self, abs_zero, one_mul, zero_sub]
    norm_num
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  · have := isMinOn_iff.1 hmin 1 ⟨zero_le_one, le_rfl⟩
    rw [hF1 p hp, hF1 1 ⟨zero_le_one, le_rfl⟩] at this
    linarith [hp.2]
  · rintro rfl
    exact isMinOn_iff.2 fun u hu ↦ by
      rw [hF1 1 ⟨zero_le_one, le_rfl⟩, hF1 u hu]
      linarith [hu.2]
  refine ⟨fun u ↦ max (1 / 2 - u) (u - 1), ⟨?_, fun j hj ↦ ?_⟩, 3 / 4, ⟨by norm_num, by norm_num⟩,
    fun ψ hψ s hs ↦ ?_⟩
  · refine (LipschitzWith.of_le_add_mul 1 fun u v ↦ ?_).lipschitzOnWith
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    refine max_le ?_ ?_
    · linarith [le_max_left (1 / 2 - v) (v - 1), neg_abs_le (u - v)]
    · linarith [le_max_right (1 / 2 - v) (v - 1), le_abs_self (u - v)]
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num
  · rw [hinc]
    norm_num
    have hlip : ∀ u ∈ Icc (0 : ℝ) 1, ψ u - |s - u| ≤ ψ s := fun u hu ↦ by
      have := hψ.1.dist_le_mul s hs u hu
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
      linarith [neg_abs_le (ψ s - ψ u)]
    have h0 := hlip 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hlip (1 / 2) ⟨by norm_num, by norm_num⟩
    have h2 := hlip (5 / 6) ⟨by norm_num, by norm_num⟩
    have e0 : ψ 0 = 1 / 2 := by have := hψ.2 1 le_rfl; norm_num at this; exact this
    have e1 : ψ (1 / 2) = 0 := by have := hψ.2 0 (Nat.zero_le 1); norm_num at this; exact this
    rw [e0, sub_zero, abs_of_nonneg hs.1] at h0
    rw [e1] at h1
    rcases le_total s (1 / 2) with hs1 | hs1
    · linarith [min_le_left 0 (ψ (5 / 6))]
    rcases le_total s (5 / 6) with hs2 | hs2
    · rw [abs_of_nonpos (by linarith : s - 5 / 6 ≤ 0)] at h2
      rcases le_total 0 (ψ (5 / 6)) with hc | hc
      · rw [min_eq_left hc]; linarith
      · rw [min_eq_right hc]; linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ s - 5 / 6)] at h2
      linarith [min_le_right 0 (ψ (5 / 6)), hs.2]

end ConvexAnalysis
