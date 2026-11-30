/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Box
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The complexity of global optimization of Lipschitz functions

Nesterov's lower complexity bound for the global minimization of Lipschitz functions on the box
`[0, 1]ⁿ` ([Nesterov, Theorem 1.1.2][Nesterov]): a method that only evaluates `f` (a zero-order
oracle) and is allowed to choose every query from the values seen so far needs about
`(L / (2 ε))ⁿ` evaluations in the worst case to find a point whose value is within `ε` of the
minimum, for the class of functions that are `L`-Lipschitz in the sup norm. The proof is a
resisting oracle: it answers `0` to every query, and a tent function of depth `ε` around a point
that the method neither queried nor answered is invisible to the method.

## Main definitions

* `ConvexAnalysis.ZeroOrder.Method ι`: a deterministic **adaptive zero-order method** on `ι → ℝ`:
  a rule that chooses the next query point from the history of queried points and returned
  values, and a rule that chooses the answer from the history.
* `ConvexAnalysis.ZeroOrder.Method.history M f k`, `ConvexAnalysis.ZeroOrder.Method.query M f k`,
  `ConvexAnalysis.ZeroOrder.Method.output M f N`: the run of `M` on `f`: the history after `k`
  queries, the `k`-th query point, and the answer after `N` queries.

## Main statements

* `ConvexAnalysis.ZeroOrder.Method.history_eq_of_forall_lt`: a method sees `f` only through the
  values at its queries: if `f` and `g` agree at the queries of the run on `g`, the runs agree.
* `ConvexAnalysis.ZeroOrder.exists_forall_le_norm_sub_grid`: among the `(p + 1)ⁿ` points of a grid
  with spacing `2 r`, more points than the `N` given points are at distance at least `r` from all
  of them (pigeonhole).
* `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_output_eq_zero`: **the resisting oracle**. For
  every method and `N + 1 < (⌊L / (2 ε)⌋₊ + 1)ⁿ`, there is an `L`-Lipschitz `f` (on all of
  `ι → ℝ`, sup norm) that vanishes at the `N` queries of the method and at its answer, with
  minimum `-ε` on `[0, 1]ⁿ`; the run on `f` is the run on the zero function.
* `ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_lt_add`: **Nesterov's lower complexity
  bound** [Nesterov, Theorem 1.1.2][Nesterov], in a sharper form: a method that finds an answer
  `x̂` with `f x̂ - min f < ε` for every `f` that is `L`-Lipschitz on `[0, 1]ⁿ` after `N`
  queries has `(⌊L / (2 ε)⌋₊ + 1)ⁿ ≤ N + 1`;
  `ConvexAnalysis.ZeroOrder.floor_pow_le_of_forall_output_lt_add` is Nesterov's form
  `⌊L / (2 ε)⌋₊ⁿ ≤ N` for `n ≥ 1`.

## Implementation notes

* The model of methods. A method is the general iterative scheme (1.1.3) of
  [Nesterov, Section 1.1.2][Nesterov] with a zero-order oracle and the local black box concept:
  the only information is the list of pairs `(x j, f (x j))`, the latest first, and the next
  query and the answer are functions of it. The method is deterministic, and it may be
  adaptive. A method that stops after at most `N` queries on every function is covered by
  running it for exactly `N` steps (it repeats its last query), so the number `N` of queries is
  a parameter of the run, not of the method. Query points and answers may lie anywhere in
  `ι → ℝ`; methods that stay in the box are a special case, and the lower bound holds for all.
* Nesterov's proof places the tent in a sub-box of side `1 / p`, `p = ⌊L / (2 ε)⌋₊`, that
  contains no query. Closed sub-boxes overlap on their faces, so a query on a face meets several
  of them; the tent of depth `ε` and slope `L` is supported in the open ball of radius
  `ε / L ≤ 1 / (2 p)`, and open sub-boxes are disjoint, which repairs the count. Nesterov also
  assumes that the answer has value `0`, as when it is a queried point. Here the answer counts
  as a point to avoid, and the tent is centred at a point of the grid `{0, 2 r, 4 r, …}ⁿ`,
  `r = ε / L`, at distance at least `r` from the `N` queries and the answer. The grid has
  `(⌊L / (2 ε)⌋₊ + 1)ⁿ` points, more than the `p ⁿ` sub-boxes, so the bound is sharper than
  Nesterov's for `n ≥ 2`, and it is not vacuous for `n = 0` (where no query is needed, and
  Nesterov's statement fails) or for `ε > L / 2`.
* The upper bound of the uniform grid method ([Nesterov, Theorem 1.1.1][Nesterov]) and the
  comparison with the Lipschitz branch and bound method of `ConvexAnalysis.BranchAndBound` are
  not formalized here yet. The grid method with `p = ⌊L / (2 ε)⌋₊ + 1` points per coordinate
  reaches `f x̂ - min f ≤ L / (2 p) < ε` with `pⁿ` queries
  ([Nesterov, Corollary 1.1.1][Nesterov]), so the lower bound here is sharp up to one query.
  The Lipschitz branch and bound method reaches `ε`-optimality within
  `max 1 ((L / ε)ⁿ)` steps on `[0, 1]ⁿ`
  (`ConvexAnalysis.BranchAndBound.exists_lt_incumbent_sub_lipschitzBound_le`), two evaluations
  per step, which is at most `2ⁿ` times the lower bound per step: in the worst case it is
  optimal up to a factor `2` per dimension. Branch and bound is adaptive and may stop much
  earlier on easy functions; the lower bound is a statement about the worst case.
* Mathlib has no oracle or query complexity of optimization methods (searched on 2026-11-30:
  no pull request for "oracle complexity", "lower bound complexity optimization", "resisting
  oracle", "zero-order", "uniform grid" or "information-based complexity"; PR #20924 on
  oracle-based computation in `Computability/QueryComplexity`, upper bounds only, was closed).
  ReasBook formalizes parts of [Nesterov][Nesterov] (tag `v4.30.0`) but not Section 1.1.3;
  optlib formalizes upper complexity bounds of first-order methods only.

## References

* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Section 1.1.3 (Theorems 1.1.1 and 1.1.2, Corollary 1.1.1).

## Tags

global optimization, Lipschitz function, oracle complexity, lower complexity bound, resisting
oracle, zero-order method, black box
-/

@[expose] public section

open Set
open scoped NNReal

namespace ConvexAnalysis

namespace ZeroOrder

variable {ι : Type*}

/-- A deterministic **adaptive zero-order method** on `ι → ℝ`, the iterative scheme (1.1.3) of
[Nesterov, Section 1.1.2][Nesterov] with a zero-order oracle: `next h` is the next query point
and `answer h` the answer, both chosen from the history `h`, the list of the queried points with
their values `(x j, f (x j))`, the latest first. -/
structure Method (ι : Type*) where
  /-- The next query point, chosen from the history. -/
  next : List ((ι → ℝ) × ℝ) → ι → ℝ
  /-- The answer, chosen from the history. -/
  answer : List ((ι → ℝ) × ℝ) → ι → ℝ

namespace Method

/-- The history of the run of `M` on `f` after `k` queries: the queried points with the values
of `f` there, the latest first. -/
def history (M : Method ι) (f : (ι → ℝ) → ℝ) : ℕ → List ((ι → ℝ) × ℝ)
  | 0 => []
  | k + 1 => (M.next (history M f k), f (M.next (history M f k))) :: history M f k

/-- The `k`-th query point (from `0`) of the run of `M` on `f`. -/
def query (M : Method ι) (f : (ι → ℝ) → ℝ) (k : ℕ) : ι → ℝ :=
  M.next (M.history f k)

/-- The answer of `M` on `f` after `N` queries. -/
def output (M : Method ι) (f : (ι → ℝ) → ℝ) (N : ℕ) : ι → ℝ :=
  M.answer (M.history f N)

variable (M : Method ι) (f g : (ι → ℝ) → ℝ)

/-- The history after `k + 1` queries adds the `k`-th query and its value. -/
theorem history_succ (k : ℕ) :
    M.history f (k + 1) = (M.query f k, f (M.query f k)) :: M.history f k :=
  rfl

variable {M f g}

/-- A method sees `f` only through its values at the queries: if `f` and `g` agree at the first
`N` queries of the run of `M` on `g`, then the runs on `f` and `g` have the same history after
`N` queries. -/
theorem history_eq_of_forall_lt {N : ℕ} (h : ∀ k < N, f (M.query g k) = g (M.query g k)) :
    M.history f N = M.history g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have ih' := ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    rw [history_succ, history_succ, query, query, ih', ← query, h N (Nat.lt_succ_self N)]

/-- If `f` and `g` agree at the first `k` queries of the run of `M` on `g`, the `k`-th queries
agree. -/
theorem query_eq_of_forall_lt {k : ℕ} (h : ∀ j < k, f (M.query g j) = g (M.query g j)) :
    M.query f k = M.query g k := by
  rw [query, query, history_eq_of_forall_lt h]

/-- If `f` and `g` agree at the first `N` queries of the run of `M` on `g`, the answers after `N`
queries agree. -/
theorem output_eq_of_forall_lt {N : ℕ} (h : ∀ k < N, f (M.query g k) = g (M.query g k)) :
    M.output f N = M.output g N := by
  rw [output, output, history_eq_of_forall_lt h]

end Method

/-- **Pigeonhole on a grid.** For `N < (p + 1)ⁿ` points `x k` in `ι → ℝ` (`n` the cardinality of
`ι`, sup norm) and `r > 0`, some point `y` of the grid `{0, 2 r, …, 2 p r}ⁿ` has distance at
least `r` from every `x k`: two grid points have distance at least `2 r`, so each `x k` is at
distance `< r` from at most one of them. -/
theorem exists_forall_le_norm_sub_grid [Fintype ι] {N p : ℕ} {r : ℝ} (hr : 0 < r)
    (x : Fin N → ι → ℝ) (hN : N < (p + 1) ^ Fintype.card ι) :
    ∃ α : ι → Fin (p + 1), ∀ k, r ≤ ‖x k - fun i ↦ 2 * r * (α i : ℝ)‖ := by
  classical
  by_contra! h
  choose k hk using h
  have hinj : Function.Injective k := by
    intro α β hαβ
    funext i
    by_contra hne
    have h1 := hk α
    have h2 := hk β
    rw [hαβ] at h1
    have hdist : ‖(fun i ↦ 2 * r * (α i : ℝ)) - fun i ↦ 2 * r * (β i : ℝ)‖ < 2 * r := by
      rw [← dist_eq_norm] at h1 h2 ⊢
      calc _ ≤ dist (fun i ↦ 2 * r * (α i : ℝ)) (x (k β)) +
              dist (x (k β)) fun i ↦ 2 * r * (β i : ℝ) := dist_triangle _ _ _
        _ < r + r := by rw [dist_comm]; exact add_lt_add h1 h2
        _ = 2 * r := by ring
    have hi := norm_le_pi_norm ((fun i ↦ 2 * r * (α i : ℝ)) - fun i ↦ 2 * r * (β i : ℝ)) i
    rw [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * r)] at hi
    have hne' : ((α i : ℕ) : ℝ) ≠ ((β i : ℕ) : ℝ) := by
      rw [Ne, Nat.cast_inj]
      exact fun h ↦ hne (Fin.ext h)
    have hone : 1 ≤ |((α i : ℕ) : ℝ) - ((β i : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have : (α i : ℕ) + 1 ≤ β i := by exact_mod_cast hlt
        have : ((α i : ℕ) : ℝ) + 1 ≤ (β i : ℕ) := by exact_mod_cast this
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : (β i : ℕ) + 1 ≤ α i := by exact_mod_cast hlt
        have : ((β i : ℕ) : ℝ) + 1 ≤ (α i : ℕ) := by exact_mod_cast this
        rw [abs_of_nonneg (by linarith)]
        linarith
    have : 2 * r ≤ 2 * r * |((α i : ℕ) : ℝ) - ((β i : ℕ) : ℝ)| :=
      le_mul_of_one_le_right (by positivity) hone
    linarith
  have hcard := Fintype.card_le_of_injective k hinj
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  omega

/-- **The resisting oracle** of [Nesterov, Theorem 1.1.2][Nesterov]. For every zero-order method
`M`, every `ε > 0` and every number `N` of queries with `N + 1 < (⌊L / (2 ε)⌋₊ + 1)ⁿ` (`n` the
cardinality of `ι`), there is a function `f`, `L`-Lipschitz on all of `ι → ℝ` with the sup norm,
on which `M` runs as on the zero function, that vanishes at all `N` queries and at the answer
`M.output f N`, that is at least `-ε` everywhere, and that takes the value `-ε` at a point `y`
of the box `[0, 1]ⁿ`. So the answer is not better than `ε` above the minimum. The function is
the tent `x ↦ min 0 (L ‖x - y‖ - ε)`. Nesterov's statement has `N < ⌊L / (2 ε)⌋₊ⁿ`, which
implies the hypothesis here for `n ≥ 1`, and assumes that the answer has the value `0`. -/
theorem exists_lipschitzWith_output_eq_zero [Fintype ι] (M : Method ι) {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) {N : ℕ} (hN : N + 1 < (⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι) :
    ∃ f : (ι → ℝ) → ℝ, LipschitzWith L f ∧ M.history f N = M.history 0 N ∧
      (∀ k < N, f (M.query f k) = 0) ∧ f (M.output f N) = 0 ∧ (∀ x, -ε ≤ f x) ∧
      ∃ y ∈ Icc (0 : ι → ℝ) 1, f y = -ε := by
  have hL : (0 : ℝ) < L := by
    by_contra! h
    have h0 : (L : ℝ) / (2 * ε) < 1 :=
      (div_nonpos_of_nonpos_of_nonneg h (by positivity)).trans_lt one_pos
    rw [Nat.floor_eq_zero.2 h0] at hN
    simp at hN
  set p := ⌊(L : ℝ) / (2 * ε)⌋₊ with hp
  set r := ε / L with hr_def
  have hr : 0 < r := div_pos hε hL
  let pts : Fin (N + 1) → ι → ℝ := fun k ↦ if (k : ℕ) < N then M.query 0 k else M.output 0 N
  obtain ⟨α, hα⟩ := exists_forall_le_norm_sub_grid hr pts hN
  set y : ι → ℝ := fun i ↦ 2 * r * (α i : ℝ) with hy
  set f : (ι → ℝ) → ℝ := fun x ↦ min 0 ((L : ℝ) * ‖x - y‖ - ε) with hf
  have hlip : LipschitzWith L fun x : ι → ℝ ↦ (L : ℝ) * ‖x - y‖ - ε := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
      NNReal.abs_eq]
    gcongr
    simpa using abs_norm_sub_norm_le (a - y) (b - y)
  have hzero : ∀ z, r ≤ ‖z - y‖ → f z = 0 := by
    intro z hz
    refine min_eq_left ?_
    rw [hr_def, div_le_iff₀ hL] at hz
    linarith
  have hq : ∀ k < N, f (M.query 0 k) = (0 : (ι → ℝ) → ℝ) (M.query 0 k) := by
    intro k hk
    have := hα ⟨k, Nat.lt_succ_of_lt hk⟩
    simp only [pts, hk, ↓reduceIte] at this
    exact hzero _ this
  have hhist : M.history f N = M.history 0 N := Method.history_eq_of_forall_lt hq
  refine ⟨f, hlip.const_min 0, hhist, fun k hk ↦ ?_, ?_, fun x ↦ ?_, y, ?_, ?_⟩
  · rw [Method.query_eq_of_forall_lt fun j hj ↦ hq j (hj.trans hk)]
    exact hq k hk
  · rw [Method.output, hhist]
    have := hα ⟨N, Nat.lt_succ_self N⟩
    simp only [pts, lt_irrefl, ↓reduceIte] at this
    exact hzero _ this
  · have := mul_nonneg (NNReal.coe_nonneg L) (norm_nonneg (x - y))
    exact le_min (by linarith) (by linarith)
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [Pi.zero_apply, hy]
      positivity
    · have hαi : ((α i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 (α i).2)
      have hpL : (p : ℝ) ≤ L / (2 * ε) := Nat.floor_le (by positivity)
      simp only [Pi.one_apply, hy]
      calc 2 * r * ((α i : ℕ) : ℝ) ≤ 2 * r * (L / (2 * ε)) := by gcongr; exact hαi.trans hpL
        _ = 1 := by rw [hr_def]; field_simp
  · simp only [hf, sub_self, norm_zero, mul_zero, zero_sub]
    exact min_eq_right (by linarith)

/-- **Nesterov's lower complexity bound** for global optimization
[Nesterov, Theorem 1.1.2][Nesterov], sharper form: if a zero-order method `M` finds, after `N`
queries, an answer within less than `ε` of every value on the box `[0, 1]ⁿ`, for every `f` that
is `L`-Lipschitz on the box in the sup norm, then `(⌊L / (2 ε)⌋₊ + 1)ⁿ ≤ N + 1`. The uniform grid
method needs `(⌊L / (2 ε)⌋₊ + 1)ⁿ` queries for this ([Nesterov, Corollary 1.1.1][Nesterov]), so
the bound is sharp up to one query. -/
theorem pow_le_of_forall_output_lt_add [Fintype ι] (M : Method ι) {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) {N : ℕ}
    (hM : ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
      ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε) :
    (⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι ≤ N + 1 := by
  by_contra! h
  obtain ⟨f, hf, -, -, h0, -, y, hy, hfy⟩ := exists_lipschitzWith_output_eq_zero M hε h
  have := hM f hf.lipschitzOnWith y hy
  rw [h0, hfy] at this
  linarith

/-- **Nesterov's lower complexity bound** for global optimization in the form of
[Nesterov, Theorem 1.1.2][Nesterov]: in dimension `n ≥ 1`, a zero-order method that finds, after
`N` queries, an answer within less than `ε` of the minimum on `[0, 1]ⁿ` for every `f` that is
`L`-Lipschitz on the box in the sup norm needs `⌊L / (2 ε)⌋₊ⁿ ≤ N` queries. Nesterov assumes
`ε < L / 2`, which makes the bound positive; it holds for all `ε > 0`.
`ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_lt_add` is sharper. -/
theorem floor_pow_le_of_forall_output_lt_add [Fintype ι] [Nonempty ι] (M : Method ι) {L : ℝ≥0}
    {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hM : ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
      ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε) :
    ⌊(L : ℝ) / (2 * ε)⌋₊ ^ Fintype.card ι ≤ N := by
  have h := pow_le_of_forall_output_lt_add M hε hM
  have hlt := Nat.pow_lt_pow_left (Nat.lt_add_one ⌊(L : ℝ) / (2 * ε)⌋₊)
    (Fintype.card_ne_zero (α := ι))
  omega

end ZeroOrder

end ConvexAnalysis
