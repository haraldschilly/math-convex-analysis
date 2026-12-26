/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Box
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.MinMax
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The complexity of global optimization of Lipschitz functions

The analytical complexity of the global minimization of Lipschitz functions on the box `[0, 1]ⁿ`
([Nesterov, Section 1.1.3][Nesterov]), determined exactly. A zero-order method evaluates `f` at
query points, each chosen from the values seen so far, and then answers with a point `x̂`. For the
class of functions that are `L`-Lipschitz on `[0, 1]ⁿ` in the sup norm and the goal
`f x̂ - min f < ε`, the least number of queries that suffices for every function is
`(⌊L / (2 ε)⌋₊ + 1)ⁿ`, for methods that answer with one of their queries and for methods that
may answer anywhere alike; the only exception is that the latter need no query if `n = 0` or
`ε > L / 2`. The upper bound is the uniform grid method ([Nesterov, Theorem 1.1.1][Nesterov] and
[Nesterov, Corollary 1.1.1][Nesterov]). The lower bound sharpens
[Nesterov, Theorem 1.1.2][Nesterov]; its proof is a resisting oracle: it answers `0` to every
query, and a function of slope `L` that vanishes at the queries, but whose value at the answer is
`ε` above its value somewhere else in the box, is invisible to the method.

In the form of an optimal worst-case error the value is classical: for methods that answer with
the best query it is due to Sukharev ([Sukharev1971], with the covering of the cube in (2.7)),
and for adaptive methods that may answer anywhere to Novak
([Novak, Proposition 1.3.6 (2) and the Example after it][Novak1988]; the Example gives the
covering radius `1 / (2 m)` of the cube for `mⁿ ≤ N < (m + 1)ⁿ` points), whose proof uses the
same idea as `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_add_le_output`. The exact complexity
for the non-strict goal `f x̂ - min f ≤ ε` (`ConvexAnalysis.ZeroOrder.isLeast_ite_ceil_pow`) is
equivalent to their results. The strict goal needs one fact more. The optimal error is an
infimum over methods of the worst-case error, a supremum over the class, and Novak proves his
lower bound by contradiction with a slack. A method whose worst-case error is exactly `ε` fails
the strict goal only if the supremum is attained, by a function on which its error is at least
`ε`. This matters when `L / (2 ε)` is an integer, and the resisting oracle here supplies such a
function for every method.

## Main definitions

* `ConvexAnalysis.ZeroOrder.Method ι`: a deterministic **adaptive zero-order method** on `ι → ℝ`:
  a rule that chooses the next query point from the history of queried points and returned
  values, and a rule that chooses the answer from the history.
* `ConvexAnalysis.ZeroOrder.Method.history M f k`, `ConvexAnalysis.ZeroOrder.Method.query M f k`,
  `ConvexAnalysis.ZeroOrder.Method.output M f N`: the run of `M` on `f`: the history after `k`
  queries, the `k`-th query point, and the answer after `N` queries.
* `ConvexAnalysis.ZeroOrder.bestPoint h`: a point of least value in a history `h`.
* `ConvexAnalysis.ZeroOrder.gridPoint p α`: the `pⁿ` points
  `x_α = ((2 α₁ + 1) / (2 p), …, (2 αₙ + 1) / (2 p))` of the uniform grid.
* `ConvexAnalysis.ZeroOrder.gridMethod p`: the **uniform grid method** `G(p)` of
  [Nesterov, (1.1.6)][Nesterov]: it queries the `pⁿ` grid points and answers with one of least
  value.
* `ConvexAnalysis.ZeroOrder.centerMethod`: the method that ignores the values and answers with
  the centre `(1/2, …, 1/2)` of the box; with no query it reaches the goal whenever some method
  does.

## Main statements

* `ConvexAnalysis.ZeroOrder.Method.history_eq_of_forall_lt`: a method sees `f` only through the
  values at its queries: if `f` and `g` agree at the queries of the run on `g`, the runs agree.
* `ConvexAnalysis.ZeroOrder.output_gridMethod_le_add`: **the uniform grid method**
  [Nesterov, Theorem 1.1.1][Nesterov]: for `p ≥ 1`, after the `pⁿ` grid points the answer `x̂`
  of `G(p)` satisfies `f x̂ ≤ f y + L / (2 p)` for all `y` in the box, and it lies in the box
  (`ConvexAnalysis.ZeroOrder.output_gridMethod_mem_Icc`);
  `ConvexAnalysis.ZeroOrder.output_gridMethod_lt_add` is [Nesterov, Corollary 1.1.1][Nesterov]
  for the strict goal: `p = ⌊L / (2 ε)⌋₊ + 1` gives `f x̂ < f y + ε`.
* `ConvexAnalysis.ZeroOrder.exists_forall_le_norm_sub_grid`: if `N < (p + 1)ⁿ`, some point of the
  grid `{0, 2 r, …, 2 p r}ⁿ` is at distance at least `r` from all `N` given points (pigeonhole).
* `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_forall_eq_zero`: **the resisting oracle**: for
  fewer than `(⌊L / (2 ε)⌋₊ + 1)ⁿ` points there is an `L`-Lipschitz `f` (on all of `ι → ℝ`, sup
  norm) that vanishes at them and has minimum `-ε` on `[0, 1]ⁿ`.
  `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_query_eq_zero` and
  `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_output_eq_zero` apply it to the queries of a
  method, and to the queries and the answer;
  `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_add_le_output` defeats an answer anywhere
  without the extra point, for `1 ≤ N < (⌊L / (2 ε)⌋₊ + 1)ⁿ` queries.
* `ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_eq_query`: **the lower bound for methods that
  answer with a query**: such a method that is strictly `ε`-accurate after `N` queries on every
  function that is `L`-Lipschitz on all of `ι → ℝ` has `(⌊L / (2 ε)⌋₊ + 1)ⁿ ≤ N`; a fortiori if it
  is strictly `ε`-accurate on every function that is `L`-Lipschitz on `[0, 1]ⁿ`.
* `ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_lt_add_of_two_mul_le`: **the lower bound for
  all methods**: for `n ≥ 1` and `ε ≤ L / 2`, `(⌊L / (2 ε)⌋₊ + 1)ⁿ ≤ N`, a sharper form of
  [Nesterov, Theorem 1.1.2][Nesterov];
  `ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_lt_add_of_ne_zero` is the same bound for
  `N ≥ 1` and all `n`, `L` and `ε`; `ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_lt_add` is
  the weaker `(⌊L / (2 ε)⌋₊ + 1)ⁿ ≤ N + 1` for all `N`, and
  `ConvexAnalysis.ZeroOrder.floor_pow_le_of_forall_output_lt_add` Nesterov's form
  `⌊L / (2 ε)⌋₊ⁿ ≤ N` for `n ≥ 1`. Like the first, these bounds assume accuracy only on the
  functions that are `L`-Lipschitz on all of `ι → ℝ`.
* `ConvexAnalysis.ZeroOrder.isLeast_pow_output_eq_query`: **the exact complexity for methods that
  answer with a query**: the least number of queries with which a method answers with a query
  and is strictly `ε`-accurate on every function that is `L`-Lipschitz on `[0, 1]ⁿ` is
  `(⌊L / (2 ε)⌋₊ + 1)ⁿ`.
* `ConvexAnalysis.ZeroOrder.isLeast_pow_of_two_mul_le`: **the exact complexity for all methods**:
  for `n ≥ 1` and `ε ≤ L / 2`, the least number of queries with which a method that may answer
  anywhere is strictly `ε`-accurate is also `(⌊L / (2 ε)⌋₊ + 1)ⁿ`;
  `ConvexAnalysis.ZeroOrder.exists_forall_output_zero_lt_add_iff`: no query is needed if and only
  if `n = 0` or `ε > L / 2`; `ConvexAnalysis.ZeroOrder.isLeast_ite_pow` combines both cases.
* `ConvexAnalysis.ZeroOrder.isLeast_ceil_pow_output_eq_query` and
  `ConvexAnalysis.ZeroOrder.isLeast_ite_ceil_pow`: **the exact complexity for the non-strict goal**
  `f x̂ - min f ≤ ε` (`L > 0` for the first): `⌈L / (2 ε)⌉₊ⁿ` for methods that answer with a query,
  and for methods that may answer anywhere `0` if `n = 0` or `ε ≥ L / 2` and `⌈L / (2 ε)⌉₊ⁿ`
  otherwise; the uniform grid method with `⌈L / (2 ε)⌉₊` points per coordinate attains it
  (`ConvexAnalysis.ZeroOrder.output_gridMethod_ceil_le_add`).
* `ConvexAnalysis.ZeroOrder.isLeast_pow_output_eq_query_mem_Icc`,
  `ConvexAnalysis.ZeroOrder.isLeast_pow_of_two_mul_le_mem_Icc`,
  `ConvexAnalysis.ZeroOrder.isLeast_ite_pow_mem_Icc`,
  `ConvexAnalysis.ZeroOrder.isLeast_ceil_pow_output_eq_query_mem_Icc` and
  `ConvexAnalysis.ZeroOrder.isLeast_ite_ceil_pow_mem_Icc`: **the same exact complexities for
  methods that answer in the box**, as the goal of [Nesterov, Theorem 1.1.2][Nesterov] and
  [Nesterov, (1.1.7)][Nesterov] asks.
* `ConvexAnalysis.ZeroOrder.exists_forall_norm_sub_gridPoint_two_le`: the closed boxes in the
  proof of [Nesterov, Theorem 1.1.2][Nesterov] overlap: for `p = 2` one point meets all `2ⁿ`.
* `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_lt_output`,
  `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_lt_output_find`: **no exact method with finitely
  many evaluations** ([HT, Theorem XI.1][HT], for `n ≥ 1` and `L > 0`), for a fixed number of
  evaluations and for a number that a stopping rule chooses from the values seen.

## Implementation notes

* The model of methods. A method is the general iterative scheme (1.1.3) of
  [Nesterov, Section 1.1.2][Nesterov] with a zero-order oracle and the local black box concept:
  the only information is the list of pairs `(x j, f (x j))`, the latest first, and the next
  query and the answer are functions of it. The method is deterministic, and it may be
  adaptive. A method that stops after at most `N` queries on every function is covered by
  padding: it makes further queries, whose values it ignores, until `N` queries are made; so the
  number `N` of queries is a parameter of the run, not of the method. A method with a stopping
  rule, whose number of queries depends on the values seen and need not be bounded, appears in
  `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_lt_output_find`. Query points and answers
  may lie anywhere in `ι → ℝ`, and the functions of the class are `L`-Lipschitz on `[0, 1]ⁿ` and
  arbitrary outside. Nesterov's goal, in the class `P∞` of [Nesterov, Theorem 1.1.2][Nesterov]
  and in [Nesterov, (1.1.7)][Nesterov], also asks for `x̂ ∈ [0, 1]ⁿ`. The `_mem_Icc` variants of
  the exact complexities add this condition and have the same values, since the uniform grid
  method and `ConvexAnalysis.ZeroOrder.centerMethod` query and answer in the box. The lower
  bounds need the accuracy only on the functions that are `L`-Lipschitz on all of `ι → ℝ`, as
  the resisting functions are, and the uniform grid method is accurate on the larger class, so
  the exact complexities are the same for the class of globally `L`-Lipschitz functions. The
  goal is strict, `f x̂ - min f < ε`, as in [Nesterov, Theorem 1.1.2][Nesterov]; the goal (1.1.7) of
  [Nesterov, Corollary 1.1.1][Nesterov] is `f x̂ - min f ≤ ε`. The results for it follow from
  those for the strict goal with a slightly larger `ε'`
  (`ConvexAnalysis.ZeroOrder.exists_lt_ceil_le_floor_add_one`).
* Two repairs of Nesterov's proof of the lower bound. With `p = ⌊L / (2 ε)⌋₊`, it counts test
  points in the `pⁿ` closed boxes `X_α = {x : ‖x - x_α‖ ≤ 1 / (2 p)}` of the uniform grid and
  places the tent `x ↦ min 0 (L ‖x - x*‖ - ε)` at the centre `x*` of a box without test points.
  (a) Closed boxes overlap on their faces, so fewer than `pⁿ` test points need not leave a box
  free (`ConvexAnalysis.ZeroOrder.exists_forall_norm_sub_gridPoint_two_le`: for `p = 2` the
  centre of `[0, 1]ⁿ` lies in all of them). The tent is nonzero only in the open box of radius
  `ε / L ≤ 1 / (2 p)`, and open boxes are disjoint, so counting in open boxes repairs the proof.
  (b) The proof uses that the answer has the value `0` of the resisting oracle. If the output is
  the pair `(x̄, f(x̄))`, as in (1.1.6), the answer is a test point and this holds; it is a gap
  only once a method may answer at a point `x̂` that it did not query, as in the model here.
  `ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_eq_query` assumes that the answer is a query
  and avoids the queries only; `ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_lt_add` avoids
  the `N` queries and the answer with the tent, which costs one point;
  `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_add_le_output` costs nothing: it replaces the
  query nearest to `x̂` by `x̂` in the count, and a function that rises by up to `ε` from the
  queries towards `x̂` and falls towards an avoided grid point makes up the difference.
* The sharper count. The tent is centred at a point of the grid `{0, 2 r, 4 r, …}ⁿ`,
  `r = ε / L`, at distance at least `r` from the points to avoid; the grid has
  `(⌊L / (2 ε)⌋₊ + 1)ⁿ` points in `[0, 1]ⁿ`, more than the `⌊L / (2 ε)⌋₊ⁿ` boxes of Nesterov's
  proof, and exactly as many as the uniform grid method needs. Edge cases: for `n = 0` the box is
  one point: a method that answers with a query needs one query, a general method none, so
  Nesterov's form `⌊L / (2 ε)⌋₊ⁿ ≤ N` fails for general methods. For `ε > L / 2`, which includes
  `L = 0`, `⌊L / (2 ε)⌋₊ = 0`: one query at the centre of the box suffices, and a general method
  needs none, as it can answer with the centre. These are the only cases in which the two kinds
  of methods differ. For `n ≥ 1` and `ε = L / 2` (so `L > 0`), `⌊L / (2 ε)⌋₊ = 1`: every method
  needs `2ⁿ` queries (and the grid method `G(2)` suffices), where the formula `⌊L / (2 ε)⌋₊ⁿ` of
  Nesterov's bound gives `1` (his theorem assumes `ε < L / 2`).
* The Lipschitz branch and bound method reaches the non-strict goal `f x̂ - min f ≤ ε` on
  `[0, 1]ⁿ` at a step `k < max 1 ((L / ε)ⁿ)`, counted from `0`
  (`ConvexAnalysis.BranchAndBound.exists_lt_incumbent_sub_lipschitzBound_le`), and it answers
  with a test point. As `(L / ε)ⁿ = 2ⁿ (L / (2 ε))ⁿ`, for `L > 0` its number `k + 1` of steps is
  at most `2ⁿ` times the exact complexity `⌈L / (2 ε)⌉₊ⁿ` of the non-strict goal for such methods
  (`ConvexAnalysis.ZeroOrder.isLeast_ceil_pow_output_eq_query`). Each step bisects the selected
  box and evaluates `f` at the centres of the two halves, whose bounds need these values, so up
  to the test at step `k` it makes `2 k + 1` evaluations, less than `2ⁿ⁺¹` times the exact
  complexity; this count of evaluations is not formalized. Branch and bound is adaptive and may
  stop much earlier on easy functions; the lower bound is a statement about the worst case.
* Mathlib has no oracle or query complexity of optimization methods (searched on 2026-11-30:
  no pull request for "oracle complexity", "lower bound complexity optimization", "resisting
  oracle", "zero-order", "uniform grid" or "information-based complexity"; PR #20924 on
  oracle-based computation in `Computability/QueryComplexity`, upper bounds only, was closed).
  ReasBook (branch `v4.30.0`) proves the results of [Nesterov, Section 1.1.3][Nesterov] in their
  printed form: the uniform grid method with at most `(⌊L / (2ε)⌋ + 1)ⁿ` calls and the lower bound
  `⌊L / (2ε)⌋ⁿ` for `ε < L / 2` (its Theorem 1.3.6, Corollary 1.3.8 and Theorem 1.3.9). The exact
  complexity here was not found there. optlib formalizes upper complexity bounds of first-order
  methods only.

## References

* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Section 1.1.2 (the scheme (1.1.3)) and Section 1.1.3 ((1.1.6), (1.1.7), Theorems 1.1.1 and
  1.1.2, Corollary 1.1.1).
* [A. G. Sukharev, *Optimal strategies of the search for an extremum*][Sukharev1971], USSR
  Comput. Math. Math. Phys. 11(4), 1971.
* [E. Novak, *Deterministic and Stochastic Error Bounds in Numerical Analysis*][Novak1988],
  Lecture Notes in Mathematics 1349, Springer, 1988, Proposition 1.3.6 and the Example after it.
* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer,
  1996, Section XI.1 (Theorem XI.1 and the definition (1)).

## Tags

global optimization, Lipschitz function, oracle complexity, lower complexity bound, upper
complexity bound, resisting oracle, uniform grid method, zero-order method, black box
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

/-- A point of least value in a history `h`: the point of the first entry of `h` with the least
value (in a run, the latest query of least value), and `0` for the empty history. The uniform
grid method `ConvexAnalysis.ZeroOrder.gridMethod` answers with it. -/
noncomputable def bestPoint (h : List ((ι → ℝ) × ℝ)) : ι → ℝ :=
  ((h.argmin Prod.snd).map Prod.fst).getD 0

/-- In a nonempty history, `ConvexAnalysis.ZeroOrder.bestPoint` is the point of an entry whose
value is least. -/
theorem exists_mem_bestPoint_eq {h : List ((ι → ℝ) × ℝ)} (hh : h ≠ []) :
    ∃ a ∈ h, bestPoint h = a.1 ∧ ∀ b ∈ h, a.2 ≤ b.2 := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (mt (List.argmin_eq_none (f := Prod.snd)).1 hh)
  exact ⟨a, List.argmin_mem ha, by simp [bestPoint, ha],
    fun b hb ↦ List.le_of_mem_argmin hb ha⟩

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

/-- The history before the first query is empty. -/
@[simp]
theorem history_zero : M.history f 0 = [] :=
  rfl

/-- The history after `k + 1` queries adds the `k`-th query and its value. -/
theorem history_succ (k : ℕ) :
    M.history f (k + 1) = (M.query f k, f (M.query f k)) :: M.history f k :=
  rfl

/-- The history after `N` queries has `N` entries. -/
@[simp]
theorem length_history (N : ℕ) : (M.history f N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [history_succ, List.length_cons, ih]

variable {M f g}

/-- The entries of the history after `N` queries are the first `N` queries with their values. -/
theorem mem_history {N : ℕ} {a : (ι → ℝ) × ℝ} :
    a ∈ M.history f N ↔ ∃ k < N, a = (M.query f k, f (M.query f k)) := by
  induction N with
  | zero => simp [history]
  | succ N ih =>
    rw [history_succ, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨N, Nat.lt_succ_self N, h⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact Or.inr ⟨k, hk, h⟩
      · exact Or.inl h

/-- A method that answers with `ConvexAnalysis.ZeroOrder.bestPoint` answers, after `N ≥ 1`
queries, with one of its queries, and with one of least value. -/
theorem exists_output_eq_query_of_answer_eq_bestPoint (hM : M.answer = bestPoint) {N : ℕ}
    (hN : 0 < N) (f : (ι → ℝ) → ℝ) :
    ∃ k < N, M.output f N = M.query f k ∧ ∀ j < N, f (M.output f N) ≤ f (M.query f j) := by
  have hne : M.history f N ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_history]; exact hN)
  obtain ⟨a, ha, hout, hle⟩ := exists_mem_bestPoint_eq hne
  obtain ⟨k, hk, rfl⟩ := mem_history.1 ha
  have hout' : M.output f N = M.query f k := by rw [output, hM, hout]
  refine ⟨k, hk, hout', fun j hj ↦ ?_⟩
  rw [hout']
  exact hle _ (mem_history.2 ⟨j, hj, rfl⟩)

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

/-- If the runs of `M` on `f` and `g` have the same history after `N` queries, they have the same
history after every `k ≤ N` queries. -/
theorem history_eq_of_le {k N : ℕ} (hkN : k ≤ N) (h : M.history f N = M.history g N) :
    M.history f k = M.history g k := by
  induction N with
  | zero => rwa [Nat.le_zero.1 hkN]
  | succ N ih =>
    rcases Nat.of_le_succ hkN with hk | rfl
    · rw [history_succ, history_succ] at h
      exact ih hk (List.cons.inj h).2
    · exact h

end Method

/-! ### The uniform grid method -/

/-- The points `x_α = ((2 α₁ + 1) / (2 p), …, (2 αₙ + 1) / (2 p))` of the uniform grid of
[Nesterov, (1.1.6)][Nesterov], for `α : ι → Fin p` (Nesterov's indices are `αᵢ + 1`): the
centres of the `pⁿ` cubes of side `1 / p` into which the grid divides `[0, 1]ⁿ`. -/
noncomputable def gridPoint (p : ℕ) (α : ι → Fin p) : ι → ℝ :=
  fun i ↦ (2 * ((α i : ℕ) : ℝ) + 1) / (2 * p)

/-- The grid points lie in the box `[0, 1]ⁿ`. -/
theorem gridPoint_mem_Icc {p : ℕ} (α : ι → Fin p) : gridPoint p α ∈ Icc (0 : ι → ℝ) 1 := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.zero_apply, gridPoint]
    positivity
  · have h := (α i).2
    have hp : (0 : ℝ) < p := by exact_mod_cast Nat.zero_lt_of_lt h
    have h' : ((α i : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast h
    simp only [Pi.one_apply, gridPoint]
    rw [div_le_one (by positivity)]
    linarith

/-- The closed cubes of side `1 / p` around the grid points cover `[0, 1]ⁿ`
(the first step of the proof of [Nesterov, Theorem 1.1.1][Nesterov]): every point of the box is
at distance at most `1 / (2 p)` from a grid point, in the sup norm. -/
theorem exists_norm_sub_gridPoint_le [Fintype ι] {p : ℕ} (hp : 0 < p) {y : ι → ℝ}
    (hy : y ∈ Icc (0 : ι → ℝ) 1) : ∃ α : ι → Fin p, ‖y - gridPoint p α‖ ≤ 1 / (2 * p) := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  refine ⟨fun i ↦ ⟨min ⌊p * y i⌋₊ (p - 1), (min_le_right _ _).trans_lt (Nat.sub_lt hp one_pos)⟩,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_⟩
  simp only [Pi.sub_apply, gridPoint, Real.norm_eq_abs]
  have hy0 : 0 ≤ y i := hy.1 i
  have hy1 : y i ≤ 1 := hy.2 i
  have h0 : ((min ⌊p * y i⌋₊ (p - 1) : ℕ) : ℝ) ≤ p * y i :=
    (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have h1 : p * y i ≤ ((min ⌊p * y i⌋₊ (p - 1) : ℕ) : ℝ) + 1 := by
    rcases min_cases ⌊p * y i⌋₊ (p - 1) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      exact (Nat.lt_floor_add_one _).le
    · rw [h, Nat.cast_sub hp, Nat.cast_one, sub_add_cancel]
      nlinarith
  have heq : y i - (2 * ((min ⌊p * y i⌋₊ (p - 1) : ℕ) : ℝ) + 1) / (2 * p) =
      (2 * (p * y i) - 2 * ((min ⌊p * y i⌋₊ (p - 1) : ℕ) : ℝ) - 1) / (2 * p) := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * p)]
  gcongr
  rw [abs_le]
  constructor <;> linarith

/-- A fixed enumeration `Fin (pⁿ) ≃ (ι → Fin p)` of the multi-indices of the uniform grid: the
order in which the uniform grid method queries the grid points. -/
noncomputable def gridIndex [Fintype ι] (p : ℕ) : Fin (p ^ Fintype.card ι) ≃ (ι → Fin p) := by
  classical
  exact (Fintype.equivFinOfCardEq (by simp)).symm

/-- The **uniform grid method** `G(p)` of [Nesterov, (1.1.6)][Nesterov]: it queries the
`pⁿ` grid points `ConvexAnalysis.ZeroOrder.gridPoint p α` in the order of
`ConvexAnalysis.ZeroOrder.gridIndex p` (and the point `0` if it runs longer), and answers with a
queried point of least value, `ConvexAnalysis.ZeroOrder.bestPoint`. It is not adaptive: its
queries do not depend on the values. -/
noncomputable def gridMethod [Fintype ι] (p : ℕ) : Method ι where
  next h := if hk : h.length < p ^ Fintype.card ι then gridPoint p (gridIndex p ⟨h.length, hk⟩)
    else 0
  answer := bestPoint

/-- The first `pⁿ` queries of the uniform grid method are the grid points. -/
theorem query_gridMethod_of_lt [Fintype ι] {p k : ℕ} (hk : k < p ^ Fintype.card ι)
    (f : (ι → ℝ) → ℝ) : (gridMethod p).query f k = gridPoint p (gridIndex p ⟨k, hk⟩) := by
  simp [Method.query, gridMethod, hk]

/-- The queries of the uniform grid method lie in the box `[0, 1]ⁿ`. -/
theorem query_gridMethod_mem_Icc [Fintype ι] (p k : ℕ) (f : (ι → ℝ) → ℝ) :
    (gridMethod p).query f k ∈ Icc (0 : ι → ℝ) 1 := by
  by_cases hk : k < p ^ Fintype.card ι
  · rw [query_gridMethod_of_lt hk]
    exact gridPoint_mem_Icc _
  · simp only [Method.query, gridMethod, Method.length_history, hk, ↓reduceDIte]
    exact ⟨le_rfl, zero_le_one⟩

/-- After `N ≥ 1` queries, the uniform grid method answers with one of its queries, and with one
of least value. -/
theorem exists_output_gridMethod_eq_query [Fintype ι] (p : ℕ) {N : ℕ} (hN : 0 < N)
    (f : (ι → ℝ) → ℝ) :
    ∃ k < N, (gridMethod p).output f N = (gridMethod p).query f k ∧
      ∀ j < N, f ((gridMethod p).output f N) ≤ f ((gridMethod p).query f j) :=
  Method.exists_output_eq_query_of_answer_eq_bestPoint rfl hN f

/-- The answer of the uniform grid method lies in the box `[0, 1]ⁿ`. -/
theorem output_gridMethod_mem_Icc [Fintype ι] (p N : ℕ) (f : (ι → ℝ) → ℝ) :
    (gridMethod p).output f N ∈ Icc (0 : ι → ℝ) 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Method.output, Method.history, gridMethod, bestPoint, List.argmin_nil,
      Option.map_none, Option.getD_none]
    exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨k, -, hk, -⟩ := exists_output_gridMethod_eq_query p hN f
    rw [hk]
    exact query_gridMethod_mem_Icc p k f

/-- **The uniform grid method** [Nesterov, Theorem 1.1.1][Nesterov]: for `p ≥ 1` and every `f`
that is `L`-Lipschitz on `[0, 1]ⁿ` in the sup norm, the answer `x̂` of `G(p)` after the `pⁿ` grid
points (or after more queries) is at most `L / (2 p)` above every value of `f` on the box. The
answer lies in the box (`ConvexAnalysis.ZeroOrder.output_gridMethod_mem_Icc`) and is one of the
queries (`ConvexAnalysis.ZeroOrder.exists_output_gridMethod_eq_query`). -/
theorem output_gridMethod_le_add [Fintype ι] {p N : ℕ} (hp : 0 < p)
    (hN : p ^ Fintype.card ι ≤ N) {L : ℝ≥0} {f : (ι → ℝ) → ℝ}
    (hf : LipschitzOnWith L f (Icc 0 1)) {y : ι → ℝ} (hy : y ∈ Icc (0 : ι → ℝ) 1) :
    f ((gridMethod p).output f N) ≤ f y + L / (2 * p) := by
  have hN0 : 0 < N := (pow_pos hp _).trans_le hN
  obtain ⟨-, -, -, hmin⟩ := exists_output_gridMethod_eq_query p hN0 f
  obtain ⟨α, hα⟩ := exists_norm_sub_gridPoint_le hp hy
  have hk := ((gridIndex p).symm α).2
  have hq : (gridMethod p).query f ((gridIndex p).symm α) = gridPoint p α := by
    rw [query_gridMethod_of_lt hk]
    simp
  have h1 := hmin _ (hk.trans_le hN)
  rw [hq] at h1
  have h2 := hf.dist_le_mul _ (gridPoint_mem_Icc α) y hy
  rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at h2
  have h3 : f (gridPoint p α) - f y ≤ L * (1 / (2 * p)) :=
    (le_abs_self _).trans (h2.trans (by gcongr))
  rw [mul_one_div] at h3
  linarith

/-- **The uniform grid method** with `p = ⌊L / (2 ε)⌋₊ + 1` points per coordinate is strictly
`ε`-accurate after `(⌊L / (2 ε)⌋₊ + 1)ⁿ` queries, for every `f` that is `L`-Lipschitz on
`[0, 1]ⁿ` in the sup norm: [Nesterov, Corollary 1.1.1][Nesterov], with the strict goal
`f x̂ - min f < ε` of [Nesterov, Theorem 1.1.2][Nesterov] instead of `≤ ε`. -/
theorem output_gridMethod_lt_add [Fintype ι] {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    {f : (ι → ℝ) → ℝ} (hf : LipschitzOnWith L f (Icc 0 1)) {y : ι → ℝ}
    (hy : y ∈ Icc (0 : ι → ℝ) 1) :
    f ((gridMethod (⌊(L : ℝ) / (2 * ε)⌋₊ + 1)).output f
      ((⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι)) < f y + ε := by
  have h := output_gridMethod_le_add (p := ⌊(L : ℝ) / (2 * ε)⌋₊ + 1) (Nat.succ_pos _) le_rfl hf hy
  have hlt : (L : ℝ) / (2 * ε) < ⌊(L : ℝ) / (2 * ε)⌋₊ + 1 := Nat.lt_floor_add_one _
  have hp : (L : ℝ) / (2 * ((⌊(L : ℝ) / (2 * ε)⌋₊ + 1 : ℕ) : ℝ)) < ε := by
    push_cast
    rw [div_lt_iff₀ (by positivity)] at hlt ⊢
    nlinarith
  linarith

/-! ### The lower bound -/

/-- **The closed boxes in Nesterov's proof overlap.** The proof of
[Nesterov, Theorem 1.1.2][Nesterov] counts test points in the closed boxes
`X_α = {x : ‖x - x_α‖ ≤ 1 / (2 p)}` around the grid points `x_α`
(`ConvexAnalysis.ZeroOrder.gridPoint`) and concludes from `N < pⁿ` test points that some box
contains none. This fails: for `p = 2` the centre `(1/2, …, 1/2)` of `[0, 1]ⁿ` lies in all `2ⁿ`
boxes, so a single test point meets all of them (in dimension `1` the boxes are `[0, 1/2]` and
`[1/2, 1]`). The theorem holds nevertheless: the tent of the proof is nonzero only in the open
box of radius `ε / L ≤ 1 / (2 p)`, and open boxes are disjoint; see
`ConvexAnalysis.ZeroOrder.exists_lipschitzWith_forall_eq_zero`. -/
theorem exists_forall_norm_sub_gridPoint_two_le [Fintype ι] :
    ∃ x : ι → ℝ, ∀ α : ι → Fin 2, ‖x - gridPoint 2 α‖ ≤ 1 / (2 * 2) := by
  refine ⟨fun _ ↦ 1 / 2, fun α ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_⟩
  have : (α i : ℕ) = 0 ∨ (α i : ℕ) = 1 := by have := (α i).2; omega
  rcases this with h | h <;> norm_num [gridPoint, h, abs_le]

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
    have hne' : (α i : ℕ) ≠ β i := fun h ↦ hne (Fin.ext h)
    have hone : 1 ≤ |((α i : ℕ) : ℝ) - ((β i : ℕ) : ℝ)| := by
      exact_mod_cast (Int.one_le_abs (by omega) : (1 : ℤ) ≤ |((α i : ℕ) : ℤ) - ((β i : ℕ) : ℤ)|)
    have : 2 * r ≤ 2 * r * |((α i : ℕ) : ℝ) - ((β i : ℕ) : ℝ)| :=
      le_mul_of_one_le_right (by positivity) hone
    linarith
  have hcard := Fintype.card_le_of_injective k hinj
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  omega

/-- The grid `{0, 2 r, …, 2 p r}ⁿ` of the resisting oracle
(`ConvexAnalysis.ZeroOrder.exists_forall_le_norm_sub_grid`), with `r = ε / L` and
`p = ⌊L / (2 ε)⌋₊`, lies in the box `[0, 1]ⁿ`. It is not the grid of the uniform grid method,
`ConvexAnalysis.ZeroOrder.gridPoint_mem_Icc`. -/
theorem grid_mem_Icc {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (α : ι → Fin (⌊(L : ℝ) / (2 * ε)⌋₊ + 1)) :
    (fun i ↦ 2 * (ε / L) * (α i : ℝ)) ∈ Icc (0 : ι → ℝ) 1 := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.zero_apply]
    positivity
  · have hαi : ((α i : ℕ) : ℝ) ≤ ⌊(L : ℝ) / (2 * ε)⌋₊ :=
      Nat.cast_le.2 (Nat.lt_succ_iff.1 (α i).2)
    have hpL : (⌊(L : ℝ) / (2 * ε)⌋₊ : ℝ) ≤ L / (2 * ε) := Nat.floor_le (by positivity)
    simp only [Pi.one_apply]
    rcases eq_or_lt_of_le L.coe_nonneg with hL | hL
    · have h0 : ε / (L : ℝ) = 0 := by rw [← hL, div_zero]
      rw [h0, mul_zero, zero_mul]
      exact zero_le_one
    · calc 2 * (ε / L) * ((α i : ℕ) : ℝ) ≤ 2 * (ε / L) * (L / (2 * ε)) := by
            gcongr
            exact hαi.trans hpL
        _ = 1 := by field_simp

/-- **The resisting oracle** of [Nesterov, Theorem 1.1.2][Nesterov], for given points. For
`ε > 0` and fewer than `(⌊L / (2 ε)⌋₊ + 1)ⁿ` points `x k` of `ι → ℝ` (`n` the cardinality of
`ι`), there is a function `f`, `L`-Lipschitz on all of `ι → ℝ` with the sup norm, that vanishes at
all `x k`, is at least `-ε` everywhere, and takes the value `-ε` at a point `y` of the box
`[0, 1]ⁿ`. The function is the tent `x ↦ min 0 (L ‖x - y‖ - ε)` around a point `y` of the grid
`{0, 2 r, 4 r, …}ⁿ ⊆ [0, 1]ⁿ`, `r = ε / L`, at distance at least `r` from all `x k`
(`ConvexAnalysis.ZeroOrder.exists_forall_le_norm_sub_grid`); it is nonzero only in the open box
of radius `r` around `y`. Nesterov centres it in one of `⌊L / (2 ε)⌋₊ⁿ` closed boxes, which
overlap (`ConvexAnalysis.ZeroOrder.exists_forall_norm_sub_gridPoint_two_le`). For `L = 0` there
are no points, and `f` is the constant `-ε`. -/
theorem exists_lipschitzWith_forall_eq_zero [Fintype ι] {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (x : Fin N → ι → ℝ) (hN : N < (⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι) :
    ∃ f : (ι → ℝ) → ℝ, LipschitzWith L f ∧ (∀ k, f (x k) = 0) ∧ (∀ z, -ε ≤ f z) ∧
      ∃ y ∈ Icc (0 : ι → ℝ) 1, f y = -ε := by
  rcases eq_or_ne L 0 with rfl | hL0
  · have hN0 : N = 0 := by simpa using hN
    subst hN0
    exact ⟨fun _ ↦ -ε, LipschitzWith.const _, fun k ↦ k.elim0, fun _ ↦ le_rfl, 0,
      ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hL : (0 : ℝ) < L := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL0)
  set r := ε / L with hr_def
  have hr : 0 < r := div_pos hε hL
  obtain ⟨α, hα⟩ := exists_forall_le_norm_sub_grid hr x hN
  set y : ι → ℝ := fun i ↦ 2 * r * (α i : ℝ) with hy
  set f : (ι → ℝ) → ℝ := fun z ↦ min 0 ((L : ℝ) * ‖z - y‖ - ε) with hf
  have hlip : LipschitzWith L fun z : ι → ℝ ↦ (L : ℝ) * ‖z - y‖ - ε := by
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
  refine ⟨f, hlip.const_min 0, fun k ↦ hzero _ (hα k), fun z ↦ ?_, y, ?_, ?_⟩
  · have := mul_nonneg (NNReal.coe_nonneg L) (norm_nonneg (z - y))
    exact le_min (by linarith) (by linarith)
  · exact grid_mem_Icc hε α
  · simp only [hf, sub_self, norm_zero, mul_zero, zero_sub]
    exact min_eq_right (by linarith)

/-- **The resisting oracle for the queries** of a method. For every zero-order method `M`, every
`ε > 0` and every number `N < (⌊L / (2 ε)⌋₊ + 1)ⁿ` of queries, there is a function `f`,
`L`-Lipschitz on all of `ι → ℝ` with the sup norm, on which `M` runs as on the zero function, that
vanishes at all `N` queries, is at least `-ε` everywhere, and takes the value `-ε` at a point of
the box `[0, 1]ⁿ`. If the answer is one of the queries, it is not better than `ε` above the
minimum. -/
theorem exists_lipschitzWith_query_eq_zero [Fintype ι] (M : Method ι) {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) {N : ℕ} (hN : N < (⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι) :
    ∃ f : (ι → ℝ) → ℝ, LipschitzWith L f ∧ M.history f N = M.history 0 N ∧
      (∀ k < N, f (M.query f k) = 0) ∧ (∀ x, -ε ≤ f x) ∧
      ∃ y ∈ Icc (0 : ι → ℝ) 1, f y = -ε := by
  obtain ⟨f, hf, h0, hlow, hy⟩ :=
    exists_lipschitzWith_forall_eq_zero hε (fun k : Fin N ↦ M.query 0 k) hN
  have hq : ∀ k < N, f (M.query 0 k) = (0 : (ι → ℝ) → ℝ) (M.query 0 k) :=
    fun k hk ↦ h0 ⟨k, hk⟩
  refine ⟨f, hf, Method.history_eq_of_forall_lt hq, fun k hk ↦ ?_, hlow, hy⟩
  rw [Method.query_eq_of_forall_lt fun j hj ↦ hq j (hj.trans hk)]
  exact hq k hk

/-- **The resisting oracle for the queries and the answer** of a method. For every zero-order
method `M`, every `ε > 0` and every number `N` of queries with `N + 1 < (⌊L / (2 ε)⌋₊ + 1)ⁿ` (`n`
the cardinality of `ι`), there is a function `f`, `L`-Lipschitz on all of `ι → ℝ` with the sup
norm, on which `M` runs as on the zero function, that vanishes at all `N` queries and at the
answer `M.output f N`, that is at least `-ε` everywhere, and that takes the value `-ε` at a point
`y` of the box `[0, 1]ⁿ`. So the answer is not better than `ε` above the minimum. Nesterov's
proof has `N < ⌊L / (2 ε)⌋₊ⁿ`, which implies the hypothesis here for `n ≥ 1`, and assumes that
the answer has the value `0`. -/
theorem exists_lipschitzWith_output_eq_zero [Fintype ι] (M : Method ι) {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) {N : ℕ} (hN : N + 1 < (⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι) :
    ∃ f : (ι → ℝ) → ℝ, LipschitzWith L f ∧ M.history f N = M.history 0 N ∧
      (∀ k < N, f (M.query f k) = 0) ∧ f (M.output f N) = 0 ∧ (∀ x, -ε ≤ f x) ∧
      ∃ y ∈ Icc (0 : ι → ℝ) 1, f y = -ε := by
  let pts : Fin (N + 1) → ι → ℝ := fun k ↦ if (k : ℕ) < N then M.query 0 k else M.output 0 N
  obtain ⟨f, hf, h0, hlow, hy⟩ := exists_lipschitzWith_forall_eq_zero hε pts hN
  have hq : ∀ k < N, f (M.query 0 k) = (0 : (ι → ℝ) → ℝ) (M.query 0 k) := by
    intro k hk
    simpa [pts, hk] using h0 ⟨k, Nat.lt_succ_of_lt hk⟩
  have hhist : M.history f N = M.history 0 N := Method.history_eq_of_forall_lt hq
  refine ⟨f, hf, hhist, fun k hk ↦ ?_, ?_, hlow, hy⟩
  · rw [Method.query_eq_of_forall_lt fun j hj ↦ hq j (hj.trans hk)]
    exact hq k hk
  · rw [Method.output, hhist, ← Method.output]
    simpa [pts] using h0 ⟨N, Nat.lt_succ_self N⟩

/-- **The resisting oracle for methods that may answer anywhere**, which avoids the answer
without an extra point. For every zero-order method `M`, every `ε > 0` and every number `N` of
queries with `0 < N < (⌊L / (2 ε)⌋₊ + 1)ⁿ` (`n` the cardinality of `ι`), there is a function `f`,
`L`-Lipschitz on all of `ι → ℝ` with the sup norm, on which `M` runs as on the zero function, that
vanishes at the `N` queries, and whose value at the answer `x̂ = M.output f N` is at least `ε`
above its value at a point `z` of the box `[0, 1]ⁿ`.

The construction: let `x k₀` be a query nearest to `x̂`, at distance `s`. The `N` points `x̂`
and `x k`, `k ≠ k₀`, leave a point `z` of the grid `{0, 2 r, 4 r, …}ⁿ`, `r = ε / L`, at distance
at least `r` from all of them (`ConvexAnalysis.ZeroOrder.exists_forall_le_norm_sub_grid`), so
`‖z - x k₀‖ ≥ r - s`. With `a = L min s r` and `X` the set of queries, the function
`f w = min (L d(w, X)) (min (a + L ‖w - x̂‖) (L ‖w - z‖ - (ε - a)))` vanishes on `X`, is at least
`a` at `x̂` and at most `a - ε` at `z`. The tent of
`ConvexAnalysis.ZeroOrder.exists_lipschitzWith_output_eq_zero` needs one point more. -/
theorem exists_lipschitzWith_add_le_output [Fintype ι] (M : Method ι) {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) {N : ℕ} (hN0 : N ≠ 0)
    (hN : N < (⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι) :
    ∃ f : (ι → ℝ) → ℝ, LipschitzWith L f ∧ M.history f N = M.history 0 N ∧
      (∀ k < N, f (M.query f k) = 0) ∧ ∃ z ∈ Icc (0 : ι → ℝ) 1, f z + ε ≤ f (M.output f N) := by
  have hL : (0 : ℝ) < L := by
    by_contra! h
    have h0 : (L : ℝ) / (2 * ε) < 1 :=
      (div_nonpos_of_nonpos_of_nonneg h (by positivity)).trans_lt one_pos
    rw [Nat.floor_eq_zero.2 h0, zero_add, one_pow] at hN
    omega
  set r := ε / L with hr_def
  have hr : 0 < r := div_pos hε hL
  have hLr : (L : ℝ) * r = ε := by rw [hr_def]; field_simp
  set x : Fin N → ι → ℝ := fun k ↦ M.query 0 k with hx
  set xb := M.output 0 N with hxb
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k ↦ dist xb (x k))
    ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩
  set s := dist xb (x k₀) with hs
  obtain ⟨α, hα⟩ :=
    exists_forall_le_norm_sub_grid hr (fun k ↦ if k = k₀ then xb else x k) hN
  set z : ι → ℝ := fun i ↦ 2 * r * (α i : ℝ) with hz
  have hzb : r ≤ dist xb z := by simpa [dist_eq_norm] using hα k₀
  have hzx : ∀ k, r - min s r ≤ dist (x k) z := by
    intro k
    rcases eq_or_ne k k₀ with rfl | hk
    · have := dist_triangle xb (x k) z
      rcases le_total s r with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h, sub_self]
        exact dist_nonneg
    · have h1 : r ≤ dist (x k) z := by simpa [hk, dist_eq_norm] using hα k
      have h2 : 0 ≤ min s r := le_min dist_nonneg hr.le
      linarith
  set a := (L : ℝ) * min s r with ha
  have ha0 : 0 ≤ a := mul_nonneg L.coe_nonneg (le_min dist_nonneg hr.le)
  set X := Set.range x with hX
  have hXne : X.Nonempty := ⟨x k₀, k₀, rfl⟩
  have hlin : ∀ (g : (ι → ℝ) → ℝ) (c : ℝ), LipschitzWith 1 g →
      LipschitzWith L fun w ↦ (L : ℝ) * g w + c := by
    intro g c hg
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, NNReal.abs_eq,
      ← Real.dist_eq]
    gcongr
    simpa using hg.dist_le_mul u v
  set f : (ι → ℝ) → ℝ := fun w ↦ min ((L : ℝ) * Metric.infDist w X + 0)
      (min ((L : ℝ) * dist w xb + a) ((L : ℝ) * dist w z + (a - ε))) with hf
  have hlip : LipschitzWith L f := by
    simpa only [max_self] using (hlin _ 0 (Metric.lipschitz_infDist_pt X)).min
      ((hlin _ a (LipschitzWith.dist_left xb)).min (hlin _ (a - ε) (LipschitzWith.dist_left z)))
  have hq : ∀ k < N, f (M.query 0 k) = (0 : (ι → ℝ) → ℝ) (M.query 0 k) := by
    intro k hk
    have hmem : M.query 0 k ∈ X := ⟨⟨k, hk⟩, rfl⟩
    have h3 : 0 ≤ (L : ℝ) * dist (M.query 0 k) z + (a - ε) := by
      have h := mul_le_mul_of_nonneg_left (hzx ⟨k, hk⟩) L.coe_nonneg
      rw [mul_sub, hLr] at h
      change _ ≤ (L : ℝ) * dist (M.query 0 k) z at h
      linarith
    have h2 : 0 ≤ (L : ℝ) * dist (M.query 0 k) xb + a :=
      add_nonneg (mul_nonneg L.coe_nonneg dist_nonneg) ha0
    simp only [hf, Metric.infDist_zero_of_mem hmem, mul_zero, add_zero, Pi.zero_apply]
    exact min_eq_left (le_min h2 h3)
  have hhist : M.history f N = M.history 0 N := Method.history_eq_of_forall_lt hq
  have hout : M.output f N = xb := by
    show M.answer (M.history f N) = M.answer (M.history 0 N)
    rw [hhist]
  refine ⟨f, hlip, hhist, fun k hk ↦ ?_, z, grid_mem_Icc hε α, ?_⟩
  · rw [Method.query_eq_of_forall_lt fun j hj ↦ hq j (hj.trans hk)]
    exact hq k hk
  · rw [hout]
    have h1 : a ≤ (L : ℝ) * Metric.infDist xb X + 0 := by
      have hsX : s ≤ Metric.infDist xb X :=
        (Metric.le_infDist hXne).2 (by rintro _ ⟨k, rfl⟩; exact hk₀ k (Finset.mem_univ _))
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left ((min_le_left s r).trans hsX) L.coe_nonneg
    have h2 : a ≤ (L : ℝ) * dist xb xb + a := by simp
    have h3 : a ≤ (L : ℝ) * dist xb z + (a - ε) := by
      have := mul_le_mul_of_nonneg_left hzb L.coe_nonneg
      linarith
    have hfx : a ≤ f xb := le_min h1 (le_min h2 h3)
    have hfz : f z ≤ a - ε := by
      simp only [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (by simp))
    linarith

/-- **The lower complexity bound for methods that answer with a query**, a sharper form of
[Nesterov, Theorem 1.1.2][Nesterov]: if a zero-order method `M` answers, after `N` queries, with
one of its queries and finds an answer within less than `ε` of every value on the box `[0, 1]ⁿ`,
for every `f` that is `L`-Lipschitz on all of `ι → ℝ` in the sup norm, then
`(⌊L / (2 ε)⌋₊ + 1)ⁿ ≤ N`. A fortiori this holds if `M` does so for every `f` that is
`L`-Lipschitz on the box. The uniform grid method is such a method with `(⌊L / (2 ε)⌋₊ + 1)ⁿ`
queries (`ConvexAnalysis.ZeroOrder.output_gridMethod_lt_add`), so the bound is sharp:
`ConvexAnalysis.ZeroOrder.isLeast_pow_output_eq_query`. -/
theorem pow_le_of_forall_output_eq_query [Fintype ι] (M : Method ι) {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) {N : ℕ}
    (hq : ∀ f : (ι → ℝ) → ℝ, LipschitzWith L f → ∃ k < N, M.output f N = M.query f k)
    (hM : ∀ f : (ι → ℝ) → ℝ, LipschitzWith L f →
      ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε) :
    (⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι ≤ N := by
  by_contra! h
  obtain ⟨f, hf, -, h0, -, y, hy, hfy⟩ := exists_lipschitzWith_query_eq_zero M hε h
  obtain ⟨k, hk, hout⟩ := hq f hf
  have := hM f hf y hy
  rw [hout, h0 k hk, hfy] at this
  linarith

/-- **The lower complexity bound up to one query** for methods that may answer anywhere, a
sharper form of [Nesterov, Theorem 1.1.2][Nesterov]: if a zero-order method `M` finds, after `N`
queries, an answer within less than `ε` of every value on the box `[0, 1]ⁿ`, for every `f` that
is `L`-Lipschitz on all of `ι → ℝ` in the sup norm (a fortiori, if it does so for every `f` that
is `L`-Lipschitz on the box), then `(⌊L / (2 ε)⌋₊ + 1)ⁿ ≤ N + 1`. The uniform grid method uses
`(⌊L / (2 ε)⌋₊ + 1)ⁿ` queries for this (`ConvexAnalysis.ZeroOrder.output_gridMethod_lt_add`, the
strict form of [Nesterov, Corollary 1.1.1][Nesterov]), so the bound is sharp up to one query;
`ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_lt_add_of_ne_zero` removes the one query. -/
theorem pow_le_of_forall_output_lt_add [Fintype ι] (M : Method ι) {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) {N : ℕ}
    (hM : ∀ f : (ι → ℝ) → ℝ, LipschitzWith L f →
      ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε) :
    (⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι ≤ N + 1 := by
  by_contra! h
  obtain ⟨f, hf, -, -, h0, -, y, hy, hfy⟩ := exists_lipschitzWith_output_eq_zero M hε h
  have := hM f hf y hy
  rw [h0, hfy] at this
  linarith

/-- **Nesterov's lower complexity bound** for global optimization in the form of
[Nesterov, Theorem 1.1.2][Nesterov]: in dimension `n ≥ 1`, a zero-order method that finds, after
`N` queries, an answer within less than `ε` of the minimum on `[0, 1]ⁿ` for every `f` that is
`L`-Lipschitz on all of `ι → ℝ` in the sup norm needs `⌊L / (2 ε)⌋₊ⁿ ≤ N` queries. Nesterov
assumes `ε < L / 2`, which makes the bound positive; it holds for all `ε > 0`.
`ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_lt_add` is sharper. -/
theorem floor_pow_le_of_forall_output_lt_add [Fintype ι] [Nonempty ι] (M : Method ι) {L : ℝ≥0}
    {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hM : ∀ f : (ι → ℝ) → ℝ, LipschitzWith L f →
      ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε) :
    ⌊(L : ℝ) / (2 * ε)⌋₊ ^ Fintype.card ι ≤ N := by
  have h := pow_le_of_forall_output_lt_add M hε hM
  have hlt := Nat.pow_lt_pow_left (Nat.lt_add_one ⌊(L : ℝ) / (2 * ε)⌋₊)
    (Fintype.card_ne_zero (α := ι))
  omega

/-- **The sharp lower complexity bound for methods that may answer anywhere**, with at least
one query: if a zero-order method `M` finds, after `N ≥ 1` queries, an answer within less than `ε`
of every value on the box `[0, 1]ⁿ`, for every `f` that is `L`-Lipschitz on all of `ι → ℝ` in
the sup norm, then `(⌊L / (2 ε)⌋₊ + 1)ⁿ ≤ N`, as for methods that answer with a query
(`ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_eq_query`). The resisting oracle is
`ConvexAnalysis.ZeroOrder.exists_lipschitzWith_add_le_output`. -/
theorem pow_le_of_forall_output_lt_add_of_ne_zero [Fintype ι] (M : Method ι) {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) {N : ℕ} (hN0 : N ≠ 0)
    (hM : ∀ f : (ι → ℝ) → ℝ, LipschitzWith L f →
      ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε) :
    (⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι ≤ N := by
  by_contra! h
  obtain ⟨f, hf, -, -, z, hz, hfz⟩ := exists_lipschitzWith_add_le_output M hε hN0 h
  have := hM f hf z hz
  linarith

/-- **The sharp lower complexity bound for methods that may answer anywhere**: in dimension
`n ≥ 1` and for `ε ≤ L / 2`, a zero-order method that finds, after `N` queries, an answer within
less than `ε` of every value on the box `[0, 1]ⁿ`, for every `f` that is `L`-Lipschitz on all of
`ι → ℝ` in the sup norm, needs `(⌊L / (2 ε)⌋₊ + 1)ⁿ ≤ N` queries. This sharpens
[Nesterov, Theorem 1.1.2][Nesterov], which has `⌊L / (2 ε)⌋₊ⁿ ≤ N` for `ε < L / 2`. For `N ≥ 1`
it is `ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_lt_add_of_ne_zero`; for `N = 0`,
`ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_lt_add` gives `(⌊L / (2 ε)⌋₊ + 1)ⁿ ≤ 1`, which
fails here. -/
theorem pow_le_of_forall_output_lt_add_of_two_mul_le [Fintype ι] [Nonempty ι] (M : Method ι)
    {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (hεL : 2 * ε ≤ L) {N : ℕ}
    (hM : ∀ f : (ι → ℝ) → ℝ, LipschitzWith L f →
      ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε) :
    (⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι ≤ N := by
  rcases eq_or_ne N 0 with rfl | hN0
  · have h := pow_le_of_forall_output_lt_add M hε hM
    have h1 : 1 ≤ ⌊(L : ℝ) / (2 * ε)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
    have h2 := Nat.pow_le_pow_left (show 2 ≤ ⌊(L : ℝ) / (2 * ε)⌋₊ + 1 by omega)
      (Fintype.card ι)
    have h3 := Nat.one_lt_two_pow (Fintype.card_ne_zero (α := ι))
    omega
  · exact pow_le_of_forall_output_lt_add_of_ne_zero M hε hN0 hM

/-! ### The exact complexity -/

/-- **The exact complexity of global optimization of Lipschitz functions** on `[0, 1]ⁿ`, for
methods that answer with a query: for `ε > 0` and `L ≥ 0`, the least number `N` of queries such
that some zero-order method answers, after `N` queries, with one of its queries, and with a point
less than `ε` above every value on the box, for every `f` that is `L`-Lipschitz on the box in the
sup norm, is `(⌊L / (2 ε)⌋₊ + 1)ⁿ`. The uniform grid method with `⌊L / (2 ε)⌋₊ + 1` points per
coordinate attains it ([Nesterov, Corollary 1.1.1][Nesterov]), and it answers with a query on
every function. The lower bound sharpens [Nesterov, Theorem 1.1.2][Nesterov]
(`ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_eq_query`); it needs both conditions only on
the functions that are `L`-Lipschitz on all of `ι → ℝ`, so the exact complexity for that class
is the same. The formula holds without exceptions: for `n = 0` (one point) and for `ε > L / 2`,
including `L = 0`, it is `1`, as a method that answers with a query needs one.
`ConvexAnalysis.ZeroOrder.isLeast_pow_output_eq_query_mem_Icc` adds the condition that the
answer lies in the box. -/
theorem isLeast_pow_output_eq_query [Fintype ι] (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    IsLeast {N | ∃ M : Method ι, ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
        (∃ k < N, M.output f N = M.query f k) ∧
          ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε}
      ((⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι) :=
  ⟨⟨gridMethod _, fun f hf ↦ ⟨(exists_output_gridMethod_eq_query _
      (pow_pos (Nat.succ_pos _) _) f).imp fun _ ⟨hk, h, _⟩ ↦ ⟨hk, h⟩,
      fun _ hy ↦ output_gridMethod_lt_add hε hf hy⟩⟩,
    fun _ ⟨M, hM⟩ ↦ pow_le_of_forall_output_eq_query M hε (fun f hf ↦ (hM f hf.lipschitzOnWith).1)
      fun f hf ↦ (hM f hf.lipschitzOnWith).2⟩

/-- The centre `(1/2, …, 1/2)` of the box `[0, 1]ⁿ` is at most `L / 2` above every value on the box
of a function that is `L`-Lipschitz on the box in the sup norm. -/
theorem apply_const_half_le_add [Fintype ι] {L : ℝ≥0} {f : (ι → ℝ) → ℝ}
    (hf : LipschitzOnWith L f (Icc 0 1)) {y : ι → ℝ} (hy : y ∈ Icc (0 : ι → ℝ) 1) :
    f (fun _ ↦ 1 / 2) ≤ f y + L / 2 := by
  set c : ι → ℝ := fun _ ↦ 1 / 2 with hc_def
  have hc : c ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨fun _ ↦ by norm_num [hc_def], fun _ ↦ by norm_num [hc_def]⟩
  have h1 := hf.dist_le_mul c hc y hy
  rw [Real.dist_eq, dist_eq_norm] at h1
  have h2 : ‖c - y‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by
    have := hy.1 i
    have := hy.2 i
    simp only [Pi.sub_apply, hc_def, Real.norm_eq_abs, abs_le, Pi.zero_apply,
      Pi.one_apply] at *
    constructor <;> linarith
  have h3 := (le_abs_self (f c - f y)).trans h1
  have : (L : ℝ) * ‖c - y‖ ≤ L * (1 / 2) := by gcongr
  linarith

/-- The **centre method**: it ignores the values (it queries `0`) and answers with the centre
`(1/2, …, 1/2)` of the box `[0, 1]ⁿ`. With no query it reaches the goal whenever some method does
(`ConvexAnalysis.ZeroOrder.exists_forall_output_zero_lt_add_iff`,
`ConvexAnalysis.ZeroOrder.exists_forall_output_zero_le_add_iff`). -/
noncomputable def centerMethod : Method ι where
  next _ := 0
  answer _ := fun _ ↦ 1 / 2

/-- The answer of the centre method is the centre `(1/2, …, 1/2)` of the box. -/
@[simp]
theorem output_centerMethod (f : (ι → ℝ) → ℝ) (N : ℕ) :
    (centerMethod : Method ι).output f N = fun _ ↦ 1 / 2 :=
  rfl

/-- The answer of the centre method lies in the box `[0, 1]ⁿ`. -/
theorem output_centerMethod_mem_Icc (f : (ι → ℝ) → ℝ) (N : ℕ) :
    (centerMethod : Method ι).output f N ∈ Icc (0 : ι → ℝ) 1 :=
  ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- The centre method is strictly `ε`-accurate, with any number of queries, on every function
that is `L`-Lipschitz on the box `[0, 1]ⁿ` in the sup norm if `n = 0` (the box is one point) or
`ε > L / 2` (`ConvexAnalysis.ZeroOrder.apply_const_half_le_add`). -/
theorem output_centerMethod_lt_add [Fintype ι] {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (h : Fintype.card ι = 0 ∨ (L : ℝ) < 2 * ε) {f : (ι → ℝ) → ℝ}
    (hf : LipschitzOnWith L f (Icc 0 1)) {y : ι → ℝ} (hy : y ∈ Icc (0 : ι → ℝ) 1) (N : ℕ) :
    f ((centerMethod : Method ι).output f N) < f y + ε := by
  rcases h with hn | hL
  · have := Fintype.card_eq_zero_iff.1 hn
    rw [Subsingleton.elim ((centerMethod : Method ι).output f N) y]
    linarith
  · rw [output_centerMethod]
    linarith [apply_const_half_le_add hf hy]

/-- The centre method is `ε`-accurate, with any number of queries, on every function that is
`L`-Lipschitz on the box `[0, 1]ⁿ` in the sup norm if `n = 0` (the box is one point) or
`ε ≥ L / 2` (`ConvexAnalysis.ZeroOrder.apply_const_half_le_add`). -/
theorem output_centerMethod_le_add [Fintype ι] {L : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε)
    (h : Fintype.card ι = 0 ∨ (L : ℝ) ≤ 2 * ε) {f : (ι → ℝ) → ℝ}
    (hf : LipschitzOnWith L f (Icc 0 1)) {y : ι → ℝ} (hy : y ∈ Icc (0 : ι → ℝ) 1) (N : ℕ) :
    f ((centerMethod : Method ι).output f N) ≤ f y + ε := by
  rcases h with hn | hL
  · have := Fintype.card_eq_zero_iff.1 hn
    rw [Subsingleton.elim ((centerMethod : Method ι).output f N) y]
    linarith
  · rw [output_centerMethod]
    linarith [apply_const_half_le_add hf hy]

/-- **No query is needed** to find a point less than `ε` above the minimum on `[0, 1]ⁿ` of every
function that is `L`-Lipschitz on the box in the sup norm if and only if `n = 0` or `ε > L / 2`:
then the centre `(1/2, …, 1/2)` of the box is such a point
(`ConvexAnalysis.ZeroOrder.centerMethod`), and otherwise
`ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_lt_add` gives `(⌊L / (2 ε)⌋₊ + 1)ⁿ ≤ 1`, which
forces `n = 0` or `L / (2 ε) < 1`. A method that answers with a query needs one query. -/
theorem exists_forall_output_zero_lt_add_iff [Fintype ι] {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε) :
    (∃ M : Method ι, ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
        ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f 0) < f y + ε) ↔
      Fintype.card ι = 0 ∨ (L : ℝ) < 2 * ε := by
  refine ⟨fun ⟨M, hM⟩ ↦ ?_,
    fun h ↦ ⟨centerMethod, fun f hf y hy ↦ output_centerMethod_lt_add hε h hf hy 0⟩⟩
  have h := pow_le_of_forall_output_lt_add M hε fun f hf ↦ hM f hf.lipschitzOnWith
  rcases eq_or_ne (Fintype.card ι) 0 with hn | hn
  · exact Or.inl hn
  · right
    rw [zero_add, pow_le_one_iff hn] at h
    have hm : ⌊(L : ℝ) / (2 * ε)⌋₊ = 0 := by omega
    rwa [Nat.floor_eq_zero, div_lt_one (by positivity)] at hm

/-- **The exact complexity of global optimization of Lipschitz functions** on `[0, 1]ⁿ`, for
methods that may answer anywhere: in dimension `n ≥ 1` and for `0 < ε ≤ L / 2`, the least number
`N` of queries such that some zero-order method finds, after `N` queries, a point less than `ε`
above every value on the box, for every `f` that is `L`-Lipschitz on the box in the sup norm, is
`(⌊L / (2 ε)⌋₊ + 1)ⁿ`. This is the same number as for methods that answer with a query
(`ConvexAnalysis.ZeroOrder.isLeast_pow_output_eq_query`): an answer at a point that was not
queried saves nothing. The lower bound
(`ConvexAnalysis.ZeroOrder.pow_le_of_forall_output_lt_add_of_two_mul_le`) needs the accuracy
only on the functions that are `L`-Lipschitz on all of `ι → ℝ`, so the exact complexity for that
class is the same. In the other cases, `n = 0` or `ε > L / 2`, no query is needed
(`ConvexAnalysis.ZeroOrder.exists_forall_output_zero_lt_add_iff`);
`ConvexAnalysis.ZeroOrder.isLeast_ite_pow` states both cases in one formula, and
`ConvexAnalysis.ZeroOrder.isLeast_pow_of_two_mul_le_mem_Icc` adds the condition that the answer
lies in the box. -/
theorem isLeast_pow_of_two_mul_le [Fintype ι] [Nonempty ι] (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (hεL : 2 * ε ≤ L) :
    IsLeast {N | ∃ M : Method ι, ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
        ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε}
      ((⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι) :=
  ⟨⟨gridMethod _, fun _ hf _ hy ↦ output_gridMethod_lt_add hε hf hy⟩,
    fun _ ⟨M, hM⟩ ↦ pow_le_of_forall_output_lt_add_of_two_mul_le M hε hεL
      fun f hf ↦ hM f hf.lipschitzOnWith⟩

/-- **The exact complexity of global optimization of Lipschitz functions** on `[0, 1]ⁿ`, for
methods that may answer anywhere, in all cases: for `ε > 0` and `L ≥ 0`, the least number `N` of
queries such that some zero-order method finds, after `N` queries, a point less than `ε` above
every value on the box, for every `f` that is `L`-Lipschitz on the box in the sup norm, is `0` if
`n = 0` or `ε > L / 2` (the answer is the centre of the box), and `(⌊L / (2 ε)⌋₊ + 1)ⁿ`
otherwise (`ConvexAnalysis.ZeroOrder.isLeast_pow_of_two_mul_le`). The same holds for the class of
functions that are `L`-Lipschitz on all of `ι → ℝ`, and
`ConvexAnalysis.ZeroOrder.isLeast_ite_pow_mem_Icc` adds the condition that the answer lies in
the box. -/
theorem isLeast_ite_pow [Fintype ι] (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    IsLeast {N | ∃ M : Method ι, ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
        ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε}
      (if Fintype.card ι = 0 ∨ (L : ℝ) < 2 * ε then 0
        else (⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι) := by
  split_ifs with h
  · exact ⟨(exists_forall_output_zero_lt_add_iff hε).2 h, fun _ _ ↦ Nat.zero_le _⟩
  · push Not at h
    have : Nonempty ι := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h.1)
    exact isLeast_pow_of_two_mul_le L hε h.2

/-! ### The non-strict goal -/

/-- For `ε > 0` there is `ε' > ε` with `⌈L / (2 ε)⌉₊ ≤ ⌊L / (2 ε')⌋₊ + 1`. A method that finds a
point at most `ε` above the minimum finds one less than `ε'` above it, so the lower bounds for the
strict goal with `ε'` give lower bounds for the non-strict goal with `ε`. -/
theorem exists_lt_ceil_le_floor_add_one (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > ε, ⌈(L : ℝ) / (2 * ε)⌉₊ ≤ ⌊(L : ℝ) / (2 * ε')⌋₊ + 1 := by
  rcases eq_or_ne L 0 with rfl | hL0
  · exact ⟨ε + 1, by linarith, by simp⟩
  have hL' : (0 : ℝ) < L := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL0)
  have ht : 0 < (L : ℝ) / (2 * ε) := div_pos hL' (by positivity)
  have hc : 1 ≤ ⌈(L : ℝ) / (2 * ε)⌉₊ := Nat.ceil_pos.2 ht
  set m := ⌈(L : ℝ) / (2 * ε)⌉₊ - 1 with hm_def
  have hm : (m : ℝ) < (L : ℝ) / (2 * ε) := by
    have h1 := Nat.ceil_lt_add_one ht.le
    have h2 : (m : ℝ) = ⌈(L : ℝ) / (2 * ε)⌉₊ - 1 := by
      rw [hm_def, Nat.cast_sub hc, Nat.cast_one]
    linarith
  set t : ℝ := (m + (L : ℝ) / (2 * ε)) / 2 with ht_def
  have ht0 : 0 < t := by rw [ht_def]; positivity
  have hmt : (m : ℝ) ≤ t := by rw [ht_def]; linarith
  have htt : t * (2 * ε) < L := (lt_div_iff₀ (by positivity)).1 (by rw [ht_def]; linarith)
  refine ⟨L / (2 * t), (lt_div_iff₀ (by positivity)).2 (by linarith), ?_⟩
  have he : (L : ℝ) / (2 * (L / (2 * t))) = t := by field_simp
  rw [he]
  have := Nat.le_floor hmt
  omega

/-- **The uniform grid method for the non-strict goal**: for `ε > 0`, the uniform grid method
with `⌈L / (2 ε)⌉₊` points per coordinate finds, after `⌈L / (2 ε)⌉₊ⁿ` queries, a point at most
`ε` above every value on the box `[0, 1]ⁿ` of every `f` that is `L`-Lipschitz on the box in the
sup norm. This sharpens [Nesterov, Corollary 1.1.1][Nesterov], which uses `⌊L / (2 ε)⌋₊ + 1`
points per coordinate, one more if `L / (2 ε)` is an integer. For `L = 0` (no point per
coordinate) `f` is constant on the box, and the answer lies in the box. -/
theorem output_gridMethod_ceil_le_add [Fintype ι] {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    {f : (ι → ℝ) → ℝ} (hf : LipschitzOnWith L f (Icc 0 1)) {y : ι → ℝ}
    (hy : y ∈ Icc (0 : ι → ℝ) 1) :
    f ((gridMethod ⌈(L : ℝ) / (2 * ε)⌉₊).output f (⌈(L : ℝ) / (2 * ε)⌉₊ ^ Fintype.card ι)) ≤
      f y + ε := by
  rcases eq_or_ne L 0 with rfl | hL0
  · simp only [NNReal.coe_zero, zero_div, Nat.ceil_zero]
    have h := hf.dist_le_mul _ (output_gridMethod_mem_Icc 0 (0 ^ Fintype.card ι) f) y hy
    rw [NNReal.coe_zero, zero_mul, dist_le_zero] at h
    rw [h]
    linarith
  have hL' : (0 : ℝ) < L := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL0)
  have hp : 0 < ⌈(L : ℝ) / (2 * ε)⌉₊ := Nat.ceil_pos.2 (div_pos hL' (by positivity))
  have h := output_gridMethod_le_add hp le_rfl hf hy
  have hle : (L : ℝ) / (2 * ε) ≤ ⌈(L : ℝ) / (2 * ε)⌉₊ := Nat.le_ceil _
  have hp' : (0 : ℝ) < ⌈(L : ℝ) / (2 * ε)⌉₊ := by exact_mod_cast hp
  have : (L : ℝ) / (2 * (⌈(L : ℝ) / (2 * ε)⌉₊ : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)] at hle ⊢
    nlinarith
  linarith

/-- **The lower complexity bound for the non-strict goal, for methods that answer with a query**:
if a zero-order method `M` answers, after `N` queries, with one of its queries and finds a point
at most `ε` above every value on the box `[0, 1]ⁿ`, for every `f` that is `L`-Lipschitz on all of
`ι → ℝ` in the sup norm, then `⌈L / (2 ε)⌉₊ⁿ ≤ N`. -/
theorem ceil_pow_le_of_forall_output_eq_query [Fintype ι] (M : Method ι) {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) {N : ℕ}
    (hq : ∀ f : (ι → ℝ) → ℝ, LipschitzWith L f → ∃ k < N, M.output f N = M.query f k)
    (hM : ∀ f : (ι → ℝ) → ℝ, LipschitzWith L f →
      ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) ≤ f y + ε) :
    ⌈(L : ℝ) / (2 * ε)⌉₊ ^ Fintype.card ι ≤ N := by
  obtain ⟨ε', hε', h⟩ := exists_lt_ceil_le_floor_add_one L hε
  exact (Nat.pow_le_pow_left h _).trans (pow_le_of_forall_output_eq_query M (hε.trans hε') hq
    fun f hf y hy ↦ (hM f hf y hy).trans_lt (by linarith))

/-- **The lower complexity bound for the non-strict goal, for methods that may answer anywhere**,
with at least one query: if a zero-order method `M` finds, after `N ≥ 1` queries, a point at most
`ε` above every value on the box `[0, 1]ⁿ`, for every `f` that is `L`-Lipschitz on all of
`ι → ℝ` in the sup norm, then `⌈L / (2 ε)⌉₊ⁿ ≤ N`. -/
theorem ceil_pow_le_of_forall_output_le_add_of_ne_zero [Fintype ι] (M : Method ι) {L : ℝ≥0}
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN0 : N ≠ 0)
    (hM : ∀ f : (ι → ℝ) → ℝ, LipschitzWith L f →
      ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) ≤ f y + ε) :
    ⌈(L : ℝ) / (2 * ε)⌉₊ ^ Fintype.card ι ≤ N := by
  obtain ⟨ε', hε', h⟩ := exists_lt_ceil_le_floor_add_one L hε
  exact (Nat.pow_le_pow_left h _).trans (pow_le_of_forall_output_lt_add_of_ne_zero M
    (hε.trans hε') hN0 fun f hf y hy ↦ (hM f hf y hy).trans_lt (by linarith))

/-- **No query is needed for the non-strict goal** of finding a point at most `ε` above the minimum
on `[0, 1]ⁿ` of every function that is `L`-Lipschitz on the box in the sup norm if and only if
`n = 0` or `ε ≥ L / 2`: then the centre `(1/2, …, 1/2)` of the box is such a point
(`ConvexAnalysis.ZeroOrder.centerMethod`). Compare
`ConvexAnalysis.ZeroOrder.exists_forall_output_zero_lt_add_iff`, where `ε = L / 2` needs `2ⁿ`
queries. -/
theorem exists_forall_output_zero_le_add_iff [Fintype ι] {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε) :
    (∃ M : Method ι, ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
        ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f 0) ≤ f y + ε) ↔
      Fintype.card ι = 0 ∨ (L : ℝ) ≤ 2 * ε := by
  refine ⟨fun ⟨M, hM⟩ ↦ ?_,
    fun h ↦ ⟨centerMethod, fun f hf y hy ↦ output_centerMethod_le_add hε.le h hf hy 0⟩⟩
  by_contra! h
  rcases (exists_forall_output_zero_lt_add_iff (L := L) (ε := L / 2) (by linarith [h.2])).1
    ⟨M, fun f hf y hy ↦ (hM f hf y hy).trans_lt (by linarith [h.2])⟩ with hn | hL
  · exact h.1 hn
  · linarith

/-- **The exact complexity for the non-strict goal, for methods that answer with a query**: for
`L > 0` and `ε > 0`, the least number `N` of queries such that some zero-order method answers,
after `N` queries, with one of its queries, and with a point at most `ε` above every value on the
box `[0, 1]ⁿ`, for every `f` that is `L`-Lipschitz on the box in the sup norm, is
`⌈L / (2 ε)⌉₊ⁿ`. It differs from the strict goal
(`ConvexAnalysis.ZeroOrder.isLeast_pow_output_eq_query`) only if `L / (2 ε)` is an integer, and
then it is Nesterov's lower bound `⌊L / (2 ε)⌋₊ⁿ` ([Nesterov, Theorem 1.1.2][Nesterov]). The
condition `L > 0` is needed: for `L = 0` and `n ≥ 1` the least number is `1`, as a method that
answers with a query needs one, not `⌈0⌉₊ⁿ = 0`. The lower bound
(`ConvexAnalysis.ZeroOrder.ceil_pow_le_of_forall_output_eq_query`) needs both conditions only on
the functions that are `L`-Lipschitz on all of `ι → ℝ`, so the exact complexity for that class
is the same; `ConvexAnalysis.ZeroOrder.isLeast_ceil_pow_output_eq_query_mem_Icc` adds the
condition that the answer lies in the box. -/
theorem isLeast_ceil_pow_output_eq_query [Fintype ι] {L : ℝ≥0} (hL : 0 < L) {ε : ℝ}
    (hε : 0 < ε) :
    IsLeast {N | ∃ M : Method ι, ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
        (∃ k < N, M.output f N = M.query f k) ∧
          ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) ≤ f y + ε}
      (⌈(L : ℝ) / (2 * ε)⌉₊ ^ Fintype.card ι) := by
  have hp : 0 < ⌈(L : ℝ) / (2 * ε)⌉₊ :=
    Nat.ceil_pos.2 (div_pos (NNReal.coe_pos.2 hL) (by positivity))
  exact ⟨⟨gridMethod _, fun f hf ↦ ⟨(exists_output_gridMethod_eq_query _ (pow_pos hp _) f).imp
      fun _ ⟨hk, h, _⟩ ↦ ⟨hk, h⟩, fun _ hy ↦ output_gridMethod_ceil_le_add hε hf hy⟩⟩,
    fun _ ⟨M, hM⟩ ↦ ceil_pow_le_of_forall_output_eq_query M hε
      (fun f hf ↦ (hM f hf.lipschitzOnWith).1) fun f hf ↦ (hM f hf.lipschitzOnWith).2⟩

/-- **The exact complexity for the non-strict goal, for methods that may answer anywhere**: for
`ε > 0` and `L ≥ 0`, the least number `N` of queries such that some zero-order method finds,
after `N` queries, a point at most `ε` above every value on the box `[0, 1]ⁿ`, for every `f` that
is `L`-Lipschitz on the box in the sup norm, is `0` if `n = 0` or `ε ≥ L / 2`, and
`⌈L / (2 ε)⌉₊ⁿ` otherwise. If `L / (2 ε)` is an integer and `ε < L / 2`, this is Nesterov's lower
bound `⌊L / (2 ε)⌋₊ⁿ` ([Nesterov, Theorem 1.1.2][Nesterov]); for `ε = L / 2` the formula
`⌊L / (2 ε)⌋₊ⁿ` of his bound gives `1` (his theorem assumes `ε < L / 2`), but no query is needed.
The same holds for the class of functions that are `L`-Lipschitz on all of `ι → ℝ`, and
`ConvexAnalysis.ZeroOrder.isLeast_ite_ceil_pow_mem_Icc` adds the condition that the answer lies
in the box. -/
theorem isLeast_ite_ceil_pow [Fintype ι] (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    IsLeast {N | ∃ M : Method ι, ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
        ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) ≤ f y + ε}
      (if Fintype.card ι = 0 ∨ (L : ℝ) ≤ 2 * ε then 0
        else ⌈(L : ℝ) / (2 * ε)⌉₊ ^ Fintype.card ι) := by
  split_ifs with h
  · exact ⟨(exists_forall_output_zero_le_add_iff hε).2 h, fun _ _ ↦ Nat.zero_le _⟩
  · push Not at h
    refine ⟨⟨gridMethod _, fun f hf y hy ↦ output_gridMethod_ceil_le_add hε hf hy⟩, ?_⟩
    rintro N ⟨M, hM⟩
    rcases eq_or_ne N 0 with rfl | hN0
    · rcases (exists_forall_output_zero_le_add_iff hε).1 ⟨M, hM⟩ with hn | hle
      · exact absurd hn h.1
      · exact absurd hle (not_le.2 h.2)
    · exact ceil_pow_le_of_forall_output_le_add_of_ne_zero M hε hN0
        fun f hf ↦ hM f hf.lipschitzOnWith

/-! ### Methods that answer in the box

The goal of [Nesterov, Theorem 1.1.2][Nesterov] (the class `P∞`) and the goal (1.1.7) of
[Nesterov, Corollary 1.1.1][Nesterov] ask for an answer `x̂` in the box `[0, 1]ⁿ`. The exact
complexities do not change under this condition: the uniform grid method and the centre method
query and answer in the box. -/

/-- **The exact complexity for methods that answer with a query, in the box**:
`ConvexAnalysis.ZeroOrder.isLeast_pow_output_eq_query` with the condition `x̂ ∈ [0, 1]ⁿ` of the
goal of [Nesterov, Theorem 1.1.2][Nesterov]; the value is again `(⌊L / (2 ε)⌋₊ + 1)ⁿ`. -/
theorem isLeast_pow_output_eq_query_mem_Icc [Fintype ι] (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    IsLeast {N | ∃ M : Method ι, ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
        (∃ k < N, M.output f N = M.query f k) ∧ M.output f N ∈ Icc (0 : ι → ℝ) 1 ∧
          ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε}
      ((⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι) :=
  ⟨⟨gridMethod _, fun f hf ↦ ⟨(exists_output_gridMethod_eq_query _
      (pow_pos (Nat.succ_pos _) _) f).imp fun _ ⟨hk, h, _⟩ ↦ ⟨hk, h⟩,
      output_gridMethod_mem_Icc _ _ f, fun _ hy ↦ output_gridMethod_lt_add hε hf hy⟩⟩,
    fun _ ⟨M, hM⟩ ↦ (isLeast_pow_output_eq_query L hε).2
      ⟨M, fun f hf ↦ ⟨(hM f hf).1, (hM f hf).2.2⟩⟩⟩

/-- **The exact complexity for all methods, in the box**:
`ConvexAnalysis.ZeroOrder.isLeast_pow_of_two_mul_le` (`n ≥ 1`, `0 < ε ≤ L / 2`) with the
condition `x̂ ∈ [0, 1]ⁿ` of the goal of [Nesterov, Theorem 1.1.2][Nesterov]; the value is again
`(⌊L / (2 ε)⌋₊ + 1)ⁿ`. -/
theorem isLeast_pow_of_two_mul_le_mem_Icc [Fintype ι] [Nonempty ι] (L : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) (hεL : 2 * ε ≤ L) :
    IsLeast {N | ∃ M : Method ι, ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
        M.output f N ∈ Icc (0 : ι → ℝ) 1 ∧ ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε}
      ((⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι) :=
  ⟨⟨gridMethod _, fun f hf ↦ ⟨output_gridMethod_mem_Icc _ _ f,
      fun _ hy ↦ output_gridMethod_lt_add hε hf hy⟩⟩,
    fun _ ⟨M, hM⟩ ↦ (isLeast_pow_of_two_mul_le L hε hεL).2 ⟨M, fun f hf ↦ (hM f hf).2⟩⟩

/-- **The exact complexity for all methods, in the box, in all cases**:
`ConvexAnalysis.ZeroOrder.isLeast_ite_pow` with the condition `x̂ ∈ [0, 1]ⁿ` of the goal of
[Nesterov, Theorem 1.1.2][Nesterov]: `0` if `n = 0` or `ε > L / 2`, and `(⌊L / (2 ε)⌋₊ + 1)ⁿ`
otherwise. -/
theorem isLeast_ite_pow_mem_Icc [Fintype ι] (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    IsLeast {N | ∃ M : Method ι, ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
        M.output f N ∈ Icc (0 : ι → ℝ) 1 ∧ ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) < f y + ε}
      (if Fintype.card ι = 0 ∨ (L : ℝ) < 2 * ε then 0
        else (⌊(L : ℝ) / (2 * ε)⌋₊ + 1) ^ Fintype.card ι) := by
  refine ⟨?_, fun _ ⟨M, hM⟩ ↦ (isLeast_ite_pow L hε).2 ⟨M, fun f hf ↦ (hM f hf).2⟩⟩
  split_ifs with h
  · exact ⟨centerMethod, fun f hf ↦ ⟨output_centerMethod_mem_Icc f 0,
      fun _ hy ↦ output_centerMethod_lt_add hε h hf hy 0⟩⟩
  · exact ⟨gridMethod _, fun f hf ↦ ⟨output_gridMethod_mem_Icc _ _ f,
      fun _ hy ↦ output_gridMethod_lt_add hε hf hy⟩⟩

/-- **The exact complexity for the non-strict goal, for methods that answer with a query in the
box**: `ConvexAnalysis.ZeroOrder.isLeast_ceil_pow_output_eq_query` (`L > 0`) with the goal (1.1.7)
of [Nesterov, Corollary 1.1.1][Nesterov], which asks for `x̂ ∈ [0, 1]ⁿ`; the value is again
`⌈L / (2 ε)⌉₊ⁿ`. -/
theorem isLeast_ceil_pow_output_eq_query_mem_Icc [Fintype ι] {L : ℝ≥0} (hL : 0 < L) {ε : ℝ}
    (hε : 0 < ε) :
    IsLeast {N | ∃ M : Method ι, ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
        (∃ k < N, M.output f N = M.query f k) ∧ M.output f N ∈ Icc (0 : ι → ℝ) 1 ∧
          ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) ≤ f y + ε}
      (⌈(L : ℝ) / (2 * ε)⌉₊ ^ Fintype.card ι) := by
  have hp : 0 < ⌈(L : ℝ) / (2 * ε)⌉₊ :=
    Nat.ceil_pos.2 (div_pos (NNReal.coe_pos.2 hL) (by positivity))
  exact ⟨⟨gridMethod _, fun f hf ↦ ⟨(exists_output_gridMethod_eq_query _ (pow_pos hp _) f).imp
      fun _ ⟨hk, h, _⟩ ↦ ⟨hk, h⟩, output_gridMethod_mem_Icc _ _ f,
      fun _ hy ↦ output_gridMethod_ceil_le_add hε hf hy⟩⟩,
    fun _ ⟨M, hM⟩ ↦ (isLeast_ceil_pow_output_eq_query hL hε).2
      ⟨M, fun f hf ↦ ⟨(hM f hf).1, (hM f hf).2.2⟩⟩⟩

/-- **The exact complexity for the non-strict goal, for methods that answer in the box**:
`ConvexAnalysis.ZeroOrder.isLeast_ite_ceil_pow` with the goal (1.1.7) of
[Nesterov, Corollary 1.1.1][Nesterov]: find `x̂ ∈ [0, 1]ⁿ` with `f x̂ - min f ≤ ε`. The value is
`0` if `n = 0` or `ε ≥ L / 2`, and `⌈L / (2 ε)⌉₊ⁿ` otherwise. -/
theorem isLeast_ite_ceil_pow_mem_Icc [Fintype ι] (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    IsLeast {N | ∃ M : Method ι, ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith L f (Icc 0 1) →
        M.output f N ∈ Icc (0 : ι → ℝ) 1 ∧ ∀ y ∈ Icc (0 : ι → ℝ) 1, f (M.output f N) ≤ f y + ε}
      (if Fintype.card ι = 0 ∨ (L : ℝ) ≤ 2 * ε then 0
        else ⌈(L : ℝ) / (2 * ε)⌉₊ ^ Fintype.card ι) := by
  refine ⟨?_, fun _ ⟨M, hM⟩ ↦ (isLeast_ite_ceil_pow L hε).2 ⟨M, fun f hf ↦ (hM f hf).2⟩⟩
  split_ifs with h
  · exact ⟨centerMethod, fun f hf ↦ ⟨output_centerMethod_mem_Icc f 0,
      fun _ hy ↦ output_centerMethod_le_add hε.le h hf hy 0⟩⟩
  · exact ⟨gridMethod _, fun f hf ↦ ⟨output_gridMethod_mem_Icc _ _ f,
      fun _ hy ↦ output_gridMethod_ceil_le_add hε hf hy⟩⟩

/-! ### No exact method with finitely many evaluations -/

/-- **No method minimizes every Lipschitz function exactly with finitely many evaluations**
([HT, Theorem XI.1][HT], there for an interval): for every zero-order method `M` on the box
`[0, 1]ⁿ`, `n ≥ 1`, every `L > 0` and every number `N` of evaluations, some `L`-Lipschitz `f`, on
which `M` runs as on the zero function, has a value on the box below its value at the answer of
`M` after `N` evaluations. `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_lt_output_find` allows
a number of evaluations that depends on the values seen. Horst and Tuy's definition (1) of
Lipschitz functions has `L > 0`; for `L = 0` the class consists of the constants and no
evaluation is needed. -/
theorem exists_lipschitzWith_lt_output [Fintype ι] [Nonempty ι] (M : Method ι) {L : ℝ≥0}
    (hL : 0 < L) (N : ℕ) :
    ∃ f : (ι → ℝ) → ℝ, LipschitzWith L f ∧ M.history f N = M.history 0 N ∧
      ∃ y ∈ Icc (0 : ι → ℝ) 1, f y < f (M.output f N) := by
  have hL' : (0 : ℝ) < L := hL
  have hL0 : (L : ℝ) ≠ 0 := hL'.ne'
  have hε : (0 : ℝ) < L / (2 * (N + 1)) := by positivity
  have hN : N + 1 < (⌊(L : ℝ) / (2 * (L / (2 * (N + 1))))⌋₊ + 1) ^ Fintype.card ι := by
    have : (L : ℝ) / (2 * (L / (2 * (N + 1)))) = ((N + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [this, Nat.floor_natCast]
    exact (Nat.lt_succ_self _).trans_le (Nat.le_self_pow Fintype.card_ne_zero _)
  obtain ⟨f, hf, hh, -, h0, -, y, hy, hfy⟩ := exists_lipschitzWith_output_eq_zero M hε hN
  exact ⟨f, hf, hh, y, hy, by rw [h0, hfy]; exact neg_lt_zero.2 hε⟩

/-- **[HT, Theorem XI.1][HT] for methods with a stopping rule**: let `M` stop after the first
number `N` of queries for which `stop (M.history f N)` holds, and let it stop on every function.
Then for `n ≥ 1` and `L > 0` some `L`-Lipschitz `f` has a value on the box `[0, 1]ⁿ` below its
value at the answer of `M`. The number of evaluations may depend on the values seen; on the
resisting function of `ConvexAnalysis.ZeroOrder.exists_lipschitzWith_lt_output` for the stopping
time on the zero function, `M` sees the same values, stops at the same time and gives the same
answer. -/
theorem exists_lipschitzWith_lt_output_find [Fintype ι] [Nonempty ι] (M : Method ι) {L : ℝ≥0}
    (hL : 0 < L) (stop : List ((ι → ℝ) × ℝ) → Prop) [DecidablePred stop]
    (hstop : ∀ f : (ι → ℝ) → ℝ, ∃ N, stop (M.history f N)) :
    ∃ f : (ι → ℝ) → ℝ, LipschitzWith L f ∧
      ∃ y ∈ Icc (0 : ι → ℝ) 1, f y < f (M.output f (Nat.find (hstop f))) := by
  obtain ⟨f, hf, hh, y, hy, hfy⟩ := exists_lipschitzWith_lt_output M hL (Nat.find (hstop 0))
  have hN : Nat.find (hstop f) = Nat.find (hstop 0) := by
    rw [Nat.find_eq_iff]
    refine ⟨by rw [hh]; exact Nat.find_spec (hstop 0), fun n hn ↦ ?_⟩
    rw [Method.history_eq_of_le hn.le hh]
    exact Nat.find_min (hstop 0) hn
  exact ⟨f, hf, y, hy, by rw [hN]; exact hfy⟩

end ZeroOrder

end ConvexAnalysis
