/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.CardIntervalMod

/-!
# The complexity of the convex feasibility problem

A method for the feasibility problem looks for a point of a closed convex set `S ⊆ [-R, R]ⁿ` that
contains a ball of radius `ε`, and learns about `S` only from a separation oracle: at a point
outside `S` the oracle returns a nonzero vector that separates the point from `S`. This file proves
that for every deterministic method and `N ≤ n ln (R / (2 ε))` there are such a set and an oracle
for which none of the first `N` queries lies in `S` [Nesterov, Theorem 3.2.7][Nesterov].

## Main definitions

* `ConvexAnalysis.FeasibilityProblem.query A g k`: the query `k` of the method `A` with the oracle
  `g`. A method is any function from the lists of the past answers to the next query.

## Main statements

* `ConvexAnalysis.FeasibilityProblem.exists_forall_query_notMem`: **the lower bound**: if
  `ε 2^⌈N/n⌉ < R`, some ball `S` of radius `ε` in the box and some separation oracle for `S` are
  such that none of the first `N` queries of the method lies in `S`.
* `ConvexAnalysis.FeasibilityProblem.exists_forall_query_notMem_of_le_logb`,
  `ConvexAnalysis.FeasibilityProblem.exists_forall_query_notMem_of_le_log`: the same for
  `N ≤ n log₂ (R / (2 ε))`, and for `N ≤ n ln (R / (2 ε))` as in
  **[Nesterov, Theorem 3.2.7][Nesterov]**.

## Implementation notes

* The proof is Nesterov's: a resisting oracle halves the box that contains `S` along the coordinate
  directions in turn and keeps the half without the last test point. Two points differ. First, the
  oracle has to be a function of the point that also answers later queries consistently. The set `S`
  and the oracle are therefore constructed by induction on the number of queries, from the answers
  outside the current box. Second, we use open boxes: a query on the common face of two closed
  halves lies in both of them.
* The estimate in the book's proof gives the logarithm to base `2`, which is the larger number; the
  book states the theorem with the natural logarithm.
* A point of `S` counts as found when it is queried. A method that names a point without querying it
  is covered with one answer less: its output after `N - 1` answers is the query `N - 1`. With `N`
  answers and no further query this is not claimed; it fails for `n = 1`, `R = 2 ε`, `N = 0`.
* The queries need not lie in the box. Randomized methods are not covered.
* The lower bound `n ln (M R / (8 ε))` for minimization [Nesterov, Theorem 3.2.8][Nesterov], which
  the book states without proof, is left out.
* ReasBook (branch `v4.30.0`) proves [Nesterov, Theorem 3.2.7][Nesterov] with the natural logarithm,
  and Theorem 3.2.8 (complete on its branch `book/optimization-lean432`). Nothing is adapted.
* Mathlib has nothing on this topic (December 2026, including open pull requests). The complexity of
  global optimization in `ConvexAnalysis.GlobalComplexity` is about function values instead of
  separators.

## References

* [Y. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Section
  3.2.7.

## Tags

feasibility problem, separation oracle, resisting oracle, lower complexity bound, information-based
complexity
-/

@[expose] public section

open Set Metric Finset
open scoped InnerProductSpace

namespace ConvexAnalysis

namespace FeasibilityProblem

/-! ### Methods and their runs -/

section Method

variable {E : Type*}

/-- The answers `[g (x 0), …, g (x (k - 1))]` that a method `A` has received before its query
`k` from the separation oracle `g`. A deterministic method is a function that maps the list of the
answers received so far to the next query; the earlier queries need not be passed on, since they are
determined by the answers. -/
def answers (A : List E → E) (g : E → E) : ℕ → List E
  | 0 => []
  | k + 1 => answers A g k ++ [g (A (answers A g k))]

/-- The query `x k` of the method `A` with the oracle `g`. -/
def query (A : List E → E) (g : E → E) (k : ℕ) : E := A (answers A g k)

/-- After the first answer `a`, a method `A` continues as the method `A (a :: ·)`. -/
theorem answers_succ' (A : List E → E) (g : E → E) (k : ℕ) :
    answers A g (k + 1) = g (A []) :: answers (fun l ↦ A (g (A []) :: l)) g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [answers, ih, answers, List.cons_append]

/-- The queries after the first one are those of the method `A (a :: ·)`. -/
theorem query_succ' (A : List E → E) (g : E → E) (k : ℕ) :
    query A g (k + 1) = query (fun l ↦ A (g (A []) :: l)) g k := by
  rw [query, answers_succ', query]

end Method

/-! ### The resisting oracle -/

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- The number of the halvings of the coordinate `j` in `N` steps that halve the coordinates
`s, s + 1, …` cyclically. -/
def halvings (n N s j : ℕ) : ℕ := #{t ∈ range N | (s + t) % n = j}

/-- The first step halves the coordinate `s`. -/
theorem halvings_succ (N s j : ℕ) :
    halvings n (N + 1) s j = (if s % n = j then 1 else 0) + halvings n N (s + 1) j := by
  simp only [halvings, card_filter]
  rw [sum_range_succ', add_comm, add_zero]
  congr 1
  exact sum_congr rfl fun t _ ↦ by rw [add_assoc, add_comm 1 t]

/-- Every coordinate is halved at most `⌈N / n⌉` times. -/
theorem halvings_zero_le (hn : 0 < n) {j : ℕ} (hj : j < n) (N : ℕ) :
    halvings n N 0 j ≤ (N + n - 1) / n := by
  have h : halvings n N 0 j = N.count (· ≡ j [MOD n]) := by
    rw [halvings, Nat.count_eq_card_filter_range]
    congr 1
    ext t
    simp [Nat.ModEq, Nat.mod_eq_of_lt hj]
  rw [h, Nat.count_modEq_card _ hn, Nat.mod_eq_of_lt hj, Nat.le_div_iff_mul_le hn]
  have h1 := Nat.div_add_mod N n
  split_ifs with h2
  · rw [add_mul, one_mul, mul_comm]
    omega
  · rw [add_zero, mul_comm]
    omega

/-- **The resisting oracle for the feasibility problem** [Nesterov, Section 3.2.7][Nesterov], as an
induction on the number `N` of queries. For every method `A`, every box with center `c` and
half-widths `h j > 0`, every map `G₀` (the answers outside the open box) and `ε ≥ 0` below the
half-widths after `N` cyclic halvings, there are a center `c'` of a box with these half-widths
inside the given one, and an oracle `G` that agrees with `G₀` outside the open box and separates in
the open box all points outside `B(c', ε)` from `B(c', ε)`, such that none of the first `N` queries
lies in the open smaller box. -/
theorem exists_center_and_oracle {ε : ℝ} (hε : 0 ≤ ε) (hn : 0 < n) :
    ∀ (N : ℕ) (A : List ℝⁿ → ℝⁿ) (s : ℕ) (c h : Fin n → ℝ) (G₀ : ℝⁿ → ℝⁿ),
      (∀ j : Fin n, ε < h j / 2 ^ halvings n N s j) →
      ∃ (c' : ℝⁿ) (G : ℝⁿ → ℝⁿ),
        (∀ j : Fin n, |c' j - c j| ≤ h j - h j / 2 ^ halvings n N s j) ∧
        (∀ x : ℝⁿ, ¬ (∀ j, |x j - c j| < h j) → G x = G₀ x) ∧
        (∀ x : ℝⁿ, (∀ j, |x j - c j| < h j) → x ∉ closedBall c' ε →
          G x ≠ 0 ∧ ∀ z ∈ closedBall c' ε, 0 ≤ ⟪G x, x - z⟫_ℝ) ∧
        ∀ t < N, ¬ ∀ j, |query A G t j - c' j| < h j / 2 ^ halvings n N s j := by
  classical
  intro N
  induction N with
  | zero =>
    intro A s c h G₀ hh
    refine ⟨WithLp.toLp 2 c, fun x ↦ if ∀ j, |x j - c j| < h j then x - WithLp.toLp 2 c else G₀ x,
      by simp [halvings], fun x hx ↦ by simp only [hx, ite_false], fun x hx hxb ↦ ?_, by simp⟩
    rw [mem_closedBall_iff_norm, not_le] at hxb
    simp only [hx, implies_true, ite_true]
    refine ⟨norm_pos_iff.1 (hε.trans_lt hxb), fun z hz ↦ ?_⟩
    set b := WithLp.toLp 2 c
    have h1 := (real_inner_le_norm (x - b) (z - b)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) (norm_nonneg _))
    have h2 : ⟪x - b, x - z⟫_ℝ = ‖x - b‖ ^ 2 - ⟪x - b, z - b⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_right, sub_sub_sub_cancel_right]
    rw [h2]
    nlinarith [norm_nonneg (x - b)]
  | succ N ih =>
    intro A s c h G₀ hh
    set i : Fin n := ⟨s % n, Nat.mod_lt _ hn⟩ with hi
    have hpos : ∀ j, 0 < h j := fun j ↦ by
      have := hε.trans_lt (hh j)
      exact (div_pos_iff_of_pos_right (by positivity)).1 this
    -- the side of the first query
    obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ * (A [] i - c i) := by
      rcases le_total 0 (A [] i - c i) with h0 | h0
      · exact ⟨1, .inl rfl, by linarith⟩
      · exact ⟨-1, .inr rfl, by linarith⟩
    -- the half of the box on the other side
    set c₁ : Fin n → ℝ := Function.update c i (c i - σ * (h i / 2)) with hc₁
    set h₁ : Fin n → ℝ := Function.update h i (h i / 2) with hh₁
    have hc₁i : c₁ i = c i - σ * (h i / 2) := Function.update_self ..
    have hh₁i : h₁ i = h i / 2 := Function.update_self ..
    have hc₁j : ∀ j ≠ i, c₁ j = c j := fun j hj ↦ Function.update_of_ne hj ..
    have hh₁j : ∀ j ≠ i, h₁ j = h j := fun j hj ↦ Function.update_of_ne hj ..
    have hhalf : ∀ j : Fin n, h₁ j / 2 ^ halvings n N (s + 1) j =
        h j / 2 ^ halvings n (N + 1) s j := fun j ↦ by
      rw [halvings_succ]
      by_cases hj : j = i
      · subst hj
        rw [hh₁i, ite_eq_left (by rw [hi]), pow_add, pow_one]
        field_simp
      · rw [hh₁j j hj, ite_eq_right (fun h' ↦ hj (Fin.ext h'.symm)), zero_add]
    have hbox : ∀ j, |c₁ j - c j| ≤ h j - h₁ j := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        rw [hc₁i, hh₁i]
        rcases hσ with rfl | rfl
        · rw [abs_le]; constructor <;> linarith [hpos i]
        · rw [abs_le]; constructor <;> linarith [hpos i]
      · rw [hc₁j j hj, hh₁j j hj]
        simp
    -- a point of the box outside its half lies on the side of the first query
    have hside : ∀ x : ℝⁿ, (∀ j, |x j - c j| < h j) → ¬ (∀ j, |x j - c₁ j| < h₁ j) →
        0 ≤ σ * (x i - c i) := fun x hx hx1 ↦ by
      by_contra! hlt
      refine hx1 fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        have h1 := abs_lt.1 (hx i)
        rw [hc₁i, hh₁i, abs_lt]
        rcases hσ with rfl | rfl <;> constructor <;> linarith
      · rw [hc₁j j hj, hh₁j j hj]
        exact hx j
    set G₁ : ℝⁿ → ℝⁿ := fun x ↦
      if ∀ j, |x j - c j| < h j then σ • EuclideanSpace.single i (1 : ℝ) else G₀ x with hG₁
    obtain ⟨c', G, h1, h2, h3, h4⟩ := ih (fun l ↦ A (G₁ (A []) :: l)) (s + 1) c₁ h₁ G₁
      (fun j ↦ by rw [hhalf]; exact hh j)
    simp only [hhalf] at h1 h4
    -- the first query is not in the open half box
    have hq : ¬ ∀ j, |A [] j - c₁ j| < h₁ j := fun hq ↦ by
      have h5 := abs_lt.1 (hq i)
      rw [hc₁i, hh₁i] at h5
      rcases hσ with rfl | rfl <;> linarith
    have hsub : ∀ x : ℝⁿ, (∀ j, |x j - c₁ j| < h₁ j) → ∀ j, |x j - c j| < h j := fun x hx j ↦ by
      have := abs_sub_le (x j) (c₁ j) (c j)
      linarith [hx j, hbox j]
    refine ⟨c', G, fun j ↦ ?_, fun x hx ↦ ?_, fun x hx hxb ↦ ?_, fun t ht ↦ ?_⟩
    · have := abs_sub_le (c' j) (c₁ j) (c j)
      linarith [h1 j, hbox j]
    · rw [h2 x fun hx1 ↦ hx (hsub x hx1), hG₁]
      exact ite_eq_right hx
    · by_cases hx1 : ∀ j, |x j - c₁ j| < h₁ j
      · exact h3 x hx1 hxb
      · have hGx : G x = σ • EuclideanSpace.single i (1 : ℝ) := by
          rw [h2 x hx1, hG₁]
          exact ite_eq_left hx
        rw [hGx]
        refine ⟨smul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (by simp), fun z hz ↦ ?_⟩
        have h5 := hside x hx hx1
        have h6 : |z i - c' i| ≤ ε := by
          have := (PiLp.norm_apply_le (z - c') i).trans (mem_closedBall_iff_norm.1 hz)
          simpa using this
        have h7 := abs_le.1 (h1 i)
        have h8 := abs_le.1 h6
        have h9 := hh i
        rw [hc₁i, hh₁i] at h7
        have h10 : ⟪σ • EuclideanSpace.single i (1 : ℝ), x - z⟫_ℝ = σ * (x i - z i) := by
          rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
          simp
        rw [h10]
        rcases hσ with rfl | rfl <;> linarith
    · cases t with
      | zero =>
        intro h5
        refine hq fun j ↦ ?_
        have := abs_sub_le (A [] j) (c' j) (c₁ j)
        have h6 := h5 j
        simp only [query, answers] at h6
        linarith [h1 j]
      | succ t =>
        have h5 : G (A []) = G₁ (A []) := h2 _ hq
        rw [query_succ', h5]
        exact h4 t (by omega)

/-! ### The lower bound -/

/-- **The lower complexity bound for the feasibility problem**, a sharper form of
[Nesterov, Theorem 3.2.7][Nesterov]: if `ε 2^⌈N/n⌉ < R`, then for every deterministic method `A`
there are a ball `S = B(c, ε)` inside the box `[-R, R]ⁿ` and a separation oracle `g` for `S`, a
fixed function that maps every point outside `S` to a nonzero vector separating it from `S`, such
that none of the first `N` queries of `A` lies in `S`. The value of `g` at points of `S` does not
matter, as the method does not reach them. -/
theorem exists_forall_query_notMem (hn : 0 < n) (A : List ℝⁿ → ℝⁿ) {R ε : ℝ} (hε : 0 ≤ ε) {N : ℕ}
    (hN : ε * 2 ^ ((N + n - 1) / n) < R) :
    ∃ (c : ℝⁿ) (g : ℝⁿ → ℝⁿ), (∀ x ∈ closedBall c ε, ∀ j, |x j| ≤ R) ∧
      (∀ x ∉ closedBall c ε, g x ≠ 0 ∧ ∀ z ∈ closedBall c ε, 0 ≤ ⟪g x, x - z⟫_ℝ) ∧
      ∀ k < N, query A g k ∉ closedBall c ε := by
  classical
  have hR : 0 < R := (by positivity : 0 ≤ ε * 2 ^ ((N + n - 1) / n)).trans_lt hN
  have hh : ∀ j : Fin n, ε < R / 2 ^ halvings n N 0 j := fun j ↦ by
    rw [lt_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left ?_ hε).trans_lt hN
    exact pow_le_pow_right₀ one_le_two (halvings_zero_le hn j.isLt N)
  -- separation from the box
  have hout : ∀ x : ℝⁿ, ∃ u : ℝⁿ, ¬ (∀ j, |x j - 0| < R) →
      u ≠ 0 ∧ ∀ z : ℝⁿ, (∀ j, |z j| ≤ R) → 0 ≤ ⟪u, x - z⟫_ℝ := fun x ↦ by
    by_cases hx : ∀ j, |x j - 0| < R
    · exact ⟨0, fun h ↦ absurd hx h⟩
    push Not at hx
    obtain ⟨j, hj⟩ := hx
    rw [sub_zero, le_abs] at hj
    rcases hj with hj | hj
    · refine ⟨EuclideanSpace.single j 1, fun _ ↦ ⟨by simp, fun z hz ↦ ?_⟩⟩
      rw [EuclideanSpace.inner_single_left]
      have := (abs_le.1 (hz j)).2
      simp only [map_one, one_mul, PiLp.sub_apply]
      linarith
    · refine ⟨-EuclideanSpace.single j 1, fun _ ↦ ⟨by simp, fun z hz ↦ ?_⟩⟩
      rw [inner_neg_left, EuclideanSpace.inner_single_left]
      have := (abs_le.1 (hz j)).1
      simp only [map_one, one_mul, PiLp.sub_apply]
      linarith
  choose G₀ hG₀ using hout
  obtain ⟨c, g, h1, h2, h3, h4⟩ :=
    exists_center_and_oracle hε hn N A 0 (fun _ ↦ 0) (fun _ ↦ R) G₀ hh
  have hcoord : ∀ x ∈ closedBall c ε, ∀ j, |x j - c j| ≤ ε := fun x hx j ↦ by
    have := (PiLp.norm_apply_le (x - c) j).trans (mem_closedBall_iff_norm.1 hx)
    simpa using this
  have hbox : ∀ x ∈ closedBall c ε, ∀ j, |x j| ≤ R := fun x hx j ↦ by
    have h5 := abs_sub_le (x j) (c j) 0
    have h6 := h1 j
    simp only [sub_zero] at h5 h6
    linarith [hcoord x hx j, hh j]
  refine ⟨c, g, hbox, fun x hx ↦ ?_, fun k hk hkS ↦ h4 k hk fun j ↦
    (hcoord _ hkS j).trans_lt (hh j)⟩
  by_cases hxb : ∀ j, |x j - 0| < R
  · exact h3 x hxb hx
  · rw [h2 x hxb]
    exact ⟨(hG₀ x hxb).1, fun z hz ↦ (hG₀ x hxb).2 z (hbox z hz)⟩

/-- The lower bound with the logarithm to base `2`: for `N ≤ n log₂ (R / (2 ε))`, the first `N`
queries of every method miss some ball of radius `ε > 0` in `[-R, R]ⁿ`, with a suitable separation
oracle. The proof of [Nesterov, Theorem 3.2.7][Nesterov] gives this number; the theorem states the
smaller `n ln (R / (2 ε))`
(`ConvexAnalysis.FeasibilityProblem.exists_forall_query_notMem_of_le_log`). -/
theorem exists_forall_query_notMem_of_le_logb (hn : 0 < n) (A : List ℝⁿ → ℝⁿ) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) {N : ℕ} (hN : (N : ℝ) ≤ n * Real.logb 2 (R / (2 * ε))) :
    ∃ (c : ℝⁿ) (g : ℝⁿ → ℝⁿ), (∀ x ∈ closedBall c ε, ∀ j, |x j| ≤ R) ∧
      (∀ x ∉ closedBall c ε, g x ≠ 0 ∧ ∀ z ∈ closedBall c ε, 0 ≤ ⟪g x, x - z⟫_ℝ) ∧
      ∀ k < N, query A g k ∉ closedBall c ε := by
  refine exists_forall_query_notMem hn A hε.le ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (((N + n - 1) / n : ℕ) : ℝ) < Real.logb 2 (R / (2 * ε)) + 1 := by
    have h2 : ((N + n - 1) / n : ℕ) * n ≤ N + n - 1 := Nat.div_mul_le_self _ _
    have h3 : (((N + n - 1) / n : ℕ) : ℝ) * n < N + n := by
      exact_mod_cast (by omega : ((N + n - 1) / n : ℕ) * n < N + n)
    have h4 : (((N + n - 1) / n : ℕ) : ℝ) * n < (Real.logb 2 (R / (2 * ε)) + 1) * n := by linarith
    exact lt_of_mul_lt_mul_right h4 hn'.le
  have h5 : (2 : ℝ) ^ ((N + n - 1) / n) < R / ε := by
    calc (2 : ℝ) ^ ((N + n - 1) / n) = 2 ^ (((N + n - 1) / n : ℕ) : ℝ) :=
          (Real.rpow_natCast _ _).symm
      _ < 2 ^ (Real.logb 2 (R / (2 * ε)) + 1) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
      _ = R / ε := by
          rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (by positivity),
            Real.rpow_one]
          field_simp
  rw [lt_div_iff₀ hε] at h5
  linarith

/-- **[Nesterov, Theorem 3.2.7][Nesterov]**: for `N ≤ n ln (R / (2 ε))`, the first `N` queries of
every method miss some closed convex `S ⊆ [-R, R]ⁿ` that contains a ball of radius `ε > 0`, with a
suitable separation oracle for `S`; here `S` is itself a ball of radius `ε`. -/
theorem exists_forall_query_notMem_of_le_log (hn : 0 < n) (A : List ℝⁿ → ℝⁿ) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) {N : ℕ} (hN : (N : ℝ) ≤ n * Real.log (R / (2 * ε))) :
    ∃ (c : ℝⁿ) (g : ℝⁿ → ℝⁿ), (∀ x ∈ closedBall c ε, ∀ j, |x j| ≤ R) ∧
      (∀ x ∉ closedBall c ε, g x ≠ 0 ∧ ∀ z ∈ closedBall c ε, 0 ≤ ⟪g x, x - z⟫_ℝ) ∧
      ∀ k < N, query A g k ∉ closedBall c ε := by
  refine exists_forall_query_notMem_of_le_logb hn A hR hε (hN.trans ?_)
  have h0 : 0 ≤ Real.log (R / (2 * ε)) := by
    by_contra! h
    have : (n : ℝ) * Real.log (R / (2 * ε)) < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hn) h
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
  exact mul_le_of_le_one_right h0 h2

end FeasibilityProblem

end ConvexAnalysis
