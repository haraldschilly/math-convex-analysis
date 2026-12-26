/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range

/-!
# The best value found so far

An optimization method evaluates a function `f` at points `x 0, x 1, …`. This file defines the least
of the values `f (x 0), …, f (x k)`, which is called the incumbent value in branch and bound and the
record value for cutting plane methods, and proves its elementary properties.

## Main definitions

* `ConvexAnalysis.bestValue f x k`: the least of the values `f (x 0), …, f (x k)`.

## Main statements

* `ConvexAnalysis.bestValue_le`, `ConvexAnalysis.exists_le_and_apply_eq_bestValue`,
  `ConvexAnalysis.le_bestValue_iff`: it is a lower bound of these values, is attained, and is at
  least `a` iff all of them are.
* `ConvexAnalysis.antitone_bestValue`, `ConvexAnalysis.bestValue_succ`: it decreases with `k`, and
  the next one is its minimum with the new value.
* `ConvexAnalysis.bestValue_sub_le_div`: it is at most every weighted mean of the values.
* `ConvexAnalysis.exists_seq_of_forall_exists_of_congr`: existence of runs of methods that choose
  the next point from all previous ones (cutting plane, level and saw-tooth methods).

## Implementation notes

The values are indexed from `0` and `k` is the last index, so `bestValue f x k` is the least of
`k + 1` values. The definition is Mathlib's `Finset.inf'` over `Finset.range (k + 1)`. Mathlib's
`partialSups` is the maximum of the first `k + 1` terms; on the order dual it would be this minimum.

## Tags

running minimum, best iterate, incumbent, record value
-/

@[expose] public section

namespace ConvexAnalysis

variable {X : Type*} {f : X → ℝ} {x : ℕ → X} {j k : ℕ} {a : ℝ}

/-- The **best value** after step `k`: the least of the values `f (x 0), …, f (x k)`. -/
noncomputable def bestValue (f : X → ℝ) (x : ℕ → X) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one fun j ↦ f (x j)

/-- The best value is at most every value found so far. -/
theorem bestValue_le (h : j ≤ k) : bestValue f x k ≤ f (x j) :=
  Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le h))

/-- The best value is at least `a` iff all values found so far are. -/
theorem le_bestValue_iff : a ≤ bestValue f x k ↔ ∀ i ≤ k, a ≤ f (x i) := by
  simp [bestValue, Nat.lt_succ_iff]

/-- The best value is attained at one of the points found so far. -/
theorem exists_le_and_apply_eq_bestValue (f : X → ℝ) (x : ℕ → X) (k : ℕ) :
    ∃ j ≤ k, f (x j) = bestValue f x k := by
  obtain ⟨j, hj, hjk⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := k))
    fun j ↦ f (x j)
  exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), hjk.symm⟩

/-- The best value depends only on the first `k + 1` points. -/
theorem bestValue_congr {y : ℕ → X} (h : ∀ i ≤ k, x i = y i) : bestValue f x k = bestValue f y k :=
  Finset.inf'_congr _ rfl fun i hi ↦ by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

/-- The best values decrease. -/
theorem antitone_bestValue (f : X → ℝ) (x : ℕ → X) : Antitone (bestValue f x) :=
  fun _ _ h ↦ le_bestValue_iff.2 fun _ hi ↦ bestValue_le (hi.trans h)

/-- The first best value is the first value. -/
theorem bestValue_zero (f : X → ℝ) (x : ℕ → X) : bestValue f x 0 = f (x 0) := by
  obtain ⟨j, hj, hjk⟩ := exists_le_and_apply_eq_bestValue f x 0
  rw [← hjk, Nat.le_zero.1 hj]

/-- The best value after step `k + 1` is the least of the best value after step `k` and the new
value. -/
theorem bestValue_succ (f : X → ℝ) (x : ℕ → X) (k : ℕ) :
    bestValue f x (k + 1) = min (bestValue f x k) (f (x (k + 1))) := by
  refine le_antisymm (le_min (antitone_bestValue f x k.le_succ) (bestValue_le le_rfl)) ?_
  obtain ⟨j, hj, hjk⟩ := exists_le_and_apply_eq_bestValue f x (k + 1)
  rw [← hjk]
  rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj | rfl
  · exact (min_le_left _ _).trans (bestValue_le (Nat.lt_succ_iff.1 hj))
  · exact min_le_right _ _

/-- **The best value is at most a weighted mean of the values**: if `t i ≥ 0` for `i ≤ k`,
`∑_{i ≤ k} t i > 0` and `∑_{i ≤ k} t i (f (x i) - c) ≤ R`, then the best value after step `k` is at
most `R / ∑_{i ≤ k} t i` above `c`. This is how the rates of subgradient methods for the best value
follow from a bound on a sum. -/
theorem bestValue_sub_le_div {t : ℕ → ℝ} {c R : ℝ} (ht : ∀ i ≤ k, 0 ≤ t i)
    (hpos : 0 < ∑ i ∈ Finset.range (k + 1), t i)
    (h : ∑ i ∈ Finset.range (k + 1), t i * (f (x i) - c) ≤ R) :
    bestValue f x k - c ≤ R / ∑ i ∈ Finset.range (k + 1), t i := by
  rw [le_div_iff₀ hpos, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans h
  have hik := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (bestValue_le hik) c) (ht i hik)

/-- The best value is the value of `f` at a point of `D`, so it is at least every lower bound `m` of
`f` on `D`. -/
theorem le_bestValue {D : Set X} {m : ℝ} (hm : ∀ y ∈ D, m ≤ f y) (hx : ∀ k, x k ∈ D) (k : ℕ) :
    m ≤ bestValue f x k :=
  le_bestValue_iff.2 fun i _ ↦ hm _ (hx i)

/-! ### Runs that depend on all previous points -/

/-- A sequence whose terms are chosen depending on all previous terms: if for all `x 0, …, x k ∈ Q`
there is a `p ∈ Q` with `R k x p`, where `R k x` depends on `x 0, …, x k` only, then there is a
sequence in `Q` from every `x₀ ∈ Q` with `R k x (x (k + 1))` for all `k`. -/
theorem exists_seq_of_forall_exists_of_congr {X : Type*} {Q : Set X} {R : ℕ → (ℕ → X) → X → Prop}
    (hR : ∀ k x y p, (∀ i ≤ k, x i = y i) → R k x p → R k y p)
    (hex : ∀ k x, (∀ i ≤ k, x i ∈ Q) → ∃ p ∈ Q, R k x p) {x₀ : X} (hx₀ : x₀ ∈ Q) :
    ∃ x : ℕ → X, x 0 = x₀ ∧ (∀ k, x k ∈ Q) ∧ ∀ k, R k x (x (k + 1)) := by
  have hex' : ∀ k x, ∃ p ∈ Q, (∀ i ≤ k, x i ∈ Q) → R k x p := fun k x ↦ by
    by_cases h : ∀ i ≤ k, x i ∈ Q
    · obtain ⟨p, hp, hp'⟩ := hex k x h
      exact ⟨p, hp, fun _ ↦ hp'⟩
    · exact ⟨x₀, hx₀, fun h' ↦ absurd h' h⟩
  choose next hmem hnext using hex'
  let seq : ℕ → ℕ → X := fun n ↦
    Nat.rec (fun _ ↦ x₀) (fun k y ↦ Function.update y (k + 1) (next k y)) n
  have hseq : ∀ k, seq (k + 1) = Function.update (seq k) (k + 1) (next k (seq k)) := fun _ ↦ rfl
  have hstable : ∀ k m, k ≤ m → seq m k = seq k k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hkm ih => rw [hseq, Function.update_of_ne (by omega), ih]
  have hsucc : ∀ k, seq (k + 1) (k + 1) = next k (seq k) := fun k ↦ by
    rw [hseq, Function.update_self]
  have hQ : ∀ k, seq k k ∈ Q := by
    rintro (_ | k)
    · exact hx₀
    · exact (hsucc k).symm ▸ hmem _ _
  refine ⟨fun n ↦ seq n n, rfl, hQ, fun k ↦ ?_⟩
  refine hR k (seq k) _ _ (fun i hi ↦ hstable i k hi) ?_
  simp only [hsucc k]
  exact hnext k _ fun i hi ↦ hstable i k hi ▸ hQ i

end ConvexAnalysis
