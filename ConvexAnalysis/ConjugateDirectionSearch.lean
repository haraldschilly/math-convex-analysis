/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ConjugateGradient

/-!
# Conjugate directions without derivatives

Powell's method for a quadratic function builds conjugate directions from line searches alone [NW,
Section 9.4][NW]. It rests on the parallel subspace property: the difference of the minimizers over
two parallel affine subspaces is conjugate to their directions. For a positive definite quadratic
on a space of dimension `n` the method terminates after `n - 1` outer iterations, unless one of the
directions is `0`.

## Main definitions

* `ConvexAnalysis.IsLineMin f x p y`: `y` is a result of an exact line search from `x` along `p`.
* `ConvexAnalysis.IsConjugateDirectionSearch f n x P z`: a run of [NW, Algorithm 9.3][NW].

## Main statements

* `ConvexAnalysis.inner_map_sub_eq_zero_of_isMinOn`: **the parallel subspace property**
  [NW, (9.26)][NW], for a symmetric `A` and any subspace, in every real inner product space.
* `ConvexAnalysis.IsConjugateDirectionSearch.inner_map_eq_zero_and_inner_residual_eq_zero`: after
  `k` outer iterations the last `k + 1` directions are conjugate and the residual is orthogonal to
  them (first part of [NW, Exercise 9.5][NW]).
* `ConvexAnalysis.IsConjugateDirectionSearch.map_eq_of_forall_ne_zero`: **termination after `n - 1`
  outer iterations** for a positive definite `A`, if the `n` directions present then are not `0`.
* `ConvexAnalysis.IsConjugateDirectionSearch.map_eq_of_linearIndependent`: the same for linearly
  independent initial directions, if the first line search of each of these iterations makes a
  nonzero step (second part of [NW, Exercise 9.5][NW], in a stronger form).
* `ConvexAnalysis.IsConjugateDirectionSearch.map_eq_of_eq`: a run that stands still in an iteration
  whose directions span the space is at the solution.
* `ConvexAnalysis.exists_isConjugateDirectionSearch_map_ne`: a run in `ℝ³` that **stays at a point
  that is not the solution**.

## Implementation notes

The notation is that of `ConjugateGradient.lean`: `A : H →L[ℝ] H` symmetric, and quadratics as the
hypothesis `∀ z, f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫`. Line searches are minimization properties, since the
method uses no gradients. The indices start at `0`, so NW's `x_n` is `x (n - 1)`. NW's text gives
`n - 1` outer iterations and their Exercise 9.5 "at most `n`"; the smaller number is proved here.
NW assume in the text that no conjugate direction is `0`, and in the exercise that no step length
is `0`; both forms are proved here, the second one with a condition only on the first step of each
outer iteration. Procedure 9.4, the safeguard against dependent directions, is left out, and so are
nonquadratic functions.

Mathlib has no conjugate direction method, and no open Mathlib PR proposes one (searched on
2026-12-26 for conjugate direction). ReasBook's formalization of Sun and Yuan's book (branch
`v4.30.0`) has the conjugate direction method with gradients, but no method without derivatives.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 9.4
  ((9.25), (9.26), Algorithm 9.3), Exercise 9.5.
* [M. J. D. Powell, *An efficient method for finding the minimum of a function of several variables
  without calculating derivatives*][Powell1964], the source of the method.

## Tags

conjugate directions, Powell's method, parallel subspace property, exact line search, quadratic
termination, derivative-free optimization
-/

@[expose] public section

open Set Module
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : H →L[ℝ] H} {b : H}
  {f : H → ℝ}

/-! ### The parallel subspace property -/

/-- If `y` minimizes the quadratic `f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫`, `A` symmetric, on the line
`y + ℝ p`, then the residual `A y - b` is orthogonal to `p`. -/
theorem inner_residual_eq_zero_of_forall_le (hAs : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {y p : H} (h : ∀ t : ℝ, f y ≤ f (y + t • p)) :
    ⟪A y - b, p⟫_ℝ = 0 := by
  have h1 := discrim_le_zero (a := ⟪A p, p⟫_ℝ / 2) (b := ⟪A y - b, p⟫_ℝ) (c := 0) fun t ↦ by
    have := h t
    rw [quadratic_add_eq hAs hf, map_smul, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right] at this
    linarith
  rw [discrim, mul_zero, sub_zero] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))

/-- **Parallel subspace property** [NW, (9.26)][NW]: let `f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫` with a
symmetric `A`, let `V` be a subspace and let `y₁`, `y₂` minimize `f` on the parallel affine
subspaces `x₁ + V` and `x₂ + V`. Then `y₂ - y₁` is conjugate to every `v ∈ V`:
`⟪A (y₂ - y₁), v⟫ = 0`. The matrix `A` need not be definite, and `V` may have any dimension. -/
theorem inner_map_sub_eq_zero_of_isMinOn (hAs : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {V : Submodule ℝ H} {x₁ x₂ y₁ y₂ : H}
    (hy₁ : y₁ - x₁ ∈ V) (hy₂ : y₂ - x₂ ∈ V) (h₁ : IsMinOn f {y | y - x₁ ∈ V} y₁)
    (h₂ : IsMinOn f {y | y - x₂ ∈ V} y₂) {v : H} (hv : v ∈ V) : ⟪A (y₂ - y₁), v⟫_ℝ = 0 := by
  have key : ∀ {x y : H}, y - x ∈ V → IsMinOn f {y | y - x ∈ V} y → ⟪A y - b, v⟫_ℝ = 0 :=
    fun {x y} hy h ↦ inner_residual_eq_zero_of_forall_le hAs hf fun t ↦ h (by
      change y + t • v - x ∈ V
      rw [add_sub_right_comm]
      exact V.add_mem hy (V.smul_mem t hv))
  have e : A (y₂ - y₁) = (A y₂ - b) - (A y₁ - b) := by rw [map_sub]; abel
  rw [e, inner_sub_left, key hy₂ h₂, key hy₁ h₁, sub_self]

/-! ### The method -/

/-- `y` is a result of an **exact line search** for `f` from `x` along `p`: a point of the line
`x + ℝ p` that minimizes `f` on it. For `p = 0` this means `y = x`. -/
def IsLineMin (f : H → ℝ) (x p y : H) : Prop :=
  ∃ α : ℝ, y = x + α • p ∧ ∀ t : ℝ, f y ≤ f (x + t • p)

/-- A run of the **conjugate direction method without derivatives** (Powell) with `n` directions,
[NW, Algorithm 9.3][NW] with indices from `0`: `x k` are the outer iterates (NW's `x_{k+1}`),
`P k j`, `j < n`, the directions in outer iteration `k` (NW's `p_{j+1}`), and `z k 0, …, z k n` the
points of the inner iteration. The start `x 0` minimizes `f` along the last direction; the inner
iteration performs exact line searches along `P k 0, …, P k (n - 1)` from `x k`; then the first
direction is dropped, `z k n - z k 0` becomes the last one, and an exact line search along it gives
`x (k + 1)`. NW start from the coordinate directions; the predicate leaves `P 0` free. -/
structure IsConjugateDirectionSearch (f : H → ℝ) (n : ℕ) (x : ℕ → H) (P z : ℕ → ℕ → H) : Prop where
  /-- The start is a minimizer along the last direction. -/
  start : ∀ t : ℝ, f (x 0) ≤ f (x 0 + t • P 0 (n - 1))
  /-- The inner iteration starts at `x k`. -/
  z_zero : ∀ k, z k 0 = x k
  /-- The inner iteration performs exact line searches along the current directions. -/
  z_succ : ∀ k, ∀ j < n, IsLineMin f (z k j) (P k j) (z k (j + 1))
  /-- The directions move up by one place. -/
  shift : ∀ k j, j + 1 < n → P (k + 1) j = P k (j + 1)
  /-- The new last direction is the total step of the inner iteration. -/
  last : ∀ k, P (k + 1) (n - 1) = z k n - z k 0
  /-- The outer iteration ends with an exact line search along the new direction. -/
  x_succ : ∀ k, IsLineMin f (z k n) (P (k + 1) (n - 1)) (x (k + 1))

/-- After an exact line search the residual is orthogonal to the direction, and it stays orthogonal
to every vector conjugate to the direction. -/
private theorem IsLineMin.inner_residual (hAs : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {x p y : H} (h : IsLineMin f x p y) :
    ⟪A y - b, p⟫_ℝ = 0 ∧
      ∀ v, ⟪A p, v⟫_ℝ = 0 → ⟪A x - b, v⟫_ℝ = 0 → ⟪A y - b, v⟫_ℝ = 0 := by
  obtain ⟨α, rfl, hmin⟩ := h
  refine ⟨inner_residual_eq_zero_of_forall_le hAs hf fun t ↦ ?_, fun v hpv hxv ↦ ?_⟩
  · rw [add_assoc, ← add_smul]
    exact hmin _
  · rw [map_add, map_smul, add_sub_right_comm, inner_add_left, real_inner_smul_left, hpv, hxv]
    simp

namespace IsConjugateDirectionSearch

variable {n : ℕ} {x : ℕ → H} {P z : ℕ → ℕ → H}

/-- **The last `k + 1` directions are conjugate after `k` outer iterations**, `k < n`, and the
residual at `x k` is orthogonal to them ([NW, Exercise 9.5][NW]): for the quadratic
`f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫` with a symmetric `A`, `⟪A (P k i), P k j⟫ = 0` for `i ≠ j` and
`⟪A (x k) - b, P k i⟫ = 0` for all `i, j` with `n - 1 - k ≤ i, j < n`. The directions may be `0`,
and `A` need not be definite. -/
theorem inner_map_eq_zero_and_inner_residual_eq_zero (h : IsConjugateDirectionSearch f n x P z)
    (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) (hf : ∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {k : ℕ}
    (hk : k < n) :
    (∀ i j, n ≤ i + k + 1 → i < n → n ≤ j + k + 1 → j < n → i ≠ j → ⟪A (P k i), P k j⟫_ℝ = 0) ∧
      ∀ i, n ≤ i + k + 1 → i < n → ⟪A (x k) - b, P k i⟫_ℝ = 0 := by
  induction k with
  | zero =>
    refine ⟨fun i j hi hi' hj hj' hij ↦ by omega, fun i hi hi' ↦ ?_⟩
    obtain rfl : i = n - 1 := by omega
    exact inner_residual_eq_zero_of_forall_le hAs hf h.start
  | succ k ih =>
    obtain ⟨hconj, hres⟩ := ih (by omega)
    -- the residuals of the inner iteration stay orthogonal to the conjugate directions
    have hinner : ∀ m ≤ n, ∀ i, n ≤ i + k + 1 → i < m → ⟪A (z k m) - b, P k i⟫_ℝ = 0 := by
      intro m hm
      induction m with
      | zero => intro i _ hi; omega
      | succ m ihm =>
        intro i hi him
        have hstep := (h.z_succ k m hm).inner_residual hAs hf
        rcases Nat.lt_succ_iff_lt_or_eq.1 him with hlt | rfl
        · exact hstep.2 _ (hconj m i (by omega) (by omega) hi (by omega) (by omega))
            (ihm (by omega) i hi hlt)
        · exact hstep.1
    -- so the new direction is conjugate to them
    have hnew : ∀ i, n ≤ i + k + 1 → i < n → ⟪A (P (k + 1) (n - 1)), P k i⟫_ℝ = 0 := by
      intro i hi hi'
      have e : A (z k n - z k 0) = (A (z k n) - b) - (A (x k) - b) := by
        rw [map_sub, h.z_zero]; abel
      rw [h.last, e, inner_sub_left, hinner n le_rfl i hi hi', hres i hi hi', sub_self]
    have hsymm : ∀ u v : H, ⟪A u, v⟫_ℝ = ⟪A v, u⟫_ℝ := fun u v ↦ by
      rw [real_inner_comm]
      exact (hAs v u).symm
    have hstep := (h.x_succ k).inner_residual hAs hf
    constructor
    · intro i j hi hi' hj hj' hij
      rcases eq_or_ne i (n - 1) with rfl | hin
      · rw [h.shift k j (by omega)]
        exact hnew (j + 1) (by omega) (by omega)
      · rw [h.shift k i (by omega)]
        rcases eq_or_ne j (n - 1) with rfl | hjn
        · rw [hsymm]
          exact hnew (i + 1) (by omega) (by omega)
        · rw [h.shift k j (by omega)]
          exact hconj _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro i hi hi'
      rcases eq_or_ne i (n - 1) with rfl | hin
      · exact hstep.1
      · rw [h.shift k i (by omega)]
        exact hstep.2 _ (hnew _ (by omega) (by omega)) (hinner n le_rfl _ (by omega) (by omega))

/-- **Finite termination of the conjugate direction method without derivatives** ([NW, Section
9.4][NW]): for the quadratic `f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫` with a symmetric positive definite `A`
on a space of dimension `n ≥ 1`, the run solves `A x = b` after `n - 1` outer iterations, provided
that the `n` directions present after them are not `0`. These are the last initial direction and
the `n - 1` directions computed. With the first line search these are `n ^ 2` line searches. If the
run reaches the solution earlier, at `x k` with `k < n - 1`, the next direction is `0`, so this
theorem does not apply; `ConvexAnalysis.IsConjugateDirectionSearch.map_eq_of_eq` treats that case. A
direction can also be `0` when the solution has not been reached
(`ConvexAnalysis.exists_isConjugateDirectionSearch_map_ne`). -/
theorem map_eq_of_forall_ne_zero (h : IsConjugateDirectionSearch f n x P z)
    (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ)
    (hf : ∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) (hn : 0 < n) (hdim : finrank ℝ H = n)
    (hP : ∀ j < n, P (n - 1) j ≠ 0) : A (x (n - 1)) = b := by
  have : FiniteDimensional ℝ H := .of_finrank_pos (hdim ▸ hn)
  obtain ⟨hconj, hres⟩ := h.inner_map_eq_zero_and_inner_residual_eq_zero hAs hf
    (k := n - 1) (by omega)
  have hli : LinearIndependent ℝ fun i : Fin n ↦ P (n - 1) i :=
    linearIndependent_of_inner_map_eq_zero hA (fun i ↦ hP i i.2) fun i j hij ↦
      hconj i j (by omega) i.2 (by omega) j.2 (Fin.val_injective.ne hij)
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [hdim])
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
  have hle : Submodule.span ℝ (range fun i : Fin n ↦ P (n - 1) i) ≤ (ℝ ∙ (A (x (n - 1)) - b))ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hres i (by omega) i.2)
  rw [hspan] at hle
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle Submodule.mem_top)

/-- The points of the inner iteration differ from the first one by combinations of the directions
after the first. -/
private theorem sub_mem_span (h : IsConjugateDirectionSearch f n x P z) (k : ℕ) {m : ℕ}
    (hm : m + 1 ≤ n) :
    z k (m + 1) - z k 1 ∈ Submodule.span ℝ (range fun j : Fin (n - 1) ↦ P k (j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨α, hα, -⟩ := h.z_succ k (m + 1) hm
    rw [hα, add_sub_right_comm]
    exact add_mem (ih (by omega)) (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨m, by omega⟩, rfl⟩))

/-- **The directions stay linearly independent** as long as the first line search of each outer
iteration makes a nonzero step: if `P 0 0, …, P 0 (n - 1)` are linearly independent and
`z i 1 ≠ z i 0` for all `i < k`, then `P k 0, …, P k (n - 1)` are linearly independent. The function
`f` is arbitrary. -/
theorem linearIndependent (h : IsConjugateDirectionSearch f n x P z)
    (hP : LinearIndependent ℝ fun j : Fin n ↦ P 0 j) {k : ℕ} (hz : ∀ i < k, z i 1 ≠ z i 0) :
    LinearIndependent ℝ fun j : Fin n ↦ P k j := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    specialize ih fun i hi ↦ hz i (by omega)
    obtain _ | m := n
    · exact linearIndependent_empty_type
    have e0 : (fun j : Fin (m + 1) ↦ P k j) = Fin.cons (P k 0) fun j : Fin m ↦ P k (j + 1) := by
      ext1 j
      cases j using Fin.cases <;> simp
    have e1 : (fun j : Fin (m + 1) ↦ P (k + 1) j) =
        Fin.snoc (fun j : Fin m ↦ P k (j + 1)) (z k (m + 1) - z k 0) := by
      ext1 j
      cases j using Fin.lastCases with
      | last => simpa using h.last k
      | cast j => simpa using h.shift k j (by omega)
    rw [e0, linearIndependent_finCons] at ih
    rw [e1, linearIndependent_finSnoc]
    refine ⟨ih.1, fun hmem ↦ ih.2 ?_⟩
    obtain ⟨α, hα, -⟩ := h.z_succ k 0 (by omega)
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact hz k (by omega) (by simpa using hα)
    have h1 := sub_mem hmem (h.sub_mem_span k (m := m) le_rfl)
    rw [sub_sub_sub_cancel_left, hα, add_sub_cancel_left] at h1
    exact (Submodule.smul_mem_iff _ hα0).1 h1

/-- **Finite termination for nonzero first steps** ([NW, Exercise 9.5][NW], with fewer nonzero steps
and one outer iteration less): for the quadratic `f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫` with a symmetric
positive definite `A` on a space of dimension `n ≥ 1`, the run solves `A x = b` after `n - 1` outer
iterations if the initial directions are linearly independent and the first line search of each of
these iterations makes a nonzero step. The exercise asks for nonzero steps in all line searches.
Without the condition on the steps the statement fails
(`ConvexAnalysis.exists_isConjugateDirectionSearch_map_ne`). -/
theorem map_eq_of_linearIndependent (h : IsConjugateDirectionSearch f n x P z)
    (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ)
    (hf : ∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) (hn : 0 < n) (hdim : finrank ℝ H = n)
    (hP : LinearIndependent ℝ fun j : Fin n ↦ P 0 j) (hz : ∀ k < n - 1, z k 1 ≠ z k 0) :
    A (x (n - 1)) = b :=
  h.map_eq_of_forall_ne_zero hAs hA hf hn hdim fun j hj ↦
    (h.linearIndependent hP hz).ne_zero ⟨j, hj⟩

/-- **A run that stands still is at the solution, if its directions span the space**: for the
quadratic `f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫` with a symmetric positive definite `A`, if the inner
iteration `k` returns to its start, `z k n = z k 0`, so that the new direction is `0`, and
`P k 0, …, P k (n - 1)` span `H`, then `A (x k) = b`. -/
theorem map_eq_of_eq (h : IsConjugateDirectionSearch f n x P z)
    (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ)
    (hf : ∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {k : ℕ}
    (hP : Submodule.span ℝ (range fun j : Fin n ↦ P k j) = ⊤) (hz : z k n = z k 0) :
    A (x k) = b := by
  -- the values do not increase, so they are constant and every line search stays at `x k`
  have hle : ∀ j < n, f (z k (j + 1)) ≤ f (z k j) := fun j hj ↦ by
    obtain ⟨α, -, hmin⟩ := h.z_succ k j hj
    simpa using hmin 0
  have hdown : ∀ i ≤ n, f (z k n) ≤ f (z k i) := fun i hi ↦
    Nat.decreasingInduction (motive := fun i _ ↦ f (z k n) ≤ f (z k i))
      (fun i hi ih ↦ ih.trans (hle i hi)) le_rfl hi
  have hstay : ∀ i ≤ n, z k i = x k := fun i hi ↦ by
    induction i with
    | zero => exact h.z_zero k
    | succ i ih =>
      specialize ih (by omega)
      obtain ⟨α, hα, hmin⟩ := h.z_succ k i hi
      have h0 := inner_residual_eq_zero_of_forall_le hAs hf (y := z k (i + 1)) (p := P k i)
        fun t ↦ by rw [hα, add_assoc, ← add_smul, ← hα]; exact hmin _
      have h1 := quadratic_add_eq hAs hf (z k (i + 1)) (-(α • P k i))
      rw [show z k (i + 1) + -(α • P k i) = z k i by rw [hα]; abel, inner_neg_right,
        real_inner_smul_right, h0, map_neg, inner_neg_neg] at h1
      have h2 := hdown (i + 1) hi
      rw [hz, h.z_zero, ← ih] at h2
      have h3 : α • P k i = 0 := by
        by_contra hne
        linarith [hA _ hne]
      rw [hα, h3, add_zero, ih]
  have hle : Submodule.span ℝ (range fun j : Fin n ↦ P k j) ≤ (ℝ ∙ (A (x k) - b))ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h1 := ((h.z_succ k j j.2).inner_residual hAs hf).1
    rw [hstay _ j.2] at h1
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 h1
  rw [hP] at hle
  exact sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1
    (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle Submodule.mem_top)))

end IsConjugateDirectionSearch

/-! ### A run that does not reach the solution -/

/-- **The method can stop at a point that is not a solution**: in `ℝ³`, for the quadratic with the
positive definite matrix `A = [[2, 1, 0], [1, 2, 0], [0, 0, 1]]` and `b = 0`, there is a run from
`(1, -2, 0)` with the coordinate directions that stays at `(1, -1/2, 0)` for ever. The first line
search makes no step, so the first direction `e₁` is lost and the new direction is a multiple of
`e₂`. So linearly independent initial directions do not suffice in
`ConvexAnalysis.IsConjugateDirectionSearch.map_eq_of_linearIndependent`. -/
theorem exists_isConjugateDirectionSearch_map_ne :
    ∃ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 3))
      (P z : ℕ → ℕ → EuclideanSpace ℝ (Fin 3)),
      (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).IsSymmetric ∧
      (∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) ∧ (∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪0, z⟫_ℝ) ∧
      IsConjugateDirectionSearch f 3 x P z ∧ (LinearIndependent ℝ fun j : Fin 3 ↦ P 0 j) ∧
      ∀ k, A (x k) ≠ 0 := by
  let A := (Matrix.toEuclideanLin (𝕜 := ℝ) !![2, 1, 0; 1, 2, 0; 0, 0, 1]).toContinuousLinearMap
  have hA : ∀ u v, ⟪A u, v⟫_ℝ =
      (2 * u 0 + u 1) * v 0 + (u 0 + 2 * u 1) * v 1 + u 2 * v 2 := fun u v ↦ by
    simp [A, PiLp.inner_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct]
    ring
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, -2, 0]
  let w : EuclideanSpace ℝ (Fin 3) := !₂[1, -1 / 2, 0]
  let d : EuclideanSpace ℝ (Fin 3) := !₂[0, 3 / 2, 0]
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ ⟪A z, z⟫_ℝ / 2 - ⟪0, z⟫_ℝ
  let P : ℕ → ℕ → EuclideanSpace ℝ (Fin 3)
    | 0, 0 => e 0 | 0, 1 => e 1 | 0, 2 => e 2
    | 1, 0 => e 1 | 1, 1 => e 2 | 1, 2 => d
    | 2, 0 => e 2 | 2, 1 => d
    | 3, 0 => d
    | _, _ => 0
  let z : ℕ → ℕ → EuclideanSpace ℝ (Fin 3)
    | 0, 0 => x₀ | 0, 1 => x₀ | _, _ => w
  -- at `w` every line search along a direction without first component stays
  have hw : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = 0 → IsLineMin f w p w := fun p hp ↦ by
    refine ⟨0, by simp, fun t ↦ ?_⟩
    simp [f, hA, w, hp]
    nlinarith [sq_nonneg (t * p 1), sq_nonneg (t * p 2)]
  have hP0 : ∀ k j, P (k + 1) j 0 = 0 := fun k j ↦ by
    rcases k with _ | _ | _ | k <;> rcases j with _ | _ | _ | j <;> simp [P, e, d]
  refine ⟨A, f, fun k ↦ z k 0, P, z, fun u v ↦ ?_, fun u hu ↦ ?_, fun _ ↦ rfl,
    ⟨fun t ↦ ?_, fun _ ↦ rfl, fun k j hj ↦ ?_, fun k j hj ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩, ?_,
    fun k h0 ↦ ?_⟩
  · change ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ
    rw [real_inner_comm (A v), hA, hA]
    ring
  · rw [hA]
    by_contra! h
    refine hu ?_
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 0), sq_nonneg (u 2)]
    have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 0), sq_nonneg (u 1)]
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  · simp [f, hA, z, P, e, x₀]
    nlinarith [sq_nonneg t]
  · rcases k with _ | k
    · interval_cases j
      · refine ⟨0, by simp [z], fun t ↦ ?_⟩
        simp [f, hA, z, P, e, x₀]
        nlinarith [sq_nonneg t]
      · refine ⟨3 / 2, ?_, fun t ↦ ?_⟩
        · ext i
          fin_cases i <;> simp [z, P, e, x₀, w]
          norm_num
        · simp [f, hA, z, P, e, x₀, w]
          nlinarith [sq_nonneg (t - 3 / 2)]
      · exact hw _ (by simp [P, e])
    · exact hw _ (hP0 k j)
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals rcases k with _ | _ | _ | k <;> first | rfl | simp [P]
  · rcases k with _ | _ | k
    · ext i
      fin_cases i <;> simp [z, P, d, x₀, w]
      norm_num
    · simp [z, P]
    · simp [z, P]
  · rcases k with _ | k
    · exact hw _ (hP0 0 2)
    · exact hw _ (hP0 (k + 1) 2)
  · convert (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.linearIndependent using 1
    ext1 j
    fin_cases j <;> simp [P, e]
  · have h1 := hA (z k 0) w
    rw [h0, inner_zero_left] at h1
    rcases k with _ | k <;> simp [z, x₀, w] at h1 <;> norm_num at h1

end ConvexAnalysis
