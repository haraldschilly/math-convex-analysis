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

## Implementation notes

The notation is that of `ConjugateGradient.lean`: `A : H →L[ℝ] H` symmetric, and quadratics as the
hypothesis `∀ z, f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫`. Line searches are minimization properties, since the
method uses no gradients. The indices start at `0`, so NW's `x_n` is `x (n - 1)`. NW's text gives
`n - 1` outer iterations and their Exercise 9.5 "at most `n`"; the smaller number is proved here.
NW assume in the text that no conjugate direction is `0`, as here, and in the exercise that no step
length is `0`. If a direction is `0`, the method can stop at a point that is not a solution;
Procedure 9.4, the safeguard against this, is left out, and so are nonquadratic functions.

Mathlib has no conjugate direction method, and no open Mathlib PR proposes one (searched on
2026-12-26 for conjugate direction).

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
  have h1 : ∀ t : ℝ, 0 ≤ t * ⟪A y - b, p⟫_ℝ + t ^ 2 * (⟪A p, p⟫_ℝ / 2) := fun t ↦ by
    have := h t
    rw [quadratic_add_eq hAs hf, map_smul, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right] at this
    linarith
  by_contra hne
  set r := ⟪A y - b, p⟫_ℝ
  set q := ⟪A p, p⟫_ℝ / 2
  have hr : 0 < r ^ 2 := by positivity
  have hq : 0 < |q| + 1 := by positivity
  have h2 := h1 (-(r / (|q| + 1)))
  have h3 : -(r / (|q| + 1)) * r + (-(r / (|q| + 1))) ^ 2 * q =
      r ^ 2 / (|q| + 1) ^ 2 * (q - (|q| + 1)) := by
    field_simp
    ring
  rw [h3] at h2
  have h4 : q - (|q| + 1) < 0 := by linarith [le_abs_self q]
  exact h2.not_gt (mul_neg_of_pos_of_neg (by positivity) h4)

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
the `n - 1` directions computed. With the first line search these are `n ^ 2` line searches. A
direction can be `0` before the solution is reached, as NW remark. -/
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

end IsConjugateDirectionSearch

end ConvexAnalysis
