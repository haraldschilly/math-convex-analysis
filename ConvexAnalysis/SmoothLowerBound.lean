/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Algorithms
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The lower complexity bound for smooth convex optimization

No first-order method whose test points lie in the span of the gradients seen so far can
minimize every convex function on `ℝⁿ` with an `L`-Lipschitz gradient faster than at the rate
`O(1 / k²)` while `2 k + 1 ≤ n` ([Nesterov, Section 2.1.2][Nesterov]). The proof is Nesterov's
"worst function in the world", the quadratic
`f_k x = L / 4 (½ [(x⁽¹⁾)² + ∑_{i=1}^{k-1} (x⁽ⁱ⁾ - x⁽ⁱ⁺¹⁾)² + (x⁽ᵏ⁾)²] - x⁽¹⁾)`: at a point
whose coordinates after the `j`-th vanish, its gradient has no nonzero coordinate after the
`(j + 1)`-th, so after `k` gradients a method has reached only the first `k` coordinates, while
the minimizer of `f_{2k+1}` is spread over `2 k + 1` of them. FISTA with `g = 0`, an accelerated
gradient method, attains this bound up to the factor `64 / 3`. Nesterov's bibliographical
comments attribute the original lower bounds to Nemirovsky and Yudin (1983) and this proof to his
lectures of 2004.

## Main definitions

* `ConvexAnalysis.LowerBound.coord k j`: Nesterov's coordinate `x⁽ʲ⁾` of `x : ℝⁿ`, counted from
  `1`, for `1 ≤ j ≤ k`, and `0` otherwise.
* `ConvexAnalysis.LowerBound.diff k`: the difference operator
  `D x = (x⁽¹⁾ - x⁽⁰⁾, …, x⁽ᵏ⁺¹⁾ - x⁽ᵏ⁾)` from `ℝⁿ` to `ℝᵏ⁺¹`, with `x⁽⁰⁾ = x⁽ᵏ⁺¹⁾ = 0`.
* `ConvexAnalysis.LowerBound.worstFunction L k`: the quadratic `f_k` above, and
  `ConvexAnalysis.LowerBound.worstGradient L k` its gradient `L / 4 (A_k x - e₁)`.
* `ConvexAnalysis.LowerBound.worstPoint k`: its minimizer `x̄_k`,
  `x̄_k⁽ⁱ⁾ = 1 - i / (k + 1)` for `i ≤ k`.
* `ConvexAnalysis.LowerBound.coordSubspace k`: the subspace `ℝ^{k,n}` of the points whose
  coordinates after the `k`-th vanish.

## Main statements

* `ConvexAnalysis.LowerBound.convexOn_worstFunction`,
  `ConvexAnalysis.LowerBound.hasGradientAt_worstFunction`,
  `ConvexAnalysis.LowerBound.norm_worstGradient_sub_le`: `f_k` is convex with `L`-Lipschitz
  gradient (`0 ⪯ ∇² f_k ⪯ L I` in [Nesterov, Section 2.1.2][Nesterov]);
  `ConvexAnalysis.LowerBound.worstGradient_apply` is the gradient in coordinates.
* `ConvexAnalysis.LowerBound.isMinOn_worstFunction`,
  `ConvexAnalysis.LowerBound.worstFunction_worstPoint`: for `k ≤ n`, `x̄_k` minimizes `f_k`, with
  the minimal value `f_k* = L / 8 (-1 + 1 / (k + 1))` (2.1.17);
  `ConvexAnalysis.LowerBound.le_worstFunction` is this lower bound for every `k` and `n`.
  `ConvexAnalysis.LowerBound.norm_worstPoint_sq_le` is (2.1.19), `‖x̄_k‖² ≤ (k + 1) / 3`.
* `ConvexAnalysis.LowerBound.worstFunction_eq_of_mem`: `f_p = f_k` on `ℝ^{k,n}` for `p ≥ k`.
* `ConvexAnalysis.LowerBound.span_le_coordSubspace`: [Nesterov, Lemma 2.1.5][Nesterov]: if
  `x j ∈ span {∇ f_p (x 0), …, ∇ f_p (x (j - 1))}` for `j < k`, then
  `span {∇ f_p (x 0), …, ∇ f_p (x (k - 1))} ⊆ ℝ^{k,n}`; hence
  [Nesterov, Corollary 2.1.1][Nesterov] (`ConvexAnalysis.LowerBound.le_worstFunction_of_mem_span`).
* `ConvexAnalysis.LowerBound.exists_lowerBound_of_mem_span`: **the lower complexity bound**
  [Nesterov, Theorem 2.1.7][Nesterov]: for `2 k + 1 ≤ n` and every `x0` there is an
  infinitely differentiable convex `f` with `L`-Lipschitz gradient such that every point `y` of
  `x0 + span {f' (x 0), …, f' (x (k - 1))}`, for test points `x j` that satisfy Assumption 2.1.4,
  has `f y - f* ≥ 3 L ‖x0 - x*‖² / (32 (k + 1)²)` and `‖y - x*‖² ≥ ‖x0 - x*‖² / 8`;
  `ConvexAnalysis.LowerBound.exists_lowerBound` is Nesterov's form for `y = x k`.
* `ConvexAnalysis.sub_mem_span_of_accelerated`: the test points and iterates of accelerated
  gradient methods lie in the span of the past gradients.
* `ConvexAnalysis.LowerBound.exists_fista_lowerBound_upperBound`: **FISTA is optimal up to the
  factor `64 / 3`**: for `2 N + 3 ≤ n` there is such an `f` on which FISTA with the
  Beck–Teboulle momentum has
  `3 L ‖x0 - x*‖² / (32 (N + 2)²) ≤ f (x (N + 1)) - f* ≤ 2 L ‖x0 - x*‖² / (N + 2)²`.

## Implementation notes

* Setting. The space is `EuclideanSpace ℝ (Fin n)`, Nesterov's `ℝⁿ`. Lean counts its coordinates
  `x i`, `i : Fin n`, from `0`; `ConvexAnalysis.LowerBound.coord k j x` is Nesterov's `x⁽ʲ⁾`,
  counted from `1`, so that the formulas read as in the book. It is cut off after `k` (and after
  `n`), which gives the boundary values `x⁽⁰⁾ = x⁽ᵏ⁺¹⁾ = 0` and makes `f_k` depend on the first
  `k` coordinates only; `f_0 = 0`, and `f_k = f_n` for `k ≥ n`. Nesterov's class
  `F_L^{∞,1}(ℝⁿ)` is written out: `ContDiff ℝ ∞ f`, `ConvexOn ℝ univ f`, a gradient `f'` given by
  `HasGradientAt`, and `‖f' x - f' y‖ ≤ L ‖x - y‖`, the form used in `Algorithms.lean`.
* The difference operator. With `D = ConvexAnalysis.LowerBound.diff k` and the first unit vector
  `e₀` of `ℝᵏ⁺¹`, `f_k x = L / 8 (‖D x - e₀‖² - 1)`
  (`ConvexAnalysis.LowerBound.worstFunction_eq_norm_sq`). This gives the gradient
  `L / 4 D† (D x - e₀)`, so Nesterov's tridiagonal matrix is `A_k = D† D` and `e₁ = D† e₀`; it
  gives convexity, and `‖D‖ ≤ 2` gives the Lipschitz constant `L`. The entries of `D x - e₀` sum
  to `-1` (they telescope), so `‖D x - e₀‖² ≥ 1 / (k + 1)` by Cauchy–Schwarz, with equality at
  `x̄_k`, where all entries are `-1 / (k + 1)`. This replaces solving `A_k x = e₁`. (Nesterov's
  text writes `∇ f_k (x) = A_k x - e₁`; the gradient is `L / 4` times this. The solution of
  `A_k x = e₁` is unique in `ℝ^{k,n}`, not in `ℝⁿ` for `k < n`, since `f_k` does not depend on
  the coordinates after the `k`-th.)
* Assumption 2.1.4. Nesterov states it for a method; here it is a hypothesis on one sequence `x`
  of test points, `x j - x 0 ∈ span {f' (x 0), …, f' (x (j - 1))}` for `j < k`, written with
  `Submodule.span ℝ (Set.range fun i : Fin j ↦ f' (x i))`. Since `f` is chosen before the method,
  this is all that is needed, and the sequence may come from any rule, adaptive or not. The bound
  holds for every point `y` of `x 0 + span {f' (x 0), …, f' (x (k - 1))}`, not only for the test
  point `x k`; this covers methods whose output is not a test point, such as FISTA, whose
  `x (N + 1)` lies in the span of the gradients at the test points `y 0, …, y N`.
* Deviations from [Nesterov, Theorem 2.1.7][Nesterov]: `k = 0` is allowed (then `f = f_1` and the
  bounds concern `y = x0`); `n ≥ 2 k + 1` replaces `1 ≤ k ≤ (n - 1) / 2`; the shift to `x0 = 0`
  is done formally, `f x = f_{2k+1} (x - x0)` with minimizer `x0 + x̄_{2k+1}`; the minimizer is
  shown to differ from `x0`, so the bounds are not vacuous for `L > 0`. The proof uses the
  exact value `‖x̄_k‖² = k (2 k + 1) / (6 (k + 1))`
  (`ConvexAnalysis.LowerBound.norm_worstPoint_sq`) in place of (2.1.18) and (2.1.19), and the
  tail sum `(2 k² + 7 k + 6) / (24 (k + 1))` of Nesterov's proof.
* Mathlib has no lower complexity bounds for first-order methods (searched on 2026-11-30: no pull
  request for "lower bound first-order", "lower complexity bound", "Nesterov lower bound",
  "worst function", "Krylov subspace", "accelerated gradient", "oracle complexity",
  "first-order method" or "tridiagonal"); optlib has rates for gradient methods but no lower
  bound. ReasBook (tag `v4.30.0`) proves [Nesterov, Theorem 2.1.7][Nesterov] (its Theorem 2.8,
  `Chap02/Theorem_2_8.lean`) for `1 ≤ k ≤ (n - 1) / 2` and methods given as maps from
  objectives to sequences that satisfy the span condition for every `C¹` objective, with the
  matrix `A_k`; nothing is adapted from it.

## References

* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Section 2.1.2 (Assumption 2.1.4, Lemma 2.1.5, Corollary 2.1.1, Theorem 2.1.7) and
  Section 2.2.1.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Theorem 10.34.
* [A. Beck, M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*][BeckTeboulle2009], SIAM J. Imaging Sci. 2 (2009), 183–202.

## Tags

lower complexity bound, first-order method, smooth convex optimization, worst function,
Krylov subspace, optimal method, FISTA, accelerated gradient method, oracle complexity
-/

@[expose] public section

open Finset
open scoped InnerProductSpace InnerProduct ContDiff

namespace ConvexAnalysis

namespace LowerBound

variable {n : ℕ}

/-! ### Nesterov's worst function -/

/-- Nesterov's coordinate `x⁽ʲ⁾` of `x : ℝⁿ`, counted from `1`, for `1 ≤ j ≤ k` (and `j ≤ n`),
and `0` otherwise. In particular `x⁽⁰⁾ = x⁽ᵏ⁺¹⁾ = 0`, the boundary values in
`ConvexAnalysis.LowerBound.worstFunction L k`. -/
noncomputable def coord (k j : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  if h : 1 ≤ j ∧ j ≤ k ∧ j ≤ n then EuclideanSpace.proj (⟨j - 1, by omega⟩ : Fin n) else 0

/-- `x⁽ʲ⁾` in Lean's coordinates, counted from `0`: `x ⟨j - 1, _⟩` for `1 ≤ j ≤ k` and `j ≤ n`. -/
theorem coord_apply (k j : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    coord k j x = if h : 1 ≤ j ∧ j ≤ k ∧ j ≤ n then x ⟨j - 1, by omega⟩ else 0 := by
  unfold coord
  split_ifs <;> rfl

/-- `x⁽⁰⁾ = 0`. -/
@[simp]
theorem coord_zero (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : coord k 0 x = 0 := by
  simp [coord_apply]

/-- `x⁽ʲ⁾ = 0` for `j > k`, in particular `x⁽ᵏ⁺¹⁾ = 0`. -/
theorem coord_of_lt {k j : ℕ} (h : k < j) (x : EuclideanSpace ℝ (Fin n)) : coord k j x = 0 := by
  rw [coord_apply]
  split_ifs with h'
  · omega
  · rfl

/-- The difference operator `D x = (x⁽¹⁾ - x⁽⁰⁾, x⁽²⁾ - x⁽¹⁾, …, x⁽ᵏ⁺¹⁾ - x⁽ᵏ⁾)` from `ℝⁿ` to
`ℝᵏ⁺¹`, for the coordinates `ConvexAnalysis.LowerBound.coord k`, so `x⁽⁰⁾ = x⁽ᵏ⁺¹⁾ = 0`. Nesterov's
tridiagonal matrix is `A_k = D† D`. -/
noncomputable def diff (k : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin (k + 1) ↦ coord k ((j : ℕ) + 1) - coord k j)

/-- The `j`-th entry of `D x` (counted from `0`) is `x⁽ʲ⁺¹⁾ - x⁽ʲ⁾`. -/
@[simp]
theorem diff_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin (k + 1)) :
    diff k x j = coord k ((j : ℕ) + 1) x - coord k j x := rfl

/-- The entries of `D x` sum to `0`: they telescope from `x⁽⁰⁾ = 0` to `x⁽ᵏ⁺¹⁾ = 0`. -/
theorem sum_diff_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ∑ j, diff k x j = 0 := by
  simp only [diff_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ coord k (j + 1) x - coord k j x) (k + 1),
    sum_range_sub (fun j ↦ coord k j x), coord_of_lt (by omega), coord_zero, sub_zero]

/-- **Nesterov's worst function** ([Nesterov, Section 2.1.2][Nesterov])
`f_k x = L / 4 (½ [(x⁽¹⁾)² + ∑_{i=1}^{k-1} (x⁽ⁱ⁾ - x⁽ⁱ⁺¹⁾)² + (x⁽ᵏ⁾)²] - x⁽¹⁾)`, written as
`L / 4 (½ ∑_{j=0}^{k} (x⁽ʲ⁺¹⁾ - x⁽ʲ⁾)² - x⁽¹⁾)` with `x⁽⁰⁾ = x⁽ᵏ⁺¹⁾ = 0`. Nesterov defines it for
`1 ≤ k ≤ n`; here `f_0 = 0` and `f_k = f_n` for `k ≥ n`. -/
noncomputable def worstFunction (L : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  L / 4 * (1 / 2 * ∑ j ∈ range (k + 1), (coord k (j + 1) x - coord k j x) ^ 2 - coord k 1 x)

/-- `f_k x = L / 8 (‖D x - e₀‖² - 1)` for the difference operator `D`. -/
theorem worstFunction_eq_norm_sq (L : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    worstFunction L k x = L / 8 * (‖diff k x - EuclideanSpace.single 0 1‖ ^ 2 - 1) := by
  rw [@norm_sub_sq_real, EuclideanSpace.real_norm_sq_eq (diff k x),
    EuclideanSpace.inner_single_right, PiLp.norm_single, worstFunction]
  simp only [diff_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (coord k (j + 1) x - coord k j x) ^ 2) (k + 1)]
  simp
  ring

/-- The gradient of `ConvexAnalysis.LowerBound.worstFunction L k`: `L / 4 D† (D x - e₀)` for the
difference operator `D = ConvexAnalysis.LowerBound.diff k`, that is Nesterov's `L / 4 (A_k x - e₁)`
with `A_k = D† D` and `e₁ = D† e₀`; `ConvexAnalysis.LowerBound.worstGradient_apply` gives its
coordinates. -/
noncomputable def worstGradient (L : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (L / 4) • ((diff k)†) (diff k x - EuclideanSpace.single 0 1)

/-- `ConvexAnalysis.LowerBound.worstGradient L k x` is the gradient of `f_k` at `x`. -/
theorem hasGradientAt_worstFunction (L : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (worstFunction L k) (worstGradient L k x) x := by
  have hf : worstFunction (n := n) L k =
      fun x ↦ L / 8 * (‖diff k x - EuclideanSpace.single 0 1‖ ^ 2 - 1) :=
    funext (worstFunction_eq_norm_sq L k)
  rw [hf, hasGradientAt_iff_hasFDerivAt]
  have h := ((((diff k).hasFDerivAt (x := x)).sub_const
    (EuclideanSpace.single 0 1)).norm_sq.sub_const 1).const_mul (L / 8)
  convert h using 1
  ext h
  simp [worstGradient, ContinuousLinearMap.adjoint_inner_left]
  ring

/-- `f_k` is infinitely differentiable (it is a quadratic, so even analytic). -/
theorem contDiff_worstFunction (L : ℝ) (k : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (worstFunction (n := n) L k) := by
  rw [show worstFunction (n := n) L k =
      fun x ↦ L / 8 * (‖diff k x - EuclideanSpace.single 0 1‖ ^ 2 - 1) from
    funext (worstFunction_eq_norm_sq L k)]
  exact contDiff_const.mul
    (((diff k).contDiff.sub contDiff_const).norm_sq ℝ |>.sub contDiff_const)

/-- `f_k` is convex for `L ≥ 0` (`0 ⪯ ∇² f_k` in [Nesterov, Section 2.1.2][Nesterov]). -/
theorem convexOn_worstFunction {L : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    ConvexOn ℝ Set.univ (worstFunction (n := n) L k) := by
  have hf : worstFunction (n := n) L k =
      fun x ↦ L / 8 * (‖diff k x - EuclideanSpace.single 0 1‖ ^ 2 - 1) :=
    funext (worstFunction_eq_norm_sq L k)
  rw [hf]
  have h1 : ConvexOn ℝ Set.univ
      fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦ ‖v - EuclideanSpace.single 0 1‖ := by
    simpa [Function.comp_def, neg_add_eq_sub] using
      (convexOn_norm (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (k + 1))))).translate_right
        (-EuclideanSpace.single 0 1)
  have h2 := (h1.pow (fun _ _ ↦ norm_nonneg _) 2).comp_linearMap (diff (n := n) k).toLinearMap
  have h3 := (h2.add (convexOn_const (-1 : ℝ) convex_univ)).smul (by positivity : 0 ≤ L / 8)
  simpa [Function.comp_def, sub_eq_add_neg] using h3

private theorem sum_range_sq_le (x : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    ∑ j ∈ range m, (if h : j < n then x ⟨j, h⟩ else 0) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have e : ∑ i : Fin n, x i ^ 2 = ∑ j ∈ range n, (if h : j < n then x ⟨j, h⟩ else 0) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (if h : j < n then x ⟨j, h⟩ else 0) ^ 2)]
    simp
  rw [e]
  calc _ ≤ ∑ j ∈ range (max m n), (if h : j < n then x ⟨j, h⟩ else 0) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (le_max_left _ _))
          fun _ _ _ ↦ sq_nonneg _
    _ = _ := by
        symm
        refine sum_subset (range_subset_range.2 (le_max_right _ _)) fun j _ hj ↦ ?_
        simp only [mem_range, not_lt] at hj
        simp [not_lt.2 hj]

/-- `‖D x‖ ≤ 2 ‖x‖`: `(a - b)² ≤ 2 a² + 2 b²`, and every coordinate appears twice. -/
theorem norm_diff_le (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ‖diff k x‖ ≤ 2 * ‖x‖ := by
  set u : ℕ → ℝ := fun j ↦ coord k j x
  have hS : ∑ j ∈ range k, u (j + 1) ^ 2 ≤ ‖x‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (sum_range_sq_le x k)
    refine sum_congr rfl fun j hj ↦ ?_
    simp only [mem_range] at hj
    simp only [u, coord_apply]
    by_cases hjn : j < n
    · simp [hjn, show 1 ≤ j + 1 ∧ j + 1 ≤ k ∧ j + 1 ≤ n by omega]
    · simp [hjn]
  have h0 : u 0 = 0 := coord_zero k x
  have hk : u (k + 1) = 0 := coord_of_lt (by omega) x
  have hsq : ‖diff k x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [diff_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (u (j + 1) - u j) ^ 2) (k + 1)]
    have h1 : ∑ j ∈ range (k + 1), (u (j + 1) - u j) ^ 2 ≤
        ∑ j ∈ range (k + 1), (2 * u (j + 1) ^ 2 + 2 * u j ^ 2) :=
      sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (u (j + 1) + u j)]
    have h2 : ∑ j ∈ range (k + 1), (2 * u (j + 1) ^ 2 + 2 * u j ^ 2) =
        4 * ∑ j ∈ range k, u (j + 1) ^ 2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_succ, sum_range_succ', h0, hk]
      ring
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- The operator norm of the difference operator is at most `2`. -/
theorem opNorm_diff_le (k : ℕ) : ‖diff (n := n) k‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two (norm_diff_le k)

/-- The gradient of `f_k` is `L`-Lipschitz for `L ≥ 0` (`∇² f_k ⪯ L I` in
[Nesterov, Section 2.1.2][Nesterov]): `‖A_k‖ = ‖D‖² ≤ 4`. -/
theorem norm_worstGradient_sub_le {L : ℝ} (hL : 0 ≤ L) (k : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖worstGradient L k x - worstGradient L k y‖ ≤ L * ‖x - y‖ := by
  have e : worstGradient L k x - worstGradient L k y =
      (L / 4) • ((diff k)† ∘L diff k) (x - y) := by
    simp only [worstGradient, ← smul_sub, ← map_sub, ContinuousLinearMap.comp_apply,
      sub_sub_sub_cancel_right]
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 := ((diff (n := n) k)† ∘L diff k).le_opNorm (x - y)
  rw [ContinuousLinearMap.norm_adjoint_comp_self] at h1
  have h2 := opNorm_diff_le (n := n) k
  have h3 : ‖diff (n := n) k‖ * ‖diff (n := n) k‖ ≤ 4 := by
    nlinarith [norm_nonneg (diff (n := n) k)]
  calc L / 4 * ‖((diff k)† ∘L diff k) (x - y)‖
      ≤ L / 4 * (‖diff (n := n) k‖ * ‖diff (n := n) k‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ L / 4 * (4 * ‖x - y‖) := by gcongr
    _ = L * ‖x - y‖ := by ring

private theorem coord_single (k m : ℕ) (i : Fin n) :
    coord k m (EuclideanSpace.single i (1 : ℝ)) = if m = (i : ℕ) + 1 ∧ m ≤ k then 1 else 0 := by
  rw [coord_apply]
  by_cases h : 1 ≤ m ∧ m ≤ k ∧ m ≤ n
  · rw [dite_eq_left h]
    simp only [PiLp.single_apply, Fin.ext_iff]
    congr 1
    apply propext
    omega
  · rw [dite_eq_right h, ite_eq_right (by omega)]

private theorem diff_single_of_lt {k : ℕ} {i : Fin n} (hi : (i : ℕ) < k) :
    diff k (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.single (⟨i, by omega⟩ : Fin (k + 1)) 1 -
        EuclideanSpace.single (⟨i + 1, by omega⟩ : Fin (k + 1)) 1 := by
  ext j
  simp only [diff_apply, coord_single, PiLp.sub_apply, PiLp.single_apply, Fin.ext_iff]
  have := j.isLt
  split_ifs <;> first | omega | norm_num

private theorem diff_single_of_le {k : ℕ} {i : Fin n} (hi : k ≤ (i : ℕ)) :
    diff k (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  ext j
  simp only [diff_apply, coord_single, PiLp.zero_apply]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]

/-- **The gradient of `f_k` in coordinates**: its `i`-th coordinate (counted from `0`, Nesterov's
`(i + 1)`-th) is `L / 4 (2 x⁽ⁱ⁺¹⁾ - x⁽ⁱ⁾ - x⁽ⁱ⁺²⁾ - δ_{i0})` for `i < k` and `0` otherwise, the
`(i + 1)`-th row of `L / 4 (A_k x - e₁)` with the tridiagonal matrix `A_k` of
[Nesterov, Section 2.1.2][Nesterov]. -/
theorem worstGradient_apply (L : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    worstGradient L k x i = if (i : ℕ) < k then
      L / 4 * (2 * coord k (i + 1) x - coord k i x - coord k (i + 2) x -
        if (i : ℕ) = 0 then 1 else 0) else 0 := by
  have e : worstGradient L k x i =
      ⟪EuclideanSpace.single i (1 : ℝ), worstGradient L k x⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  rw [e, worstGradient, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  by_cases hi : (i : ℕ) < k
  · rw [ite_eq_left hi, diff_single_of_lt hi, inner_sub_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    simp only [PiLp.sub_apply, diff_apply, PiLp.single_apply, Fin.ext_iff, Fin.val_zero]
    have : (i : ℕ) + 1 ≠ 0 := by omega
    simp only [this, ite_false, map_one, one_mul, sub_zero, add_assoc, one_add_one_eq_two]
    ring
  · rw [ite_eq_right hi, diff_single_of_le (not_lt.1 hi), inner_zero_left, mul_zero]

/-- **The minimal value of `f_k` is at least `L / 8 (-1 + 1 / (k + 1))`**, for all `k` and `n`
(with equality for `k ≤ n`, `ConvexAnalysis.LowerBound.worstFunction_worstPoint`): the entries of
`D x - e₀` sum to `-1`, so `‖D x - e₀‖² ≥ 1 / (k + 1)` by Cauchy–Schwarz. -/
theorem le_worstFunction {L : ℝ} (hL : 0 ≤ L) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    L / 8 * (-1 + 1 / ((k : ℝ) + 1)) ≤ worstFunction L k x := by
  rw [worstFunction_eq_norm_sq]
  set v := diff k x - EuclideanSpace.single 0 1
  have hsum : ∑ j, v j = -1 := by
    simp only [v, PiLp.sub_apply, sum_sub_distrib, sum_diff_apply, PiLp.single_apply]
    simp
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j ↦ v j)
  rw [hsum, card_univ, Fintype.card_fin, ← EuclideanSpace.real_norm_sq_eq] at hcs
  have h1 : 1 / ((k : ℝ) + 1) ≤ ‖v‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast at hcs
    linarith
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 1) (by positivity : 0 ≤ L / 8)
  linarith

/-! ### The subspaces `ℝ^{k,n}` and the span of the gradients -/

/-- The subspace `ℝ^{k,n} = {x ∈ ℝⁿ | x⁽ⁱ⁾ = 0 for k + 1 ≤ i ≤ n}` of
[Nesterov, Section 2.1.2][Nesterov], in which only the first `k` coordinates can differ from
`0`. -/
def coordSubspace (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i : Fin n, k ≤ (i : ℕ) → x i = 0}
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

/-- `x ∈ ℝ^{k,n}` if and only if the coordinates `x i` with `i ≥ k` (counted from `0`) vanish. -/
theorem mem_coordSubspace {k : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coordSubspace k ↔ ∀ i : Fin n, k ≤ (i : ℕ) → x i = 0 := Iff.rfl

/-- `ℝ^{k,n} ⊆ ℝ^{p,n}` for `k ≤ p`. -/
theorem coordSubspace_mono {k p : ℕ} (h : k ≤ p) : coordSubspace (n := n) k ≤ coordSubspace p :=
  fun _ hx i hi ↦ hx i (h.trans hi)

/-- On `ℝ^{k,n}` the coordinates after the `k`-th vanish. -/
theorem coord_eq_zero_of_mem {k p j : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ coordSubspace k) (hj : k < j) : coord p j x = 0 := by
  rw [coord_apply]
  split_ifs with h
  · exact hx _ (by simp only; omega)
  · rfl

/-- On `ℝ^{k,n}` the cut-off after `p ≥ k` does not change the coordinates. -/
theorem coord_eq_of_mem {k p : ℕ} (hkp : k ≤ p) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ coordSubspace k) (j : ℕ) : coord p j x = coord k j x := by
  by_cases hj : k < j
  · rw [coord_eq_zero_of_mem hx hj, coord_of_lt hj]
  · simp only [coord_apply]
    split_ifs <;> first | rfl | omega

/-- The step of [Nesterov, Lemma 2.1.5][Nesterov]: the gradient of `f_p` maps `ℝ^{k,n}` into
`ℝ^{k+1,n}`, since `A_p` is tridiagonal. No relation between `p` and `k` is needed. -/
theorem worstGradient_mem_coordSubspace (L : ℝ) (p : ℕ) {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ coordSubspace k) : worstGradient L p x ∈ coordSubspace (k + 1) := by
  intro i hi
  rw [worstGradient_apply]
  split_ifs with h h0
  · omega
  · rw [coord_eq_zero_of_mem hx (by omega), coord_eq_zero_of_mem hx (by omega),
      coord_eq_zero_of_mem hx (by omega)]
    ring
  · rfl

/-- `f_p = f_k` on `ℝ^{k,n}` for `p ≥ k` ([Nesterov, Section 2.1.2][Nesterov], where
`k ≤ p ≤ n`). -/
theorem worstFunction_eq_of_mem (L : ℝ) {k p : ℕ} (hkp : k ≤ p) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ coordSubspace k) : worstFunction L p x = worstFunction L k x := by
  simp only [worstFunction, coord_eq_of_mem hkp hx]
  congr 3
  symm
  refine sum_subset (range_subset_range.2 (by omega)) fun j hj hjk ↦ ?_
  simp only [mem_range, not_lt] at hj hjk
  rw [coord_of_lt (by omega), coord_of_lt (by omega)]
  ring

/-- [Nesterov, Lemma 2.1.5][Nesterov]: if the test points satisfy
`x j ∈ L_j = span {∇ f_p (x 0), …, ∇ f_p (x (j - 1))}` for `j < k` (for `j = 0` this says
`x 0 = 0`), then `L_k ⊆ ℝ^{k,n}`. Nesterov assumes `k ≤ p`; this is not needed. -/
theorem span_le_coordSubspace (L : ℝ) (p : ℕ) {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    ∀ {k : ℕ},
      (∀ j < k, x j ∈ Submodule.span ℝ (Set.range fun i : Fin j ↦ worstGradient L p (x i))) →
      Submodule.span ℝ (Set.range fun i : Fin k ↦ worstGradient L p (x i)) ≤ coordSubspace k
  | 0, _ => by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact i.elim0
  | k + 1, hx => by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have ih := span_le_coordSubspace L p (k := k) fun j hj ↦ hx j (by omega)
    have hi : x i ∈ coordSubspace k := ih (Submodule.span_mono
      (by rintro _ ⟨j, rfl⟩; exact ⟨⟨j, by omega⟩, rfl⟩) (hx i i.isLt))
    exact worstGradient_mem_coordSubspace L p hi

/-- [Nesterov, Corollary 2.1.1][Nesterov]: under the hypothesis of
`ConvexAnalysis.LowerBound.span_le_coordSubspace` and `k ≤ p`, every point `y` of
`span {∇ f_p (x 0), …, ∇ f_p (x (k - 1))}`, in particular `y = x k`, has
`f_p y ≥ f_k* = L / 8 (-1 + 1 / (k + 1))`. -/
theorem le_worstFunction_of_mem_span {L : ℝ} (hL : 0 ≤ L) {k p : ℕ} (hkp : k ≤ p)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ j < k, x j ∈ Submodule.span ℝ (Set.range fun i : Fin j ↦ worstGradient L p (x i)))
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Submodule.span ℝ (Set.range fun i : Fin k ↦ worstGradient L p (x i))) :
    L / 8 * (-1 + 1 / ((k : ℝ) + 1)) ≤ worstFunction L p y := by
  rw [worstFunction_eq_of_mem L hkp (span_le_coordSubspace L p hx hy)]
  exact le_worstFunction hL k y

/-! ### The minimizer -/

/-- The minimizer `x̄_k` of `f_k` ([Nesterov, Section 2.1.2][Nesterov]):
`x̄_k⁽ⁱ⁾ = 1 - i / (k + 1)` for `1 ≤ i ≤ k` (Nesterov's coordinates, counted from `1`) and
`x̄_k⁽ⁱ⁾ = 0` for `i > k`. -/
noncomputable def worstPoint (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if (i : ℕ) < k then 1 - ((i : ℝ) + 1) / (k + 1) else 0

/-- The coordinates of `x̄_k`, counted from `0`. -/
theorem worstPoint_apply (k : ℕ) (i : Fin n) :
    worstPoint k i = if (i : ℕ) < k then 1 - ((i : ℝ) + 1) / (k + 1) else 0 := rfl

/-- Nesterov's coordinates of `x̄_k`: `x̄_k⁽ʲ⁾ = 1 - j / (k + 1)` for `1 ≤ j ≤ k`, for `k ≤ n`. -/
theorem coord_worstPoint {k : ℕ} (hk : k ≤ n) (j : ℕ) :
    coord k j (worstPoint (n := n) k) = if 1 ≤ j ∧ j ≤ k then 1 - (j : ℝ) / (k + 1) else 0 := by
  rw [coord_apply]
  by_cases h : 1 ≤ j ∧ j ≤ k
  · rw [dite_eq_left (by omega), ite_eq_left h, worstPoint_apply,
      ite_eq_left (by simp only; omega)]
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp
  · rw [dite_eq_right (by omega), ite_eq_right h]

/-- All entries of `D x̄_k - e₀` are `-1 / (k + 1)`. -/
theorem diff_worstPoint_sub_apply {k : ℕ} (hk : k ≤ n) (j : Fin (k + 1)) :
    (diff k (worstPoint (n := n) k) - EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin (k + 1))) j = -1 / ((k : ℝ) + 1) := by
  simp only [PiLp.sub_apply, diff_apply, coord_worstPoint hk, PiLp.single_apply, Fin.ext_iff,
    Fin.val_zero]
  have hj := j.isLt
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
  · rw [h0, ite_eq_right (by omega : ¬(1 ≤ 0 ∧ 0 ≤ k)), ite_eq_left rfl]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · rw [ite_eq_right (by omega)]
      simp [hk0]
    · rw [ite_eq_left (by omega)]
      push_cast
      field_simp
      ring
  · rw [ite_eq_right (by omega : ¬(j : ℕ) = 0),
      ite_eq_left (by omega : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ k)]
    by_cases hjk : (j : ℕ) + 1 ≤ k
    · rw [ite_eq_left (by omega)]
      push_cast
      field_simp
      ring
    · rw [ite_eq_right (by omega)]
      have : (j : ℕ) = k := by omega
      rw [this]
      field_simp
      ring

/-- `‖D x̄_k - e₀‖² = 1 / (k + 1)`, for `k ≤ n`. -/
theorem norm_diff_worstPoint_sub_sq {k : ℕ} (hk : k ≤ n) :
    ‖diff k (worstPoint (n := n) k) - EuclideanSpace.single 0 1‖ ^ 2 = 1 / ((k : ℝ) + 1) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [diff_worstPoint_sub_apply hk, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- `D x̄_k - e₀` is orthogonal to the range of `D`, for `k ≤ n`: its entries are equal and
the entries of `D w` sum to `0`. -/
theorem inner_diff_worstPoint_sub {k : ℕ} (hk : k ≤ n) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪diff k (worstPoint (n := n) k) - EuclideanSpace.single 0 1, diff k w⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp only [diff_worstPoint_sub_apply hk, RCLike.inner_apply, conj_trivial]
  rw [← sum_mul, sum_diff_apply, zero_mul]

/-- **The minimal value** (2.1.17) of [Nesterov, Section 2.1.2][Nesterov]:
`f_k x̄_k = L / 8 (-1 + 1 / (k + 1))` for `k ≤ n`. -/
theorem worstFunction_worstPoint (L : ℝ) {k : ℕ} (hk : k ≤ n) :
    worstFunction L k (worstPoint (n := n) k) = L / 8 * (-1 + 1 / ((k : ℝ) + 1)) := by
  rw [worstFunction_eq_norm_sq, norm_diff_worstPoint_sub_sq hk]
  ring

/-- The gradient of `f_k` vanishes at `x̄_k`, for `k ≤ n`: `A_k x̄_k = e₁`. -/
theorem worstGradient_worstPoint (L : ℝ) {k : ℕ} (hk : k ≤ n) :
    worstGradient L k (worstPoint (n := n) k) = 0 := by
  set g := worstGradient L k (worstPoint (n := n) k)
  have : ⟪g, g⟫_ℝ = 0 := by
    simp only [g, worstGradient, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      inner_diff_worstPoint_sub hk, mul_zero]
  exact inner_self_eq_zero.1 this

/-- `x̄_k` minimizes `f_k`, for `L ≥ 0` and `k ≤ n` ([Nesterov, Section 2.1.2][Nesterov]). -/
theorem isMinOn_worstFunction {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : k ≤ n) :
    IsMinOn (worstFunction L k) Set.univ (worstPoint (n := n) k) := fun x _ ↦ by
  have := le_worstFunction hL k x
  rw [Set.mem_ofPred_eq, worstFunction_worstPoint L hk]
  linarith

/-- `x̄_k ≠ 0` for `1 ≤ k ≤ n`: its first coordinate is `1 - 1 / (k + 1)`. -/
theorem worstPoint_ne_zero {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) : worstPoint (n := n) k ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h
  simp only [worstPoint_apply, PiLp.zero_apply, ite_eq_left hk] at h0
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp at h0
  norm_num at h0
  omega

private theorem sum_range_sub_mul_sq (a b : ℝ) (m : ℕ) :
    ∑ i ∈ range m, (a - b * i) ^ 2 =
      m * a ^ 2 - a * b * m * (m - 1) + b ^ 2 * (m * (m - 1) * (2 * m - 1) / 6) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem sum_range_ite (f : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p] (s : Finset ℕ)
    (m : ℕ) (hs : (range m).filter p = s) :
    ∑ i ∈ range m, (if p i then f i else 0) = ∑ i ∈ s, f i := by
  rw [← sum_filter, hs]

/-- `‖x̄_k‖² = k (2 k + 1) / (6 (k + 1))` for `k ≤ n`, the value computed in (2.1.19) of
[Nesterov, Section 2.1.2][Nesterov] before it is bounded with (2.1.18). -/
theorem norm_worstPoint_sq {k : ℕ} (hk : k ≤ n) :
    ‖worstPoint (n := n) k‖ ^ 2 = k * (2 * k + 1) / (6 * (k + 1)) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [worstPoint_apply, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ if i < k then (1 - ((i : ℝ) + 1) / (k + 1)) ^ 2 else 0),
    sum_range_ite _ _ (range k) n (by ext i; simp only [mem_filter, mem_range]; omega)]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have e : ∀ i ∈ range k, (1 - ((i : ℝ) + 1) / (k + 1)) ^ 2 =
      (k / (k + 1) - 1 / (k + 1) * i) ^ 2 := fun i _ ↦ by
    field_simp
    ring
  rw [sum_congr rfl e, sum_range_sub_mul_sq]
  field_simp
  ring

/-- (2.1.19) of [Nesterov, Section 2.1.2][Nesterov]: `‖x̄_k‖² ≤ (k + 1) / 3` for `k ≤ n`. -/
theorem norm_worstPoint_sq_le {k : ℕ} (hk : k ≤ n) :
    ‖worstPoint (n := n) k‖ ^ 2 ≤ ((k : ℝ) + 1) / 3 := by
  rw [norm_worstPoint_sq hk, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- A point of `ℝ^{k,n}` is far from `x̄_{2k+1}`: it misses the coordinates `k + 1, …, 2 k + 1`
of `x̄_{2k+1}`, whose squares sum to `(2 k² + 7 k + 6) / (24 (k + 1))` (the proof of
[Nesterov, Theorem 2.1.7][Nesterov]). -/
theorem le_norm_sub_worstPoint_sq {k : ℕ} (hkn : 2 * k + 1 ≤ n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ coordSubspace k) :
    (2 * k ^ 2 + 7 * k + 6) / (24 * ((k : ℝ) + 1)) ≤ ‖y - worstPoint (2 * k + 1)‖ ^ 2 := by
  set a : ℕ → ℝ := fun i ↦ 1 - ((i : ℝ) + 1) / ((2 * k + 1 : ℕ) + 1)
  have h1 : ∑ i : Fin n, (if k ≤ (i : ℕ) ∧ (i : ℕ) < 2 * k + 1 then a i ^ 2 else 0) ≤
      ‖y - worstPoint (2 * k + 1)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine sum_le_sum fun i _ ↦ ?_
    split_ifs with h
    · rw [PiLp.sub_apply, hy i h.1, worstPoint_apply, ite_eq_left h.2, zero_sub, neg_sq]
    · exact sq_nonneg _
  refine le_trans (le_of_eq ?_) h1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if k ≤ i ∧ i < 2 * k + 1 then a i ^ 2 else 0),
    sum_range_ite _ _ (Ico k (2 * k + 1)) n
      (by ext i; simp only [mem_filter, mem_range, mem_Ico]; omega),
    sum_Ico_eq_sum_range, show 2 * k + 1 - k = k + 1 by omega]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have e : ∀ i ∈ range (k + 1), a (k + i) ^ 2 = (1 / 2 - 1 / (2 * (k + 1)) * i) ^ 2 :=
    fun i _ ↦ by
      simp only [a]
      push_cast
      field_simp
      ring
  rw [sum_congr rfl e, sum_range_sub_mul_sq]
  push_cast
  field_simp
  ring

/-! ### The lower bound -/

/-- **The lower bound at the origin** (the proof of [Nesterov, Theorem 2.1.7][Nesterov] for
`x0 = 0`): for `L ≥ 0`, `2 k + 1 ≤ n` and `y ∈ ℝ^{k,n}`,
`f y - f* ≥ 3 L ‖x̄‖² / (32 (k + 1)²)` and `‖y - x̄‖² ≥ ‖x̄‖² / 8` for `f = f_{2k+1}` and its
minimizer `x̄ = x̄_{2k+1}`. -/
theorem bounds_of_mem_coordSubspace {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hkn : 2 * k + 1 ≤ n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ coordSubspace k) :
    3 * L * ‖worstPoint (n := n) (2 * k + 1)‖ ^ 2 / (32 * ((k : ℝ) + 1) ^ 2) ≤
        worstFunction L (2 * k + 1) y -
          worstFunction L (2 * k + 1) (worstPoint (n := n) (2 * k + 1)) ∧
      ‖worstPoint (n := n) (2 * k + 1)‖ ^ 2 / 8 ≤ ‖y - worstPoint (2 * k + 1)‖ ^ 2 := by
  have h1 := le_worstFunction hL k y
  rw [← worstFunction_eq_of_mem L (by omega : k ≤ 2 * k + 1) hy] at h1
  have h4 := le_norm_sub_worstPoint_sq hkn hy
  rw [worstFunction_worstPoint L hkn, norm_worstPoint_sq hkn]
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · calc 3 * L * (((2 * k + 1 : ℕ) : ℝ) * (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) /
          (6 * (((2 * k + 1 : ℕ) : ℝ) + 1))) / (32 * ((k : ℝ) + 1) ^ 2)
        = L / (16 * (k + 1)) - L * (6 * k + 5) / (128 * (k + 1) ^ 3) := by
          push_cast
          field_simp
          ring
      _ ≤ L / (16 * (k + 1)) := by
          have : 0 ≤ L * (6 * k + 5) / (128 * ((k : ℝ) + 1) ^ 3) := by positivity
          linarith
      _ = L / 8 * (-1 + 1 / ((k : ℝ) + 1)) -
          L / 8 * (-1 + 1 / (((2 * k + 1 : ℕ) : ℝ) + 1)) := by
          push_cast
          field_simp
          ring
      _ ≤ _ := by linarith
  · calc ((2 * k + 1 : ℕ) : ℝ) * (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) /
          (6 * (((2 * k + 1 : ℕ) : ℝ) + 1)) / 8
        = (2 * k ^ 2 + 7 * k + 6) / (24 * ((k : ℝ) + 1)) - (18 * k + 21) / (96 * (k + 1)) := by
          push_cast
          field_simp
          ring
      _ ≤ (2 * k ^ 2 + 7 * k + 6) / (24 * ((k : ℝ) + 1)) := by
          have : 0 ≤ (18 * k + 21) / (96 * ((k : ℝ) + 1)) := by positivity
          linarith
      _ ≤ _ := h4

/-- **The lower complexity bound for smooth convex optimization**
[Nesterov, Theorem 2.1.7][Nesterov], for every point of the affine span of the gradients. For
`L ≥ 0`, `2 k + 1 ≤ n` (Nesterov: `1 ≤ k ≤ (n - 1) / 2`; `k = 0` is allowed here) and every
`x0 : ℝⁿ` there are an infinitely differentiable convex `f` with an `L`-Lipschitz gradient `f'`
and a minimizer `xs ≠ x0` of `f` such that: for every sequence of test points `x` with
`x 0 = x0` that satisfies Assumption 2.1.4 for `j < k`,
`x j ∈ x 0 + span {f' (x 0), …, f' (x (j - 1))}`, every point
`y ∈ x 0 + span {f' (x 0), …, f' (x (k - 1))}` has
`f y - f xs ≥ 3 L ‖x0 - xs‖² / (32 (k + 1)²)` and `‖y - xs‖² ≥ ‖x0 - xs‖² / 8`. The function is
`f x = f_{2k+1} (x - x0)`. Nesterov's statement is the case `y = x k`
(`ConvexAnalysis.LowerBound.exists_lowerBound`). -/
theorem exists_lowerBound_of_mem_span {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hkn : 2 * k + 1 ≤ n)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xs : EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ f ∧ ConvexOn ℝ Set.univ f ∧ (∀ x, HasGradientAt f (f' x) x) ∧
      (∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) ∧ IsMinOn f Set.univ xs ∧ xs ≠ x0 ∧
      ∀ x : ℕ → EuclideanSpace ℝ (Fin n), x 0 = x0 →
        (∀ j < k, x j - x 0 ∈ Submodule.span ℝ (Set.range fun i : Fin j ↦ f' (x i))) →
        ∀ y, y - x 0 ∈ Submodule.span ℝ (Set.range fun i : Fin k ↦ f' (x i)) →
          3 * L * ‖x0 - xs‖ ^ 2 / (32 * ((k : ℝ) + 1) ^ 2) ≤ f y - f xs ∧
            ‖x0 - xs‖ ^ 2 / 8 ≤ ‖y - xs‖ ^ 2 := by
  refine ⟨fun x ↦ worstFunction L (2 * k + 1) (x - x0),
    fun x ↦ worstGradient L (2 * k + 1) (x - x0), x0 + worstPoint (2 * k + 1), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact (contDiff_worstFunction L (2 * k + 1)).comp (contDiff_id.sub contDiff_const)
  · simpa [Function.comp_def, neg_add_eq_sub] using
      (convexOn_worstFunction (n := n) hL (2 * k + 1)).translate_right (-x0)
  · intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    have := (hasGradientAt_worstFunction L (2 * k + 1) (x - x0)).hasFDerivAt.comp x
      (hasFDerivAt_sub_const (𝕜 := ℝ) x0)
    simpa [Function.comp_def] using this
  · intro x y
    simpa [sub_sub_sub_cancel_right] using
      norm_worstGradient_sub_le hL (2 * k + 1) (x - x0) (y - x0)
  · intro z _
    rw [Set.mem_ofPred_eq]
    simp only [add_sub_cancel_left]
    exact isMinOn_worstFunction hL hkn (Set.mem_univ (z - x0))
  · intro h
    exact worstPoint_ne_zero (n := n) (by omega) hkn (by simpa using congrArg (· - x0) h)
  · intro x hx0 hx y hy
    subst hx0
    have hz : ∀ j < k, x j - x 0 ∈ Submodule.span ℝ
        (Set.range fun i : Fin j ↦ worstGradient L (2 * k + 1) (x i - x 0)) := hx
    have hyk : y - x 0 ∈ coordSubspace k :=
      span_le_coordSubspace L (2 * k + 1) (x := fun j ↦ x j - x 0) hz hy
    obtain ⟨h1, h2⟩ := bounds_of_mem_coordSubspace hL hkn hyk
    have e1 : x 0 - (x 0 + worstPoint (n := n) (2 * k + 1)) = -worstPoint (2 * k + 1) := by
      abel
    have e2 : y - (x 0 + worstPoint (n := n) (2 * k + 1)) = y - x 0 - worstPoint (2 * k + 1) := by
      abel
    simp only [e1, e2, norm_neg, add_sub_cancel_left]
    exact ⟨h1, h2⟩

/-- **The lower complexity bound for smooth convex optimization** in the form of
[Nesterov, Theorem 2.1.7][Nesterov]: for `L ≥ 0`, `2 k + 1 ≤ n` and every `x0` there is an
infinitely differentiable convex `f` with an `L`-Lipschitz gradient `f'` and a minimizer
`xs ≠ x0` such that every sequence `x` with `x 0 = x0` and Assumption 2.1.4,
`x j ∈ x 0 + span {f' (x 0), …, f' (x (j - 1))}` for `j ≤ k`, has
`f (x k) - f xs ≥ 3 L ‖x0 - xs‖² / (32 (k + 1)²)` and `‖x k - xs‖² ≥ ‖x0 - xs‖² / 8`. -/
theorem exists_lowerBound {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hkn : 2 * k + 1 ≤ n)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xs : EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ f ∧ ConvexOn ℝ Set.univ f ∧ (∀ x, HasGradientAt f (f' x) x) ∧
      (∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) ∧ IsMinOn f Set.univ xs ∧ xs ≠ x0 ∧
      ∀ x : ℕ → EuclideanSpace ℝ (Fin n), x 0 = x0 →
        (∀ j ≤ k, x j - x 0 ∈ Submodule.span ℝ (Set.range fun i : Fin j ↦ f' (x i))) →
          3 * L * ‖x0 - xs‖ ^ 2 / (32 * ((k : ℝ) + 1) ^ 2) ≤ f (x k) - f xs ∧
            ‖x0 - xs‖ ^ 2 / 8 ≤ ‖x k - xs‖ ^ 2 := by
  obtain ⟨f, f', xs, hc, hf, hf', hLf, hmin, hne, hlow⟩ := exists_lowerBound_of_mem_span hL hkn x0
  exact ⟨f, f', xs, hc, hf, hf', hLf, hmin, hne, fun x hx0 hx ↦
    hlow x hx0 (fun j hj ↦ hx j hj.le) (x k) (hx k le_rfl)⟩

end LowerBound

/-! ### FISTA is optimal up to a constant -/

/-- **Accelerated gradient methods satisfy Assumption 2.1.4** of
[Nesterov, Section 2.1.2][Nesterov]: for `y 0 = x 0`, `x (k + 1) = y k - c f' (y k)` and
`y (k + 1) = x (k + 1) + β k (x (k + 1) - x k)` with any step `c` and momentum `β k`, both `x k`
and `y k` lie in `x 0 + span {f' (y 0), …, f' (y (k - 1))}`. This covers FISTA with `g = 0` and
gradient descent (`β = 0`). -/
theorem sub_mem_span_of_accelerated {H : Type*} [AddCommGroup H] [Module ℝ H] {f' : H → H}
    {c : ℝ} {β : ℕ → ℝ} {x y : ℕ → H} (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = y k - c • f' (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + β k • (x (k + 1) - x k)) (k : ℕ) :
    x k - x 0 ∈ Submodule.span ℝ (Set.range fun i : Fin k ↦ f' (y i)) ∧
      y k - x 0 ∈ Submodule.span ℝ (Set.range fun i : Fin k ↦ f' (y i)) := by
  induction k with
  | zero => simp [hy0]
  | succ k ih =>
    set S := Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ f' (y i))
    have hmono : Submodule.span ℝ (Set.range fun i : Fin k ↦ f' (y i)) ≤ S :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
    have hg : f' (y k) ∈ S := Submodule.subset_span ⟨Fin.last k, rfl⟩
    have hxk := hmono ih.1
    have hx1 : x (k + 1) - x 0 ∈ S := by
      rw [hx k, sub_right_comm]
      exact S.sub_mem (hmono ih.2) (S.smul_mem c hg)
    refine ⟨hx1, ?_⟩
    have hd : x (k + 1) - x k ∈ S := by simpa using S.sub_mem hx1 hxk
    rw [hy k, add_sub_right_comm]
    exact S.add_mem hx1 (S.smul_mem _ hd)

/-- The proximal gradient step with `g = 0` is the gradient step `z - f' z / L`. -/
private theorem proxGradStep_zero_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f' : H → H) (L : ℝ) (z : H) :
    proxGradStep f' 0 L z = z - L⁻¹ • f' z := by
  have h0 : (fun w ↦ ((L⁻¹ : ℝ) : EReal) * (0 : H → EReal) w) = 0 := by
    funext w
    simp
  rw [proxGradStep, h0]
  refine HasSubgradientAt.prox_eq ?_
  rw [sub_self, ← mem_subdifferential, subdifferential_zero]
  exact Set.mem_singleton _

namespace LowerBound

variable {n : ℕ}

/-- **FISTA is optimal up to the factor `64 / 3`** (the optimality of fast gradient methods,
[Nesterov, Section 2.2.1][Nesterov]). For `L > 0`, `2 N + 3 ≤ n` and every `x0 : ℝⁿ` there are
an infinitely differentiable convex `f` with an `L`-Lipschitz gradient `f'` and a minimizer
`xs ≠ x0` on which FISTA with `g = 0` and the Beck–Teboulle momentum
([Beck–Teboulle][BeckTeboulle2009], the accelerated gradient method
`x (k + 1) = y k - f' (y k) / L`,
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) (x (k + 1) - x k)`, `y 0 = x 0 = x0`) has
`3 L ‖x0 - xs‖² / (32 (N + 2)²) ≤ f (x (N + 1)) - f xs ≤ 2 L ‖x0 - xs‖² / (N + 2)²`. The upper
bound is `ConvexAnalysis.fista_rate_beckTeboulle` ([Beck, Theorem 10.34][Beck]), which holds for
every such `f`; the lower bound is `ConvexAnalysis.LowerBound.exists_lowerBound_of_mem_span` with
`k = N + 1` and holds for every method whose output after `N + 1` gradients lies in the span of
these gradients (`ConvexAnalysis.sub_mem_span_of_accelerated`). So no such method has a better
worst-case rate than FISTA by more than the factor `2 / (3 / 32) = 64 / 3`, as long as
`2 N + 3 ≤ n`. -/
theorem exists_fista_lowerBound_upperBound {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 2 * N + 3 ≤ n)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xs : EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ f ∧ ConvexOn ℝ Set.univ f ∧ (∀ x, HasGradientAt f (f' x) x) ∧
      (∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) ∧ IsMinOn f Set.univ xs ∧ xs ≠ x0 ∧
      ∀ (x y : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ), x 0 = x0 → y 0 = x 0 → t 0 = 1 →
        (∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) →
        (∀ k, x (k + 1) = y k - L⁻¹ • f' (y k)) →
        (∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) →
        3 * L * ‖x0 - xs‖ ^ 2 / (32 * ((N : ℝ) + 2) ^ 2) ≤ f (x (N + 1)) - f xs ∧
          f (x (N + 1)) - f xs ≤ 2 * L * ‖x0 - xs‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  obtain ⟨f, f', xs, hc, hf, hf', hLf, hmin, hne, hlow⟩ :=
    exists_lowerBound_of_mem_span hL.le (k := N + 1) (by omega) x0
  refine ⟨f, f', xs, hc, hf, hf', hLf, hmin, hne, fun x y t hx0 hy0 ht0 ht hx hy ↦ ⟨?_, ?_⟩⟩
  · have hs := sub_mem_span_of_accelerated hy0 hx hy
    have h := (hlow y (hy0.trans hx0) (fun j _ ↦ by rw [hy0]; exact (hs j).2) (x (N + 1))
      (by rw [hy0]; exact (hs (N + 1)).1)).1
    have e : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by
      push_cast
      ring
    rwa [e] at h
  · obtain ⟨r, hr, h⟩ := fista_rate_beckTeboulle hf hf' hL hLf convexFun_zero
      lowerSemicontinuous_const ⟨fun _ ↦ EReal.bot_lt_zero, 0, EReal.zero_lt_top⟩ ht0 ht hy0
      (fun k ↦ (hx k).trans (proxGradStep_zero_eq f' L (y k)).symm) hy (s := 0) (by simp)
      (fun z r hr ↦ by
        have : r = 0 := by simpa using hr.symm
        rw [this, add_zero, add_zero]
        exact hmin (Set.mem_univ z)) N
    have hr0 : r = 0 := by simpa using hr.symm
    rw [hr0, hx0] at h
    linarith

end LowerBound

end ConvexAnalysis
