/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.CuttingPlaneSchemes
public import ConvexAnalysis.Gradient
public import ConvexAnalysis.MaxRule
public import ConvexAnalysis.ProjectedSubgradient
public import ConvexAnalysis.SmoothLowerBound

/-!
# Lower complexity bounds for nonsmooth convex optimization

For a convex `f` that is `M`-Lipschitz near its minimizer `x*`, the subgradient method reaches an
error of order `M ‖x 0 - x*‖ / √k`. This file proves that no method whose test points lie in `x 0`
plus the span of the past subgradients does better by more than a constant factor, as long as `k` is
less than the dimension [Nesterov, Theorem 3.2.1][Nesterov], and the analogous bound of order
`M² / (μ k)` for `μ`-strongly convex functions [Nesterov, Theorem 3.2.5][Nesterov].

## Main definitions

* `ConvexAnalysis.NonsmoothLowerBound.worstFunction e γ μ`: the bad function
  `γ max_i ⟪e i, x⟫ + μ / 2 ‖x‖²` for a finite orthonormal family `e`.
* `ConvexAnalysis.NonsmoothLowerBound.oracleSubgradient e γ μ`: the subgradients that the resisting
  oracle returns.

## Main statements

* `ConvexAnalysis.NonsmoothLowerBound.exists_forall_le_sub_of_orthonormal`,
  `ConvexAnalysis.NonsmoothLowerBound.exists_forall_le_sub`:
  **[Nesterov, Theorem 3.2.1][Nesterov]**, `f (x i) - f x* ≥ M R / (2 (2 + √(k + 1)))` for all
  `i ≤ k`.
* `ConvexAnalysis.NonsmoothLowerBound.exists_forall_le_sub_of_strongConvexOn`:
  **[Nesterov, Theorem 3.2.5][Nesterov]**, `f (x i) - f x* ≥ M² / (2 μ (2 + √(k + 1))²)` for all
  `i ≤ k`.
* `ConvexAnalysis.NonsmoothLowerBound.subdifferential_worstFunction`: the subdifferential of the bad
  function; `ConvexAnalysis.NonsmoothLowerBound.isMinOn_worstPoint`: its minimizer.
* `ConvexAnalysis.exists_sub_le_of_normalized`: **[Nesterov, Theorem 3.2.2][Nesterov]**, the rate of
  the projected subgradient method with normalized steps.
* `ConvexAnalysis.NonsmoothLowerBound.exists_forall_le_sub_and_exists_sub_le`: **the order is
  attained**: on the bad function, the best of the points `x 0, …, x k` of the subgradient method
  with steps of length `R / √(k + 1)` is within `M R / √(k + 1)`, at most `6` times the lower bound.

## Implementation notes

* The space is any real inner product space with an orthonormal family of `k + 1` vectors: `ℝⁿ` with
  `k + 1 ≤ n`, as in the book, or an infinite-dimensional space for every `k`.
* The function depends on `k`, but not on the method; the selection `g` of the subgradients is one
  function for all methods. The bound holds for all test points up to `x k`, not only for the last
  one, so also for the best of them.
* The lower bound is for the model in which the test points lie in the span of the past
  subgradients, as in the book. Methods that leave this span are not covered.
* The strongly convex case is the first theorem for the radius `R = M / (μ (2 + √(k + 1)))`, since
  the bad function is strongly convex. The projected subgradient method attains the order `1 / k`
  for the best value (`ConvexAnalysis.projectedSubgradient_best_le_of_strongConvexOn`), for
  subgradients that are bounded along the iterates. This hypothesis differs from the Lipschitz
  condition here, so the two bounds are not compared in a theorem.
* `ConvexAnalysis.projectedSubgradient_best_le_of_mul_norm_eq` is the rate of the projected
  subgradient method for subgradients that are bounded along the iterates. In
  `ConvexAnalysis.exists_sub_le_of_normalized`, `f` is Lipschitz only on a ball `B(c, R)`, which the
  iterates may leave; the proof through Nesterov's `v_f` (`ConvexAnalysis.cutDistance`) covers this
  case.
* In the lower bounds `f` is `M`-Lipschitz on `B(x0, 2 R)`. This ball contains `B(x*, R)`, the ball
  of the book, and `Q = B(x0, R)`, so the bounds also hold for methods on this bounded set, as long
  as their test points stay in the span.
* The smooth counterparts are in `ConvexAnalysis.SmoothLowerBound` and
  `ConvexAnalysis.StronglyConvexLowerBound`. Mathlib has no lower complexity bounds for optimization
  methods (December 2026, including open pull requests). ReasBook (branch `v4.30.0`) proves
  [Nesterov, Theorems 3.2.1 and 3.2.5][Nesterov] on `ℝⁿ` for oracles whose answers reveal at most
  one new coordinate per step. Nothing is adapted.

## References

* [Y. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Sections
  3.2.1–3.2.3 and 3.2.6.

## Tags

lower complexity bound, resisting oracle, nonsmooth optimization, subgradient method, strongly
convex
-/

@[expose] public section

open Set Metric Finset
open scoped InnerProductSpace NNReal

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace NonsmoothLowerBound

variable {m : ℕ} (e : Fin (m + 1) → H) (γ μ : ℝ)

/-- Nesterov's **bad function** for nonsmooth optimization [Nesterov, (3.2.3)][Nesterov],
`f x = γ max_i ⟪e i, x⟫ + μ / 2 ‖x‖²`, with an orthonormal family `e 0, …, e m` in a real inner
product space in place of the first `m + 1` coordinates of `ℝⁿ`. -/
noncomputable def worstFunction (x : H) : ℝ := γ * (⨆ i, ⟪e i, x⟫_ℝ) + μ / 2 * ‖x‖ ^ 2

variable {e γ μ}

/-- Each `⟪e i, x⟫` is at most the maximum. -/
theorem inner_le_iSup (e : Fin (m + 1) → H) (x : H) (i : Fin (m + 1)) :
    ⟪e i, x⟫_ℝ ≤ ⨆ i, ⟪e i, x⟫_ℝ :=
  le_ciSup (f := fun i ↦ ⟪e i, x⟫_ℝ) (Set.finite_range _).bddAbove i

/-- The set of the indices with maximal `⟪e i, x⟫` is nonempty. -/
theorem exists_forall_inner_le (e : Fin (m + 1) → H) (x : H) :
    ∃ i, ∀ j, ⟪e j, x⟫_ℝ ≤ ⟪e i, x⟫_ℝ :=
  Finite.exists_max fun i ↦ ⟪e i, x⟫_ℝ

variable (e γ μ)

open scoped Classical in
/-- The index chosen by the **resisting oracle** [Nesterov, (3.2.6)][Nesterov]: the first `i` with
maximal `⟪e i, x⟫`. -/
noncomputable def oracleIndex (x : H) : Fin (m + 1) :=
  ({i | ∀ j, ⟪e j, x⟫_ℝ ≤ ⟪e i, x⟫_ℝ} : Finset (Fin (m + 1))).min'
    (by obtain ⟨i, hi⟩ := exists_forall_inner_le e x; exact ⟨i, by simpa using hi⟩)

/-- The subgradient `γ e_{i*} + μ x` returned by the resisting oracle
[Nesterov, (3.2.6)][Nesterov], with the first maximal index `i*`. -/
noncomputable def oracleSubgradient (x : H) : H := γ • e (oracleIndex e x) + μ • x

variable {e γ μ}

/-- The oracle's index is maximal. -/
theorem inner_le_inner_oracleIndex (x : H) (j : Fin (m + 1)) :
    ⟪e j, x⟫_ℝ ≤ ⟪e (oracleIndex e x), x⟫_ℝ := by
  classical
  have h := Finset.min'_mem ({i | ∀ j, ⟪e j, x⟫_ℝ ≤ ⟪e i, x⟫_ℝ} : Finset (Fin (m + 1)))
    (by obtain ⟨i, hi⟩ := exists_forall_inner_le e x; exact ⟨i, by simpa using hi⟩)
  have h2 := (Finset.mem_filter.1 h).2 j
  unfold oracleIndex
  convert h2

/-- The oracle's index is the first maximal one. -/
theorem oracleIndex_le {x : H} {i : Fin (m + 1)} (hi : ∀ j, ⟪e j, x⟫_ℝ ≤ ⟪e i, x⟫_ℝ) :
    oracleIndex e x ≤ i := by
  classical
  exact Finset.min'_le _ _ (by simpa using hi)

/-- The maximum is attained at the oracle's index. -/
theorem iSup_inner_eq (x : H) : ⨆ i, ⟪e i, x⟫_ℝ = ⟪e (oracleIndex e x), x⟫_ℝ :=
  le_antisymm (ciSup_le (inner_le_inner_oracleIndex x)) (inner_le_iSup e x _)

/-- **The oracle returns a subgradient** of the bad function. -/
theorem hasSubgradientAt_oracleSubgradient (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (x : H) :
    HasSubgradientAt (fun z ↦ (worstFunction e γ μ z : EReal)) (oracleSubgradient e γ μ x) x := by
  rw [hasSubgradientAt_coe_iff]
  intro y
  have h1 := mul_le_mul_of_nonneg_left (inner_le_iSup e y (oracleIndex e x)) hγ
  have h2 := mul_nonneg hμ (sq_nonneg ‖y - x‖)
  rw [norm_sub_sq_real] at h2
  rw [worstFunction, worstFunction, iSup_inner_eq x, oracleSubgradient, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, inner_sub_left, inner_sub_left,
    real_inner_self_eq_norm_sq, real_inner_comm (e _) y, real_inner_comm (e _) x]
  linarith

/-- **The subdifferential of the bad function** [Nesterov, Section 3.2.1][Nesterov]: the convex hull
of the vectors `γ e i + μ x` with maximal `⟪e i, x⟫`. The oracle returns one of its vertices. -/
theorem subdifferential_worstFunction [CompleteSpace H] (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (x : H) :
    subdifferential (fun z ↦ (worstFunction e γ μ z : EReal)) x =
      convexHull ℝ ((fun i ↦ γ • e i + μ • x) '' {i | ∀ j, ⟪e j, x⟫_ℝ ≤ ⟪e i, x⟫_ℝ}) := by
  set g : Fin (m + 1) → H → ℝ := fun i z ↦ γ * ⟪e i, z⟫_ℝ + μ / 2 * ‖z‖ ^ 2 with hg
  have h1 : ∀ z, worstFunction e γ μ z = ⨆ i, g i z := fun z ↦ by
    refine le_antisymm ?_ (ciSup_le fun i ↦ ?_)
    · rw [worstFunction, iSup_inner_eq z]
      exact le_ciSup (f := fun i ↦ g i z) (Set.finite_range _).bddAbove (oracleIndex e z)
    · exact add_le_add_left (mul_le_mul_of_nonneg_left (inner_le_iSup e z i) hγ) _
  have hconv : ∀ i, ConvexOn ℝ univ (g i) := fun i ↦
    ((((innerSL ℝ (e i)).toLinearMap.convexOn convex_univ).smul hγ).congr fun z _ ↦ by
      simp).add
        ((convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).smul (by positivity : 0 ≤ μ / 2))
  have hgrad : ∀ i, HasGradientAt (g i) (γ • e i + μ • x) x := fun i ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := (((innerSL ℝ (e i)).hasFDerivAt (x := x)).const_mul γ).add
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (μ / 2))
    refine HasFDerivAt.congr_fderiv h ?_
    ext z
    simp
    ring
  rcases hγ.eq_or_lt with rfl | hγ0
  · have h2 : worstFunction e 0 μ = g 0 := by ext z; simp [worstFunction, hg]
    rw [h2, subdifferential_coe_eq_singleton_of_hasGradientAt (hconv 0) (hgrad 0)]
    simp only [zero_smul, zero_add]
    rw [Set.Nonempty.image_const (Set.nonempty_def.2 (exists_forall_inner_le e x)),
      convexHull_singleton]
  simp_rw [h1]
  rw [subdifferential_coe_iSup_eq_convexHull hconv (fun i ↦ by fun_prop) x]
  congr 1
  ext u
  simp only [mem_iUnion, exists_prop, Set.mem_image, mem_ofPred_eq]
  refine exists_congr fun i ↦ ?_
  rw [subdifferential_coe_eq_singleton_of_hasGradientAt (hconv i) (hgrad i), mem_singleton_iff,
    eq_comm (a := u)]
  refine and_congr_left fun _ ↦ ⟨fun h j ↦ ?_, fun h ↦ le_antisymm
    (le_ciSup (f := fun i ↦ g i x) (Set.finite_range _).bddAbove i) (ciSup_le fun j ↦ ?_)⟩
  · have h2 := le_ciSup (f := fun i ↦ g i x) (Set.finite_range _).bddAbove j
    rw [← h] at h2
    exact le_of_mul_le_mul_left (by simpa [hg] using h2) hγ0
  · exact add_le_add_left (mul_le_mul_of_nonneg_left (h j) hγ) _

/-- The bad function is `μ`-strongly convex. -/
theorem strongConvexOn_worstFunction (hγ : 0 ≤ γ) (μ : ℝ) :
    StrongConvexOn univ μ (worstFunction e γ μ) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [worstFunction, add_sub_cancel_right, smul_eq_mul]
  have h : ⨆ i, ⟪e i, a • x + b • y⟫_ℝ ≤ a * (⨆ i, ⟪e i, x⟫_ℝ) + b * ⨆ i, ⟪e i, y⟫_ℝ :=
    ciSup_le fun i ↦ by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact add_le_add (mul_le_mul_of_nonneg_left (inner_le_iSup e x i) ha)
        (mul_le_mul_of_nonneg_left (inner_le_iSup e y i) hb)
  linarith [mul_le_mul_of_nonneg_left h hγ]

/-- For unit vectors `e i`, the bad function is Lipschitz with the constant `γ + μ ρ` on every set
of points of norm at most `ρ` (compare [Nesterov, (3.2.4)][Nesterov]). -/
theorem worstFunction_sub_le (he : ∀ i, ‖e i‖ = 1) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) {ρ : ℝ} {x y : H}
    (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    worstFunction e γ μ x - worstFunction e γ μ y ≤ (γ + μ * ρ) * ‖x - y‖ := by
  have h1 : ⨆ i, ⟪e i, x⟫_ℝ ≤ (⨆ i, ⟪e i, y⟫_ℝ) + ‖x - y‖ := ciSup_le fun i ↦ by
    have h := real_inner_le_norm (e i) (x - y)
    rw [he i, one_mul, inner_sub_right] at h
    linarith [inner_le_iSup e y i]
  have h2 : ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ 2 * ρ * ‖x - y‖ := by
    have h3 := norm_sub_norm_le x y
    nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y)]
  have h4 := mul_le_mul_of_nonneg_left h1 hγ
  have h5 := mul_le_mul_of_nonneg_left h2 hμ
  simp only [worstFunction]
  linarith

variable (e γ μ) in
/-- The minimizer `x* = -(γ / (μ (m + 1))) ∑ e i` of the bad function. -/
noncomputable def worstPoint : H := -(γ / (μ * (m + 1))) • ∑ i, e i

/-- `‖∑ e i‖² = m + 1`. -/
theorem norm_sum_sq (he : Orthonormal ℝ e) : ‖∑ i, e i‖ ^ 2 = m + 1 := by
  have h := he.inner_sum (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) univ
  simpa using h

/-- `‖x*‖ = γ / (μ √(m + 1))` [Nesterov, (3.2.5)][Nesterov]. -/
theorem norm_worstPoint (he : Orthonormal ℝ e) (hγ : 0 ≤ γ) (hμ : 0 < μ) :
    ‖worstPoint e γ μ‖ = γ / (μ * √(m + 1)) := by
  have h : ‖∑ i, e i‖ = √(m + 1) := by
    rw [← norm_sum_sq he, Real.sqrt_sq (norm_nonneg _)]
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [worstPoint, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), h, div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (γ * μ) * Real.mul_self_sqrt hm.le

/-- The quadratic growth of the bad function from its minimizer,
`f* + μ / 2 ‖x - x*‖² ≤ f x` with `f* = -γ² / (2 μ (m + 1))`. -/
theorem add_norm_sub_sq_le_worstFunction (he : Orthonormal ℝ e) (hγ : 0 ≤ γ) (hμ : 0 < μ) (x : H) :
    -(γ ^ 2 / (2 * μ * (m + 1))) + μ / 2 * ‖x - worstPoint e γ μ‖ ^ 2 ≤ worstFunction e γ μ x := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h1 : ⟪∑ i, e i, x⟫_ℝ ≤ (m + 1) * ⨆ i, ⟪e i, x⟫_ℝ := by
    rw [sum_inner]
    simpa using Finset.sum_le_card_nsmul univ _ _ fun i _ ↦ inner_le_iSup e x i
  have h2 : ‖x - worstPoint e γ μ‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * (γ / (μ * (m + 1))) * ⟪∑ i, e i, x⟫_ℝ + γ ^ 2 / (μ ^ 2 * (m + 1)) := by
    rw [norm_sub_sq_real, norm_worstPoint he hγ hμ, worstPoint, real_inner_smul_right,
      real_inner_comm x, div_pow, mul_pow, Real.sq_sqrt hm.le]
    ring
  have h3 : μ / 2 * ‖x - worstPoint e γ μ‖ ^ 2 =
      μ / 2 * ‖x‖ ^ 2 + γ * (⟪∑ i, e i, x⟫_ℝ / (m + 1)) + γ ^ 2 / (2 * μ * (m + 1)) := by
    rw [h2]
    field_simp
  have h4 : ⟪∑ i, e i, x⟫_ℝ / (m + 1) ≤ ⨆ i, ⟪e i, x⟫_ℝ := (div_le_iff₀' hm).2 h1
  rw [h3, worstFunction]
  linarith [mul_le_mul_of_nonneg_left h4 hγ]

/-- `f* = -γ² / (2 μ (m + 1))` [Nesterov, (3.2.5)][Nesterov]. -/
theorem worstFunction_worstPoint (he : Orthonormal ℝ e) (hγ : 0 ≤ γ) (hμ : 0 < μ) :
    worstFunction e γ μ (worstPoint e γ μ) = -(γ ^ 2 / (2 * μ * (m + 1))) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  refine le_antisymm ?_
    (by simpa using add_norm_sub_sq_le_worstFunction he hγ hμ (worstPoint e γ μ))
  have h1 : ∀ i, ⟪e i, worstPoint e γ μ⟫_ℝ = -(γ / (μ * (m + 1))) := fun i ↦ by
    have h := he.inner_right_fintype (fun _ ↦ (1 : ℝ)) i
    simp only [one_smul] at h
    rw [worstPoint, real_inner_smul_right, h, mul_one]
  rw [worstFunction, norm_worstPoint he hγ hμ, div_pow, mul_pow, Real.sq_sqrt hm.le]
  simp only [h1, ciSup_const]
  apply le_of_eq
  field_simp
  ring

/-- `x*` minimizes the bad function; by `add_norm_sub_sq_le_worstFunction` it is the only
minimizer. -/
theorem isMinOn_worstPoint (he : Orthonormal ℝ e) (hγ : 0 ≤ γ) (hμ : 0 < μ) :
    IsMinOn (worstFunction e γ μ) Set.univ (worstPoint e γ μ) := fun x _ ↦ by
  rw [mem_ofPred_eq, worstFunction_worstPoint he hγ hμ]
  linarith [add_norm_sub_sq_le_worstFunction he hγ hμ x,
    mul_nonneg (half_pos hμ).le (sq_nonneg ‖x - worstPoint e γ μ‖)]

variable (e) in
/-- The subspace of the points orthogonal to `e j` for all `j ≥ p`, the counterpart of Nesterov's
`ℝ^{p,n}`. -/
def orthogonalFrom (p : ℕ) : Submodule ℝ H where
  carrier := {x | ∀ j : Fin (m + 1), p ≤ j → ⟪e j, x⟫_ℝ = 0}
  zero_mem' := by simp
  add_mem' hx hy j hj := by rw [inner_add_right, hx j hj, hy j hj, add_zero]
  smul_mem' c x hx j hj := by rw [real_inner_smul_right, hx j hj, mul_zero]

/-- Membership in `orthogonalFrom`. -/
theorem mem_orthogonalFrom {p : ℕ} {x : H} :
    x ∈ orthogonalFrom e p ↔ ∀ j : Fin (m + 1), p ≤ j → ⟪e j, x⟫_ℝ = 0 := Iff.rfl

/-- **The oracle reveals one direction per call**: at a point orthogonal to `e j` for `j ≥ p` it
returns a vector orthogonal to `e j` for `j ≥ p + 1`. -/
theorem oracleSubgradient_mem_orthogonalFrom (he : Orthonormal ℝ e) (p : ℕ) {x : H}
    (hx : x ∈ orthogonalFrom e p) : oracleSubgradient e γ μ x ∈ orthogonalFrom e (p + 1) := by
  intro j hj
  -- the first maximal index is at most `p`
  have hidx : (oracleIndex e x : ℕ) ≤ p := by
    by_contra! h
    have hp : p < m + 1 := h.trans (oracleIndex e x).isLt
    refine (Fin.le_def.1 (oracleIndex_le (i := ⟨p, hp⟩) fun i ↦ ?_)).not_gt h
    rw [hx ⟨p, hp⟩ le_rfl, ← hx (oracleIndex e x) h.le]
    exact inner_le_inner_oracleIndex x i
  have hne : j ≠ oracleIndex e x := fun h ↦ by rw [h] at hj; omega
  rw [oracleSubgradient, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    he.inner_eq_zero hne, hx j (by omega), mul_zero, mul_zero, add_zero]

/-- At a point orthogonal to some `e j`, the bad function is not below its value `0` at the
origin. -/
theorem worstFunction_nonneg (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) {x : H} {j : Fin (m + 1)}
    (hx : ⟪e j, x⟫_ℝ = 0) : 0 ≤ worstFunction e γ μ x := by
  have h := inner_le_iSup e x j
  rw [hx] at h
  unfold worstFunction
  positivity

/-- As long as the test points stay in the span of the oracle's answers, the first `m + 1` of them
do not improve on the starting value `f 0 = 0`. -/
theorem worstFunction_nonneg_of_mem_span (he : Orthonormal ℝ e) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    {x : ℕ → H} {k : ℕ} (hk : k ≤ m)
    (hx : ∀ i < k, x i ∈ Submodule.span ℝ
      (Set.range fun j : Fin i ↦ oracleSubgradient e γ μ (x j))) {y : H}
    (hy : y ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ oracleSubgradient e γ μ (x j))) :
    0 ≤ worstFunction e γ μ y :=
  worstFunction_nonneg hγ hμ (j := ⟨k, by omega⟩)
    (LowerBound.span_le_of_forall_mem
      (fun p _ hu ↦ oracleSubgradient_mem_orthogonalFrom he p hu) hx hy _ le_rfl)

/-! ### The lower bounds -/

/-- **The lower complexity bound for nonsmooth convex optimization**
[Nesterov, Theorem 3.2.1][Nesterov]. Let `e 0, …, e k` be an orthonormal family in a real inner
product space, `M, R > 0` and `x0` a starting point. There are a convex function `f`, a selection
`g` of its subgradients and a minimizer `x*` with `‖x0 - x*‖ = R` such that `f` is `M`-Lipschitz on
`B(x0, 2 R)` and for every sequence with `x i ∈ x0 + span {g (x 0), …, g (x (i - 1))}`, `i ≤ k`,
**all** of `x 0, …, x k` satisfy `f (x i) - f x* ≥ M R / (2 (2 + √(k + 1)))`. The function and the
selection are the same for all methods and depend on `k`. `f` is even strongly convex with the
modulus `M / (R (2 + √(k + 1)))`. The book has the Lipschitz condition on `B(x*, R)`; the ball here
contains it and `B(x0, R)`, so that the bound also applies to the minimization of `f` on
`Q = B(x0, R)`, which contains `x*`. -/
theorem exists_forall_le_sub_of_orthonormal {k : ℕ} {e : Fin (k + 1) → H} (he : Orthonormal ℝ e)
    {M : ℝ≥0} (hM : 0 < M) {R : ℝ} (hR : 0 < R) (x0 : H) :
    ∃ (f : H → ℝ) (g : H → H) (xs : H),
      (∀ x, HasSubgradientAt (fun z ↦ (f z : EReal)) (g x) x) ∧
      StrongConvexOn univ (M / (R * (2 + √(k + 1)))) f ∧
      LipschitzOnWith M f (closedBall x0 (2 * R)) ∧ IsMinOn f univ xs ∧ ‖x0 - xs‖ = R ∧
      ∀ x : ℕ → H, (∀ i ≤ k, x i - x0 ∈ Submodule.span ℝ (Set.range fun j : Fin i ↦ g (x j))) →
        ∀ i ≤ k, M * R / (2 * (2 + √(k + 1))) ≤ f (x i) - f xs := by
  have hM' : (0 : ℝ) < M := hM
  set s : ℝ := √(k + 1) with hs
  have hs2 : s ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := by positivity
  set γ : ℝ := s * M / (2 + s) with hγ
  set μ : ℝ := M / (R * (2 + s)) with hμ
  have hγ0 : 0 < γ := by positivity
  have hμ0 : 0 < μ := by positivity
  have hnorm : ‖worstPoint e γ μ‖ = R := by
    rw [norm_worstPoint he hγ0.le hμ0, ← hs, hγ, hμ]
    field_simp
  have hmin : worstFunction e γ μ (worstPoint e γ μ) = -(M * R / (2 * (2 + s))) := by
    rw [worstFunction_worstPoint he hγ0.le hμ0, ← hs2, hγ, hμ]
    field_simp
  refine ⟨fun x ↦ worstFunction e γ μ (x - x0), fun x ↦ oracleSubgradient e γ μ (x - x0),
    x0 + worstPoint e γ μ, fun x ↦ ?_, ?_, ?_, fun x _ ↦ ?_, by simp [hnorm], fun x hx i hi ↦ ?_⟩
  · rw [hasSubgradientAt_coe_iff]
    intro y
    have h := hasSubgradientAt_coe_iff.1
      (hasSubgradientAt_oracleSubgradient (e := e) hγ0.le hμ0.le (x - x0)) (y - x0)
    rwa [sub_sub_sub_cancel_right] at h
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := (strongConvexOn_worstFunction (e := e) hγ0.le μ).2 (mem_univ (x - x0))
      (mem_univ (y - x0)) ha hb hab
    have h2 : a • (x - x0) + b • (y - x0) = a • x + b • y - x0 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rwa [h2, sub_sub_sub_cancel_right] at h
  · refine LipschitzOnWith.of_le_add_mul M fun x hx y hy ↦ ?_
    have h := worstFunction_sub_le (e := e) he.1 hγ0.le hμ0.le (mem_closedBall_iff_norm.1 hx)
      (mem_closedBall_iff_norm.1 hy)
    have hc : γ + μ * (2 * R) = M := by
      rw [hγ, hμ]
      field_simp
      ring
    rw [hc, sub_sub_sub_cancel_right] at h
    rw [dist_eq_norm]
    linarith
  · simpa using isMinOn_worstPoint he hγ0.le hμ0 (mem_univ (x - x0))
  · have h := worstFunction_nonneg_of_mem_span (γ := γ) (μ := μ) he hγ0.le hμ0.le
      (x := fun j ↦ x j - x0) hi (fun j hj ↦ hx j (by omega)) (hx i hi)
    simp only [add_sub_cancel_left, hmin]
    linarith

/-- **[Nesterov, Theorem 3.2.1][Nesterov]** on `ℝⁿ` for `0 ≤ k ≤ n - 1`; see
`ConvexAnalysis.NonsmoothLowerBound.exists_forall_le_sub_of_orthonormal`. -/
theorem exists_forall_le_sub {n k : ℕ} (hk : k + 1 ≤ n) {M : ℝ≥0} (hM : 0 < M) {R : ℝ}
    (hR : 0 < R) (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xs : EuclideanSpace ℝ (Fin n)),
      (∀ x, HasSubgradientAt (fun z ↦ (f z : EReal)) (g x) x) ∧
      ConvexOn ℝ univ f ∧ LipschitzOnWith M f (closedBall x0 (2 * R)) ∧
      IsMinOn f univ xs ∧ ‖x0 - xs‖ = R ∧
      ∀ x : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ i ≤ k, x i - x0 ∈ Submodule.span ℝ (Set.range fun j : Fin i ↦ g (x j))) →
        ∀ i ≤ k, M * R / (2 * (2 + √(k + 1))) ≤ f (x i) - f xs := by
  obtain ⟨f, g, xs, h1, h2, h3⟩ := exists_forall_le_sub_of_orthonormal
    ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp (Fin.castLE hk)
      (Fin.castLE_injective hk)) hM hR x0
  exact ⟨f, g, xs, h1, strongConvexOn_zero.1 (h2.mono (by positivity)), h3⟩

/-- **The lower complexity bound for strongly convex nonsmooth functions**
[Nesterov, Theorem 3.2.5][Nesterov], for an orthonormal family `e 0, …, e k` in a real inner product
space: for `μ, M > 0` and `x0` there are a `μ`-strongly convex `f`, a selection `g` of its
subgradients and its minimizer `x*`, such that `f` is `M`-Lipschitz on `B(x0, 2 ‖x0 - x*‖)`, a ball
that contains `B(x*, ‖x0 - x*‖)`, and all of `x 0, …, x k` satisfy
`f (x i) - f x* ≥ M² / (2 μ (2 + √(k + 1))²)` if `x i ∈ x0 + span {g (x 0), …, g (x (i - 1))}` for
`i ≤ k`. This is `ConvexAnalysis.NonsmoothLowerBound.exists_forall_le_sub_of_orthonormal` for the
radius `R = M / (μ (2 + √(k + 1)))`, the value of `‖x0 - x*‖`. -/
theorem exists_forall_le_sub_of_strongConvexOn {k : ℕ} {e : Fin (k + 1) → H}
    (he : Orthonormal ℝ e) {M : ℝ≥0} (hM : 0 < M) {μ : ℝ} (hμ : 0 < μ) (x0 : H) :
    ∃ (f : H → ℝ) (g : H → H) (xs : H),
      (∀ x, HasSubgradientAt (fun z ↦ (f z : EReal)) (g x) x) ∧
      StrongConvexOn univ μ f ∧ LipschitzOnWith M f (closedBall x0 (2 * ‖x0 - xs‖)) ∧
      IsMinOn f univ xs ∧ ‖x0 - xs‖ = M / (μ * (2 + √(k + 1))) ∧
      ∀ x : ℕ → H, (∀ i ≤ k, x i - x0 ∈ Submodule.span ℝ (Set.range fun j : Fin i ↦ g (x j))) →
        ∀ i ≤ k, (M : ℝ) ^ 2 / (2 * μ * (2 + √(k + 1)) ^ 2) ≤ f (x i) - f xs := by
  have hM' : (0 : ℝ) < M := hM
  obtain ⟨f, g, xs, h1, h2, h3, h4, h5, h6⟩ := exists_forall_le_sub_of_orthonormal he hM
    (R := M / (μ * (2 + √(k + 1)))) (by positivity) x0
  refine ⟨f, g, xs, h1, ?_, h5 ▸ h3, h4, h5, fun x hx i hi ↦ (le_of_eq ?_).trans (h6 x hx i hi)⟩
  · convert h2 using 1
    field_simp
  · field_simp

end NonsmoothLowerBound

/-! ### The subgradient method attains the order of the lower bound -/

section SubgradientMethod

variable {f : H → ℝ} {x u : ℕ → H} {t h : ℕ → ℝ} {c : H} {Q : Set H}

/-- The projected subgradient method with normalized steps in terms of Nesterov's `v_f`, the core of
the proof of [Nesterov, Theorem 3.2.2][Nesterov]: let `Q` be convex, `c ∈ Q`, and let `x (i + 1)` be
the nearest point of `Q` to `x i - t i u i` with `t i ‖u i‖ = h i` whenever `u i ≠ 0`. If `h i ≥ 0`
and `∑_{i < N} h i > 0`, then `v_f(c; x i) ≤ (‖x 0 - c‖² + ∑ h i²) / (2 ∑ h i)` for some `i < N`.
The vectors `u i` are arbitrary. For `Q = H` the step is `x i - t i u i`
(`ConvexAnalysis.isProxAt_convexIndicator_univ`). -/
theorem exists_cutDistance_le_of_normalized (hQ : Convex ℝ Q)
    (hx : ∀ i, IsProxAt (convexIndicator Q) (x (i + 1)) (x i - t i • u i))
    (hh0 : ∀ i, 0 ≤ h i) (hh : ∀ i, u i ≠ 0 → t i * ‖u i‖ = h i) (hc : c ∈ Q) {N : ℕ}
    (hN : 0 < ∑ i ∈ range N, h i) :
    ∃ i < N, cutDistance (u i) (x i) c ≤
      (‖x 0 - c‖ ^ 2 + ∑ i ∈ range N, h i ^ 2) / (2 * ∑ i ∈ range N, h i) := by
  have hr : 0 ≤ (‖x 0 - c‖ ^ 2 + ∑ i ∈ range N, h i ^ 2) / (2 * ∑ i ∈ range N, h i) := by
    positivity
  by_contra! hne
  have hu : ∀ i < N, u i ≠ 0 := fun i hi h0 ↦ by
    have := hne i hi
    rw [h0, cutDistance_zero] at this
    linarith
  have h1 : ∀ i < N, ‖x (i + 1) - c‖ ^ 2 ≤
      ‖x i - c‖ ^ 2 - 2 * (h i * cutDistance (u i) (x i) c) + h i ^ 2 := fun i hi ↦ by
    have hn := norm_pos_iff.2 (hu i hi)
    have e : h i * cutDistance (u i) (x i) c = t i * ⟪u i, x i - c⟫_ℝ := by
      rw [← hh i (hu i hi), cutDistance]
      field_simp
    refine (le_add_of_nonneg_right (sq_nonneg _)).trans
      ((IsProxAt.norm_sub_sq_add_norm_sub_sq_le_of_convex hQ (hx i) hc).trans_eq ?_)
    rw [sub_right_comm, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      ← hh i (hu i hi), mul_pow, Real.norm_eq_abs, sq_abs, hh i (hu i hi), e, real_inner_comm]
  have h2 : ∀ K ≤ N, ‖x K - c‖ ^ 2 ≤ ‖x 0 - c‖ ^ 2 -
      2 * ∑ i ∈ range K, h i * cutDistance (u i) (x i) c + ∑ i ∈ range K, h i ^ 2 := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      intro hK
      rw [sum_range_succ, sum_range_succ]
      linarith [h1 K hK, ih (by omega)]
  set B := (‖x 0 - c‖ ^ 2 + ∑ i ∈ range N, h i ^ 2) / (2 * ∑ i ∈ range N, h i) with hB
  have h3 : ∑ i ∈ range N, h i * B < ∑ i ∈ range N, h i * cutDistance (u i) (x i) c := by
    obtain ⟨j, hj, hj0⟩ := exists_lt_of_sum_lt (s := range N) (f := fun _ ↦ (0 : ℝ)) (g := h)
      (by simpa using hN)
    exact sum_lt_sum
      (fun i hi ↦ mul_le_mul_of_nonneg_left (hne i (mem_range.1 hi)).le (hh0 i))
      ⟨j, hj, mul_lt_mul_of_pos_left (hne j (mem_range.1 hj)) hj0⟩
  have h4 : 2 * ∑ i ∈ range N, h i * B = ‖x 0 - c‖ ^ 2 + ∑ i ∈ range N, h i ^ 2 := by
    rw [← sum_mul, hB]
    field_simp
  linarith [h2 N le_rfl, sq_nonneg ‖x N - c‖]

/-- **[Nesterov, Theorem 3.2.2][Nesterov]**: the projected subgradient method on a convex set `Q`
with normalized steps, `t i ‖u i‖ = h i`, has
`f (x i) - f c ≤ M (‖x 0 - c‖² + ∑ h i²) / (2 ∑ h i)` for some `i < N` and every `c ∈ Q`, if
`f y - f c ≤ M ‖y - c‖` on the ball `B(c, R)`, `R ≥ ‖x 0 - c‖`. The variant
`ConvexAnalysis.projectedSubgradient_best_le_of_mul_norm_eq` bounds the subgradients along the
iterates instead; here the iterates may leave the ball, and the subgradients there may be
large. -/
theorem exists_sub_le_of_normalized (hQ : Convex ℝ Q)
    (hu : ∀ i, HasSubgradientAt (fun z ↦ (f z : EReal)) (u i) (x i))
    (hx : ∀ i, IsProxAt (convexIndicator Q) (x (i + 1)) (x i - t i • u i))
    (hh0 : ∀ i, 0 ≤ h i) (hh : ∀ i, u i ≠ 0 → t i * ‖u i‖ = h i) (hc : c ∈ Q)
    {M R : ℝ} (hM0 : 0 ≤ M) (hR : ‖x 0 - c‖ ≤ R)
    (hM : ∀ y ∈ closedBall c R, f y - f c ≤ M * ‖y - c‖) {N : ℕ}
    (hN : 0 < ∑ i ∈ range N, h i) :
    ∃ i < N, f (x i) - f c ≤
      M * ((‖x 0 - c‖ ^ 2 + ∑ i ∈ range N, h i ^ 2) / (2 * ∑ i ∈ range N, h i)) := by
  obtain ⟨i, hi, hle⟩ := exists_cutDistance_le_of_normalized hQ hx hh0 hh hc hN
  -- the test point with the smallest `v_f` is at least as good as `x 0`
  obtain ⟨j, hj, hmin⟩ := (range N).exists_min_image (fun i ↦ cutDistance (u i) (x i) c)
    ⟨i, mem_range.2 hi⟩
  have h0 : cutDistance (u j) (x j) c ≤ R :=
    ((hmin 0 (mem_range.2 (by omega))).trans (cutDistance_le_norm_sub _ _ _)).trans hR
  refine ⟨j, mem_range.1 hj, (sub_le_mul_max_cutDistance (hu j) ((norm_nonneg _).trans hR) hM
    h0).trans (mul_le_mul_of_nonneg_left (max_le ((hmin i (mem_range.2 hi)).trans hle) ?_) hM0)⟩
  positivity

/-- The iterates of a subgradient method lie in `x 0 + span {u 0, …, u (i - 1)}`. -/
theorem sub_mem_span_of_subgradientMethod (hx : ∀ i, x (i + 1) = x i - t i • u i) (i : ℕ) :
    x i - x 0 ∈ Submodule.span ℝ (Set.range fun j : Fin i ↦ u j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [hx, sub_right_comm]
    refine Submodule.sub_mem _ (Submodule.span_mono ?_ ih)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last i, rfl⟩))
    rintro _ ⟨j, rfl⟩
    exact ⟨j.castSucc, rfl⟩

end SubgradientMethod

namespace NonsmoothLowerBound

/-- **The lower bound is exact up to a constant factor**: for the function and the subgradients of
`ConvexAnalysis.NonsmoothLowerBound.exists_forall_le_sub_of_orthonormal`, the subgradient method
`x (i + 1) = x i - t i g (x i)` with steps of length `t i ‖g (x i)‖ = R / √(k + 1)` (whenever
`g (x i) ≠ 0`) satisfies
`M R / (2 (2 + √(k + 1))) ≤ min_{i ≤ k} f (x i) - f x* ≤ M R / √(k + 1)`: all of `x 0, …, x k`
satisfy the lower bound, one of them the upper one. The ratio of the bounds,
`2 (2 + √(k + 1)) / √(k + 1)`, is at most `6` and tends to `2`. -/
theorem exists_forall_le_sub_and_exists_sub_le {k : ℕ} {e : Fin (k + 1) → H}
    (he : Orthonormal ℝ e) {M : ℝ≥0} (hM : 0 < M) {R : ℝ} (hR : 0 < R) (x0 : H) :
    ∃ (f : H → ℝ) (g : H → H) (xs : H),
      (∀ x, HasSubgradientAt (fun z ↦ (f z : EReal)) (g x) x) ∧
      LipschitzOnWith M f (closedBall x0 (2 * R)) ∧ IsMinOn f univ xs ∧ ‖x0 - xs‖ = R ∧
      ∀ (x : ℕ → H) (t : ℕ → ℝ), x 0 = x0 → (∀ i, x (i + 1) = x i - t i • g (x i)) →
        (∀ i, g (x i) ≠ 0 → t i * ‖g (x i)‖ = R / √(k + 1)) →
        (∀ i ≤ k, M * R / (2 * (2 + √(k + 1))) ≤ f (x i) - f xs) ∧
          ∃ i ≤ k, f (x i) - f xs ≤ M * R / √(k + 1) := by
  obtain ⟨f, g, xs, h1, -, h3, h4, h5, h6⟩ := exists_forall_le_sub_of_orthonormal he hM hR x0
  refine ⟨f, g, xs, h1, h3, h4, h5, fun x t hx0 hx ht ↦ ⟨h6 x fun i _ ↦ ?_, ?_⟩⟩
  · rw [← hx0]
    exact sub_mem_span_of_subgradientMethod hx i
  have hs2 : √((k : ℝ) + 1) ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < √((k : ℝ) + 1) := by positivity
  have hball : closedBall xs R ⊆ closedBall x0 (2 * R) := closedBall_subset_closedBall' (by
    rw [dist_comm, dist_eq_norm, h5]; linarith)
  obtain ⟨i, hi, h⟩ := exists_sub_le_of_normalized (h := fun _ ↦ R / √(k + 1)) (N := k + 1)
    (c := xs) (R := R) convex_univ (fun i ↦ h1 (x i))
    (fun i ↦ hx i ▸ isProxAt_convexIndicator_univ _) (fun _ ↦ by positivity) ht (Set.mem_univ _)
    M.coe_nonneg
    (by rw [hx0, h5])
    (fun y hy ↦ (le_abs_self _).trans (by
      simpa [Real.dist_eq, dist_eq_norm] using
        h3.dist_le_mul y (hball hy) xs (hball (mem_closedBall_self hR.le))))
    (by simp only [sum_const, card_range, nsmul_eq_mul]; positivity)
  refine ⟨i, by omega, h.trans (le_of_eq ?_)⟩
  simp only [sum_const, card_range, nsmul_eq_mul, hx0, h5, Nat.cast_add, Nat.cast_one]
  generalize √((k : ℝ) + 1) = s at hs2 hs0
  rw [← hs2]
  field_simp
  ring

end NonsmoothLowerBound

end ConvexAnalysis
