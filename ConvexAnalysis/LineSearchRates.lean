/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.LineSearch
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rates of line search methods: Kantorovich's inequality, steepest descent, Goldstein steps

Rates of convergence of steepest descent [NW, Section 3.3][NW] and the Goldstein conditions
[NW, Section 3.1][NW], continuing `LineSearch.lean`: Kantorovich's inequality, the linear rate
`((M - m) / (M + m))²` of steepest descent with exact line searches on a strongly convex quadratic
and, asymptotically, near a nondegenerate minimizer of a general function, linear rates under the
Polyak–Łojasiewicz inequality, and existence of Goldstein steps with Zoutendijk's theorem for
them.

## Main definitions

* `ConvexAnalysis.GoldsteinConditions f f' c x p α`:
  `f x + (1 - c) α ⟪f' x, p⟫ ≤ f (x + α p) ≤ f x + c α ⟪f' x, p⟫` [NW, (3.11)][NW].

## Main statements

* `ConvexAnalysis.kantorovich_inequality`: **Kantorovich's inequality** [NW, Exercise 3.8][NW]:
  for a symmetric `Q` with `m ‖z‖² ≤ ⟪Q z, z⟫ ≤ M ‖z‖²`, `0 ≤ m`, and `Q y = x`,
  `4 m M ⟪Q x, x⟫ ⟪x, y⟫ ≤ (m + M)² ‖x‖⁴`, in any real inner product space and with
  `y = Q⁻¹ x` given implicitly.
* `ConvexAnalysis.quadratic_sub_le_of_le_sub_smul`, `ConvexAnalysis.quadratic_steepestDescent_rate`:
  **steepest descent with exact line searches on a strongly convex quadratic**
  [NW, Theorem 3.3][NW], `f (x (k + 1)) - f x⋆ ≤ ((M - m) / (M + m))² (f (x k) - f x⋆)`, also in the
  `Q`-norm of NW's (3.29); `ConvexAnalysis.quadratic_le_sub_smul`: the exact step (3.25).
* `ConvexAnalysis.steepestDescent_exact_eventually_sub_le`: **steepest descent with exact line
  searches near a nondegenerate minimizer** [NW, Theorem 3.4][NW]: for every
  `r > (M - m) / (M + m)`, eventually `f (x (k + 1)) - f x⋆ ≤ r² (f (x k) - f x⋆)`.
* `ConvexAnalysis.steepestDescent_armijo_linear_rate`,
  `ConvexAnalysis.steepestDescent_exact_linear_rate` and their `_of_strongConvexOn` forms:
  **linear rates of steepest descent** with Armijo steps bounded below (for instance by
  backtracking) and with exact line searches, under the Polyak–Łojasiewicz inequality
  `2 μ (f x - f⋆) ≤ ‖f' x‖²`: factors `1 - 2 c₁ μ ℓ` and `1 - μ / L`.
* `ConvexAnalysis.exists_goldsteinConditions`: **existence of Goldstein steps** for `0 < c ≤ 1/2`;
  `ConvexAnalysis.quadratic_goldsteinConditions`: the exact step on a quadratic is a Goldstein
  step for `c ≤ 1/2` [NW, Exercise 3.4][NW].
* `ConvexAnalysis.summable_inner_sq_div_norm_sq_of_goldsteinConditions`,
  `ConvexAnalysis.tendsto_gradient_of_goldsteinConditions`: **Zoutendijk's theorem for Goldstein
  steps** (NW's remark after Theorem 3.2).
* `ConvexAnalysis.abs_sub_sub_inner_sub_le`: a second-order Taylor bound
  `|f y - f x - ⟪f' x, y - x⟫ - ⟪A (y - x), y - x⟫ / 2| ≤ ε / 2 ‖y - x‖²` from a uniform
  linearization of the gradient at the base point `x`, which a derivative of `f'` at `x` gives near
  `x` (`ConvexAnalysis.exists_forall_norm_sub_sub_le_of_hasFDerivAt`);
  `ConvexAnalysis.hasGradientAt_quadratic`: the gradient `Q x - b` of a quadratic.

## Implementation notes

Quadratics are given by a hypothesis `∀ z, f z = ⟪Q z, z⟫ / 2 - ⟪b, z⟫` with a continuous linear
`Q` that is symmetric (`(Q : H →ₗ[ℝ] H).IsSymmetric`, as in `QuasiNewton.lean`) and has the bounds
`m ‖z‖² ≤ ⟪Q z, z⟫ ≤ M ‖z‖²`; for `Q` on `ℝⁿ` the best bounds are the extreme eigenvalues
`λ₁`, `λₙ` of NW. Exact line searches enter as the hypothesis that the new iterate is at least as
good as every point `x k - t ∇f (x k)`, `t ≥ 0` (for Theorem 3.4 only `t ∈ [0, 1 / m]`, for all
large `k`), so every method that does at least as well as an exact line search is covered.
Kantorovich's inequality is proved without spectral theory, from the operator inequality
`(Q - m) (M - Q) ≥ 0` in the form `‖A z‖² ≤ (M - m) ⟪A z, z⟫` for `A = Q - m`
(`ConvexAnalysis.norm_map_sq_le_mul_inner`, from the Cauchy–Schwarz inequality for `⟪A ·, ·⟫`,
`ConvexAnalysis.inner_map_sq_le_mul`), so it holds in every real inner product space.

NW state Theorem 3.4 without proof, for `f` twice continuously differentiable on `ℝⁿ` and
`r < 1`; here `f'` only needs a derivative at `x⋆` and the gradient only near `x⋆`. The
Goldstein conditions are stated for any `c`; existence needs `0 < c ≤ 1/2` (NW: `0 < c < 1/2`),
and Zoutendijk's theorem needs a Lipschitz gradient on a convex set containing the iterates (or
the level set), since the descent lemma is used on the segment between
consecutive iterates (for Wolfe steps the Lipschitz bound at the two endpoints suffices). Linear
rates under the Polyak–Łojasiewicz inequality need no convexity; the inequality is assumed along
the iterates.

Left out: the step-length selection algorithms of [NW, Section 3.5][NW] (interpolation,
Algorithms 3.5 and 3.6) and the closed form of the two-dimensional case of Theorem 3.3.

Mathlib has no steepest descent, line search or Goldstein conditions, no Kantorovich inequality
and no Cauchy–Schwarz inequality for positive maps (it has `LinearMap.IsPositive`), and no open
Mathlib PR proposes them (searched on 2026-12-03 for Kantorovich inequality, steepest descent,
exact line search, Goldstein, line search, Polyak-Lojasiewicz, Wolfe). optlib has no line search.
ReasBook's formalization of [Sun–Yuan][SunYuan2006] (branch v4.30.0) treats line searches and
steepest descent in its Chapters 2 and 3 on `Fin n → ℝ`: its Theorem 3.1.5, steepest descent with
exact line searches on a positive definite quadratic with the Kantorovich bound, is proved with the
spectral theorem for matrices, and its Theorem 3.1.7, the analogue of NW's Theorem 3.4, contains
`sorry`. Nothing is adapted from it; the proofs here are independent and hold in inner product
spaces.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Sections
  3.1–3.3 ((3.11), (3.25)–(3.29), Theorems 3.2–3.4, Exercises 3.4 and 3.8).
* [W. Sun, Y.-X. Yuan, *Optimization Theory and Methods: Nonlinear Programming*][SunYuan2006],
  Springer, 2006, Chapters 2 and 3.

## Tags

steepest descent, exact line search, Kantorovich inequality, condition number, linear
convergence, Polyak–Łojasiewicz inequality, Goldstein conditions, Zoutendijk's theorem
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Kantorovich's inequality -/

section Kantorovich

/-- **The Cauchy–Schwarz inequality for a positive semidefinite symmetric map** `T`:
`⟪T x, y⟫² ≤ ⟪T x, x⟫ ⟪T y, y⟫`. -/
theorem inner_map_sq_le_mul {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric) (hT0 : ∀ z, 0 ≤ ⟪T z, z⟫_ℝ)
    (x y : H) : ⟪T x, y⟫_ℝ ^ 2 ≤ ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ := by
  set a := ⟪T x, x⟫_ℝ
  set b := ⟪T x, y⟫_ℝ
  set c := ⟪T y, y⟫_ℝ
  have hq : ∀ t : ℝ, ⟪T (x + t • y), x + t • y⟫_ℝ = a + 2 * t * b + t ^ 2 * c := fun t ↦ by
    have hyx : ⟪T y, x⟫_ℝ = b := by rw [hT y x, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hyx]
    ring
  rcases (hT0 y).lt_or_eq with hc | hc
  · have hc' : c ≠ 0 := hc.ne'
    have h := hT0 (x + (-b / c) • y)
    rw [hq] at h
    have e : c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) = a * c - b ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg hc.le h]
  · have hc0 : c = 0 := hc.symm
    rw [hc0, mul_zero]
    by_contra hb
    have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
    have h := hT0 (x + (-(a + 1) / (2 * b)) • y)
    rw [hq, hc0] at h
    have e : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
      field_simp
      ring
    linarith

/-- For a symmetric map with `0 ≤ ⟪T z, z⟫ ≤ c ‖z‖²`, `‖T z‖² ≤ c ⟪T z, z⟫`. -/
theorem norm_map_sq_le_mul_inner {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric) {c : ℝ}
    (hT0 : ∀ z, 0 ≤ ⟪T z, z⟫_ℝ) (hTc : ∀ z, ⟪T z, z⟫_ℝ ≤ c * ‖z‖ ^ 2) (z : H) :
    ‖T z‖ ^ 2 ≤ c * ⟪T z, z⟫_ℝ := by
  have h := inner_map_sq_le_mul hT hT0 z (T z)
  rw [real_inner_self_eq_norm_sq] at h
  have h2 := hTc (T z)
  rcases (sq_nonneg ‖T z‖).lt_or_eq with hpos | h0
  · have h3 : (‖T z‖ ^ 2) ^ 2 ≤ ⟪T z, z⟫_ℝ * (c * ‖T z‖ ^ 2) :=
      h.trans (mul_le_mul_of_nonneg_left h2 (hT0 z))
    nlinarith
  · rw [← h0]
    rcases le_or_gt 0 c with hc | hc
    · exact mul_nonneg hc (hT0 z)
    · have : ⟪T z, z⟫_ℝ = 0 := le_antisymm ((hTc z).trans
        (mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg _))) (hT0 z)
      rw [this, mul_zero]

/-- **Kantorovich's inequality** [NW, Exercise 3.8][NW]: for a symmetric map `Q` with
`m ‖z‖² ≤ ⟪Q z, z⟫ ≤ M ‖z‖²`, `0 ≤ m`, and `Q y = x`,
`4 m M ⟪Q x, x⟫ ⟪x, y⟫ ≤ (m + M)² ‖x‖⁴`. For invertible `Q`, `⟪x, y⟫ = ⟪x, Q⁻¹ x⟫`, and this is
`(xᵀ x)² / ((xᵀ Q x) (xᵀ Q⁻¹ x)) ≥ 4 m M / (m + M)²`, with the extreme eigenvalues `m = λ₁`,
`M = λₙ` in NW's form; here `Q` need not be invertible or continuous, and the space need not be
finite-dimensional or complete. -/
theorem kantorovich_inequality {Q : H →ₗ[ℝ] H} (hQ : Q.IsSymmetric) {m M : ℝ} (hm : 0 ≤ m)
    (hmQ : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪Q z, z⟫_ℝ) (hQM : ∀ z, ⟪Q z, z⟫_ℝ ≤ M * ‖z‖ ^ 2) {x y : H}
    (hxy : Q y = x) : 4 * m * M * (⟪Q x, x⟫_ℝ * ⟪x, y⟫_ℝ) ≤ (m + M) ^ 2 * ‖x‖ ^ 4 := by
  -- `A = Q - m` is symmetric with `0 ≤ A ≤ M - m`
  set A : H →ₗ[ℝ] H := Q - m • LinearMap.id
  have hA : A.IsSymmetric := fun u v ↦ by
    simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hQ u v]
  have hAz : ∀ z, ⟪A z, z⟫_ℝ = ⟪Q z, z⟫_ℝ - m * ‖z‖ ^ 2 := fun z ↦ by
    simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hA0 : ∀ z, 0 ≤ ⟪A z, z⟫_ℝ := fun z ↦ by rw [hAz]; linarith [hmQ z]
  have hAc : ∀ z, ⟪A z, z⟫_ℝ ≤ (M - m) * ‖z‖ ^ 2 := fun z ↦ by rw [hAz]; linarith [hQM z]
  set u := A y
  have hQ' : ∀ z, Q z = m • z + A z := fun z ↦ by
    simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    abel
  have hx : x = m • y + u := by rw [← hxy, hQ']
  have hAuy : ⟪A u, y⟫_ℝ = ‖u‖ ^ 2 := by rw [hA u y, real_inner_self_eq_norm_sq]
  have hyu : ⟪y, u⟫_ℝ = ⟪u, y⟫_ℝ := real_inner_comm _ _
  have hAy : A y = u := rfl
  have hQx : ⟪Q x, x⟫_ℝ = m ^ 3 * ‖y‖ ^ 2 + 3 * m ^ 2 * ⟪u, y⟫_ℝ + 3 * m * ‖u‖ ^ 2 +
      ⟪A u, u⟫_ℝ := by
    rw [hQ' x, hx, map_add, map_smul]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hAuy, hyu, hAy]
    ring
  have hxy' : ⟪x, y⟫_ℝ = m * ‖y‖ ^ 2 + ⟪u, y⟫_ℝ := by
    rw [hx, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  have hxx : ‖x‖ ^ 2 = m ^ 2 * ‖y‖ ^ 2 + 2 * m * ⟪u, y⟫_ℝ + ‖u‖ ^ 2 := by
    rw [hx, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hyu]
    ring
  have h1 : ‖u‖ ^ 2 ≤ (M - m) * ⟪u, y⟫_ℝ := norm_map_sq_le_mul_inner hA hA0 hAc y
  have h2 : ⟪A u, u⟫_ℝ ≤ (M - m) * ‖u‖ ^ 2 := hAc u
  -- `⟪Q x, x⟫ + m M ⟪x, y⟫ ≤ (m + M) ‖x‖²`
  have key : ⟪Q x, x⟫_ℝ + m * M * ⟪x, y⟫_ℝ ≤ (m + M) * ‖x‖ ^ 2 := by
    rw [hQx, hxy', hxx]
    nlinarith [mul_le_mul_of_nonneg_left h1 hm]
  have ha : 0 ≤ ⟪Q x, x⟫_ℝ := (mul_nonneg hm (sq_nonneg _)).trans (hmQ x)
  have hb : 0 ≤ ⟪x, y⟫_ℝ := by
    rw [← hxy, hQ y y, real_inner_comm]
    exact (mul_nonneg hm (sq_nonneg _)).trans (hmQ y)
  rcases eq_or_ne x 0 with h0 | h0
  · simp [h0]
  have hmM : m ≤ M := by
    have := (hmQ x).trans (hQM x)
    have hx0 : 0 < ‖x‖ ^ 2 := by positivity
    nlinarith
  have hM : 0 ≤ M := hm.trans hmM
  have hs : 0 ≤ ⟪Q x, x⟫_ℝ + m * M * ⟪x, y⟫_ℝ := by positivity
  have hsq := pow_le_pow_left₀ hs key 2
  nlinarith [sq_nonneg (⟪Q x, x⟫_ℝ - m * M * ⟪x, y⟫_ℝ)]

/-- A linear map with `μ ‖z‖² ≤ ⟪A z, z⟫` satisfies `μ ‖z‖ ≤ ‖A z‖`. Mathlib's
`ContinuousLinearMap.antilipschitz_of_forall_le_inner_map` gives the same bound as
`AntilipschitzWith μ⁻¹ A` for `μ > 0` (with `‖⟪A z, z⟫‖`); this form allows any `μ` and keeps the
inequality explicit. -/
theorem mul_norm_le_norm_apply_of_mul_norm_sq_le {A : H →L[ℝ] H} {μ : ℝ}
    (hAμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (z : H) : μ * ‖z‖ ≤ ‖A z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h := (hAμ z).trans (real_inner_le_norm (A z) z)
  nlinarith

end Kantorovich

/-! ### Steepest descent with exact line searches on quadratics -/

section Quadratic

variable {Q : H →L[ℝ] H} {b : H} {f : H → ℝ}

/-- The Taylor expansion of a quadratic `f z = ⟪Q z, z⟫ / 2 - ⟪b, z⟫` with symmetric `Q`:
`f (x + v) = f x + ⟪Q x - b, v⟫ + ⟪Q v, v⟫ / 2`; the gradient of `f` is `Q x - b`. -/
theorem quadratic_add_eq (hQ : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪Q z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) (x v : H) :
    f (x + v) = f x + ⟪Q x - b, v⟫_ℝ + ⟪Q v, v⟫_ℝ / 2 := by
  have h : ⟪Q v, x⟫_ℝ = ⟪Q x, v⟫_ℝ := by
    rw [real_inner_comm]
    exact (hQ x v).symm
  rw [hf, hf, map_add]
  simp only [inner_add_left, inner_add_right, inner_sub_left, h]
  ring

/-- The error of a quadratic with minimizer `x⋆` (`Q x⋆ = b`) [NW, (3.27)][NW]:
`f x - f x⋆ = ‖x - x⋆‖²_Q / 2 = ⟪Q (x - x⋆), x - x⋆⟫ / 2`. -/
theorem quadratic_sub_eq (hQ : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪Q z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {xs : H} (hxs : Q xs = b) (x : H) :
    f x - f xs = ⟪Q (x - xs), x - xs⟫_ℝ / 2 := by
  have h := quadratic_add_eq hQ hf xs (x - xs)
  rw [add_sub_cancel, hxs, sub_self, inner_zero_left, add_zero] at h
  linarith

/-- The **exact line search step** of steepest descent on a quadratic [NW, (3.25)][NW]: with
`g = Q x - b` and `α = ‖g‖² / ⟪Q g, g⟫`, the point `x - α g` minimizes `f` along `x - t g`. -/
theorem quadratic_le_sub_smul (hQ : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪Q z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {m : ℝ} (hm : 0 < m)
    (hmQ : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪Q z, z⟫_ℝ) (x : H) (t : ℝ) :
    f (x - (‖Q x - b‖ ^ 2 / ⟪Q (Q x - b), Q x - b⟫_ℝ) • (Q x - b)) ≤ f (x - t • (Q x - b)) := by
  set g := Q x - b
  have hexp : ∀ s : ℝ, f (x - s • g) = f x - s * ‖g‖ ^ 2 + s ^ 2 * ⟪Q g, g⟫_ℝ / 2 := fun s ↦ by
    rw [sub_eq_add_neg, quadratic_add_eq hQ hf, ← neg_smul, map_smul, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    ring
  rw [hexp, hexp]
  rcases eq_or_ne g 0 with hg | hg
  · simp [hg]
  have hq : 0 < ⟪Q g, g⟫_ℝ := (mul_pos hm (by positivity)).trans_le (hmQ g)
  have e : f x - t * ‖g‖ ^ 2 + t ^ 2 * ⟪Q g, g⟫_ℝ / 2 - (f x - ‖g‖ ^ 2 / ⟪Q g, g⟫_ℝ * ‖g‖ ^ 2 +
      (‖g‖ ^ 2 / ⟪Q g, g⟫_ℝ) ^ 2 * ⟪Q g, g⟫_ℝ / 2) =
      ⟪Q g, g⟫_ℝ / 2 * (t - ‖g‖ ^ 2 / ⟪Q g, g⟫_ℝ) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg hq.le (sq_nonneg (t - ‖g‖ ^ 2 / ⟪Q g, g⟫_ℝ))]

/-- **One step of steepest descent with an exact line search on a strongly convex quadratic**
[NW, Theorem 3.3][NW]: for `f z = ⟪Q z, z⟫ / 2 - ⟪b, z⟫` with `Q` symmetric,
`m ‖z‖² ≤ ⟪Q z, z⟫ ≤ M ‖z‖²`, `0 < m`, and minimizer `x⋆` (`Q x⋆ = b`), every point `x'` at
least as good as the line search along `-∇f x = b - Q x`, `f x' ≤ f (x - t ∇f x)` for all
`t ≥ 0`, satisfies `f x' - f x⋆ ≤ ((M - m) / (M + m))² (f x - f x⋆)`. With the extreme
eigenvalues `m = λ₁`, `M = λₙ` of `Q` this is NW's (3.29), by (3.27)
(`ConvexAnalysis.quadratic_sub_eq`). The proof compares with the exact step
(`ConvexAnalysis.quadratic_le_sub_smul`) and uses Kantorovich's inequality
`ConvexAnalysis.kantorovich_inequality`. -/
theorem quadratic_sub_le_of_le_sub_smul (hQ : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪Q z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {m M : ℝ} (hm : 0 < m)
    (hmQ : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪Q z, z⟫_ℝ) (hQM : ∀ z, ⟪Q z, z⟫_ℝ ≤ M * ‖z‖ ^ 2) {xs : H}
    (hxs : Q xs = b) {x x' : H} (hx' : ∀ t : ℝ, 0 ≤ t → f x' ≤ f (x - t • (Q x - b))) :
    f x' - f xs ≤ ((M - m) / (M + m)) ^ 2 * (f x - f xs) := by
  set g := Q x - b
  set e := x - xs
  have hge : Q e = g := by rw [map_sub, hxs]
  have hfx : f x - f xs = ⟪g, e⟫_ℝ / 2 := by rw [quadratic_sub_eq hQ hf hxs, hge]
  rcases eq_or_ne g 0 with hg | hg
  · have h0 := hx' 0 le_rfl
    rw [zero_smul, sub_zero] at h0
    rw [hg, inner_zero_left, zero_div] at hfx
    rw [hfx, mul_zero]
    linarith
  have hq : 0 < ⟪Q g, g⟫_ℝ := (mul_pos hm (by positivity)).trans_le (hmQ g)
  have hn : 0 < ‖g‖ ^ 2 := by positivity
  set α := ‖g‖ ^ 2 / ⟪Q g, g⟫_ℝ
  have h1 := hx' α (by positivity)
  have hexp : f (x - α • g) = f x - α * ‖g‖ ^ 2 + α ^ 2 * ⟪Q g, g⟫_ℝ / 2 := by
    rw [sub_eq_add_neg, quadratic_add_eq hQ hf, ← neg_smul, map_smul, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    ring
  have hα : f x - α * ‖g‖ ^ 2 + α ^ 2 * ⟪Q g, g⟫_ℝ / 2 =
      f x - (‖g‖ ^ 2) ^ 2 / (2 * ⟪Q g, g⟫_ℝ) := by
    simp only [α]
    field_simp
    ring
  have hK := kantorovich_inequality hQ hm.le hmQ hQM hge
  have hmM : m ≤ M := by
    have := (hmQ g).trans (hQM g)
    nlinarith
  have hge0 : 0 ≤ ⟪g, e⟫_ℝ := by
    rw [← hge, real_inner_comm]
    exact (mul_nonneg hm.le (sq_nonneg _)).trans (hQ e e ▸ hmQ e)
  -- `(1 - ρ²) ⟪g, e⟫ ≤ ‖g‖⁴ / ⟪Q g, g⟫` by Kantorovich's inequality
  have hmM0 : 0 < M + m := by linarith
  have key : ⟪g, e⟫_ℝ - (‖g‖ ^ 2) ^ 2 / ⟪Q g, g⟫_ℝ ≤ ((M - m) / (M + m)) ^ 2 * ⟪g, e⟫_ℝ := by
    have e1 : ⟪g, e⟫_ℝ - ((M - m) / (M + m)) ^ 2 * ⟪g, e⟫_ℝ =
        4 * m * M * ⟪g, e⟫_ℝ / (M + m) ^ 2 := by
      field_simp
      ring
    have h2 : 4 * m * M * ⟪g, e⟫_ℝ / (M + m) ^ 2 ≤ (‖g‖ ^ 2) ^ 2 / ⟪Q g, g⟫_ℝ := by
      rw [div_le_div_iff₀ (by positivity) hq]
      simp only [ContinuousLinearMap.coe_coe] at hK
      nlinarith [hK]
    linarith
  rw [hfx]
  have : f x' ≤ f x - (‖g‖ ^ 2) ^ 2 / (2 * ⟪Q g, g⟫_ℝ) := by rw [← hα, ← hexp]; exact h1
  have e2 : (‖g‖ ^ 2) ^ 2 / (2 * ⟪Q g, g⟫_ℝ) = (‖g‖ ^ 2) ^ 2 / ⟪Q g, g⟫_ℝ / 2 := by
    rw [div_div, mul_comm]
  rw [e2] at this
  linarith

/-- **Steepest descent with exact line searches on a strongly convex quadratic**
[NW, Theorem 3.3][NW]: for `f z = ⟪Q z, z⟫ / 2 - ⟪b, z⟫` with `Q` symmetric,
`m ‖z‖² ≤ ⟪Q z, z⟫ ≤ M ‖z‖²`, `0 < m`, minimizer `x⋆` and iterates at least as good as exact line
searches along `-∇f`, `f (x (N)) - f x⋆ ≤ ((M - m) / (M + m))^(2 N) (f (x 0) - f x⋆)` and, in the
norm `‖z‖²_Q = ⟪Q z, z⟫` of NW's (3.29),
`‖x N - x⋆‖²_Q ≤ ((M - m) / (M + m))^(2 N) ‖x 0 - x⋆‖²_Q`. The iterates of NW's (3.26),
`x (k + 1) = x k - (‖g k‖² / ⟪Q g k, g k⟫) g k` with `g k = Q (x k) - b`, satisfy the hypothesis by
`ConvexAnalysis.quadratic_le_sub_smul`; NW state the bound with the extreme eigenvalues
`m = λ₁`, `M = λₙ`. -/
theorem quadratic_steepestDescent_rate (hQ : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪Q z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {m M : ℝ} (hm : 0 < m)
    (hmQ : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪Q z, z⟫_ℝ) (hQM : ∀ z, ⟪Q z, z⟫_ℝ ≤ M * ‖z‖ ^ 2) {xs : H}
    (hxs : Q xs = b) {x : ℕ → H}
    (hx : ∀ k, ∀ t : ℝ, 0 ≤ t → f (x (k + 1)) ≤ f (x k - t • (Q (x k) - b))) (N : ℕ) :
    f (x N) - f xs ≤ ((M - m) / (M + m)) ^ (2 * N) * (f (x 0) - f xs) ∧
      ⟪Q (x N - xs), x N - xs⟫_ℝ ≤
        ((M - m) / (M + m)) ^ (2 * N) * ⟪Q (x 0 - xs), x 0 - xs⟫_ℝ := by
  have h1 : f (x N) - f xs ≤ ((M - m) / (M + m)) ^ (2 * N) * (f (x 0) - f xs) := by
    rw [pow_mul]
    exact le_geom (u := fun n ↦ f (x n) - f xs) (sq_nonneg _) N fun k _ ↦
      quadratic_sub_le_of_le_sub_smul hQ hf hm hmQ hQM hxs (hx k)
  refine ⟨h1, ?_⟩
  rw [quadratic_sub_eq hQ hf hxs, quadratic_sub_eq hQ hf hxs] at h1
  linarith

/-- The **gradient of a quadratic** `f z = ⟪Q z, z⟫ / 2 - ⟪b, z⟫` with symmetric `Q` is
`Q x - b`. -/
theorem hasGradientAt_quadratic [CompleteSpace H] (hQ : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪Q z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) (x : H) : HasGradientAt f (Q x - b) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hK : 0 < ‖Q‖ / 2 + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds x (div_pos hc hK)] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h := quadratic_add_eq hQ hf x (y - x)
  rw [add_sub_cancel] at h
  rw [h, show f x + ⟪Q x - b, y - x⟫_ℝ + ⟪Q (y - x), y - x⟫_ℝ / 2 - f x - ⟪Q x - b, y - x⟫_ℝ =
    ⟪Q (y - x), y - x⟫_ℝ / 2 by ring, Real.norm_eq_abs]
  have h1 : |⟪Q (y - x), y - x⟫_ℝ| ≤ ‖Q‖ * ‖y - x‖ * ‖y - x‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg _))
  have h2 : (‖Q‖ / 2 + 1) * ‖y - x‖ ≤ c := by
    rw [lt_div_iff₀ hK] at hy
    linarith
  rw [abs_div, abs_two]
  have h3 : ‖Q‖ / 2 * ‖y - x‖ * ‖y - x‖ ≤ c * ‖y - x‖ := by
    nlinarith [norm_nonneg (y - x), norm_nonneg Q]
  linarith

end Quadratic

/-! ### Linear rates of steepest descent under the Polyak–Łojasiewicz inequality -/

section LinearRate

/-- A nonnegative sequence with `u (k + 1) ≤ q u k` satisfies `u N ≤ qᴺ u 0`, for every real
`q` (for `q < 0` the sequence vanishes from the start). -/
theorem le_pow_mul_of_succ_le {u : ℕ → ℝ} {q : ℝ} (hu : ∀ k, 0 ≤ u k)
    (h : ∀ k, u (k + 1) ≤ q * u k) (N : ℕ) : u N ≤ q ^ N * u 0 := by
  rcases le_or_gt 0 q with hq | hq
  · exact le_geom hq N fun k _ ↦ h k
  · have h0 : u 0 = 0 := by nlinarith [h 0, hu 0, hu 1]
    have hN : ∀ n, u n = 0 := fun n ↦ by
      induction n with
      | zero => exact h0
      | succ n ih => nlinarith [h n, hu (n + 1)]
    rw [hN, h0, mul_zero]

variable {f : H → ℝ} {f' : H → H} {c₁ μ fs : ℝ}

/-- **One Armijo step of steepest descent under the Polyak–Łojasiewicz inequality**: if
`2 μ (f x - f⋆) ≤ ‖f' x‖²` and the step `α ≥ 0` satisfies the Armijo condition along `-f' x`
with `c₁ ≥ 0`, then `f (x - α f' x) - f⋆ ≤ (1 - 2 c₁ μ α) (f x - f⋆)`. No differentiability is
needed. -/
theorem armijoCondition_sub_le_of_polyakLojasiewicz {x : H} {α : ℝ}
    (hA : ArmijoCondition f f' c₁ x (-f' x) α) (hc₁ : 0 ≤ c₁) (hα : 0 ≤ α)
    (hPL : 2 * μ * (f x - fs) ≤ ‖f' x‖ ^ 2) :
    f (x - α • f' x) - fs ≤ (1 - 2 * c₁ * μ * α) * (f x - fs) := by
  have h := armijoCondition_neg_iff.1 hA
  nlinarith [mul_le_mul_of_nonneg_left hPL (mul_nonneg hc₁ hα)]

/-- **Linear rate of steepest descent with Armijo steps bounded below** under the
Polyak–Łojasiewicz inequality `2 μ (f (x k) - f⋆) ≤ ‖f' (x k)‖²` along the iterates, with
`f⋆ ≤ f (x k)`: for steps `α k ≥ ℓ ≥ 0` satisfying the Armijo condition along `-f' (x k)`,
`f (x N) - f⋆ ≤ (1 - 2 c₁ μ ℓ)ᴺ (f (x 0) - f⋆)`. Strongly convex functions satisfy the
inequality (`ConvexAnalysis.two_mul_mul_sub_le_norm_sq_of_strongConvexOn`); backtracking gives
`ℓ` (`ConvexAnalysis.steepestDescent_armijo_linear_rate_of_strongConvexOn`). -/
theorem steepestDescent_armijo_linear_rate {x : ℕ → H} {α : ℕ → ℝ} {ℓ : ℝ} (hc₁ : 0 ≤ c₁)
    (hμ : 0 ≤ μ) (hℓ : 0 ≤ ℓ) (hα : ∀ k, ℓ ≤ α k)
    (hA : ∀ k, ArmijoCondition f f' c₁ (x k) (-f' (x k)) (α k))
    (hx : ∀ k, x (k + 1) = x k - α k • f' (x k))
    (hPL : ∀ k, 2 * μ * (f (x k) - fs) ≤ ‖f' (x k)‖ ^ 2) (hfs : ∀ k, fs ≤ f (x k)) (N : ℕ) :
    f (x N) - fs ≤ (1 - 2 * c₁ * μ * ℓ) ^ N * (f (x 0) - fs) := by
  refine le_pow_mul_of_succ_le (u := fun k ↦ f (x k) - fs) (fun k ↦ sub_nonneg.2 (hfs k))
    (fun k ↦ ?_) N
  have h := armijoCondition_sub_le_of_polyakLojasiewicz (hA k) hc₁ (hℓ.trans (hα k)) (hPL k)
  rw [← hx k] at h
  have h1 : 2 * c₁ * μ * ℓ ≤ 2 * c₁ * μ * α k :=
    mul_le_mul_of_nonneg_left (hα k) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (hfs k))]

variable [CompleteSpace H] {L : ℝ}

/-- **Linear rate of steepest descent with Armijo backtracking for strongly convex functions**:
for `f` `μ`-strongly convex with an `L`-Lipschitz gradient, a minimizer `x⋆`, `0 ≤ c₁ < 1`,
`β ∈ (0, 1)`, trial steps `σ k ≥ min τ (2 β (1 - c₁) / L)` and the steps of Armijo backtracking,
`f (x N) - f x⋆ ≤ (1 - 2 c₁ μ min τ (2 β (1 - c₁) / L))ᴺ (f (x 0) - f x⋆)`. -/
theorem steepestDescent_armijo_linear_rate_of_strongConvexOn (hf : StrongConvexOn univ μ f)
    (hμ : 0 ≤ μ) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ < 1) {τ β : ℝ}
    (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1) {σ α : ℕ → ℝ} {x : ℕ → H}
    (hσ : ∀ k, min τ (2 * β * (1 - c₁) / L) ≤ σ k)
    (hα : ∀ k, α k = backtrack (ArmijoCondition f f' c₁ (x k) (-f' (x k))) (σ k) β)
    (hx : ∀ k, x (k + 1) = x k - α k • f' (x k)) {xs : H} (hxs : IsMinOn f univ xs) (N : ℕ) :
    f (x N) - f xs ≤
      (1 - 2 * c₁ * μ * min τ (2 * β * (1 - c₁) / L)) ^ N * (f (x 0) - f xs) := by
  have hb := fun k ↦ armijoCondition_backtrack_neg hf' hL0 hL hc₁ hτ hβ0 hβ1 (hσ k) (x k)
  have hℓ : 0 ≤ min τ (2 * β * (1 - c₁) / L) :=
    le_min hτ.le (div_nonneg (by nlinarith) hL0.le)
  exact steepestDescent_armijo_linear_rate hc₁0 hμ hℓ (fun k ↦ (hα k) ▸ (hb k).2.1)
    (fun k ↦ (hα k) ▸ (hb k).1) hx
    (fun k ↦ two_mul_mul_sub_le_norm_sq_of_strongConvexOn hf hμ hf' (x k) xs)
    (fun k ↦ hxs (mem_univ _)) N

/-- **Linear rate of steepest descent with exact line searches** under the
Polyak–Łojasiewicz inequality: for `f` with an `L`-Lipschitz gradient, `L > 0`, and iterates at
least as good as the line search along `-f' (x k)`,
`f (x (k + 1)) ≤ f (x k - t f' (x k))` for all `t ≥ 0`,
`f (x N) - f⋆ ≤ (1 - μ / L)ᴺ (f (x 0) - f⋆)`. The proof compares with the step `1 / L`. For
quadratics, `ConvexAnalysis.quadratic_steepestDescent_rate` gives the better factor
`((L - μ) / (L + μ))²` [NW, Theorem 3.3][NW]. -/
theorem steepestDescent_exact_linear_rate (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {x : ℕ → H}
    (hx : ∀ k, ∀ t : ℝ, 0 ≤ t → f (x (k + 1)) ≤ f (x k - t • f' (x k)))
    (hPL : ∀ k, 2 * μ * (f (x k) - fs) ≤ ‖f' (x k)‖ ^ 2) (hfs : ∀ k, fs ≤ f (x k)) (N : ℕ) :
    f (x N) - fs ≤ (1 - μ / L) ^ N * (f (x 0) - fs) := by
  refine le_pow_mul_of_succ_le (u := fun k ↦ f (x k) - fs) (fun k ↦ sub_nonneg.2 (hfs k))
    (fun k ↦ ?_) N
  have h1 := hx k (1 / L) (by positivity)
  have hd := descent_lemma hf' hL (x k) (x k - (1 / L) • f' (x k))
  rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hd
  have e : f (x k) + -(1 / L * ‖f' (x k)‖ ^ 2) + L / 2 * (1 / L * ‖f' (x k)‖) ^ 2 =
      f (x k) - ‖f' (x k)‖ ^ 2 / (2 * L) := by
    field_simp
    ring
  rw [e] at hd
  have h2 : μ / L * (f (x k) - fs) ≤ ‖f' (x k)‖ ^ 2 / (2 * L) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hL0 (by positivity)]
    nlinarith [hPL k]
  nlinarith

/-- **Linear rate of steepest descent with exact line searches for strongly convex functions**:
for `f` `μ`-strongly convex with an `L`-Lipschitz gradient and a minimizer `x⋆`,
`f (x N) - f x⋆ ≤ (1 - μ / L)ᴺ (f (x 0) - f x⋆)`. -/
theorem steepestDescent_exact_linear_rate_of_strongConvexOn (hf : StrongConvexOn univ μ f)
    (hμ : 0 ≤ μ) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {x : ℕ → H}
    (hx : ∀ k, ∀ t : ℝ, 0 ≤ t → f (x (k + 1)) ≤ f (x k - t • f' (x k))) {xs : H}
    (hxs : IsMinOn f univ xs) (N : ℕ) :
    f (x N) - f xs ≤ (1 - μ / L) ^ N * (f (x 0) - f xs) :=
  steepestDescent_exact_linear_rate hf' hL0 hL hx
    (fun k ↦ two_mul_mul_sub_le_norm_sq_of_strongConvexOn hf hμ hf' (x k) xs)
    (fun _ ↦ hxs (mem_univ _)) N

end LinearRate

/-! ### The Goldstein conditions -/

section Goldstein

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H} {c L : ℝ}

/-- The **Goldstein conditions** for the step `α` along `p` at `x` [NW, (3.11)][NW]:
`f x + (1 - c) α ⟪f' x, p⟫ ≤ f (x + α p)` and the Armijo condition
`f (x + α p) ≤ f x + c α ⟪f' x, p⟫`. NW take `0 < c < 1/2`; each result states the bounds it
needs. -/
def GoldsteinConditions (f : H → ℝ) (f' : H → H) (c : ℝ) (x p : H) (α : ℝ) : Prop :=
  f x + (1 - c) * α * ⟪f' x, p⟫_ℝ ≤ f (x + α • p) ∧ ArmijoCondition f f' c x p α

omit [CompleteSpace H] in
/-- The **exact line search step on a quadratic satisfies the Goldstein conditions**
[NW, Exercise 3.4][NW]: for `f z = ⟪Q z, z⟫ / 2 - ⟪b, z⟫` with symmetric `Q`, a direction `p`
with `⟪Q x - b, p⟫ ≤ 0` and the minimizing step `α ≥ 0` along it, `α ⟪Q p, p⟫ = -⟪Q x - b, p⟫`
(NW's (3.55) for `⟪Q p, p⟫ > 0`), satisfies the Goldstein conditions for every `c ≤ 1/2`:
`f (x + α p) = f x + α ⟪Q x - b, p⟫ / 2` lies on the line with slope `1/2`. -/
theorem quadratic_goldsteinConditions {Q : H →L[ℝ] H} {b : H} (hQ : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪Q z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {x p : H} {α : ℝ}
    (hp : ⟪Q x - b, p⟫_ℝ ≤ 0) (hα0 : 0 ≤ α) (hα : α * ⟪Q p, p⟫_ℝ = -⟪Q x - b, p⟫_ℝ)
    (hc : c ≤ 1 / 2) :
    GoldsteinConditions f (fun z ↦ Q z - b) c x p α := by
  have h := quadratic_add_eq hQ hf x (α • p)
  rw [map_smul, inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h
  have h2 : f (x + α • p) = f x + α * ⟪Q x - b, p⟫_ℝ / 2 := by
    rw [h]
    linear_combination (α / 2) * hα
  have h3 : 0 ≤ (1 / 2 - c) * (α * -⟪Q x - b, p⟫_ℝ) :=
    mul_nonneg (by linarith) (mul_nonneg hα0 (by linarith))
  refine ⟨?_, ?_⟩
  · rw [h2]
    nlinarith
  · unfold ArmijoCondition
    rw [h2]
    nlinarith

/-- **Existence of Goldstein steps** (the analogue of [NW, Lemma 3.1][NW] for the conditions
(3.11)): if `f` has the gradient `f' x` at `x`, `t ↦ f (x + t p)` is continuous on `(0, ∞)` and
bounded below on `(0, ∞)`, `p` is a descent direction and `0 < c ≤ 1/2`, then a step `α > 0` on
the Armijo line, `f (x + α p) = f x + c α ⟪f' x, p⟫`, exists, and it satisfies the Goldstein
conditions. -/
theorem exists_goldsteinConditions {x p : H} (hf : HasGradientAt f (f' x) x)
    (hcont : ContinuousOn (fun t : ℝ ↦ f (x + t • p)) (Ioi 0))
    (hbdd : BddBelow ((fun t : ℝ ↦ f (x + t • p)) '' Ioi 0)) (hc : 0 < c) (hc2 : c ≤ 1 / 2)
    (hp : ⟪f' x, p⟫_ℝ < 0) :
    ∃ α > 0, GoldsteinConditions f f' c x p α ∧ f (x + α • p) = f x + c * α * ⟪f' x, p⟫_ℝ := by
  set g := ⟪f' x, p⟫_ℝ
  set h : ℝ → ℝ := fun t ↦ f (x + t • p) - f x - c * t * g
  -- `h` is negative at some `δ > 0`
  obtain ⟨δ, hδ, hδh⟩ := exists_forall_armijoCondition (f' := f') hf (c₁ := (1 + c) / 2)
    (by linarith) hp
  have hhδ : h δ < 0 := by
    have := hδh δ hδ le_rfl
    unfold ArmijoCondition at this
    have : c * δ * g > (1 + c) / 2 * δ * g := by
      nlinarith [mul_pos (mul_pos hδ (by linarith : (0 : ℝ) < -g)) (by linarith : (0 : ℝ) < 1 - c)]
    simp only [h]
    linarith
  -- `h` is positive at some `T > δ`, as `f` is bounded below along the ray
  obtain ⟨b, hb⟩ := hbdd
  set T := δ + |f x - b| / (c * -g) + 1 with hT
  have hcg : 0 < c * -g := mul_pos hc (by linarith)
  have hδT : δ < T := by
    have : 0 ≤ |f x - b| / (c * -g) := by positivity
    linarith
  have hhT : 0 < h T := by
    have h1 : b ≤ f (x + T • p) := hb ⟨T, by simp only [mem_Ioi]; linarith, rfl⟩
    have h2 : |f x - b| < T * (c * -g) := by
      have : |f x - b| = |f x - b| / (c * -g) * (c * -g) := (div_mul_cancel₀ _ hcg.ne').symm
      nlinarith [abs_nonneg (f x - b)]
    have h3 := le_abs_self (f x - b)
    simp only [h]
    nlinarith
  -- a zero of `h` in `[δ, T]`
  have hhc : ContinuousOn h (Icc δ T) :=
    ((hcont.mono fun t (ht : t ∈ Icc δ T) ↦ (hδ.trans_le ht.1 : (0 : ℝ) < t)).sub
      continuousOn_const).sub (by fun_prop)
  obtain ⟨α, hα, hα0⟩ := intermediate_value_Icc hδT.le hhc ⟨hhδ.le, hhT.le⟩
  have hαpos : 0 < α := hδ.trans_le hα.1
  have heq : f (x + α • p) = f x + c * α * g := by
    simp only [h] at hα0
    linarith
  refine ⟨α, hαpos, ⟨?_, heq.le⟩, heq⟩
  rw [heq]
  nlinarith [mul_pos hαpos (by linarith : (0 : ℝ) < -g)]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A Lipschitz bound `‖g y - g z‖ ≤ L ‖y - z‖` at two distinct points forces `0 ≤ L`. -/
theorem nonneg_of_norm_sub_le_mul_norm_sub {E : Type*} [SeminormedAddCommGroup E] {g : H → E}
    {y z : H} (hyz : y ≠ z) (hL : ‖g y - g z‖ ≤ L * ‖y - z‖) : 0 ≤ L := by
  have : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
  nlinarith [norm_nonneg (g y - g z)]

/-- **One step of Zoutendijk's argument for Goldstein steps** ([NW, Theorem 3.2][NW] and the
remark after it): a Goldstein step `α > 0` along a descent direction `p`, with `c ≥ 0`, where
`f` has the gradient `f'` on a convex set `s` containing `x` and `x + α p` and `f'` is
`L`-Lipschitz on `s`, decreases `f` by `2 c² ⟪f' x, p⟫² / ‖p‖² ≤ L (f x - f (x + α p))`. -/
theorem GoldsteinConditions.mul_inner_sq_div_le {s : Set H} (hs : Convex ℝ s)
    (hf' : ∀ y ∈ s, HasGradientWithinAt f (f' y) s y)
    (hL : ∀ y ∈ s, ∀ z ∈ s, ‖f' y - f' z‖ ≤ L * ‖y - z‖) {x p : H} {α : ℝ} (hx : x ∈ s)
    (hxp : x + α • p ∈ s) (hG : GoldsteinConditions f f' c x p α) (hc : 0 ≤ c) (hα : 0 < α)
    (hp : ⟪f' x, p⟫_ℝ < 0) :
    2 * c ^ 2 * (⟪f' x, p⟫_ℝ ^ 2 / ‖p‖ ^ 2) ≤ L * (f x - f (x + α • p)) := by
  set g := ⟪f' x, p⟫_ℝ
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [g] at hp
  have hP : 0 < ‖p‖ ^ 2 := by positivity
  have hd := Convex.descent_lemma hs hf' hL hx hxp
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hα.le] at hd
  have hlow := hG.1
  have harm := hG.2
  unfold ArmijoCondition at harm
  have hL0 : 0 ≤ L := nonneg_of_norm_sub_le_mul_norm_sub
    (fun h ↦ hp0 (smul_eq_zero.1 (add_eq_left.1 h) |>.resolve_left hα.ne')) (hL _ hxp _ hx)
  -- `2 c (-g) ≤ L α ‖p‖²`
  have h1 : 2 * c * -g ≤ L * α * ‖p‖ ^ 2 := by
    have : α * (2 * c * -g) ≤ α * (L * α * ‖p‖ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hα
  have h2 : 2 * c ^ 2 * g ^ 2 ≤ L * (f x - f (x + α • p)) * ‖p‖ ^ 2 := by
    have h3 : 2 * c ^ 2 * g ^ 2 ≤ c * -g * (L * α * ‖p‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hc (by linarith : (0 : ℝ) ≤ -g))]
    have h4 : c * α * -g ≤ f x - f (x + α • p) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hL0 hP.le)]
  rw [mul_div_assoc', div_le_iff₀ hP]
  linarith

/-- **Zoutendijk's theorem for Goldstein steps along iterates in a convex set**: for a line
search method `x (k + 1) = x k + α k p k` with descent directions `p k`, steps `α k > 0`
satisfying the Goldstein conditions with `c > 0`, values `f (x k)` bounded below, all iterates in
a convex set `s` on which `f` has the gradient `f'` and `f'` is `L`-Lipschitz,
`∑ ⟪f' (x k), p k⟫² / ‖p k‖² < ∞`. -/
theorem summable_inner_sq_div_norm_sq_of_goldsteinConditions_of_mem {s : Set H}
    (hs : Convex ℝ s) (hf' : ∀ y ∈ s, HasGradientWithinAt f (f' y) s y)
    (hL : ∀ y ∈ s, ∀ z ∈ s, ‖f' y - f' z‖ ≤ L * ‖y - z‖) {x p : ℕ → H} {α : ℕ → ℝ}
    (hmem : ∀ k, x k ∈ s) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hp : ∀ k, ⟪f' (x k), p k⟫_ℝ < 0)
    (hG : ∀ k, GoldsteinConditions f f' c (x k) (p k) (α k)) (hc : 0 < c)
    (hbdd : BddBelow (range fun k ↦ f (x k))) :
    Summable fun k ↦ ⟪f' (x k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2 := by
  obtain ⟨m, hm⟩ := hbdd
  have hstep : ∀ k, 2 * c ^ 2 * (⟪f' (x k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2) ≤
      L * (f (x k) - f (x (k + 1))) := fun k ↦ by
    have h := (hG k).mul_inner_sq_div_le hs hf' hL (hmem k) (hx k ▸ hmem (k + 1)) hc.le (hα k)
      (hp k)
    rwa [← hx k] at h
  have hL0 : 0 ≤ L := by
    refine nonneg_of_norm_sub_le_mul_norm_sub (y := x 1) (z := x 0) (g := f') ?_
      (hL _ (hmem 1) _ (hmem 0))
    intro h
    have hp0 : p 0 ≠ 0 := fun h0 ↦ by simpa [h0] using hp 0
    rw [hx 0] at h
    exact hp0 (smul_eq_zero.1 (add_eq_left.1 h) |>.resolve_left (hα 0).ne')
  refine summable_of_mul_le_sub (a := fun k ↦ L * (f (x k) - m)) (c := 2 * c ^ 2)
    (by positivity) (fun k ↦ by positivity)
    (fun k ↦ mul_nonneg hL0 (sub_nonneg.2 (hm ⟨k, rfl⟩))) fun k ↦ ?_
  have := hstep k
  linarith

/-- **Zoutendijk's theorem for Goldstein steps** ([NW, Theorem 3.2][NW] and the remark after it):
for a line search method `x (k + 1) = x k + α k p k` with descent directions `p k`, steps
`α k > 0` satisfying the Goldstein conditions with `c > 0`, values `f (x k)` bounded below, `f`
with the gradient `f'` on a convex set `s` containing the level set `{y | f y ≤ f (x 0)}` and `f'`
`L`-Lipschitz on `s`, `∑ ⟪f' (x k), p k⟫² / ‖p k‖² < ∞`. Unlike Wolfe steps
(`ConvexAnalysis.summable_inner_sq_div_norm_sq_of_wolfeConditions`), the proof uses the descent
lemma on the segment `[x k, x (k + 1)]`, so the Lipschitz bound is needed on a convex set;
`ConvexAnalysis.summable_inner_sq_div_norm_sq_of_goldsteinConditions_of_mem` needs it only on a
convex set containing the iterates. -/
theorem summable_inner_sq_div_norm_sq_of_goldsteinConditions {s : Set H} (hs : Convex ℝ s)
    (hf' : ∀ y ∈ s, HasGradientWithinAt f (f' y) s y)
    (hL : ∀ y ∈ s, ∀ z ∈ s, ‖f' y - f' z‖ ≤ L * ‖y - z‖) {x p : ℕ → H} {α : ℕ → ℝ}
    (hlev : {y | f y ≤ f (x 0)} ⊆ s) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hp : ∀ k, ⟪f' (x k), p k⟫_ℝ < 0)
    (hG : ∀ k, GoldsteinConditions f f' c (x k) (p k) (α k)) (hc : 0 < c)
    (hbdd : BddBelow (range fun k ↦ f (x k))) :
    Summable fun k ↦ ⟪f' (x k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2 := by
  have hanti : Antitone fun k ↦ f (x k) := antitone_nat_of_succ_le fun k ↦ by
    rw [hx k]
    exact (hG k).2.le hc.le (hα k).le (hp k).le
  exact summable_inner_sq_div_norm_sq_of_goldsteinConditions_of_mem hs hf' hL
    (fun k ↦ hlev (hanti (Nat.zero_le k))) hx hα hp hG hc hbdd

/-- **Global convergence of line search methods with Goldstein steps and an angle condition**
[NW, (3.17), (3.18)][NW]: under the hypotheses of
`ConvexAnalysis.summable_inner_sq_div_norm_sq_of_goldsteinConditions`, if
`δ ‖f' (x k)‖ ‖p k‖ ≤ -⟪f' (x k), p k⟫` with `δ > 0`, then `f' (x k) → 0`. -/
theorem tendsto_gradient_of_goldsteinConditions {s : Set H} (hs : Convex ℝ s)
    (hf' : ∀ y ∈ s, HasGradientWithinAt f (f' y) s y)
    (hL : ∀ y ∈ s, ∀ z ∈ s, ‖f' y - f' z‖ ≤ L * ‖y - z‖) {x p : ℕ → H} {α : ℕ → ℝ}
    (hlev : {y | f y ≤ f (x 0)} ⊆ s) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hp : ∀ k, ⟪f' (x k), p k⟫_ℝ < 0)
    (hG : ∀ k, GoldsteinConditions f f' c (x k) (p k) (α k)) (hc : 0 < c)
    (hbdd : BddBelow (range fun k ↦ f (x k))) {δ : ℝ} (hδ : 0 < δ)
    (hcos : ∀ k, δ * (‖f' (x k)‖ * ‖p k‖) ≤ -⟪f' (x k), p k⟫_ℝ) :
    Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) := by
  have hsum := summable_inner_sq_div_norm_sq_of_goldsteinConditions hs hf' hL hlev hx hα hp hG
    hc hbdd
  refine tendsto_zero_of_summable_norm_sq ((hsum.div_const (δ ^ 2)).of_nonneg_of_le
    (fun k ↦ sq_nonneg _) fun k ↦ ?_)
  have hp0 : p k ≠ 0 := by
    rintro h
    have := hp k
    simp [h] at this
  have hpn : 0 < ‖p k‖ := norm_pos_iff.2 hp0
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  have h1 : 0 ≤ δ * (‖f' (x k)‖ * ‖p k‖) := by positivity
  nlinarith [mul_self_le_mul_self h1 (hcos k)]

end Goldstein

/-! ### Second-order Taylor bounds from a derivative of the gradient -/

section Taylor

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H}

/-- A derivative is a linearization near the point: if `G` has the derivative `A` at `x⋆`, then
for every `ε > 0` there is `δ > 0` with `‖G z - G x⋆ - A (z - x⋆)‖ ≤ ε ‖z - x⋆‖` on the ball of
radius `δ` around `x⋆`. -/
theorem exists_forall_norm_sub_sub_le_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {A : E →L[ℝ] F}
    {xs : E} (hG : HasFDerivAt G A xs) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ Metric.ball xs δ, ‖G z - G xs - A (z - xs)‖ ≤ ε * ‖z - xs‖ :=
  Metric.eventually_nhds_iff_ball.1 (hG.isLittleO.def hε)

/-- **Second-order Taylor bound** from a linearization of the gradient at a base point: if `f`
has the gradient `f'` at every point of a convex set `s` containing `x` and
`‖f' z - f' x - A (z - x)‖ ≤ ε ‖z - x‖` for `z ∈ s`, then for `y ∈ s`
`|f y - f x - ⟪f' x, y - x⟫ - ⟪A (y - x), y - x⟫ / 2| ≤ ε / 2 ‖y - x‖²`. With
`ConvexAnalysis.exists_forall_norm_sub_sub_le_of_hasFDerivAt` this holds near a point `x` where
`f'` has the derivative `A`, for every `ε > 0`. `A` need not be symmetric. -/
theorem abs_sub_sub_inner_sub_le {s : Set H} (hs : Convex ℝ s)
    (hf : ∀ y ∈ s, HasGradientAt f (f' y) y) {A : H →L[ℝ] H} {ε : ℝ} {x y : H} (hx : x ∈ s)
    (hA : ∀ z ∈ s, ‖f' z - f' x - A (z - x)‖ ≤ ε * ‖z - x‖) (hy : y ∈ s) :
    |f y - f x - ⟪f' x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2| ≤ ε / 2 * ‖y - x‖ ^ 2 := by
  set d := y - x
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ s := fun t ht ↦ hs.add_smul_sub_mem hx hy ht
  set φ : ℝ → ℝ := fun t ↦ f (x + t • d) - f x - t * ⟪f' x, d⟫_ℝ - t ^ 2 / 2 * ⟪A d, d⟫_ℝ
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (⟪f' (x + t • d) - f' x - A (t • d), d⟫_ℝ) t := fun t ht ↦ by
    have h1 := HasGradientAt.hasDerivAt_apply_add_smul (hf _ (hmem t ht))
    have h2 : HasDerivAt (fun t : ℝ ↦ t * ⟪f' x, d⟫_ℝ) ⟪f' x, d⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪f' x, d⟫_ℝ
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * ⟪A d, d⟫_ℝ) (t * ⟪A d, d⟫_ℝ) t := by
      convert ((hasDerivAt_pow 2 t).div_const 2).mul_const ⟪A d, d⟫_ℝ using 1
      push_cast
      ring
    convert ((h1.sub_const (f x)).sub h2).sub h3 using 1
    rw [map_smul, inner_sub_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := φ) (f' := fun t ↦ ⟪f' (x + t • d) - f' x - A (t • d), d⟫_ℝ)
    (B := fun t ↦ ε / 2 * t ^ 2 * ‖d‖ ^ 2) (B' := fun t ↦ ε * t * ‖d‖ ^ 2)
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ])
    (fun t ↦ by
      convert ((hasDerivAt_pow 2 t).const_mul (ε / 2)).mul_const (‖d‖ ^ 2) using 1
      push_cast
      ring)
    (fun t ht ↦ by
      have h := hA _ (hmem t (Ico_subset_Icc_self ht))
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h
      calc ‖⟪f' (x + t • d) - f' x - A (t • d), d⟫_ℝ‖
          ≤ ‖f' (x + t • d) - f' x - A (t • d)‖ * ‖d‖ := norm_inner_le_norm _ _
        _ ≤ ε * (t * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right h (norm_nonneg d)
        _ = ε * t * ‖d‖ ^ 2 := by ring)
    (right_mem_Icc.2 zero_le_one)
  simp only [φ, one_smul, one_mul, one_pow, Real.norm_eq_abs] at key
  rw [show x + d = y by simp [d]] at key
  convert key using 2 <;> ring

end Taylor

/-! ### Steepest descent with exact line searches near a nondegenerate minimizer -/

section ExactNonlinear

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H}

/-- **Rate of steepest descent with exact line searches near a nondegenerate minimizer**
[NW, Theorem 3.4][NW]: let `f` have the gradient `f'` near `x⋆`, `f' x⋆ = 0`, and let `f'` be
differentiable at `x⋆` with a symmetric derivative `A` (the Hessian `∇²f x⋆`) with
`m ‖z‖² ≤ ⟪A z, z⟫ ≤ M ‖z‖²`, `0 < m`. If the iterates converge to `x⋆` and, for all large `k`,
are at least as good as the line search along `-f' (x k)` over the steps `t ∈ [0, 1 / m]`, then
for every `r > (M - m) / (M + m)` `f (x (k + 1)) - f x⋆ ≤ r² (f (x k) - f x⋆)` for all large `k`.
NW state this for `f` twice continuously differentiable on `ℝⁿ`, exact (global) line searches,
`m = λ₁`, `M = λₙ` and `r < 1`, without proof. NW do not list `∇f x⋆ = 0`: there it follows, since
the limit of steepest descent with exact line searches is stationary when `∇f` is continuous;
here it is a hypothesis. Only steps up to `1 / m` matter, so `f` may be unbounded below away from
`x⋆`. The proof
compares the exact line search with the step `‖A e‖² / ⟪A (A e), A e⟫` of the quadratic model
`⟪A e, e⟫ / 2`, `e = x k - x⋆`, which contracts the model by `((M - m) / (M + m))²`
(`ConvexAnalysis.quadratic_sub_le_of_le_sub_smul`), and bounds the errors of the model by the
Taylor bound `ConvexAnalysis.abs_sub_sub_inner_sub_le`. -/
theorem steepestDescent_exact_eventually_sub_le {A : H →L[ℝ] H} {xs : H} {x : ℕ → H}
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hA : HasFDerivAt f' A xs)
    (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {m M : ℝ} (hm : 0 < m)
    (hmA : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (hAM : ∀ z, ⟪A z, z⟫_ℝ ≤ M * ‖z‖ ^ 2)
    (hxs : f' xs = 0) (hlim : Tendsto x atTop (𝓝 xs))
    (hx : ∀ᶠ k in atTop, ∀ t ∈ Icc 0 (1 / m), f (x (k + 1)) ≤ f (x k - t • f' (x k))) {r : ℝ}
    (hr : (M - m) / (M + m) < r) :
    ∀ᶠ k in atTop, f (x (k + 1)) - f xs ≤ r ^ 2 * (f (x k) - f xs) := by
  -- if `M < m`, the space is trivial
  rcases lt_or_ge M m with hMm | hmM
  · have h0 : ∀ z : H, z = 0 := fun z ↦ by
      have := (hmA z).trans (hAM z)
      have : ‖z‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖z‖]
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg z])
    refine Eventually.of_forall fun k ↦ ?_
    rw [h0 (x (k + 1)), h0 (x k), h0 xs]
    simp
  set ρ := (M - m) / (M + m)
  have hmM0 : 0 < M + m := by linarith
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) hmM0.le
  have hρr : ρ ^ 2 < r ^ 2 := by nlinarith
  set K := ‖A‖
  have hK : 0 ≤ K := norm_nonneg _
  set R := 1 + (K + 1) / m
  have hR : 1 ≤ R := by
    have : 0 ≤ (K + 1) / m := by positivity
    linarith
  set C₀ := K * (1 + K / m) / m + K / (2 * m ^ 2) + R ^ 2 / 2
  have hC₀ : 0 ≤ C₀ := by positivity
  set ε := min 1 ((r ^ 2 - ρ ^ 2) * m / (2 * C₀ + r ^ 2 + 1))
  have hε : 0 < ε := lt_min one_pos (div_pos (mul_pos (by linarith) hm) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεC : ε * (2 * C₀ + r ^ 2) ≤ (r ^ 2 - ρ ^ 2) * m := by
    have h := min_le_right 1 ((r ^ 2 - ρ ^ 2) * m / (2 * C₀ + r ^ 2 + 1))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1 hf
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_forall_norm_sub_sub_le_of_hasFDerivAt hA hε
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hs1 : Metric.ball xs δ ⊆ Metric.ball xs δ₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hs2 : Metric.ball xs δ ⊆ Metric.ball xs δ₂ := Metric.ball_subset_ball (min_le_right _ _)
  have hxs_mem : xs ∈ Metric.ball xs δ := Metric.mem_ball_self hδ
  have hT := fun {y : H} (hy : y ∈ Metric.ball xs δ) ↦
    abs_sub_sub_inner_sub_le (convex_ball xs δ) (fun y hy ↦ h₁ y (hs1 hy)) hxs_mem
      (fun z hz ↦ h₂ z (hs2 hz)) hy
  filter_upwards [hlim (Metric.ball_mem_nhds xs (div_pos hδ (by linarith : (0 : ℝ) < R))), hx]
    with k hk hxt
  have hk : ‖x k - xs‖ < δ / R := by rw [← dist_eq_norm]; exact hk
  set e := x k - xs
  have hE0 : 0 ≤ ‖e‖ := norm_nonneg e
  have hkδ : x k ∈ Metric.ball xs δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖e‖ ≤ R * ‖e‖ := le_mul_of_one_le_left hE0 hR
      _ < δ := by rwa [lt_div_iff₀ (by linarith), mul_comm] at hk
  -- the case `x k = x⋆`
  rcases eq_or_ne e 0 with he | he
  · have hxk : x k = xs := sub_eq_zero.1 he
    have := hxt 0 ⟨le_rfl, by positivity⟩
    rw [zero_smul, sub_zero, hxk] at this
    rw [hxk, sub_self, mul_zero]
    linarith
  have hE : 0 < ‖e‖ := norm_pos_iff.2 he
  -- the model gradient `h = A e`, the error `rg = f' (x k) - A e`
  set g := f' (x k)
  set h := A e
  set rg := g - h
  have hrg : ‖rg‖ ≤ ε * ‖e‖ := by
    have := h₂ (x k) (hs2 hkδ)
    rwa [hxs, sub_zero] at this
  have hh : ‖h‖ ≤ K * ‖e‖ := A.le_opNorm e
  have hh0 : h ≠ 0 := by
    intro h0
    have := mul_norm_le_norm_apply_of_mul_norm_sq_le hmA e
    rw [show A e = h from rfl, h0, norm_zero] at this
    nlinarith
  have hq : 0 < ⟪A h, h⟫_ℝ := (mul_pos hm (by positivity)).trans_le (hmA h)
  set t := ‖h‖ ^ 2 / ⟪A h, h⟫_ℝ
  have ht0 : 0 ≤ t := by positivity
  have htm : t * m ≤ 1 := by
    have := hmA h
    rw [div_mul_eq_mul_div, div_le_one hq]
    nlinarith
  have ht1 : t ≤ 1 / m := by rw [le_div_iff₀ hm]; exact htm
  -- the step of the quadratic model contracts it by `ρ²`
  set w := e - t • h
  have hw : ⟪A w, w⟫_ℝ ≤ ρ ^ 2 * ⟪A e, e⟫_ℝ := by
    have hq' := quadratic_sub_le_of_le_sub_smul (Q := A) (b := 0)
      (f := fun z ↦ ⟪A z, z⟫_ℝ / 2 - ⟪(0 : H), z⟫_ℝ) hAs (fun z ↦ rfl) hm hmA hAM (xs := 0)
      (map_zero A) (x := e) (x' := w) (fun t' _ ↦ by
        simpa only [sub_zero] using quadratic_le_sub_smul (Q := A) (b := 0)
          (f := fun z ↦ ⟪A z, z⟫_ℝ / 2 - ⟪(0 : H), z⟫_ℝ) hAs (fun z ↦ rfl) hm hmA e t')
    simp only [inner_zero_left, sub_zero, map_zero, inner_zero_right, zero_div] at hq'
    linarith
  have hwn : ‖w‖ ≤ (1 + K / m) * ‖e‖ := by
    calc ‖w‖ ≤ ‖e‖ + ‖t • h‖ := norm_sub_le _ _
      _ = ‖e‖ + t * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
      _ ≤ ‖e‖ + 1 / m * (K * ‖e‖) := by gcongr
      _ = (1 + K / m) * ‖e‖ := by ring
  -- the comparison point `y = x k - t g`
  set y := x k - t • g
  have hy : y - xs = w - t • rg := by
    simp only [y, w, rg, e, smul_sub]
    abel
  have hYn : ‖y - xs‖ ≤ R * ‖e‖ := by
    rw [hy]
    calc ‖w - t • rg‖ ≤ ‖w‖ + ‖t • rg‖ := norm_sub_le _ _
      _ = ‖w‖ + t * ‖rg‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
      _ ≤ (1 + K / m) * ‖e‖ + 1 / m * (1 * ‖e‖) := by
          gcongr
          exact hrg.trans (mul_le_mul_of_nonneg_right hε1 hE0)
      _ = R * ‖e‖ := by ring
  have hyδ : y ∈ Metric.ball xs δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hYn.trans_lt (by rwa [lt_div_iff₀ (by linarith), mul_comm] at hk)
  -- Taylor bounds at `x⋆`
  have hTy := hT hyδ
  have hTx := hT hkδ
  rw [hxs, inner_zero_left, sub_zero] at hTy hTx
  have hTy := (abs_le.1 hTy).2
  have hTx := (abs_le.1 hTx).1
  -- the quadratic form at `y - x⋆`
  have hexp : ⟪A (y - xs), y - xs⟫_ℝ =
      ⟪A w, w⟫_ℝ - 2 * t * ⟪A w, rg⟫_ℝ + t ^ 2 * ⟪A rg, rg⟫_ℝ := by
    have hsym : ⟪A rg, w⟫_ℝ = ⟪A w, rg⟫_ℝ := by
      rw [real_inner_comm]
      exact (hAs w rg).symm
    rw [hy, map_sub, map_smul]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hsym]
    ring
  have hb1 : -⟪A w, rg⟫_ℝ ≤ K * ‖w‖ * ‖rg‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm w) (norm_nonneg _)))
  have hb2 : ⟪A rg, rg⟫_ℝ ≤ K * ‖rg‖ ^ 2 := by
    rw [sq, ← mul_assoc]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm rg) (norm_nonneg _))
  have hT1 : t * (K * ‖w‖ * ‖rg‖) ≤ ε * (K * (1 + K / m) / m) * ‖e‖ ^ 2 := by
    calc t * (K * ‖w‖ * ‖rg‖) ≤ 1 / m * (K * ((1 + K / m) * ‖e‖) * (ε * ‖e‖)) := by gcongr
      _ = ε * (K * (1 + K / m) / m) * ‖e‖ ^ 2 := by ring
  have hT2 : t ^ 2 * (K * ‖rg‖ ^ 2) ≤ ε * (K / m ^ 2) * ‖e‖ ^ 2 := by
    calc t ^ 2 * (K * ‖rg‖ ^ 2) ≤ (1 / m) ^ 2 * (K * (ε * ‖e‖) ^ 2) := by gcongr
      _ = ε * ε * (K / m ^ 2) * ‖e‖ ^ 2 := by ring
      _ ≤ 1 * ε * (K / m ^ 2) * ‖e‖ ^ 2 := by gcongr
      _ = ε * (K / m ^ 2) * ‖e‖ ^ 2 := by ring
  have hT3 : ε * ‖y - xs‖ ^ 2 ≤ ε * R ^ 2 * ‖e‖ ^ 2 := by
    calc ε * ‖y - xs‖ ^ 2 ≤ ε * (R * ‖e‖) ^ 2 := by gcongr
      _ = ε * R ^ 2 * ‖e‖ ^ 2 := by ring
  have hstep : f (x (k + 1)) ≤ f y := hxt t ⟨ht0, ht1⟩
  have hae : m * ‖e‖ ^ 2 ≤ ⟪A e, e⟫_ℝ := hmA e
  have hupper : f (x (k + 1)) - f xs ≤ ρ ^ 2 * ⟪A e, e⟫_ℝ / 2 + ε * C₀ * ‖e‖ ^ 2 := by
    have h2t : 2 * t * -⟪A w, rg⟫_ℝ ≤ 2 * (t * (K * ‖w‖ * ‖rg‖)) := by
      nlinarith [mul_le_mul_of_nonneg_left hb1 ht0]
    have ht2 : t ^ 2 * ⟪A rg, rg⟫_ℝ ≤ t ^ 2 * (K * ‖rg‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hb2 (sq_nonneg t)
    have : ε * C₀ * ‖e‖ ^ 2 = ε * (K * (1 + K / m) / m) * ‖e‖ ^ 2 +
        ε * (K / m ^ 2) * ‖e‖ ^ 2 / 2 + ε * R ^ 2 * ‖e‖ ^ 2 / 2 := by
      simp only [C₀]
      field_simp
    rw [this]
    linarith
  have hlower : ⟪A e, e⟫_ℝ / 2 - ε / 2 * ‖e‖ ^ 2 ≤ f (x k) - f xs := by linarith
  have hfin : ρ ^ 2 * ⟪A e, e⟫_ℝ / 2 + ε * C₀ * ‖e‖ ^ 2 ≤
      r ^ 2 * (⟪A e, e⟫_ℝ / 2 - ε / 2 * ‖e‖ ^ 2) := by
    have h1 : (r ^ 2 - ρ ^ 2) * (m * ‖e‖ ^ 2) ≤ (r ^ 2 - ρ ^ 2) * ⟪A e, e⟫_ℝ :=
      mul_le_mul_of_nonneg_left hae (by linarith)
    have h2 : ε * (2 * C₀ + r ^ 2) * ‖e‖ ^ 2 ≤ (r ^ 2 - ρ ^ 2) * m * ‖e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hεC (sq_nonneg _)
    linear_combination (h1 + h2) / 2
  calc f (x (k + 1)) - f xs ≤ _ := hupper
    _ ≤ _ := hfin
    _ ≤ r ^ 2 * (f (x k) - f xs) := mul_le_mul_of_nonneg_left hlower (sq_nonneg r)

end ExactNonlinear

end ConvexAnalysis
