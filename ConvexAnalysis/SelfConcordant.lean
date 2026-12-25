/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.DampedNewton
public import ConvexAnalysis.Kantorovich
public import ConvexAnalysis.SymmetricTrilinear
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Self-concordant functions

A convex function `f` on an open convex set `D` that tends to `∞` at the boundary of `D` is
**self-concordant** with the constant `M` if its third derivative is bounded by its second one:
`|D³f(x)[u, u, u]| ≤ 2 M ⟪∇²f x u, u⟫^(3/2)` [Nesterov, Definition 5.1.1][Nesterov]. The condition
is invariant under affine maps. In the **local norm** `‖u‖_x = ⟪∇²f x u, u⟫^(1/2)`, the function is
close to its quadratic model on the Dikin ellipsoid `{y | ‖y - x‖_x < 1 / M}`, which lies in the
domain. Newton's method for these functions is in `SelfConcordantNewton.lean`.

## Main definitions

* `ConvexAnalysis.localNorm A u`: the local norm `√⟪A u, u⟫` of a positive semidefinite operator.
* `ConvexAnalysis.scOmega`, `ConvexAnalysis.scOmegaStar`: `ω t = t - log (1 + t)` and its conjugate
  `ω⋆ τ = -τ - log (1 - τ)`.
* `ConvexAnalysis.IsSelfConcordantOn D M f f' A T`: `f` is self-concordant on `D` with the constant
  `M`, the gradient `f'`, the Hessian `A` and the third derivative `T`.

## Main statements

For a self-concordant function, with `r = ‖y - x‖_x`:
* `ConvexAnalysis.IsSelfConcordantOn.abs_inner_third_le`: **the bound on the third derivative for
  three different arguments**, [Nesterov, Lemma 5.1.2][Nesterov].
* `ConvexAnalysis.IsSelfConcordantOn.localNorm_le_mul_one_add`: `r ≤ ‖y - x‖_y (1 + M r)`; it
  contains (5.1.9) and (5.1.10) of [Nesterov, Theorem 5.1.5][Nesterov].
* `ConvexAnalysis.IsSelfConcordantOn.mem_of_localNorm_lt`: **the Dikin ellipsoid lies in the
  domain**, [Nesterov, Theorem 5.1.5][Nesterov].
* `ConvexAnalysis.IsSelfConcordantOn.add_smul_mem_of_inner_eq_zero`: degenerate Hessians only occur
  on domains with lines, [Nesterov, Theorem 5.1.6][Nesterov].
* `ConvexAnalysis.IsSelfConcordantOn.hessian_comparison`: **the Hessians at `x` and `y`** differ by
  the factor `(1 - M r)²` at most, [Nesterov, Theorem 5.1.7][Nesterov], with the dual forms
  `ConvexAnalysis.IsSelfConcordantOn.dual_localNorm_le_div` and
  `ConvexAnalysis.IsSelfConcordantOn.mul_dual_localNorm_le`.
* `ConvexAnalysis.IsSelfConcordantOn.exists_hessian_le_mul`: any two Hessians on the domain are
  comparable; so coercivity at one point gives coercivity everywhere
  (`ConvexAnalysis.IsSelfConcordantOn.exists_coercive`) and Newton directions exist everywhere
  (`ConvexAnalysis.IsSelfConcordantOn.exists_apply_eq`).
* `ConvexAnalysis.IsSelfConcordantOn.sq_div_one_add_le_inner`,
  `ConvexAnalysis.IsSelfConcordantOn.add_scOmega_le`: **lower bounds** (5.1.13), (5.1.14),
  [Nesterov, Theorem 5.1.8][Nesterov].
* `ConvexAnalysis.IsSelfConcordantOn.inner_le_sq_div_one_sub`,
  `ConvexAnalysis.IsSelfConcordantOn.le_add_scOmegaStar`: **upper bounds** (5.1.15), (5.1.16),
  [Nesterov, Theorem 5.1.9][Nesterov].

Closure rules and examples:
* `ConvexAnalysis.IsSelfConcordantOn.add`, `ConvexAnalysis.IsSelfConcordantOn.sum`,
  `ConvexAnalysis.IsSelfConcordantOn.const_mul`,
  `ConvexAnalysis.IsSelfConcordantOn.add_inner`, `ConvexAnalysis.IsSelfConcordantOn.add_quadratic`,
  `ConvexAnalysis.IsSelfConcordantOn.comp_affine`: sums, multiples, quadratic terms, affine maps,
  [Nesterov, Theorems 5.1.1, 5.1.2, Corollaries 5.1.2, 5.1.3][Nesterov].
* `ConvexAnalysis.IsSelfConcordantOn.neg_log_sub`,
  `ConvexAnalysis.IsSelfConcordantOn.sq_inner_neg_log_sub_le`: `-log (β - f)`,
  [Nesterov, Theorem 5.1.4][Nesterov].
* `ConvexAnalysis.isSelfConcordantOn_neg_log`,
  `ConvexAnalysis.isSelfConcordantOn_neg_log_sub_inner`,
  `ConvexAnalysis.isSelfConcordantOn_neg_log_sub_quadratic`,
  `ConvexAnalysis.isSelfConcordantOn_quadratic`,
  `ConvexAnalysis.isSelfConcordantOn_of_strongly_convex`: [Nesterov, Example 5.1.1][Nesterov].

## Implementation notes

`H` is a real Hilbert space; the derivatives are given as data `f' : H → H`, `A : H → H →L[ℝ] H`,
`T : H → H →L[ℝ] H →L[ℝ] H` with their `HasFDerivAt` statements on `D`, as elsewhere in the library.
Nesterov asks for three continuous derivatives; continuity of the third is not needed. The bound is
squared, `⟪T x u u, u⟫² ≤ 4 M² ⟪A x u, u⟫³`, which avoids real powers. Nesterov's hypothesis that
`f` is a closed function is stated as `f y → ∞` for `y → z` in `D`, for every boundary point `z` of
`D`; for a convex function on an open domain this is equivalent, and [Nesterov, Theorem
5.1.3][Nesterov] is one direction of it.

[Nesterov, Lemma 5.1.2][Nesterov] is stated in the book without proof; the proof is in
`SymmetricTrilinear.lean`. It is used for the comparison of Hessians and what rests on it, not for
the bounds (5.1.9), (5.1.10) and (5.1.13)–(5.1.16), which concern one direction. [Nesterov,
Corollary 5.1.1][Nesterov], also without proof in the book, is the case `v = w` of
`ConvexAnalysis.IsSelfConcordantOn.abs_inner_third_le`. All integrations are replaced by the
monotonicity of functions of one variable, and the averaged Hessian of [Nesterov, Corollary
5.1.5][Nesterov] by the bilinear bound
`ConvexAnalysis.IsSelfConcordantOn.abs_inner_gradient_sub_le`. In the degenerate case
`‖y - x‖_x = 0`, `ε` is added to the quadratic form `⟪A (x + t d) d, d⟫`, not to `f`.

For new functions, `ConvexAnalysis.IsSelfConcordantOn.of_hasDerivAt` asks for the third derivative
only along lines, and takes `T = fderiv ℝ A`.

Left out: the converse of Lemma 5.1.2 (the bound for three arguments contains the definition), the
functions of Example 5.1.1 (5) (`x² / 2 + (x^(-p) - 1) / p`, and `e^x`, `x^(-p)`, `|x|^p`, which are
not self-concordant), Example 5.1.2 (the condition `λ < 1 / M` is sharp), the characterization of
self-concordance by the inequalities (Theorem 5.1.10), and partial minimization (Theorem 5.1.11).
Generalized self-concordant functions ([Bach2010][Bach2010], [SunTranDinh2019][SunTranDinh2019]),
with bounds of a different homogeneity, are used in `LogisticRegression.lean`.

Mathlib has no self-concordant functions, and no open pull request proposes them (searched on
2026-12-25 for self-concordant and interior point). ReasBook has a formalization of Nesterov's
Section 5.1 with `iteratedFDeriv` on finite-dimensional spaces, without closedness in the
definition; nothing is adapted.

## References

* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Sections 5.1.3 and 5.1.4.

## Tags

self-concordant function, local norm, Dikin ellipsoid, logarithmic barrier, Hessian
-/

@[expose] public section

open Set Filter Topology Real
open scoped InnerProductSpace InnerProduct

namespace ConvexAnalysis

/-! ### The local norm of a positive semidefinite operator -/

section LocalNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A B : H →L[ℝ] H} {c : ℝ}

/-- The **local norm** `‖u‖_A = √⟪A u, u⟫` of a positive semidefinite operator `A`; for the Hessian
`A = ∇²f x` this is Nesterov's `‖u‖_x`. The dual norm of `g` is written without an inverse: if
`A p = g`, then `‖g‖*_A = ⟪g, A⁻¹ g⟫^(1/2) = ‖p‖_A`. -/
noncomputable def localNorm (A : H →L[ℝ] H) (u : H) : ℝ := √⟪A u, u⟫_ℝ

/-- The local norm is nonnegative. -/
theorem localNorm_nonneg (A : H →L[ℝ] H) (u : H) : 0 ≤ localNorm A u := sqrt_nonneg _

/-- The square of the local norm is `⟪A u, u⟫` if this is nonnegative. -/
theorem sq_localNorm {u : H} (h : 0 ≤ ⟪A u, u⟫_ℝ) : localNorm A u ^ 2 = ⟪A u, u⟫_ℝ := sq_sqrt h

/-- The local norm of `0` is `0`. -/
@[simp]
theorem localNorm_zero (A : H →L[ℝ] H) : localNorm A 0 = 0 := by simp [localNorm]

/-- The local norm is absolutely homogeneous. -/
theorem localNorm_smul (A : H →L[ℝ] H) (c : ℝ) (u : H) :
    localNorm A (c • u) = |c| * localNorm A u := by
  rw [localNorm, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    sqrt_mul (mul_self_nonneg c), sqrt_mul_self_eq_abs, localNorm]

/-- The local norm is even. -/
@[simp]
theorem localNorm_neg (A : H →L[ℝ] H) (u : H) : localNorm A (-u) = localNorm A u := by
  simp [localNorm]

/-- The local norm of a difference is symmetric. -/
theorem localNorm_sub_comm (A : H →L[ℝ] H) (u v : H) :
    localNorm A (u - v) = localNorm A (v - u) := by
  rw [← localNorm_neg, neg_sub]

/-- The **Cauchy–Schwarz inequality for the local norm**: `|⟪A u, v⟫| ≤ ‖u‖_A ‖v‖_A`. With
`A p = g` it reads `|⟪g, v⟫| ≤ ‖g‖*_A ‖v‖_A`. -/
theorem abs_inner_le_localNorm_mul (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (h0 : ∀ u, 0 ≤ ⟪A u, u⟫_ℝ)
    (u v : H) : |⟪A u, v⟫_ℝ| ≤ localNorm A u * localNorm A v := by
  rw [localNorm, localNorm, ← sqrt_mul (h0 u)]
  exact abs_le_sqrt (inner_map_sq_le_mul hA h0 u v)

/-- The triangle inequality for the local norm. -/
theorem localNorm_add_le (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (h0 : ∀ u, 0 ≤ ⟪A u, u⟫_ℝ)
    (u v : H) : localNorm A (u + v) ≤ localNorm A u + localNorm A v := by
  have h1 := (abs_le.1 (abs_inner_le_localNorm_mul hA h0 u v)).2
  have h2 : ⟪A v, u⟫_ℝ = ⟪A u, v⟫_ℝ := (hA v u).trans (real_inner_comm _ _)
  have := localNorm_nonneg A u
  have := localNorm_nonneg A v
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [sq_localNorm (h0 _), map_add, inner_add_left, inner_add_right, inner_add_right, h2, add_sq,
    sq_localNorm (h0 u), sq_localNorm (h0 v)]
  linarith

/-- The length of the step `-(1 + ξ)⁻¹ p` in the local norm. -/
theorem localNorm_step (A : H →L[ℝ] H) (x p : H) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    localNorm A (x - (1 + ξ)⁻¹ • p - x) = localNorm A p / (1 + ξ) := by
  rw [sub_sub_cancel_left, localNorm_neg, localNorm_smul, abs_of_pos (by positivity),
    inv_mul_eq_div]

/-- The triangle inequality for a difference. -/
theorem localNorm_sub_le (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (h0 : ∀ u, 0 ≤ ⟪A u, u⟫_ℝ)
    (u v : H) : localNorm A (u - v) ≤ localNorm A u + localNorm A v := by
  simpa [sub_eq_add_neg] using localNorm_add_le hA h0 u (-v)

/-- **The dual norm is well defined**: `‖p‖_A` depends only on `A p`. -/
theorem localNorm_eq_of_apply_eq (hA : (A : H →ₗ[ℝ] H).IsSymmetric) {p q : H} (h : A p = A q) :
    localNorm A p = localNorm A q := by
  have h1 : ⟪A q, p⟫_ℝ = ⟪A q, q⟫_ℝ := (hA q p).trans (by
    rw [ContinuousLinearMap.coe_coe, h, real_inner_comm])
  rw [localNorm, localNorm, h, h1]

/-- An operator inequality `B ≤ c² A` on the diagonal gives `‖u‖_B ≤ c ‖u‖_A`. -/
theorem localNorm_le_mul_of_inner_le (hc : 0 ≤ c) {u : H}
    (h : ⟪B u, u⟫_ℝ ≤ c ^ 2 * ⟪A u, u⟫_ℝ) : localNorm B u ≤ c * localNorm A u := by
  have := sqrt_le_sqrt h
  rwa [sqrt_mul (sq_nonneg c), sqrt_sq hc] at this

/-- **Dual form of an operator inequality**: if `A ≤ c² B` and `A p = g = B q`, then
`‖g‖*_B ≤ c ‖g‖*_A`, that is `‖q‖_B ≤ c ‖p‖_A`. -/
theorem localNorm_le_mul_of_apply_eq (hA : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hA0 : ∀ u, 0 ≤ ⟪A u, u⟫_ℝ) (hB0 : ∀ u, 0 ≤ ⟪B u, u⟫_ℝ) (hc : 0 ≤ c)
    (h : ∀ u, ⟪A u, u⟫_ℝ ≤ c ^ 2 * ⟪B u, u⟫_ℝ) {p q : H} (hpq : A p = B q) :
    localNorm B q ≤ c * localNorm A p := by
  rcases (localNorm_nonneg B q).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hc (localNorm_nonneg _ _)
  have h1 := (abs_le.1 (abs_inner_le_localNorm_mul hA hA0 p q)).2
  rw [hpq, ← sq_localNorm (hB0 q)] at h1
  have h2 := mul_le_mul_of_nonneg_left (localNorm_le_mul_of_inner_le hc (h q))
    (localNorm_nonneg A p)
  nlinarith

end LocalNorm

/-! ### The functions `ω` and `ω⋆` -/

section Omega

/-- The function `ω t = t - log (1 + t)` of [Nesterov, Theorem 5.1.8][Nesterov]. -/
noncomputable def scOmega (t : ℝ) : ℝ := t - log (1 + t)

/-- The function `ω⋆ τ = -τ - log (1 - τ)` of [Nesterov, Theorem 5.1.9][Nesterov], the conjugate of
`ω` (`ConvexAnalysis.mul_le_scOmega_add_scOmegaStar`). -/
noncomputable def scOmegaStar (τ : ℝ) : ℝ := -τ - log (1 - τ)

/-- `ω 0 = 0`. -/
@[simp]
theorem scOmega_zero : scOmega 0 = 0 := by simp [scOmega]

/-- `ω⋆ 0 = 0`. -/
@[simp]
theorem scOmegaStar_zero : scOmegaStar 0 = 0 := by simp [scOmegaStar]

/-- `ω' t = t / (1 + t)` for `t ≥ 0`. -/
theorem hasDerivAt_scOmega {t : ℝ} (ht : 0 ≤ t) : HasDerivAt scOmega (t / (1 + t)) t := by
  have h := (hasDerivAt_id t).sub (((hasDerivAt_id t).const_add 1).log
    (by simp only [id]; positivity))
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- `ω⋆' τ = τ / (1 - τ)` for `τ < 1`. -/
theorem hasDerivAt_scOmegaStar {τ : ℝ} (hτ : τ < 1) :
    HasDerivAt scOmegaStar (τ / (1 - τ)) τ := by
  have h1 : 1 - τ ≠ 0 := by linarith
  have h := (hasDerivAt_id τ).neg.sub (((hasDerivAt_id τ).const_sub 1).log h1)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- A function on `[0, b)` with `h 0 = 0` and nonnegative derivative is nonnegative. -/
private theorem nonneg_of_deriv {h h' : ℝ → ℝ} (h0 : h 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt h (h' s) s) (hn : ∀ s ∈ Icc 0 t, 0 ≤ h' s) : 0 ≤ h t := by
  have : MonotoneOn h (Icc 0 t) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ hn s (interior_subset hs)
  simpa [h0] using this (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht

/-- The second lower bound in [Nesterov, (5.1.23)][Nesterov]: `t² / (2 (1 + 2 t / 3)) ≤ ω t`. -/
theorem sq_div_le_scOmega {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / (2 * (1 + 2 / 3 * t)) ≤ scOmega t := by
  rw [← sub_nonneg]
  refine nonneg_of_deriv (h := fun t ↦ scOmega t - t ^ 2 / (2 * (1 + 2 / 3 * t)))
    (h' := fun s ↦ s / (1 + s) - (2 * s * (2 * (1 + 2 / 3 * s)) - s ^ 2 * (4 / 3)) /
      (2 * (1 + 2 / 3 * s)) ^ 2) (by simp) ht (fun s hs ↦ ?_) fun s hs ↦ ?_
  · have hs0 := hs.1
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (1 + 2 / 3 * s)) (4 / 3) s := by
      refine ((((hasDerivAt_id s).const_mul (2 / 3 : ℝ)).const_add 1).const_mul 2).congr_deriv ?_
      norm_num
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    exact (hasDerivAt_scOmega hs0).sub (h2.div h1 (by positivity))
  · have hs0 := hs.1
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_nonneg hs0 3]

/-- The first lower bound in [Nesterov, (5.1.23)][Nesterov]: `t² / (2 (1 + t)) ≤ ω t`. -/
theorem sq_div_le_scOmega' {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / (2 * (1 + t)) ≤ scOmega t := by
  refine le_trans ?_ (sq_div_le_scOmega ht)
  gcongr
  linarith

/-- `ω` is nonnegative on `[0, ∞)`. -/
theorem scOmega_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ scOmega t :=
  le_trans (by positivity) (sq_div_le_scOmega ht)

/-- `ω` is positive on `(0, ∞)`. -/
theorem scOmega_pos {t : ℝ} (ht : 0 < t) : 0 < scOmega t :=
  lt_of_lt_of_le (by positivity) (sq_div_le_scOmega ht.le)

/-- `ω` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_scOmega : StrictMonoOn scOmega (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t ↦ t / (1 + t)) (convex_Ici 0)
    (fun s hs ↦ (hasDerivAt_scOmega hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_scOmega (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
  rw [interior_Ici] at hs
  have : 0 < s := hs
  positivity

/-- The upper bound in [Nesterov, (5.1.23)][Nesterov]: `ω t ≤ t² / (2 + t)`. -/
theorem scOmega_le_sq_div {t : ℝ} (ht : 0 ≤ t) : scOmega t ≤ t ^ 2 / (2 + t) := by
  rw [← sub_nonneg]
  refine nonneg_of_deriv (h := fun t ↦ t ^ 2 / (2 + t) - scOmega t)
    (h' := fun s ↦ (2 * s * (2 + s) - s ^ 2 * 1) / (2 + s) ^ 2 - s / (1 + s))
    (by simp) ht (fun s hs ↦ ?_) fun s hs ↦ ?_
  · have hs0 := hs.1
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    exact (h2.div ((hasDerivAt_id s).const_add 2) (by simp only [id]; positivity)).sub
      (hasDerivAt_scOmega hs0)
  · have hs0 := hs.1
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_nonneg hs0 3, sq_nonneg s]

/-- The lower bound in [Nesterov, (5.1.24)][Nesterov]: `τ² / (2 - τ) ≤ ω⋆ τ` on `[0, 1)`. -/
theorem sq_div_le_scOmegaStar {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    τ ^ 2 / (2 - τ) ≤ scOmegaStar τ := by
  rw [← sub_nonneg]
  refine nonneg_of_deriv (h := fun t ↦ scOmegaStar t - t ^ 2 / (2 - t))
    (h' := fun s ↦ s / (1 - s) - (2 * s * (2 - s) - s ^ 2 * (-1)) / (2 - s) ^ 2)
    (by simp) h0 (fun s hs ↦ ?_) fun s hs ↦ ?_
  · have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have h3 : (2 : ℝ) - s ≠ 0 := by linarith [hs.2]
    exact (hasDerivAt_scOmegaStar (hs.2.trans_lt h1)).sub
      (h2.div ((hasDerivAt_id s).const_sub 2) h3)
  · have hs0 := hs.1
    have hs1 := hs.2.trans_lt h1
    rw [sub_nonneg, div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith [pow_nonneg hs0 3, sq_nonneg s]

/-- The upper bound in [Nesterov, (5.1.24)][Nesterov]: `ω⋆ τ ≤ τ² / (2 (1 - τ))` on `[0, 1)`. -/
theorem scOmegaStar_le_sq_div {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    scOmegaStar τ ≤ τ ^ 2 / (2 * (1 - τ)) := by
  rw [← sub_nonneg]
  refine nonneg_of_deriv (h := fun t ↦ t ^ 2 / (2 * (1 - t)) - scOmegaStar t)
    (h' := fun s ↦ (2 * s * (2 * (1 - s)) - s ^ 2 * (2 * -1)) / (2 * (1 - s)) ^ 2 - s / (1 - s))
    (by simp) h0 (fun s hs ↦ ?_) fun s hs ↦ ?_
  · have hs1 := hs.2.trans_lt h1
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    exact (h2.div (((hasDerivAt_id s).const_sub 1).const_mul 2)
      (by simp only [id]; linarith)).sub (hasDerivAt_scOmegaStar hs1)
  · have hs0 := hs.1
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    rw [sub_nonneg, div_le_div_iff₀ hs1 (by positivity)]
    nlinarith [mul_nonneg (pow_nonneg hs0 3) hs1.le]

/-- `ω⋆` is nonnegative on `[0, 1)`. -/
theorem scOmegaStar_nonneg {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) : 0 ≤ scOmegaStar τ :=
  le_trans (div_nonneg (sq_nonneg _) (by linarith)) (sq_div_le_scOmegaStar h0 h1)

/-- `ω⋆` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_scOmegaStar : StrictMonoOn scOmegaStar (Ico 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t ↦ t / (1 - t)) (convex_Ico 0 1)
    (fun s hs ↦ (hasDerivAt_scOmegaStar hs.2).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_scOmegaStar (interior_subset hs).2).hasDerivWithinAt) fun s hs ↦ ?_
  rw [interior_Ico] at hs
  exact div_pos hs.1 (by linarith [hs.2])

/-- The **Fenchel–Young inequality** for `ω` and `ω⋆`, [Nesterov, Lemma 5.1.4][Nesterov]:
`τ t ≤ ω t + ω⋆ τ`. -/
theorem mul_le_scOmega_add_scOmegaStar {t τ : ℝ} (ht : 0 ≤ t) (hτ : τ < 1) :
    τ * t ≤ scOmega t + scOmegaStar τ := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 - τ := by linarith
  have := log_le_sub_one_of_pos (mul_pos h1 h2)
  rw [log_mul h1.ne' h2.ne'] at this
  rw [scOmega, scOmegaStar]
  linarith

/-- Equality in the Fenchel–Young inequality at `τ = ω' t = t / (1 + t)`,
[Nesterov, Lemma 5.1.4][Nesterov]: `ω t = t ω' t - ω⋆ (ω' t)`. -/
theorem scOmegaStar_div_one_add {t : ℝ} (ht : 0 ≤ t) :
    scOmegaStar (t / (1 + t)) = t / (1 + t) * t - scOmega t := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 1 - t / (1 + t) = (1 + t)⁻¹ := by field_simp; ring
  rw [scOmega, scOmegaStar, h2, log_inv]
  field_simp
  ring

/-- Equality in the Fenchel–Young inequality at `t = ω⋆' τ = τ / (1 - τ)`,
[Nesterov, Lemma 5.1.4][Nesterov]: `ω⋆ τ = τ ω⋆' τ - ω (ω⋆' τ)`. -/
theorem scOmega_div_one_sub {τ : ℝ} (hτ : τ < 1) :
    scOmega (τ / (1 - τ)) = τ * (τ / (1 - τ)) - scOmegaStar τ := by
  have h1 : 0 < 1 - τ := by linarith
  have h2 : 1 + τ / (1 - τ) = (1 - τ)⁻¹ := by field_simp; ring
  rw [scOmega, scOmegaStar, h2, log_inv]
  field_simp
  ring

/-- `ω t = max_{0 ≤ τ < 1} (τ t - ω⋆ τ)`, [Nesterov, Lemma 5.1.4][Nesterov]. -/
theorem isGreatest_scOmega {t : ℝ} (ht : 0 ≤ t) :
    IsGreatest ((fun τ ↦ τ * t - scOmegaStar τ) '' Ico 0 1) (scOmega t) := by
  refine ⟨⟨t / (1 + t), ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, ?_⟩, ?_⟩
  · simp [scOmegaStar_div_one_add ht]
  · rintro _ ⟨τ, hτ, rfl⟩
    have := mul_le_scOmega_add_scOmegaStar ht hτ.2
    simp only
    linarith

/-- `ω⋆ τ = max_{t ≥ 0} (t τ - ω t)`, [Nesterov, Lemma 5.1.4][Nesterov]. -/
theorem isGreatest_scOmegaStar {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    IsGreatest ((fun t ↦ t * τ - scOmega t) '' Ici 0) (scOmegaStar τ) := by
  refine ⟨⟨τ / (1 - τ), div_nonneg h0 (by linarith), ?_⟩, ?_⟩
  · simp only [scOmega_div_one_sub h1]
    ring
  · rintro _ ⟨t, ht, rfl⟩
    have := mul_le_scOmega_add_scOmegaStar ht h1
    simp only
    linarith

end Omega

/-- The derivative of the integrated Hessian bound `t a / (1 + t b)`. -/
private theorem hasDerivAt_mul_div_one_add {a b t : ℝ} (h : 1 + t * b ≠ 0) :
    HasDerivAt (fun t ↦ t * a / (1 + t * b)) (a / (1 + t * b) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * a) a t := by simpa using (hasDerivAt_id t).mul_const a
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t * b) b t := by
    simpa using ((hasDerivAt_id t).mul_const b).const_add 1
  refine (h1.div h2 h).congr_deriv ?_
  field_simp
  ring

/-! ### Self-concordant functions -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `f` is **self-concordant** on the open convex set `D` with the constant `M ≥ 0`
[Nesterov, Definition 5.1.1][Nesterov]: `f` has the gradient `f'`, the positive semidefinite Hessian
`A` and the third derivative `T` on `D`, `|⟪T x u u, u⟫| ≤ 2 M ⟪A x u, u⟫^(3/2)` (stated squared),
and `f` tends to `∞` at the boundary of `D` (`f` is a closed function). For `M = 1` the function is
called standard self-concordant. -/
structure IsSelfConcordantOn (D : Set H) (M : ℝ) (f : H → ℝ) (f' : H → H) (A : H → H →L[ℝ] H)
    (T : H → H →L[ℝ] H →L[ℝ] H) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen D
  /-- The domain is convex. -/
  convex : Convex ℝ D
  /-- The constant is nonnegative. -/
  const_nonneg : 0 ≤ M
  /-- `f'` is the gradient. -/
  hasGradientAt : ∀ x ∈ D, HasGradientAt f (f' x) x
  /-- `A` is the Hessian. -/
  hasFDerivAt_gradient : ∀ x ∈ D, HasFDerivAt f' (A x) x
  /-- `T` is the third derivative. -/
  hasFDerivAt_hessian : ∀ x ∈ D, HasFDerivAt A (T x) x
  /-- The Hessian is positive semidefinite. -/
  inner_nonneg : ∀ x ∈ D, ∀ u, 0 ≤ ⟪A x u, u⟫_ℝ
  /-- The third derivative is bounded by the Hessian. -/
  sq_inner_le : ∀ x ∈ D, ∀ u, ⟪T x u u, u⟫_ℝ ^ 2 ≤ 4 * M ^ 2 * ⟪A x u, u⟫_ℝ ^ 3
  /-- `f` tends to `∞` at the boundary of the domain. -/
  tendsto_atTop : ∀ z ∈ frontier D, Tendsto f (𝓝[D] z) atTop

namespace IsSelfConcordantOn

variable {D : Set H} {M : ℝ} {f : H → ℝ} {f' : H → H} {A : H → H →L[ℝ] H}
  {T : H → H →L[ℝ] H →L[ℝ] H} {x y z u v w p q g : H}

/-- The Hessian is symmetric. -/
theorem isSymmetric (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) :
    (A x : H →ₗ[ℝ] H).IsSymmetric :=
  isSymmetric_of_hasFDerivAt_gradient
    ((hf.isOpen.eventually_mem hx).mono hf.hasGradientAt) (hf.hasFDerivAt_gradient x hx)

/-- The third derivative is symmetric in its first two arguments. -/
theorem third_apply_comm (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (u v : H) :
    T x u v = T x v u :=
  second_derivative_symmetric_of_eventually
    ((hf.isOpen.eventually_mem hx).mono hf.hasFDerivAt_gradient) (hf.hasFDerivAt_hessian x hx) u v

/-- The derivative of `t ↦ ⟪A (x + t d) v, w⟫` is `⟪T (x + t d) d v, w⟫`. -/
theorem hasDerivAt_inner_hessian (hf : IsSelfConcordantOn D M f f' A T) {d : H} {t : ℝ}
    (hx : x + t • d ∈ D) (v w : H) :
    HasDerivAt (fun s : ℝ ↦ ⟪A (x + s • d) v, w⟫_ℝ) ⟪T (x + t • d) d v, w⟫_ℝ t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have h2 := (hf.hasFDerivAt_hessian _ hx).comp_hasDerivAt t h1
  have h3 := ((innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ H v)).hasFDerivAt.comp_hasDerivAt t h2
  have e : ∀ B : H →L[ℝ] H, ((innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ H v)) B = ⟪B v, w⟫_ℝ :=
    fun B ↦ real_inner_comm _ _
  rw [e] at h3
  exact h3.congr_of_eventuallyEq (.of_forall fun s ↦ (e _).symm)

/-- The form `⟪T x u v, w⟫` is symmetric in its last two arguments. -/
theorem inner_third_comm (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (u v w : H) :
    ⟪T x u v, w⟫_ℝ = ⟪T x u w, v⟫_ℝ := by
  have h0 : x + (0 : ℝ) • u ∈ D := by simpa using hx
  have h1 := hf.hasDerivAt_inner_hessian h0 v w
  have h2 := hf.hasDerivAt_inner_hessian h0 w v
  have hc : ContinuousAt (fun s : ℝ ↦ x + s • u) 0 := by fun_prop
  have h3 : (fun s : ℝ ↦ ⟪A (x + s • u) v, w⟫_ℝ) =ᶠ[𝓝 0] fun s ↦ ⟪A (x + s • u) w, v⟫_ℝ := by
    filter_upwards [hc.eventually (hf.isOpen.mem_nhds h0)] with s hs
    exact (hf.isSymmetric hs v w).trans (real_inner_comm _ _)
  simpa using h1.unique (h2.congr_of_eventuallyEq h3)

/-- The bound on the third derivative along one direction, without squares:
`|⟪T x u u, u⟫| ≤ 2 M ‖u‖_x³`, [Nesterov, Definition 5.1.1][Nesterov]. -/
theorem abs_inner_third_self_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (u : H) :
    |⟪T x u u, u⟫_ℝ| ≤ 2 * M * localNorm (A x) u ^ 3 := by
  have hM := hf.const_nonneg
  have h0 := localNorm_nonneg (A x) u
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have := hf.sq_inner_le x hx u
  rw [← sq_localNorm (hf.inner_nonneg x hx u)] at this
  linarith

/-- **The bound on the third derivative for three arguments** [Nesterov, Lemma 5.1.2][Nesterov]:
`|⟪T x u v, w⟫| ≤ 2 M ‖u‖_x ‖v‖_x ‖w‖_x`. -/
theorem abs_inner_third_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (u v w : H) :
    |⟪T x u v, w⟫_ℝ| ≤
      2 * M * localNorm (A x) u * localNorm (A x) v * localNorm (A x) w := by
  let S : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
    ((ContinuousLinearMap.coeLM ℝ).comp (T x : H →ₗ[ℝ] H →L[ℝ] H)).compr₂ (innerₗ H)
  have hS : ∀ u v w, S u v w = ⟪T x u v, w⟫_ℝ := fun _ _ _ ↦ rfl
  have hM := hf.const_nonneg
  exact abs_trilinear_le (T := S) (B := (innerₗ H).comp (A x : H →ₗ[ℝ] H)) (K := 2 * M)
    (fun u v w ↦ by rw [hS, hS, hf.third_apply_comm hx]) (fun u v w ↦ hf.inner_third_comm hx u v w)
    (fun u v ↦ (hf.isSymmetric hx u v).trans (real_inner_comm _ _)) (hf.inner_nonneg x hx)
    (by positivity) (hf.abs_inner_third_self_le hx) u v w

/-- The local norm of the direction along a segment, [Nesterov, Lemma 5.1.3][Nesterov] and the first
half of the proof of [Nesterov, Theorem 5.1.5][Nesterov]: `‖y - x‖_x ≤ ‖y - x‖_y (1 + M ‖y - x‖_x)`.
As the statement is symmetric in `x` and `y`, it contains both (5.1.9) and (5.1.10). -/
theorem localNorm_le_mul_one_add (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hy : y ∈ D) :
    localNorm (A x) (y - x) ≤ localNorm (A y) (y - x) * (1 + M * localNorm (A x) (y - x)) := by
  have hM := hf.const_nonneg
  set d := y - x with hd
  set ψ : ℝ → ℝ := fun t ↦ ⟪A (x + t • d) d, d⟫_ℝ
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ D := fun t ht ↦ hf.convex.add_smul_sub_mem hx hy ht
  have hψ0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ψ t := fun t ht ↦ hf.inner_nonneg _ (hz t ht) d
  have hψx : ψ 0 = ⟪A x d, d⟫_ℝ := by simp [ψ]
  have hψy : ψ 1 = ⟪A y d, d⟫_ℝ := by simp [ψ, d]
  have key : ∀ ε : ℝ, 0 < ε → √(ψ 0 + ε) ≤ √(ψ 1 + ε) * (1 + M * √(ψ 0 + ε)) := by
    intro ε hε
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ψ t + ε := fun t ht ↦ by linarith [hψ0 t ht]
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ (√(ψ t + ε))⁻¹)
        (-(⟪T (x + t • d) d d, d⟫_ℝ / (2 * √(ψ t + ε))) / √(ψ t + ε) ^ 2) (Icc 0 1) t :=
      fun t ht ↦ ((((hf.hasDerivAt_inner_hessian (hz t ht) d d).add_const ε).sqrt
        (hpos t ht).ne').inv (sqrt_pos.2 (hpos t ht)).ne').hasDerivWithinAt
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' hder (C := M) fun t ht' ↦ by
      have ht := Ico_subset_Icc_self ht'
      have hs := sqrt_pos.2 (hpos t ht)
      have h2 := hf.abs_inner_third_self_le (hz t ht) d
      have h3 : localNorm (A (x + t • d)) d ≤ √(ψ t + ε) := sqrt_le_sqrt (by simp [ψ, hε.le])
      have h4 := localNorm_nonneg (A (x + t • d)) d
      rw [norm_eq_abs, abs_div, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * √(ψ t + ε)),
        abs_of_pos (by positivity : 0 < √(ψ t + ε) ^ 2), div_div, div_le_iff₀ (by positivity)]
      calc _ ≤ 2 * M * localNorm (A (x + t • d)) d ^ 3 := h2
        _ ≤ 2 * M * √(ψ t + ε) ^ 3 := by gcongr
        _ = _ := by ring
    have h5 := (abs_le.1 h1).2
    have a0 := sqrt_pos.2 (hpos 0 (by simp))
    have a1 := sqrt_pos.2 (hpos 1 (by simp))
    have h6 : (√(ψ 1 + ε))⁻¹ ≤ M + (√(ψ 0 + ε))⁻¹ := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (mul_pos a0 a1).le
    field_simp at h7
    linarith
  have hlim : Tendsto (fun ε : ℝ ↦ √(ψ 1 + ε) * (1 + M * √(ψ 0 + ε)) - √(ψ 0 + ε)) (𝓝[>] 0)
      (𝓝 (√(ψ 1) * (1 + M * √(ψ 0)) - √(ψ 0))) := by
    have : Continuous fun ε : ℝ ↦ √(ψ 1 + ε) * (1 + M * √(ψ 0 + ε)) - √(ψ 0 + ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦ sub_nonneg.2 (key ε hε))
  rw [hψx, hψy] at this
  exact sub_nonneg.1 this

/-- The points `x + t d` of a segment: `‖d‖_x ≤ ‖d‖_{x + t d} (1 + t M ‖d‖_x)`. -/
theorem localNorm_le_mul_add_smul (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) {t : ℝ}
    (ht : 0 ≤ t) (hz : x + t • u ∈ D) :
    localNorm (A x) u ≤ localNorm (A (x + t • u)) u * (1 + t * (M * localNorm (A x) u)) := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp
  have := hf.localNorm_le_mul_one_add hx hz
  rw [add_sub_cancel_left, localNorm_smul, localNorm_smul, abs_of_pos ht0] at this
  refine le_of_mul_le_mul_left (this.trans_eq ?_) ht0
  ring

/-- The points `x + t d` of a segment: `‖d‖_{x + t d} (1 - t M ‖d‖_x) ≤ ‖d‖_x`. -/
theorem localNorm_add_smul_mul_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) {t : ℝ}
    (ht : 0 ≤ t) (hz : x + t • u ∈ D) :
    localNorm (A (x + t • u)) u * (1 - t * (M * localNorm (A x) u)) ≤ localNorm (A x) u := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp
  have := hf.localNorm_le_mul_one_add hz hx
  rw [localNorm_sub_comm, localNorm_sub_comm (A x), add_sub_cancel_left, localNorm_smul,
    localNorm_smul, abs_of_pos ht0] at this
  refine le_of_mul_le_mul_left ?_ ht0
  linarith

/-- [Nesterov, (5.1.9)][Nesterov]: `‖y - x‖_x / (1 + M ‖y - x‖_x) ≤ ‖y - x‖_y`. -/
theorem div_one_add_le_localNorm (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hy : y ∈ D) :
    localNorm (A x) (y - x) / (1 + M * localNorm (A x) (y - x)) ≤ localNorm (A y) (y - x) := by
  have := mul_nonneg hf.const_nonneg (localNorm_nonneg (A x) (y - x))
  rw [div_le_iff₀ (by linarith)]
  exact hf.localNorm_le_mul_one_add hx hy

/-- [Nesterov, (5.1.13)][Nesterov]: `‖y - x‖_x² / (1 + M ‖y - x‖_x) ≤ ⟪f' y - f' x, y - x⟫`. -/
theorem sq_div_one_add_le_inner (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hy : y ∈ D) :
    localNorm (A x) (y - x) ^ 2 / (1 + M * localNorm (A x) (y - x)) ≤
      ⟪f' y - f' x, y - x⟫_ℝ := by
  set r := localNorm (A x) (y - x) with hr
  have hr0 : 0 ≤ r := localNorm_nonneg _ _
  have hMr : 0 ≤ M * r := mul_nonneg hf.const_nonneg hr0
  have h := sub_le_inner_sub_of_le_hessian (f' := f') (A := A) (x := x) (y := y)
    (g := fun t ↦ t * r ^ 2 / (1 + t * (M * r))) (g' := fun t ↦ r ^ 2 / (1 + t * (M * r)) ^ 2)
    (fun z hz ↦ hf.hasFDerivAt_gradient z (hf.convex.segment_subset hx hy hz)) (fun t ht ↦ ?_)
    fun t ht ↦ ?_
  · simpa using h
  · have h0 : 0 < 1 + t * (M * r) := by have := mul_nonneg ht.1 hMr; linarith
    exact hasDerivAt_mul_div_one_add h0.ne'
  · have hz := hf.convex.add_smul_sub_mem hx hy ht
    have h0 : 0 < 1 + t * (M * r) := by have := mul_nonneg ht.1 hMr; linarith
    rw [← sq_localNorm (hf.inner_nonneg _ hz _), ← div_pow]
    gcongr
    rw [div_le_iff₀ h0]
    exact hf.localNorm_le_mul_add_smul hx ht.1 hz

/-- `ConvexAnalysis.IsSelfConcordantOn.inner_le_sq_div_one_sub` for `y ∈ D`; that this holds is
proved with it. -/
private theorem inner_le_sq_div_one_sub_of_mem (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (hy : y ∈ D)
    (h1 : M * localNorm (A x) (y - x) < 1) :
    ⟪f' y - f' x, y - x⟫_ℝ ≤
      localNorm (A x) (y - x) ^ 2 / (1 - M * localNorm (A x) (y - x)) := by
  set r := localNorm (A x) (y - x) with hr
  have hr0 : 0 ≤ r := localNorm_nonneg _ _
  have hMr : 0 ≤ M * r := mul_nonneg hf.const_nonneg hr0
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * (M * r) := fun t ht ↦ by
    have := mul_le_mul_of_nonneg_right ht.2 hMr
    linarith
  have h := sub_le_inner_sub_of_le_hessian (f' := fun z ↦ -f' z) (A := fun z ↦ -A z) (x := x)
    (y := y) (g := fun t ↦ -(t * r ^ 2 / (1 - t * (M * r))))
    (g' := fun t ↦ -(r ^ 2 / (1 - t * (M * r)) ^ 2))
    (fun z hz ↦ (hf.hasFDerivAt_gradient z (hf.convex.segment_subset hx hy hz)).neg)
    (fun t ht ↦ ?_) fun t ht ↦ ?_
  · have e : ⟪-f' y - -f' x, y - x⟫_ℝ = -⟪f' y - f' x, y - x⟫_ℝ := by
      rw [← inner_neg_left]; congr 1; abel
    rw [e] at h
    simp only [one_mul, zero_mul, zero_div, neg_zero, sub_zero] at h
    exact neg_le_neg_iff.1 h
  · have h0 := hpos t ht
    refine HasDerivAt.neg ?_
    have h2 : 1 + t * -(M * r) ≠ 0 := by linarith
    simpa only [mul_neg, ← sub_eq_add_neg] using hasDerivAt_mul_div_one_add (a := r ^ 2) h2
  · have hz := hf.convex.add_smul_sub_mem hx hy ht
    change -(r ^ 2 / (1 - t * (M * r)) ^ 2) ≤ ⟪-(A (x + t • (y - x)) (y - x)), y - x⟫_ℝ
    rw [inner_neg_left, neg_le_neg_iff,
      ← sq_localNorm (hf.inner_nonneg _ hz _), ← div_pow]
    gcongr
    · exact localNorm_nonneg _ _
    rw [le_div_iff₀ (hpos t ht)]
    exact hf.localNorm_add_smul_mul_le hx ht.1 hz

/-- The gradient is monotone on the domain. -/
theorem inner_sub_nonneg (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hy : y ∈ D) :
    0 ≤ ⟪f' y - f' x, y - x⟫_ℝ := by
  have := mul_nonneg hf.const_nonneg (localNorm_nonneg (A x) (y - x))
  exact le_trans (by positivity) (hf.sq_div_one_add_le_inner hx hy)

/-- Integration of a lower bound for the gradient along a segment: if `f` has the gradient `f'` on
`[x, y]` and `G' t ≤ ⟪f' (x + t (y - x)) - f' x, y - x⟫`, then
`G 1 - G 0 ≤ f y - f x - ⟪f' x, y - x⟫`. -/
private theorem sub_le_of_le_inner {f : H → ℝ} {f' : H → H} {x y : H} {G G' : ℝ → ℝ}
    (hf : ∀ z ∈ segment ℝ x y, HasGradientAt f (f' z) z)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (G' t) t)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, G' t ≤ ⟪f' (x + t • (y - x)) - f' x, y - x⟫_ℝ) :
    G 1 - G 0 ≤ f y - f x - ⟪f' x, y - x⟫_ℝ := by
  set d := y - x with hd
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ f (x + t • d) - t * ⟪f' x, d⟫_ℝ - G t)
      (⟪f' (x + t • d), d⟫_ℝ - 1 * ⟪f' x, d⟫_ℝ - G' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have h2 := (hf _ (add_smul_sub_mem_segment ht)).hasFDerivAt.comp_hasDerivAt t h1
    exact (h2.sub ((hasDerivAt_id t).mul_const _)).sub (hG t ht)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ by
      have := hle t (interior_subset ht)
      rw [inner_sub_left] at this
      linarith
  have h := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [zero_smul, add_zero, one_smul, zero_mul, one_mul, sub_zero, hd, add_sub_cancel] at h
  linarith

/-- The gradient inequality `f x + ⟪f' x, y - x⟫ ≤ f y`: a self-concordant function is convex. -/
theorem apply_add_inner_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hy : y ∈ D) :
    f x + ⟪f' x, y - x⟫_ℝ ≤ f y := by
  have := sub_le_of_le_inner (G := fun _ ↦ 0) (G' := fun _ ↦ 0)
    (fun z hz ↦ hf.hasGradientAt z (hf.convex.segment_subset hx hy hz))
    (fun t _ ↦ hasDerivAt_const _ _) fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | h0
      · simp
      have := hf.inner_sub_nonneg hx (hf.convex.add_smul_sub_mem hx hy ht)
      rw [add_sub_cancel_left, inner_smul_right] at this
      exact nonneg_of_mul_nonneg_right this h0
  linarith

/-- [Nesterov, (5.1.14)][Nesterov]:
`f x + ⟪f' x, y - x⟫ + ω (M ‖y - x‖_x) / M² ≤ f y` for `M > 0`. -/
theorem add_scOmega_le (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M) (hx : x ∈ D)
    (hy : y ∈ D) :
    f x + ⟪f' x, y - x⟫_ℝ + scOmega (M * localNorm (A x) (y - x)) / M ^ 2 ≤ f y := by
  set r := localNorm (A x) (y - x) with hr
  have hr0 : 0 ≤ r := localNorm_nonneg _ _
  have := sub_le_of_le_inner (G := fun t ↦ scOmega (t * (M * r)) / M ^ 2)
    (G' := fun t ↦ t * r ^ 2 / (1 + t * (M * r)))
    (fun z hz ↦ hf.hasGradientAt z (hf.convex.segment_subset hx hy hz)) (fun t ht ↦ ?_)
    fun t ht ↦ ?_
  · simp only [one_mul, zero_mul, scOmega_zero, zero_div, sub_zero] at this
    linarith
  · have h0 : 0 ≤ t * (M * r) := mul_nonneg ht.1 (by positivity)
    refine (((hasDerivAt_scOmega h0).comp t ((hasDerivAt_id t).mul_const (M * r))).div_const
      (M ^ 2)).congr_deriv ?_
    field_simp
  · rcases ht.1.eq_or_lt with rfl | h0
    · simp
    have := hf.sq_div_one_add_le_inner hx (hf.convex.add_smul_sub_mem hx hy ht)
    rw [add_sub_cancel_left, inner_smul_right, localNorm_smul, abs_of_pos h0, ← hr] at this
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ this) h0
    rw [show M * (t * r) = t * (M * r) by ring]
    ring

/-- A segment that starts in `D` and on which `f` stays bounded, as long as it is in `D`, ends in
`D`: the function tends to `∞` at the boundary. -/
theorem add_mem_of_forall_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) {d : H} {C : ℝ}
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1, x + t • d ∈ D → f (x + t • d) ≤ C) : x + d ∈ D := by
  by_contra hyD
  have hc : Continuous fun t : ℝ ↦ x + t • d := by fun_prop
  -- the first parameter `t₀` at which the segment leaves `D`
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ (fun t : ℝ ↦ x + t • d) ⁻¹' Dᶜ) :=
    isCompact_Icc.inter_right (hf.isOpen.isClosed_compl.preimage hc)
  obtain ⟨t₀, ⟨ht₀, hz₀⟩, hmin⟩ := hK.exists_isLeast ⟨1, by simp, by simpa using hyD⟩
  have hpos : 0 < t₀ := by
    refine ht₀.1.lt_of_ne fun h ↦ hz₀ ?_
    simpa [← h] using hx
  have hmem : ∀ t ∈ Ioo 0 t₀, x + t • d ∈ D := fun t ht ↦ by
    by_contra h
    exact absurd (hmin ⟨⟨ht.1.le, ht.2.le.trans ht₀.2⟩, h⟩) (not_le.2 ht.2)
  -- the segment reaches the frontier at `t₀`
  have hev : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ioo 0 t₀ := Ioo_mem_nhdsLT hpos
  have hlim : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[<] t₀) (𝓝[D] (x + t₀ • d)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto t₀).mono_left nhdsWithin_le_nhds, hev.mono hmem⟩
  have hfr : x + t₀ • d ∈ frontier D := by
    rw [hf.isOpen.frontier_eq]
    exact ⟨mem_closure_of_tendsto (tendsto_nhds_of_tendsto_nhdsWithin hlim) (hev.mono hmem), hz₀⟩
  obtain ⟨t, ht, ht'⟩ := ((((hf.tendsto_atTop _ hfr).comp hlim).eventually_gt_atTop C).and
    hev).exists
  exact absurd (hC t ⟨ht'.1, ht'.2.trans_le ht₀.2⟩ (hmem t ht')) (not_le.2 ht)

/-- **The Dikin ellipsoid lies in the domain** [Nesterov, Theorem 5.1.5 (1)][Nesterov]: if `x ∈ D`
and `M ‖y - x‖_x < 1`, then `y ∈ D`. -/
theorem mem_of_localNorm_lt (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (h1 : M * localNorm (A x) (y - x) < 1) : y ∈ D := by
  set d := y - x with hd
  set r := localNorm (A x) d with hr
  have hr0 : 0 ≤ r := localNorm_nonneg _ _
  have hMr : 0 ≤ M * r := mul_nonneg hf.const_nonneg hr0
  have e : x + d = y := by simp [d]
  rw [← e]
  refine hf.add_mem_of_forall_le (C := f x + |⟪f' x, d⟫_ℝ| + r ^ 2 / (1 - M * r)) hx
    fun t ht hz ↦ ?_
  have hle : M * (t * r) ≤ M * r := by nlinarith [ht.1, ht.2]
  have h2 := hf.inner_le_sq_div_one_sub_of_mem hx hz (by
    rw [add_sub_cancel_left, localNorm_smul, abs_of_pos ht.1, ← hr]; linarith)
  have h3 := hf.apply_add_inner_le hz hx
  rw [add_sub_cancel_left, localNorm_smul, abs_of_pos ht.1, ← hr, inner_sub_left] at h2
  rw [show x - (x + t • d) = -(t • d) by abel, inner_neg_right] at h3
  have h4 : (t * r) ^ 2 / (1 - M * (t * r)) ≤ r ^ 2 / (1 - M * r) := by
    have : t * r ≤ r := by nlinarith [ht.1, ht.2]
    have := mul_nonneg ht.1.le hr0
    gcongr
  have h5 : ⟪f' x, t • d⟫_ℝ ≤ |⟪f' x, d⟫_ℝ| := by
    rw [inner_smul_right]
    calc _ ≤ t * |⟪f' x, d⟫_ℝ| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.le
      _ ≤ 1 * |⟪f' x, d⟫_ℝ| := mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)
      _ = _ := one_mul _
  linarith

/-- The closed Dikin ellipsoid lies in the closed domain: if `x ∈ D` and `M ‖y - x‖_x ≤ 1`, then
`y ∈ closure D`. -/
theorem mem_closure_of_localNorm_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (h1 : M * localNorm (A x) (y - x) ≤ 1) : y ∈ closure D := by
  have hl : Tendsto (fun t : ℝ ↦ x + t • (y - x)) (𝓝[<] 1) (𝓝 y) := by
    have : Continuous fun t : ℝ ↦ x + t • (y - x) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
  refine hf.mem_of_localNorm_lt hx ?_
  rw [add_sub_cancel_left, localNorm_smul, abs_of_pos ht.1]
  calc _ = t * (M * localNorm (A x) (y - x)) := by ring
    _ ≤ t * 1 := mul_le_mul_of_nonneg_left h1 ht.1.le
    _ < 1 := by linarith [ht.2]

/-- [Nesterov, (5.1.10)][Nesterov]: `‖y - x‖_y ≤ ‖y - x‖_x / (1 - M ‖y - x‖_x)` if
`M ‖y - x‖_x < 1`. -/
theorem localNorm_le_div_one_sub (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (h : M * localNorm (A x) (y - x) < 1) :
    localNorm (A y) (y - x) ≤ localNorm (A x) (y - x) / (1 - M * localNorm (A x) (y - x)) := by
  have hy := hf.mem_of_localNorm_lt hx h
  rw [le_div_iff₀ (by linarith)]
  have := hf.localNorm_add_smul_mul_le (x := x) (u := y - x) hx zero_le_one (by simpa using hy)
  simpa using this

/-- [Nesterov, (5.1.15)][Nesterov]: `⟪f' y - f' x, y - x⟫ ≤ ‖y - x‖_x² / (1 - M ‖y - x‖_x)` if
`M ‖y - x‖_x < 1`. -/
theorem inner_le_sq_div_one_sub (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (h1 : M * localNorm (A x) (y - x) < 1) :
    ⟪f' y - f' x, y - x⟫_ℝ ≤
      localNorm (A x) (y - x) ^ 2 / (1 - M * localNorm (A x) (y - x)) :=
  hf.inner_le_sq_div_one_sub_of_mem hx (hf.mem_of_localNorm_lt hx h1) h1

/-- [Nesterov, (5.1.16)][Nesterov]:
`f y ≤ f x + ⟪f' x, y - x⟫ + ω⋆ (M ‖y - x‖_x) / M²` if `M > 0` and `M ‖y - x‖_x < 1`. -/
theorem le_add_scOmegaStar (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M) (hx : x ∈ D)
    (h1 : M * localNorm (A x) (y - x) < 1) :
    f y ≤ f x + ⟪f' x, y - x⟫_ℝ + scOmegaStar (M * localNorm (A x) (y - x)) / M ^ 2 := by
  have hy := hf.mem_of_localNorm_lt hx h1
  set r := localNorm (A x) (y - x) with hr
  have hr0 : 0 ≤ r := localNorm_nonneg _ _
  have hMr : 0 ≤ M * r := by positivity
  have hlt : ∀ t ∈ Icc (0 : ℝ) 1, t * (M * r) < 1 := fun t ht ↦ by
    have := mul_le_mul_of_nonneg_right ht.2 hMr
    linarith
  have := sub_le_of_le_inner (f := fun z ↦ -f z) (f' := fun z ↦ -f' z) (x := x) (y := y)
    (G := fun t ↦ -(scOmegaStar (t * (M * r)) / M ^ 2))
    (G' := fun t ↦ -(t * r ^ 2 / (1 - t * (M * r))))
    (fun z hz ↦ ?_) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · simp only [one_mul, zero_mul, scOmegaStar_zero, zero_div, neg_zero, sub_zero, inner_neg_left]
      at this
    linarith
  · have := (hf.hasGradientAt z (hf.convex.segment_subset hx hy hz)).hasFDerivAt.neg
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact this
  · refine HasDerivAt.neg ?_
    have h0 : 0 < 1 - t * (M * r) := by linarith [hlt t ht]
    refine (((hasDerivAt_scOmegaStar (hlt t ht)).comp t
      ((hasDerivAt_id t).mul_const (M * r))).div_const (M ^ 2)).congr_deriv ?_
    field_simp
  · rcases ht.1.eq_or_lt with rfl | h0
    · simp
    have := hf.inner_le_sq_div_one_sub_of_mem hx (hf.convex.add_smul_sub_mem hx hy ht) (by
      rw [add_sub_cancel_left, localNorm_smul, abs_of_pos h0, ← hr]
      linarith [hlt t ht])
    rw [add_sub_cancel_left, inner_smul_right, localNorm_smul, abs_of_pos h0, ← hr] at this
    have e : ⟪-f' (x + t • (y - x)) - -f' x, y - x⟫_ℝ =
        -⟪f' (x + t • (y - x)) - f' x, y - x⟫_ℝ := by
      rw [← inner_neg_left]; congr 1; abel
    rw [e, neg_le_neg_iff]
    refine le_of_mul_le_mul_left (this.trans_eq ?_) h0
    rw [show M * (t * r) = t * (M * r) by ring]
    ring

/-- **Self-concordant functions have positive definite Hessians on domains without lines**
[Nesterov, Theorem 5.1.6][Nesterov]: if `⟪A x u, u⟫ = 0`, then `D` contains the line `x + ℝ u`. -/
theorem add_smul_mem_of_inner_eq_zero (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (h : ⟪A x u, u⟫_ℝ = 0) (t : ℝ) : x + t • u ∈ D := by
  refine hf.mem_of_localNorm_lt hx ?_
  rw [add_sub_cancel_left, localNorm_smul, localNorm, h]
  simp

/-- The Hessian is positive definite if the domain contains no line,
[Nesterov, Theorem 5.1.6][Nesterov]. -/
theorem inner_pos_of_forall_exists_notMem (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (hD : ∃ t : ℝ, x + t • u ∉ D) : 0 < ⟪A x u, u⟫_ℝ := by
  refine (hf.inner_nonneg x hx u).lt_of_ne fun h ↦ ?_
  obtain ⟨t, ht⟩ := hD
  exact ht (hf.add_smul_mem_of_inner_eq_zero hx h.symm t)

/-- The Hessian is positive definite if the domain is bounded. -/
theorem inner_pos_of_isBounded (hf : IsSelfConcordantOn D M f f' A T) (hD : Bornology.IsBounded D)
    (hx : x ∈ D) (hu : u ≠ 0) : 0 < ⟪A x u, u⟫_ℝ := by
  refine hf.inner_pos_of_forall_exists_notMem hx ?_
  by_contra! h
  obtain ⟨C, hC⟩ := hD.exists_norm_le
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hC0 : 0 ≤ C := (norm_nonneg x).trans (hC x hx)
  have h1 := hC _ (h ((C + ‖x‖ + 1) / ‖u‖))
  have h2 := norm_sub_norm_le (((C + ‖x‖ + 1) / ‖u‖) • u) (-x)
  rw [norm_smul, norm_neg, sub_neg_eq_add, add_comm _ x, norm_div, norm_norm,
    div_mul_cancel₀ _ hu0.ne', norm_eq_abs, abs_of_nonneg (by positivity)] at h2
  linarith

/-- **Comparison of the Hessians** [Nesterov, Theorem 5.1.7][Nesterov], (5.1.11):
`⟪A y v, v⟫ (1 - M r)² ≤ ⟪A x v, v⟫` and `(1 - M r)² ⟪A x v, v⟫ ≤ ⟪A y v, v⟫` for
`r = ‖y - x‖_x < 1 / M`. -/
theorem hessian_comparison (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (h1 : M * localNorm (A x) (y - x) < 1) (v : H) :
    ⟪A y v, v⟫_ℝ * (1 - M * localNorm (A x) (y - x)) ^ 2 ≤ ⟪A x v, v⟫_ℝ ∧
      ⟪A x v, v⟫_ℝ * (1 - M * localNorm (A x) (y - x)) ^ 2 ≤ ⟪A y v, v⟫_ℝ := by
  have hy := hf.mem_of_localNorm_lt hx h1
  have hM := hf.const_nonneg
  set d := y - x with hd
  set r := localNorm (A x) d with hr
  have hr0 : 0 ≤ r := localNorm_nonneg _ _
  have hMr : 0 ≤ M * r := mul_nonneg hM hr0
  set c := M * r with hc
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ D := fun t ht ↦ hf.convex.add_smul_sub_mem hx hy ht
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * c := fun t ht ↦ by
    have := mul_le_mul_of_nonneg_right ht.2 hMr
    linarith
  set ψ : ℝ → ℝ := fun t ↦ ⟪A (x + t • d) v, v⟫_ℝ with hψ
  have hψ0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ψ t := fun t ht ↦ hf.inner_nonneg _ (hz t ht) v
  have hψ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ ⟪T (x + t • d) d v, v⟫_ℝ t := fun t ht ↦
    hf.hasDerivAt_inner_hessian (hz t ht) v v
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, |⟪T (x + t • d) d v, v⟫_ℝ| * (1 - t * c) ≤ 2 * c * ψ t := by
    intro t ht
    have h2 := hf.abs_inner_third_le (hz t ht) d v v
    have h3 := hf.localNorm_add_smul_mul_le (u := d) hx ht.1 (hz t ht)
    rw [mul_assoc (2 * M * _), ← sq, sq_localNorm (hf.inner_nonneg _ (hz t ht) v)] at h2
    calc _ ≤ 2 * M * localNorm (A (x + t • d)) d * ψ t * (1 - t * c) :=
          mul_le_mul_of_nonneg_right h2 (hpos t ht).le
      _ = 2 * M * ψ t * (localNorm (A (x + t • d)) d * (1 - t * c)) := by ring
      _ ≤ 2 * M * ψ t * r := by
          have := hψ0 t ht
          gcongr
      _ = 2 * c * ψ t := by rw [hc]; ring
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ 1 - t * c) (-c) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).mul_const c).const_sub 1
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have e0 : ψ 0 = ⟪A x v, v⟫_ℝ := by simp [ψ]
  have e1 : ψ 1 = ⟪A y v, v⟫_ℝ := by simp [ψ, d]
  constructor
  · have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ ψ t * (1 - t * c) ^ 2)
        (⟪T (x + t • d) d v, v⟫_ℝ * (1 - t * c) ^ 2 + ψ t * (2 * (1 - t * c) * -c)) t :=
      fun t ht ↦ ((hψ' t ht).mul ((hl t).pow 2)).congr_deriv (by simp)
    have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hder t (interior_subset ht)).hasDerivWithinAt) (fun t ht' ↦ by
        have ht := interior_subset ht'
        have h2 := (mul_le_mul_of_nonneg_right (le_abs_self _) (hpos t ht).le).trans (hbd t ht)
        have h3 := mul_le_mul_of_nonneg_right h2 (hpos t ht).le
        linarith) h01 h11 zero_le_one
    simpa [e0, e1] using this
  · have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ ψ t / (1 - t * c) ^ 2)
        ((⟪T (x + t • d) d v, v⟫_ℝ * (1 - t * c) ^ 2 - ψ t * (2 * (1 - t * c) * -c)) /
          ((1 - t * c) ^ 2) ^ 2) t :=
      fun t ht ↦ ((hψ' t ht).div ((hl t).pow 2) (pow_pos (hpos t ht) 2).ne').congr_deriv
        (by simp)
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hder t (interior_subset ht)).hasDerivWithinAt) (fun t ht' ↦ by
        have ht := interior_subset ht'
        have h2 := (mul_le_mul_of_nonneg_right (neg_le_abs _) (hpos t ht).le).trans (hbd t ht)
        have h3 := mul_le_mul_of_nonneg_right h2 (hpos t ht).le
        exact div_nonneg (by linarith) (by positivity)) h01 h11 zero_le_one
    simp only [e0, e1, zero_mul, sub_zero, one_pow, div_one, one_mul] at this
    rwa [le_div_iff₀ (pow_pos (by linarith) 2)] at this

/-- **Comparison of the dual local norms** [Nesterov, Theorem 5.1.7][Nesterov]: if
`A x p = g = A y q` and `M ‖y - x‖_x < 1`, then `‖g‖*_y ≤ ‖g‖*_x / (1 - M ‖y - x‖_x)`. -/
theorem dual_localNorm_le_div (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (h1 : M * localNorm (A x) (y - x) < 1) (hpq : A x p = A y q) :
    localNorm (A y) q ≤ localNorm (A x) p / (1 - M * localNorm (A x) (y - x)) := by
  have h0 : 0 < 1 - M * localNorm (A x) (y - x) := by linarith
  have hy := hf.mem_of_localNorm_lt hx h1
  rw [div_eq_inv_mul]
  refine localNorm_le_mul_of_apply_eq (hf.isSymmetric hx) (hf.inner_nonneg x hx)
    (hf.inner_nonneg y hy) (by positivity) (fun v ↦ ?_) hpq
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact (hf.hessian_comparison hx h1 v).2

/-- **The dual local norms at `x` and `y` in the other direction**: if `A x p = g = A y q` and
`M ‖y - x‖_x < 1`, then `(1 - M ‖y - x‖_x) ‖g‖*_x ≤ ‖g‖*_y`. -/
theorem mul_dual_localNorm_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (h1 : M * localNorm (A x) (y - x) < 1) (hpq : A x p = A y q) :
    (1 - M * localNorm (A x) (y - x)) * localNorm (A x) p ≤ localNorm (A y) q := by
  have h0 : 0 < 1 - M * localNorm (A x) (y - x) := by linarith
  have hy := hf.mem_of_localNorm_lt hx h1
  have := localNorm_le_mul_of_apply_eq (hf.isSymmetric hy) (hf.inner_nonneg y hy)
    (hf.inner_nonneg x hx) (inv_nonneg.2 h0.le) (fun v ↦ by
      rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact (hf.hessian_comparison hx h1 v).1) hpq.symm
  rwa [inv_mul_eq_div, le_div_iff₀ h0, mul_comm] at this

/-- If `X ≤ c (a² / l + l b²) / 2` for all `l > 0`, then `X ≤ c a b`. -/
private theorem le_mul_mul_of_forall {X a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ l : ℝ, 0 < l → X ≤ c * ((a ^ 2 / l + l * b ^ 2) / 2)) : X ≤ c * a * b := by
  have h2 : ∀ ε : ℝ, 0 < ε → X ≤ c * ((a + ε) * (b + ε)) := fun ε hε ↦ by
    have ha' : 0 < a + ε := by linarith
    have hb' : 0 < b + ε := by linarith
    refine (h ((a + ε) / (b + ε)) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ hc)
    have e1 : a ^ 2 / ((a + ε) / (b + ε)) ≤ (a + ε) * (b + ε) := by
      rw [div_le_iff₀ (by positivity)]
      calc a ^ 2 ≤ (a + ε) ^ 2 := by gcongr; linarith
        _ = _ := by field_simp
    have e2 : (a + ε) / (b + ε) * b ^ 2 ≤ (a + ε) * (b + ε) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb']
      calc (a + ε) * b ^ 2 ≤ (a + ε) * (b + ε) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    linarith
  have hlim : Tendsto (fun ε : ℝ ↦ c * ((a + ε) * (b + ε))) (𝓝[>] 0) (𝓝 (c * a * b)) := by
    have : Continuous fun ε : ℝ ↦ c * ((a + ε) * (b + ε)) := by fun_prop
    simpa [mul_assoc] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono h2)

/-- **Linearization error of the gradient**, the content of [Nesterov, Corollary 5.1.5][Nesterov]
as it is used in the proofs of [Nesterov, Theorems 5.2.1 and 5.2.2][Nesterov]: with
`r = ‖y - x‖_x < 1 / M`, if `1 / (1 - M r) - s ≤ c` and `s - (1 - M r + M² r² / 3) ≤ c`, then
`|⟪f' y - f' x - s A x (y - x), u⟫| ≤ c r ‖u‖_x`. -/
theorem abs_inner_gradient_sub_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (h1 : M * localNorm (A x) (y - x) < 1) {s c : ℝ}
    (hc1 : 1 / (1 - M * localNorm (A x) (y - x)) - s ≤ c)
    (hc2 : s - (1 - M * localNorm (A x) (y - x) + (M * localNorm (A x) (y - x)) ^ 2 / 3) ≤ c)
    (u : H) :
    |⟪f' y - f' x - s • A x (y - x), u⟫_ℝ| ≤
      c * localNorm (A x) (y - x) * localNorm (A x) u := by
  have hy := hf.mem_of_localNorm_lt hx h1
  have hsym := hf.isSymmetric hx
  set d := y - x with hd
  set r := localNorm (A x) d with hr
  have hr0 : 0 ≤ r := localNorm_nonneg _ _
  set ρ := M * r with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg hf.const_nonneg hr0
  have hc0 : 0 ≤ c := by
    have : 1 ≤ 1 / (1 - ρ) := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  set q : H → ℝ := fun v ↦ ⟪A x v, v⟫_ℝ with hq
  have hq0 : ∀ v, 0 ≤ q v := hf.inner_nonneg x hx
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ D := fun t ht ↦ hf.convex.add_smul_sub_mem hx hy ht
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * ρ := fun t ht ↦ by
    have := mul_le_mul_of_nonneg_right ht.2 hρ0
    linarith
  -- the bound by the sum of the squares, by integration along the segment
  have key : ∀ u, ⟪f' y - f' x - s • A x d, u⟫_ℝ ≤ c * ((q d + q u) / 2) := by
    intro u
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦
        q (d + u) * (t / (1 - t * ρ)) - q (d - u) * (t - t ^ 2 * ρ + t ^ 3 * ρ ^ 2 / 3) -
          4 * ⟪f' (x + t • d), u⟫_ℝ)
        (q (d + u) * (1 / (1 - t * ρ) ^ 2) - q (d - u) * (1 - t * ρ) ^ 2 -
          4 * ⟪A (x + t • d) d, u⟫_ℝ) t := by
      intro t ht
      have e1 : HasDerivAt (fun t : ℝ ↦ t / (1 - t * ρ)) (1 / (1 - t * ρ) ^ 2) t := by
        have h2 : 1 + t * -ρ ≠ 0 := by linarith [hpos t ht]
        simpa only [mul_neg, ← sub_eq_add_neg, mul_one] using
          hasDerivAt_mul_div_one_add (a := 1) h2
      have e2 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 * ρ + t ^ 3 * ρ ^ 2 / 3) ((1 - t * ρ) ^ 2) t := by
        refine (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).mul_const ρ)).add
          (((hasDerivAt_pow 3 t).mul_const (ρ ^ 2)).div_const 3)).congr_deriv ?_
        norm_num
        ring
      have e3 : HasDerivAt (fun t : ℝ ↦ ⟪f' (x + t • d), u⟫_ℝ) ⟪A (x + t • d) d, u⟫_ℝ t := by
        have h1 : HasDerivAt (fun t : ℝ ↦ x + t • d) d t := by
          simpa using ((hasDerivAt_id t).smul_const d).const_add x
        have h3 := (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t
          ((hf.hasFDerivAt_gradient _ (hz t ht)).comp_hasDerivAt t h1)
        rw [show innerSL ℝ u (A (x + t • d) d) = ⟪A (x + t • d) d, u⟫_ℝ from
          real_inner_comm _ _] at h3
        exact h3.congr_of_eventuallyEq (.of_forall fun s ↦ real_inner_comm _ _)
      exact ((e1.const_mul _).sub (e2.const_mul _)).sub (e3.const_mul 4)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hder t (interior_subset ht)).hasDerivWithinAt) (fun t ht' ↦ by
        have ht := interior_subset ht'
        have hlt : M * localNorm (A x) (x + t • d - x) = t * ρ := by
          rw [add_sub_cancel_left, localNorm_smul, abs_of_nonneg ht.1, ← hr, hρ]; ring
        have hlt1 : M * localNorm (A x) (x + t • d - x) < 1 := by linarith [hpos t ht]
        have c1 := (hf.hessian_comparison hx hlt1 (d + u)).1
        have c2 := (hf.hessian_comparison hx hlt1 (d - u)).2
        rw [hlt] at c1 c2
        have c3 : ⟪A (x + t • d) (d + u), d + u⟫_ℝ ≤ q (d + u) * (1 / (1 - t * ρ) ^ 2) := by
          rw [mul_one_div, le_div_iff₀ (pow_pos (hpos t ht) 2)]
          exact c1
        have c4 : 4 * ⟪A (x + t • d) d, u⟫_ℝ = ⟪A (x + t • d) (d + u), d + u⟫_ℝ -
            ⟪A (x + t • d) (d - u), d - u⟫_ℝ := by
          have := (hf.isSymmetric (hz t ht) u d).trans (real_inner_comm _ _)
          simp only [ContinuousLinearMap.coe_coe] at this
          simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
            inner_sub_right, this]
          ring
        rw [c4]
        linarith) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    have e5 : x + d = y := by simp [d]
    simp only [zero_smul, add_zero, one_smul, zero_div, mul_zero, e5, one_mul, one_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at hmono
    have e6 : q (d + u) - q (d - u) = 4 * ⟪A x d, u⟫_ℝ := by
      have := (hsym u d).trans (real_inner_comm _ _)
      simp only [ContinuousLinearMap.coe_coe] at this
      simp only [q, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, this]
      ring
    have e7 : q (d + u) + q (d - u) = 2 * (q d + q u) := by
      simp only [q, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right]
      ring
    have e8 := mul_le_mul_of_nonneg_left hc1 (hq0 (d + u))
    have e9 := mul_le_mul_of_nonneg_left hc2 (hq0 (d - u))
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
    nlinarith
  have key2 : ∀ u, ⟪f' y - f' x - s • A x d, u⟫_ℝ ≤ c * r * localNorm (A x) u := fun u ↦ by
    refine le_mul_mul_of_forall hr0 (localNorm_nonneg _ _) hc0 fun l hl ↦ ?_
    have h2 := key (l • u)
    have h3 : q (l • u) = l ^ 2 * q u := by
      simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [inner_smul_right, h3] at h2
    rw [sq_localNorm (hq0 u), hr, sq_localNorm (hq0 d)]
    refine le_of_mul_le_mul_left (h2.trans_eq ?_) hl
    simp only [q]
    field_simp
  rw [abs_le]
  have h2 := key2 (-u)
  rw [inner_neg_right, localNorm_neg] at h2
  exact ⟨by linarith, key2 u⟩

/-- **All Hessians of a self-concordant function are comparable**: for `x, y ∈ D` there is a
constant `C > 0` with `⟪A x v, v⟫ ≤ C ⟪A y v, v⟫` for all `v`. -/
theorem exists_hessian_le_mul (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hy : y ∈ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, ⟪A x v, v⟫_ℝ ≤ C * ⟪A y v, v⟫_ℝ := by
  have hM := hf.const_nonneg
  set d := x - y with hd
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, y + t • d ∈ D := fun t ht ↦ hf.convex.add_smul_sub_mem hy hx ht
  -- the local norm of `d` is bounded on the segment
  obtain ⟨K, hK⟩ : ∃ K, ∀ t ∈ Icc (0 : ℝ) 1, localNorm (A (y + t • d)) d ≤ K := by
    have hc : ContinuousOn (fun t : ℝ ↦ localNorm (A (y + t • d)) d) (Icc 0 1) := fun t ht ↦
      (hf.hasDerivAt_inner_hessian (hz t ht) d d).continuousAt.continuousWithinAt.sqrt
    obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hc
    exact ⟨K, fun t ht ↦ hK (mem_image_of_mem _ ht)⟩
  have hK0 : 0 ≤ K := (localNorm_nonneg _ _).trans (hK 0 (by simp))
  refine ⟨exp (2 * M * K), exp_pos _, fun v ↦ ?_⟩
  set ψ : ℝ → ℝ := fun t ↦ ⟪A (y + t • d) v, v⟫_ℝ with hψ
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ ψ t * exp (-(2 * M * K * t)))
      (⟪T (y + t • d) d v, v⟫_ℝ * exp (-(2 * M * K * t)) +
        ψ t * (exp (-(2 * M * K * t)) * -(2 * M * K))) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(2 * M * K * t)) (-(2 * M * K)) t :=
      ((hasDerivAt_id t).const_mul (2 * M * K)).neg.congr_deriv (by simp)
    exact (hf.hasDerivAt_inner_hessian (hz t ht) v v).mul h1.exp
  have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
    (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hder t (interior_subset ht)).hasDerivWithinAt) (fun t ht' ↦ by
      have ht := interior_subset ht'
      have h0 : 0 ≤ ψ t := hf.inner_nonneg _ (hz t ht) v
      have h2 := (le_abs_self _).trans (hf.abs_inner_third_le (hz t ht) d v v)
      rw [mul_assoc (2 * M * _), ← sq, sq_localNorm (hf.inner_nonneg _ (hz t ht) v)] at h2
      have h3 : 2 * M * localNorm (A (y + t • d)) d * ψ t ≤ 2 * M * K * ψ t := by
        have := hK t ht
        gcongr
      have h4 : ⟪T (y + t • d) d v, v⟫_ℝ - 2 * M * K * ψ t ≤ 0 := by linarith
      have := mul_nonpos_of_nonpos_of_nonneg h4 (exp_pos (-(2 * M * K * t))).le
      linarith) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have e : y + d = x := by simp [d]
  simp only [ψ, zero_smul, add_zero, one_smul, mul_zero, neg_zero, exp_zero, mul_one, e, exp_neg]
    at this
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at this
  linarith

/-- If the Hessian is coercive at one point of the domain, it is coercive at every point. -/
theorem exists_coercive (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hy : y ∈ D) {μ : ℝ}
    (hμ : 0 < μ) (h : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ := by
  obtain ⟨C, hC, hle⟩ := hf.exists_hessian_le_mul hx hy
  refine ⟨μ / C, by positivity, fun v ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C]
  exact (h v).trans (hle v)

/-- **Existence of Newton directions**: if the Hessian is coercive at one point `x` of the domain,
`A y p = g` is solvable for every point `y` of the domain and every `g`. -/
theorem exists_apply_eq (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hy : y ∈ D) {μ : ℝ}
    (hμ : 0 < μ) (h : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) (g : H) : ∃ p, A y p = g := by
  obtain ⟨m, hm, hmA⟩ := hf.exists_coercive hx hy hμ h
  obtain ⟨e, he⟩ := isInvertible_of_mul_norm_sq_le_inner hm hmA
  exact ⟨e.symm g, by rw [← he]; simp⟩

/-! ### Closure rules -/

/-- The derivatives matter only on the domain: `f`, `f'`, `A` can be replaced by functions that
agree with them on `D`. -/
theorem congr (hf : IsSelfConcordantOn D M f f' A T) {f₁ : H → ℝ} {f₁' : H → H}
    {A₁ : H → H →L[ℝ] H} (h : EqOn f₁ f D) (h' : EqOn f₁' f' D) (hA : EqOn A₁ A D) :
    IsSelfConcordantOn D M f₁ f₁' A₁ T where
  isOpen := hf.isOpen
  convex := hf.convex
  const_nonneg := hf.const_nonneg
  hasGradientAt x hx := by
    rw [h' hx]
    exact (hf.hasGradientAt x hx).congr_of_eventuallyEq
      (h.eventuallyEq_of_mem (hf.isOpen.mem_nhds hx))
  hasFDerivAt_gradient x hx := by
    rw [hA hx]
    exact (hf.hasFDerivAt_gradient x hx).congr_of_eventuallyEq
      (h'.eventuallyEq_of_mem (hf.isOpen.mem_nhds hx))
  hasFDerivAt_hessian x hx := (hf.hasFDerivAt_hessian x hx).congr_of_eventuallyEq
    (hA.eventuallyEq_of_mem (hf.isOpen.mem_nhds hx))
  inner_nonneg x hx u := by rw [hA hx]; exact hf.inner_nonneg x hx u
  sq_inner_le x hx u := by rw [hA hx]; exact hf.sq_inner_le x hx u
  tendsto_atTop z hz := (hf.tendsto_atTop z hz).congr'
    (eventually_mem_nhdsWithin.mono fun _ hx ↦ (h hx).symm)

/-- The third derivative on the domain is `fderiv ℝ A`, so `T` can be replaced by it. -/
theorem to_fderiv (hf : IsSelfConcordantOn D M f f' A T) :
    IsSelfConcordantOn D M f f' A (fderiv ℝ A) where
  __ := hf
  hasFDerivAt_hessian x hx := (hf.hasFDerivAt_hessian x hx).differentiableAt.hasFDerivAt
  sq_inner_le x hx u := by
    rw [(hf.hasFDerivAt_hessian x hx).fderiv]
    exact hf.sq_inner_le x hx u

/-- The zero function on the whole space is self-concordant with every constant `M ≥ 0`. -/
theorem zero (hM : 0 ≤ M) :
    IsSelfConcordantOn univ M (fun _ : H ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) where
  isOpen := isOpen_univ
  convex := convex_univ
  const_nonneg := hM
  hasGradientAt x _ := hasGradientAt_const x 0
  hasFDerivAt_gradient _ _ := hasFDerivAt_const _ _
  hasFDerivAt_hessian _ _ := hasFDerivAt_const _ _
  inner_nonneg _ _ _ := by simp
  sq_inner_le _ _ _ := by simp
  tendsto_atTop z hz := by simp at hz

/-- The constant can be increased. -/
theorem mono (hf : IsSelfConcordantOn D M f f' A T) {M' : ℝ} (h : M ≤ M') :
    IsSelfConcordantOn D M' f f' A T where
  __ := hf
  const_nonneg := hf.const_nonneg.trans h
  sq_inner_le x hx u := (hf.sq_inner_le x hx u).trans <| by
    have := hf.const_nonneg
    have := hf.inner_nonneg x hx u
    gcongr

/-- A self-concordant function is convex on its domain. -/
theorem convexOn (hf : IsSelfConcordantOn D M f f' A T) : ConvexOn ℝ D f := by
  have := strongConvexOn_of_hessian (m := 0) hf.convex hf.hasGradientAt hf.hasFDerivAt_gradient
    fun x hx v ↦ by simpa using hf.inner_nonneg x hx v
  simpa using this

/-- **Constructor with the third derivative along lines**: it suffices that `A` is differentiable
and that the derivative `c` of `t ↦ ⟪A (x + t u) u, u⟫` at `0` satisfies
`c² ≤ 4 M² ⟪A x u, u⟫³`. -/
theorem of_hasDerivAt (hD : IsOpen D) (hc : Convex ℝ D) (hM : 0 ≤ M)
    (hf : ∀ x ∈ D, HasGradientAt f (f' x) x) (hA : ∀ x ∈ D, HasFDerivAt f' (A x) x)
    (hT : ∀ x ∈ D, DifferentiableAt ℝ A x) (h0 : ∀ x ∈ D, ∀ u, 0 ≤ ⟪A x u, u⟫_ℝ)
    (h : ∀ x ∈ D, ∀ u, ∃ c, HasDerivAt (fun t : ℝ ↦ ⟪A (x + t • u) u, u⟫_ℝ) c 0 ∧
      c ^ 2 ≤ 4 * M ^ 2 * ⟪A x u, u⟫_ℝ ^ 3)
    (hlim : ∀ z ∈ frontier D, Tendsto f (𝓝[D] z) atTop) :
    IsSelfConcordantOn D M f f' A (fderiv ℝ A) where
  isOpen := hD
  convex := hc
  const_nonneg := hM
  hasGradientAt := hf
  hasFDerivAt_gradient := hA
  hasFDerivAt_hessian x hx := (hT x hx).hasFDerivAt
  inner_nonneg := h0
  sq_inner_le x hx u := by
    obtain ⟨c, hc, hle⟩ := h x hx u
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have h2 : HasFDerivAt A (fderiv ℝ A x) (x + (0 : ℝ) • u) := by
      simpa using (hT x hx).hasFDerivAt
    have h3 := ((innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ H u)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (h2.comp_hasDerivAt 0 h1)
    have e : ∀ B : H →L[ℝ] H,
        ((innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ H u)) B = ⟪B u, u⟫_ℝ :=
      fun B ↦ real_inner_comm _ _
    rw [e] at h3
    rwa [(h3.congr_of_eventuallyEq (.of_forall fun s ↦ (e _).symm)).unique hc]
  tendsto_atTop := hlim

/-- **Positive multiples** [Nesterov, Corollary 5.1.3][Nesterov]: `α f` is self-concordant with
the constant `M / √α`. -/
theorem const_mul (hf : IsSelfConcordantOn D M f f' A T) {α : ℝ} (hα : 0 < α) :
    IsSelfConcordantOn D (M / √α) (fun x ↦ α * f x) (fun x ↦ α • f' x) (fun x ↦ α • A x)
      (fun x ↦ α • T x) where
  isOpen := hf.isOpen
  convex := hf.convex
  const_nonneg := div_nonneg hf.const_nonneg (sqrt_nonneg _)
  hasGradientAt x hx := by
    have := (hf.hasGradientAt x hx).hasFDerivAt.const_mul α
    rw [hasGradientAt_iff_hasFDerivAt]
    convert this using 1
    simp
  hasFDerivAt_gradient x hx := (hf.hasFDerivAt_gradient x hx).const_smul α
  hasFDerivAt_hessian x hx := (hf.hasFDerivAt_hessian x hx).const_smul α
  inner_nonneg x hx u := by
    change 0 ≤ ⟪α • A x u, u⟫_ℝ
    rw [real_inner_smul_left]
    exact mul_nonneg hα.le (hf.inner_nonneg x hx u)
  sq_inner_le x hx u := by
    change ⟪α • T x u u, u⟫_ℝ ^ 2 ≤ 4 * (M / √α) ^ 2 * ⟪α • A x u, u⟫_ℝ ^ 3
    rw [real_inner_smul_left, real_inner_smul_left, div_pow, sq_sqrt hα.le]
    have := mul_le_mul_of_nonneg_left (hf.sq_inner_le x hx u) (sq_nonneg α)
    calc _ = α ^ 2 * ⟪T x u u, u⟫_ℝ ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by field_simp
  tendsto_atTop z hz := (hf.tendsto_atTop z hz).const_mul_atTop hα

variable {D₁ D₂ : Set H} {M₁ M₂ : ℝ} {f₁ f₂ : H → ℝ} {f₁' f₂' : H → H} {A₁ A₂ : H → H →L[ℝ] H}
  {T₁ T₂ : H → H →L[ℝ] H →L[ℝ] H}

/-- At a boundary point of `D₁ ∩ D₂` outside `D₁` the sum tends to `∞`. -/
private theorem tendsto_add_atTop (h₁ : IsSelfConcordantOn D₁ M₁ f₁ f₁' A₁ T₁)
    (h₂ : IsSelfConcordantOn D₂ M₂ f₂ f₂' A₂ T₂) (hz : z ∈ closure (D₁ ∩ D₂)) (hz₁ : z ∉ D₁) :
    Tendsto (fun x ↦ f₁ x + f₂ x) (𝓝[D₁ ∩ D₂] z) atTop := by
  obtain ⟨x₀, hx₀⟩ := closure_nonempty_iff.1 ⟨z, hz⟩
  have h1 : Tendsto f₁ (𝓝[D₁ ∩ D₂] z) atTop := by
    refine (h₁.tendsto_atTop z ?_).mono_left (nhdsWithin_mono _ inter_subset_left)
    rw [h₁.isOpen.frontier_eq]
    exact ⟨closure_mono inter_subset_left hz, hz₁⟩
  have h2 : Tendsto (fun x ↦ f₂ x₀ + ⟪f₂' x₀, x - x₀⟫_ℝ) (𝓝[D₁ ∩ D₂] z)
      (𝓝 (f₂ x₀ + ⟪f₂' x₀, z - x₀⟫_ℝ)) := by
    have : Continuous fun x ↦ f₂ x₀ + ⟪f₂' x₀, x - x₀⟫_ℝ := by fun_prop
    exact (this.tendsto z).mono_left nhdsWithin_le_nhds
  refine tendsto_atTop_mono' _ ?_ (h1.atTop_add h2)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact add_le_add_right (h₂.apply_add_inner_le hx₀.2 hx.2) _

/-- **Sums** [Nesterov, Theorem 5.1.1][Nesterov] (with `ConvexAnalysis.IsSelfConcordantOn.const_mul`
for the coefficients): `f₁ + f₂` is self-concordant on `D₁ ∩ D₂` with the constant `max M₁ M₂`. -/
theorem add (h₁ : IsSelfConcordantOn D₁ M₁ f₁ f₁' A₁ T₁)
    (h₂ : IsSelfConcordantOn D₂ M₂ f₂ f₂' A₂ T₂) :
    IsSelfConcordantOn (D₁ ∩ D₂) (max M₁ M₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ f₁' x + f₂' x)
      (fun x ↦ A₁ x + A₂ x) (fun x ↦ T₁ x + T₂ x) where
  isOpen := h₁.isOpen.inter h₂.isOpen
  convex := h₁.convex.inter h₂.convex
  const_nonneg := le_max_of_le_left h₁.const_nonneg
  hasGradientAt x hx := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (h₁.hasGradientAt x hx.1).hasFDerivAt.add (h₂.hasGradientAt x hx.2).hasFDerivAt
  hasFDerivAt_gradient x hx := (h₁.hasFDerivAt_gradient x hx.1).add (h₂.hasFDerivAt_gradient x hx.2)
  hasFDerivAt_hessian x hx := (h₁.hasFDerivAt_hessian x hx.1).add (h₂.hasFDerivAt_hessian x hx.2)
  inner_nonneg x hx u := by
    change 0 ≤ ⟪A₁ x u + A₂ x u, u⟫_ℝ
    rw [inner_add_left]
    exact add_nonneg (h₁.inner_nonneg x hx.1 u) (h₂.inner_nonneg x hx.2 u)
  sq_inner_le x hx u := by
    change ⟪T₁ x u u + T₂ x u u, u⟫_ℝ ^ 2 ≤
      4 * (max M₁ M₂) ^ 2 * ⟪A₁ x u + A₂ x u, u⟫_ℝ ^ 3
    rw [inner_add_left, inner_add_left]
    have e1 := (h₁.mono (le_max_left M₁ M₂)).sq_inner_le x hx.1 u
    have e2 := (h₂.mono (le_max_right M₁ M₂)).sq_inner_le x hx.2 u
    have a1 := h₁.inner_nonneg x hx.1 u
    have a2 := h₂.inner_nonneg x hx.2 u
    have hc : 0 ≤ 4 * (max M₁ M₂) ^ 2 := by positivity
    set c := 4 * (max M₁ M₂) ^ 2
    set q₁ := ⟪A₁ x u, u⟫_ℝ
    set q₂ := ⟪A₂ x u, u⟫_ℝ
    set t₁ := ⟪T₁ x u u, u⟫_ℝ
    set t₂ := ⟪T₂ x u u, u⟫_ℝ
    have h0 : 4 * q₁ * q₂ ≤ 9 * (q₁ + q₂) ^ 2 := by
      nlinarith [sq_nonneg (q₁ - q₂), mul_nonneg a1 a2]
    have h3 : 2 * (t₁ * t₂) ≤ 3 * c * (q₁ * q₂) * (q₁ + q₂) := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      calc (2 * (t₁ * t₂)) ^ 2 = 4 * (t₁ ^ 2 * t₂ ^ 2) := by ring
        _ ≤ 4 * ((c * q₁ ^ 3) * (c * q₂ ^ 3)) := by gcongr
        _ = c ^ 2 * (q₁ * q₂) ^ 2 * (4 * q₁ * q₂) := by ring
        _ ≤ c ^ 2 * (q₁ * q₂) ^ 2 * (9 * (q₁ + q₂) ^ 2) := by
            exact mul_le_mul_of_nonneg_left h0 (by positivity)
        _ = _ := by ring
    calc (t₁ + t₂) ^ 2 = t₁ ^ 2 + 2 * (t₁ * t₂) + t₂ ^ 2 := by ring
      _ ≤ c * q₁ ^ 3 + 3 * c * (q₁ * q₂) * (q₁ + q₂) + c * q₂ ^ 3 := by gcongr
      _ = _ := by ring
  tendsto_atTop z hz := by
    rw [(h₁.isOpen.inter h₂.isOpen).frontier_eq] at hz
    by_cases h : z ∈ D₁
    · have hz₂ : z ∉ D₂ := fun h' ↦ hz.2 ⟨h, h'⟩
      rw [inter_comm] at hz ⊢
      simpa only [add_comm] using tendsto_add_atTop h₂ h₁ hz.1 hz₂
    · exact tendsto_add_atTop h₁ h₂ hz.1 h

/-- **Finite sums** of self-concordant functions with a common constant `M`,
[Nesterov, Theorem 5.1.1][Nesterov]. -/
theorem sum {ι : Type*} (s : Finset ι) {D : ι → Set H} {f : ι → H → ℝ} {f' : ι → H → H}
    {A : ι → H → H →L[ℝ] H} {T : ι → H → H →L[ℝ] H →L[ℝ] H} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, IsSelfConcordantOn (D i) M (f i) (f' i) (A i) (T i)) :
    IsSelfConcordantOn (⋂ i ∈ s, D i) M (fun x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑ i ∈ s, f' i x)
      (fun x ↦ ∑ i ∈ s, A i x) (fun x ↦ ∑ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hM
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, Finset.set_biInter_insert, max_self] using h1

/-- **Adding an affine function** does not change the constant nor the Hessian. -/
theorem add_inner (hf : IsSelfConcordantOn D M f f' A T) (a : H) (α : ℝ) :
    IsSelfConcordantOn D M (fun x ↦ f x + (⟪a, x⟫_ℝ + α)) (fun x ↦ f' x + a) A T where
  __ := hf
  hasGradientAt x hx := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hf.hasGradientAt x hx).hasFDerivAt.add ((innerSL ℝ a).hasFDerivAt.add_const α)
  hasFDerivAt_gradient x hx := (hf.hasFDerivAt_gradient x hx).add_const a
  tendsto_atTop z hz := by
    have : Continuous fun x ↦ ⟪a, x⟫_ℝ + α := by fun_prop
    exact (hf.tendsto_atTop z hz).atTop_add ((this.tendsto z).mono_left nhdsWithin_le_nhds)

/-- **Adding a convex quadratic function** [Nesterov, Corollary 5.1.2][Nesterov] does not change
the constant. -/
theorem add_quadratic (hf : IsSelfConcordantOn D M f f' A T) {S : H →L[ℝ] H}
    (hS : (S : H →ₗ[ℝ] H).IsSymmetric) (hS0 : ∀ u, 0 ≤ ⟪S u, u⟫_ℝ) :
    IsSelfConcordantOn D M (fun x ↦ f x + 1 / 2 * ⟪S x, x⟫_ℝ) (fun x ↦ f' x + S x)
      (fun x ↦ A x + S) T where
  isOpen := hf.isOpen
  convex := hf.convex
  const_nonneg := hf.const_nonneg
  hasGradientAt x hx := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    refine (hf.hasGradientAt x hx).hasFDerivAt.add ?_
    refine ((S.hasFDerivAt.inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2)).congr_fderiv ?_
    ext v
    have := (hS v x).trans (real_inner_comm _ _)
    simp only [ContinuousLinearMap.coe_coe] at this
    simp [this]
    ring
  hasFDerivAt_gradient x hx := (hf.hasFDerivAt_gradient x hx).add S.hasFDerivAt
  hasFDerivAt_hessian x hx := (hf.hasFDerivAt_hessian x hx).add_const S
  inner_nonneg x hx u := by
    change 0 ≤ ⟪A x u + S u, u⟫_ℝ
    rw [inner_add_left]
    exact add_nonneg (hf.inner_nonneg x hx u) (hS0 u)
  sq_inner_le x hx u := by
    refine (hf.sq_inner_le x hx u).trans ?_
    change _ ≤ 4 * M ^ 2 * ⟪A x u + S u, u⟫_ℝ ^ 3
    have := hf.inner_nonneg x hx u
    rw [inner_add_left]
    gcongr
    linarith [hS0 u]
  tendsto_atTop z hz := by
    have : Continuous fun x ↦ 1 / 2 * ⟪S x, x⟫_ℝ := by fun_prop
    exact (hf.tendsto_atTop z hz).atTop_add ((this.tendsto z).mono_left nhdsWithin_le_nhds)

/-- **Affine invariance** [Nesterov, Theorem 5.1.2][Nesterov]: if `f` is self-concordant with the
constant `M`, so is `x ↦ f (B x + b)` on the preimage of the domain. -/
theorem comp_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hf : IsSelfConcordantOn D M f f' A T) (B : E →L[ℝ] H) (b : H) :
    IsSelfConcordantOn {x : E | B x + b ∈ D} M (fun x ↦ f (B x + b)) (fun x ↦ (B†) (f' (B x + b)))
      (fun x ↦ ((B†) ∘L A (B x + b)) ∘L B)
      (fun x ↦ ((ContinuousLinearMap.compL ℝ E H E).flip B ∘L
        ContinuousLinearMap.compL ℝ H H E (B†)) ∘L (T (B x + b) ∘L B)) where
  isOpen := hf.isOpen.preimage (by fun_prop)
  convex := by
    have := hf.convex.affine_preimage (B.toLinearMap.toAffineMap + AffineMap.const ℝ E b)
    exact this
  const_nonneg := hf.const_nonneg
  hasGradientAt x hx := by
    have hB : HasFDerivAt (fun x ↦ B x + b) B x := B.hasFDerivAt.add_const b
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hf.hasGradientAt _ hx).hasFDerivAt.comp x hB).congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.adjoint_inner_left]
  hasFDerivAt_gradient x hx := by
    have hB : HasFDerivAt (fun x ↦ B x + b) B x := B.hasFDerivAt.add_const b
    exact (B†).hasFDerivAt.comp x ((hf.hasFDerivAt_gradient _ hx).comp x hB)
  hasFDerivAt_hessian x hx := by
    have hB : HasFDerivAt (fun x ↦ B x + b) B x := B.hasFDerivAt.add_const b
    exact (((ContinuousLinearMap.compL ℝ E H E).flip B ∘L
      ContinuousLinearMap.compL ℝ H H E (B†))).hasFDerivAt.comp x
      ((hf.hasFDerivAt_hessian _ hx).comp x hB)
  inner_nonneg x hx u := by
    change 0 ≤ ⟪(B†) (A (B x + b) (B u)), u⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact hf.inner_nonneg _ hx _
  sq_inner_le x hx u := by
    change ⟪(B†) (T (B x + b) (B u) (B u)), u⟫_ℝ ^ 2 ≤
      4 * M ^ 2 * ⟪(B†) (A (B x + b) (B u)), u⟫_ℝ ^ 3
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    exact hf.sq_inner_le _ hx _
  tendsto_atTop z hz := by
    have hc : Continuous fun x ↦ B x + b := by fun_prop
    have hO : IsOpen {x : E | B x + b ∈ D} := hf.isOpen.preimage hc
    rw [hO.frontier_eq] at hz
    have h1 : B z + b ∈ frontier D := by
      rw [hf.isOpen.frontier_eq]
      exact ⟨hc.closure_preimage_subset D hz.1, hz.2⟩
    refine (hf.tendsto_atTop _ h1).comp (tendsto_nhdsWithin_iff.2
      ⟨(hc.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩)
    exact self_mem_nhdsWithin

/-- The inequality behind [Nesterov, Theorem 5.1.4][Nesterov]: if `τ² ≤ 4 L Q³`, then
`(τ + 3 G Q + 2 G³)² ≤ 4 (1 + L) (Q + G²)³`. -/
private theorem sq_third_le {τ G Q L : ℝ} (hQ : 0 ≤ Q) (hL : 0 ≤ L) (h : τ ^ 2 ≤ 4 * L * Q ^ 3) :
    (τ + 3 * G * Q + 2 * G ^ 3) ^ 2 ≤ 4 * (1 + L) * (Q + G ^ 2) ^ 3 := by
  set W := 3 * G * Q + 2 * G ^ 3 with hW
  have h1 : 2 * (τ * W) ≤ 4 * Q ^ 3 + L * W ^ 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (2 * (τ * W)) ^ 2 = 4 * W ^ 2 * τ ^ 2 := by ring
      _ ≤ 4 * W ^ 2 * (4 * L * Q ^ 3) := by gcongr
      _ ≤ (4 * Q ^ 3 + L * W ^ 2) ^ 2 := by nlinarith [sq_nonneg (4 * Q ^ 3 - L * W ^ 2)]
  have h2 : W ^ 2 + 4 * Q ^ 3 ≤ 4 * (Q + G ^ 2) ^ 3 := by
    have : 4 * (Q + G ^ 2) ^ 3 - (W ^ 2 + 4 * Q ^ 3) = 3 * (Q * G) ^ 2 := by rw [hW]; ring
    nlinarith [sq_nonneg (Q * G)]
  calc (τ + 3 * G * Q + 2 * G ^ 3) ^ 2 = τ ^ 2 + 2 * (τ * W) + W ^ 2 := by rw [hW]; ring
    _ ≤ 4 * L * Q ^ 3 + (4 * Q ^ 3 + L * W ^ 2) + W ^ 2 := by gcongr
    _ = (1 + L) * (W ^ 2 + 4 * Q ^ 3) := by ring
    _ ≤ (1 + L) * (4 * (Q + G ^ 2) ^ 3) := by gcongr
    _ = _ := by ring

/-- **The logarithmic barrier of a level set** [Nesterov, Theorem 5.1.4][Nesterov]: if
`M² (β - f x) ≤ L` on `{x ∈ D | f x < β}`, then `-log (β - f x)` is self-concordant there with the
constant `√(1 + L)`. With a lower bound `f⋆` of `f` one can take `L = M² (β - f⋆)`, Nesterov's
constant (`ConvexAnalysis.IsSelfConcordantOn.neg_log_sub_of_le`); for `M = 0` one can take `L = 0`
and needs no lower bound. The Hessian at `x` is `ω⁻¹ A x + ω⁻² f' x ⊗ f' x`, `ω = β - f x`. -/
theorem neg_log_sub (hf : IsSelfConcordantOn D M f f' A T) {β L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ D, f x < β → M ^ 2 * (β - f x) ≤ L) :
    IsSelfConcordantOn {x ∈ D | f x < β} (√(1 + L)) (fun x ↦ -log (β - f x))
      (fun x ↦ (β - f x)⁻¹ • f' x)
      (fun x ↦ (β - f x)⁻¹ • A x + ((β - f x)⁻¹) ^ 2 • (innerSL ℝ (f' x)).smulRight (f' x))
      (fderiv ℝ fun x ↦ (β - f x)⁻¹ • A x +
        ((β - f x)⁻¹) ^ 2 • (innerSL ℝ (f' x)).smulRight (f' x)) := by
  have hcf : ContinuousOn f D := fun x hx ↦ (hf.hasGradientAt x hx).continuousAt.continuousWithinAt
  have hO : IsOpen {x ∈ D | f x < β} := hcf.isOpen_inter_preimage hf.isOpen isOpen_Iio
  have hq : ∀ x u : H, ⟪((β - f x)⁻¹ • A x +
      ((β - f x)⁻¹) ^ 2 • (innerSL ℝ (f' x)).smulRight (f' x)) u, u⟫_ℝ =
      (β - f x)⁻¹ * ⟪A x u, u⟫_ℝ + ((β - f x)⁻¹) ^ 2 * ⟪f' x, u⟫_ℝ ^ 2 := fun x u ↦ by
    change ⟪(β - f x)⁻¹ • A x u + ((β - f x)⁻¹) ^ 2 • (⟪f' x, u⟫_ℝ • f' x), u⟫_ℝ = _
    simp only [inner_add_left, real_inner_smul_left]
    ring
  -- the derivative of `ω⁻¹`
  have hw : ∀ x ∈ {x ∈ D | f x < β}, HasFDerivAt (fun x ↦ (β - f x)⁻¹)
      (((β - f x)⁻¹) ^ 2 • innerSL ℝ (f' x)) x := fun x hx ↦ by
    have h0 : β - f x ≠ 0 := (sub_pos.2 hx.2).ne'
    refine ((hasDerivAt_inv h0).comp_hasFDerivAt x
      ((hf.hasGradientAt x hx.1).hasFDerivAt.const_sub β)).congr_fderiv ?_
    ext v
    simp
  refine of_hasDerivAt hO (hf.convexOn.convex_lt β) (sqrt_nonneg _) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx u ↦ ?_) (fun x hx u ↦ ?_) fun z hz ↦ ?_
  · have h0 : β - f x ≠ 0 := (sub_pos.2 hx.2).ne'
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hf.hasGradientAt x hx.1).hasFDerivAt.const_sub β).log h0).neg.congr_fderiv ?_
    ext v
    simp
  · refine ((hw x hx).smul (hf.hasFDerivAt_gradient x hx.1)).congr_fderiv ?_
    ext v
    simp [smul_smul]
  · have h1 := hw x hx
    have h2 := (hf.hasFDerivAt_hessian x hx.1).differentiableAt
    have h3 := (hf.hasFDerivAt_gradient x hx.1).differentiableAt
    have h4 : DifferentiableAt ℝ (fun x ↦ (innerSL ℝ (f' x)).smulRight (f' x)) x := by
      have h5 := (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := H) (F := H)).differentiableAt
        (innerSL ℝ (f' x), f' x)
      exact h5.comp x (((innerSL ℝ).differentiableAt.comp x h3).prodMk h3)
    exact (h1.differentiableAt.smul h2).add ((h1.differentiableAt.pow 2).smul h4)
  · rw [hq]
    have := sub_pos.2 hx.2
    have := hf.inner_nonneg x hx.1 u
    positivity
  · have h0 : 0 < β - f x := sub_pos.2 hx.2
    have hx0 : x + (0 : ℝ) • u ∈ D := by simpa using hx.1
    have e1 : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hx' : x + (0 : ℝ) • u ∈ {x ∈ D | f x < β} := by simpa using hx
    have d1 : HasDerivAt (fun t : ℝ ↦ (β - f (x + t • u))⁻¹)
        (((β - f x)⁻¹) ^ 2 * ⟪f' x, u⟫_ℝ) 0 := by
      have d0 := (hw _ hx').comp_hasDerivAt (0 : ℝ) e1
      exact d0.congr_deriv (by simp)
    have d2 : HasDerivAt (fun t : ℝ ↦ ⟪f' (x + t • u), u⟫_ℝ) ⟪A x u, u⟫_ℝ 0 :=
      (hasDerivAt_inner_apply_add_smul (hf.hasFDerivAt_gradient _ hx0)).congr_deriv (by simp)
    have d3 : HasDerivAt (fun t : ℝ ↦ ⟪A (x + t • u) u, u⟫_ℝ) ⟪T x u u, u⟫_ℝ 0 :=
      (hf.hasDerivAt_inner_hessian hx0 u u).congr_deriv (by simp)
    refine ⟨_, ((d1.mul d3).add ((d1.pow 2).mul (d2.pow 2))).congr_of_eventuallyEq
      (.of_forall fun t ↦ hq _ _), ?_⟩
    rw [hq, sq_sqrt (by positivity)]
    have h1 : ((β - f x)⁻¹ * ⟪T x u u, u⟫_ℝ) ^ 2 ≤ 4 * L * ((β - f x)⁻¹ * ⟪A x u, u⟫_ℝ) ^ 3 := by
      have h2 := hf.sq_inner_le x hx.1 u
      have h3 := pow_nonneg (hf.inner_nonneg x hx.1 u) 3
      calc _ = ((β - f x)⁻¹) ^ 2 * ⟪T x u u, u⟫_ℝ ^ 2 := by ring
        _ ≤ ((β - f x)⁻¹) ^ 2 * (4 * M ^ 2 * ⟪A x u, u⟫_ℝ ^ 3) := by gcongr
        _ = 4 * (M ^ 2 * (β - f x)) * ((β - f x)⁻¹ * ⟪A x u, u⟫_ℝ) ^ 3 := by field_simp
        _ ≤ _ := by
          have := hL x hx.1 hx.2
          have := hf.inner_nonneg x hx.1 u
          gcongr
    have h4 := sq_third_le (G := (β - f x)⁻¹ * ⟪f' x, u⟫_ℝ)
      (mul_nonneg (inv_nonneg.2 h0.le) (hf.inner_nonneg x hx.1 u)) hL0 h1
    refine le_trans (le_of_eq ?_) (h4.trans_eq ?_)
    · simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
      ring
    · ring
  · rw [hO.frontier_eq] at hz
    by_cases hzD : z ∈ D
    · have hc : ContinuousAt f z := (hf.hasGradientAt z hzD).continuousAt
      have h1 : f z = β := by
        refine le_antisymm ?_ (not_lt.1 fun h ↦ hz.2 ⟨hzD, h⟩)
        have : (𝓝[{x ∈ D | f x < β}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz.1
        have h3 : ∀ᶠ x in 𝓝[{x ∈ D | f x < β}] z, f x ≤ β :=
          eventually_mem_nhdsWithin.mono fun x hx ↦ hx.2.le
        exact le_of_tendsto (hc.mono_left nhdsWithin_le_nhds) h3
      have h2 : Tendsto (fun x ↦ β - f x) (𝓝[{x ∈ D | f x < β}] z) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono
          fun x (hx : x ∈ D ∧ f x < β) ↦ sub_pos.2 hx.2⟩
        have := (hc.tendsto.const_sub β).mono_left (nhdsWithin_le_nhds (s := {x ∈ D | f x < β}))
        rwa [h1, sub_self] at this
      exact tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h2)
    · have h1 : z ∈ frontier D := by
        rw [hf.isOpen.frontier_eq]
        exact ⟨closure_mono (sep_subset _ _) hz.1, hzD⟩
      have h2 := ((hf.tendsto_atTop z h1).mono_left
        (nhdsWithin_mono z (sep_subset D fun x ↦ f x < β))).eventually_gt_atTop β
      have h3 : 𝓝[{x ∈ D | f x < β}] z = ⊥ := by
        rw [← eventually_false_iff_eq_bot]
        filter_upwards [h2, self_mem_nhdsWithin] with x h4 h5
        exact absurd h5.2 (not_lt.2 h4.le)
      rw [h3]
      exact tendsto_bot

/-- [Nesterov, Theorem 5.1.4][Nesterov] with Nesterov's constant `√(1 + M² (β - f⋆))` for a lower
bound `f⋆ ≤ β` of `f`. -/
theorem neg_log_sub_of_le (hf : IsSelfConcordantOn D M f f' A T) {β fs : ℝ}
    (hfs : ∀ x ∈ D, fs ≤ f x) (hβ : fs ≤ β) :
    IsSelfConcordantOn {x ∈ D | f x < β} (√(1 + M ^ 2 * (β - fs))) (fun x ↦ -log (β - f x))
      (fun x ↦ (β - f x)⁻¹ • f' x)
      (fun x ↦ (β - f x)⁻¹ • A x + ((β - f x)⁻¹) ^ 2 • (innerSL ℝ (f' x)).smulRight (f' x))
      (fderiv ℝ fun x ↦ (β - f x)⁻¹ • A x +
        ((β - f x)⁻¹) ^ 2 • (innerSL ℝ (f' x)).smulRight (f' x)) :=
  hf.neg_log_sub (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hβ)) fun x hx _ ↦ by
    have := hfs x hx
    gcongr

/-- [Nesterov, Theorem 5.1.4 (2)][Nesterov], (5.1.8): the function `φ = -log (β - f)` satisfies
`⟪φ' x, u⟫² ≤ ⟪∇²φ x u, u⟫`. This is the defining inequality of a self-concordant barrier with the
parameter `1`. -/
theorem sq_inner_neg_log_sub_le (hf : IsSelfConcordantOn D M f f' A T) {β : ℝ} (hx : x ∈ D)
    (hb : f x < β) (u : H) :
    ⟪(β - f x)⁻¹ • f' x, u⟫_ℝ ^ 2 ≤ ⟪((β - f x)⁻¹ • A x +
      ((β - f x)⁻¹) ^ 2 • (innerSL ℝ (f' x)).smulRight (f' x)) u, u⟫_ℝ := by
  change _ ≤ ⟪(β - f x)⁻¹ • A x u + ((β - f x)⁻¹) ^ 2 • (⟪f' x, u⟫_ℝ • f' x), u⟫_ℝ
  simp only [inner_add_left, real_inner_smul_left]
  have := mul_nonneg (inv_nonneg.2 (sub_pos.2 hb).le) (hf.inner_nonneg x hx u)
  linarith

end IsSelfConcordantOn

/-! ### Examples -/

/-- **Affine and convex quadratic functions** are self-concordant with the constant `0`,
[Nesterov, Example 5.1.1 (1), (2)][Nesterov]. -/
theorem isSelfConcordantOn_quadratic (a : H) (α : ℝ) {S : H →L[ℝ] H}
    (hS : (S : H →ₗ[ℝ] H).IsSymmetric) (hS0 : ∀ u, 0 ≤ ⟪S u, u⟫_ℝ) :
    IsSelfConcordantOn univ 0 (fun x ↦ ⟪a, x⟫_ℝ + α + 1 / 2 * ⟪S x, x⟫_ℝ) (fun x ↦ a + S x)
      (fun _ ↦ S) (fun _ ↦ 0) := by
  simpa using ((IsSelfConcordantOn.zero le_rfl).add_inner a α).add_quadratic hS hS0

/-- **The logarithmic barrier of a half-space**: `-log (b - ⟪a, x⟫)` is standard self-concordant on
`{x | ⟪a, x⟫ < b}`, by [Nesterov, Theorem 5.1.4][Nesterov] with `M = 0`. -/
theorem isSelfConcordantOn_neg_log_sub_inner (a : H) (b : ℝ) :
    IsSelfConcordantOn {x | ⟪a, x⟫_ℝ < b} 1 (fun x ↦ -log (b - ⟪a, x⟫_ℝ))
      (fun x ↦ (b - ⟪a, x⟫_ℝ)⁻¹ • a)
      (fun x ↦ ((b - ⟪a, x⟫_ℝ)⁻¹) ^ 2 • (innerSL ℝ a).smulRight a)
      (fderiv ℝ fun x ↦ ((b - ⟪a, x⟫_ℝ)⁻¹) ^ 2 • (innerSL ℝ a).smulRight a) := by
  have h := isSelfConcordantOn_quadratic a 0 (S := 0) (fun _ _ ↦ by simp) (fun _ ↦ by simp)
  simpa using h.neg_log_sub (β := b) (L := 0) le_rfl (by simp)

/-- **The logarithm** `-log x` is standard self-concordant on `(0, ∞)`,
[Nesterov, Example 5.1.1 (3)][Nesterov]. -/
theorem isSelfConcordantOn_neg_log :
    IsSelfConcordantOn (Ioi (0 : ℝ)) 1 (fun x ↦ -log x) (fun x ↦ -x⁻¹)
      (fun x ↦ (x⁻¹) ^ 2 • ContinuousLinearMap.id ℝ ℝ)
      (fderiv ℝ fun x : ℝ ↦ (x⁻¹) ^ 2 • ContinuousLinearMap.id ℝ ℝ) := by
  have h := isSelfConcordantOn_neg_log_sub_inner (-1 : ℝ) 0
  have e : (-innerSL ℝ (1 : ℝ)).smulRight (-1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp
  simpa [e, Ioi_def] using h

/-- **The logarithmic barrier of an ellipsoid**, more generally of a convex quadratic inequality
`⟪a, x⟫ + ⟪S x, x⟫ / 2 < b`, is standard self-concordant, [Nesterov, Example 5.1.1 (4)][Nesterov].
-/
theorem isSelfConcordantOn_neg_log_sub_quadratic (a : H) (b : ℝ) {S : H →L[ℝ] H}
    (hS : (S : H →ₗ[ℝ] H).IsSymmetric) (hS0 : ∀ u, 0 ≤ ⟪S u, u⟫_ℝ) :
    IsSelfConcordantOn {x : H | ⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ < b} 1
      (fun x ↦ -log (b - (⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ)))
      (fun x ↦ (b - (⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ))⁻¹ • (a + S x))
      (fun x ↦ (b - (⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ))⁻¹ • S +
        ((b - (⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ))⁻¹) ^ 2 • (innerSL ℝ (a + S x)).smulRight (a + S x))
      (fderiv ℝ fun x ↦ (b - (⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ))⁻¹ • S +
        ((b - (⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ))⁻¹) ^ 2 •
          (innerSL ℝ (a + S x)).smulRight (a + S x)) := by
  have h := (isSelfConcordantOn_quadratic a 0 hS hS0).neg_log_sub (β := b) (L := 0) le_rfl
    (by simp)
  simpa only [mem_univ, true_and, add_zero, sqrt_one] using h

/-- **Strongly convex functions with a bounded third derivative** are self-concordant with the
constant `L / (2 μ^(3/2))`, [Nesterov, Example 5.1.1 (6)][Nesterov]. -/
theorem isSelfConcordantOn_of_strongly_convex {f : H → ℝ} {f' : H → H} {A : H → H →L[ℝ] H}
    {T : H → H →L[ℝ] H →L[ℝ] H} {μ L : ℝ} (hμ : 0 < μ) (hf : ∀ x, HasGradientAt f (f' x) x)
    (hA : ∀ x, HasFDerivAt f' (A x) x) (hT : ∀ x, HasFDerivAt A (T x) x)
    (hm : ∀ x u, μ * ‖u‖ ^ 2 ≤ ⟪A x u, u⟫_ℝ) (hL : ∀ x, ‖T x‖ ≤ L) :
    IsSelfConcordantOn univ (L / (2 * √μ ^ 3)) f f' A T where
  isOpen := isOpen_univ
  convex := convex_univ
  const_nonneg := by
    have := (norm_nonneg (T 0)).trans (hL 0)
    positivity
  hasGradientAt x _ := hf x
  hasFDerivAt_gradient x _ := hA x
  hasFDerivAt_hessian x _ := hT x
  inner_nonneg x _ u := le_trans (by positivity) (hm x u)
  sq_inner_le x _ u := by
    have hL0 := (norm_nonneg (T 0)).trans (hL 0)
    have h1 : |⟪T x u u, u⟫_ℝ| ≤ L * ‖u‖ ^ 3 := by
      calc _ ≤ ‖T x u u‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖T x‖ * ‖u‖ * ‖u‖ * ‖u‖ := by gcongr; exact (T x).le_opNorm₂ u u
        _ ≤ L * ‖u‖ * ‖u‖ * ‖u‖ := by gcongr; exact hL x
        _ = _ := by ring
    have e : 4 * (L / (2 * √μ ^ 3)) ^ 2 = L ^ 2 / μ ^ 3 := by
      rw [div_pow, mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, sq_sqrt hμ.le]
      field_simp
      ring
    rw [e, ← sq_abs]
    calc _ ≤ (L * ‖u‖ ^ 3) ^ 2 := by gcongr
      _ = L ^ 2 / μ ^ 3 * (μ * ‖u‖ ^ 2) ^ 3 := by field_simp
      _ ≤ _ := by gcongr; exact hm x u
  tendsto_atTop z hz := by simp at hz

end ConvexAnalysis
