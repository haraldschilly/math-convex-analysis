/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Cubic regularization of Newton's method

The cubic regularization of Newton's method of Nesterov and Polyak [NP] minimizes a function
`f : H → ℝ` on a real Hilbert space with gradient `g` (`∀ x, HasGradientAt f (g x) x`) and
Hessian `A` (`∀ x, HasFDerivAt g (A x) x`) that is `L`-Lipschitz, `‖A x - A y‖ ≤ L ‖x - y‖`.
A step from `x` minimizes the cubic model `m_x h = f x + ⟪g x, h⟫ + 1/2 ⟪A x h, h⟫ + M/6 ‖h‖³`
over `h` and moves to `x + h`. For `M ≥ L` the model lies above `f`, each step decreases `f` by
`M/12 ‖h‖³`, and `‖h‖` bounds both the gradient and the negative part of the Hessian at the new
point. For `f` bounded below this gives global convergence to second-order stationary points,
with the rate `O(N^(-2/3))` for the gradient; for convex `f` the values converge at the rate
`O(1 / N²)`.

## Main definitions

* `ConvexAnalysis.cubicModel f g A M x h`: the cubic model `m_x h`.
* `ConvexAnalysis.IsCubicNewtonStep g A M x h`: `h` satisfies the first-order condition
  `g x + A x h + (M/2 ‖h‖) h = 0` and the second-order condition `A x + (M/2 ‖h‖) I ⪰ 0`, written
  `-(M/2 ‖h‖ ‖v‖²) ≤ ⟪A x v, v⟫` for all `v`. For `M ≥ 0` these are exactly the global
  minimizers of the model (`ConvexAnalysis.isMinOn_cubicModel_iff`).

## Main statements

Taylor bounds for a Lipschitz Hessian [NP03, Lemma 1]:
* `ConvexAnalysis.norm_sub_sub_le_of_lipschitz_hessian`: `‖g (x + h) - g x - A x h‖ ≤ L/2 ‖h‖²`.
* `ConvexAnalysis.abs_sub_sub_le_of_lipschitz_hessian`:
  `|f (x + h) - f x - ⟪g x, h⟫ - 1/2 ⟪A x h, h⟫| ≤ L/6 ‖h‖³`, hence `f (x + h) ≤ m_x h` for
  `M ≥ L` (`ConvexAnalysis.le_cubicModel`).
* `ConvexAnalysis.isSymmetric_of_hasFDerivAt_gradient`: the Hessian is symmetric.

The model [NP03, Section 2 and Section 5.1]:
* `ConvexAnalysis.exists_isMinOn_cubicModel`: in finite dimension the model has a global
  minimizer for `M > 0`; so a step exists (`ConvexAnalysis.exists_isCubicNewtonStep`).
* `ConvexAnalysis.isMinOn_cubicModel_iff`: for symmetric `A x` and `M ≥ 0`, `h` is a global
  minimizer of the model iff `IsCubicNewtonStep g A M x h`. The necessity of the second-order
  condition is [NP03, Proposition 1]; `ConvexAnalysis.cubicModel_sub_cubicModel` is the identity
  behind both directions.
* `ConvexAnalysis.IsCubicNewtonStep.cubicModel_le`: `m_x h ≤ f x - M/12 ‖h‖³`
  [NP03, Lemma 4]; `ConvexAnalysis.IsCubicNewtonStep.inner_nonpos`: `⟪g x, h⟫ ≤ 0`
  [NP03, Lemma 2].

One step `x ↦ x + h`:
* `ConvexAnalysis.IsCubicNewtonStep.apply_add_le`: `f (x + h) ≤ f x - M/12 ‖h‖³` for `M ≥ L`.
* `ConvexAnalysis.IsCubicNewtonStep.apply_add_le_add`: `f (x + h) ≤ f y + (L + M)/6 ‖y - x‖³`
  for every `y`, for `M ≥ L` [NP03, Lemma 4].
* `ConvexAnalysis.IsCubicNewtonStep.norm_gradient_le`: `‖g (x + h)‖ ≤ (L + M)/2 ‖h‖²`
  [NP03, Lemma 3].
* `ConvexAnalysis.IsCubicNewtonStep.neg_le_inner_hessian`: `A (x + h) ⪰ -((2 L + M)/2 ‖h‖) I`
  [NP03, Lemma 5].

The method `x (k + 1) = x k + h k` with `IsCubicNewtonStep g A M (x k) (h k)`, `0 < M`, `L ≤ M`,
for `f ≥ m` [NP03, Theorem 1 and Theorem 2]:
* `ConvexAnalysis.cubicNewton_sum_norm_pow_le`, `ConvexAnalysis.cubicNewton_tsum_norm_pow_le`:
  `∑ ‖h k‖³ ≤ 12 (f (x 0) - m) / M`.
* `ConvexAnalysis.cubicNewton_tendsto_step`, `ConvexAnalysis.cubicNewton_tendsto_gradient`:
  `h k → 0` and `g (x k) → 0`.
* `ConvexAnalysis.cubicNewton_rate`: for every `N` some `k ≤ N` has
  `‖g (x (k + 1))‖ ≤ (L + M)/2 D^(2/3)` and `A (x (k + 1)) ⪰ -((2 L + M)/2 D^(1/3)) I`, where
  `D = 12 (f (x 0) - m) / (M (N + 1))`.
* `ConvexAnalysis.cubicNewton_eq_zero_and_isPositive_of_mapClusterPt`: every cluster point `z`
  of the iterates is second-order stationary, `g z = 0` and `A z ⪰ 0`.
* `ConvexAnalysis.cubicNewton_rate_of_starConvex`, `ConvexAnalysis.cubicNewton_rate_of_convexOn`:
  for `f` convex (or star-convex with respect to `x⋆`) and `‖y - x⋆‖ ≤ D` on the level set
  `{y | f y ≤ f (x 0)}`, `f (x (k + 1)) - f x⋆ ≤ 9 (L + M) D³ / (2 (k + 4)²)` [NP03, Theorem 4].

## Implementation notes

* The Hessian is a function `A : H → H →L[ℝ] H` with `HasFDerivAt g (A x) x`, as the gradient is
  a function `f'` in `ConvexAnalysis.Algorithms`; the Lipschitz condition is
  `∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖` with `L : ℝ`. The order `A ⪰ -c I` is written
  `∀ v, -(c * ‖v‖ ^ 2) ≤ ⟪A v, v⟫`, which needs no symmetry; where symmetry is available the
  results also give Mathlib's `ContinuousLinearMap.IsPositive`
  (`ConvexAnalysis.IsCubicNewtonStep.isPositive`, the cluster point theorem). Symmetry of `A x`
  follows from `second_derivative_symmetric`; the results on the model alone take it as a
  hypothesis `(A x : H →ₗ[ℝ] H).IsSymmetric`.
* The theorems on the method hold for any steps satisfying the two conditions, so for every
  choice of global minimizers of the model, and in any Hilbert space; only the existence of the
  steps needs finite dimension. [NP] allow a parameter `M k ∈ [L₀, 2 L]` chosen by a line
  search; here `M` is a constant with `M ≥ L`. For `M = 2 L` the convex rate is the bound
  `27 L D³ / (2 (k + 3)²)` of [NP03, Theorem 4] at `x k`, `k ≥ 1`; here `D` bounds the distance
  to `x⋆` on the level set instead of the diameter, and `x⋆` need not be a minimizer.
* The constants were derived along [NP03] and checked against it: `M/12` in the decrease,
  `(L + M)/2` for the gradient, `(2 L + M)/2` for the Hessian.
* The second-order condition at a global minimizer `h ≠ 0` comes from comparing with the points
  `y` with `‖y‖ = ‖h‖`, where `cubicModel_sub_cubicModel` leaves only the quadratic term, and a
  continuity argument for the directions orthogonal to `h`.
* On 2026-11-30 Mathlib had no Newton-type methods, and no open or closed PR for "cubic
  regularization", "Newton method" (the hits are Newton polygons and Newton identities) or
  "Lipschitz Hessian"; PR #42957 ("Hessian", differential geometry) is unrelated. optlib has no
  Newton-type methods; nothing was adapted.

## References

* [NP] Yu. Nesterov, B. T. Polyak, *Cubic regularization of Newton method and its global
  performance*, Math. Program. 108 (2006), 177–205.
* [NP03] Yu. Nesterov, B. T. Polyak, *Cubic regularization of a Newton scheme and its global
  performance*, CORE Discussion Paper 2003/41, Université catholique de Louvain, 2003, the
  preprint of [NP]. Lemma and theorem numbers are cited from this preprint.
* [N] Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer, 2018, Chapter 4.

## Tags

Newton's method, cubic regularization, Lipschitz Hessian, second-order stationary point
-/

@[expose] public section

open Set Filter Topology Finset
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A continuous real function that is nonnegative off one point is nonnegative everywhere. -/
private theorem nonneg_of_forall_ne {q : ℝ → ℝ} (hq : Continuous q) {c : ℝ}
    (h : ∀ ε ≠ c, 0 ≤ q ε) (ε : ℝ) : 0 ≤ q ε := by
  have hcl : closure ({c}ᶜ : Set ℝ) ⊆ {ε | 0 ≤ q ε} :=
    (isClosed_le continuous_const hq).closure_subset_iff.2 fun ε hε ↦ h ε hε
  exact hcl ((dense_compl_singleton c).closure_eq ▸ mem_univ ε)

/-- `a³ ≤ D` gives `a ≤ D ^ (1 / 3)` and `a² ≤ D ^ (2 / 3)` for `a ≥ 0`. -/
private theorem le_rpow_one_div_three {a D : ℝ} (ha : 0 ≤ a) (h : a ^ 3 ≤ D) :
    a ≤ D ^ (1 / 3 : ℝ) ∧ a ^ 2 ≤ D ^ (2 / 3 : ℝ) := by
  have h1 : a ≤ D ^ (1 / 3 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha] at this
    norm_num at this
    exact this
  refine ⟨h1, ?_⟩
  calc a ^ 2 ≤ (D ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ ha h1 2
    _ = D ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans (by positivity) h)]
      norm_num

section Model

variable {f : H → ℝ} {g : H → H} {A : H → H →L[ℝ] H} {L M : ℝ}

/-- **Taylor bound for the gradient** [NP03, Lemma 1]: if `A` is the derivative of `g` and
`L`-Lipschitz, then `‖g (x + h) - g x - A x h‖ ≤ L/2 ‖h‖²`. -/
theorem norm_sub_sub_le_of_lipschitz_hessian (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (x h : H) :
    ‖g (x + h) - g x - A x h‖ ≤ L / 2 * ‖h‖ ^ 2 := by
  set ψ : ℝ → H := fun t ↦ g (x + t • h) - g x - t • A x h
  have hψ : ∀ t, HasDerivAt ψ (A (x + t • h) h - A x h) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 := (hA (x + t • h)).comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t : ℝ ↦ t • A x h) (A x h) t := by
      simpa using (hasDerivAt_id t).smul_const (A x h)
    exact (h2.sub_const (g x)).sub h3
  have hB : ∀ t, HasDerivAt (fun t : ℝ ↦ L / 2 * t ^ 2 * ‖h‖ ^ 2) (L * t * ‖h‖ ^ 2) t := by
    intro t
    have := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖h‖ ^ 2)
    convert this using 1
    push_cast
    ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖A (x + t • h) h - A x h‖ ≤ L * t * ‖h‖ ^ 2 := by
    intro t ht
    rw [← sub_apply]
    calc ‖(A (x + t • h) - A x) h‖ ≤ ‖A (x + t • h) - A x‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * ‖x + t • h - x‖ * ‖h‖ := mul_le_mul_of_nonneg_right (hL _ _) (norm_nonneg h)
      _ = L * t * ‖h‖ ^ 2 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1) (f := ψ)
    (fun t _ ↦ (hψ t).continuousAt.continuousWithinAt) (fun t _ ↦ (hψ t).hasDerivWithinAt)
    (B := fun t ↦ L / 2 * t ^ 2 * ‖h‖ ^ 2) (by simp [ψ]) hB hbound
    (right_mem_Icc.2 zero_le_one)
  simpa [ψ] using key

/-- The **cubic model** of `f` at `x` [NP, Section 2]:
`m_x h = f x + ⟪g x, h⟫ + 1/2 ⟪A x h, h⟫ + M/6 ‖h‖³`, the second-order Taylor polynomial of `f`
at `x` plus the cubic regularization term. It depends on `f`, `g` and `A` only through their
values at `x`. -/
noncomputable def cubicModel (f : H → ℝ) (g : H → H) (A : H → H →L[ℝ] H) (M : ℝ) (x h : H) :
    ℝ :=
  f x + ⟪g x, h⟫_ℝ + 1 / 2 * ⟪A x h, h⟫_ℝ + M / 6 * ‖h‖ ^ 3

/-- The cubic model at `h = 0` is `f x`. -/
@[simp]
theorem cubicModel_zero (x : H) : cubicModel f g A M x 0 = f x := by
  simp [cubicModel]

/-- A **cubic Newton step** `h` at `x` [NP, Section 2]: `h` satisfies the first-order condition
`g x + A x h + (M/2 ‖h‖) h = 0` and the second-order condition `A x + (M/2 ‖h‖) I ⪰ 0` of a global
minimizer of the cubic model. For symmetric `A x` and `M ≥ 0` these are exactly the global
minimizers (`ConvexAnalysis.isMinOn_cubicModel_iff`). -/
structure IsCubicNewtonStep (g : H → H) (A : H → H →L[ℝ] H) (M : ℝ) (x h : H) : Prop where
  /-- The first-order condition `g x + A x h + (M/2 ‖h‖) h = 0`. -/
  add_add_smul_eq_zero : g x + A x h + (M / 2 * ‖h‖) • h = 0
  /-- The second-order condition `A x + (M/2 ‖h‖) I ⪰ 0`. -/
  neg_le_inner : ∀ v, -(M / 2 * ‖h‖ * ‖v‖ ^ 2) ≤ ⟪A x v, v⟫_ℝ

namespace IsCubicNewtonStep

variable {x h : H}

/-- The first-order condition paired with the step:
`⟪g x, h⟫ = -⟪A x h, h⟫ - M/2 ‖h‖³` [NP03, Section 2]. -/
theorem inner_eq (hs : IsCubicNewtonStep g A M x h) :
    ⟪g x, h⟫_ℝ = -⟪A x h, h⟫_ℝ - M / 2 * ‖h‖ ^ 3 := by
  have := congrArg (fun w ↦ ⟪w, h⟫_ℝ) hs.add_add_smul_eq_zero
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inner_zero_left] at this
  linarith

/-- A cubic Newton step is a direction of descent in the weak sense `⟪g x, h⟫ ≤ 0`
[NP03, Lemma 2]. -/
theorem inner_nonpos (hs : IsCubicNewtonStep g A M x h) : ⟪g x, h⟫_ℝ ≤ 0 := by
  have := hs.neg_le_inner h
  rw [hs.inner_eq]
  linarith

/-- The value of the model at a cubic Newton step: `m_x h ≤ f x - M/12 ‖h‖³` [NP03, Lemma 4]. -/
theorem cubicModel_le (hs : IsCubicNewtonStep g A M x h) :
    cubicModel f g A M x h ≤ f x - M / 12 * ‖h‖ ^ 3 := by
  have h1 := hs.inner_eq
  have h2 := hs.neg_le_inner h
  rw [cubicModel]
  linarith

/-- **The gradient after a cubic Newton step** [NP03, Lemma 3]:
`‖g (x + h)‖ ≤ (L + M)/2 ‖h‖²` for an `L`-Lipschitz Hessian and `M ≥ 0`. -/
theorem norm_gradient_le (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hM : 0 ≤ M) (hs : IsCubicNewtonStep g A M x h) :
    ‖g (x + h)‖ ≤ (L + M) / 2 * ‖h‖ ^ 2 := by
  have e : g (x + h) = (g (x + h) - g x - A x h) - (M / 2 * ‖h‖) • h := by
    linear_combination (norm := module) hs.add_add_smul_eq_zero
  have h1 : ‖(M / 2 * ‖h‖) • h‖ = M / 2 * ‖h‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  rw [e]
  linarith [norm_sub_le (g (x + h) - g x - A x h) ((M / 2 * ‖h‖) • h),
    norm_sub_sub_le_of_lipschitz_hessian hA hL x h]

/-- **The Hessian after a cubic Newton step** [NP03, Lemma 5]:
`A (x + h) ⪰ -((2 L + M)/2 ‖h‖) I` for an `L`-Lipschitz Hessian, that is
`λ_min (A (x + h)) ≥ -(L + M/2) ‖h‖`. -/
theorem neg_le_inner_hessian (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hs : IsCubicNewtonStep g A M x h) (v : H) :
    -((2 * L + M) / 2 * ‖h‖ * ‖v‖ ^ 2) ≤ ⟪A (x + h) v, v⟫_ℝ := by
  have h1 := hs.neg_le_inner v
  have h2 : |⟪(A (x + h) - A x) v, v⟫_ℝ| ≤ L * ‖h‖ * ‖v‖ ^ 2 := by
    calc _ ≤ ‖(A (x + h) - A x) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖A (x + h) - A x‖ * ‖v‖ * ‖v‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * ‖x + h - x‖ * ‖v‖ * ‖v‖ := by
          gcongr
          exact hL _ _
      _ = L * ‖h‖ * ‖v‖ ^ 2 := by
          rw [add_sub_cancel_left]
          ring
  rw [sub_apply, inner_sub_left] at h2
  linarith [(abs_le.1 h2).1]

/-- The second-order condition of a cubic Newton step in the form `A x + (M/2 ‖h‖) I ⪰ 0` of
[NP03, Proposition 1], with Mathlib's `ContinuousLinearMap.IsPositive`, for symmetric `A x`. -/
theorem isPositive (hs : IsCubicNewtonStep g A M x h) (hAs : (A x : H →ₗ[ℝ] H).IsSymmetric) :
    (A x + (M / 2 * ‖h‖) • (1 : H →L[ℝ] H)).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).2 ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
  · have := hAs u v
    simp only [ContinuousLinearMap.coe_coe] at this ⊢
    simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, this]
  · have := hs.neg_le_inner v
    simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith

end IsCubicNewtonStep

/-- The **model around a point of the first-order condition**: if `A x` is symmetric and
`g x + A x h + (M/2 ‖h‖) h = 0`, then for every `y`
`m_x y - m_x h = 1/2 ⟪A x (y - h), y - h⟫ + M/4 ‖h‖ ‖y - h‖² + M/12 (‖y‖ - ‖h‖)² (2 ‖y‖ + ‖h‖)`.
This is the identity behind [NP03, Theorem 10]. -/
theorem cubicModel_sub_cubicModel {x h : H} (hAs : (A x : H →ₗ[ℝ] H).IsSymmetric)
    (h0 : g x + A x h + (M / 2 * ‖h‖) • h = 0) (y : H) :
    cubicModel f g A M x y - cubicModel f g A M x h =
      1 / 2 * ⟪A x (y - h), y - h⟫_ℝ + M / 4 * ‖h‖ * ‖y - h‖ ^ 2 +
        M / 12 * (‖y‖ - ‖h‖) ^ 2 * (2 * ‖y‖ + ‖h‖) := by
  have hG : g x = -A x h - (M / 2 * ‖h‖) • h := by
    linear_combination (norm := module) h0
  have e1 : ⟪A x y, h⟫_ℝ = ⟪A x h, y⟫_ℝ := by
    have := hAs h y
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this, real_inner_comm]
  have e2 : ‖y - h‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, h⟫_ℝ + ‖h‖ ^ 2 := norm_sub_sq_real y h
  have e3 : ⟪h, h⟫_ℝ = ‖h‖ ^ 2 := real_inner_self_eq_norm_sq h
  have e4 : ⟪h, y⟫_ℝ = ⟪y, h⟫_ℝ := real_inner_comm y h
  simp only [cubicModel, hG, map_sub, inner_sub_left, inner_sub_right, inner_neg_left,
    real_inner_smul_left, e1, e2, e3, e4]
  ring

/-- A cubic Newton step is a **global minimizer of the cubic model**, for symmetric `A x` and
`M ≥ 0` [NP03, Section 5.1]. -/
theorem IsCubicNewtonStep.isMinOn {x h : H} (hs : IsCubicNewtonStep g A M x h)
    (hAs : (A x : H →ₗ[ℝ] H).IsSymmetric) (hM : 0 ≤ M) :
    IsMinOn (cubicModel f g A M x) univ h := by
  refine isMinOn_univ_iff.2 fun y ↦ ?_
  have e := cubicModel_sub_cubicModel (f := f) hAs hs.add_add_smul_eq_zero y
  have h1 := hs.neg_le_inner (y - h)
  have h2 : 0 ≤ M / 12 * (‖y‖ - ‖h‖) ^ 2 * (2 * ‖y‖ + ‖h‖) := by positivity
  linarith

/-- **Optimality conditions for the cubic model** [NP03, Section 2 and Proposition 1]: a global
minimizer `h` of the model, for symmetric `A x`, satisfies `g x + A x h + (M/2 ‖h‖) h = 0` and
`A x + (M/2 ‖h‖) I ⪰ 0`. No sign condition on `M` is needed. -/
theorem IsMinOn.isCubicNewtonStep {x h : H} (hAs : (A x : H →ₗ[ℝ] H).IsSymmetric)
    (hmin : IsMinOn (cubicModel f g A M x) univ h) : IsCubicNewtonStep g A M x h := by
  -- the first-order condition, by Fermat's rule
  have h0 : g x + A x h + (M / 2 * ‖h‖) • h = 0 := by
    set w := g x + A x h + (M / 2 * ‖h‖) • h with hw
    have hd1 : HasFDerivAt (fun y : H ↦ ⟪g x, y⟫_ℝ) (innerSL ℝ (g x)) h :=
      (innerSL ℝ (g x)).hasFDerivAt
    have hd2 := ((A x).hasFDerivAt (x := h)).inner ℝ (hasFDerivAt_id h)
    have hd3 : HasFDerivAt (fun y : H ↦ ‖y‖ ^ 3) ((3 * ‖h‖) • innerSL ℝ h) h := by
      have := hasFDerivAt_norm_rpow h (p := 3) (by norm_num)
      convert this using 1
      · funext y
        norm_cast
      · norm_num
    have hd : HasFDerivAt (cubicModel f g A M x) _ h :=
      ((hd1.const_add (f x)).add (hd2.const_mul (1 / 2))).add (hd3.const_mul (M / 6))
    have hz := DFunLike.congr_fun ((hmin.isLocalMin univ_mem).hasFDerivAt_eq_zero hd) w
    have e1 : ⟪A x w, h⟫_ℝ = ⟪A x h, w⟫_ℝ := by
      have := hAs h w
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [this, real_inner_comm]
    simp only [one_div, id_eq, add_apply, coe_innerSL_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul, zero_apply] at hz
    have hww : ⟪w, w⟫_ℝ = 0 := by
      nth_rewrite 1 [hw]
      rw [inner_add_left, inner_add_left, real_inner_smul_left]
      linarith
    exact inner_self_eq_zero.1 hww
  refine ⟨h0, fun v ↦ ?_⟩
  have hnn : ∀ y, 0 ≤ cubicModel f g A M x y - cubicModel f g A M x h :=
    fun y ↦ sub_nonneg.2 (isMinOn_univ_iff.1 hmin y)
  rcases eq_or_ne h 0 with rfl | hh
  · -- `h = 0`: compare with the points `ε v`
    have hq : ∀ ε ≠ (0 : ℝ), 0 ≤ ⟪A x v, v⟫_ℝ + M / 3 * |ε| * ‖v‖ ^ 3 := by
      intro ε hε
      have h1 := hnn (ε • v)
      rw [cubicModel_sub_cubicModel hAs h0] at h1
      simp only [sub_zero, norm_zero, mul_zero, zero_mul, add_zero, map_smul,
        real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs] at h1
      have hε2 : 0 < ε ^ 2 := by positivity
      have h2 : 0 ≤ ε ^ 2 * (⟪A x v, v⟫_ℝ + M / 3 * |ε| * ‖v‖ ^ 3) := by
        have : |ε| ^ 2 = ε ^ 2 := sq_abs ε
        nlinarith
      exact (mul_nonneg_iff_of_pos_left hε2).1 h2
    have := nonneg_of_forall_ne (by fun_prop) hq 0
    simpa using this
  · -- `h ≠ 0`: compare with the points `y` with `‖y‖ = ‖h‖`
    have hr : 0 < ‖h‖ := norm_pos_iff.2 hh
    have key : ∀ u, ⟪h, u⟫_ℝ ≠ 0 → 0 ≤ ⟪A x u, u⟫_ℝ + M / 2 * ‖h‖ * ‖u‖ ^ 2 := by
      intro u hu
      have hu0 : u ≠ 0 := by
        rintro rfl
        simp at hu
      have hu2 : 0 < ‖u‖ ^ 2 := by positivity
      set t := -2 * ⟪h, u⟫_ℝ / ‖u‖ ^ 2 with ht_def
      have ht : t ≠ 0 := by
        simp only [ht_def]
        exact div_ne_zero (mul_ne_zero (by norm_num) hu) hu2.ne'
      have htu : t * ‖u‖ ^ 2 = -2 * ⟪h, u⟫_ℝ := div_mul_cancel₀ _ hu2.ne'
      have hn : ‖h + t • u‖ = ‖h‖ := by
        have : ‖h + t • u‖ ^ 2 = ‖h‖ ^ 2 := by
          rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
            sq_abs]
          linear_combination t * htu
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
      have h1 := hnn (h + t • u)
      rw [cubicModel_sub_cubicModel hAs h0, add_sub_cancel_left, hn, sub_self] at h1
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at h1
      have ht2 : 0 < t ^ 2 := by positivity
      have h2 : 0 ≤ t ^ 2 * (⟪A x u, u⟫_ℝ + M / 2 * ‖h‖ * ‖u‖ ^ 2) := by nlinarith
      exact (mul_nonneg_iff_of_pos_left ht2).1 h2
    have hq : ∀ ε ≠ -⟪h, v⟫_ℝ / ‖h‖ ^ 2,
        0 ≤ ⟪A x (v + ε • h), v + ε • h⟫_ℝ + M / 2 * ‖h‖ * ‖v + ε • h‖ ^ 2 := by
      intro ε hε
      apply key
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      intro h'
      apply hε
      field_simp
      linarith
    have := nonneg_of_forall_ne (by fun_prop) hq 0
    simp only [zero_smul, add_zero] at this
    linarith

/-- **Characterization of the global minimizers of the cubic model** [NP03, Section 5.1]: for
symmetric `A x` and `M ≥ 0`, `h` is a global minimizer of the model iff it is a cubic Newton
step. -/
theorem isMinOn_cubicModel_iff {x h : H} (hAs : (A x : H →ₗ[ℝ] H).IsSymmetric) (hM : 0 ≤ M) :
    IsMinOn (cubicModel f g A M x) univ h ↔ IsCubicNewtonStep g A M x h :=
  ⟨IsMinOn.isCubicNewtonStep hAs, fun hs ↦ hs.isMinOn hAs hM⟩

/-- **Existence of a global minimizer of the cubic model** in finite dimension for `M > 0`: the
model is continuous and coercive. -/
theorem exists_isMinOn_cubicModel [FiniteDimensional ℝ H] (hM : 0 < M) (x : H) :
    ∃ h, IsMinOn (cubicModel f g A M x) univ h := by
  have hc : Continuous (cubicModel f g A M x) := by
    unfold cubicModel
    fun_prop
  set R := max 1 (6 * (‖A x‖ + ‖g x‖) / M)
  have hev : ∀ᶠ y in cocompact H, cubicModel f g A M x 0 ≤ cubicModel f g A M x y := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)] with y hy
    have hy1 : 1 ≤ ‖y‖ := (le_max_left _ _).trans hy
    have hy2 : 6 * (‖A x‖ + ‖g x‖) ≤ M * ‖y‖ := by
      have := (le_max_right _ _).trans hy
      rw [div_le_iff₀ hM] at this
      linarith
    have h1 : -(‖g x‖ * ‖y‖) ≤ ⟪g x, y⟫_ℝ := (abs_le.1 (abs_real_inner_le_norm _ _)).1
    have h2 : -(‖A x‖ * ‖y‖ * ‖y‖) ≤ ⟪A x y, y⟫_ℝ := by
      have h3 := (abs_le.1 (abs_real_inner_le_norm (A x y) y)).1
      have h4 : ‖A x y‖ ≤ ‖A x‖ * ‖y‖ := (A x).le_opNorm y
      nlinarith [norm_nonneg y]
    rw [cubicModel_zero, cubicModel]
    have h5 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg ‖y‖)
    have h6 : 0 ≤ ‖g x‖ * (‖y‖ ^ 2 - ‖y‖) := mul_nonneg (norm_nonneg _) (by nlinarith)
    have h7 : 0 ≤ ‖A x‖ * ‖y‖ ^ 2 := by positivity
    nlinarith
  obtain ⟨h, hh⟩ := hc.exists_forall_le' 0 hev
  exact ⟨h, isMinOn_univ_iff.2 hh⟩

end Model

section Hessian

variable [CompleteSpace H] {f : H → ℝ} {g : H → H} {A : H → H →L[ℝ] H} {L M : ℝ}

/-- The **Hessian is symmetric**: the derivative `B` of the gradient `g` of `f` at `x` satisfies
`⟪B v, w⟫ = ⟪v, B w⟫`. This is Mathlib's `second_derivative_symmetric`. -/
theorem isSymmetric_of_hasFDerivAt_gradient (hg : ∀ x, HasGradientAt f (g x) x) {x : H}
    {B : H →L[ℝ] H} (hB : HasFDerivAt g B x) : (B : H →ₗ[ℝ] H).IsSymmetric := by
  have h2 : HasFDerivAt (fun y ↦ (InnerProductSpace.toDual ℝ H (g y) : H →L[ℝ] ℝ))
      ((innerSL ℝ).comp B) x := by
    convert (innerSL ℝ (E := H)).hasFDerivAt.comp x hB using 1
    ext y v
    rfl
  intro v w
  have := second_derivative_symmetric (fun y ↦ (hg y).hasFDerivAt) h2 v w
  exact this.trans (real_inner_comm _ _)

/-- **Taylor bound for the function** [NP03, Lemma 1]: for `f` with gradient `g` and an
`L`-Lipschitz Hessian `A`, `|f (x + h) - f x - ⟪g x, h⟫ - 1/2 ⟪A x h, h⟫| ≤ L/6 ‖h‖³`. -/
theorem abs_sub_sub_le_of_lipschitz_hessian (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (x h : H) :
    |f (x + h) - f x - ⟪g x, h⟫_ℝ - 1 / 2 * ⟪A x h, h⟫_ℝ| ≤ L / 6 * ‖h‖ ^ 3 := by
  set φ : ℝ → ℝ := fun t ↦ f (x + t • h) - f x - t * ⟪g x, h⟫_ℝ - 1 / 2 * t ^ 2 * ⟪A x h, h⟫_ℝ
  have hφ : ∀ t, HasDerivAt φ ⟪g (x + t • h) - g x - A x (t • h), h⟫_ℝ t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 := (hg (x + t • h)).hasFDerivAt.comp_hasDerivAt t h1
    rw [InnerProductSpace.toDual_apply_apply] at h2
    have h3 : HasDerivAt (fun t : ℝ ↦ t * ⟪g x, h⟫_ℝ) ⟪g x, h⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g x, h⟫_ℝ
    have h4 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * t ^ 2 * ⟪A x h, h⟫_ℝ) (t * ⟪A x h, h⟫_ℝ) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const ⟪A x h, h⟫_ℝ
      convert this using 1
      push_cast
      ring
    refine (((h2.sub_const (f x)).sub h3).sub h4).congr_deriv ?_
    rw [map_smul, inner_sub_left, inner_sub_left, real_inner_smul_left]
  have hB : ∀ t, HasDerivAt (fun t : ℝ ↦ L / 6 * t ^ 3 * ‖h‖ ^ 3) (L / 2 * t ^ 2 * ‖h‖ ^ 3) t := by
    intro t
    have := ((hasDerivAt_pow 3 t).const_mul (L / 6)).mul_const (‖h‖ ^ 3)
    convert this using 1
    push_cast
    ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖⟪g (x + t • h) - g x - A x (t • h), h⟫_ℝ‖ ≤ L / 2 * t ^ 2 * ‖h‖ ^ 3 := by
    intro t ht
    rw [Real.norm_eq_abs]
    calc _ ≤ ‖g (x + t • h) - g x - A x (t • h)‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ L / 2 * ‖t • h‖ ^ 2 * ‖h‖ := mul_le_mul_of_nonneg_right
          (norm_sub_sub_le_of_lipschitz_hessian hA hL x (t • h)) (norm_nonneg h)
      _ = L / 2 * t ^ 2 * ‖h‖ ^ 3 := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1) (f := φ)
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt) (fun t _ ↦ (hφ t).hasDerivWithinAt)
    (B := fun t ↦ L / 6 * t ^ 3 * ‖h‖ ^ 3) (by simp [φ]) hB hbound
    (right_mem_Icc.2 zero_le_one)
  simpa [φ, Real.norm_eq_abs] using key

/-- The **cubic model lies above `f`** for `M ≥ L`: `f (x + h) ≤ m_x h` [NP03, Lemma 4]. -/
theorem le_cubicModel (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hLM : L ≤ M) (x h : H) :
    f (x + h) ≤ cubicModel f g A M x h := by
  have h1 := (abs_le.1 (abs_sub_sub_le_of_lipschitz_hessian hg hA hL x h)).2
  have h2 : L / 6 * ‖h‖ ^ 3 ≤ M / 6 * ‖h‖ ^ 3 := by gcongr
  rw [cubicModel]
  linarith

/-- The cubic model is at most `f y + (L + M)/6 ‖y - x‖³` at `y - x` [NP03, Lemma 4]. -/
theorem cubicModel_le_add (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (x y : H) :
    cubicModel f g A M x (y - x) ≤ f y + (L + M) / 6 * ‖y - x‖ ^ 3 := by
  have h1 := (abs_le.1 (abs_sub_sub_le_of_lipschitz_hessian hg hA hL x (y - x))).1
  rw [add_sub_cancel] at h1
  rw [cubicModel]
  linarith

/-- `ConvexAnalysis.isMinOn_cubicModel_iff` with the symmetry of the Hessian supplied: for
`M ≥ 0`, the global minimizers of the cubic model are exactly the cubic Newton steps. -/
theorem isMinOn_cubicModel_iff_of_hasGradientAt (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hM : 0 ≤ M) {x h : H} :
    IsMinOn (cubicModel f g A M x) univ h ↔ IsCubicNewtonStep g A M x h :=
  isMinOn_cubicModel_iff (isSymmetric_of_hasFDerivAt_gradient hg (hA x)) hM

/-- **Existence of cubic Newton steps** in finite dimension for `M > 0`: a global minimizer of
the cubic model exists and is a step. -/
theorem exists_isCubicNewtonStep [FiniteDimensional ℝ H] (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hM : 0 < M) (x : H) :
    ∃ h, IsCubicNewtonStep g A M x h := by
  obtain ⟨h, hh⟩ := exists_isMinOn_cubicModel (f := f) (g := g) (A := A) hM x
  exact ⟨h, IsMinOn.isCubicNewtonStep (isSymmetric_of_hasFDerivAt_gradient hg (hA x)) hh⟩

namespace IsCubicNewtonStep

variable {x h : H}

/-- **Sufficient decrease of a cubic Newton step** [NP03, Lemma 4]: for `M ≥ L`,
`f (x + h) ≤ f x - M/12 ‖h‖³`. -/
theorem apply_add_le (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hLM : L ≤ M) (hs : IsCubicNewtonStep g A M x h) :
    f (x + h) ≤ f x - M / 12 * ‖h‖ ^ 3 :=
  (le_cubicModel hg hA hL hLM x h).trans hs.cubicModel_le

/-- A cubic Newton step is at least as good as every comparison point with a cubic penalty
[NP03, Lemma 4]: for `M ≥ L`, `f (x + h) ≤ f y + (L + M)/6 ‖y - x‖³` for every `y`. -/
theorem apply_add_le_add (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hLM : L ≤ M)
    (hM : 0 ≤ M) (hs : IsCubicNewtonStep g A M x h) (y : H) :
    f (x + h) ≤ f y + (L + M) / 6 * ‖y - x‖ ^ 3 := by
  have h1 := le_cubicModel hg hA hL hLM x h
  have h2 := isMinOn_univ_iff.1
    (hs.isMinOn (f := f) (isSymmetric_of_hasFDerivAt_gradient hg (hA x)) hM) (y - x)
  linarith [cubicModel_le_add (M := M) hg hA hL x y]

end IsCubicNewtonStep

section Method

variable {x h : ℕ → H} {m : ℝ}

/-- **The cubed steps are summable** along the cubic regularization of Newton's method
[NP03, Theorem 1]: for `x (k + 1) = x k + h k` with cubic Newton steps `h k`, `0 < M`, `L ≤ M`
and `f ≥ m`, `∑_{k < N} ‖h k‖³ ≤ 12 (f (x 0) - m) / M`. -/
theorem cubicNewton_sum_norm_pow_le (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hLM : L ≤ M)
    (hM : 0 < M) (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k))
    (hm : ∀ y, m ≤ f y) (N : ℕ) :
    ∑ k ∈ range N, ‖h k‖ ^ 3 ≤ 12 * (f (x 0) - m) / M := by
  have hdec : ∀ k, f (x (k + 1)) ≤ f (x k) - M / 12 * ‖h k‖ ^ 3 := by
    intro k
    rw [hx k]
    exact (hs k).apply_add_le hg hA hL hLM
  have hsum : ∀ N, M / 12 * ∑ k ∈ range N, ‖h k‖ ^ 3 ≤ f (x 0) - f (x N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add]
      linarith [hdec N]
  rw [le_div_iff₀ hM]
  linarith [hsum N, hm (x N)]

/-- Along the cubic regularization of Newton's method, `‖h k‖³` is summable when `f` is bounded
below. -/
theorem cubicNewton_summable_norm_pow (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hLM : L ≤ M)
    (hM : 0 < M) (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k))
    (hm : ∀ y, m ≤ f y) : Summable fun k ↦ ‖h k‖ ^ 3 :=
  summable_of_sum_range_le (fun _ ↦ by positivity)
    (cubicNewton_sum_norm_pow_le hg hA hL hLM hM hx hs hm)

/-- [NP03, Theorem 1]: along the cubic regularization of Newton's method,
`∑ ‖h k‖³ ≤ 12 (f (x 0) - m) / M` when `f ≥ m`. -/
theorem cubicNewton_tsum_norm_pow_le (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hLM : L ≤ M)
    (hM : 0 < M) (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k))
    (hm : ∀ y, m ≤ f y) : ∑' k, ‖h k‖ ^ 3 ≤ 12 * (f (x 0) - m) / M :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity)
    (cubicNewton_sum_norm_pow_le hg hA hL hLM hM hx hs hm)

/-- Along the cubic regularization of Newton's method, the steps tend to `0` when `f` is bounded
below. -/
theorem cubicNewton_tendsto_step (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hLM : L ≤ M)
    (hM : 0 < M) (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k))
    (hm : ∀ y, m ≤ f y) : Tendsto h atTop (𝓝 0) := by
  have h3 := (cubicNewton_summable_norm_pow hg hA hL hLM hM hx hs hm).tendsto_atTop_zero
  have h4 := h3.rpow_const (p := ((3 : ℕ) : ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at h4
  refine tendsto_zero_iff_norm_tendsto_zero.2 (h4.congr fun k ↦ ?_)
  exact Real.pow_rpow_inv_natCast (norm_nonneg _) three_ne_zero

/-- **The gradients tend to `0`** along the cubic regularization of Newton's method when `f` is
bounded below [NP03, Theorem 1]. -/
theorem cubicNewton_tendsto_gradient (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hLM : L ≤ M)
    (hM : 0 < M) (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k))
    (hm : ∀ y, m ≤ f y) : Tendsto (fun k ↦ g (x k)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := cubicNewton_tendsto_step hg hA hL hLM hM hx hs hm
  have h2 : Tendsto (fun k ↦ (L + M) / 2 * ‖h k‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_norm_zero.comp h1).pow 2).const_mul ((L + M) / 2)
  refine squeeze_zero_norm (fun k ↦ ?_) h2
  rw [hx k]
  exact (hs k).norm_gradient_le hA hL hM.le

/-- **Rate of the cubic regularization of Newton's method** [NP03, Theorem 1]: for `f ≥ m` and
every `N`, some `k ≤ N` has, with `D = 12 (f (x 0) - m) / (M (N + 1))`,
`‖g (x (k + 1))‖ ≤ (L + M)/2 D^(2/3)` and `A (x (k + 1)) ⪰ -((2 L + M)/2 D^(1/3)) I`. So the
smallest gradient norm among the first `N + 1` steps is `O(N^(-2/3))`, and at the same iterate
the smallest eigenvalue of the Hessian is at least `-O(N^(-1/3))`. -/
theorem cubicNewton_rate (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hL0 : 0 ≤ L)
    (hLM : L ≤ M) (hM : 0 < M) (hx : ∀ k, x (k + 1) = x k + h k)
    (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) (hm : ∀ y, m ≤ f y) (N : ℕ) :
    ∃ k ≤ N,
      ‖g (x (k + 1))‖ ≤ (L + M) / 2 * (12 * (f (x 0) - m) / (M * (N + 1))) ^ (2 / 3 : ℝ) ∧
      ∀ v, -((2 * L + M) / 2 * (12 * (f (x 0) - m) / (M * (N + 1))) ^ (1 / 3 : ℝ) * ‖v‖ ^ 2) ≤
        ⟪A (x (k + 1)) v, v⟫_ℝ := by
  set D := 12 * (f (x 0) - m) / (M * (N + 1))
  obtain ⟨k, hk, hkD⟩ : ∃ k ∈ range (N + 1), ‖h k‖ ^ 3 ≤ D := by
    apply exists_le_of_sum_le nonempty_range_add_one
    rw [sum_const, card_range, nsmul_eq_mul]
    calc _ ≤ 12 * (f (x 0) - m) / M :=
          cubicNewton_sum_norm_pow_le hg hA hL hLM hM hx hs hm (N + 1)
      _ = ((N + 1 : ℕ) : ℝ) * D := by
        simp only [D]
        push_cast
        field_simp
  obtain ⟨hr1, hr2⟩ := le_rpow_one_div_three (norm_nonneg _) hkD
  refine ⟨k, Nat.lt_succ_iff.1 (mem_range.1 hk), ?_, fun v ↦ ?_⟩
  · rw [hx k]
    calc _ ≤ (L + M) / 2 * ‖h k‖ ^ 2 := (hs k).norm_gradient_le hA hL hM.le
      _ ≤ _ := by gcongr
  · rw [hx k]
    have h1 := (hs k).neg_le_inner_hessian hL v
    have h2 : (2 * L + M) / 2 * ‖h k‖ * ‖v‖ ^ 2 ≤
        (2 * L + M) / 2 * D ^ (1 / 3 : ℝ) * ‖v‖ ^ 2 := by
      gcongr
    linarith

/-- **Cluster points are second-order stationary** [NP03, Theorem 2]: along the cubic
regularization of Newton's method for `f` bounded below, every cluster point `z` of the iterates
satisfies `g z = 0` and `A z ⪰ 0`. -/
theorem cubicNewton_eq_zero_and_isPositive_of_mapClusterPt (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hLM : L ≤ M)
    (hM : 0 < M) (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k))
    (hm : ∀ y, m ≤ f y) {z : H} (hz : MapClusterPt z atTop x) :
    g z = 0 ∧ (A z).IsPositive := by
  obtain ⟨φ, hφ, hxz⟩ := hz.tendsto_subseq
  have hgz : g z = 0 := by
    have h1 := (hA z).continuousAt.tendsto.comp hxz
    have h2 := (cubicNewton_tendsto_gradient hg hA hL hLM hM hx hs hm).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  refine ⟨hgz, (ContinuousLinearMap.isPositive_iff _).2
    ⟨isSymmetric_of_hasFDerivAt_gradient hg (hA z), fun v ↦ ?_⟩⟩
  have hstep := (cubicNewton_tendsto_step hg hA hL hLM hM hx hs hm).comp hφ.tendsto_atTop
  have hx1 : Tendsto (fun k ↦ x (φ k + 1)) atTop (𝓝 z) := by
    have := hxz.add hstep
    rw [add_zero] at this
    exact this.congr fun k ↦ (hx (φ k)).symm
  have hA1 : Tendsto (fun k ↦ A (x (φ k + 1))) atTop (𝓝 (A z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hL _ _) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx1).const_mul L
  have hAv : Tendsto (fun k ↦ ⟪A (x (φ k + 1)) v, v⟫_ℝ) atTop (𝓝 ⟪A z v, v⟫_ℝ) :=
    (((continuous_eval_const v).tendsto (A z)).comp hA1).inner tendsto_const_nhds
  have hlow : Tendsto (fun k ↦ -((2 * L + M) / 2 * ‖h (φ k)‖ * ‖v‖ ^ 2)) atTop (𝓝 0) := by
    simpa using (((tendsto_norm_zero.comp hstep).const_mul ((2 * L + M) / 2)).mul_const
      (‖v‖ ^ 2)).neg
  refine le_of_tendsto_of_tendsto' hlow hAv fun k ↦ ?_
  rw [hx]
  exact (hs _).neg_le_inner_hessian hL v

/-- **Rate of the cubic regularization of Newton's method for star-convex functions**
[NP03, Theorem 4]: if `f` is star-convex with respect to `x⋆`,
`f ((1 - α) y + α x⋆) ≤ (1 - α) f y + α f x⋆` for `α ∈ [0, 1]`, and `‖y - x⋆‖ ≤ D` on the level
set `{y | f y ≤ f (x 0)}`, then `f (x (k + 1)) - f x⋆ ≤ 9 (L + M) D³ / (2 (k + 4)²)`. -/
theorem cubicNewton_rate_of_starConvex {xs : H}
    (hf : ∀ y, ∀ α ∈ Icc (0 : ℝ) 1, f ((1 - α) • y + α • xs) ≤ (1 - α) * f y + α * f xs)
    (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hL0 : 0 ≤ L) (hLM : L ≤ M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) {D : ℝ}
    (hD : ∀ y, f y ≤ f (x 0) → ‖y - xs‖ ≤ D) (k : ℕ) :
    f (x (k + 1)) - f xs ≤ 9 * (L + M) * D ^ 3 / (2 * (k + 4) ^ 2) := by
  have hM : 0 ≤ M := hL0.trans hLM
  -- the iterates stay in the initial level set
  have hlev : ∀ k, f (x k) ≤ f (x 0) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := (hs k).apply_add_le hg hA hL hLM
      rw [← hx k] at this
      have : 0 ≤ M / 12 * ‖h k‖ ^ 3 := by positivity
      linarith
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD (x 0) le_rfl)
  set c := (L + M) / 6 * D ^ 3 with hc_def
  have hc : 0 ≤ c := by positivity
  -- one step, compared with the point `(1 - α) x k + α x⋆`
  have hstep : ∀ k, ∀ α ∈ Icc (0 : ℝ) 1,
      f (x (k + 1)) - f xs ≤ (1 - α) * (f (x k) - f xs) + c * α ^ 3 := by
    intro k α hα
    set y := (1 - α) • x k + α • xs
    have h1 := (hs k).apply_add_le_add hg hA hL hLM hM y
    rw [← hx k] at h1
    have h2 := hf (x k) α hα
    have h3 : ‖y - x k‖ ≤ α * D := by
      have e : y - x k = α • (xs - x k) := by
        simp only [y]
        module
      rw [e, norm_smul, Real.norm_of_nonneg hα.1, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hD _ (hlev k)) hα.1
    have h5 : (L + M) / 6 * ‖y - x k‖ ^ 3 ≤ c * α ^ 3 := by
      calc _ ≤ (L + M) / 6 * (α * D) ^ 3 := by gcongr
        _ = c * α ^ 3 := by
          rw [hc_def]
          ring
    linarith
  have e : 9 * (L + M) * D ^ 3 / (2 * ((k : ℝ) + 4) ^ 2) = 27 * c / ((k : ℝ) + 4) ^ 2 := by
    rw [hc_def]
    field_simp
    ring
  rw [e]
  clear e
  induction k with
  | zero =>
    have := hstep 0 1 ⟨zero_le_one, le_rfl⟩
    norm_num at this ⊢
    linarith
  | succ k ih =>
    -- the step with `α = 3 / (k + 4)`
    set j : ℝ := (k : ℝ) + 4 with hj_def
    have hj : 4 ≤ j := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hj0 : 0 < j := by linarith
    have hα : 3 / j ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by
        rw [div_le_one hj0]
        linarith⟩
    have h1 := hstep (k + 1) (3 / j) hα
    have h2 : (1 - 3 / j) * (f (x (k + 1)) - f xs) ≤ (1 - 3 / j) * (27 * c / j ^ 2) :=
      mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hα.2)
    have e1 : (1 - 3 / j) * (27 * c / j ^ 2) + c * (3 / j) ^ 3 = 27 * c * (j - 2) / j ^ 3 := by
      field_simp
      ring
    have e2 : 27 * c * (j - 2) / j ^ 3 ≤ 27 * c / (j + 1) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (j - 2) * (j + 1) ^ 2 ≤ j ^ 3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 27 * c)]
    have e3 : ((k + 1 : ℕ) : ℝ) + 4 = j + 1 := by
      push_cast
      ring
    rw [e3]
    linarith

/-- **Rate of the cubic regularization of Newton's method for convex functions**
[NP03, Theorem 4]: for convex `f` and `‖y - x⋆‖ ≤ D` on the level set `{y | f y ≤ f (x 0)}`,
`f (x (k + 1)) - f x⋆ ≤ 9 (L + M) D³ / (2 (k + 4)²)`. -/
theorem cubicNewton_rate_of_convexOn (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) (hL0 : 0 ≤ L)
    (hLM : L ≤ M) (hx : ∀ k, x (k + 1) = x k + h k)
    (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) {xs : H} {D : ℝ}
    (hD : ∀ y, f y ≤ f (x 0) → ‖y - xs‖ ≤ D) (k : ℕ) :
    f (x (k + 1)) - f xs ≤ 9 * (L + M) * D ^ 3 / (2 * (k + 4) ^ 2) := by
  refine cubicNewton_rate_of_starConvex (fun y α hα ↦ ?_) hg hA hL hL0 hLM hx hs hD k
  simpa [smul_eq_mul] using
    hf.2 (mem_univ y) (mem_univ xs) (sub_nonneg.2 hα.2) hα.1 (sub_add_cancel 1 α)

end Method

end Hessian

end ConvexAnalysis
