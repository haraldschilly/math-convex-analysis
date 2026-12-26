/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Kantorovich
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
Hessian `A` (`∀ x, HasFDerivAt g (A x) x`) that is `L`-Lipschitz, `‖A x - A y‖ ≤ L ‖x - y‖`, on
a set `F` whose interior contains the initial level set `{y | f y ≤ f (x 0)}`
[NP03, Section 2][NP03]; `F = univ` is allowed. This covers functions such as `x⁴` or `exp`, whose
Hessians are Lipschitz on bounded sets or on half-lines `(-∞, a)`, but not on all of `H`. A step
from `x` minimizes the cubic model `m_x h = f x + ⟪g x, h⟫ + 1/2 ⟪A x h, h⟫ + M/6 ‖h‖³` over `h` and
moves to `x + h`. For `M ≥ L` the steps stay in `F`, the model lies above `f`, each step decreases
`f` by `M/12 ‖h‖³`, and `‖h‖` bounds both the gradient and the negative part of the Hessian at the
new point. For values bounded below this gives global convergence to second-order stationary points,
with the rate `O(N^(-2/3))` for the gradient; for convex `f` the values converge at the rate
`O(1 / N²)`.

## Main definitions

* `ConvexAnalysis.cubicModel f g A M x h`: the cubic model `m_x h`.
* `ConvexAnalysis.IsCubicNewtonStep g A M x h`: `h` satisfies the first-order condition
  `g x + A x h + (M/2 ‖h‖) h = 0` and the second-order condition `A x + (M/2 ‖h‖) I ⪰ 0`, written
  `-(M/2 ‖h‖ ‖v‖²) ≤ ⟪A x v, v⟫` for all `v`. For `M ≥ 0` these are exactly the global
  minimizers of the model (`ConvexAnalysis.isMinOn_cubicModel_iff`).

## Main statements

Taylor bounds for a Hessian that is `L`-Lipschitz at `x` along the segment `[x, x + h]`,
`‖A z - A x‖ ≤ L ‖z - x‖` [NP03, Lemma 1][NP03], [Nesterov, Lemma 4.1.1][Nesterov]:
* `ConvexAnalysis.norm_sub_sub_apply_le_of_segment_subset` (in `Kantorovich.lean`):
  `‖g (x + h) - g x - A x h‖ ≤ L/2 ‖h‖²`.
* `ConvexAnalysis.abs_sub_sub_le_of_lipschitz_hessian`:
  `|f (x + h) - f x - ⟪g x, h⟫ - 1/2 ⟪A x h, h⟫| ≤ L/6 ‖h‖³`, hence `f (x + h) ≤ m_x h` for
  `M ≥ L` (`ConvexAnalysis.le_cubicModel`).
* `ConvexAnalysis.isSymmetric_of_hasFDerivAt_gradient`: the Hessian is symmetric.

The model [NP03, Section 2 and Section 5.1][NP03]:
* `ConvexAnalysis.exists_isMinOn_cubicModel`: in finite dimension the model has a global
  minimizer for `M > 0`; so a step exists (`ConvexAnalysis.exists_isCubicNewtonStep`).
* `ConvexAnalysis.isMinOn_cubicModel_iff`: for symmetric `A x` and `M ≥ 0`, `h` is a global
  minimizer of the model iff `ConvexAnalysis.IsCubicNewtonStep g A M x h`. The necessity of the
  second-order condition is [NP03, Proposition 1][NP03] and (4.1.8) in
  [Nesterov, Lemma 4.1.2][Nesterov]; `ConvexAnalysis.cubicModel_sub_cubicModel` is the identity
  behind both directions.
* `ConvexAnalysis.IsCubicNewtonStep.cubicModel_le`: `m_x h ≤ f x - M/12 ‖h‖³`
  [NP03, Lemma 4][NP03], [Nesterov, Lemma 4.1.5][Nesterov];
  `ConvexAnalysis.IsCubicNewtonStep.inner_nonpos`: `⟪g x, h⟫ ≤ 0` [NP03, Lemma 2][NP03],
  [Nesterov, Lemma 4.1.3][Nesterov].

One step `x ↦ x + h`, with the Lipschitz condition at `x` along the segment `[x, x + h]`:
* `ConvexAnalysis.IsCubicNewtonStep.apply_add_le`: `f (x + h) ≤ f x - M/12 ‖h‖³` for `M ≥ L`.
* `ConvexAnalysis.IsCubicNewtonStep.apply_add_le_add`: `f (x + h) ≤ f y + (L + M)/6 ‖y - x‖³`
  for every `y` (with the Lipschitz condition also along `[x, y]`), for `M ≥ L`
  [NP03, Lemma 4][NP03], [Nesterov, Lemma 4.1.5][Nesterov].
* `ConvexAnalysis.IsCubicNewtonStep.norm_gradient_le`: `‖g (x + h)‖ ≤ (L + M)/2 ‖h‖²`
  [NP03, Lemma 3][NP03], [Nesterov, Lemma 4.1.4][Nesterov].
* `ConvexAnalysis.IsCubicNewtonStep.neg_le_inner_hessian`: `A (x + h) ⪰ -((2 L + M)/2 ‖h‖) I`
  [NP03, Lemma 5][NP03], [Nesterov, Lemma 4.1.6][Nesterov].
* `ConvexAnalysis.IsCubicNewtonStep.segment_subset_interior`: if the level set `{y | f y ≤ c}`
  lies in `interior F`, `A` is `L`-Lipschitz at `x` on `F` and `f x ≤ c`, then the step's segment
  lies in `interior F` [NP03, Lemma 2][NP03], [Nesterov, Lemma 4.1.3][Nesterov] (there for
  `M > 2 L / 3`, here for `M ≥ L`).

The method `x (k + 1) = x k + h k` with `ConvexAnalysis.IsCubicNewtonStep g A M (x k) (h k)`,
`0 < M`, `L ≤ M`, and `A` `L`-Lipschitz on `F` with `{y | f y ≤ f (x 0)} ⊆ interior F`; the iterates
stay in the level set (`ConvexAnalysis.cubicNewton_apply_le_apply_zero`), the steps' segments in
`interior F` (`ConvexAnalysis.cubicNewton_segment_subset_interior`), and `f` decreases by
`M/12 ‖h k‖³` (`ConvexAnalysis.cubicNewton_apply_succ_le`). For `m ≤ f (x k)` for all `k`
[NP03, Theorem 1 and Theorem 2][NP03], [Nesterov, Theorems 4.1.1 and 4.1.2][Nesterov]:
* `ConvexAnalysis.cubicNewton_sum_norm_pow_le`, `ConvexAnalysis.cubicNewton_tsum_norm_pow_le`:
  `∑ ‖h k‖³ ≤ 12 (f (x 0) - m) / M`.
* `ConvexAnalysis.cubicNewton_tendsto_step`, `ConvexAnalysis.cubicNewton_tendsto_gradient`:
  `h k → 0` and `g (x k) → 0`.
* `ConvexAnalysis.cubicNewton_rate`: for every `N` some `k ≤ N` has
  `‖g (x (k + 1))‖ ≤ (L + M)/2 D^(2/3)` and `A (x (k + 1)) ⪰ -((2 L + M)/2 D^(1/3)) I`, where
  `D = 12 (f (x 0) - m) / (M (N + 1))`.
* `ConvexAnalysis.cubicNewton_eq_zero_and_isPositive_of_mapClusterPt`: every cluster point `z`
  of the iterates is second-order stationary, `g z = 0` and `A z ⪰ 0`; this needs no lower bound.
* `ConvexAnalysis.cubicNewton_rate_of_starConvex_of_norm_sub_le`,
  `ConvexAnalysis.cubicNewton_rate_of_convexOn_of_norm_sub_le`: for `f` convex (or star-convex
  with respect to `x⋆`) and iterates with `‖x k - x⋆‖ ≤ D`,
  `f (x (k + 1)) - f x⋆ ≤ 9 (L + M) D³ / (2 (k + 5)²)` [NP03, Theorem 4][NP03],
  [Nesterov, Theorem 4.1.4][Nesterov];
  `ConvexAnalysis.cubicNewton_rate_of_starConvex`, `ConvexAnalysis.cubicNewton_rate_of_convexOn`
  assume `‖y - x⋆‖ ≤ D` on the level set `{y | f y ≤ f (x 0)}` instead.

## Implementation notes

* The Hessian is a function `A : H → H →L[ℝ] H` with `HasFDerivAt g (A x) x` for all `x`, as the
  gradient is a function `f'` in `ConvexAnalysis.Algorithms`; the Lipschitz condition is
  `∀ x ∈ F, ∀ y ∈ F, ‖A x - A y‖ ≤ L * ‖x - y‖` with `L : ℝ`, as in [NP03, Assumption 1][NP03].
  [NP03] take `F` closed and convex with the level set in its interior, and `f` twice
  differentiable on `F`; here `f` and `g` are differentiable on all of `H`, and neither closedness
  nor convexity of `F` is used. The steps stay in `interior F` by the argument of
  [NP03, Lemma 2][NP03]: on the part of the segment `[x, x + h]` before it first leaves
  `interior F`, the Taylor bound gives `f ≤ f x`, so the first point outside lies in the level set,
  a contradiction (`ConvexAnalysis.IsCubicNewtonStep.segment_subset_interior`). In the convex rate,
  the segments `[x k, x⋆]` lie in the level set by star-convexity when `f x⋆ ≤ f (x 0)`, and the
  bound is trivial otherwise, so `x⋆ ∈ F` is not needed. The order `A ⪰ -c I` is written
  `∀ v, -(c * ‖v‖ ^ 2) ≤ ⟪A v, v⟫`, which needs no symmetry; where symmetry is available the results
  also give Mathlib's `ContinuousLinearMap.IsPositive`
  (`ConvexAnalysis.IsCubicNewtonStep.isPositive`, the cluster point theorem). Symmetry of `A x`
  follows from `second_derivative_symmetric_of_eventually`; the results on the model alone take it
  as a hypothesis `(A x : H →ₗ[ℝ] H).IsSymmetric`.
* The theorems on the method hold for any steps satisfying the two conditions, so for every
  choice of global minimizers of the model, and in any Hilbert space; only the existence of the
  steps needs finite dimension. [NP] allow a parameter `M k ∈ [L₀, 2 L]` chosen by a line
  search; here `M` is a constant with `M ≥ L`. For `M = 2 L` the convex rate is
  `27 L D³ / (2 (k + 4)²)` at `x k`, `k ≥ 1`, one index better than the bound
  `27 L D³ / (2 (k + 3)²)` of [NP03, Theorem 4][NP03], which
  [Nesterov, Theorem 4.1.4][Nesterov] writes as `3 L D³ / (2 (1 + k / 3)²)`: the first step gives
  `f (x 1) - f x⋆ ≤ L D³ / 2`, which is below the bound `27 L D³ / 50` at `k = 1`, and the
  induction step, the comparison with `(1 - α) x k + α x⋆` for `α = 3 / (k + 4) ≤ 1`, works
  from there. Here `D` bounds the
  distance of the iterates (or of the level set) to `x⋆` instead of the diameter of the level set,
  and `x⋆` need not be a minimizer. The lower bound `m` is needed only along the iterates,
  `m ≤ f (x k)`; [NP03, Theorem 1][NP03] assume it on `F`.
* The constants were derived along [NP03] and checked against it: `M/12` in the decrease,
  `(L + M)/2` for the gradient, `(2 L + M)/2` for the Hessian.
* The second-order condition at a global minimizer `h ≠ 0` comes from comparing with the points `y`
  with `‖y‖ = ‖h‖`, where `ConvexAnalysis.cubicModel_sub_cubicModel` leaves only the quadratic term,
  and a continuity argument for the directions orthogonal to `h`.
* On 2026-11-30 Mathlib had no Newton-type methods, and no open or closed PR for "cubic
  regularization", "Newton method" (the hits are Newton polygons and Newton identities) or
  "Lipschitz Hessian"; PR #42957 ("Hessian", differential geometry) is unrelated. optlib has no
  Newton-type methods; nothing was adapted.

## References

* [Yu. Nesterov, B. T. Polyak, *Cubic regularization of Newton method and its global
  performance*][NP], Math. Program. 108 (2006), 177–205.
* [Yu. Nesterov, B. T. Polyak, *Cubic regularization of a Newton scheme and its global
  performance*][NP03], CORE Discussion Paper 2003/41, Université catholique de Louvain, 2003, the
  preprint of [NP]. Lemma and theorem numbers are cited from this preprint.
* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Section
  4.1, Lemmas 4.1.1–4.1.6 and Theorems 4.1.1, 4.1.2 and 4.1.4; the constants agree with [NP03].

## Tags

Newton's method, cubic regularization, Lipschitz Hessian, second-order stationary point
-/

@[expose] public section

open Set Filter Topology Finset
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real function that is right-continuous at `c` and nonnegative on `(c, t₀)` is
nonnegative at `c`. -/
theorem nonneg_of_forall_Ioo {q : ℝ → ℝ} {c t₀ : ℝ} (hq : ContinuousWithinAt q (Ioi c) c)
    (ht₀ : c < t₀) (h : ∀ t ∈ Ioo c t₀, 0 ≤ q t) : 0 ≤ q c :=
  ge_of_tendsto hq (eventually_of_mem (Ioo_mem_nhdsGT ht₀) h)

/-- A continuous real function that is nonnegative off one point is nonnegative everywhere. -/
theorem nonneg_of_forall_ne {q : ℝ → ℝ} (hq : Continuous q) {c : ℝ}
    (h : ∀ ε ≠ c, 0 ≤ q ε) (ε : ℝ) : 0 ≤ q ε := by
  rcases eq_or_ne ε c with rfl | hε
  · exact nonneg_of_forall_Ioo hq.continuousWithinAt (lt_add_one ε) fun t ht ↦ h t ht.1.ne'
  · exact h ε hε

/-- The second point of the line `h + t u` on the sphere of radius `‖h‖`:
`‖h + (-2 ⟪h, u⟫ / ‖u‖²) u‖ = ‖h‖`. -/
theorem norm_add_smul_inner_div_eq (h u : H) :
    ‖h + (-2 * ⟪h, u⟫_ℝ / ‖u‖ ^ 2) • u‖ = ‖h‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  have : ‖h + (-2 * ⟪h, u⟫_ℝ / ‖u‖ ^ 2) • u‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- A continuous function `Q` (typically a quadratic form) that is nonnegative at all `w` with
`⟪p, w⟫ ≠ 0`, for some `p ≠ 0`, is nonnegative everywhere. -/
theorem nonneg_of_forall_inner_ne_zero {Q : H → ℝ} (hQ : Continuous Q) {p : H} (hp : p ≠ 0)
    (h : ∀ w, ⟪p, w⟫_ℝ ≠ 0 → 0 ≤ Q w) (w : H) : 0 ≤ Q w := by
  have hp2 : 0 < ‖p‖ ^ 2 := by positivity
  have hq : ∀ ε ≠ -⟪p, w⟫_ℝ / ‖p‖ ^ 2, 0 ≤ Q (w + ε • p) := fun ε hε ↦ by
    apply h
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    intro h'
    apply hε
    field_simp
    linarith
  simpa using nonneg_of_forall_ne (q := fun ε ↦ Q (w + ε • p)) (by fun_prop) hq 0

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

/-- A point `x + t h` with `t ∈ [0, 1]` lies on the segment `[x, x + h]`. -/
private theorem add_smul_mem_segment {x h : H} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • h ∈ segment ℝ x (x + h) := by
  rw [segment_eq_image']
  exact ⟨t, ht, by rw [add_sub_cancel_left]⟩

/-- The **cubic model** of `f` at `x` [NP, Section 2][NP]:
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

/-- A **cubic Newton step** `h` at `x` [NP, Section 2][NP]: `h` satisfies the first-order condition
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
`⟪g x, h⟫ = -⟪A x h, h⟫ - M/2 ‖h‖³` [NP03, Section 2][NP03]. -/
theorem inner_eq (hs : IsCubicNewtonStep g A M x h) :
    ⟪g x, h⟫_ℝ = -⟪A x h, h⟫_ℝ - M / 2 * ‖h‖ ^ 3 := by
  have := congrArg (fun w ↦ ⟪w, h⟫_ℝ) hs.add_add_smul_eq_zero
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inner_zero_left] at this
  linarith

/-- A cubic Newton step is a direction of descent in the weak sense `⟪g x, h⟫ ≤ 0`
[NP03, Lemma 2][NP03], (4.1.9) in [Nesterov, Lemma 4.1.3][Nesterov]. -/
theorem inner_nonpos (hs : IsCubicNewtonStep g A M x h) : ⟪g x, h⟫_ℝ ≤ 0 := by
  have := hs.neg_le_inner h
  rw [hs.inner_eq]
  linarith

/-- The value of the model at a cubic Newton step: `m_x h ≤ f x - M/12 ‖h‖³`
[NP03, Lemma 4][NP03], [Nesterov, Lemma 4.1.5][Nesterov]. -/
theorem cubicModel_le (hs : IsCubicNewtonStep g A M x h) :
    cubicModel f g A M x h ≤ f x - M / 12 * ‖h‖ ^ 3 := by
  have h1 := hs.inner_eq
  have h2 := hs.neg_le_inner h
  rw [cubicModel]
  linarith

/-- **The gradient after a cubic Newton step** [NP03, Lemma 3][NP03],
[Nesterov, Lemma 4.1.4][Nesterov]:
`‖g (x + h)‖ ≤ (L + M)/2 ‖h‖²` for `M ≥ 0` and a Hessian that is `L`-Lipschitz at `x` along the
step, `‖A z - A x‖ ≤ L ‖z - x‖` for `z ∈ [x, x + h]`. -/
theorem norm_gradient_le (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖) (hM : 0 ≤ M)
    (hs : IsCubicNewtonStep g A M x h) :
    ‖g (x + h)‖ ≤ (L + M) / 2 * ‖h‖ ^ 2 := by
  have hT := norm_sub_sub_apply_le_of_segment_subset (subset_univ _)
    (fun z _ ↦ (hA z).hasFDerivWithinAt) hL
  rw [add_sub_cancel_left] at hT
  have e : g (x + h) = (g (x + h) - g x - A x h) - (M / 2 * ‖h‖) • h := by
    linear_combination (norm := module) hs.add_add_smul_eq_zero
  have h1 : ‖(M / 2 * ‖h‖) • h‖ = M / 2 * ‖h‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  rw [e]
  linarith [norm_sub_le (g (x + h) - g x - A x h) ((M / 2 * ‖h‖) • h)]

/-- **The Hessian after a cubic Newton step** [NP03, Lemma 5][NP03],
[Nesterov, Lemma 4.1.6][Nesterov]:
`A (x + h) ⪰ -((2 L + M)/2 ‖h‖) I` if `‖A (x + h) - A x‖ ≤ L ‖h‖` (for example for an
`L`-Lipschitz Hessian), that is `λ_min (A (x + h)) ≥ -(L + M/2) ‖h‖`. -/
theorem neg_le_inner_hessian (hL : ‖A (x + h) - A x‖ ≤ L * ‖h‖)
    (hs : IsCubicNewtonStep g A M x h) (v : H) :
    -((2 * L + M) / 2 * ‖h‖ * ‖v‖ ^ 2) ≤ ⟪A (x + h) v, v⟫_ℝ := by
  have h1 := hs.neg_le_inner v
  have h2 : |⟪(A (x + h) - A x) v, v⟫_ℝ| ≤ L * ‖h‖ * ‖v‖ ^ 2 := by
    calc _ ≤ ‖(A (x + h) - A x) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖A (x + h) - A x‖ * ‖v‖ * ‖v‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * ‖h‖ * ‖v‖ * ‖v‖ := by gcongr
      _ = L * ‖h‖ * ‖v‖ ^ 2 := by ring
  rw [sub_apply, inner_sub_left] at h2
  linarith [(abs_le.1 h2).1]

/-- The second-order condition of a cubic Newton step in the form `A x + (M/2 ‖h‖) I ⪰ 0` of
[NP03, Proposition 1][NP03], with Mathlib's `ContinuousLinearMap.IsPositive`, for symmetric
`A x`. -/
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
This is the identity behind [NP03, Theorem 10][NP03]. -/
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
`M ≥ 0` [NP03, Section 5.1][NP03]. -/
theorem IsCubicNewtonStep.isMinOn {x h : H} (hs : IsCubicNewtonStep g A M x h)
    (hAs : (A x : H →ₗ[ℝ] H).IsSymmetric) (hM : 0 ≤ M) :
    IsMinOn (cubicModel f g A M x) univ h := by
  refine isMinOn_univ_iff.2 fun y ↦ ?_
  have e := cubicModel_sub_cubicModel (f := f) hAs hs.add_add_smul_eq_zero y
  have h1 := hs.neg_le_inner (y - h)
  have h2 : 0 ≤ M / 12 * (‖y‖ - ‖h‖) ^ 2 * (2 * ‖y‖ + ‖h‖) := by positivity
  linarith

/-- **Optimality conditions for the cubic model** [NP03, Section 2 and Proposition 1][NP03],
(4.1.8) in [Nesterov, Lemma 4.1.2][Nesterov]: a global minimizer `h` of the model, for symmetric
`A x`, satisfies `g x + A x h + (M/2 ‖h‖) h = 0` and `A x + (M/2 ‖h‖) I ⪰ 0`. No sign condition on
`M` is needed. -/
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
      set t := -2 * ⟪h, u⟫_ℝ / ‖u‖ ^ 2 with ht_def
      have ht : t ≠ 0 := by
        simp only [ht_def]
        exact div_ne_zero (mul_ne_zero (by norm_num) hu) (by positivity)
      have h1 := hnn (h + t • u)
      rw [cubicModel_sub_cubicModel hAs h0, add_sub_cancel_left, norm_add_smul_inner_div_eq,
        sub_self] at h1
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at h1
      have ht2 : 0 < t ^ 2 := by positivity
      have h2 : 0 ≤ t ^ 2 * (⟪A x u, u⟫_ℝ + M / 2 * ‖h‖ * ‖u‖ ^ 2) := by nlinarith
      exact (mul_nonneg_iff_of_pos_left ht2).1 h2
    have := nonneg_of_forall_inner_ne_zero
      (Q := fun u ↦ ⟪A x u, u⟫_ℝ + M / 2 * ‖h‖ * ‖u‖ ^ 2) (by fun_prop) hh key v
    linarith

/-- **Characterization of the global minimizers of the cubic model** [NP03, Section 5.1][NP03]: for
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

/-- The **Hessian is symmetric**: if `g` is the gradient of `f` near `x`, the derivative `B` of
`g` at `x` satisfies `⟪B v, w⟫ = ⟪v, B w⟫`. This is Mathlib's
`second_derivative_symmetric_of_eventually`. -/
theorem isSymmetric_of_hasFDerivAt_gradient {x : H}
    (hg : ∀ᶠ y in 𝓝 x, HasGradientAt f (g y) y) {B : H →L[ℝ] H} (hB : HasFDerivAt g B x) :
    (B : H →ₗ[ℝ] H).IsSymmetric := by
  have h2 : HasFDerivAt (fun y ↦ (InnerProductSpace.toDual ℝ H (g y) : H →L[ℝ] ℝ))
      ((innerSL ℝ).comp B) x := by
    convert (innerSL ℝ (E := H)).hasFDerivAt.comp x hB using 1
    ext y v
    rfl
  intro v w
  have := second_derivative_symmetric_of_eventually (hg.mono fun y hy ↦ hy.hasFDerivAt) h2 v w
  exact this.trans (real_inner_comm _ _)

/-- **Taylor bound for the function** [NP03, Lemma 1][NP03], (4.1.4) in
[Nesterov, Lemma 4.1.1][Nesterov]: for `f` with gradient `g` and Hessian `A` at the points of the
segment `[x, x + h]`, where `A` is `L`-Lipschitz at `x` along the segment
(`‖A z - A x‖ ≤ L ‖z - x‖`; for example, `A` is `L`-Lipschitz on a set containing the segment),
`|f (x + h) - f x - ⟪g x, h⟫ - 1/2 ⟪A x h, h⟫| ≤ L/6 ‖h‖³`. The bound for the gradient is
`ConvexAnalysis.norm_sub_sub_apply_le_of_segment_subset`. -/
theorem abs_sub_sub_le_of_lipschitz_hessian {x h : H}
    (hg : ∀ z ∈ segment ℝ x (x + h), HasGradientAt f (g z) z)
    (hA : ∀ z ∈ segment ℝ x (x + h), HasFDerivAt g (A z) z)
    (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖) :
    |f (x + h) - f x - ⟪g x, h⟫_ℝ - 1 / 2 * ⟪A x h, h⟫_ℝ| ≤ L / 6 * ‖h‖ ^ 3 := by
  set φ : ℝ → ℝ := fun t ↦ f (x + t • h) - f x - t * ⟪g x, h⟫_ℝ - 1 / 2 * t ^ 2 * ⟪A x h, h⟫_ℝ
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ ⟪g (x + t • h) - g x - A x (t • h), h⟫_ℝ t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 := (hg _ (add_smul_mem_segment ht)).hasFDerivAt.comp_hasDerivAt t h1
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
    have hseg : segment ℝ x (x + t • h) ⊆ segment ℝ x (x + h) :=
      (convex_segment x (x + h)).segment_subset (left_mem_segment ℝ x (x + h))
        (add_smul_mem_segment (Ico_subset_Icc_self ht))
    have hT := norm_sub_sub_apply_le_of_segment_subset hseg
      (fun z hz ↦ (hA z hz).hasFDerivWithinAt) fun z hz ↦ hL z (hseg hz)
    rw [add_sub_cancel_left] at hT
    calc _ ≤ ‖g (x + t • h) - g x - A x (t • h)‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ L / 2 * ‖t • h‖ ^ 2 * ‖h‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg h)
      _ = L / 2 * t ^ 2 * ‖h‖ ^ 3 := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1) (f := φ)
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (B := fun t ↦ L / 6 * t ^ 3 * ‖h‖ ^ 3) (by simp [φ]) hB hbound
    (right_mem_Icc.2 zero_le_one)
  simpa [φ, Real.norm_eq_abs] using key

/-- The **cubic model lies above `f`** for `M ≥ L`: `f (x + h) ≤ m_x h` [NP03, Lemma 4][NP03], for a
Hessian that is `L`-Lipschitz at `x` along the segment `[x, x + h]`. -/
theorem le_cubicModel (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x)
    {x h : H} (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖) (hLM : L ≤ M) :
    f (x + h) ≤ cubicModel f g A M x h := by
  have h1 := (abs_le.1 (abs_sub_sub_le_of_lipschitz_hessian (fun z _ ↦ hg z) (fun z _ ↦ hA z) hL)).2
  have h2 : L / 6 * ‖h‖ ^ 3 ≤ M / 6 * ‖h‖ ^ 3 := by gcongr
  rw [cubicModel]
  linarith

/-- The cubic model is at most `f y + (L + M)/6 ‖y - x‖³` at `y - x` [NP03, Lemma 4][NP03], for a
Hessian that is `L`-Lipschitz at `x` along the segment `[x, y]`. -/
theorem cubicModel_le_add (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x)
    {x y : H} (hL : ∀ z ∈ segment ℝ x y, ‖A z - A x‖ ≤ L * ‖z - x‖) :
    cubicModel f g A M x (y - x) ≤ f y + (L + M) / 6 * ‖y - x‖ ^ 3 := by
  have h1 := (abs_le.1 (abs_sub_sub_le_of_lipschitz_hessian (h := y - x) (fun z _ ↦ hg z)
    (fun z _ ↦ hA z) (by rwa [add_sub_cancel]))).1
  rw [add_sub_cancel] at h1
  rw [cubicModel]
  linarith

/-- `ConvexAnalysis.isMinOn_cubicModel_iff` with the symmetry of the Hessian supplied: for
`M ≥ 0`, the global minimizers of the cubic model are exactly the cubic Newton steps. -/
theorem isMinOn_cubicModel_iff_of_hasGradientAt (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hM : 0 ≤ M) {x h : H} :
    IsMinOn (cubicModel f g A M x) univ h ↔ IsCubicNewtonStep g A M x h :=
  isMinOn_cubicModel_iff (isSymmetric_of_hasFDerivAt_gradient (.of_forall hg) (hA x)) hM

/-- **Existence of cubic Newton steps** in finite dimension for `M > 0`: a global minimizer of
the cubic model exists and is a step. -/
theorem exists_isCubicNewtonStep [FiniteDimensional ℝ H] (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hM : 0 < M) (x : H) :
    ∃ h, IsCubicNewtonStep g A M x h := by
  obtain ⟨h, hh⟩ := exists_isMinOn_cubicModel (f := f) (g := g) (A := A) hM x
  exact ⟨h, IsMinOn.isCubicNewtonStep
    (isSymmetric_of_hasFDerivAt_gradient (.of_forall hg) (hA x)) hh⟩

namespace IsCubicNewtonStep

variable {x h : H}

/-- **Sufficient decrease of a cubic Newton step** [NP03, Lemma 4][NP03],
[Nesterov, Lemma 4.1.5][Nesterov]: for `M ≥ L` and a Hessian
that is `L`-Lipschitz at `x` along the step, `f (x + h) ≤ f x - M/12 ‖h‖³`. -/
theorem apply_add_le (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x)
    (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖) (hLM : L ≤ M)
    (hs : IsCubicNewtonStep g A M x h) : f (x + h) ≤ f x - M / 12 * ‖h‖ ^ 3 :=
  (le_cubicModel hg hA hL hLM).trans hs.cubicModel_le

/-- A cubic Newton step is at least as good as every comparison point with a cubic penalty
[NP03, Lemma 4][NP03]: for `M ≥ L`, `f (x + h) ≤ f y + (L + M)/6 ‖y - x‖³` for every `y` such that
the Hessian is `L`-Lipschitz at `x` along the segments `[x, x + h]` and `[x, y]`. -/
theorem apply_add_le_add (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) {y : H}
    (hL : ∀ z ∈ segment ℝ x (x + h), ‖A z - A x‖ ≤ L * ‖z - x‖)
    (hLy : ∀ z ∈ segment ℝ x y, ‖A z - A x‖ ≤ L * ‖z - x‖) (hLM : L ≤ M) (hM : 0 ≤ M)
    (hs : IsCubicNewtonStep g A M x h) : f (x + h) ≤ f y + (L + M) / 6 * ‖y - x‖ ^ 3 := by
  have h1 := le_cubicModel hg hA hL hLM
  have h2 := isMinOn_univ_iff.1
    (hs.isMinOn (f := f) (isSymmetric_of_hasFDerivAt_gradient (.of_forall hg) (hA x)) hM) (y - x)
  linarith [cubicModel_le_add (M := M) hg hA hLy]

/-- **A cubic Newton step stays where the Hessian is Lipschitz** [NP03, Lemma 2][NP03],
[Nesterov, Lemma 4.1.3][Nesterov] (there for `M > 2 L / 3`): let the
level set `{y | f y ≤ c}` lie in the interior of a set `F` on which the Hessian is `L`-Lipschitz at
`x`, let `f x ≤ c`, `L ≤ M` and `0 ≤ M`. Then the segment `[x, x + h]` of a cubic Newton step lies
in `interior F`. Along the segment, `f` stays below `f x` as long as the segment stays in `F` (by
the Taylor bound), and the level set lies in the interior of `F`, so the segment cannot leave
`F`. -/
theorem segment_subset_interior {F : Set H} {c : ℝ} (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ c} ⊆ interior F)
    (hL : ∀ z ∈ F, ‖A z - A x‖ ≤ L * ‖z - x‖) (hLM : L ≤ M) (hM : 0 ≤ M)
    (hs : IsCubicNewtonStep g A M x h) (hx : f x ≤ c) : segment ℝ x (x + h) ⊆ interior F := by
  have hfc : Continuous f :=
    continuous_iff_continuousAt.2 fun y ↦ (hg y).differentiableAt.continuousAt
  have hγ : Continuous fun β : ℝ ↦ x + β • h := by fun_prop
  -- along the step, `f` stays below `f x` as long as the segment stays in `interior F`
  have hdec : ∀ β ∈ Icc (0 : ℝ) 1, (∀ γ ∈ Icc 0 β, x + γ • h ∈ interior F) →
      f (x + β • h) ≤ f x := by
    intro β hβ hU
    have hseg : ∀ z ∈ segment ℝ x (x + β • h), ‖A z - A x‖ ≤ L * ‖z - x‖ := by
      intro z hz
      rw [segment_eq_image'] at hz
      obtain ⟨γ, hγ, rfl⟩ := hz
      refine hL _ (interior_subset ?_)
      rw [add_sub_cancel_left]
      show x + γ • β • h ∈ interior F
      rw [smul_smul]
      exact hU _ ⟨mul_nonneg hγ.1 hβ.1, mul_le_of_le_one_left hβ.1 hγ.2⟩
    have hT := (abs_le.1 (abs_sub_sub_le_of_lipschitz_hessian (fun z _ ↦ hg z) (fun z _ ↦ hA z)
      hseg)).2
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hβ.1, mul_pow] at hT
    have h1 := hs.inner_eq
    have h2 := hs.inner_nonpos
    have h3 : 0 ≤ M / 4 - β * L / 6 := by nlinarith [hβ.1, hβ.2]
    have h4 : (β - β ^ 2 / 2) * ⟪g x, h⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by nlinarith [hβ.1, hβ.2]) h2
    have h5 : 0 ≤ β ^ 2 * ‖h‖ ^ 3 * (M / 4 - β * L / 6) := by positivity
    have h6 : β ^ 2 * ⟪A x h, h⟫_ℝ = β ^ 2 * (-⟪g x, h⟫_ℝ - M / 2 * ‖h‖ ^ 3) := by
      rw [h1]; ring
    nlinarith
  -- the segment stays in `interior F`: otherwise look at the first point outside
  have hall : ∀ β ∈ Icc (0 : ℝ) 1, x + β • h ∈ interior F := by
    by_contra! hex
    obtain ⟨β₀, hβ₀, hβ₀U⟩ := hex
    set I := {β ∈ Icc (0 : ℝ) 1 | x + β • h ∉ interior F}
    have hIc : IsClosed I := isClosed_Icc.inter (isOpen_interior.isClosed_compl.preimage hγ)
    have hIb : BddBelow I := ⟨0, fun β hβ ↦ hβ.1.1⟩
    have hαI : sInf I ∈ I := hIc.csInf_mem ⟨β₀, hβ₀, hβ₀U⟩ hIb
    have hα0 : 0 < sInf I := by
      refine lt_of_le_of_ne hαI.1.1 fun h0 ↦ hαI.2 ?_
      rw [← h0, zero_smul, add_zero]
      exact hlev hx
    have hbelow : ∀ γ ∈ Icc (0 : ℝ) 1, γ < sInf I → x + γ • h ∈ interior F := fun γ hγ hlt ↦ by
      by_contra hn
      exact notMem_of_lt_csInf hlt hIb ⟨hγ, hn⟩
    have hle : ∀ β ∈ Ico (0 : ℝ) (sInf I), f (x + β • h) ≤ f x := fun β hβ ↦
      hdec β ⟨hβ.1, (hβ.2.trans_le hαI.1.2).le⟩ fun γ hγ ↦
        hbelow γ ⟨hγ.1, (hγ.2.trans hβ.2.le).trans hαI.1.2⟩ (hγ.2.trans_lt hβ.2)
    have hfα : f (x + sInf I • h) ≤ f x := by
      have ht : Tendsto (fun β : ℝ ↦ f (x + β • h)) (𝓝[<] sInf I) (𝓝 (f (x + sInf I • h))) :=
        ((hfc.comp hγ).tendsto _).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT hα0] with β hβ
      exact hle β ⟨hβ.1.le, hβ.2⟩
    exact hαI.2 (hlev (hfα.trans hx))
  intro z hz
  rw [segment_eq_image'] at hz
  obtain ⟨β, hβ, rfl⟩ := hz
  rw [add_sub_cancel_left]
  exact hall β hβ

end IsCubicNewtonStep

section Method

/-! ### The method

The Hessian is assumed `L`-Lipschitz on a set `F` whose interior contains the initial level set
`{y | f y ≤ f (x 0)}`, as in [NP03, Section 2][NP03]; for a Hessian that is Lipschitz on all of `H`,
take `F = univ`. -/

variable {x h : ℕ → H} {m : ℝ} {F : Set H}

/-- The induction behind the method: the iterates stay in the initial level set, the steps stay
in `interior F` and decrease `f`. -/
private theorem cubicNewton_aux (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hLM : L ≤ M) (hM : 0 ≤ M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) (k : ℕ) :
    f (x k) ≤ f (x 0) ∧ segment ℝ (x k) (x k + h k) ⊆ interior F ∧
      f (x (k + 1)) ≤ f (x k) - M / 12 * ‖h k‖ ^ 3 := by
  have step : ∀ k, f (x k) ≤ f (x 0) → segment ℝ (x k) (x k + h k) ⊆ interior F ∧
      f (x (k + 1)) ≤ f (x k) - M / 12 * ‖h k‖ ^ 3 := by
    intro k hk
    have hxF : x k ∈ F := interior_subset (hlev hk)
    have hseg := (hs k).segment_subset_interior hg hA hlev (fun z hz ↦ hL z hz (x k) hxF) hLM hM
      hk
    refine ⟨hseg, ?_⟩
    rw [hx k]
    exact (hs k).apply_add_le hg hA (fun z hz ↦ hL z (interior_subset (hseg hz)) (x k) hxF) hLM
  have hlevk : ∀ k, f (x k) ≤ f (x 0) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := (step k ih).2
      have : 0 ≤ M / 12 * ‖h k‖ ^ 3 := by positivity
      linarith
  exact ⟨hlevk k, step k (hlevk k)⟩

/-- Along the cubic regularization of Newton's method, the iterates stay in the initial level set
`{y | f y ≤ f (x 0)}` [NP03, Lemma 2][NP03]. -/
theorem cubicNewton_apply_le_apply_zero (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hLM : L ≤ M) (hM : 0 ≤ M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) (k : ℕ) :
    f (x k) ≤ f (x 0) :=
  (cubicNewton_aux hg hA hlev hL hLM hM hx hs k).1

/-- Along the cubic regularization of Newton's method, the segment of every step lies in the
interior of the set `F` where the Hessian is Lipschitz [NP03, Lemma 2][NP03]. -/
theorem cubicNewton_segment_subset_interior (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hLM : L ≤ M) (hM : 0 ≤ M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) (k : ℕ) :
    segment ℝ (x k) (x (k + 1)) ⊆ interior F := by
  rw [hx k]
  exact (cubicNewton_aux hg hA hlev hL hLM hM hx hs k).2.1

/-- **Sufficient decrease** along the cubic regularization of Newton's method [NP03, Lemma 4][NP03]:
`f (x (k + 1)) ≤ f (x k) - M/12 ‖h k‖³`. -/
theorem cubicNewton_apply_succ_le (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hLM : L ≤ M) (hM : 0 ≤ M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) - M / 12 * ‖h k‖ ^ 3 :=
  (cubicNewton_aux hg hA hlev hL hLM hM hx hs k).2.2

/-- Along the method, the Hessian is `L`-Lipschitz at `x k` along the step. -/
private theorem cubicNewton_lipschitz_aux (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hLM : L ≤ M) (hM : 0 ≤ M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) (k : ℕ) :
    ∀ z ∈ segment ℝ (x k) (x k + h k), ‖A z - A (x k)‖ ≤ L * ‖z - x k‖ := fun z hz ↦
  hL z (interior_subset ((cubicNewton_aux hg hA hlev hL hLM hM hx hs k).2.1 hz)) (x k)
    (interior_subset (hlev (cubicNewton_apply_le_apply_zero hg hA hlev hL hLM hM hx hs k)))

/-- Along the method, `‖A (x k + h k) - A (x k)‖ ≤ L ‖h k‖`. -/
private theorem cubicNewton_hessian_aux (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hLM : L ≤ M) (hM : 0 ≤ M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) (k : ℕ) :
    ‖A (x k + h k) - A (x k)‖ ≤ L * ‖h k‖ := by
  simpa using cubicNewton_lipschitz_aux hg hA hlev hL hLM hM hx hs k _
    (right_mem_segment ℝ (x k) (x k + h k))

/-- **The cubed steps are summable** along the cubic regularization of Newton's method
[NP03, Theorem 1][NP03]: for `x (k + 1) = x k + h k` with cubic Newton steps `h k`, `0 < M`, `L ≤ M`
and `m ≤ f (x k)` for all `k`, `∑_{k < N} ‖h k‖³ ≤ 12 (f (x 0) - m) / M`. -/
theorem cubicNewton_sum_norm_pow_le (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hLM : L ≤ M) (hM : 0 < M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k))
    (hm : ∀ k, m ≤ f (x k)) (N : ℕ) :
    ∑ k ∈ range N, ‖h k‖ ^ 3 ≤ 12 * (f (x 0) - m) / M := by
  have hdec := cubicNewton_apply_succ_le hg hA hlev hL hLM hM.le hx hs
  have hsum : ∀ N, M / 12 * ∑ k ∈ range N, ‖h k‖ ^ 3 ≤ f (x 0) - f (x N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add]
      linarith [hdec N]
  rw [le_div_iff₀ hM]
  linarith [hsum N, hm N]

/-- Along the cubic regularization of Newton's method, `‖h k‖³` is summable when the values
`f (x k)` are bounded below. -/
theorem cubicNewton_summable_norm_pow (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hLM : L ≤ M) (hM : 0 < M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k))
    (hm : ∀ k, m ≤ f (x k)) : Summable fun k ↦ ‖h k‖ ^ 3 :=
  summable_of_sum_range_le (fun _ ↦ by positivity)
    (cubicNewton_sum_norm_pow_le hg hA hlev hL hLM hM hx hs hm)

/-- [NP03, Theorem 1][NP03]: along the cubic regularization of Newton's method,
`∑ ‖h k‖³ ≤ 12 (f (x 0) - m) / M` when `m ≤ f (x k)` for all `k`. -/
theorem cubicNewton_tsum_norm_pow_le (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hLM : L ≤ M) (hM : 0 < M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k))
    (hm : ∀ k, m ≤ f (x k)) : ∑' k, ‖h k‖ ^ 3 ≤ 12 * (f (x 0) - m) / M :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity)
    (cubicNewton_sum_norm_pow_le hg hA hlev hL hLM hM hx hs hm)

/-- Along the cubic regularization of Newton's method, the steps tend to `0` when the values
`f (x k)` are bounded below. -/
theorem cubicNewton_tendsto_step (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hLM : L ≤ M) (hM : 0 < M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k))
    (hm : ∀ k, m ≤ f (x k)) : Tendsto h atTop (𝓝 0) := by
  have h3 := (cubicNewton_summable_norm_pow hg hA hlev hL hLM hM hx hs hm).tendsto_atTop_zero
  have h4 := h3.rpow_const (p := ((3 : ℕ) : ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at h4
  refine tendsto_zero_iff_norm_tendsto_zero.2 (h4.congr fun k ↦ ?_)
  exact Real.pow_rpow_inv_natCast (norm_nonneg _) three_ne_zero

/-- **The gradients tend to `0`** along the cubic regularization of Newton's method when the
values `f (x k)` are bounded below [NP03, Theorem 1][NP03]. -/
theorem cubicNewton_tendsto_gradient (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hLM : L ≤ M) (hM : 0 < M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k))
    (hm : ∀ k, m ≤ f (x k)) : Tendsto (fun k ↦ g (x k)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := cubicNewton_tendsto_step hg hA hlev hL hLM hM hx hs hm
  have h2 : Tendsto (fun k ↦ (L + M) / 2 * ‖h k‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_norm_zero.comp h1).pow 2).const_mul ((L + M) / 2)
  refine squeeze_zero_norm (fun k ↦ ?_) h2
  rw [hx k]
  exact (hs k).norm_gradient_le hA (cubicNewton_lipschitz_aux hg hA hlev hL hLM hM.le hx hs k)
    hM.le

/-- **Rate of the cubic regularization of Newton's method** [NP03, Theorem 1][NP03],
[Nesterov, Theorem 4.1.1][Nesterov]: for
`m ≤ f (x k)` for all `k` and every `N`, some `k ≤ N` has, with
`D = 12 (f (x 0) - m) / (M (N + 1))`,
`‖g (x (k + 1))‖ ≤ (L + M)/2 D^(2/3)` and `A (x (k + 1)) ⪰ -((2 L + M)/2 D^(1/3)) I`. So the
smallest gradient norm among the first `N + 1` steps is `O(N^(-2/3))`, and at the same iterate
the smallest eigenvalue of the Hessian is at least `-O(N^(-1/3))`. -/
theorem cubicNewton_rate (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hL0 : 0 ≤ L)
    (hLM : L ≤ M) (hM : 0 < M) (hx : ∀ k, x (k + 1) = x k + h k)
    (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) (hm : ∀ k, m ≤ f (x k)) (N : ℕ) :
    ∃ k ≤ N,
      ‖g (x (k + 1))‖ ≤ (L + M) / 2 * (12 * (f (x 0) - m) / (M * (N + 1))) ^ (2 / 3 : ℝ) ∧
      ∀ v, -((2 * L + M) / 2 * (12 * (f (x 0) - m) / (M * (N + 1))) ^ (1 / 3 : ℝ) * ‖v‖ ^ 2) ≤
        ⟪A (x (k + 1)) v, v⟫_ℝ := by
  set D := 12 * (f (x 0) - m) / (M * (N + 1))
  obtain ⟨k, hk, hkD⟩ : ∃ k ∈ range (N + 1), ‖h k‖ ^ 3 ≤ D := by
    apply exists_le_of_sum_le nonempty_range_add_one
    rw [sum_const, card_range, nsmul_eq_mul]
    calc _ ≤ 12 * (f (x 0) - m) / M :=
          cubicNewton_sum_norm_pow_le hg hA hlev hL hLM hM hx hs hm (N + 1)
      _ = ((N + 1 : ℕ) : ℝ) * D := by
        simp only [D]
        push_cast
        field_simp
  obtain ⟨hr1, hr2⟩ := le_rpow_one_div_three (norm_nonneg _) hkD
  refine ⟨k, Nat.lt_succ_iff.1 (mem_range.1 hk), ?_, fun v ↦ ?_⟩
  · rw [hx k]
    calc _ ≤ (L + M) / 2 * ‖h k‖ ^ 2 := (hs k).norm_gradient_le hA
          (cubicNewton_lipschitz_aux hg hA hlev hL hLM hM.le hx hs k) hM.le
      _ ≤ _ := by gcongr
  · rw [hx k]
    have h1 := (hs k).neg_le_inner_hessian
      (cubicNewton_hessian_aux hg hA hlev hL hLM hM.le hx hs k) v
    have h2 : (2 * L + M) / 2 * ‖h k‖ * ‖v‖ ^ 2 ≤
        (2 * L + M) / 2 * D ^ (1 / 3 : ℝ) * ‖v‖ ^ 2 := by
      gcongr
    linarith

/-- **Cluster points are second-order stationary** [NP03, Theorem 2][NP03],
[Nesterov, Theorem 4.1.2][Nesterov]: along the cubic regularization of Newton's method, every
cluster point `z` of the iterates satisfies `g z = 0` and `A z ⪰ 0`. No lower bound on `f` is
needed: the values decrease, so `f z` bounds them below; Nesterov assumes a bounded level set. -/
theorem cubicNewton_eq_zero_and_isPositive_of_mapClusterPt (hg : ∀ x, HasGradientAt f (g x) x)
    (hA : ∀ x, HasFDerivAt g (A x) x) (hlev : {y | f y ≤ f (x 0)} ⊆ interior F)
    (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖) (hLM : L ≤ M) (hM : 0 < M)
    (hx : ∀ k, x (k + 1) = x k + h k) (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) {z : H}
    (hz : MapClusterPt z atTop x) : g z = 0 ∧ (A z).IsPositive := by
  obtain ⟨φ, hφ, hxz⟩ := hz.tendsto_subseq
  have hfc : Continuous f :=
    continuous_iff_continuousAt.2 fun y ↦ (hg y).differentiableAt.continuousAt
  have hlevk := cubicNewton_apply_le_apply_zero hg hA hlev hL hLM hM.le hx hs
  have hanti : Antitone fun k ↦ f (x k) := antitone_nat_of_succ_le fun k ↦ by
    have := cubicNewton_apply_succ_le hg hA hlev hL hLM hM.le hx hs k
    have : 0 ≤ M / 12 * ‖h k‖ ^ 3 := by positivity
    linarith
  -- `f z` bounds the values from below
  have hm : ∀ k, f z ≤ f (x k) := by
    intro k
    refine le_of_tendsto ((hfc.tendsto z).comp hxz) ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop k] with j hj
    exact hanti hj
  -- the iterates and `z` lie in the level set, so in `F`
  have hxF : ∀ k, x k ∈ F := fun k ↦ interior_subset (hlev (hlevk k))
  have hzF : z ∈ F := interior_subset (hlev ((isClosed_le hfc continuous_const).mem_of_tendsto
    hxz (Eventually.of_forall fun j ↦ hlevk (φ j))))
  have hgz : g z = 0 := by
    have h1 := (hA z).continuousAt.tendsto.comp hxz
    have h2 := (cubicNewton_tendsto_gradient hg hA hlev hL hLM hM hx hs hm).comp
      hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  refine ⟨hgz, (ContinuousLinearMap.isPositive_iff _).2
    ⟨isSymmetric_of_hasFDerivAt_gradient (.of_forall hg) (hA z), fun v ↦ ?_⟩⟩
  have hstep := (cubicNewton_tendsto_step hg hA hlev hL hLM hM hx hs hm).comp hφ.tendsto_atTop
  have hx1 : Tendsto (fun k ↦ x (φ k + 1)) atTop (𝓝 z) := by
    have := hxz.add hstep
    rw [add_zero] at this
    exact this.congr fun k ↦ (hx (φ k)).symm
  have hA1 : Tendsto (fun k ↦ A (x (φ k + 1))) atTop (𝓝 (A z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hL _ (hxF _) _ hzF) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx1).const_mul L
  have hAv : Tendsto (fun k ↦ ⟪A (x (φ k + 1)) v, v⟫_ℝ) atTop (𝓝 ⟪A z v, v⟫_ℝ) :=
    (((continuous_eval_const v).tendsto (A z)).comp hA1).inner tendsto_const_nhds
  have hlow : Tendsto (fun k ↦ -((2 * L + M) / 2 * ‖h (φ k)‖ * ‖v‖ ^ 2)) atTop (𝓝 0) := by
    simpa using (((tendsto_norm_zero.comp hstep).const_mul ((2 * L + M) / 2)).mul_const
      (‖v‖ ^ 2)).neg
  refine le_of_tendsto_of_tendsto' hlow hAv fun k ↦ ?_
  rw [hx]
  exact (hs _).neg_le_inner_hessian (cubicNewton_hessian_aux hg hA hlev hL hLM hM.le hx hs _) v

/-- **Rate of the cubic regularization of Newton's method for star-convex functions**
[NP03, Theorem 4][NP03], [Nesterov, Theorem 4.1.4][Nesterov]: if `f` is star-convex with respect
to `x⋆`, `f ((1 - α) y + α x⋆) ≤ (1 - α) f y + α f x⋆` for `α ∈ [0, 1]`, and the iterates satisfy
`‖x k - x⋆‖ ≤ D`, then `f (x (k + 1)) - f x⋆ ≤ 9 (L + M) D³ / (2 (k + 5)²)`. The point `x⋆` need
not be a minimizer, and need not lie in `F`.

With `c = (L + M) D³ / 6` the bound is `27 c / (j + 4)²` at `x j`, `j ≥ 1`. For `M = 2 L`,
[Nesterov, (4.1.26)][Nesterov] is `27 c / (j + 3)²` at `x j`, `j ≥ 0`, under the extra hypothesis
`f (x 0) - f x⋆ ≤ 3 c`; the shift by one comes from the first step, `f (x 1) - f x⋆ ≤ c`, which
is at most `27 c / 5²`, and the induction step with `α = 3 / j` needs only `j ≥ 3`. -/
theorem cubicNewton_rate_of_starConvex_of_norm_sub_le {xs : H}
    (hf : ∀ y, ∀ α ∈ Icc (0 : ℝ) 1, f ((1 - α) • y + α • xs) ≤ (1 - α) * f y + α * f xs)
    (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x)
    (hlev : {y | f y ≤ f (x 0)} ⊆ interior F) (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖)
    (hL0 : 0 ≤ L) (hLM : L ≤ M) (hx : ∀ k, x (k + 1) = x k + h k)
    (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) {D : ℝ} (hD : ∀ k, ‖x k - xs‖ ≤ D)
    (k : ℕ) : f (x (k + 1)) - f xs ≤ 9 * (L + M) * D ^ 3 / (2 * (k + 5) ^ 2) := by
  have hM : 0 ≤ M := hL0.trans hLM
  have hlevk := cubicNewton_apply_le_apply_zero hg hA hlev hL hLM hM hx hs
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  -- if `f x⋆ > f (x 0)`, the bound is trivial
  rcases lt_or_ge (f (x 0)) (f xs) with hxs | hxs
  · have : 0 ≤ 9 * (L + M) * D ^ 3 / (2 * ((k : ℝ) + 5) ^ 2) := by positivity
    linarith [hlevk (k + 1)]
  -- otherwise the segments `[x k, x⋆]` lie in the level set, so in `F`
  have hsegs : ∀ k, segment ℝ (x k) xs ⊆ F := by
    intro k z hz
    rw [segment_eq_image] at hz
    obtain ⟨β, hβ, rfl⟩ := hz
    refine interior_subset (hlev ?_)
    have h1 := hf (x k) β hβ
    have h2 := mul_le_mul_of_nonneg_left (hlevk k) (sub_nonneg.2 hβ.2)
    have h3 := mul_le_mul_of_nonneg_left hxs hβ.1
    show f _ ≤ f (x 0)
    linarith
  set c := (L + M) / 6 * D ^ 3 with hc_def
  have hc : 0 ≤ c := by positivity
  -- one step, compared with the point `(1 - α) x k + α x⋆`
  have hstep : ∀ k, ∀ α ∈ Icc (0 : ℝ) 1,
      f (x (k + 1)) - f xs ≤ (1 - α) * (f (x k) - f xs) + c * α ^ 3 := by
    intro k α hα
    set y := (1 - α) • x k + α • xs
    have hy : y ∈ segment ℝ (x k) xs := ⟨1 - α, α, sub_nonneg.2 hα.2, hα.1, sub_add_cancel 1 α, rfl⟩
    have hxF : x k ∈ F := hsegs k (left_mem_segment ℝ (x k) xs)
    have hLy : ∀ z ∈ segment ℝ (x k) y, ‖A z - A (x k)‖ ≤ L * ‖z - x k‖ := fun z hz ↦
      hL z (hsegs k ((convex_segment (x k) xs).segment_subset (left_mem_segment ℝ _ _) hy hz))
        (x k) hxF
    have h1 := (hs k).apply_add_le_add hg hA
      (cubicNewton_lipschitz_aux hg hA hlev hL hLM hM hx hs k) hLy hLM hM
    rw [← hx k] at h1
    have h2 := hf (x k) α hα
    have h3 : ‖y - x k‖ ≤ α * D := by
      have e : y - x k = α • (xs - x k) := by
        simp only [y]
        module
      rw [e, norm_smul, Real.norm_of_nonneg hα.1, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hD k) hα.1
    have h5 : (L + M) / 6 * ‖y - x k‖ ^ 3 ≤ c * α ^ 3 := by
      calc _ ≤ (L + M) / 6 * (α * D) ^ 3 := by gcongr
        _ = c * α ^ 3 := by
          rw [hc_def]
          ring
    linarith
  have e : 9 * (L + M) * D ^ 3 / (2 * ((k : ℝ) + 5) ^ 2) = 27 * c / ((k : ℝ) + 5) ^ 2 := by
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
    -- the step with `α = 3 / (k + 5)`
    set j : ℝ := (k : ℝ) + 5 with hj_def
    have hj : 5 ≤ j := by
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
    have e3 : ((k + 1 : ℕ) : ℝ) + 5 = j + 1 := by
      push_cast
      ring
    rw [e3]
    linarith

/-- **Rate of the cubic regularization of Newton's method for star-convex functions**
[NP03, Theorem 4][NP03], [Nesterov, Theorem 4.1.4][Nesterov]: if `f` is star-convex with respect
to `x⋆` and `‖y - x⋆‖ ≤ D` on the level set `{y | f y ≤ f (x 0)}`, then
`f (x (k + 1)) - f x⋆ ≤ 9 (L + M) D³ / (2 (k + 5)²)`. -/
theorem cubicNewton_rate_of_starConvex {xs : H}
    (hf : ∀ y, ∀ α ∈ Icc (0 : ℝ) 1, f ((1 - α) • y + α • xs) ≤ (1 - α) * f y + α * f xs)
    (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x)
    (hlev : {y | f y ≤ f (x 0)} ⊆ interior F) (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖)
    (hL0 : 0 ≤ L) (hLM : L ≤ M) (hx : ∀ k, x (k + 1) = x k + h k)
    (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) {D : ℝ}
    (hD : ∀ y, f y ≤ f (x 0) → ‖y - xs‖ ≤ D) (k : ℕ) :
    f (x (k + 1)) - f xs ≤ 9 * (L + M) * D ^ 3 / (2 * (k + 5) ^ 2) :=
  cubicNewton_rate_of_starConvex_of_norm_sub_le hf hg hA hlev hL hL0 hLM hx hs
    (fun k ↦ hD _ (cubicNewton_apply_le_apply_zero hg hA hlev hL hLM (hL0.trans hLM) hx hs k)) k

/-- **Rate of the cubic regularization of Newton's method for convex functions**
[NP03, Theorem 4][NP03], [Nesterov, Theorem 4.1.4][Nesterov]: for convex `f` and iterates with
`‖x k - x⋆‖ ≤ D`, `f (x (k + 1)) - f x⋆ ≤ 9 (L + M) D³ / (2 (k + 5)²)`. -/
theorem cubicNewton_rate_of_convexOn_of_norm_sub_le (hf : ConvexOn ℝ univ f)
    (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x)
    (hlev : {y | f y ≤ f (x 0)} ⊆ interior F) (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖)
    (hL0 : 0 ≤ L) (hLM : L ≤ M) (hx : ∀ k, x (k + 1) = x k + h k)
    (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) {xs : H} {D : ℝ}
    (hD : ∀ k, ‖x k - xs‖ ≤ D) (k : ℕ) :
    f (x (k + 1)) - f xs ≤ 9 * (L + M) * D ^ 3 / (2 * (k + 5) ^ 2) := by
  refine cubicNewton_rate_of_starConvex_of_norm_sub_le (fun y α hα ↦ ?_) hg hA hlev hL hL0 hLM hx
    hs hD k
  simpa [smul_eq_mul] using
    hf.2 (mem_univ y) (mem_univ xs) (sub_nonneg.2 hα.2) hα.1 (sub_add_cancel 1 α)

/-- **Rate of the cubic regularization of Newton's method for convex functions**
[NP03, Theorem 4][NP03], [Nesterov, Theorem 4.1.4][Nesterov]: for convex `f` and `‖y - x⋆‖ ≤ D`
on the level set `{y | f y ≤ f (x 0)}`, `f (x (k + 1)) - f x⋆ ≤ 9 (L + M) D³ / (2 (k + 5)²)`. -/
theorem cubicNewton_rate_of_convexOn (hf : ConvexOn ℝ univ f)
    (hg : ∀ x, HasGradientAt f (g x) x) (hA : ∀ x, HasFDerivAt g (A x) x)
    (hlev : {y | f y ≤ f (x 0)} ⊆ interior F) (hL : ∀ y ∈ F, ∀ z ∈ F, ‖A y - A z‖ ≤ L * ‖y - z‖)
    (hL0 : 0 ≤ L) (hLM : L ≤ M) (hx : ∀ k, x (k + 1) = x k + h k)
    (hs : ∀ k, IsCubicNewtonStep g A M (x k) (h k)) {xs : H} {D : ℝ}
    (hD : ∀ y, f y ≤ f (x 0) → ‖y - xs‖ ≤ D) (k : ℕ) :
    f (x (k + 1)) - f xs ≤ 9 * (L + M) * D ^ 3 / (2 * (k + 5) ^ 2) :=
  cubicNewton_rate_of_convexOn_of_norm_sub_le hf hg hA hlev hL hL0 hLM hx hs
    (fun k ↦ hD _ (cubicNewton_apply_le_apply_zero hg hA hlev hL hLM (hL0.trans hLM) hx hs k)) k

end Method

end Hessian

end ConvexAnalysis
