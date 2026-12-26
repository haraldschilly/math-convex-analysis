/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.CubicNewton
public import ConvexAnalysis.AcceleratedVariants
public import ConvexAnalysis.LineSearchRates
public import ConvexAnalysis.SmoothConvex
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convexity from Hessian bounds, and the two phases of damped Newton

Lower bounds on the Hessian give strong monotonicity of the gradient along segments, strong and
strict convexity on convex sets, and error bounds `‖z - z⋆‖ ≤ ‖∇f z‖ / μ`; with them,
**Newton's method with backtracking** (damped Newton) [BV, Algorithm 9.5][BV] has the two-phase
behaviour of [BV, Section 9.5.3][BV]: a damped phase of at most `(f x₀ - p⋆) / γ` steps, each
decreasing `f` by at least `γ`, followed by a quadratically convergent phase with unit steps.

## Main definitions

* `ConvexAnalysis.IsDampedNewtonRun f f' A α β x p t`: a run of Newton's method with
  backtracking: Newton directions `A (x k) (p k) = -f' (x k)`, steps `t k` found by backtracking
  from `1` with factor `β` for the Armijo condition with constant `α`, and
  `x (k + 1) = x k + t k p k`.
* `ConvexAnalysis.dampedNewtonSeq`: the damped Newton iterates with directions from the inverse
  Hessian; they form a run if the Hessians are invertible
  (`ConvexAnalysis.isDampedNewtonRun_dampedNewtonSeq`).

## Main statements

* `ConvexAnalysis.sub_le_inner_sub_of_le_hessian`: the **integrated Hessian bound**: a lower
  bound `g' t ≤ ⟪A (x + t (y - x)) (y - x), y - x⟫` on `[0, 1]` gives
  `g 1 - g 0 ≤ ⟪f' y - f' x, y - x⟫`; its cases
  `ConvexAnalysis.mul_norm_sub_sq_le_inner_of_hessian` (constant bound `m ‖y - x‖²`) and
  `ConvexAnalysis.mul_one_sub_exp_le_inner_of_hessian` (exponentially decaying bound, as for
  generalised self-concordant functions), and the strict form
  `ConvexAnalysis.inner_sub_pos_of_hessian`.
* `ConvexAnalysis.strongConvexOn_of_hessian`, `ConvexAnalysis.strictConvexOn_of_hessian`:
  **strong and strict convexity from the Hessian** on a convex set.
* `ConvexAnalysis.inner_hessian_nonneg_of_convexOn`: the Hessian of a convex function is positive
  semidefinite.
* `ConvexAnalysis.norm_sub_sq_le_mul_inner_of_hessian`: the gradient is **cocoercive** on a convex
  set where the Hessian lies between `0` and `M I`.
* `ConvexAnalysis.norm_sub_le_of_hessian`: the **error bound** `‖z - z⋆‖ ≤ ‖f' z‖ / μ` if
  `f' z⋆ = 0` and `A ⪰ μ I` on the segment `[z⋆, z]`.
* `ConvexAnalysis.exists_isMinOn_of_strongConvexOn_setOf_le`: a function that is strongly convex on
  one of its level sets has a minimizer.
* `ConvexAnalysis.dampedNewton_le_sub`: **the damped phase** [BV, (9.32), (9.38)][BV]: a
  backtracking Newton step decreases `f` by at least `α β m ‖∇f x‖² / M²`.
* `ConvexAnalysis.dampedNewton_step_eq_one`, `ConvexAnalysis.dampedNewton_norm_le`: **the
  quadratically convergent phase** [BV, (9.33)][BV]: if `L ‖∇f x‖ ≤ 3 (1 - 2 α) m²`, the
  backtracking line search takes the unit step and `‖∇f x⁺‖ ≤ L / (2 m²) ‖∇f x‖²`.
* `ConvexAnalysis.IsDampedNewtonRun.exists_quadratic`: **the two phases** [BV, Section 9.5.3][BV]:
  there is `k₀ ≤ (f x₀ - p⋆) / γ`, `γ = α β m η² / M²`, such that from `k₀` on all steps are
  unit steps, `L / (2 m²) ‖∇f (x (k₀ + j))‖ ≤ (1/2)^(2^j)` and
  `f (x (k₀ + j)) - p⋆ ≤ 2 m³ / L² (1/2)^(2^(j + 1))` (BV's (9.34) applied recursively, and
  (9.35)).
* `ConvexAnalysis.IsDampedNewtonRun.sub_iInf_le`: **the iteration bound** [BV, (9.36)][BV]:
  `f (x k) - p⋆ ≤ ε` for every `k ≥ (f x₀ - p⋆) / γ + log₂ (max 1 (log₂ (ε₀ / ε)))`,
  `ε₀ = 2 m³ / L²`.
* `ConvexAnalysis.isDampedNewtonRun_const_mul_iff`: damped Newton runs are **invariant under a
  positive factor** on the objective.

## Implementation notes

The Hessian is a map `A : H → H →L[ℝ] H` with `HasFDerivAt f' (A x) x`, as in
`NewtonLineSearch.lean`; the Hessian bounds are stated as `m ‖v‖² ≤ ⟪A x v, v⟫`, so no
eigenvalues or matrices are needed and every statement holds in a real Hilbert space. The
integrated bounds compare `t ↦ ⟪f' (x + t (y - x)), y - x⟫` with an antiderivative of the lower
bound by Mathlib's monotonicity from the sign of the derivative, without integrals.

Boyd and Vandenberghe assume `m I ⪯ ∇²f ⪯ M I` and an `L`-Lipschitz Hessian on the initial
sublevel set `S`. Their argument stays within these hypotheses: by continuity, the segments to
the trial points used in the analysis cannot leave the closed set `S`, since `f` decreases along
them. As a simplification, the theorems here assume the upper bounds globally: the gradient is
`M`-Lipschitz and the Hessian `L`-Lipschitz on all of `H`, while the lower bound `m I ⪯ ∇²f` is
assumed only on a convex set `S` containing the initial sublevel set. This covers L2-penalised
logistic regression (`LogisticRegression.lean`), whose Hessian is bounded and Lipschitz
everywhere but whose lower bound is genuinely local: with an intercept, the curvature in the
intercept direction tends to `0` as `|b| → ∞`. BV's setting with all bounds on `S` only, needed
for losses without a globally Lipschitz gradient (Poisson regression with the log link, for
example), is left as a follow-up. `ConvexAnalysis.dampedNewton_step_eq_one` and
`ConvexAnalysis.dampedNewton_norm_le` already use the Lipschitz bound on the Hessian only on the
segment `[x, x + p]`. The Newton decrement bound
`λ (x)² ≥ ‖∇f x‖² / M` uses the symmetry of the Hessian
(`ConvexAnalysis.isSymmetric_of_hasFDerivAt_gradient`). The unit step is shown to be admissible
from `‖p‖ ≤ ‖∇f x‖ / m` directly (BV go through `λ (x) ≤ 3 (1 - 2 α) m^(3/2) / L`), with the
cubic Taylor bound `ConvexAnalysis.abs_sub_sub_le_of_lipschitz_hessian` of `CubicNewton.lean`.
Backtracking is `ConvexAnalysis.backtrack` of `AcceleratedVariants.lean` with initial step `1`,
which is BV's Algorithm 9.2. The optimal value is `⨅ y, f y`, which is finite under the
hypotheses (`ConvexAnalysis.sub_sq_div_le_of_strongConvexOn_sublevel`).

The iteration bound (9.36) is stated with `log₂ (max 1 (log₂ (ε₀ / ε)))`, which is BV's
`log₂ log₂ (ε₀ / ε)` for `ε ≤ ε₀ / 2` and `0` for larger `ε`, where BV's term is negative or
undefined (Lean's `Real.logb` of a negative number is `log₂ |·|`, a junk value).

Mathlib has no Newton's method for optimization and no damped Newton method; no open Mathlib PR
proposes one (searched on 2026-12-03 for damped Newton, Newton method, self-concordant,
backtracking). optlib has no Newton method; ReasBook's formalization of Sun–Yuan treats Newton's
method with matrices on `EuclideanSpace ℝ (Fin n)` (see `NewtonLineSearch.lean`); nothing is
adapted.

## References

* [S. Boyd, L. Vandenberghe, *Convex Optimization*][BV], Cambridge University Press, 2004,
  Section 9.5.3 ((9.32)–(9.38)), Algorithms 9.2 and 9.5.
* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, (3.4).

## Tags

Newton's method, damped Newton method, backtracking line search, Armijo condition, quadratic
convergence, strong convexity, Hessian, error bound
-/

@[expose] public section

open Set Filter Topology Real
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### Convexity and error bounds from Hessian bounds -/

section Hessian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f' : H → H}
  {A : H → H →L[ℝ] H} {x y : H}

/-- The points `x + t (y - x)`, `t ∈ [0, 1]`, lie on the segment `[x, y]`. -/
theorem add_smul_sub_mem_segment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ segment ℝ x y :=
  (convex_segment x y).add_smul_sub_mem (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) ht

/-- The derivative of `t ↦ ⟪f' (x + t d), d⟫` is `⟪A (x + t d) d, d⟫`. -/
theorem hasDerivAt_inner_apply_add_smul {d : H} {t : ℝ}
    (hA : HasFDerivAt f' (A (x + t • d)) (x + t • d)) :
    HasDerivAt (fun t : ℝ ↦ ⟪f' (x + t • d), d⟫_ℝ) ⟪A (x + t • d) d, d⟫_ℝ t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have h2 := hA.comp_hasDerivAt t h1
  have h3 := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t h2
  simp only [innerSL_apply_apply] at h3
  convert h3 using 1
  · ext s
    exact real_inner_comm _ _
  · exact real_inner_comm _ _

/-- **Integrated Hessian bound**: if `f'` has the derivative `A z` at the points of the segment
`[x, y]` and `g` has the derivative `g' t ≤ ⟪A (x + t (y - x)) (y - x), y - x⟫` on `[0, 1]`, then
`g 1 - g 0 ≤ ⟪f' y - f' x, y - x⟫`. The proof compares the two sides by monotonicity, without
integrals. -/
theorem sub_le_inner_sub_of_le_hessian {g g' : ℝ → ℝ}
    (hA : ∀ z ∈ segment ℝ x y, HasFDerivAt f' (A z) z)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, g' t ≤ ⟪A (x + t • (y - x)) (y - x), y - x⟫_ℝ) :
    g 1 - g 0 ≤ ⟪f' y - f' x, y - x⟫_ℝ := by
  set d := y - x
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ ⟪f' (x + t • d), d⟫_ℝ - g t)
      (⟪A (x + t • d) d, d⟫_ℝ - g' t) t := fun t ht ↦
    (hasDerivAt_inner_apply_add_smul (hA _ (add_smul_sub_mem_segment ht))).sub (hg t ht)
  have hmono : MonotoneOn (fun t : ℝ ↦ ⟪f' (x + t • d), d⟫_ℝ - g t) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    exact sub_nonneg.2 (hle t (interior_subset ht))
  have h := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [zero_smul, add_zero, one_smul, d, add_sub_cancel] at h
  rw [inner_sub_left]
  linarith

/-- **Strong monotonicity along a segment from a Hessian bound**: if `f'` has the derivative
`A z` on the segment `[x, y]` and `m ‖y - x‖² ≤ ⟪A z (y - x), y - x⟫` there, then
`m ‖y - x‖² ≤ ⟪f' y - f' x, y - x⟫`. -/
theorem mul_norm_sub_sq_le_inner_of_hessian {m : ℝ}
    (hA : ∀ z ∈ segment ℝ x y, HasFDerivAt f' (A z) z)
    (hm : ∀ z ∈ segment ℝ x y, m * ‖y - x‖ ^ 2 ≤ ⟪A z (y - x), y - x⟫_ℝ) :
    m * ‖y - x‖ ^ 2 ≤ ⟪f' y - f' x, y - x⟫_ℝ := by
  have h := sub_le_inner_sub_of_le_hessian (g := fun t ↦ t * (m * ‖y - x‖ ^ 2)) hA
    (fun t _ ↦ by simpa using (hasDerivAt_id t).mul_const (m * ‖y - x‖ ^ 2))
    fun t ht ↦ hm _ (add_smul_sub_mem_segment ht)
  simpa using h

/-- **The integrated exponential Hessian bound**: if `f'` has the derivative `A z` on the segment
`[x, y]` and `μ e^{-r t} ‖y - x‖² ≤ ⟪A (x + t (y - x)) (y - x), y - x⟫` for `t ∈ [0, 1]`, with
`r > 0`, then `μ (1 - e^{-r}) / r ‖y - x‖² ≤ ⟪f' y - f' x, y - x⟫`. This is the bound that
generalised self-concordance gives, by integrating the lower half of (6) of
[Bach2010, Proposition 1][Bach2010] along the segment. -/
theorem mul_one_sub_exp_le_inner_of_hessian {μ r : ℝ} (hr : 0 < r)
    (hA : ∀ z ∈ segment ℝ x y, HasFDerivAt f' (A z) z)
    (hμ : ∀ t ∈ Icc (0 : ℝ) 1,
      μ * exp (-(r * t)) * ‖y - x‖ ^ 2 ≤ ⟪A (x + t • (y - x)) (y - x), y - x⟫_ℝ) :
    μ * (1 - exp (-r)) / r * ‖y - x‖ ^ 2 ≤ ⟪f' y - f' x, y - x⟫_ℝ := by
  set c := μ * ‖y - x‖ ^ 2
  have hg : ∀ t, HasDerivAt (fun t : ℝ ↦ -(c / r) * exp (-(r * t))) (μ * exp (-(r * t)) *
      ‖y - x‖ ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(r * t)) (-r) t := by
      simpa using (hasDerivAt_id t).const_mul (-r)
    have h2 : HasDerivAt (fun t : ℝ ↦ -(c / r) * exp (-(r * t)))
        (-(c / r) * (exp (-(r * t)) * -r)) t :=
      ((Real.hasDerivAt_exp _).comp t h1).const_mul (-(c / r))
    convert h2 using 1
    simp only [c]
    field_simp
  have h := sub_le_inner_sub_of_le_hessian hA (fun t _ ↦ hg t) hμ
  convert h using 1
  simp only [mul_one, mul_zero, neg_zero, exp_zero, c]
  field_simp
  ring

/-- **Strict monotonicity along a segment from a positive Hessian**: if `f'` has the
derivative `A z` on the segment `[x, y]` and `0 < ⟪A z (y - x), y - x⟫` there, then
`0 < ⟪f' y - f' x, y - x⟫`. -/
theorem inner_sub_pos_of_hessian (hA : ∀ z ∈ segment ℝ x y, HasFDerivAt f' (A z) z)
    (hpos : ∀ z ∈ segment ℝ x y, 0 < ⟪A z (y - x), y - x⟫_ℝ) :
    0 < ⟪f' y - f' x, y - x⟫_ℝ := by
  set d := y - x
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ ⟪f' (x + t • d), d⟫_ℝ)
      ⟪A (x + t • d) d, d⟫_ℝ t := fun t ht ↦
    hasDerivAt_inner_apply_add_smul (hA _ (add_smul_sub_mem_segment ht))
  have hmono : StrictMonoOn (fun t : ℝ ↦ ⟪f' (x + t • d), d⟫_ℝ) (Icc 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    exact hpos _ (add_smul_sub_mem_segment (interior_subset ht))
  have h := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simp only [zero_smul, add_zero, one_smul, d, add_sub_cancel] at h
  rw [inner_sub_left]
  linarith

/-- **Error bound from a Hessian bound on a segment**: if `f' z⋆ = 0`, `f'` has the derivative
`A w` on the segment `[z⋆, z]` and `μ ‖v‖² ≤ ⟪A w v, v⟫` there with `μ > 0`, then
`‖z - z⋆‖ ≤ ‖f' z‖ / μ`. For a minimiser `z⋆` of a function with gradient `f'` and Hessian `A`
this bounds the distance to the minimiser by the gradient. -/
theorem norm_sub_le_of_hessian {xs z : H} {μ : ℝ} (hμ : 0 < μ) (hxs : f' xs = 0)
    (hA : ∀ w ∈ segment ℝ xs z, HasFDerivAt f' (A w) w)
    (hm : ∀ w ∈ segment ℝ xs z, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A w v, v⟫_ℝ) :
    ‖z - xs‖ ≤ ‖f' z‖ / μ := by
  have h := mul_norm_sub_sq_le_inner_of_hessian hA fun w hw ↦ hm w hw (z - xs)
  rw [hxs, sub_zero] at h
  have h2 := real_inner_le_norm (f' z) (z - xs)
  rw [le_div_iff₀ hμ]
  rcases (norm_nonneg (z - xs)).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · nlinarith

/-- The pointwise estimate behind `ConvexAnalysis.norm_sub_sq_le_mul_inner_of_hessian`. -/
private theorem inner_sub_smul_apply_le {G : H →L[ℝ] H} (hsym : (G : H →ₗ[ℝ] H).IsSymmetric)
    {M : ℝ} (hM : 0 < M)
    (h0 : ∀ z, 0 ≤ ⟪G z, z⟫_ℝ) (hb : ∀ z, ⟪G z, z⟫_ℝ ≤ M * ‖z‖ ^ 2) (v s : H) :
    ⟪v - (M / 2) • s, G s⟫_ℝ ≤ ‖v‖ ^ 2 / 2 := by
  have h1 := h0 (v - M • s)
  have h2 := hb v
  have h3 : ⟪G v, s⟫_ℝ = ⟪v, G s⟫_ℝ := hsym v s
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, h3,
    real_inner_comm v (G s)] at h1
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm (G s) s]
  have : M * (⟪v, G s⟫_ℝ - M / 2 * ⟪G s, s⟫_ℝ) ≤ M * (‖v‖ ^ 2 / 2) := by nlinarith
  exact le_of_mul_le_mul_left this hM

/-- **Cocoercivity from Hessian bounds on a convex set**: if `f'` has the symmetric derivative `A x`
within the convex set `S` at its points, with `0 ≤ ⟪A x z, z⟫ ≤ M ‖z‖²`, `M > 0`, then
`‖f' y - f' z‖² ≤ M ⟪f' y - f' z, y - z⟫` for `y, z ∈ S`. The Baillon–Haddad theorem
`ConvexAnalysis.norm_sub_sq_le_mul_inner` needs no second derivative, but all of the space. -/
theorem norm_sub_sq_le_mul_inner_of_hessian {S : Set H} (hS : Convex ℝ S) {M : ℝ} (hM : 0 < M)
    (hA : ∀ x ∈ S, HasFDerivWithinAt f' (A x) S x) (hsym : ∀ x ∈ S, (A x : H →ₗ[ℝ] H).IsSymmetric)
    (h0 : ∀ x ∈ S, ∀ z, 0 ≤ ⟪A x z, z⟫_ℝ) (hb : ∀ x ∈ S, ∀ z, ⟪A x z, z⟫_ℝ ≤ M * ‖z‖ ^ 2)
    {y z : H} (hy : y ∈ S) (hz : z ∈ S) :
    ‖f' y - f' z‖ ^ 2 ≤ M * ⟪f' y - f' z, y - z⟫_ℝ := by
  set v := f' y - f' z with hv
  set w := v - (M / 2) • (y - z) with hw
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t ↦ ⟪w, f' (z + t • (y - z))⟫_ℝ := ⟨_, rfl⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (y - z) ∈ S := fun t ht ↦
    hS.add_smul_sub_mem hz hy ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ
      ⟪w, A (z + t • (y - z)) (y - z)⟫_ℝ (Icc 0 1) t := fun t ht ↦ by
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ z + t • (y - z)) (y - z) (Icc 0 1) t := by
      simpa using (((hasDerivAt_id t).smul_const (y - z)).const_add z).hasDerivWithinAt
    have h2 := (hA _ (hmem t ht)).comp_hasDerivWithinAt t h1 hmem
    rw [hφ]
    exact ((innerSL ℝ w).hasFDerivAt.comp_hasDerivWithinAt t h2)
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ ⟪w, A (z + t • (y - z)) (y - z)⟫_ℝ) one_pos
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hcS := hmem c (Ioo_subset_Icc_self hc)
  have h1 := inner_sub_smul_apply_le (hsym _ hcS) hM (h0 _ hcS) (hb _ hcS) v (y - z)
  rw [← hw, h, hφ] at h1
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero, div_one, ← inner_sub_right,
    ← hv] at h1
  rw [hw, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm] at h1
  linarith

variable [CompleteSpace H] {f : H → ℝ} {s : Set H}

/-- **Strong convexity from a Hessian bound** on a convex set: if `f` has the gradient `f'` and
`f'` the derivative `A x` at the points of the convex set `s`, and `m ‖v‖² ≤ ⟪A x v, v⟫` for
`x ∈ s`, then `f` is `m`-strongly convex on `s`. For `m = 0` in normed spaces, with the second
derivative `f'' x : E →L[ℝ] E →L[ℝ] ℝ` and derivatives within `s`, see
`ConvexAnalysis.convexOn_of_hasFDerivWithinAt2_nonneg`. -/
theorem strongConvexOn_of_hessian {m : ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (hA : ∀ x ∈ s, HasFDerivAt f' (A x) x)
    (hm : ∀ x ∈ s, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) : StrongConvexOn s m f := by
  refine strongConvexOn_of_mul_norm_sub_sq_le_inner hs
    (fun x hx ↦ HasGradientAt.hasGradientWithinAt (hf x hx)) fun x hx y hy ↦ ?_
  have h := mul_norm_sub_sq_le_inner_of_hessian (x := y) (y := x)
    (fun z hz ↦ hA z (hs.segment_subset hy hx hz)) fun z hz ↦ hm z (hs.segment_subset hy hx hz) _
  rwa [real_inner_comm] at h

/-- **The Hessian of a convex function is positive semidefinite**, the converse of
`ConvexAnalysis.strongConvexOn_of_hessian` for `m = 0` on the whole space. -/
theorem inner_hessian_nonneg_of_convexOn {g : H → H} {A : H →L[ℝ] H} (hf : ConvexOn ℝ univ f)
    (hg : ∀ x, HasGradientAt f (g x) x) (hA : HasFDerivAt g A x) (v : H) : 0 ≤ ⟪A v, v⟫_ℝ := by
  have h := hasDerivAt_inner_apply_add_smul (f' := g) (A := fun _ ↦ A) (x := x) (d := v) (t := 0)
    (by simpa using hA)
  have hm : Monotone fun t : ℝ ↦ ⟪g (x + t • v), v⟫_ℝ := fun s t hst ↦ by
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    have h1 := ConvexOn.inner_sub_sub_nonneg_of_hasGradientWithinAt hf (mem_univ (x + t • v))
      (mem_univ (x + s • v)) (HasGradientAt.hasGradientWithinAt (hg _))
      (HasGradientAt.hasGradientWithinAt (hg _))
    rw [add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_left, real_inner_comm,
      inner_sub_left] at h1
    have := nonneg_of_mul_nonneg_right h1 (sub_pos.2 hst)
    exact sub_nonneg.1 this
  have h2 := hm.deriv_nonneg (x := 0)
  rwa [h.deriv] at h2

/-- **Strict convexity from a positive definite Hessian** on a convex set: if `f` has the
gradient `f'` and `f'` the derivative `A x` at the points of the convex set `s`, and
`0 < ⟪A x v, v⟫` for `x ∈ s` and `v ≠ 0`, then `f` is strictly convex on `s`. -/
theorem strictConvexOn_of_hessian (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (hA : ∀ x ∈ s, HasFDerivAt f' (A x) x)
    (hpos : ∀ x ∈ s, ∀ v, v ≠ 0 → 0 < ⟪A x v, v⟫_ℝ) : StrictConvexOn ℝ s f := by
  refine strictConvexOn_of_inner_sub_sub_pos hs
    (fun x hx ↦ HasGradientAt.hasGradientWithinAt (hf x hx)) fun x hx y hy hxy ↦ ?_
  have h := inner_sub_pos_of_hessian (x := y) (y := x)
    (fun z hz ↦ hA z (hs.segment_subset hy hx hz))
    fun z hz ↦ hpos z (hs.segment_subset hy hx hz) _ (sub_ne_zero.2 hxy)
  rwa [real_inner_comm] at h

end Hessian

/-! ### The two phases of damped Newton -/

section DampedNewton

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H} {A : H → H →L[ℝ] H} {α β m M L : ℝ}

/-- A run of **Newton's method with backtracking** (damped Newton) [BV, Algorithm 9.5][BV]:
Newton directions `A (x k) (p k) = -f' (x k)` (with the Hessian `A`), steps `t k` found by
backtracking from `1` with factor `β` for the Armijo condition with constant `α`
([BV, Algorithm 9.2][BV], `ConvexAnalysis.backtrack`), and `x (k + 1) = x k + t k p k`. -/
structure IsDampedNewtonRun (f : H → ℝ) (f' : H → H) (A : H → H →L[ℝ] H) (α β : ℝ)
    (x p : ℕ → H) (t : ℕ → ℝ) : Prop where
  /-- The directions are Newton directions. -/
  apply_eq : ∀ k, A (x k) (p k) = -f' (x k)
  /-- The steps are found by backtracking from `1`. -/
  step_eq : ∀ k, t k = backtrack (ArmijoCondition f f' α (x k) (p k)) 1 β
  /-- The iteration. -/
  succ_eq : ∀ k, x (k + 1) = x k + t k • p k

omit [CompleteSpace H] in
/-- **Damped Newton does not see a positive factor on the objective**: for `c > 0`, the runs for
`c f` (with gradient `c ∇f` and Hessian `c ∇²f`) are the runs for `f`, with the same iterates,
directions and steps. Both the Newton direction and the Armijo condition are invariant. -/
theorem isDampedNewtonRun_const_mul_iff {x p : ℕ → H} {t : ℕ → ℝ} {c : ℝ} (hc : 0 < c) :
    IsDampedNewtonRun (fun y ↦ c * f y) (fun y ↦ c • f' y) (fun y ↦ c • A y) α β x p t ↔
      IsDampedNewtonRun f f' A α β x p t := by
  have harm : ∀ y q, ArmijoCondition (fun y ↦ c * f y) (fun y ↦ c • f' y) α y q =
      ArmijoCondition f f' α y q := fun y q ↦ by
    funext τ
    apply propext
    simp only [ArmijoCondition, real_inner_smul_left]
    rw [show c * f y + α * τ * (c * ⟪f' y, q⟫_ℝ) = c * (f y + α * τ * ⟪f' y, q⟫_ℝ) by ring]
    exact mul_le_mul_iff_of_pos_left hc
  have hdir : ∀ k, (c • A (x k)) (p k) = -(c • f' (x k)) ↔ A (x k) (p k) = -f' (x k) :=
    fun k ↦ by rw [smul_apply, ← smul_neg, smul_right_inj hc.ne']
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun k ↦ (hdir k).1 (h1 k), fun k ↦ by rw [h2 k, harm], h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun k ↦ (hdir k).2 (h1 k), fun k ↦ by rw [h2 k, harm], h3⟩

/-- **Damped Newton iterates**: Newton directions `(A x)⁻¹ (-f' x)` and steps found by
backtracking from `1` with factor `β` for the Armijo condition with constant `α`. -/
noncomputable def dampedNewtonSeq (f : H → ℝ) (f' : H → H) (A : H → H →L[ℝ] H) (α β : ℝ)
    (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 =>
    let x := dampedNewtonSeq f f' A α β x₀ k
    let p := (A x).inverse (-f' x)
    x + backtrack (ArmijoCondition f f' α x p) 1 β • p

omit [CompleteSpace H] in
/-- **Existence of damped Newton runs**: if all Hessians `A x` are invertible, the iterates
`ConvexAnalysis.dampedNewtonSeq` form a run of damped Newton. -/
theorem isDampedNewtonRun_dampedNewtonSeq {x₀ : H} (hA : ∀ x, (A x).IsInvertible) :
    IsDampedNewtonRun f f' A α β (dampedNewtonSeq f f' A α β x₀)
      (fun k ↦ (A (dampedNewtonSeq f f' A α β x₀ k)).inverse
        (-f' (dampedNewtonSeq f f' A α β x₀ k)))
      (fun k ↦ backtrack (ArmijoCondition f f' α (dampedNewtonSeq f f' A α β x₀ k)
        ((A (dampedNewtonSeq f f' A α β x₀ k)).inverse
          (-f' (dampedNewtonSeq f f' A α β x₀ k)))) 1 β) where
  apply_eq _ := (hA _).self_apply_inverse _
  step_eq _ := rfl
  succ_eq _ := rfl

omit [CompleteSpace H] in
/-- A Newton direction `0` occurs only at a critical point: `A x 0 = -f' x` gives `f' x = 0`. -/
private theorem eq_zero_of_apply_zero_eq_neg {x : H} (hp : A x 0 = -f' x) : f' x = 0 := by
  rw [map_zero] at hp
  exact neg_eq_zero.1 hp.symm

omit [CompleteSpace H] in
/-- The derivative of an `M`-Lipschitz map on a nontrivial space has norm at most `M`, and
`M ≥ 0`. -/
private theorem nonneg_and_norm_le_of_lipschitz [Nontrivial H] {x : H}
    (hA : HasFDerivAt f' (A x) x) (hM : ∀ x y, ‖f' x - f' y‖ ≤ M * ‖x - y‖) :
    0 ≤ M ∧ ‖A x‖ ≤ M := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hM0 : 0 ≤ M := nonneg_of_norm_sub_le_mul_norm_sub (g := f') (y := u) (z := 0) hu (hM u 0)
  exact ⟨hM0, hA.le_of_lip' hM0 (Eventually.of_forall fun y ↦ hM y x)⟩

omit [CompleteSpace H] in
/-- **The Newton direction descends where the Hessian is bounded below**: if `A x p = -f' x`
and `m ‖v‖² ≤ ⟪A x v, v⟫` for all `v`, then `m ‖p‖² ≤ -⟪f' x, p⟫`. (With
`ConvexAnalysis.mul_norm_le_norm_apply_of_mul_norm_sq_le` also `m ‖p‖ ≤ ‖f' x‖`.) -/
theorem mul_norm_sq_le_neg_inner_of_apply_eq_neg {x p : H} (hp : A x p = -f' x)
    (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) : m * ‖p‖ ^ 2 ≤ -⟪f' x, p⟫_ℝ := by
  have h1 := hm p
  rwa [hp, inner_neg_left] at h1

omit [CompleteSpace H] in
/-- `m ‖p‖ ≤ ‖f' x‖` for the Newton direction `A x p = -f' x` if `A x ⪰ m I`. -/
private theorem mul_norm_le_of_apply_eq_neg {x p : H} (hp : A x p = -f' x)
    (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) : m * ‖p‖ ≤ ‖f' x‖ := by
  simpa [hp] using mul_norm_le_norm_apply_of_mul_norm_sq_le hm p

/-- **The Newton decrement bounds the gradient** ([BV, Section 9.5.3][BV]: `λ (x)² ≥ ‖∇f x‖² / M`):
if `f` has the gradient `f'` everywhere, `f'` is `M`-Lipschitz with derivative `A x` at `x`,
`A x ⪰ 0` and `A x p = -f' x`, then `‖f' x‖² ≤ M (-⟪f' x, p⟫)`. -/
theorem norm_sq_le_mul_neg_inner_of_newton {x p : H} (hf : ∀ x, HasGradientAt f (f' x) x)
    (hA : HasFDerivAt f' (A x) x) (hM : ∀ x y, ‖f' x - f' y‖ ≤ M * ‖x - y‖)
    (hpos : ∀ v, 0 ≤ ⟪A x v, v⟫_ℝ) (hp : A x p = -f' x) :
    ‖f' x‖ ^ 2 ≤ M * -⟪f' x, p⟫_ℝ := by
  have hsym := isSymmetric_of_hasFDerivAt_gradient (Eventually.of_forall hf) hA
  rcases subsingleton_or_nontrivial H with hH | hH
  · simp [Subsingleton.elim (f' x) 0]
  obtain ⟨-, hAM⟩ := nonneg_and_norm_le_of_lipschitz hA hM
  have h := norm_map_sq_le_mul_inner (T := (A x : H →ₗ[ℝ] H)) hsym hpos
    (fun z ↦ by
      simp only [ContinuousLinearMap.coe_coe]
      have h1 := real_inner_le_norm (A x z) z
      have h2 := (A x).le_opNorm z
      have h3 : ‖A x‖ * ‖z‖ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_right hAM (norm_nonneg z)
      have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg z)
      nlinarith [norm_nonneg z]) p
  simp only [ContinuousLinearMap.coe_coe, hp, norm_neg, inner_neg_left] at h
  exact h

omit [CompleteSpace H] in
/-- A lower Hessian bound is at most the Lipschitz constant of the gradient: if `f'` is
`M`-Lipschitz with derivative `A x` at `x` and `m ‖v‖² ≤ ⟪A x v, v⟫` for all `v`, on a nontrivial
space, then `m ≤ M`. -/
theorem le_of_mul_norm_sq_le_inner_of_lipschitz [Nontrivial H] {x : H}
    (hA : HasFDerivAt f' (A x) x) (hM : ∀ x y, ‖f' x - f' y‖ ≤ M * ‖x - y‖)
    (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) : m ≤ M := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  obtain ⟨-, hAM⟩ := nonneg_and_norm_le_of_lipschitz hA hM
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h1 := mul_norm_le_norm_apply_of_mul_norm_sq_le hm u
  have h2 := ((A x).le_opNorm u).trans (mul_le_mul_of_nonneg_right hAM hun.le)
  exact le_of_mul_le_mul_right (h1.trans h2) hun

/-- **The damped phase** [BV, Section 9.5.3, (9.32), (9.38)][BV]: if `f` has the gradient `f'`
with an `M`-Lipschitz gradient and Hessian `A`, `m ‖v‖² ≤ ⟪A x v, v⟫` at `x` with `m > 0`,
`A x p = -f' x`, `0 < α ≤ 1/2` and `0 < β < 1`, then the step `t` of backtracking from `1`
satisfies the Armijo condition, `t > 0`, and decreases `f` by at least `α β m ‖∇f x‖² / M²`:
`f (x + t p) ≤ f x - α β m / M² ‖f' x‖²`. -/
theorem dampedNewton_le_sub {x p : H} (hf : ∀ x, HasGradientAt f (f' x) x)
    (hA : HasFDerivAt f' (A x) x) (hM : ∀ x y, ‖f' x - f' y‖ ≤ M * ‖x - y‖) (hm0 : 0 < m)
    (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) (hp : A x p = -f' x) (hα0 : 0 < α)
    (hα : α ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ArmijoCondition f f' α x p (backtrack (ArmijoCondition f f' α x p) 1 β) ∧
      0 < backtrack (ArmijoCondition f f' α x p) 1 β ∧
      f (x + backtrack (ArmijoCondition f f' α x p) 1 β • p) ≤
        f x - α * β * m / M ^ 2 * ‖f' x‖ ^ 2 := by
  have hpm := mul_norm_sq_le_neg_inner_of_apply_eq_neg hp hm
  have hdec := norm_sq_le_mul_neg_inner_of_newton hf hA hM
    (fun v ↦ (mul_nonneg hm0.le (sq_nonneg _)).trans (hm v)) hp
  rcases eq_or_ne p 0 with rfl | hp0
  · have hg := eq_zero_of_apply_zero_eq_neg hp
    have hP : ArmijoCondition f f' α x 0 1 := by simp [ArmijoCondition]
    rw [backtrack_eq_self hP]
    simp [hg, hP]
  have : Nontrivial H := ⟨⟨p, 0, hp0⟩⟩
  have hmM := le_of_mul_norm_sq_le_inner_of_lipschitz hA hM hm
  have hMpos : 0 < M := hm0.trans_le hmM
  -- every step `τ ∈ (0, m / M]` satisfies the Armijo condition
  have hP : ∀ τ, 0 < τ → τ ≤ m / M → ArmijoCondition f f' α x p τ := by
    intro τ hτ hτm
    have hdl := descent_lemma hf hM x (x + τ • p)
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hτ.le] at hdl
    have hτM : τ * M ≤ m := by rwa [le_div_iff₀ hMpos] at hτm
    unfold ArmijoCondition
    have hlam : 0 ≤ -⟪f' x, p⟫_ℝ := le_trans (by positivity) hpm
    nlinarith [mul_le_mul_of_nonneg_left hτM (mul_nonneg hτ.le (sq_nonneg ‖p‖)),
      mul_le_mul_of_nonneg_left hpm hτ.le, mul_nonneg hτ.le hlam]
  obtain ⟨hA1, hA2, -⟩ := backtrack_spec one_pos hβ0 hβ1 (div_pos hm0 hMpos) hP
  set t := backtrack (ArmijoCondition f f' α x p) 1 β
  have hβm : β * (m / M) ≤ 1 := by
    have : m / M ≤ 1 := (div_le_one hMpos).2 hmM
    nlinarith
  rw [min_eq_right hβm] at hA2
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) hA2
  refine ⟨hA1, ht0, ?_⟩
  have h1 : f (x + t • p) ≤ f x + α * t * ⟪f' x, p⟫_ℝ := hA1
  have h2 : α * (β * (m / M)) * (-⟪f' x, p⟫_ℝ) ≤ α * t * (-⟪f' x, p⟫_ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 hα0.le)
      (le_trans (by positivity) hpm)
  have h3 : α * β * m / M ^ 2 * ‖f' x‖ ^ 2 ≤ α * (β * (m / M)) * (-⟪f' x, p⟫_ℝ) := by
    have : α * β * m / M ^ 2 * ‖f' x‖ ^ 2 = α * (β * (m / M)) * (‖f' x‖ ^ 2 / M) := by
      field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hMpos]
    linarith
  linarith

/-- **The unit step in the quadratically convergent phase** [BV, Section 9.5.3][BV]: if `f` has
the gradient `f'` and Hessian `A` everywhere, `‖A z - A x‖ ≤ L ‖z - x‖` on the segment
`[x, x + p]`, `m ‖v‖² ≤ ⟪A x v, v⟫` at `x` with `m > 0`, `A x p = -f' x`, `α < 1/2` and
`L ‖f' x‖ ≤ 3 (1 - 2 α) m²`, then the unit step satisfies the Armijo condition, so backtracking
from `1` returns `1`. -/
theorem dampedNewton_step_eq_one {x p : H} (hf : ∀ x, HasGradientAt f (f' x) x)
    (hA : ∀ x, HasFDerivAt f' (A x) x)
    (hL : ∀ z ∈ segment ℝ x (x + p), ‖A z - A x‖ ≤ L * ‖z - x‖) (hm0 : 0 < m)
    (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) (hp : A x p = -f' x)
    (hα : α < 1 / 2) (hη : L * ‖f' x‖ ≤ 3 * (1 - 2 * α) * m ^ 2) :
    ArmijoCondition f f' α x p 1 ∧ backtrack (ArmijoCondition f f' α x p) 1 β = 1 := by
  have hpm := mul_norm_sq_le_neg_inner_of_apply_eq_neg hp hm
  have hpg := mul_norm_le_of_apply_eq_neg hp hm
  have hT := abs_sub_sub_le_of_lipschitz_hessian (x := x) (h := p) (L := L)
    (fun z _ ↦ hf z) (fun z _ ↦ hA z) hL
  rw [hp, inner_neg_left] at hT
  have hT' := (abs_le.1 hT).2
  have hL0 : 0 ≤ L ∨ p = 0 := by
    rcases eq_or_ne p 0 with h | h
    · exact Or.inr h
    · exact Or.inl (nonneg_of_norm_sub_le_mul_norm_sub (g := A) (y := x + p) (z := x)
        (by simpa using h) (hL _ (right_mem_segment ℝ _ _)))
  have hcube : L / 6 * ‖p‖ ^ 3 ≤ (1 / 2 - α) * (m * ‖p‖ ^ 2) := by
    rcases hL0 with hL0 | rfl
    · have h1 : L * (m * ‖p‖) ≤ L * ‖f' x‖ := mul_le_mul_of_nonneg_left hpg hL0
      have h2 : L * ‖p‖ * m ≤ 3 * (1 - 2 * α) * m ^ 2 := by nlinarith
      have h3 : L * ‖p‖ ≤ 3 * (1 - 2 * α) * m := by
        have : L * ‖p‖ * m ≤ (3 * (1 - 2 * α) * m) * m := by nlinarith
        exact le_of_mul_le_mul_right this hm0
      have hp2 : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h3 hp2]
    · simp
  have hP : ArmijoCondition f f' α x p 1 := by
    unfold ArmijoCondition
    rw [one_smul, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left hpm (by linarith : (0 : ℝ) ≤ 1 / 2 - α)]
  exact ⟨hP, backtrack_eq_self hP⟩

omit [CompleteSpace H] in
/-- **Quadratic decrease of the gradient** [BV, (9.33)][BV]: if `f'` has the derivative `A z` on
the segment `[x, x + p]` with `‖A z - A x‖ ≤ L ‖z - x‖` there, `m ‖v‖² ≤ ⟪A x v, v⟫` at `x` with
`m > 0` and `A x p = -f' x`, then `‖f' (x + p)‖ ≤ L / (2 m²) ‖f' x‖²`. -/
theorem dampedNewton_norm_le {x p : H} (hA : ∀ z ∈ segment ℝ x (x + p), HasFDerivAt f' (A z) z)
    (hL : ∀ z ∈ segment ℝ x (x + p), ‖A z - A x‖ ≤ L * ‖z - x‖) (hm0 : 0 < m)
    (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) (hp : A x p = -f' x) :
    ‖f' (x + p)‖ ≤ L / (2 * m ^ 2) * ‖f' x‖ ^ 2 := by
  have hpg := mul_norm_le_of_apply_eq_neg hp hm
  have hT := norm_sub_sub_apply_le_of_segment_subset (D := segment ℝ x (x + p)) subset_rfl
    (fun z hz ↦ (hA z hz).hasFDerivWithinAt) hL
  rw [add_sub_cancel_left, hp, sub_neg_eq_add, sub_add_cancel] at hT
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [add_zero, eq_zero_of_apply_zero_eq_neg hp]
    simp
  have hL0 : 0 ≤ L := nonneg_of_norm_sub_le_mul_norm_sub (g := A) (y := x + p) (z := x)
    (by simpa using hp0) (hL _ (right_mem_segment ℝ _ _))
  refine hT.trans ?_
  have h1 : ‖p‖ ^ 2 ≤ (‖f' x‖ / m) ^ 2 := by
    gcongr
    rw [le_div_iff₀ hm0]
    linarith
  calc L / 2 * ‖p‖ ^ 2 ≤ L / 2 * (‖f' x‖ / m) ^ 2 := by gcongr
    _ = L / (2 * m ^ 2) * ‖f' x‖ ^ 2 := by field_simp

/-- **The suboptimality on a sublevel set of a strongly convex function**
([BV, (9.9)][BV]): if `f` has the gradient `f'`, is `m`-strongly convex on a convex set `S`
containing the sublevel set `{y | f y ≤ c}`, `m > 0`, and `f x ≤ c`, then
`f x - ‖f' x‖² / (2 m) ≤ f y` for every `y`. -/
theorem sub_sq_div_le_of_strongConvexOn_sublevel {S : Set H} {c : ℝ}
    (hf : ∀ x, HasGradientAt f (f' x) x) (hS : StrongConvexOn S m f)
    (hSf : {y | f y ≤ c} ⊆ S) (hm0 : 0 < m) {x : H} (hx : f x ≤ c) (y : H) :
    f x - ‖f' x‖ ^ 2 / (2 * m) ≤ f y := by
  have hsq : 0 ≤ ‖f' x‖ ^ 2 / (2 * m) := by positivity
  by_cases hy : f y ≤ c
  · have h := StrongConvexOn.add_hasGradientWithinAt_add_le hS (hSf hx) (hSf hy)
      (HasGradientAt.hasGradientWithinAt (hf x))
    have h1 := abs_real_inner_le_norm (f' x) (y - x)
    have h2 : -(‖f' x‖ * ‖y - x‖) ≤ ⟪f' x, y - x⟫_ℝ := by linarith [neg_abs_le ⟪f' x, y - x⟫_ℝ]
    have h3 : ‖f' x‖ ^ 2 / (2 * m) + m / 2 * ‖y - x‖ ^ 2 - ‖f' x‖ * ‖y - x‖ ≥ 0 := by
      have : ‖f' x‖ ^ 2 / (2 * m) + m / 2 * ‖y - x‖ ^ 2 - ‖f' x‖ * ‖y - x‖ =
          (‖f' x‖ - m * ‖y - x‖) ^ 2 / (2 * m) := by
        field_simp
        ring
      rw [this]
      positivity
    linarith
  · linarith [not_le.1 hy]

/-- **Existence of the minimizer**: a function on a real Hilbert space with gradient `f'` that is
`m`-strongly convex, `m > 0`, on its level set `{y | f y ≤ f x₀}` has a minimizer. -/
theorem exists_isMinOn_of_strongConvexOn_setOf_le {x₀ : H}
    (hf : ∀ y, HasGradientAt f (f' y) y) (hm : 0 < m)
    (hconv : StrongConvexOn {y | f y ≤ f x₀} m f) : ∃ xs, IsMinOn f univ xs := by
  have hx0 : x₀ ∈ {y | f y ≤ f x₀} := le_refl (f x₀)
  have hcont : Continuous f :=
    continuous_iff_continuousAt.2 fun y ↦ (hf y).differentiableAt.continuousAt
  -- `f` plus the indicator function of the level set is strongly convex and bounded below
  obtain ⟨xs, hxs, -⟩ := UniformConvexFun.existsUnique_isMinOn_of_coe_le
    (strongConvexFun_coe_add_convexIndicator_iff.2 hconv) (isModulus_const_mul_sq (half_pos hm))
    ((lowerSemicontinuous_coe_add_convexIndicator_iff (isClosed_le hcont continuous_const)).2
      (hcont.lowerSemicontinuous.lowerSemicontinuousOn _))
    ⟨fun y ↦ by by_cases hy : y ∈ {y | f y ≤ f x₀} <;> simp [convexIndicator, hy],
      x₀, by simp⟩
    (b := f x₀ - ‖f' x₀‖ ^ 2 / (2 * m)) fun y ↦ by
      have h := sub_sq_div_le_of_strongConvexOn_sublevel hf hconv subset_rfl hm hx0 y
      by_cases hy : y ∈ {y | f y ≤ f x₀}
      · simpa [convexIndicator_of_mem hy] using mod_cast h
      · simp [convexIndicator_of_notMem hy]
  have hmin : ∀ y, f y ≤ f x₀ → f xs ≤ f y := fun y hy ↦ by
    have h : (f xs : EReal) + convexIndicator {y | f y ≤ f x₀} xs ≤
        f y + convexIndicator {y | f y ≤ f x₀} y := hxs (mem_univ y)
    have hy' : y ∈ {y | f y ≤ f x₀} := hy
    rw [convexIndicator_of_mem hy', add_zero] at h
    by_cases hs : xs ∈ {y | f y ≤ f x₀}
    · rw [convexIndicator_of_mem hs, add_zero] at h
      exact_mod_cast h
    · rw [convexIndicator_of_notMem hs, EReal.coe_add_top] at h
      exact absurd h (by simp)
  refine ⟨xs, fun y _ ↦ ?_⟩
  rcases le_total (f y) (f x₀) with hy | hy
  · exact hmin y hy
  · exact (hmin x₀ le_rfl).trans hy

variable {x p : ℕ → H} {t : ℕ → ℝ}

/-- **The two phases of damped Newton** [BV, Section 9.5.3][BV]: let `f` have the gradient `f'`,
`M`-Lipschitz, and the Hessian `A`, `L`-Lipschitz with `L > 0`, on all of `H`, and
`m ‖v‖² ≤ ⟪A y v, v⟫` (`m > 0`) for `y` in a convex set `S` containing the initial sublevel set
`{y | f y ≤ f (x 0)}`. Let `x` be a run of Newton's method with backtracking with `0 < α < 1/2`,
`0 < β < 1`, and `0 < η` with `L η ≤ min 1 (3 (1 - 2 α)) m²` (BV's
`η = min 1 (3 (1 - 2 α)) m² / L`). Then there is `k₀` with `k₀ γ ≤ f (x 0) - p⋆`,
`γ = α β m η² / M²`, `p⋆ = ⨅ y, f y`, from which on all steps are unit steps and
`L / (2 m²) ‖f' (x (k₀ + j))‖ ≤ (1/2)^(2^j)` and
`f (x (k₀ + j)) - p⋆ ≤ 2 m³ / L² (1/2)^(2^(j + 1))` (BV's (9.34) applied recursively, and
(9.35)). -/
theorem IsDampedNewtonRun.exists_quadratic (hrun : IsDampedNewtonRun f f' A α β x p t)
    (hα0 : 0 < α) (hα : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hf : ∀ x, HasGradientAt f (f' x) x) (hA : ∀ x, HasFDerivAt f' (A x) x)
    (hM : ∀ x y, ‖f' x - f' y‖ ≤ M * ‖x - y‖) (hL0 : 0 < L)
    (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) {S : Set H} (hS : Convex ℝ S)
    (hSf : {y | f y ≤ f (x 0)} ⊆ S) (hm0 : 0 < m) (hm : ∀ y ∈ S, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη : L * η ≤ min 1 (3 * (1 - 2 * α)) * m ^ 2) :
    ∃ k₀ : ℕ, k₀ * (α * β * m * η ^ 2 / M ^ 2) ≤ f (x 0) - ⨅ y, f y ∧
      ∀ j, t (k₀ + j) = 1 ∧ L / (2 * m ^ 2) * ‖f' (x (k₀ + j))‖ ≤ (1 / 2) ^ (2 ^ j) ∧
        f (x (k₀ + j)) - ⨅ y, f y ≤ 2 * m ^ 3 / L ^ 2 * (1 / 2) ^ (2 ^ (j + 1)) := by
  set γ := α * β * m * η ^ 2 / M ^ 2
  have hSc : StrongConvexOn S m f := strongConvexOn_of_hessian hS (fun y _ ↦ hf y)
    (fun y _ ↦ hA y) hm
  -- one step at a point of the sublevel set
  have hstep : ∀ k, f (x k) ≤ f (x 0) → ArmijoCondition f f' α (x k) (p k) (t k) ∧
      0 < t k ∧ f (x (k + 1)) ≤ f (x k) - α * β * m / M ^ 2 * ‖f' (x k)‖ ^ 2 := by
    intro k hk
    rw [hrun.succ_eq k, hrun.step_eq k]
    exact dampedNewton_le_sub hf (hA _) hM hm0 (hm _ (hSf hk)) (hrun.apply_eq k) hα0 hα.le
      hβ0 hβ1
  -- the iterates stay in the sublevel set
  have hsub : ∀ k, f (x k) ≤ f (x 0) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h := (hstep k ih).2.2
      have : 0 ≤ α * β * m / M ^ 2 * ‖f' (x k)‖ ^ 2 := by positivity
      linarith
  have hlow : ∀ k y, f (x k) - ‖f' (x k)‖ ^ 2 / (2 * m) ≤ f y := fun k ↦
    sub_sq_div_le_of_strongConvexOn_sublevel hf hSc hSf hm0 (hsub k)
  have hbdd : BddBelow (range f) := ⟨f (x 0) - ‖f' (x 0)‖ ^ 2 / (2 * m), by
    rintro _ ⟨y, rfl⟩
    exact hlow 0 y⟩
  have hinf : ∀ k, f (x k) - ‖f' (x k)‖ ^ 2 / (2 * m) ≤ ⨅ y, f y := fun k ↦
    le_ciInf (hlow k)
  have hinfle : ∀ k, (⨅ y, f y) ≤ f (x k) := fun k ↦ ciInf_le hbdd _
  -- the damped phase
  have hdamped : ∀ k, (∀ i < k, η ≤ ‖f' (x i)‖) → f (x k) ≤ f (x 0) - k * γ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hi
      have h1 := ih fun i hi' ↦ hi i (by omega)
      have h2 := (hstep k (hsub k)).2.2
      have h3 : γ ≤ α * β * m / M ^ 2 * ‖f' (x k)‖ ^ 2 := by
        have hk := hi k (by omega)
        have : η ^ 2 ≤ ‖f' (x k)‖ ^ 2 := by gcongr
        calc γ = α * β * m / M ^ 2 * η ^ 2 := by simp only [γ]; ring
          _ ≤ α * β * m / M ^ 2 * ‖f' (x k)‖ ^ 2 := by gcongr
      push_cast
      linarith
  -- the gradient eventually drops below `η`
  have hex : ∃ k, ‖f' (x k)‖ < η := by
    by_contra hne
    push Not at hne
    have hg0 : f' (x 0) ≠ 0 := fun h ↦ by
      have := hne 0
      rw [h, norm_zero] at this
      linarith
    have : Nontrivial H := ⟨⟨f' (x 0), 0, hg0⟩⟩
    have hmM := le_of_mul_norm_sq_le_inner_of_lipschitz (hA (x 0)) hM
      (hm _ (hSf (Set.mem_ofPred.2 le_rfl)))
    have hγ : 0 < γ := by
      have : 0 < M := hm0.trans_le hmM
      positivity
    obtain ⟨k, hk⟩ := exists_nat_gt ((f (x 0) - ⨅ y, f y) / γ)
    have h1 := hdamped k fun i _ ↦ hne i
    have h2 := hinfle k
    rw [div_lt_iff₀ hγ] at hk
    linarith
  classical
  set k₀ := Nat.find hex
  have hk₀ : ‖f' (x k₀)‖ < η := Nat.find_spec hex
  have hbefore : ∀ i < k₀, η ≤ ‖f' (x i)‖ := fun i hi ↦ not_lt.1 (Nat.find_min hex hi)
  refine ⟨k₀, ?_, ?_⟩
  · have h1 := hdamped k₀ hbefore
    have h2 := hinfle k₀
    linarith
  -- the quadratically convergent phase
  have hmin1 : L * η ≤ m ^ 2 := hη.trans (by
    simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (3 * (1 - 2 * α))) (sq_nonneg m))
  have hmin2 : L * η ≤ 3 * (1 - 2 * α) * m ^ 2 :=
    hη.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg m))
  have hunit : ∀ k, ‖f' (x k)‖ < η → t k = 1 ∧ x (k + 1) = x k + p k := by
    intro k hk
    have ht : t k = 1 := by
      rw [hrun.step_eq]
      exact (dampedNewton_step_eq_one hf hA (fun z _ ↦ hL z _) hm0 (hm _ (hSf (hsub _)))
        (hrun.apply_eq _)
        hα (le_trans (by gcongr) hmin2)).2
    exact ⟨ht, by rw [hrun.succ_eq, ht, one_smul]⟩
  have hc : 0 < L / (2 * m ^ 2) := by positivity
  have hquad : ∀ j, ‖f' (x (k₀ + j))‖ < η ∧
      L / (2 * m ^ 2) * ‖f' (x (k₀ + j))‖ ≤ (1 / 2) ^ (2 ^ j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨hk₀, ?_⟩
      simp only [add_zero, pow_zero, pow_one]
      calc L / (2 * m ^ 2) * ‖f' (x k₀)‖ ≤ L / (2 * m ^ 2) * η := by gcongr
        _ = L * η / (2 * m ^ 2) := by ring
        _ ≤ m ^ 2 / (2 * m ^ 2) := by gcongr
        _ = 1 / 2 := by field_simp
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hg := dampedNewton_norm_le (x := x (k₀ + j)) (fun z _ ↦ hA z) (fun z _ ↦ hL z _) hm0
        (hm _ (hSf (hsub _))) (hrun.apply_eq _)
      rw [← (hunit _ ih1).2] at hg
      set u := ‖f' (x (k₀ + j))‖
      have hu : 0 ≤ u := norm_nonneg _
      have hLu : L / (2 * m ^ 2) * u ≤ 1 / 2 := by
        calc L / (2 * m ^ 2) * u ≤ L / (2 * m ^ 2) * η := by gcongr
          _ = L * η / (2 * m ^ 2) := by ring
          _ ≤ m ^ 2 / (2 * m ^ 2) := by gcongr
          _ = 1 / 2 := by field_simp
      refine ⟨?_, ?_⟩
      · calc ‖f' (x (k₀ + (j + 1)))‖ ≤ L / (2 * m ^ 2) * u ^ 2 := hg
          _ = (L / (2 * m ^ 2) * u) * u := by ring
          _ ≤ 1 / 2 * u := by gcongr
          _ < η := by linarith
      · calc L / (2 * m ^ 2) * ‖f' (x (k₀ + (j + 1)))‖
            ≤ L / (2 * m ^ 2) * (L / (2 * m ^ 2) * u ^ 2) := by gcongr; exact hg
          _ = (L / (2 * m ^ 2) * u) ^ 2 := by ring
          _ ≤ ((1 / 2) ^ (2 ^ j)) ^ 2 := by gcongr
          _ = (1 / 2) ^ (2 ^ (j + 1)) := by rw [← pow_mul, ← pow_succ]
  intro j
  obtain ⟨h1, h2⟩ := hquad j
  refine ⟨(hunit _ h1).1, h2, ?_⟩
  have h3 := hinf (k₀ + j)
  set u := ‖f' (x (k₀ + j))‖
  have h4 : u ≤ 2 * m ^ 2 / L * (1 / 2) ^ (2 ^ j) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have h5 : u ^ 2 / (2 * m) ≤ 2 * m ^ 3 / L ^ 2 * (1 / 2) ^ (2 ^ (j + 1)) := by
    calc u ^ 2 / (2 * m) ≤ (2 * m ^ 2 / L * (1 / 2) ^ (2 ^ j)) ^ 2 / (2 * m) := by
          gcongr
      _ = 2 * m ^ 3 / L ^ 2 * (1 / 2) ^ (2 ^ (j + 1)) := by
          rw [show ((1 : ℝ) / 2) ^ (2 ^ (j + 1)) = ((1 / 2) ^ (2 ^ j)) ^ 2 by
            rw [← pow_mul, ← pow_succ]]
          field_simp
  linarith

/-- **The iteration bound of damped Newton** [BV, (9.36)][BV]: under the hypotheses of
`ConvexAnalysis.IsDampedNewtonRun.exists_quadratic`, `f (x k) - p⋆ ≤ ε` for every
`k ≥ (f (x 0) - p⋆) / γ + log₂ (max 1 (log₂ (ε₀ / ε)))`, with `γ = α β m η² / M²`,
`ε₀ = 2 m³ / L²` and `p⋆ = ⨅ y, f y`. The second term is BV's `log₂ log₂ (ε₀ / ε)` where
`log₂ (ε₀ / ε) ≥ 1`, and `0` for `ε ≥ ε₀ / 2`, where BV's term is negative or undefined. -/
theorem IsDampedNewtonRun.sub_iInf_le (hrun : IsDampedNewtonRun f f' A α β x p t)
    (hα0 : 0 < α) (hα : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hf : ∀ x, HasGradientAt f (f' x) x) (hA : ∀ x, HasFDerivAt f' (A x) x)
    (hM : ∀ x y, ‖f' x - f' y‖ ≤ M * ‖x - y‖) (hL0 : 0 < L)
    (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) {S : Set H} (hS : Convex ℝ S)
    (hSf : {y | f y ≤ f (x 0)} ⊆ S) (hm0 : 0 < m) (hm : ∀ y ∈ S, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη : L * η ≤ min 1 (3 * (1 - 2 * α)) * m ^ 2) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : (f (x 0) - ⨅ y, f y) / (α * β * m * η ^ 2 / M ^ 2) +
      logb 2 (max 1 (logb 2 (2 * m ^ 3 / L ^ 2 / ε))) ≤ k) :
    f (x k) - ⨅ y, f y ≤ ε := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have hle : (⨅ y, f y) ≤ f (x k) := ciInf_le ⟨f (x k), by
      rintro _ ⟨y, rfl⟩
      rw [Subsingleton.elim y (x k)]⟩ _
    have hge : f (x k) ≤ ⨅ y, f y := le_ciInf fun y ↦ by rw [Subsingleton.elim y (x k)]
    linarith
  have hMpos : 0 < M :=
    hm0.trans_le (le_of_mul_norm_sq_le_inner_of_lipschitz (hA (x 0)) hM
      (hm _ (hSf (Set.mem_ofPred.2 le_rfl))))
  set γ := α * β * m * η ^ 2 / M ^ 2
  have hγ : 0 < γ := by positivity
  obtain ⟨k₀, hk₀, hq⟩ := hrun.exists_quadratic hα0 hα hβ0 hβ1 hf hA hM hL0 hL hS hSf hm0 hm
    hη0 hη
  set ε₀ := 2 * m ^ 3 / L ^ 2
  have hε₀ : 0 < ε₀ := by positivity
  set s := logb 2 (max 1 (logb 2 (ε₀ / ε)))
  have hs0 : 0 ≤ s := logb_nonneg (by norm_num) (le_max_left _ _)
  have hk₀' : (k₀ : ℝ) ≤ (f (x 0) - ⨅ y, f y) / γ := by rwa [le_div_iff₀ hγ]
  have hkk : (k₀ : ℝ) + s ≤ k := by linarith
  have hkk' : k₀ ≤ k := by exact_mod_cast (le_add_of_nonneg_right hs0).trans hkk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  have hj : s ≤ j := by push_cast at hkk; linarith
  have h := (hq j).2.2
  refine h.trans ?_
  set N : ℕ := 2 ^ (j + 1)
  have hpow : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  -- `ℓ = log₂ (ε₀ / ε)`, and `2 ^ (j + 1) ≥ max 1 ℓ`
  set ℓ := logb 2 (ε₀ / ε)
  have hℓ : 0 < max 1 ℓ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hNℓ : ℓ ≤ N := by
    have h1 : max 1 ℓ ≤ (2 : ℝ) ^ (j : ℝ) := by
      calc max 1 ℓ = (2 : ℝ) ^ logb 2 (max 1 ℓ) := (rpow_logb (by norm_num) (by norm_num) hℓ).symm
        _ ≤ (2 : ℝ) ^ (j : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hj
    have h2 : (2 : ℝ) ^ (j : ℝ) ≤ N := by
      simp only [N, rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
    linarith [le_max_right 1 ℓ]
  have h2N : ε₀ / ε ≤ (2 : ℝ) ^ N := by
    calc ε₀ / ε = (2 : ℝ) ^ ℓ := (rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (N : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hNℓ
      _ = (2 : ℝ) ^ N := rpow_natCast _ _
  rw [div_le_iff₀ hε] at h2N
  rw [one_div, inv_pow]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

end DampedNewton

end ConvexAnalysis
