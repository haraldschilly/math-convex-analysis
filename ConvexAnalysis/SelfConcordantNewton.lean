/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Kantorovich
public import ConvexAnalysis.SelfConcordant
public import ConvexAnalysis.WeakConvergence

/-!
# Minimization of self-concordant functions by Newton's method

For a self-concordant function `f` with the constant `M` (`SelfConcordant.lean`) the **Newton
decrement** `λ = ⟪f' x, (A x)⁻¹ f' x⟫^(1/2)` at a single point controls the minimization problem: if
`M λ < 1`, a minimizer exists and `f x - min f ≤ ω⋆ (M λ) / M²`. The **damped Newton method**
decreases `f` by `ω (M λ) / M²` in each step, and once `M λ < 1/2` the decrement converges
quadratically. The number of steps depends on the initial gap `M² (f x₀ - min f)` and the accuracy
only, not on condition numbers.

## Main definitions

* `ConvexAnalysis.IsScaledNewtonRun f' A x p ξ`: a run `x (k + 1) = x k - (1 + ξ k)⁻¹ p k` with
  Newton directions `A (x k) (p k) = f' (x k)`, [Nesterov, (5.2.1)][Nesterov].

## Main statements

Existence and uniqueness of the minimizer:
* `ConvexAnalysis.IsSelfConcordantOn.existsUnique_isMinOn_of_localNorm_lt`,
  `ConvexAnalysis.IsSelfConcordantOn.sub_scOmegaStar_le`: **a small decrement at one point gives a
  minimizer** and the bound (5.1.26), [Nesterov, Theorem 5.1.13][Nesterov].
* `ConvexAnalysis.IsSelfConcordantOn.existsUnique_isMinOn`,
  `ConvexAnalysis.IsSelfConcordantOn.existsUnique_isMinOn_of_no_line`: **a self-concordant function
  that is bounded below attains its minimum at exactly one point**,
  [Nesterov, Theorem 5.1.16][Nesterov].
* `ConvexAnalysis.IsSelfConcordantOn.localNorm_le_of_forall_inner_nonpos`: recession directions,
  [Nesterov, Theorem 5.1.14][Nesterov].

Newton steps:
* `ConvexAnalysis.IsSelfConcordantOn.dampedNewton_apply_le`: **the damped Newton step**,
  [Nesterov, Theorem 5.1.15][Nesterov].
* `ConvexAnalysis.IsSelfConcordantOn.add_scOmega_dual_le`,
  `ConvexAnalysis.IsSelfConcordantOn.le_add_scOmegaStar_dual`: [Nesterov, Theorem 5.1.12][Nesterov].
* `ConvexAnalysis.IsSelfConcordantOn.scOmega_decrement_le`,
  `ConvexAnalysis.IsSelfConcordantOn.decrement_div_le_localNorm`,
  `ConvexAnalysis.IsSelfConcordantOn.localNorm_le_decrement_div`,
  `ConvexAnalysis.IsSelfConcordantOn.scOmega_dist_le`,
  `ConvexAnalysis.IsSelfConcordantOn.sub_le_scOmegaStar_dist`: the gap `f x - f x⋆`, the decrement
  and the distances to the minimizer bound each other, [Nesterov, Theorem 5.2.1][Nesterov].
* `ConvexAnalysis.IsSelfConcordantOn.newton_decrement_le`,
  `ConvexAnalysis.IsSelfConcordantOn.dampedNewton_decrement_le`,
  `ConvexAnalysis.IsSelfConcordantOn.intermediateNewton_decrement_le`: **quadratic convergence** of
  the three variants, [Nesterov, Theorem 5.2.2][Nesterov], from the common
  `ConvexAnalysis.IsSelfConcordantOn.decrement_step_le`.
* `ConvexAnalysis.IsSelfConcordantOn.intermediateNewton_apply_le`: the intermediate method decreases
  the values, [Nesterov, Lemma 5.2.1][Nesterov].

Complexity:
* `ConvexAnalysis.IsSelfConcordantOn.newton_two_stages`,
  `ConvexAnalysis.IsSelfConcordantOn.newton_complexity`: at most `M² (f x₀ - f⋆) / ω β` damped steps
  ([Nesterov, (5.2.10)][Nesterov] for `β = 1/2`), then
  `f (x (k₀ + j)) - inf f ≤ (2 β)^(2^(j + 1)) / (4 M²)`.
* `ConvexAnalysis.IsSelfConcordantOn.newton_two_stages_half`,
  `ConvexAnalysis.IsSelfConcordantOn.newton_complexity_half`: the same for the threshold `1/2` of
  [Nesterov, (5.2.9)][Nesterov], with the rate `(25/28)^(2^(j + 1)) / (4 M²)` after one more step.
* `ConvexAnalysis.IsSelfConcordantOn.exists_isScaledNewtonRun`: runs exist.

## Implementation notes

No inverse of the Hessian appears in the statements: a Newton direction is a `p` with
`A x p = f' x`, and `λ = ‖p‖_x`. More generally the dual norm `‖g‖*_x` is `‖p‖_x` for `A x p = g`;
the value does not depend on the choice of `p`.

Nesterov works in finite dimension and assumes from Theorem 5.1.12 on that the domain contains no
line, so that the Hessians are positive definite. Here `H` is a Hilbert space and the Hessian is
assumed coercive at **one** point of the domain where this is needed (existence and uniqueness of
the minimizer, existence of Newton directions); by
`ConvexAnalysis.IsSelfConcordantOn.exists_coercive` it is then coercive at every point. Some such
hypothesis is needed for uniqueness: `(x, y) ↦ x - log x` on `(0, ∞) × ℝ` is self-concordant and
bounded below, and all points `(1, y)` are minimizers. In infinite dimension positive definite
Hessians and a domain without lines are not enough for existence either: on `ℓ²`, the function
`-log (1 - ∑ xₙ² / n²) - ∑ xₙ / n²` on the set where the logarithm is defined is self-concordant and
bounded below, but a zero of its gradient would be a constant sequence `≠ 0`. Existence in Hilbert
spaces uses weak
compactness of the bounded closed convex sublevel sets.

The proofs of [Nesterov, Theorems 5.2.1 and 5.2.2][Nesterov] pass to matrices and use the averaged
Hessian `∫₀¹ ∇²f (x + τ h) dτ`. Here its role is taken by
`ConvexAnalysis.IsSelfConcordantOn.abs_inner_gradient_sub_le`, which has no integral. In
[Nesterov, Theorem 5.1.14][Nesterov] the hypothesis that the line `x + ℝ h` leaves the domain is not
needed.

The book bounds the number of steps of the first stage of the method (5.2.9), which ends at
`M λ < 1/2`. The simple form `M λ⁺ ≤ τ² (1 + 2 τ)`, `τ = M λ`, of the contraction (5.2.8) has the
fixed point `1/2` and gives no rate from there; the sharp form gives `M λ⁺ ≤ 25/56` after one step,
and then quadratic convergence with explicit constants.

Left out: the Fenchel dual of a self-concordant function (the rest of
[Nesterov, Section 5.1.5][Nesterov]), the path-following scheme of Section 5.2.2 for general
self-concordant functions, and Section 5.2.3 (strongly convex functions). `DampedNewton.lean` has
Newton's method with backtracking for strongly convex functions with a Lipschitz Hessian; its bounds
depend on the condition number.

Mathlib has no self-concordant functions (see `SelfConcordant.lean`).

## References

* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Sections 5.1.4, 5.1.5 and 5.2.1.

## Tags

self-concordant function, Newton's method, damped Newton method, Newton decrement, quadratic
convergence, complexity
-/

@[expose] public section

open Set Filter Topology Real
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsSelfConcordantOn

variable {D : Set H} {M : ℝ} {f : H → ℝ} {f' : H → H} {A : H → H →L[ℝ] H}
  {T : H → H →L[ℝ] H →L[ℝ] H} {x y z u v w p q g xs ys : H} {μ ξ : ℝ}

/-! ### Newton steps -/

/-- If `A x p = g`, then `⟪g, p⟫ = ‖p‖_x²`: the squared dual norm of `g`. For `g = f' x` this is the
square of the Newton decrement. -/
theorem inner_eq_sq_localNorm (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (hp : A x p = g) : ⟪g, p⟫_ℝ = localNorm (A x) p ^ 2 := by
  rw [← hp, sq_localNorm (hf.inner_nonneg x hx p)]

/-- If `A x p = g`, then `|⟪g, u⟫| ≤ ‖p‖_x ‖u‖_x`. -/
theorem abs_inner_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hp : A x p = g)
    (u : H) : |⟪g, u⟫_ℝ| ≤ localNorm (A x) p * localNorm (A x) u := by
  rw [← hp]
  exact abs_inner_le_localNorm_mul (hf.isSymmetric hx) (hf.inner_nonneg x hx) p u

/-- A step `-(1 + ξ)⁻¹ p` with `M ‖p‖_x < 1 + ξ` stays in the domain. -/
theorem step_mem (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hξ : 0 ≤ ξ)
    (h : M * localNorm (A x) p < 1 + ξ) : x - (1 + ξ)⁻¹ • p ∈ D := by
  refine hf.mem_of_localNorm_lt hx ?_
  rw [localNorm_step _ _ _ hξ, ← mul_div_assoc, div_lt_one (by positivity)]
  exact h

/-- **The standard Newton step** stays in the domain if `M λ < 1`,
[Nesterov, Theorem 5.2.2][Nesterov]. -/
theorem newton_mem (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (h : M * localNorm (A x) p < 1) : x - p ∈ D := by
  simpa using hf.step_mem hx le_rfl (p := p) (by simpa using h)

/-- **The damped Newton step** always stays in the domain. -/
theorem dampedNewton_mem (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (p : H) :
    x - (1 + M * localNorm (A x) p)⁻¹ • p ∈ D :=
  hf.step_mem hx (mul_nonneg hf.const_nonneg (localNorm_nonneg _ _)) (by linarith)

/-- The factor `ξ = τ² / (1 + τ)` of the intermediate method satisfies `0 ≤ ξ` and `τ < 1 + ξ`. -/
private theorem intermediate_factor {τ ξ : ℝ} (h0 : 0 ≤ τ) (hξ : ξ = τ ^ 2 / (1 + τ)) :
    0 ≤ ξ ∧ τ < 1 + ξ := by
  have h1 : 1 + ξ = (1 + τ + τ ^ 2) / (1 + τ) := by rw [hξ]; field_simp
  refine ⟨by rw [hξ]; positivity, ?_⟩
  rw [h1, lt_div_iff₀ (by positivity)]
  nlinarith

/-- **The intermediate Newton step** always stays in the domain. -/
theorem intermediateNewton_mem (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (hξ : ξ = (M * localNorm (A x) p) ^ 2 / (1 + M * localNorm (A x) p)) :
    x - (1 + ξ)⁻¹ • p ∈ D := by
  have := intermediate_factor (mul_nonneg hf.const_nonneg (localNorm_nonneg _ _)) hξ
  exact hf.step_mem hx this.1 this.2

/-- The value after a step `-(1 + ξ)⁻¹ p` in a direction with `A x p = g`, for the function `f`
minus the linear function with gradient `f' x - g`: it is at most
`f x - ‖p‖_x² / (1 + ξ) + ω⋆ (M ‖p‖_x / (1 + ξ)) / M²`. -/
theorem step_apply_le (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M) (hx : x ∈ D)
    (hξ : 0 ≤ ξ) (hp : A x p = g) (h : M * localNorm (A x) p < 1 + ξ) :
    f (x - (1 + ξ)⁻¹ • p) - ⟪f' x - g, x - (1 + ξ)⁻¹ • p - x⟫_ℝ ≤
      f x - localNorm (A x) p ^ 2 / (1 + ξ) +
        scOmegaStar (M * localNorm (A x) p / (1 + ξ)) / M ^ 2 := by
  have h1 := hf.le_add_scOmegaStar hM hx (y := x - (1 + ξ)⁻¹ • p) (by
    rw [localNorm_step _ _ _ hξ, ← mul_div_assoc, div_lt_one (by positivity)]; exact h)
  rw [localNorm_step _ _ _ hξ, ← mul_div_assoc] at h1
  have h2 : ⟪g, x - (1 + ξ)⁻¹ • p - x⟫_ℝ = -(localNorm (A x) p ^ 2 / (1 + ξ)) := by
    rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, hf.inner_eq_sq_localNorm hx hp,
      inv_mul_eq_div]
  rw [inner_sub_left, h2]
  linarith

/-- The damped step (`ξ = M ‖p‖_x`) decreases the value by at least `ω (M ‖p‖_x) / M²`. -/
private theorem damped_eq (hM : 0 < M) {l : ℝ} (hl : 0 ≤ l) :
    -(l ^ 2 / (1 + M * l)) + scOmegaStar (M * l / (1 + M * l)) / M ^ 2 =
      -(scOmega (M * l) / M ^ 2) := by
  have : 0 ≤ M * l := by positivity
  rw [scOmegaStar_div_one_add this]
  field_simp
  ring

/-- **The damped Newton step** [Nesterov, Theorem 5.1.15][Nesterov], (5.1.29): with the Newton
direction `A x p = f' x` and the decrement `λ = ‖p‖_x`,
`f (x - p / (1 + M λ)) ≤ f x - ω (M λ) / M²`. -/
theorem dampedNewton_apply_le (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M) (hx : x ∈ D)
    (hp : A x p = f' x) :
    f (x - (1 + M * localNorm (A x) p)⁻¹ • p) ≤ f x - scOmega (M * localNorm (A x) p) / M ^ 2 := by
  have h0 := localNorm_nonneg (A x) p
  have h := hf.step_apply_le hM hx (mul_nonneg hM.le h0) hp (by linarith)
  rw [sub_self, inner_zero_left, sub_zero] at h
  linarith [damped_eq hM h0]

/-! ### Dual bounds for the values -/

/-- [Nesterov, Theorem 5.1.12][Nesterov], (5.1.21): if `A y p = f' y - f' x`, then
`f x + ⟪f' x, y - x⟫ + ω (M ‖f' y - f' x‖*_y) / M² ≤ f y`, with the dual norm written as
`‖p‖_y`. -/
theorem add_scOmega_dual_le (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M) (hx : x ∈ D)
    (hy : y ∈ D) (hp : A y p = f' y - f' x) :
    f x + ⟪f' x, y - x⟫_ℝ + scOmega (M * localNorm (A y) p) / M ^ 2 ≤ f y := by
  have h0 := localNorm_nonneg (A y) p
  have hξ := mul_nonneg hM.le h0
  have hlt : M * localNorm (A y) p < 1 + M * localNorm (A y) p := by linarith
  have h := hf.step_apply_le hM hy hξ hp hlt
  have h2 := hf.apply_add_inner_le hx (hf.step_mem hy hξ hlt)
  rw [sub_sub_cancel, inner_sub_right] at h
  rw [inner_sub_right] at h2 ⊢
  linarith [damped_eq hM h0]

/-- [Nesterov, Theorem 5.1.12][Nesterov], (5.1.22): if `A y p = f' y - f' x` and `M ‖p‖_y < 1`,
then `f y ≤ f x + ⟪f' x, y - x⟫ + ω⋆ (M ‖f' y - f' x‖*_y) / M²`. -/
theorem le_add_scOmegaStar_dual (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M) (hx : x ∈ D)
    (hy : y ∈ D) (hp : A y p = f' y - f' x) (h1 : M * localNorm (A y) p < 1) :
    f y ≤ f x + ⟪f' x, y - x⟫_ℝ + scOmegaStar (M * localNorm (A y) p) / M ^ 2 := by
  have h2 := hf.add_scOmega_le hM hy hx
  have h3 := (abs_le.1 (hf.abs_inner_le hy hp (x - y))).1
  have hr := localNorm_nonneg (A y) (x - y)
  set r := localNorm (A y) (x - y)
  set l := localNorm (A y) p
  have h4 := mul_le_scOmega_add_scOmegaStar (mul_nonneg hM.le hr) h1
  have h5 : l * r ≤ scOmega (M * r) / M ^ 2 + scOmegaStar (M * l) / M ^ 2 := by
    rw [← add_div, le_div_iff₀ (by positivity)]
    linarith
  have h6 : ⟪f' y - f' x, x - y⟫_ℝ = ⟪f' y, x - y⟫_ℝ + ⟪f' x, y - x⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub y x, inner_neg_right, inner_neg_right]
    ring
  linarith

/-- [Nesterov, Theorem 5.1.13][Nesterov], (5.1.26), without reference to a minimizer: if
`A x p = f' x` and `M ‖p‖_x < 1`, then `f x - ω⋆ (M ‖p‖_x) / M²` is a lower bound of `f`. -/
theorem sub_scOmegaStar_le (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M) (hx : x ∈ D)
    (hp : A x p = f' x) (h1 : M * localNorm (A x) p < 1) (hy : y ∈ D) :
    f x - scOmegaStar (M * localNorm (A x) p) / M ^ 2 ≤ f y := by
  have h2 := hf.add_scOmega_le hM hx hy
  have h3 := (abs_le.1 (hf.abs_inner_le hx hp (y - x))).1
  have hr := localNorm_nonneg (A x) (y - x)
  set r := localNorm (A x) (y - x)
  set l := localNorm (A x) p
  have h4 := mul_le_scOmega_add_scOmegaStar (mul_nonneg hM.le hr) h1
  have h5 : l * r ≤ scOmega (M * r) / M ^ 2 + scOmegaStar (M * l) / M ^ 2 := by
    rw [← add_div, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-! ### Existence and uniqueness of the minimizer -/

/-- The sublevel sets of a self-concordant function are closed. -/
theorem isClosed_sublevel (hf : IsSelfConcordantOn D M f f' A T) (c : ℝ) :
    IsClosed {y ∈ D | f y ≤ c} := by
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  have hne : (𝓝[{y ∈ D | f y ≤ c}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have hev : ∀ᶠ y in 𝓝[{y ∈ D | f y ≤ c}] z, f y ≤ c :=
    eventually_mem_nhdsWithin.mono fun y hy ↦ hy.2
  by_cases hzD : z ∈ D
  · exact ⟨hzD, le_of_tendsto
      ((hf.hasGradientAt z hzD).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev⟩
  · have h1 : z ∈ frontier D := by
      rw [hf.isOpen.frontier_eq]
      exact ⟨closure_mono (sep_subset _ _) hz, hzD⟩
    obtain ⟨y, h2, h3⟩ := ((((hf.tendsto_atTop z h1).mono_left
      (nhdsWithin_mono z (sep_subset D _))).eventually_gt_atTop c).and hev).exists
    exact absurd h3 (not_le.2 h2)

/-- **The sublevel set of `x` is bounded in the local norm at `x`** if `M ‖p‖_x < 1` for the Newton
direction `p`; the first step in the proof of [Nesterov, Theorem 5.1.13][Nesterov]. -/
theorem exists_localNorm_le_of_le (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M) (hx : x ∈ D)
    (hp : A x p = f' x) (h1 : M * localNorm (A x) p < 1) :
    ∃ R, ∀ y ∈ D, f y ≤ f x → localNorm (A x) (y - x) ≤ R := by
  set l := localNorm (A x) p with hl
  set τ := (1 + M * l) / 2 with hτ
  have hτ1 : τ < 1 := by linarith
  have h0 : 0 < M * (τ - M * l) := mul_pos hM (by linarith)
  refine ⟨scOmegaStar τ / (M * (τ - M * l)), fun y hy hle ↦ ?_⟩
  have h2 := hf.add_scOmega_le hM hx hy
  have h3 := (abs_le.1 (hf.abs_inner_le hx hp (y - x))).1
  have hr := localNorm_nonneg (A x) (y - x)
  set r := localNorm (A x) (y - x)
  have h4 := mul_le_scOmega_add_scOmegaStar (mul_nonneg hM.le hr) hτ1
  have h5 : scOmega (M * r) / M ^ 2 ≤ l * r := by linarith
  rw [div_le_iff₀ (by positivity)] at h5
  rw [le_div_iff₀ h0]
  linarith

/-- **Existence of a minimizer** [Nesterov, Theorem 5.1.13][Nesterov]: if `A x p = f' x` and
`M ‖p‖_x < 1` at one point `x ∈ D` where the Hessian is coercive, then `f` has a minimizer on `D`.
In a Hilbert space the bounded sublevel set is weakly compact; in finite dimension coercivity
means positive definiteness. -/
theorem exists_isMinOn (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hμ : 0 < μ)
    (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) (hp : A x p = f' x)
    (h1 : M * localNorm (A x) p < 1) : ∃ z ∈ D, IsMinOn f D z := by
  -- a positive constant
  obtain ⟨M', hMM', hM', h1'⟩ : ∃ M', M ≤ M' ∧ 0 < M' ∧ M' * localNorm (A x) p < 1 := by
    rcases hf.const_nonneg.eq_or_lt with h | h
    · have h0 := localNorm_nonneg (A x) p
      refine ⟨(localNorm (A x) p + 1)⁻¹, by rw [← h]; positivity, by positivity, ?_⟩
      rw [inv_mul_lt_iff₀ (by positivity)]
      linarith
    · exact ⟨M, le_rfl, h, h1⟩
  replace hf := hf.mono hMM'
  obtain ⟨R, hR⟩ := hf.exists_localNorm_le_of_le hM' hx hp h1'
  have hbdd : BddBelow (f '' D) := ⟨_, by
    rintro _ ⟨y, hy, rfl⟩
    exact hf.sub_scOmegaStar_le hM' hx hp h1' hy⟩
  set m := sInf (f '' D) with hm
  have hmle : ∀ y ∈ D, m ≤ f y := fun y hy ↦ csInf_le hbdd (mem_image_of_mem f hy)
  -- a minimizing sequence in the sublevel set of `x`
  have hex : ∀ n : ℕ, ∃ y ∈ D, f y ≤ f x ∧ f y < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem f hx⟩
      (show sInf (f '' D) < m + 1 / ((n : ℝ) + 1) by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    rcases le_total (f y) (f x) with h | h
    · exact ⟨y, hy, h, hlt⟩
    · exact ⟨x, hx, le_rfl, h.trans_lt hlt⟩
  choose y hyD hyx hylt using hex
  have hyb : Bornology.IsBounded (range y) := by
    refine (Metric.isBounded_closedBall (x := x) (r := √(R ^ 2 / μ))).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hμ, mul_comm]
    refine (hA _).trans ?_
    rw [← sq_localNorm (hf.inner_nonneg x hx _)]
    have := hR _ (hyD n) (hyx n)
    have := localNorm_nonneg (A x) (y n - x)
    gcongr
  obtain ⟨z, φ, hφ, hz⟩ := tendsto_toWeakSpace_subseq_of_isBounded hyb
  have hmem : ∀ c, m < c → z ∈ {y ∈ D | f y ≤ c} := fun c hc ↦ by
    refine Convex.mem_of_tendsto_toWeakSpace (hf.convexOn.convex_le c) (hf.isClosed_sublevel c)
      hz ?_
    have h2 : Tendsto (fun n : ℕ ↦ m + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (m + 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add m
    rw [add_zero] at h2
    filter_upwards [h2.eventually_lt_const hc] with n hn
    exact ⟨hyD _, ((hylt _).trans hn).le⟩
  refine ⟨z, (hmem (m + 1) (by linarith)).1, fun w hw ↦ ?_⟩
  exact (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ (hmem c hc).2).trans (hmle w hw)

/-- The gradient vanishes at a minimizer. -/
theorem gradient_eq_zero (hf : IsSelfConcordantOn D M f f' A T) (hxs : xs ∈ D)
    (hmin : IsMinOn f D xs) : f' xs = 0 := by
  have h := (hmin.isLocalMin (hf.isOpen.mem_nhds hxs)).hasFDerivAt_eq_zero
    (hf.hasGradientAt xs hxs).hasFDerivAt
  simpa using h

/-- A zero of the gradient is a minimizer. -/
theorem isMinOn_of_gradient_eq_zero (hf : IsSelfConcordantOn D M f f' A T) (hxs : xs ∈ D)
    (h0 : f' xs = 0) : IsMinOn f D xs := fun y hy ↦ by
  simpa [h0] using hf.apply_add_inner_le hxs hy

/-- **Uniqueness of the minimizer** if the Hessian is positive definite at a minimizer. -/
theorem eq_of_isMinOn (hf : IsSelfConcordantOn D M f f' A T) (hxs : xs ∈ D) (hys : ys ∈ D)
    (hmin : IsMinOn f D xs) (hmin' : IsMinOn f D ys) (hpos : ∀ u, u ≠ 0 → 0 < ⟪A xs u, u⟫_ℝ) :
    ys = xs := by
  by_contra hne
  have h1 := hf.sq_div_one_add_le_inner hxs hys
  rw [hf.gradient_eq_zero hxs hmin, hf.gradient_eq_zero hys hmin', sub_zero, inner_zero_left] at h1
  have h2 : 0 < localNorm (A xs) (ys - xs) := sqrt_pos.2 (hpos _ (sub_ne_zero.2 hne))
  have h3 := mul_nonneg hf.const_nonneg h2.le
  exact absurd h1 (not_le.2 (by positivity))

/-- **A self-concordant function that is bounded below attains its minimum at exactly one point**
[Nesterov, Theorem 5.1.16][Nesterov], if its Hessian is coercive at one point of the domain (then it
is coercive everywhere, `ConvexAnalysis.IsSelfConcordantOn.exists_coercive`). -/
theorem existsUnique_isMinOn (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hμ : 0 < μ)
    (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) (hb : BddBelow (f '' D)) :
    ∃! z, z ∈ D ∧ IsMinOn f D z := by
  -- a point with a small decrement, by one damped step from an almost optimal point
  obtain ⟨y, hy, hlt⟩ : ∃ y ∈ D, ∃ p, A y p = f' y ∧ M * localNorm (A y) p < 1 := by
    rcases hf.const_nonneg.eq_or_lt with hM | hM
    · obtain ⟨p, hp⟩ := hf.exists_apply_eq hx hx hμ hA (f' x)
      exact ⟨x, hx, p, hp, by simp [← hM]⟩
    have hω : 0 < scOmega 1 / M ^ 2 := div_pos (scOmega_pos one_pos) (by positivity)
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem f hx⟩
      (show sInf (f '' D) < sInf (f '' D) + scOmega 1 / M ^ 2 by linarith)
    obtain ⟨p, hp⟩ := hf.exists_apply_eq hx hy hμ hA (f' y)
    refine ⟨y, hy, p, hp, ?_⟩
    by_contra! h
    have h0 := mul_nonneg hM.le (localNorm_nonneg (A y) p)
    have h2 := hf.dampedNewton_apply_le hM hy hp
    have h3 := csInf_le hb (mem_image_of_mem f (hf.step_mem hy h0
      (show M * localNorm (A y) p < 1 + M * localNorm (A y) p by linarith)))
    have h4 : scOmega 1 / M ^ 2 ≤ scOmega (M * localNorm (A y) p) / M ^ 2 := by
      gcongr
      exact strictMonoOn_scOmega.monotoneOn (mem_Ici.2 zero_le_one) h0 h
    linarith
  obtain ⟨p, hp, h1⟩ := hlt
  obtain ⟨m, hm, hmA⟩ := hf.exists_coercive hx hy hμ hA
  obtain ⟨z, hz, hmin⟩ := hf.exists_isMinOn hy hm hmA hp h1
  refine ⟨z, ⟨hz, hmin⟩, fun w hw ↦ hf.eq_of_isMinOn hz hw.1 hmin hw.2 fun u hu ↦ ?_⟩
  obtain ⟨m', hm', hmA'⟩ := hf.exists_coercive hx hz hμ hA
  have := norm_pos_iff.2 hu
  exact lt_of_lt_of_le (by positivity) (hmA' u)

/-- [Nesterov, Theorem 5.1.13][Nesterov], existence and uniqueness: if `A x p = f' x` and
`M ‖p‖_x < 1` at one point `x ∈ D` where the Hessian is coercive, then `f` has exactly one minimizer
on `D`. -/
theorem existsUnique_isMinOn_of_localNorm_lt (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (hμ : 0 < μ) (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) (hp : A x p = f' x)
    (h1 : M * localNorm (A x) p < 1) : ∃! z, z ∈ D ∧ IsMinOn f D z := by
  obtain ⟨z, -, hm⟩ := hf.exists_isMinOn hx hμ hA hp h1
  exact hf.existsUnique_isMinOn hx hμ hA ⟨f z, by rintro _ ⟨y, hy, rfl⟩; exact hm hy⟩

/-- [Nesterov, Theorem 5.1.16][Nesterov] with Nesterov's hypotheses: in finite dimension, a
self-concordant function that is bounded below on a nonempty domain without lines attains its
minimum at exactly one point. -/
theorem existsUnique_isMinOn_of_no_line [ProperSpace H]
    (hf : IsSelfConcordantOn D M f f' A T) (hD : D.Nonempty)
    (hline : ∀ x ∈ D, ∀ u : H, u ≠ 0 → ∃ t : ℝ, x + t • u ∉ D) (hb : BddBelow (f '' D)) :
    ∃! z, z ∈ D ∧ IsMinOn f D z := by
  obtain ⟨x, hx⟩ := hD
  obtain ⟨μ, hμ, hA⟩ := exists_mul_norm_sq_le_of_inner_pos fun u hu ↦
    hf.inner_pos_of_forall_exists_notMem hx (hline x hx u hu)
  exact hf.existsUnique_isMinOn hx hμ hA hb

/-- On a bounded nonempty domain in finite dimension a self-concordant function attains its minimum
at exactly one point. For a self-concordant barrier this point is the analytic center,
[Nesterov, Section 5.3.4][Nesterov]. -/
theorem existsUnique_isMinOn_of_isBounded [ProperSpace H]
    (hf : IsSelfConcordantOn D M f f' A T) (hD : D.Nonempty) (hb : Bornology.IsBounded D) :
    ∃! z, z ∈ D ∧ IsMinOn f D z := by
  obtain ⟨x, hx⟩ := hD
  obtain ⟨μ, hμ, hA⟩ := exists_mul_norm_sq_le_of_inner_pos fun u hu ↦
    hf.inner_pos_of_isBounded hb hx hu
  obtain ⟨C, hC⟩ := hb.subset_closedBall x
  refine hf.existsUnique_isMinOn hx hμ hA ⟨f x - ‖f' x‖ * C, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 := hf.apply_add_inner_le hx hy
  have h2 := (abs_le.1 (abs_real_inner_le_norm (f' x) (y - x))).1
  have h3 : ‖y - x‖ ≤ C := by simpa [dist_eq_norm] using hC hy
  have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (f' x))
  linarith

/-- **Recession directions** [Nesterov, Theorem 5.1.14][Nesterov], (5.1.27): if `⟪f' y, h⟫ ≤ 0` for
all `y ∈ D`, then `‖h‖_x ≤ M (-⟪f' x, h⟫)`. Nesterov also assumes that the line `x + ℝ h` leaves the
domain; this is not needed. -/
theorem localNorm_le_of_forall_inner_nonpos (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    {h : H} (hh : ∀ y ∈ D, ⟪f' y, h⟫_ℝ ≤ 0) : localNorm (A x) h ≤ M * -⟪f' x, h⟫_ℝ := by
  have hM := hf.const_nonneg
  -- the values decrease along the ray, so the ray stays in the domain
  have hray : ∀ t : ℝ, 0 ≤ t → x + t • h ∈ D := fun t ht ↦ by
    refine hf.add_mem_of_forall_le (C := f x) hx fun s hs hz ↦ ?_
    have h1 := hf.apply_add_inner_le hz hx
    rw [sub_add_cancel_left, inner_neg_right, inner_smul_right, inner_smul_right] at h1
    nlinarith [mul_nonneg hs.1.le (mul_nonneg ht (neg_nonneg.2 (hh _ hz)))]
  set r := localNorm (A x) h with hr
  have hr0 : 0 ≤ r := localNorm_nonneg _ _
  have hg : 0 ≤ -⟪f' x, h⟫_ℝ := neg_nonneg.2 (hh x hx)
  have key : ∀ t : ℝ, 0 < t → t * r ^ 2 ≤ -⟪f' x, h⟫_ℝ * (1 + M * (t * r)) := fun t ht ↦ by
    have h1 := hf.sq_div_one_add_le_inner hx (hray t ht.le)
    rw [add_sub_cancel_left, inner_smul_right, localNorm_smul, abs_of_pos ht, ← hr,
      div_le_iff₀ (by positivity), inner_sub_left] at h1
    refine le_of_mul_le_mul_left ?_ ht
    have h2 : 0 ≤ t * (-⟪f' (x + t • h), h⟫_ℝ) * (1 + M * (t * r)) :=
      mul_nonneg (mul_nonneg ht.le (neg_nonneg.2 (hh _ (hray t ht.le)))) (by positivity)
    linarith
  set g := -⟪f' x, h⟫_ℝ
  by_contra! hlt
  have hrpos : 0 < r := lt_of_le_of_lt (by positivity) hlt
  have hc : 0 < r * (r - M * g) := mul_pos hrpos (by linarith)
  have h3 := key ((g + 1) / (r * (r - M * g))) (by positivity)
  have h4 : (g + 1) / (r * (r - M * g)) * (r * (r - M * g)) = g + 1 := div_mul_cancel₀ _ hc.ne'
  linarith

/-! ### Four measures of the distance to the minimizer -/

/-- [Nesterov, Theorem 5.2.1][Nesterov], the first inequality of (5.2.3):
`ω (M λ) / M² ≤ f x - f x⋆`; the second is `ConvexAnalysis.IsSelfConcordantOn.sub_scOmegaStar_le`.
-/
theorem scOmega_decrement_le (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M) (hx : x ∈ D)
    (hxs : xs ∈ D) (hmin : IsMinOn f D xs) (hp : A x p = f' x) :
    scOmega (M * localNorm (A x) p) / M ^ 2 ≤ f x - f xs := by
  have h0 := hf.gradient_eq_zero hxs hmin
  have := hf.add_scOmega_dual_le hM hxs hx (by rw [hp, h0, sub_zero])
  rw [h0, inner_zero_left] at this
  linarith

/-- [Nesterov, Theorem 5.2.1][Nesterov], the first inequality of (5.2.4):
`λ / (1 + M λ) ≤ ‖x - x⋆‖_x`. -/
theorem decrement_div_le_localNorm (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (hxs : xs ∈ D) (hmin : IsMinOn f D xs) (hp : A x p = f' x) :
    localNorm (A x) p / (1 + M * localNorm (A x) p) ≤ localNorm (A x) (xs - x) := by
  have hM := hf.const_nonneg
  have hl := localNorm_nonneg (A x) p
  have hr := localNorm_nonneg (A x) (xs - x)
  have hg := hf.gradient_eq_zero hxs hmin
  have hsq := hf.inner_eq_sq_localNorm hx hp
  rw [div_le_iff₀ (by positivity)]
  rcases lt_or_ge (M * localNorm (A x) (xs - x)) 1 with h1 | h1
  · have h2 := hf.abs_inner_gradient_sub_le hx h1 (s := 0)
      (c := 1 / (1 - M * localNorm (A x) (xs - x))) (by simp) (by
        have := mul_nonneg hM hr
        have h3 : 0 ≤ 1 / (1 - M * localNorm (A x) (xs - x)) :=
          one_div_nonneg.2 (by linarith)
        nlinarith [sq_nonneg (M * localNorm (A x) (xs - x))]) p
    rw [hg, zero_smul, sub_zero, zero_sub, inner_neg_left, abs_neg, hsq,
      abs_of_nonneg (sq_nonneg _)] at h2
    have h0 : 0 < 1 - M * localNorm (A x) (xs - x) := by linarith
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ h0] at h2
    rcases hl.eq_or_lt with h3 | h3
    · rw [← h3]; simpa using hr
    have h4 : localNorm (A x) p * (1 - M * localNorm (A x) (xs - x)) ≤
        localNorm (A x) (xs - x) := by
      refine le_of_mul_le_mul_left ?_ h3
      linarith
    linarith
  · nlinarith

/-- [Nesterov, Theorem 5.2.1][Nesterov], the second inequality of (5.2.4):
`‖x - x⋆‖_x ≤ λ / (1 - M λ)` if `M λ < 1`. -/
theorem localNorm_le_decrement_div (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (hxs : xs ∈ D) (hmin : IsMinOn f D xs) (hp : A x p = f' x) (h1 : M * localNorm (A x) p < 1) :
    localNorm (A x) (xs - x) ≤ localNorm (A x) p / (1 - M * localNorm (A x) p) := by
  have hM := hf.const_nonneg
  have hl := localNorm_nonneg (A x) p
  have hr := localNorm_nonneg (A x) (xs - x)
  have h2 := hf.sq_div_one_add_le_inner hx hxs
  rw [hf.gradient_eq_zero hxs hmin, zero_sub, inner_neg_left] at h2
  have h3 := (abs_le.1 (hf.abs_inner_le hx hp (xs - x))).1
  set r := localNorm (A x) (xs - x)
  have h4 : 0 < 1 + M * r := by positivity
  rw [div_le_iff₀ h4] at h2
  rw [le_div_iff₀ (by linarith)]
  rcases hr.eq_or_lt with h5 | h5
  · rw [← h5]; simpa using hl
  have h6 : r ^ 2 ≤ localNorm (A x) p * r * (1 + M * r) :=
    h2.trans (mul_le_mul_of_nonneg_right (by linarith) h4.le)
  have h7 : r ≤ localNorm (A x) p * (1 + M * r) := by
    refine le_of_mul_le_mul_left ?_ h5
    linarith
  linarith

/-- **The dual norms at a point and at the minimizer** `xF`, from the proof of
[Nesterov, Theorem 5.3.11][Nesterov]: if `M ‖f' x‖*_x ≤ β < 1/2`, then
`‖c‖*_x ≤ (1 - β) / (1 - 2 β) ‖c‖*_{xF}`. -/
theorem dual_localNorm_le_of_decrement_le (hf : IsSelfConcordantOn D M f f' A T)
    {c xF r q qF : H} {β : ℝ} (hx : x ∈ D) (hxF : xF ∈ D)
    (hmin : IsMinOn f D xF) (hr : A x r = f' x) (hβ : M * localNorm (A x) r ≤ β) (hβ1 : β < 1 / 2)
    (hq : A x q = c) (hqF : A xF qF = c) :
    localNorm (A x) q ≤ (1 - β) / (1 - 2 * β) * localNorm (A xF) qF := by
  have hM := hf.const_nonneg
  have h0 := mul_nonneg hM (localNorm_nonneg (A x) r)
  have h1 := mul_le_mul_of_nonneg_left
    (hf.localNorm_le_decrement_div hx hxF hmin hr (by linarith)) hM
  have hb : 0 < 1 - β := by linarith
  have h2 : M * localNorm (A x) (xF - x) ≤ β / (1 - β) := h1.trans (by
    rw [← mul_div_assoc]
    have := h0.trans hβ
    gcongr)
  have h3 : β / (1 - β) < 1 := by rw [div_lt_one hb]; linarith
  have h4 := hf.mul_dual_localNorm_le hx (y := xF) (by linarith) (hq.trans hqF.symm)
  have h5 : (1 - 2 * β) / (1 - β) * localNorm (A x) q ≤ localNorm (A xF) qF := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (localNorm_nonneg _ _)) h4
    have : (1 - 2 * β) / (1 - β) = 1 - β / (1 - β) := by field_simp; ring
    linarith
  have h6 : 0 < 1 - 2 * β := by linarith
  have h7 := mul_le_mul_of_nonneg_left h5 (div_nonneg hb.le h6.le)
  rwa [← mul_assoc, div_mul_div_cancel₀ h6.ne', div_self hb.ne', one_mul] at h7

/-- [Nesterov, Theorem 5.2.1][Nesterov], the first inequality of (5.2.5):
`ω (M ‖x - x⋆‖_{x⋆}) / M² ≤ f x - f x⋆`. -/
theorem scOmega_dist_le (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M) (hx : x ∈ D)
    (hxs : xs ∈ D) (hmin : IsMinOn f D xs) :
    scOmega (M * localNorm (A xs) (x - xs)) / M ^ 2 ≤ f x - f xs := by
  have := hf.add_scOmega_le hM hxs hx
  rw [hf.gradient_eq_zero hxs hmin, inner_zero_left] at this
  linarith

/-- [Nesterov, Theorem 5.2.1][Nesterov], the second inequality of (5.2.5):
`f x - f x⋆ ≤ ω⋆ (M ‖x - x⋆‖_{x⋆}) / M²` if `M ‖x - x⋆‖_{x⋆} < 1`. -/
theorem sub_le_scOmegaStar_dist (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M)
    (hxs : xs ∈ D) (hmin : IsMinOn f D xs) (h1 : M * localNorm (A xs) (x - xs) < 1) :
    f x - f xs ≤ scOmegaStar (M * localNorm (A xs) (x - xs)) / M ^ 2 := by
  have := hf.le_add_scOmegaStar hM hxs h1
  rw [hf.gradient_eq_zero hxs hmin, inner_zero_left] at this
  linarith

/-! ### Local convergence of the variants of Newton's method -/

/-- **The decrement after a Newton step**, the common part of the proof of
[Nesterov, Theorem 5.2.2][Nesterov]: for `x⁺ = x - p / (1 + ξ)` with step length
`r = λ / (1 + ξ)` in the local norm, `M r < 1`, the decrement at `x⁺` satisfies
`λ⁺ ≤ c r / (1 - M r)` for every `c ≥ 1 / (1 - M r) - (1 + ξ)`,
`c ≥ 1 + ξ - (1 - M r + M² r² / 3)`. Here `A x⁺ q = f' x⁺`. -/
theorem decrement_step_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hξ : 0 ≤ ξ)
    (hp : A x p = f' x) {r c : ℝ} (hr : localNorm (A x) p = r * (1 + ξ)) (hr1 : M * r < 1)
    (hc1 : 1 / (1 - M * r) - (1 + ξ) ≤ c)
    (hc2 : 1 + ξ - (1 - M * r + (M * r) ^ 2 / 3) ≤ c)
    (hq : A (x - (1 + ξ)⁻¹ • p) q = f' (x - (1 + ξ)⁻¹ • p)) :
    localNorm (A (x - (1 + ξ)⁻¹ • p)) q ≤ c * r / (1 - M * r) := by
  have hξ0 : 0 < 1 + ξ := by linarith
  have hstep : localNorm (A x) (x - (1 + ξ)⁻¹ • p - x) = r := by
    rw [localNorm_step _ _ _ hξ, hr, mul_div_cancel_right₀ _ hξ0.ne']
  have hr0 : 0 ≤ r := hstep ▸ localNorm_nonneg _ _
  have hMr := mul_nonneg hf.const_nonneg hr0
  have h0 : 0 < 1 - M * r := by linarith
  have hc0 : 0 ≤ c := by
    have : 1 ≤ 1 / (1 - M * r) := by rw [le_div_iff₀ h0]; linarith
    nlinarith
  have hlt : M * localNorm (A x) (x - (1 + ξ)⁻¹ • p - x) < 1 := by rwa [hstep]
  have hy := hf.mem_of_localNorm_lt hx hlt
  have h1 := hf.abs_inner_gradient_sub_le hx hlt (s := 1 + ξ) (c := c) (by rwa [hstep])
    (by rwa [hstep]) q
  have h2 : (1 + ξ) • A x (x - (1 + ξ)⁻¹ • p - x) = -f' x := by
    rw [sub_sub_cancel_left, map_neg, map_smul, hp, smul_neg, smul_smul, mul_inv_cancel₀ hξ0.ne',
      one_smul]
  have h3 : localNorm (A x) q * (1 - M * r) ≤
      localNorm (A (x - (1 + ξ)⁻¹ • p)) q := by
    have := (hf.hessian_comparison hx hlt q).2
    rw [hstep, ← sq_localNorm (hf.inner_nonneg x hx q), ← sq_localNorm (hf.inner_nonneg _ hy q),
      ← mul_pow] at this
    exact (abs_le_of_sq_le_sq' this (localNorm_nonneg _ _)).2
  rw [h2, sub_neg_eq_add, sub_add_cancel, hstep, hf.inner_eq_sq_localNorm hy hq,
    abs_of_nonneg (sq_nonneg _)] at h1
  set y := x - (1 + ξ)⁻¹ • p
  have hl := localNorm_nonneg (A y) q
  rw [le_div_iff₀ h0]
  rcases hl.eq_or_lt with h4 | h4
  · rw [← h4, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ h4
  calc _ = localNorm (A y) q ^ 2 * (1 - M * r) := by ring
    _ ≤ c * r * localNorm (A x) q * (1 - M * r) := mul_le_mul_of_nonneg_right h1 h0.le
    _ = c * r * (localNorm (A x) q * (1 - M * r)) := by ring
    _ ≤ c * r * localNorm (A y) q := by gcongr
    _ = _ := by ring

/-- **The standard Newton method** (variant A, `ξ = 0`) [Nesterov, Theorem 5.2.2][Nesterov],
(5.2.6): if `M λ < 1`, then `x - p ∈ D` (`ConvexAnalysis.IsSelfConcordantOn.newton_mem`) and
`λ⁺ ≤ M λ² / (1 - M λ)²`. -/
theorem newton_decrement_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (hp : A x p = f' x) (h1 : M * localNorm (A x) p < 1) (hq : A (x - p) q = f' (x - p)) :
    localNorm (A (x - p)) q ≤ M * localNorm (A x) p ^ 2 / (1 - M * localNorm (A x) p) ^ 2 := by
  have hl := localNorm_nonneg (A x) p
  have hMl := mul_nonneg hf.const_nonneg hl
  set l := localNorm (A x) p with hldef
  have h0 : 0 < 1 - M * l := by linarith
  have h := hf.decrement_step_le (ξ := 0) (r := l) (c := M * l / (1 - M * l)) (q := q) hx le_rfl hp
    (by simp [hldef]) h1 (le_of_eq (by field_simp; ring)) (by
      have : M * l ≤ M * l / (1 - M * l) := by
        rw [le_div_iff₀ h0]; nlinarith
      nlinarith [sq_nonneg (M * l)]) (by simpa using hq)
  simp only [add_zero, inv_one, one_smul] at h
  refine h.trans_eq ?_
  field_simp

/-- **The damped Newton method** (variant B, `ξ = M λ`) [Nesterov, Theorem 5.2.2][Nesterov],
(5.2.7): `λ⁺ ≤ M λ² (1 + 1 / (1 + M λ))`. -/
theorem dampedNewton_decrement_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (hp : A x p = f' x)
    (hq : A (x - (1 + M * localNorm (A x) p)⁻¹ • p) q =
      f' (x - (1 + M * localNorm (A x) p)⁻¹ • p)) :
    localNorm (A (x - (1 + M * localNorm (A x) p)⁻¹ • p)) q ≤
      M * localNorm (A x) p ^ 2 * (1 + 1 / (1 + M * localNorm (A x) p)) := by
  have hl := localNorm_nonneg (A x) p
  have hMl := mul_nonneg hf.const_nonneg hl
  set l := localNorm (A x) p with hldef
  have h0 : 0 < 1 + M * l := by linarith
  have e : 1 - M * (l / (1 + M * l)) = 1 / (1 + M * l) := by field_simp; ring
  have h := hf.decrement_step_le (ξ := M * l) (r := l / (1 + M * l))
    (c := M * l + M * l / (1 + M * l)) hx hMl hp (div_mul_cancel₀ _ h0.ne').symm (by
      rw [← mul_div_assoc, div_lt_one h0]; linarith) (by
      rw [e, one_div_one_div, sub_self]; positivity) (by
      have : M * (l / (1 + M * l)) = M * l / (1 + M * l) := by ring
      rw [this]
      nlinarith [sq_nonneg (M * l / (1 + M * l))]) hq
  refine h.trans_eq ?_
  rw [e]
  field_simp

/-- **The intermediate Newton method** (variant C, `ξ = M² λ² / (1 + M λ)`)
[Nesterov, Theorem 5.2.2][Nesterov], (5.2.8): if `M λ + M² λ² + M³ λ³ ≤ 1`, then
`λ⁺ ≤ M λ² (1 + M λ + M λ / (1 + M λ + M² λ²))`. -/
theorem intermediateNewton_decrement_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (hp : A x p = f' x)
    (h1 : M * localNorm (A x) p + (M * localNorm (A x) p) ^ 2 + (M * localNorm (A x) p) ^ 3 ≤ 1)
    (hξ : ξ = (M * localNorm (A x) p) ^ 2 / (1 + M * localNorm (A x) p))
    (hq : A (x - (1 + ξ)⁻¹ • p) q = f' (x - (1 + ξ)⁻¹ • p)) :
    localNorm (A (x - (1 + ξ)⁻¹ • p)) q ≤
      M * localNorm (A x) p ^ 2 * (1 + M * localNorm (A x) p +
        M * localNorm (A x) p / (1 + M * localNorm (A x) p + (M * localNorm (A x) p) ^ 2)) := by
  have hl := localNorm_nonneg (A x) p
  have hMl := mul_nonneg hf.const_nonneg hl
  set l := localNorm (A x) p with hldef
  have h0 : 0 < 1 + M * l := by linarith
  have h2 : 0 < 1 + M * l + (M * l) ^ 2 := by positivity
  have hξ0 : 0 ≤ ξ := by rw [hξ]; positivity
  have e0 : 1 + ξ = (1 + M * l + (M * l) ^ 2) / (1 + M * l) := by rw [hξ]; field_simp
  set r := l * (1 + M * l) / (1 + M * l + (M * l) ^ 2) with hr
  have eM : M * r = M * l * (1 + M * l) / (1 + M * l + (M * l) ^ 2) := by rw [hr]; ring
  have e : 1 - M * r = 1 / (1 + M * l + (M * l) ^ 2) := by rw [eM]; field_simp; ring
  have h := hf.decrement_step_le (r := r) (c := ξ + M * r) hx hξ0 hp
    (by
      rw [e0, hr, div_mul_div_comm, eq_div_iff (mul_pos h2 h0).ne']; ring) (by
      have : 0 < 1 - M * r := by rw [e]; positivity
      linarith) (by
      rw [e, one_div_one_div, e0, eM, hξ, ← sub_nonneg]
      have h4 : (M * l) ^ 2 / (1 + M * l) + M * l * (1 + M * l) / (1 + M * l + (M * l) ^ 2) -
          (1 + M * l + (M * l) ^ 2 - (1 + M * l + (M * l) ^ 2) / (1 + M * l)) =
          (M * l) ^ 2 * (1 - (M * l + (M * l) ^ 2 + (M * l) ^ 3)) /
            ((1 + M * l) * (1 + M * l + (M * l) ^ 2)) := by
        field_simp
        ring
      rw [h4]
      have : 0 ≤ 1 - (M * l + (M * l) ^ 2 + (M * l) ^ 3) := by linarith
      positivity) (by nlinarith [sq_nonneg (M * r)]) hq
  refine h.trans_eq ?_
  rw [e, eM, hξ, hr]
  field_simp
  ring

/-- The simple form of [Nesterov, (5.2.8)][Nesterov]: `λ⁺ ≤ M λ² (1 + 2 M λ)`. -/
theorem intermediateNewton_decrement_le' (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D)
    (hp : A x p = f' x)
    (h1 : M * localNorm (A x) p + (M * localNorm (A x) p) ^ 2 + (M * localNorm (A x) p) ^ 3 ≤ 1)
    (hξ : ξ = (M * localNorm (A x) p) ^ 2 / (1 + M * localNorm (A x) p))
    (hq : A (x - (1 + ξ)⁻¹ • p) q = f' (x - (1 + ξ)⁻¹ • p)) :
    localNorm (A (x - (1 + ξ)⁻¹ • p)) q ≤
      M * localNorm (A x) p ^ 2 * (1 + 2 * (M * localNorm (A x) p)) := by
  have hM := hf.const_nonneg
  have hMl := mul_nonneg hM (localNorm_nonneg (A x) p)
  refine (hf.intermediateNewton_decrement_le hx hp h1 hξ hq).trans ?_
  have : M * localNorm (A x) p / (1 + M * localNorm (A x) p + (M * localNorm (A x) p) ^ 2) ≤
      M * localNorm (A x) p := div_le_self hMl (by nlinarith)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The intermediate Newton method decreases the values** [Nesterov, Lemma 5.2.1][Nesterov],
(5.2.2): for `ξ = M² λ² / (1 + M λ)`,
`f x⁺ ≤ f x - λ² / (2 (1 + M λ + M² λ²)) - M λ³ / (2 (1 + M λ) (3 + 2 M λ))`. -/
theorem intermediateNewton_apply_le (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M)
    (hx : x ∈ D) (hp : A x p = f' x)
    (hξ : ξ = (M * localNorm (A x) p) ^ 2 / (1 + M * localNorm (A x) p)) :
    f (x - (1 + ξ)⁻¹ • p) ≤ f x -
      (localNorm (A x) p ^ 2 / (2 * (1 + M * localNorm (A x) p + (M * localNorm (A x) p) ^ 2)) +
        M * localNorm (A x) p ^ 3 /
          (2 * (1 + M * localNorm (A x) p) * (3 + 2 * (M * localNorm (A x) p)))) := by
  have hl := localNorm_nonneg (A x) p
  set l := localNorm (A x) p with hldef
  set τ := M * l with hτ
  have hτ0 : 0 ≤ τ := mul_nonneg hM.le hl
  obtain ⟨hξ0, hlt⟩ := intermediate_factor hτ0 hξ
  have e0 : 1 + ξ = (1 + τ + τ ^ 2) / (1 + τ) := by rw [hξ]; field_simp
  have h := hf.step_apply_le hM hx hξ0 hp hlt
  rw [sub_self, inner_zero_left, sub_zero, ← hldef, ← hτ] at h
  have h1 := sq_div_le_scOmega hτ0
  have h2 := sq_div_le_scOmega' hξ0
  have h3 : scOmegaStar (τ / (1 + ξ)) =
      -(τ / (1 + ξ)) + (τ - scOmega τ) + (ξ - scOmega ξ) := by
    have h4 : 1 - τ / (1 + ξ) = ((1 + τ) * (1 + ξ))⁻¹ := by
      rw [e0]; field_simp; ring
    rw [scOmegaStar, scOmega, scOmega, h4, log_inv, log_mul (by positivity) (by positivity)]
    ring
  have h5 : -(τ ^ 2 / (1 + ξ)) + (-(τ / (1 + ξ)) + (τ - τ ^ 2 / (2 * (1 + 2 / 3 * τ))) +
      (ξ - ξ ^ 2 / (2 * (1 + ξ)))) =
      -(τ ^ 2 / (2 * (1 + τ + τ ^ 2)) + τ ^ 3 / (2 * (1 + τ) * (3 + 2 * τ))) := by
    rw [e0, hξ]
    field_simp
    ring
  have h6 : -(τ ^ 2 / (1 + ξ)) + scOmegaStar (τ / (1 + ξ)) ≤
      -(τ ^ 2 / (2 * (1 + τ + τ ^ 2)) + τ ^ 3 / (2 * (1 + τ) * (3 + 2 * τ))) := by
    rw [← h5, h3]
    linarith
  have h7 := div_le_div_of_nonneg_right h6 (sq_nonneg M)
  have h8 : (-(τ ^ 2 / (1 + ξ)) + scOmegaStar (τ / (1 + ξ))) / M ^ 2 =
      -(l ^ 2 / (1 + ξ)) + scOmegaStar (τ / (1 + ξ)) / M ^ 2 := by
    rw [hτ]; field_simp
  have h9 : -(τ ^ 2 / (2 * (1 + τ + τ ^ 2)) + τ ^ 3 / (2 * (1 + τ) * (3 + 2 * τ))) / M ^ 2 =
      -(l ^ 2 / (2 * (1 + τ + τ ^ 2)) + M * l ^ 3 / (2 * (1 + τ) * (3 + 2 * τ))) := by
    have a1 : τ ^ 2 = M ^ 2 * l ^ 2 := by rw [hτ]; ring
    have a2 : τ ^ 3 = M ^ 2 * (M * l ^ 3) := by rw [hτ]; ring
    rw [show τ ^ 2 / (2 * (1 + τ + τ ^ 2)) = M ^ 2 * (l ^ 2 / (2 * (1 + τ + τ ^ 2))) by
      rw [← mul_div_assoc, ← a1], a2, mul_div_assoc, ← mul_add, ← mul_neg,
      mul_div_cancel_left₀ _ (by positivity)]
  rw [h8, h9] at h7
  linarith

end IsSelfConcordantOn

/-! ### Runs and complexity -/

/-- A **run of Newton's method with step factors** `1 / (1 + ξ k)`, [Nesterov, (5.2.1)][Nesterov]:
`A (x k) (p k) = f' (x k)` and `x (k + 1) = x k - (1 + ξ k)⁻¹ p k`. The standard method has
`ξ k = 0`, the damped method (5.1.28) `ξ k = M λ k`, the intermediate method
`ξ k = (M λ k)² / (1 + M λ k)`, where `λ k = ‖p k‖_{x k}` is the Newton decrement. -/
structure IsScaledNewtonRun (f' : H → H) (A : H → H →L[ℝ] H) (x p : ℕ → H) (ξ : ℕ → ℝ) : Prop where
  /-- `p k` is the Newton direction. -/
  apply_eq : ∀ k, A (x k) (p k) = f' (x k)
  /-- The step. -/
  step : ∀ k, x (k + 1) = x k - (1 + ξ k)⁻¹ • p k

section Runs

variable {D : Set H} {M : ℝ} {f : H → ℝ} {f' : H → H} {A : H → H →L[ℝ] H}
  {T : H → H →L[ℝ] H →L[ℝ] H} {x p : ℕ → H} {ξ : ℕ → ℝ} {β μ fs : ℝ}

/-- **Existence of runs**: if the Hessian is coercive at the starting point, there is a run for
every rule `ξ k = ρ (λ k)` with `0 ≤ ρ l` and `M l < 1 + ρ l`, and it stays in the domain. -/
theorem IsSelfConcordantOn.exists_isScaledNewtonRun (hf : IsSelfConcordantOn D M f f' A T) {x₀ : H}
    (hx₀ : x₀ ∈ D) (hμ : 0 < μ) (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x₀ v, v⟫_ℝ) {ρ : ℝ → ℝ}
    (hρ : ∀ l, 0 ≤ l → 0 ≤ ρ l ∧ M * l < 1 + ρ l) :
    ∃ x p : ℕ → H, x 0 = x₀ ∧ (∀ k, x k ∈ D) ∧
      IsScaledNewtonRun f' A x p fun k ↦ ρ (localNorm (A (x k)) (p k)) := by
  have hdir : ∀ y, ∃ p, y ∈ D → A y p = f' y := fun y ↦ by
    by_cases hy : y ∈ D
    · obtain ⟨p, hp⟩ := hf.exists_apply_eq hx₀ hy hμ hA (f' y)
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose P hP using hdir
  let x : ℕ → H := fun k ↦ Nat.rec x₀ (fun _ y ↦ y - (1 + ρ (localNorm (A y) (P y)))⁻¹ • P y) k
  have hx : ∀ k, x k ∈ D := fun k ↦ by
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      have := hρ _ (localNorm_nonneg (A (x k)) (P (x k)))
      exact hf.step_mem ih this.1 this.2
  exact ⟨x, fun k ↦ P (x k), rfl, hx, ⟨fun k ↦ hP _ (hx k), fun k ↦ rfl⟩⟩

/-- The iterates of a run stay in the domain if `0 ≤ ξ k` and `M λ k < 1 + ξ k`. -/
theorem IsScaledNewtonRun.mem (hrun : IsScaledNewtonRun f' A x p ξ)
    (hf : IsSelfConcordantOn D M f f' A T) (hx₀ : x 0 ∈ D)
    (hξ : ∀ k, 0 ≤ ξ k ∧ M * localNorm (A (x k)) (p k) < 1 + ξ k) (k : ℕ) : x k ∈ D := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [hrun.step k]
    exact hf.step_mem ih (hξ k).1 (hξ k).2

/-- The iterates of the three variants stay in the domain. -/
private theorem mem_of_variants (hf : IsSelfConcordantOn D M f f' A T)
    (hx₀ : x 0 ∈ D) (hrun : IsScaledNewtonRun f' A x p ξ)
    (hξ : ∀ k, ξ k = M * localNorm (A (x k)) (p k) ∨ M * localNorm (A (x k)) (p k) < β ∧
      (ξ k = (M * localNorm (A (x k)) (p k)) ^ 2 / (1 + M * localNorm (A (x k)) (p k)) ∨
        M * localNorm (A (x k)) (p k) ≤ 1 / 4 ∧ ξ k = 0)) (k : ℕ) :
    x k ∈ D :=
  hrun.mem hf hx₀ (fun k ↦ by
    have h0 := mul_nonneg hf.const_nonneg (localNorm_nonneg (A (x k)) (p k))
    rcases hξ k with h | ⟨-, h | ⟨h1, h⟩⟩
    · exact ⟨h ▸ h0, by rw [h]; linarith⟩
    · exact IsSelfConcordantOn.intermediate_factor h0 h
    · exact ⟨h.ge, by rw [h]; linarith⟩) k

/-- One step of the three variants from a point with `M λ ≤ 1/2`: `2 M λ⁺ ≤ (2 M λ)²` and
`M λ⁺ ≤ 25/56`. The second bound comes from the sharp form of (5.2.8). -/
private theorem decrement_succ_le (hf : IsSelfConcordantOn D M f f' A T)
    (hx₀ : x 0 ∈ D) (hrun : IsScaledNewtonRun f' A x p ξ)
    (hξ : ∀ k, ξ k = M * localNorm (A (x k)) (p k) ∨ M * localNorm (A (x k)) (p k) < 1 / 2 ∧
      (ξ k = (M * localNorm (A (x k)) (p k)) ^ 2 / (1 + M * localNorm (A (x k)) (p k)) ∨
        M * localNorm (A (x k)) (p k) ≤ 1 / 4 ∧ ξ k = 0)) {k : ℕ}
    (hk : M * localNorm (A (x k)) (p k) ≤ 1 / 2) :
    2 * (M * localNorm (A (x (k + 1))) (p (k + 1))) ≤ (2 * (M * localNorm (A (x k)) (p k))) ^ 2 ∧
      M * localNorm (A (x (k + 1))) (p (k + 1)) ≤ 25 / 56 := by
  have hM := hf.const_nonneg
  have hxD := mem_of_variants hf hx₀ hrun hξ k
  have h0 := mul_nonneg hM (localNorm_nonneg (A (x k)) (p k))
  have hq := hrun.apply_eq (k + 1)
  set τ := M * localNorm (A (x k)) (p k) with hτ
  -- the bounds have the form `λ⁺ ≤ M λ² c`
  obtain ⟨c, h1, h2, h3⟩ : ∃ c, localNorm (A (x (k + 1))) (p (k + 1)) ≤
      M * localNorm (A (x k)) (p k) ^ 2 * c ∧ c ≤ 2 ∧ τ ^ 2 * c ≤ 25 / 56 := by
    rcases hξ k with h | ⟨-, h | ⟨h1, h⟩⟩
    · rw [hrun.step k, h] at hq ⊢
      refine ⟨_, hf.dampedNewton_decrement_le hxD (hrun.apply_eq k) hq, ?_, ?_⟩
      · rw [← hτ]
        have : 1 / (1 + τ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      · rw [← hτ, show τ ^ 2 * (1 + 1 / (1 + τ)) = τ ^ 2 * (2 + τ) / (1 + τ) by field_simp; ring,
          div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg h0 (sub_nonneg.2 hk), mul_nonneg (sq_nonneg τ) (sub_nonneg.2 hk)]
    · rw [hrun.step k] at hq ⊢
      have a2 : τ ^ 2 ≤ 1 / 2 * τ := by nlinarith
      have a3 : τ ^ 3 ≤ 1 / 4 * τ := by nlinarith
      refine ⟨_, hf.intermediateNewton_decrement_le hxD (hrun.apply_eq k) ?_ h hq, ?_, ?_⟩
      · change τ + τ ^ 2 + τ ^ 3 ≤ 1
        linarith
      · rw [← hτ]
        have : τ / (1 + τ + τ ^ 2) ≤ τ := div_le_self h0 (by nlinarith)
        linarith
      · rw [← hτ]
        have h4 : τ / (1 + τ + τ ^ 2) ≤ 2 / 7 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_nonneg (sub_nonneg.2 hk) (show 0 ≤ 2 - τ by linarith)]
        calc _ ≤ (1 / 2) ^ 2 * (1 + 1 / 2 + 2 / 7 : ℝ) := by gcongr
          _ = _ := by norm_num
    · rw [hrun.step k, h] at hq ⊢
      simp only [add_zero, inv_one, one_smul] at hq ⊢
      have h5 : 0 < (1 - τ) ^ 2 := pow_pos (by linarith) 2
      have h6 : (3 / 4) ^ 2 ≤ (1 - τ) ^ 2 := by gcongr; linarith
      have h7 : 1 / (1 - τ) ^ 2 ≤ 16 / 9 := by
        rw [div_le_iff₀ h5]
        linarith
      refine ⟨1 / (1 - τ) ^ 2, (hf.newton_decrement_le hxD (hrun.apply_eq k)
        (by linarith) hq).trans_eq (by rw [← hτ, mul_one_div]), by linarith, ?_⟩
      calc _ ≤ (1 / 4) ^ 2 * (16 / 9 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
  have h4 := mul_le_mul_of_nonneg_left h1 hM
  have h5 : M * (M * localNorm (A (x k)) (p k) ^ 2 * c) = τ ^ 2 * c := by rw [hτ]; ring
  rw [h5] at h4
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg τ)], h4.trans h3⟩

/-- Quadratic convergence of the decrement from a point with `2 M λ ≤ ρ ≤ 1`. -/
private theorem decrement_add_le {ρ : ℝ} (hf : IsSelfConcordantOn D M f f' A T)
    (hx₀ : x 0 ∈ D) (hrun : IsScaledNewtonRun f' A x p ξ)
    (hξ : ∀ k, ξ k = M * localNorm (A (x k)) (p k) ∨ M * localNorm (A (x k)) (p k) < 1 / 2 ∧
      (ξ k = (M * localNorm (A (x k)) (p k)) ^ 2 / (1 + M * localNorm (A (x k)) (p k)) ∨
        M * localNorm (A (x k)) (p k) ≤ 1 / 4 ∧ ξ k = 0)) (hρ : ρ ≤ 1) {k : ℕ}
    (hk : 2 * (M * localNorm (A (x k)) (p k)) ≤ ρ) (j : ℕ) :
    2 * (M * localNorm (A (x (k + j))) (p (k + j))) ≤ ρ ^ 2 ^ j := by
  have h0 : ∀ i, 0 ≤ M * localNorm (A (x i)) (p i) := fun i ↦
    mul_nonneg hf.const_nonneg (localNorm_nonneg _ _)
  have hρ0 : 0 ≤ ρ := le_trans (by linarith [h0 k]) hk
  induction j with
  | zero => simpa using hk
  | succ j ih =>
    have h1 := (decrement_succ_le hf hx₀ hrun hξ (k := k + j) (by
      linarith [pow_le_one₀ hρ0 hρ (n := 2 ^ j)])).1
    rw [← add_assoc, pow_succ 2 j, pow_mul]
    have := h0 (k + j)
    exact h1.trans (by gcongr)

/-- **The two stages of Newton's method for self-concordant functions**, [Nesterov, (5.2.9) and
(5.2.10)][Nesterov], with the explicit second stage: let `f ≥ f⋆` on `D`, `0 < β ≤ 1/2`, and take
damped steps as long as `M λ ≥ β`. When `M λ < β`, the steps may be damped, intermediate, or, if
`M λ ≤ 1/4`, standard Newton steps. There is `k₀ ≤ M² (f (x 0) - f⋆) / ω β` such that `M λ ≥ β`
before `k₀` and `2 M λ (x (k₀ + j)) ≤ (2 β)^(2^j)` for all `j`. For Nesterov's threshold `β = 1/2`
the second bound is `1`; `ConvexAnalysis.IsSelfConcordantOn.newton_two_stages_half` has the rate for
this case. -/
theorem IsSelfConcordantOn.newton_two_stages (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M)
    (hx₀ : x 0 ∈ D) (hrun : IsScaledNewtonRun f' A x p ξ) (hβ : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hξ : ∀ k, ξ k = M * localNorm (A (x k)) (p k) ∨ M * localNorm (A (x k)) (p k) < β ∧
      (ξ k = (M * localNorm (A (x k)) (p k)) ^ 2 / (1 + M * localNorm (A (x k)) (p k)) ∨
        M * localNorm (A (x k)) (p k) ≤ 1 / 4 ∧ ξ k = 0))
    (hfs : ∀ y ∈ D, fs ≤ f y) :
    ∃ k₀ : ℕ, k₀ ≤ M ^ 2 * (f (x 0) - fs) / scOmega β ∧
      (∀ k < k₀, β ≤ M * localNorm (A (x k)) (p k)) ∧
      ∀ j, 2 * (M * localNorm (A (x (k₀ + j))) (p (k₀ + j))) ≤ (2 * β) ^ 2 ^ j := by
  have hω := scOmega_pos hβ
  have hxD := mem_of_variants hf hx₀ hrun hξ
  -- the damped steps before the region of quadratic convergence
  have hsum : ∀ n : ℕ, (∀ k < n, β ≤ M * localNorm (A (x k)) (p k)) →
      n * scOmega β ≤ M ^ 2 * (f (x 0) - fs) := by
    intro n hn
    have h1 : n * scOmega β ≤ M ^ 2 * (f (x 0) - f (x n)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := ih fun k hk ↦ hn k (by lia)
        have h2 := hn n (by lia)
        have h3 := (hξ n).resolve_right fun h ↦ absurd h.1 (not_lt.2 h2)
        have h4 := hf.dampedNewton_apply_le hM (hxD n) (hrun.apply_eq n)
        have h5 := strictMonoOn_scOmega.monotoneOn (mem_Ici.2 hβ.le)
          (mem_Ici.2 (hβ.le.trans h2)) h2
        have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg M)
        rw [mul_sub, mul_div_cancel₀ _ (by positivity)] at h6
        rw [hrun.step n, h3]
        push_cast
        linarith
    refine h1.trans ?_
    gcongr
    exact hfs _ (hxD n)
  have hex : ∃ k, M * localNorm (A (x k)) (p k) < β := by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt (M ^ 2 * (f (x 0) - fs) / scOmega β)
    rw [div_lt_iff₀ hω] at hn
    linarith [hsum n fun k _ ↦ h k]
  classical
  refine ⟨Nat.find hex, ?_, fun k hk ↦ not_lt.1 (Nat.find_min hex hk), ?_⟩
  · rw [le_div_iff₀ hω]
    exact hsum _ fun k hk ↦ not_lt.1 (Nat.find_min hex hk)
  · exact decrement_add_le hf hx₀ hrun (fun k ↦ (hξ k).imp_right fun h ↦
      ⟨h.1.trans_le hβ1, h.2⟩) (by linarith) (by linarith [Nat.find_spec hex])

/-- **The two stages with Nesterov's threshold** `1/2`, [Nesterov, (5.2.9)][Nesterov]: damped steps
as long as `M λ ≥ 1/2`, then intermediate steps (or damped ones, or standard Newton steps if
`M λ ≤ 1/4`). There is `k₀ ≤ M² (f (x 0) - f⋆) / ω (1/2)`, the bound (5.2.10), with
`2 M λ (x (k₀ + 1 + j)) ≤ (25/28)^(2^j)` for all `j`: the sharp form of (5.2.8) brings `M λ` from
`1/2` to `25/56` in one step. -/
theorem IsSelfConcordantOn.newton_two_stages_half (hf : IsSelfConcordantOn D M f f' A T)
    (hM : 0 < M) (hx₀ : x 0 ∈ D) (hrun : IsScaledNewtonRun f' A x p ξ)
    (hξ : ∀ k, ξ k = M * localNorm (A (x k)) (p k) ∨ M * localNorm (A (x k)) (p k) < 1 / 2 ∧
      (ξ k = (M * localNorm (A (x k)) (p k)) ^ 2 / (1 + M * localNorm (A (x k)) (p k)) ∨
        M * localNorm (A (x k)) (p k) ≤ 1 / 4 ∧ ξ k = 0))
    (hfs : ∀ y ∈ D, fs ≤ f y) :
    ∃ k₀ : ℕ, k₀ ≤ M ^ 2 * (f (x 0) - fs) / scOmega (1 / 2) ∧
      ∀ j, 2 * (M * localNorm (A (x (k₀ + 1 + j))) (p (k₀ + 1 + j))) ≤ (25 / 28) ^ 2 ^ j := by
  obtain ⟨k₀, h1, -, h2⟩ := hf.newton_two_stages hM hx₀ hrun one_half_pos le_rfl hξ hfs
  have h3 := h2 0
  norm_num at h3
  exact ⟨k₀, h1, decrement_add_le hf hx₀ hrun hξ (by norm_num) (by
    linarith [(decrement_succ_le hf hx₀ hrun hξ (k := k₀) (by linarith)).2])⟩

/-- The gap of the values from the decrement: if `2 M λ ≤ ρ ≤ 1`, then
`f x - f y ≤ ρ² / (4 M²)` for all `y ∈ D`, by (5.1.26). -/
theorem IsSelfConcordantOn.sub_le_sq_div_of_decrement_le (hf : IsSelfConcordantOn D M f f' A T)
    (hM : 0 < M) {x p y : H} (hx : x ∈ D) (hp : A x p = f' x) {ρ : ℝ}
    (h : 2 * (M * localNorm (A x) p) ≤ ρ) (hρ : ρ ≤ 1) (hy : y ∈ D) :
    f x - f y ≤ ρ ^ 2 / (4 * M ^ 2) := by
  have h0 : 0 ≤ M * localNorm (A x) p := mul_nonneg hM.le (localNorm_nonneg _ _)
  have h5 := hf.sub_scOmegaStar_le hM hx hp (by linarith) hy
  set τ := M * localNorm (A x) p
  have h6 : scOmegaStar τ ≤ τ ^ 2 := by
    refine (scOmegaStar_le_sq_div h0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg τ]
  have h7 : (2 * τ) ^ 2 ≤ ρ ^ 2 := by gcongr
  calc f x - f y ≤ scOmegaStar τ / M ^ 2 := by linarith
    _ ≤ (ρ ^ 2 / 4) / M ^ 2 := by gcongr; linarith
    _ = _ := by rw [div_div]

/-- **Complexity of Newton's method for self-concordant functions**: under the hypotheses of
`ConvexAnalysis.IsSelfConcordantOn.newton_two_stages`, there is `k₀ ≤ M² (f (x 0) - f⋆) / ω β` with
`f (x (k₀ + j)) - f y ≤ (2 β)^(2^(j + 1)) / (4 M²)` for all `j` and all `y ∈ D`. The bound depends
on the initial gap, on `M` and on the parameter `β` of the method, not on conditioning or dimension.
-/
theorem IsSelfConcordantOn.newton_complexity (hf : IsSelfConcordantOn D M f f' A T) (hM : 0 < M)
    (hx₀ : x 0 ∈ D) (hrun : IsScaledNewtonRun f' A x p ξ) (hβ : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hξ : ∀ k, ξ k = M * localNorm (A (x k)) (p k) ∨ M * localNorm (A (x k)) (p k) < β ∧
      (ξ k = (M * localNorm (A (x k)) (p k)) ^ 2 / (1 + M * localNorm (A (x k)) (p k)) ∨
        M * localNorm (A (x k)) (p k) ≤ 1 / 4 ∧ ξ k = 0))
    (hfs : ∀ y ∈ D, fs ≤ f y) :
    ∃ k₀ : ℕ, k₀ ≤ M ^ 2 * (f (x 0) - fs) / scOmega β ∧
      ∀ j, x (k₀ + j) ∈ D ∧
        ∀ y ∈ D, f (x (k₀ + j)) - f y ≤ (2 * β) ^ 2 ^ (j + 1) / (4 * M ^ 2) := by
  obtain ⟨k₀, h1, -, h2⟩ := hf.newton_two_stages hM hx₀ hrun hβ hβ1 hξ hfs
  have hxD := mem_of_variants hf hx₀ hrun hξ
  refine ⟨k₀, h1, fun j ↦ ⟨hxD _, fun y hy ↦ ?_⟩⟩
  rw [pow_succ 2 j, pow_mul]
  exact hf.sub_le_sq_div_of_decrement_le hM (hxD _) (hrun.apply_eq _) (h2 j)
    (pow_le_one₀ (by positivity) (by linarith)) hy

/-- **Complexity with Nesterov's threshold** `1/2`, [Nesterov, (5.2.9)][Nesterov]: under the
hypotheses of `ConvexAnalysis.IsSelfConcordantOn.newton_two_stages_half`, there is
`k₀ ≤ M² (f (x 0) - f⋆) / ω (1/2)` with
`f (x (k₀ + 1 + j)) - f y ≤ (25/28)^(2^(j + 1)) / (4 M²)` for all `j` and all `y ∈ D`. -/
theorem IsSelfConcordantOn.newton_complexity_half (hf : IsSelfConcordantOn D M f f' A T)
    (hM : 0 < M) (hx₀ : x 0 ∈ D) (hrun : IsScaledNewtonRun f' A x p ξ)
    (hξ : ∀ k, ξ k = M * localNorm (A (x k)) (p k) ∨ M * localNorm (A (x k)) (p k) < 1 / 2 ∧
      (ξ k = (M * localNorm (A (x k)) (p k)) ^ 2 / (1 + M * localNorm (A (x k)) (p k)) ∨
        M * localNorm (A (x k)) (p k) ≤ 1 / 4 ∧ ξ k = 0))
    (hfs : ∀ y ∈ D, fs ≤ f y) :
    ∃ k₀ : ℕ, k₀ ≤ M ^ 2 * (f (x 0) - fs) / scOmega (1 / 2) ∧
      ∀ j, x (k₀ + 1 + j) ∈ D ∧
        ∀ y ∈ D, f (x (k₀ + 1 + j)) - f y ≤ (25 / 28) ^ 2 ^ (j + 1) / (4 * M ^ 2) := by
  obtain ⟨k₀, h1, h2⟩ := hf.newton_two_stages_half hM hx₀ hrun hξ hfs
  have hxD := mem_of_variants hf hx₀ hrun hξ
  refine ⟨k₀, h1, fun j ↦ ⟨hxD _, fun y hy ↦ ?_⟩⟩
  rw [pow_succ 2 j, pow_mul]
  exact hf.sub_le_sq_div_of_decrement_le hM (hxD _) (hrun.apply_eq _) (h2 j)
    (pow_le_one₀ (by norm_num) (by norm_num)) hy

end Runs

end ConvexAnalysis
