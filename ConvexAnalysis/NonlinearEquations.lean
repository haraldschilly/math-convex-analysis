/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.NewtonLineSearch
public import ConvexAnalysis.NonlinearLeastSquares

/-!
# Nonlinear equations: Newton and inexact Newton methods, merit functions

Newton's method and inexact Newton methods for a system of nonlinear equations `r x = 0`,
`r : E → E` on a real Banach space, with Jacobian `J` [NW, Chapter 11][NW]: local superlinear
convergence of Newton's method (Theorem 11.2, (11.8)), local linear, superlinear and quadratic
convergence of inexact Newton methods (Theorem 11.3) and their convergence for every forcing
bound `η < 1` in a weighted norm ([Dembo–Eisenstat–Steihaug][DemboEisenstatSteihaug1982]); and,
for `r : E → F` between real Hilbert spaces, the merit function `f = ‖r‖² / 2` with gradient
`J† r` (Section 11.2): descent and the angle condition for Newton and inexact Newton directions,
Zoutendijk's condition (Theorem 11.6), and global convergence `r (x k) → 0` of line search
Newton and inexact Newton methods with Wolfe steps.

## Main statements

* `ConvexAnalysis.isLittleO_newtonMap_sub`: **the Newton step is superlinear** near a
  nondegenerate root, `x - J x⁻¹ r x - x⋆ = o(x - x⋆)` [NW, Theorem 11.2, (11.8)][NW], for `r`
  differentiable at `x⋆` and `J` continuous at `x⋆`;
  `ConvexAnalysis.exists_forall_newtonSeq_superlinear`: Newton's iterates from near `x⋆` are
  well defined, converge, and converge superlinearly. The quadratic part of Theorem 11.2 is
  `ConvexAnalysis.exists_forall_newtonSeq_quadratic` (`NewtonLineSearch.lean`).
* `ConvexAnalysis.inexactNewton_exists_ball`, `ConvexAnalysis.inexactNewton_tendsto`: **local
  linear convergence of inexact Newton methods** [NW, Theorem 11.3 (i)][NW]: steps with
  `‖r (x k) + J (x k) p k‖ ≤ η k ‖r (x k)‖`, `η k ≤ η`, contract the error Q-linearly by any
  factor `q > κ (J x⋆) η`.
* `ConvexAnalysis.inexactNewton_isLittleO`: **superlinear convergence** for `η k → 0`
  [NW, Theorem 11.3 (ii)][NW]; `ConvexAnalysis.inexactNewton_quadratic`: **quadratic
  convergence** for `η k = O(‖r (x k)‖)` and a Jacobian Lipschitz at `x⋆`
  [NW, Theorem 11.3 (iii)][NW], along convergent runs;
  `ConvexAnalysis.inexactNewton_quadratic_of_lt_one`: NW's local form, from any start near `x⋆`
  with `η k ≤ η < 1`.
* `ConvexAnalysis.inexactNewton_exists_ball_norm_apply_le`,
  `ConvexAnalysis.inexactNewton_tendsto_of_lt_one`: **inexact Newton methods converge for every
  `η < 1`**, Q-linearly in the norm `‖J x⋆ ·‖`
  [Dembo–Eisenstat–Steihaug][DemboEisenstatSteihaug1982].
* `ConvexAnalysis.inner_adjoint_apply_eq_neg_norm_sq_of_apply_eq_neg`: **the Newton direction is
  a descent direction** for `‖r‖² / 2` [NW, (11.38)][NW];
  `ConvexAnalysis.inner_adjoint_apply_le_of_norm_add_le` and `ConvexAnalysis.inexactNewton_angle`:
  descent, `⟪J† r, p⟫ ≤ (η - 1) ‖r‖²`, and the angle bound `cos θ ≥ (1 - η) / ((1 + η) κ)` for
  inexact Newton directions, sharper than NW's `(η² - 1) / 2 ‖r‖²` and `(1 - η) / (2 κ)`
  [NW, Section 11.2][NW].
* `ConvexAnalysis.summable_inner_adjoint_apply_sq_div_of_wolfeConditions`: **Zoutendijk's
  condition for nonlinear equations** [NW, Theorem 11.6][NW].
* `ConvexAnalysis.inexactNewton_summable_and_tendsto_of_wolfeConditions`: **global convergence of
  line search Newton and inexact Newton methods**: with Wolfe steps on `‖r‖² / 2`, forcing bound
  `η < 1` and uniformly invertible Jacobians, `∑ ‖r (x k)‖² < ∞` and `r (x k) → 0`
  [NW, Section 11.2][NW].

## Implementation notes

* Jacobians are maps `J : E → E →L[ℝ] E`; `HasFDerivAt r (J y) y` at points `y ≠ x⋆` is
  assumed only in Theorem 11.3 (iii) and in the merit-function part. Inverses are Mathlib's
  `ContinuousLinearMap.inverse`, and Newton's iterates are `ConvexAnalysis.newtonSeq` of
  `NewtonLineSearch.lean`. Iterations are sequences with the defining relations as hypotheses.
* Theorem 11.2 (first part) is proved under weaker hypotheses than NW's (`r` continuously
  differentiable on a convex open set): differentiability of `r` at `x⋆` and continuity of `J`
  at `x⋆` (where `J x` need not be the derivative of `r` at `x ≠ x⋆`), as in
  [Ortega–Rheinboldt, 10.2.1][OrtegaRheinboldt1970] for `x - A(x)⁻¹ F x` with `A` continuous
  at `x⋆`. The same holds for Theorem 11.3 (i) and (ii); for (iii), `J` is the derivative on a
  ball and Lipschitz at `x⋆`.
* Theorem 11.3 (i) is stated with any `q > κ (J x⋆) η` (NW: "if `η` is sufficiently small";
  their proof takes `η = 1 / (8 ‖J x⋆‖ β⋆) ≤ 1 / (8 κ)`). The threshold `κ η < 1` is sharp for a
  one-step contraction (Q-linear convergence) in the Euclidean norm; runs converge for every
  `η < 1`, Q-linearly in the norm `‖J x⋆ ·‖` (Dembo–Eisenstat–Steihaug). With NW's choices the
  bracket in (11.22) is at most `3/4`, not `1/2` as they say; this still suffices.
* Theorem 11.6: NW assume `J` Lipschitz and `r`, `J` bounded on a neighbourhood `D` of the level
  set `{y | ‖r y‖ ≤ ‖r (x 0)‖}`; their omitted proof "verifies that `∇f` is Lipschitz continuous
  on `D`", which need not hold for an arbitrary neighbourhood (`r` is Lipschitz only along
  segments in `D`). Here `D` contains a uniform neighbourhood `S (R₀)` of the level set (as in
  `ConvexAnalysis.levenbergMarquardt_tendsto_gradient`; automatic in finite dimension for a
  bounded level set, which is then compact), on which `J† r` is Lipschitz
  (`ConvexAnalysis.exists_lipschitz_adjoint_apply_thickening`); a bound on `r` is not needed.
* Trust-region methods for nonlinear equations [NW, Theorem 11.7][NW] are the
  Levenberg–Marquardt method on `‖r‖² / 2`: `ConvexAnalysis.levenbergMarquardt_tendsto_gradient`
  and `ConvexAnalysis.levenbergMarquardt_frequently_norm_lt` (`NonlinearLeastSquares.lean`) prove
  the conclusions of Theorem 11.7 (with `η = 0` and with `η > 0`) for runs of Algorithm 4.1 with
  `B k = J (x k)† J (x k)`, which is NW's Algorithm 11.5 except that the radius shrinks to
  `Δ k / 4` instead of `‖p k‖ / 4`. They assume that `D` contains a uniform neighbourhood
  `S (R₀)` of the level set, where NW assume an arbitrary neighbourhood (NW's proof goes through
  Theorems 4.5 and 4.6, which use `S (R₀)`).
* Theorem 11.8 (local quadratic convergence of the trust-region method with exact steps) is
  `ConvexAnalysis.IsEquationTrustRegionRun.convergesQQuadratically_of_isMinOn` in
  `TrustRegionLocal.lean`, for runs of Algorithm 11.5 itself
  (`ConvexAnalysis.IsEquationTrustRegionRun`, with the shrink rule `‖p k‖ / 4`), through the
  local theory of trust-region methods (NW's Theorem 4.9) rather than Theorem 11.2.
* Left out: the regularized directions of Algorithm 11.4 for near-singular Jacobians, the
  watchdog and nonmonotone strategies, and continuation (homotopy) methods with Theorem 11.9
  (Section 11.3).
* Mathlib has Newton's method only for polynomials (`Polynomial.newtonMap`) and no inexact Newton
  method or merit function for systems of equations; no open Mathlib PR covers them (searched on
  2026-12-03 for "inexact Newton", "nonlinear equations", "forcing term", "secant method").
  optlib has no methods for nonlinear equations; ReasBook's formalization of [Sun–Yuan][SunYuan2006]
  has the local convergence of inexact Newton methods (Theorems 3.6.2, 3.6.4, 3.6.6 and 3.6.7,
  partly with changed hypotheses; complete on its branch `book/optimization-lean432`, no `sorry` by
  a text search on 2026-12-26). Nothing is adapted.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006,
  Chapter 11.
* [R. S. Dembo, S. C. Eisenstat, T. Steihaug, *Inexact Newton methods*][DemboEisenstatSteihaug1982],
  SIAM J. Numer. Anal. 19 (1982), 400–408.
* [J. M. Ortega, W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*][OrtegaRheinboldt1970], Academic Press, 1970, Section 10.2.

## Tags

nonlinear equations, Newton's method, inexact Newton method, forcing term, superlinear
convergence, quadratic convergence, merit function, Zoutendijk's condition, line search
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics
open scoped InnerProductSpace

namespace ConvexAnalysis

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : E → E} {J : E → E →L[ℝ] E} {xs : E}

/-- **The error of a Newton-like step**: for an invertible `T` (the Jacobian at `x`), any `v`
(the residual `r x`) and any step `p`,
`‖x + p - x⋆‖ ≤ ‖T⁻¹‖ (‖v + T p‖ + ‖v - T (x - x⋆)‖)`; the first term is the residual of the
linear system, the second the linearization error when `r x⋆ = 0` (NW's (11.10), (11.19)). -/
theorem norm_add_sub_le_of_isInvertible {T : E →L[ℝ] E} (hT : T.IsInvertible) (v x p : E) :
    ‖x + p - xs‖ ≤ ‖T.inverse‖ * (‖v + T p‖ + ‖v - T (x - xs)‖) := by
  have e : x + p - xs = T.inverse ((v + T p) - (v - T (x - xs))) := by
    rw [eq_comm, hT.inverse_apply_eq, map_sub, map_sub, map_add]
    abel
  rw [e]
  exact (T.inverse.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))

variable [CompleteSpace E]

/-- **The local estimates near a nondegenerate root**: if `r x⋆ = 0`, `r` has the derivative
`J x⋆` at `x⋆`, `J x⋆` is invertible and `J` is continuous at `x⋆`, then for every `c > 0`, near
`x⋆`, `J x` is invertible with `‖J x⁻¹‖ ≤ ‖J x⋆⁻¹‖ + c`, `‖J x - J x⋆‖ ≤ c` and
`‖r x - J x⋆ (x - x⋆)‖ ≤ c ‖x - x⋆‖` (NW's (11.12), (11.14)). `J x` need not be the derivative
of `r` at `x ≠ x⋆`. -/
theorem eventually_isInvertible_and_norm_le (hr : HasFDerivAt r (J xs) xs) (hrs : r xs = 0)
    (hJ : ContinuousAt J xs) (hA : (J xs).IsInvertible) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x in 𝓝 xs, (J x).IsInvertible ∧ ‖(J x).inverse‖ ≤ ‖(J xs).inverse‖ + c ∧
      ‖J x - J xs‖ ≤ c ∧ ‖r x - J xs (x - xs)‖ ≤ c * ‖x - xs‖ := by
  set β := ‖(J xs).inverse‖
  have hβ : 0 ≤ β := norm_nonneg _
  set c' := c / (2 * ((β + c) * β + 1)) with hc'
  have hden : 0 < 2 * ((β + c) * β + 1) := by positivity
  have hc'0 : 0 < c' := div_pos hc hden
  have hc'c : c' ≤ c := by
    rw [hc', div_le_iff₀ hden]
    nlinarith [mul_nonneg (add_nonneg hβ hc.le) hβ]
  have hθ : β * c' < 1 := by
    rw [hc', mul_div_assoc', div_lt_one hden]
    nlinarith [mul_nonneg hc.le hβ, mul_nonneg hβ hβ]
  have hkey : (β + c) * (β * c') ≤ c := by
    have hm : 0 ≤ (β + c) * β := mul_nonneg (add_nonneg hβ hc.le) hβ
    have e : (β + c) * (β * c') = (β + c) * β * c / (2 * ((β + c) * β + 1)) := by
      rw [hc']
      ring
    rw [e, div_le_iff₀ hden]
    nlinarith
  have h1 : ∀ᶠ x in 𝓝 xs, ‖J x - J xs‖ ≤ c' := by
    have := (hJ.sub_const (J xs)).norm
    simp only [sub_self, norm_zero] at this
    exact this.eventually (ge_mem_nhds hc'0)
  have h2 : ∀ᶠ x in 𝓝 xs, ‖r x - r xs - J xs (x - xs)‖ ≤ c' * ‖x - xs‖ :=
    hr.isLittleO.def hc'0
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hrs, sub_zero] at hx2
  obtain ⟨hinv, hnorm⟩ := isInvertible_and_norm_inverse_le hA le_rfl
    (mul_le_mul_of_nonneg_left hx1 hβ) hθ
  refine ⟨hinv, hnorm.trans ?_, hx1.trans hc'c,
    hx2.trans (mul_le_mul_of_nonneg_right hc'c (norm_nonneg _))⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- A continuous function below `q` at `0` stays below `q` at some `c > 0`. -/
private theorem exists_pos_lt {g : ℝ → ℝ} (hg : ContinuousAt g 0) {q : ℝ} (hq : g 0 < q) :
    ∃ c > 0, g c < q := by
  have h : ∀ᶠ c in 𝓝[>] (0 : ℝ), g c < q :=
    (hg.eventually (gt_mem_nhds hq)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c, hc1, hc2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨c, hc2, hc1⟩

omit [CompleteSpace E] in
/-- The linearization error at the Jacobian `T` from the error at `A`:
`‖v - T e‖ ≤ 2 c ‖e‖` if `‖T - A‖ ≤ c` and `‖v - A e‖ ≤ c ‖e‖`. -/
private theorem norm_sub_apply_le {T A : E →L[ℝ] E} {v e : E} {c : ℝ} (h1 : ‖T - A‖ ≤ c)
    (h2 : ‖v - A e‖ ≤ c * ‖e‖) : ‖v - T e‖ ≤ 2 * c * ‖e‖ := by
  have e' : v - T e = (v - A e) - (T - A) e := by
    rw [sub_apply]
    abel
  rw [e']
  refine (norm_sub_le _ _).trans ?_
  have := (T - A).le_opNorm e
  have := mul_le_mul_of_nonneg_right h1 (norm_nonneg e)
  linarith

omit [CompleteSpace E] in
/-- The residual near a root: `‖v‖ ≤ (‖A‖ + c) ‖e‖` if `‖v - A e‖ ≤ c ‖e‖`. -/
private theorem norm_le_of_norm_sub_apply_le {A : E →L[ℝ] E} {v e : E} {c : ℝ}
    (h : ‖v - A e‖ ≤ c * ‖e‖) : ‖v‖ ≤ (‖A‖ + c) * ‖e‖ := by
  have := norm_le_insert' v (A e)
  have := A.le_opNorm e
  linarith

/-- **Newton's method converges superlinearly near a nondegenerate root**, in the form
[NW, (11.8)][NW] of [NW, Theorem 11.2][NW]: Newton's map `N x = x - J x⁻¹ r x` satisfies
`N x - x⋆ = o(‖x - x⋆‖)` as `x → x⋆`, if `r x⋆ = 0`, `r` has the derivative `J x⋆` at `x⋆`,
`J x⋆` is invertible and `J` is continuous at `x⋆`. NW assume `r` continuously differentiable on
an open convex set in `ℝⁿ` with Jacobian `J`; here `E` is any real Banach space, `r` needs a
derivative only at `x⋆`, and `J x` for `x ≠ x⋆` may be any approximation of the Jacobian with
`J x → J x⋆`. -/
theorem isLittleO_newtonMap_sub (hr : HasFDerivAt r (J xs) xs) (hrs : r xs = 0)
    (hJ : ContinuousAt J xs) (hA : (J xs).IsInvertible) :
    (fun x ↦ newtonMap r J x - xs) =o[𝓝 xs] fun x ↦ x - xs := by
  set β := ‖(J xs).inverse‖
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨c', hc', hlt⟩ := exists_pos_lt (g := fun c' ↦ (β + c') * (2 * c')) (by fun_prop)
    (q := c) (by simpa using hc)
  filter_upwards [eventually_isInvertible_and_norm_le hr hrs hJ hA hc'] with x hx
  obtain ⟨hinv, hn, hJx, hrx⟩ := hx
  have h := norm_add_sub_le_of_isInvertible (xs := xs) hinv (r x) x (newtonMap r J x - x)
  rw [add_sub_cancel, apply_newtonMap_sub hinv, add_neg_cancel, norm_zero, zero_add] at h
  have hlin := norm_sub_apply_le hJx hrx
  calc ‖newtonMap r J x - xs‖ ≤ (β + c') * (2 * c' * ‖x - xs‖) :=
        h.trans (mul_le_mul hn hlin (norm_nonneg _) (by positivity))
    _ = ((β + c') * (2 * c')) * ‖x - xs‖ := by ring
    _ ≤ c * ‖x - xs‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)

/-- **Local superlinear convergence of Newton's method** [NW, Theorem 11.2][NW], (11.8): under
the hypotheses of `ConvexAnalysis.isLittleO_newtonMap_sub` there is `δ > 0` such that from every
`x₀ ∈ ball x⋆ δ` the Newton iterates stay in the ball, are defined (`J (x k)` invertible),
converge to `x⋆`, and `x (k + 1) - x⋆ = o(‖x k - x⋆‖)`. -/
theorem exists_forall_newtonSeq_superlinear (hr : HasFDerivAt r (J xs) xs) (hrs : r xs = 0)
    (hJ : ContinuousAt J xs) (hA : (J xs).IsInvertible) :
    ∃ δ > 0, ∀ x₀ ∈ ball xs δ,
      (∀ k, newtonSeq r J x₀ k ∈ ball xs δ ∧ (J (newtonSeq r J x₀ k)).IsInvertible) ∧
      Tendsto (newtonSeq r J x₀) atTop (𝓝 xs) ∧
      (fun k ↦ newtonSeq r J x₀ (k + 1) - xs) =o[atTop] fun k ↦ newtonSeq r J x₀ k - xs := by
  have ho := isLittleO_newtonMap_sub hr hrs hJ hA
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((ho.def (by norm_num :
    (0 : ℝ) < 1 / 2)).and (eventually_isInvertible_and_norm_le hr hrs hJ hA one_pos))
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  set x := newtonSeq r J x₀
  have hstep : ∀ k, x k ∈ ball xs δ ∧ ‖x k - xs‖ ≤ (1 / 2) ^ k * ‖x₀ - xs‖ := by
    intro k
    induction k with
    | zero => exact ⟨hx₀, by simp [x]⟩
    | succ k ih =>
      have h1 := (hball (x k) ih.1).1
      rw [← newtonSeq_succ] at h1
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have := mem_ball_iff_norm.1 ih.1
        have := norm_nonneg (x k - xs)
        linarith
      · rw [pow_succ]
        nlinarith [ih.2, norm_nonneg (x k - xs)]
  have hlim : Tendsto x atTop (𝓝 xs) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hstep k).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const ‖x₀ - xs‖
  refine ⟨fun k ↦ ⟨(hstep k).1, (hball (x k) (hstep k).1).2.1⟩, hlim, ?_⟩
  have := ho.comp_tendsto hlim
  simpa [Function.comp_def, x, newtonSeq_succ] using this

/-- **One inexact Newton step contracts** [NW, Theorem 11.3 (i)][NW], the core of the proof: if
`κ η < q`, with `κ = ‖J x⋆⁻¹‖ ‖J x⋆‖` the condition number of `J x⋆`, there is `δ > 0` such
that at every `x ∈ ball x⋆ δ`, `J x` is invertible and every step `p` with
`‖r x + J x p‖ ≤ η ‖r x‖` (NW's (11.17)) satisfies `‖x + p - x⋆‖ ≤ q ‖x - x⋆‖`. Hypotheses as in
`ConvexAnalysis.isLittleO_newtonMap_sub`. NW take `η` "sufficiently small"; any `η < 1 / κ`
works, which is sharp for a one-step contraction in the Euclidean norm; runs converge for every
`η < 1` (`ConvexAnalysis.inexactNewton_tendsto_of_lt_one`). -/
theorem inexactNewton_exists_ball (hr : HasFDerivAt r (J xs) xs) (hrs : r xs = 0)
    (hJ : ContinuousAt J xs) (hA : (J xs).IsInvertible) {η q : ℝ} (hη : 0 ≤ η)
    (hq : ‖(J xs).inverse‖ * ‖J xs‖ * η < q) :
    ∃ δ > 0, ∀ x ∈ ball xs δ, (J x).IsInvertible ∧
      ∀ p, ‖r x + J x p‖ ≤ η * ‖r x‖ → ‖x + p - xs‖ ≤ q * ‖x - xs‖ := by
  set β := ‖(J xs).inverse‖
  set a := ‖J xs‖
  obtain ⟨c, hc, hlt⟩ := exists_pos_lt (g := fun c ↦ (β + c) * (η * (a + c) + 2 * c))
    (by fun_prop) (q := q) (by simp only [add_zero, mul_zero]; linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_isInvertible_and_norm_le hr hrs hJ hA hc)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨hinv, hn, hJx, hrx⟩ := hball x hx
  refine ⟨hinv, fun p hp ↦ ?_⟩
  have h := norm_add_sub_le_of_isInvertible (xs := xs) hinv (r x) x p
  have hlin := norm_sub_apply_le hJx hrx
  have hres := norm_le_of_norm_sub_apply_le hrx
  have h2 : ‖r x + J x p‖ + ‖r x - J x (x - xs)‖ ≤ (η * (a + c) + 2 * c) * ‖x - xs‖ := by
    have := mul_le_mul_of_nonneg_left hres hη
    nlinarith
  calc ‖x + p - xs‖ ≤ (β + c) * ((η * (a + c) + 2 * c) * ‖x - xs‖) :=
        h.trans (mul_le_mul hn h2 (by positivity) (by positivity))
    _ = ((β + c) * (η * (a + c) + 2 * c)) * ‖x - xs‖ := by ring
    _ ≤ q * ‖x - xs‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)

/-- **Local Q-linear convergence of inexact Newton methods** [NW, Theorem 11.3 (i)][NW]: under
the hypotheses of `ConvexAnalysis.isLittleO_newtonMap_sub`, for `0 ≤ η` and `κ η < q < 1`
(`κ = ‖J x⋆⁻¹‖ ‖J x⋆‖`) there is `δ > 0` such that every run of Framework 11.2,
`x (k + 1) = x k + p k` with `‖r (x k) + J (x k) (p k)‖ ≤ η k ‖r (x k)‖` and forcing terms
`η k ≤ η`, from `x 0 ∈ ball x⋆ δ` stays in the ball, contracts the error Q-linearly,
`‖x (k + 1) - x⋆‖ ≤ q ‖x k - x⋆‖`, so that `‖x k - x⋆‖ ≤ qᵏ ‖x 0 - x⋆‖`, and converges to
`x⋆`. -/
theorem inexactNewton_tendsto (hr : HasFDerivAt r (J xs) xs) (hrs : r xs = 0)
    (hJ : ContinuousAt J xs) (hA : (J xs).IsInvertible) {η q : ℝ} (hη : 0 ≤ η)
    (hq : ‖(J xs).inverse‖ * ‖J xs‖ * η < q) (hq1 : q < 1) :
    ∃ δ > 0, ∀ (x p : ℕ → E) (η' : ℕ → ℝ), x 0 ∈ ball xs δ → (∀ k, x (k + 1) = x k + p k) →
      (∀ k, η' k ≤ η) → (∀ k, ‖r (x k) + J (x k) (p k)‖ ≤ η' k * ‖r (x k)‖) →
      (∀ k, x k ∈ ball xs δ ∧ ‖x (k + 1) - xs‖ ≤ q * ‖x k - xs‖ ∧
        ‖x k - xs‖ ≤ q ^ k * ‖x 0 - xs‖) ∧ Tendsto x atTop (𝓝 xs) := by
  obtain ⟨δ, hδ, hball⟩ := inexactNewton_exists_ball hr hrs hJ hA hη hq
  have hq0 : 0 ≤ q := le_trans (by positivity) hq.le
  refine ⟨δ, hδ, fun x p η' hx₀ hx hη' hp ↦ ?_⟩
  have hstep : ∀ k, x k ∈ ball xs δ ∧ ‖x k - xs‖ ≤ q ^ k * ‖x 0 - xs‖ := by
    intro k
    induction k with
    | zero => exact ⟨hx₀, by simp⟩
    | succ k ih =>
      have hpk : ‖r (x k) + J (x k) (p k)‖ ≤ η * ‖r (x k)‖ :=
        (hp k).trans (mul_le_mul_of_nonneg_right (hη' k) (norm_nonneg _))
      have h1 := (hball (x k) ih.1).2 (p k) hpk
      rw [← hx k] at h1
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have := mem_ball_iff_norm.1 ih.1
        have := norm_nonneg (x k - xs)
        nlinarith
      · rw [pow_succ]
        nlinarith [ih.2, norm_nonneg (x k - xs)]
  refine ⟨fun k ↦ ⟨(hstep k).1, ?_, (hstep k).2⟩, ?_⟩
  · have h1 := (hball (x k) (hstep k).1).2 (p k)
      ((hp k).trans (mul_le_mul_of_nonneg_right (hη' k) (norm_nonneg _)))
    rwa [← hx k] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hstep k).2) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖x 0 - xs‖

/-- **Superlinear convergence of inexact Newton methods with forcing terms `η k → 0`**
[NW, Theorem 11.3 (ii)][NW]: under the hypotheses of `ConvexAnalysis.isLittleO_newtonMap_sub`,
every sequence `x (k + 1) = x k + p k` with `‖r (x k) + J (x k) (p k)‖ ≤ η k ‖r (x k)‖` that
converges to `x⋆` (for instance by `ConvexAnalysis.inexactNewton_tendsto`) converges
superlinearly if `η k → 0`. -/
theorem inexactNewton_isLittleO (hr : HasFDerivAt r (J xs) xs) (hrs : r xs = 0)
    (hJ : ContinuousAt J xs) (hA : (J xs).IsInvertible) {x p : ℕ → E} {η : ℕ → ℝ}
    (hx : ∀ k, x (k + 1) = x k + p k) (hp : ∀ k, ‖r (x k) + J (x k) (p k)‖ ≤ η k * ‖r (x k)‖)
    (hlim : Tendsto x atTop (𝓝 xs)) (hη : Tendsto η atTop (𝓝 0)) :
    (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs := by
  set β := ‖(J xs).inverse‖
  set a := ‖J xs‖
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨c', hc', hlt⟩ := exists_pos_lt (g := fun c' ↦ (β + c') * (c' * (a + c') + 2 * c'))
    (by fun_prop) (q := c) (by simpa using hc)
  have hηc : ∀ᶠ k in atTop, |η k| ≤ c' := by
    have := hη.abs
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds hc')
  filter_upwards [hlim.eventually (eventually_isInvertible_and_norm_le hr hrs hJ hA hc'),
    hηc] with k hk hηk
  obtain ⟨hinv, hn, hJx, hrx⟩ := hk
  have h := norm_add_sub_le_of_isInvertible (xs := xs) hinv (r (x k)) (x k) (p k)
  rw [← hx k] at h
  have hlin := norm_sub_apply_le hJx hrx
  have hres := norm_le_of_norm_sub_apply_le hrx
  have h2 : ‖r (x k) + J (x k) (p k)‖ + ‖r (x k) - J (x k) (x k - xs)‖ ≤
      (c' * (a + c') + 2 * c') * ‖x k - xs‖ := by
    have h3 : ‖r (x k) + J (x k) (p k)‖ ≤ c' * ((a + c') * ‖x k - xs‖) :=
      (hp k).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
        (mul_le_mul hηk hres (norm_nonneg _) hc'.le))
    nlinarith
  calc ‖x (k + 1) - xs‖ ≤ (β + c') * ((c' * (a + c') + 2 * c') * ‖x k - xs‖) :=
        h.trans (mul_le_mul hn h2 (by positivity) (by positivity))
    _ = ((β + c') * (c' * (a + c') + 2 * c')) * ‖x k - xs‖ := by ring
    _ ≤ c * ‖x k - xs‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)

/-- **Quadratic convergence of inexact Newton methods with forcing terms `η k = O(‖r (x k)‖)`**
[NW, Theorem 11.3 (iii)][NW] (NW leave the proof as an exercise): if `r` has the derivative
`J y` at every `y ∈ ball x⋆ ρ`, `‖J y - J x⋆‖ ≤ L ‖y - x⋆‖` there (NW: `J` Lipschitz near `x⋆`),
`r x⋆ = 0` and `J x⋆` is invertible, then every sequence `x (k + 1) = x k + p k` with
`‖r (x k) + J (x k) (p k)‖ ≤ η k ‖r (x k)‖`, eventually `η k ≤ C ‖r (x k)‖`, and `x k → x⋆`
satisfies `‖x (k + 1) - x⋆‖ ≤ K ‖x k - x⋆‖²` for all large `k`. Convergence is assumed here, and
no bound `η k ≤ η < 1`; NW's local form, with a start near `x⋆`, is
`ConvexAnalysis.inexactNewton_quadratic_of_lt_one`. With `η k = 0` this is Newton's method,
[NW, Theorem 11.2][NW], (11.9). -/
theorem inexactNewton_quadratic {ρ L C : ℝ} (hρ : 0 < ρ)
    (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖J y - J xs‖ ≤ L * ‖y - xs‖) (hrs : r xs = 0)
    (hA : (J xs).IsInvertible) {x p : ℕ → E} {η : ℕ → ℝ} (hx : ∀ k, x (k + 1) = x k + p k)
    (hp : ∀ k, ‖r (x k) + J (x k) (p k)‖ ≤ η k * ‖r (x k)‖)
    (hη : ∀ᶠ k in atTop, η k ≤ C * ‖r (x k)‖) (hlim : Tendsto x atTop (𝓝 xs)) :
    ∃ K, ∀ᶠ k in atTop, ‖x (k + 1) - xs‖ ≤ K * ‖x k - xs‖ ^ 2 := by
  set β := ‖(J xs).inverse‖
  set a := ‖J xs‖
  have hβ : 0 ≤ β := norm_nonneg _
  set L' := |L|
  have hL' : 0 ≤ L' := abs_nonneg L
  set m := min ρ (min 1 (1 / (2 * (β * L' + 1))))
  have hm : 0 < m := lt_min hρ (lt_min one_pos (by positivity))
  refine ⟨2 * β * (|C| * (a + L') ^ 2 + 2 * L'), ?_⟩
  filter_upwards [hlim.eventually (ball_mem_nhds xs hm), hη] with k hk hηk
  set e := x k - xs
  have he : ‖e‖ < m := mem_ball_iff_norm.1 hk
  have heρ : ‖e‖ < ρ := he.trans_le (min_le_left _ _)
  have he1 : ‖e‖ ≤ 1 := he.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he2 : ‖e‖ ≤ 1 / (2 * (β * L' + 1)) := he.le.trans ((min_le_right _ _).trans
    (min_le_right _ _))
  have hxk : x k ∈ ball xs ρ := mem_ball_iff_norm.2 heρ
  -- `‖J (x k) - J x⋆‖ ≤ L' ‖e‖` and the inverse bound
  have hJx : ‖J (x k) - J xs‖ ≤ L' * ‖e‖ :=
    (hL _ hxk).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  have hθ : β * ‖J (x k) - J xs‖ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hJx hβ).trans ?_
    have h1 : β * L' * ‖e‖ ≤ β * L' * (1 / (2 * (β * L' + 1))) :=
      mul_le_mul_of_nonneg_left he2 (mul_nonneg hβ hL')
    have h2 : β * L' * (1 / (2 * (β * L' + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg hβ hL']
    nlinarith
  obtain ⟨hinv, hn⟩ := isInvertible_and_norm_inverse_le hA le_rfl hθ (by norm_num)
  have hn' : ‖(J (x k)).inverse‖ ≤ 2 * β := by
    refine hn.trans (le_of_eq ?_)
    ring
  -- the linearization error at `x⋆`
  have hsec := norm_sub_sub_apply_le_of_norm_sub_le (F := r) hr hL (mem_ball_self hρ) hxk
  rw [hrs, sub_zero, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at hsec
  have hsec' : ‖r (x k) - J xs e‖ ≤ L' * ‖e‖ * ‖e‖ := hsec
  have hres : ‖r (x k)‖ ≤ (a + L') * ‖e‖ := by
    have h1 := norm_le_insert' (r (x k)) (J xs e)
    have h2 := (J xs).le_opNorm e
    have h3 : L' * ‖e‖ * ‖e‖ ≤ L' * ‖e‖ := by
      have := mul_le_mul_of_nonneg_left he1 (mul_nonneg hL' (norm_nonneg e))
      linarith
    nlinarith
  have hlin : ‖r (x k) - J (x k) e‖ ≤ 2 * L' * ‖e‖ ^ 2 := by
    have e' : r (x k) - J (x k) e = (r (x k) - J xs e) - (J (x k) - J xs) e := by
      rw [sub_apply]
      abel
    rw [e']
    refine (norm_sub_le _ _).trans ?_
    have h1 := (J (x k) - J xs).le_opNorm e
    have h2 := mul_le_mul_of_nonneg_right hJx (norm_nonneg e)
    nlinarith
  have hpk : ‖r (x k) + J (x k) (p k)‖ ≤ |C| * (a + L') ^ 2 * ‖e‖ ^ 2 := by
    have h1 : ‖r (x k) + J (x k) (p k)‖ ≤ C * ‖r (x k)‖ * ‖r (x k)‖ :=
      (hp k).trans (mul_le_mul_of_nonneg_right hηk (norm_nonneg _))
    have h2 : C * ‖r (x k)‖ * ‖r (x k)‖ ≤ |C| * ‖r (x k)‖ ^ 2 := by
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
    have h3 : ‖r (x k)‖ ^ 2 ≤ ((a + L') * ‖e‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hres 2
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
    nlinarith
  have h := norm_add_sub_le_of_isInvertible (xs := xs) hinv (r (x k)) (x k) (p k)
  rw [← hx k] at h
  calc ‖x (k + 1) - xs‖ ≤ 2 * β * (|C| * (a + L') ^ 2 * ‖e‖ ^ 2 + 2 * L' * ‖e‖ ^ 2) :=
        h.trans (mul_le_mul hn' (add_le_add hpk hlin) (by positivity) (by positivity))
    _ = 2 * β * (|C| * (a + L') ^ 2 + 2 * L') * ‖e‖ ^ 2 := by ring

/-- **Inexact Newton methods converge for every forcing bound `η < 1`** in the norm
`‖J x⋆ ·‖` [Dembo–Eisenstat–Steihaug][DemboEisenstatSteihaug1982]: under the
hypotheses of `ConvexAnalysis.isLittleO_newtonMap_sub`, for `0 ≤ η < q` there is `δ > 0` such
that at every `x ∈ ball x⋆ δ`, `J x` is invertible and every step `p` with
`‖r x + J x p‖ ≤ η ‖r x‖` satisfies `‖J x⋆ (x + p - x⋆)‖ ≤ q ‖J x⋆ (x - x⋆)‖`. A one-step
contraction in the Euclidean norm needs `η < 1 / κ` (`ConvexAnalysis.inexactNewton_exists_ball`).
-/
theorem inexactNewton_exists_ball_norm_apply_le (hr : HasFDerivAt r (J xs) xs) (hrs : r xs = 0)
    (hJ : ContinuousAt J xs) (hA : (J xs).IsInvertible) {η q : ℝ} (hη : 0 ≤ η) (hq : η < q) :
    ∃ δ > 0, ∀ x ∈ ball xs δ, (J x).IsInvertible ∧
      ∀ p, ‖r x + J x p‖ ≤ η * ‖r x‖ → ‖J xs (x + p - xs)‖ ≤ q * ‖J xs (x - xs)‖ := by
  set β := ‖(J xs).inverse‖
  have hβ : 0 ≤ β := norm_nonneg _
  obtain ⟨c, hc, hlt⟩ := exists_pos_lt
    (g := fun c ↦ (1 + c * (β + c)) * (η + (η + 2) * c * β)) (by fun_prop) (q := q)
    (by simpa using hq)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_isInvertible_and_norm_le hr hrs hJ hA hc)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨hinv, hn, hJx, hrx⟩ := hball x hx
  refine ⟨hinv, fun p hp ↦ ?_⟩
  set e := x - xs
  set A := J xs
  set T := J x
  -- `‖e‖ ≤ β ‖A e‖`
  have hAe : ‖e‖ ≤ β * ‖A e‖ := by
    have := A.inverse.le_opNorm (A e)
    rwa [hA.inverse_apply_self] at this
  -- `w = T (x + p - x⋆) = (r x + T p) - (r x - T e)`
  set w := (r x + T p) - (r x - T e)
  have hw : T (x + p - xs) = w := by
    simp only [w, e, map_sub, map_add]
    abel
  have hwn : ‖w‖ ≤ (η + (η + 2) * c * β) * ‖A e‖ := by
    have h1 := norm_sub_le (r x + T p) (r x - T e)
    have h2 := norm_sub_apply_le hJx hrx
    have h3 : ‖r x‖ ≤ ‖A e‖ + c * ‖e‖ := by
      have := norm_le_insert' (r x) (A e)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hη
    have h5 := mul_le_mul_of_nonneg_left hAe (by positivity : 0 ≤ (η + 2) * c)
    nlinarith [norm_nonneg e]
  -- `A T⁻¹ w = w + (A - T) T⁻¹ w`
  have hATw : ‖A (T.inverse w)‖ ≤ (1 + c * (β + c)) * ‖w‖ := by
    have e' : A (T.inverse w) = w + (A - T) (T.inverse w) := by
      rw [sub_apply, hinv.self_apply_inverse]
      abel
    rw [e']
    refine (norm_add_le _ _).trans ?_
    have h1 := (A - T).le_opNorm (T.inverse w)
    have h2 := T.inverse.le_opNorm w
    have h3 : ‖A - T‖ ≤ c := by rwa [norm_sub_rev]
    have h4 : ‖A - T‖ * ‖T.inverse w‖ ≤ c * ((β + c) * ‖w‖) :=
      mul_le_mul h3 (h2.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
        (norm_nonneg _) hc.le
    nlinarith [norm_nonneg w]
  have hxp : x + p - xs = T.inverse w := by
    rw [eq_comm, hinv.inverse_apply_eq, hw]
  rw [hxp]
  calc ‖A (T.inverse w)‖ ≤ (1 + c * (β + c)) * ((η + (η + 2) * c * β) * ‖A e‖) :=
        hATw.trans (mul_le_mul_of_nonneg_left hwn (by positivity))
    _ = ((1 + c * (β + c)) * (η + (η + 2) * c * β)) * ‖A e‖ := by ring
    _ ≤ q * ‖A e‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)

/-- **Convergence of inexact Newton methods for every forcing bound `η < 1`**
[Dembo–Eisenstat–Steihaug][DemboEisenstatSteihaug1982]: under the hypotheses of
`ConvexAnalysis.isLittleO_newtonMap_sub`, for `0 ≤ η < q < 1` there is `δ > 0` such that every
run of Framework 11.2 with forcing terms `η k ≤ η` from `x 0 ∈ ball x⋆ δ` converges to `x⋆`,
Q-linearly in the norm `‖J x⋆ ·‖`: `‖J x⋆ (x (k + 1) - x⋆)‖ ≤ q ‖J x⋆ (x k - x⋆)‖`, so that
`‖J x⋆ (x k - x⋆)‖ ≤ qᵏ ‖J x⋆ (x 0 - x⋆)‖`. -/
theorem inexactNewton_tendsto_of_lt_one (hr : HasFDerivAt r (J xs) xs) (hrs : r xs = 0)
    (hJ : ContinuousAt J xs) (hA : (J xs).IsInvertible) {η q : ℝ} (hη : 0 ≤ η) (hq : η < q)
    (hq1 : q < 1) :
    ∃ δ > 0, ∀ (x p : ℕ → E) (η' : ℕ → ℝ), x 0 ∈ ball xs δ → (∀ k, x (k + 1) = x k + p k) →
      (∀ k, η' k ≤ η) → (∀ k, ‖r (x k) + J (x k) (p k)‖ ≤ η' k * ‖r (x k)‖) →
      (∀ k, ‖J xs (x (k + 1) - xs)‖ ≤ q * ‖J xs (x k - xs)‖ ∧
        ‖J xs (x k - xs)‖ ≤ q ^ k * ‖J xs (x 0 - xs)‖) ∧ Tendsto x atTop (𝓝 xs) := by
  obtain ⟨δ, hδ, hball⟩ := inexactNewton_exists_ball_norm_apply_le hr hrs hJ hA hη hq
  set β := ‖(J xs).inverse‖
  set a := ‖J xs‖
  have hβ : 0 ≤ β := norm_nonneg _
  have hq0 : 0 ≤ q := hη.trans hq.le
  have hAe : ∀ y : E, ‖y‖ ≤ β * ‖J xs y‖ := fun y ↦ by
    have := (J xs).inverse.le_opNorm (J xs y)
    rwa [hA.inverse_apply_self] at this
  set δ' := δ / (β * a + 1)
  have hδ' : 0 < δ' := by positivity
  refine ⟨δ', hδ', fun x p η' hx₀ hx hη' hp ↦ ?_⟩
  have he0 : ‖x 0 - xs‖ < δ' := mem_ball_iff_norm.1 hx₀
  -- `β ‖A (x 0 - x⋆)‖ < δ`
  have hstart : β * ‖J xs (x 0 - xs)‖ < δ := by
    have h1 : β * ‖J xs (x 0 - xs)‖ ≤ β * a * ‖x 0 - xs‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((J xs).le_opNorm _) hβ
    have h2 : β * a * ‖x 0 - xs‖ ≤ β * a * δ' :=
      mul_le_mul_of_nonneg_left he0.le (mul_nonneg hβ (norm_nonneg _))
    have h3 : β * a * δ' < δ := by
      have hpos : 0 < β * a + 1 := by positivity
      rw [show β * a * δ' = δ * (β * a) / (β * a + 1) by simp only [δ']; ring,
        div_lt_iff₀ hpos]
      nlinarith
    linarith
  have hstep : ∀ k, x k ∈ ball xs δ ∧ ‖J xs (x k - xs)‖ ≤ q ^ k * ‖J xs (x 0 - xs)‖ := by
    intro k
    induction k with
    | zero => exact ⟨ball_subset_ball (div_le_self hδ.le (by
        have := mul_nonneg hβ (norm_nonneg (J xs)); linarith)) hx₀, by simp⟩
    | succ k ih =>
      have hpk : ‖r (x k) + J (x k) (p k)‖ ≤ η * ‖r (x k)‖ :=
        (hp k).trans (mul_le_mul_of_nonneg_right (hη' k) (norm_nonneg _))
      have h1 := (hball (x k) ih.1).2 (p k) hpk
      rw [← hx k] at h1
      have h2 : ‖J xs (x (k + 1) - xs)‖ ≤ q ^ (k + 1) * ‖J xs (x 0 - xs)‖ := by
        rw [pow_succ]
        nlinarith [ih.2, norm_nonneg (J xs (x k - xs))]
      refine ⟨?_, h2⟩
      rw [mem_ball, dist_eq_norm]
      have h3 : q ^ (k + 1) ≤ 1 := pow_le_one₀ hq0 hq1.le
      have h4 := hAe (x (k + 1) - xs)
      have h5 : β * ‖J xs (x (k + 1) - xs)‖ ≤ β * ‖J xs (x 0 - xs)‖ := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hβ
        nlinarith [norm_nonneg (J xs (x 0 - xs))]
      linarith
  refine ⟨fun k ↦ ⟨?_, (hstep k).2⟩, ?_⟩
  · have h1 := (hball (x k) (hstep k).1).2 (p k)
      ((hp k).trans (mul_le_mul_of_nonneg_right (hη' k) (norm_nonneg _)))
    rwa [← hx k] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hAe _).trans
    (mul_le_mul_of_nonneg_left (hstep k).2 hβ)) ?_
  simpa [mul_assoc] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const
    ‖J xs (x 0 - xs)‖).const_mul β

/-- **Local quadratic convergence of inexact Newton methods** in NW's local form
[NW, Theorem 11.3 (iii)][NW]: if `r` has the derivative `J y` at every `y ∈ ball x⋆ ρ`,
`‖J y - J x⋆‖ ≤ L ‖y - x⋆‖` there, `r x⋆ = 0` and `J x⋆` is invertible, then for `0 ≤ η < 1`
there is `δ > 0` such that every run of Framework 11.2 from `x 0 ∈ ball x⋆ δ` with forcing terms
`η k ≤ η` and `η k ≤ C ‖r (x k)‖` converges to `x⋆`, and quadratically. From
`ConvexAnalysis.inexactNewton_tendsto_of_lt_one` and `ConvexAnalysis.inexactNewton_quadratic`. -/
theorem inexactNewton_quadratic_of_lt_one {ρ L C η : ℝ} (hρ : 0 < ρ)
    (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖J y - J xs‖ ≤ L * ‖y - xs‖) (hrs : r xs = 0)
    (hA : (J xs).IsInvertible) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ∃ δ > 0, ∀ (x p : ℕ → E) (η' : ℕ → ℝ), x 0 ∈ ball xs δ → (∀ k, x (k + 1) = x k + p k) →
      (∀ k, η' k ≤ η) → (∀ k, η' k ≤ C * ‖r (x k)‖) →
      (∀ k, ‖r (x k) + J (x k) (p k)‖ ≤ η' k * ‖r (x k)‖) →
      Tendsto x atTop (𝓝 xs) ∧ ∃ K, ∀ᶠ k in atTop, ‖x (k + 1) - xs‖ ≤ K * ‖x k - xs‖ ^ 2 := by
  have hJ : ContinuousAt J xs := by
    refine continuousAt_of_locally_lipschitz hρ |L| fun y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (hL y (mem_ball.2 hy)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  obtain ⟨δ, hδ, h⟩ := inexactNewton_tendsto_of_lt_one (hr xs (mem_ball_self hρ)) hrs hJ hA hη0
    (q := (η + 1) / 2) (by linarith) (by linarith)
  refine ⟨δ, hδ, fun x p η' hx₀ hx hη' hηC hp ↦ ?_⟩
  have hlim := (h x p η' hx₀ hx hη' hp).2
  exact ⟨hlim, inexactNewton_quadratic hρ hr hL hrs hA hx hp (Eventually.of_forall hηC) hlim⟩

end Local

/-! ### The merit function `‖r‖² / 2` and line search methods -/

section Merit

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **The Newton direction is a descent direction for `‖r‖² / 2`** [NW, (11.38)][NW]: if
`J p = -r`, then `⟪J† r, p⟫ = -‖r‖²`; here `J† r` is the gradient of `‖r‖² / 2`
(`ConvexAnalysis.hasGradientAt_norm_sq_div_two`). -/
theorem inner_adjoint_apply_eq_neg_norm_sq_of_apply_eq_neg {A : E →L[ℝ] F} {v : F} {p : E}
    (h : A p = -v) : ⟪A.adjoint v, p⟫_ℝ = -‖v‖ ^ 2 := by
  rw [ContinuousLinearMap.adjoint_inner_left, h, inner_neg_right, real_inner_self_eq_norm_sq]

/-- **Inexact Newton directions are descent directions** [NW, Section 11.2][NW]: if
`‖r + J p‖ ≤ η ‖r‖` (NW's (11.17)), then `⟪J† r, p⟫ ≤ (η - 1) ‖r‖²`, which is negative for
`η < 1` and `r ≠ 0`; from `⟪J† r, p⟫ + ‖r‖² = ⟪r, r + J p⟫` and Cauchy–Schwarz. NW expand
`‖r + J p‖²` instead and obtain the weaker bound `(η² - 1) / 2 ‖r‖²`. -/
theorem inner_adjoint_apply_le_of_norm_add_le {A : E →L[ℝ] F} {v : F} {p : E} {η : ℝ}
    (h : ‖v + A p‖ ≤ η * ‖v‖) : ⟪A.adjoint v, p⟫_ℝ ≤ (η - 1) * ‖v‖ ^ 2 := by
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 : ⟪v, A p⟫_ℝ = ⟪v, v + A p⟫_ℝ - ‖v‖ ^ 2 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have h2 := real_inner_le_norm v (v + A p)
  have h3 := mul_le_mul_of_nonneg_left h (norm_nonneg v)
  rw [h1]
  nlinarith

omit [CompleteSpace E] [CompleteSpace F] in
/-- The length of an inexact Newton step: `γ ‖p‖ ≤ (1 + η) ‖r‖` if `γ ‖z‖ ≤ ‖J z‖` and
`‖r + J p‖ ≤ η ‖r‖`. -/
theorem mul_norm_le_of_norm_add_le {A : E →L[ℝ] F} {v : F} {p : E} {η γ : ℝ}
    (hγ : ∀ z, γ * ‖z‖ ≤ ‖A z‖) (h : ‖v + A p‖ ≤ η * ‖v‖) : γ * ‖p‖ ≤ (1 + η) * ‖v‖ := by
  have h1 := hγ p
  have h2 : ‖A p‖ ≤ ‖v + A p‖ + ‖v‖ := by
    have := norm_sub_le (v + A p) v
    rwa [add_sub_cancel_left] at this
  linarith

/-- **The angle condition for inexact Newton directions** [NW, Section 11.2][NW]: if
`γ ‖z‖ ≤ ‖J z‖`, `‖J‖ ≤ β`, `0 ≤ η ≤ 1` and `‖r + J p‖ ≤ η ‖r‖`, then
`γ (1 - η) ‖J† r‖ ‖p‖ ≤ β (1 + η) (-⟪J† r, p⟫)`, that is `cos θ ≥ (1 - η) / ((1 + η) κ)` with
`κ = β / γ` (`κ (J)` the condition number). This is `1 / κ` for `η = 0`, NW's (11.42) for exact
Newton steps (also `ConvexAnalysis.gaussNewton_angle`, since `J p = -r` gives the Gauss–Newton
equation), and it improves NW's bound `cos θ ≥ (1 - η) / (2 κ)` for inexact Newton steps, which
comes from their weaker descent estimate. -/
theorem inexactNewton_angle {A : E →L[ℝ] F} {v : F} {p : E} {η γ β : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hγ0 : 0 ≤ γ) (hγ : ∀ z, γ * ‖z‖ ≤ ‖A z‖) (hβ : ‖A‖ ≤ β)
    (h : ‖v + A p‖ ≤ η * ‖v‖) :
    γ * (1 - η) * (‖A.adjoint v‖ * ‖p‖) ≤ β * (1 + η) * -⟪A.adjoint v, p⟫_ℝ := by
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have h1 := inner_adjoint_apply_le_of_norm_add_le h
  have h2 := mul_norm_le_of_norm_add_le hγ h
  have h3 : ‖A.adjoint v‖ ≤ β * ‖v‖ := by
    refine (A.adjoint.le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rwa [LinearIsometryEquiv.norm_map]
  have h4 : ‖A.adjoint v‖ * (γ * ‖p‖) ≤ (β * ‖v‖) * ((1 + η) * ‖v‖) :=
    mul_le_mul h3 h2 (by positivity) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 - η)
  have h6 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β * (1 + η))
  nlinarith

variable {r : E → F} {J : E → E →L[ℝ] F} {x p : ℕ → E} {α : ℕ → ℝ} {c₁ c₂ β LJ R₀ : ℝ}
  {N : Set E}

/-- **Zoutendijk's condition for nonlinear equations** [NW, Theorem 11.6][NW]: for a line
search method `x (k + 1) = x k + α k p k` on `f = ‖r‖² / 2` with directions
`⟪J† r, p k⟫ < 0` and steps `α k ≥ 0` satisfying the Wolfe conditions (`0 < c₁`, `c₂ < 1`), if
`J` is the derivative of `r` on a set `N` containing the neighbourhood `S (R₀)` of the level set
`S = {y | ‖r y‖ ≤ ‖r (x 0)‖}`, with `‖J‖ ≤ β` and `J` Lipschitz on `N`, then
`∑ cos² θ k ‖J (x k)† r (x k)‖² < ∞`, written `∑ ⟪J† r, p k⟫² / ‖p k‖² < ∞`. NW assume `J`
Lipschitz and `J`, `r` bounded on a neighbourhood `D` of the level set; their proof needs `∇f`
Lipschitz on `D`, which follows from these bounds when `D` contains a uniform neighbourhood
`S (R₀)` (`ConvexAnalysis.exists_lipschitz_adjoint_apply_thickening`; `r` needs no bound). From
Zoutendijk's theorem `ConvexAnalysis.summable_inner_sq_div_norm_sq_of_wolfeConditions`. -/
theorem summable_inner_adjoint_apply_sq_div_of_wolfeConditions (hR₀ : 0 < R₀)
    (hN : thickening R₀ {y | ‖r y‖ ≤ ‖r (x 0)‖} ⊆ N) (hr : ∀ y ∈ N, HasFDerivAt r (J y) y)
    (hβ : 0 < β) (hJβ : ∀ y ∈ N, ‖J y‖ ≤ β)
    (hJL : ∀ y ∈ N, ∀ z ∈ N, ‖J y - J z‖ ≤ LJ * ‖y - z‖)
    (hx : ∀ k, x (k + 1) = x k + α k • p k) (hα : ∀ k, 0 ≤ α k)
    (hp : ∀ k, ⟪(J (x k)).adjoint (r (x k)), p k⟫_ℝ < 0)
    (hW : ∀ k, WolfeConditions (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y)) c₁ c₂
      (x k) (p k) (α k)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) :
    Summable fun k ↦ ⟪(J (x k)).adjoint (r (x k)), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2 := by
  obtain ⟨L, hL⟩ := exists_lipschitz_adjoint_apply_thickening hR₀ hN hr hβ hJβ hJL
    (c := ‖r (x 0)‖) fun y hy ↦ hy
  have hS : {y | ‖r y‖ ≤ ‖r (x 0)‖} ⊆ thickening (R₀ / 2) {y | ‖r y‖ ≤ ‖r (x 0)‖} :=
    self_subset_thickening (by positivity) _
  exact summable_inner_sq_div_norm_sq_of_wolfeConditions (f := fun y ↦ ‖r y‖ ^ 2 / 2)
    (f' := fun y ↦ (J y).adjoint (r y)) hx hα hp hW hc₁ hc₂
    (fun y z hy hz ↦
      hL y (hS (norm_sq_div_two_le_iff.1 hy)) z (hS (norm_sq_div_two_le_iff.1 hz)))
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩

/-- **Global convergence of line search Newton and inexact Newton methods for nonlinear
equations** ([NW, Theorem 11.6][NW] and the discussion after it, Algorithm 11.4 without
regularization): for steps with `‖r (x k) + J (x k) (p k)‖ ≤ η ‖r (x k)‖` (`0 ≤ η < 1`;
`η = 0` is Newton's method (11.37)), Wolfe steps on `‖r‖² / 2` and the hypotheses of
`ConvexAnalysis.summable_inner_adjoint_apply_sq_div_of_wolfeConditions`, if
`γ ‖z‖ ≤ ‖J (x k) z‖` at the iterates (`γ > 0`, NW: `‖J (x k)⁻¹‖` bounded), then
`∑ ‖r (x k)‖² < ∞`, so `r (x k) → 0`. The iterates may reach a root, after which they stay. -/
theorem inexactNewton_summable_and_tendsto_of_wolfeConditions {η γ : ℝ} (hR₀ : 0 < R₀)
    (hN : thickening R₀ {y | ‖r y‖ ≤ ‖r (x 0)‖} ⊆ N) (hr : ∀ y ∈ N, HasFDerivAt r (J y) y)
    (hβ : 0 < β) (hJβ : ∀ y ∈ N, ‖J y‖ ≤ β)
    (hJL : ∀ y ∈ N, ∀ z ∈ N, ‖J y - J z‖ ≤ LJ * ‖y - z‖)
    (hx : ∀ k, x (k + 1) = x k + α k • p k) (hα : ∀ k, 0 ≤ α k)
    (hp : ∀ k, ‖r (x k) + J (x k) (p k)‖ ≤ η * ‖r (x k)‖) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hγ : 0 < γ) (hJγ : ∀ k z, γ * ‖z‖ ≤ ‖J (x k) z‖)
    (hW : ∀ k, WolfeConditions (fun y ↦ ‖r y‖ ^ 2 / 2) (fun y ↦ (J y).adjoint (r y)) c₁ c₂
      (x k) (p k) (α k)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) :
    (Summable fun k ↦ ‖r (x k)‖ ^ 2) ∧ Tendsto (fun k ↦ r (x k)) atTop (𝓝 0) := by
  have hplen := fun k ↦ mul_norm_le_of_norm_add_le (hJγ k) (hp k)
  by_cases h0 : ∃ k₀, r (x k₀) = 0
  · obtain ⟨k₀, hk₀⟩ := h0
    have hstay : ∀ k, k₀ ≤ k → r (x k) = 0 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hk₀
      | succ k _ ih =>
        have h1 := hplen k
        rw [ih, norm_zero, mul_zero] at h1
        have hpk : p k = 0 := norm_le_zero_iff.1 (by nlinarith [norm_nonneg (p k)])
        rw [hx k, hpk, smul_zero, add_zero, ih]
    refine ⟨(summable_nat_add_iff k₀).1 ?_, tendsto_const_nhds.congr' ?_⟩
    · simp only [hstay _ (Nat.le_add_left k₀ _), norm_zero]
      norm_num
    · filter_upwards [eventually_ge_atTop k₀] with k hk
      exact (hstay k hk).symm
  push Not at h0
  have hrpos : ∀ k, 0 < ‖r (x k)‖ := fun k ↦ norm_pos_iff.2 (h0 k)
  have hinner := fun k ↦ inner_adjoint_apply_le_of_norm_add_le (hp k)
  have hneg : ∀ k, ⟪(J (x k)).adjoint (r (x k)), p k⟫_ℝ < 0 := fun k ↦ by
    have : (η - 1) * ‖r (x k)‖ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by have := hrpos k; positivity)
    exact (hinner k).trans_lt this
  have hs := summable_inner_adjoint_apply_sq_div_of_wolfeConditions hR₀ hN hr hβ hJβ hJL hx hα
    hneg hW hc₁ hc₂
  set C := γ ^ 2 * (1 - η) ^ 2 / 4
  have hC : 0 < C := by
    have : 0 < 1 - η := by linarith
    positivity
  have hbound : ∀ k, C * ‖r (x k)‖ ^ 2 ≤
      ⟪(J (x k)).adjoint (r (x k)), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2 := fun k ↦ by
    have hpk : p k ≠ 0 := by
      rintro h
      have := hneg k
      rw [h, inner_zero_right] at this
      exact lt_irrefl 0 this
    have hpn : 0 < ‖p k‖ ^ 2 := by positivity
    rw [le_div_iff₀ hpn]
    set g := ⟪(J (x k)).adjoint (r (x k)), p k⟫_ℝ
    set ρ := ‖r (x k)‖
    have h1 : γ ^ 2 * ‖p k‖ ^ 2 ≤ (1 + η) ^ 2 * ρ ^ 2 := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hplen k) 2
    have h2 : (1 - η ^ 2) / 2 * ρ ^ 2 ≤ -g := by
      nlinarith [hinner k, mul_nonneg (sq_nonneg (1 - η)) (sq_nonneg ρ)]
    have h3 : ((1 - η ^ 2) / 2 * ρ ^ 2) ^ 2 ≤ g ^ 2 := by
      have h4 : 0 ≤ (1 - η ^ 2) / 2 * ρ ^ 2 := by
        have : 0 ≤ 1 - η ^ 2 := by nlinarith
        positivity
      nlinarith
    have h5 : C * ρ ^ 2 * ‖p k‖ ^ 2 ≤ (1 - η) ^ 2 / 4 * ρ ^ 2 * ((1 + η) ^ 2 * ρ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 - η) ^ 2 / 4 * ρ ^ 2)
      simp only [C]
      nlinarith
    nlinarith
  have hsr : Summable fun k ↦ ‖r (x k)‖ ^ 2 := by
    refine ((hs.mul_left C⁻¹)).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    rw [← div_eq_inv_mul, le_div_iff₀ hC, mul_comm]
    exact hbound k
  exact ⟨hsr, tendsto_zero_of_summable_norm_sq hsr⟩

end Merit

end ConvexAnalysis
