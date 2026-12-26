/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ConvergenceRates
public import ConvexAnalysis.NonlinearEquations
public import ConvexAnalysis.Broyden
public import ConvexAnalysis.QuasiNewtonSuperlinear
public import ConvexAnalysis.SQP
public import ConvexAnalysis.ActiveSetIdentification
public import ConvexAnalysis.ConjugateGradient
public import ConvexAnalysis.IntervalNewton
public import ConvexAnalysis.DampedNewton
public import ConvexAnalysis.KLRates

/-!
# Rates of convergence of the local methods of the library

The local convergence theorems of the library state their rates in explicit forms (`=o`,
`‖x (k + 1) - x⋆‖ ≤ C ‖x k - x⋆‖ ^ 2`, `‖x k - x⋆‖ ≤ q ^ k ‖x 0 - x⋆‖`, …). This file restates
them in the vocabulary of `ConvergenceRates.lean`, as short corollaries; the original statements
keep their explicit constants.

## Main statements

* Newton's method: `ConvexAnalysis.newtonSeq_convergesQQuadratically` and
  `ConvexAnalysis.newtonSeq_convergesQQuadratically_gradient` [NW, Theorem 3.5][NW];
  `ConvexAnalysis.exists_forall_newtonSeq_convergesQQuadratically` and
  `ConvexAnalysis.exists_forall_newtonSeq_convergesQSuperlinearly` [NW, Theorem 11.2][NW];
  `ConvexAnalysis.newtonSeq_convergesQQuadratically_of_mem_closedBall` (the affine covariant local
  theorem of `Kantorovich.lean`).
* The Newton–Kantorovich theorem: `ConvexAnalysis.newton_kantorovich_convergesRLinearly`, R-linear
  with factor `1/2`, R-quadratic for `β L η < 1/2`
  [Ortega–Rheinboldt, Theorem 12.6.2][OrtegaRheinboldt1970].
* Inexact Newton methods [NW, Theorem 11.3][NW]: `ConvexAnalysis.inexactNewton_convergesQLinearly`,
  `ConvexAnalysis.inexactNewton_convergesQSuperlinearly`,
  `ConvexAnalysis.inexactNewton_convergesQQuadratically`; for every forcing bound `η < 1`
  ([Dembo–Eisenstat–Steihaug][DemboEisenstatSteihaug1982]),
  `ConvexAnalysis.inexactNewton_convergesQLinearly_of_lt_one`: Q-linear in the norm `‖J x⋆ ·‖`,
  hence R-linear in the norm of the space.
* Broyden's method: `ConvexAnalysis.broyden_exists_convergesQSuperlinearly` [NW, Theorem 11.5][NW].
* BFGS: `ConvexAnalysis.bfgs_convergesQSuperlinearly` [NW, Theorem 6.6][NW] (with the hypotheses of
  `ConvexAnalysis.bfgs_isLittleO_sub`).
* SQP: `ConvexAnalysis.sqp_convergesQQuadratically` [NW, Theorem 18.4][NW]; with inequality
  constraints `ConvexAnalysis.IsKKTPoint.sqp_convergesQQuadratically_of_strictComplementarity`.
* The damped Newton method [BV, Section 9.5.3][BV]: R-quadratic convergence of the gradients,
  `ConvexAnalysis.IsDampedNewtonRun.convergesRQuadratically_gradient`, of the values,
  `ConvexAnalysis.IsDampedNewtonRun.convergesRQuadratically_sub_iInf`, and of the iterates,
  `ConvexAnalysis.IsDampedNewtonRun.convergesRQuadratically`.
* Conjugate gradients: `ConvexAnalysis.IsCGRun.convergesRLinearly_zero`, R-linear convergence with
  factor `0` of the errors in the `A`-norm on a finite-dimensional space.
* Interval Newton: `ConvexAnalysis.intervalNewton_convergesQQuadratically_diam` (the diameters) and
  `ConvexAnalysis.intervalNewton_convergesRQuadratically` (any points of the boxes).
* Steepest descent with exact line searches:
  `ConvexAnalysis.steepestDescent_exact_convergesQLinearly`, Q-linear convergence of the values
  [NW, Theorem 3.4][NW].
* Descent methods under a Kurdyka–Łojasiewicz exponent `θ` at the limit (`KLRates.lean`; proximal
  point method, proximal gradient method, PALM): for `θ ≤ 1 / 2` Q-linear convergence of the values,
  `ConvexAnalysis.IsDescentSeqTo.convergesQLinearly_apply`, and R-linear convergence of the
  iterates, `ConvexAnalysis.IsDescentSeqTo.convergesRLinearly`; for `0 < θ < 1 / 2` Q-order
  `1 / (2 θ)` of both, `ConvexAnalysis.IsDescentSeqTo.convergesWithQOrder_apply` and
  `ConvexAnalysis.IsDescentSeqTo.convergesWithQOrder`.

## Implementation notes

* The superlinear theorems of the library are already statements in the vocabulary, since
  `ConvexAnalysis.ConvergesQSuperlinearly x x⋆` is by definition
  `(fun k ↦ x (k + 1) - x⋆) =o[atTop] fun k ↦ x k - x⋆`; the corollaries for them only show this.
  The other superlinear theorems (`ConvexAnalysis.isLittleO_sub_of_newton`,
  `ConvexAnalysis.isLittleO_sub_of_eventually_eq_add`,
  `ConvexAnalysis.isLittleO_sub_iff_dennisMore`,
  `ConvexAnalysis.broyden_superlinear`, the variants of `ConvexAnalysis.bfgs_isLittleO_sub` and
  `ConvexAnalysis.sqp_isLittleO_sub_iff_nullSpaceProj`) are used in the same way.
* The conjugate gradient method on a finite-dimensional space terminates
  (`ConvexAnalysis.IsCGRun.apply_eq_of_finrank_le`), so its errors converge R-linearly with
  factor `0` and every R-rate holds. The Chebyshev bound [NW, (5.36)][NW] has a factor that does
  not depend on the dimension, but as a rate predicate it would say less than termination; its
  content lives only in the explicit estimate `ConvexAnalysis.IsCGRun.inner_sub_le_chebyshev`.
* Rates of first-order methods for function values (`O(1 / k)`, `O(1 / k²)`) and the sublinear
  regime of `KLRates.lean` are not covered: their content is the explicit constant.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Theorems 3.4,
  3.5, 6.6, 11.2, 11.3, 11.5, 18.4 and (5.36).
* [J. M. Ortega, W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*][OrtegaRheinboldt1970], Academic Press, 1970, Theorem 12.6.2.
* [S. Boyd, L. Vandenberghe, *Convex Optimization*][BV], Cambridge University Press, 2004,
  Section 9.5.3.
* [J. F. Traub, H. Woźniakowski, *Convergence and complexity of Newton iteration for operator
  equations*][TW], J. ACM 26 (1979), 250–258, Theorem 2.1.
* [R. S. Dembo, S. C. Eisenstat, T. Steihaug, *Inexact Newton methods*][DemboEisenstatSteihaug1982],
  SIAM J. Numer. Anal. 19 (1982), 400–408.

## Tags

rate of convergence, Newton's method, inexact Newton method, Newton–Kantorovich theorem, Broyden's
method, BFGS, SQP, conjugate gradient method, interval Newton method, steepest descent,
Kurdyka–Łojasiewicz exponent
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### Newton's method -/

section Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f' : E → E} {A : E → E →L[ℝ] E} {xs x₀ : E} {ρ β L : ℝ}

/-- **Newton's method converges Q-quadratically** [NW, Theorem 3.5][NW], under the hypotheses of
`ConvexAnalysis.norm_newtonSeq_succ_sub_le_mul_sq`. -/
theorem newtonSeq_convergesQQuadratically (hfs : f' xs = 0) (hA : (A xs).IsInvertible)
    (hβ : ‖(A xs).inverse‖ ≤ β) (hL0 : 0 ≤ L)
    (hf : ∀ x ∈ closedBall xs ρ, HasFDerivWithinAt f' (A x) (closedBall xs ρ) x)
    (hL : ∀ x ∈ closedBall xs ρ, ∀ y ∈ closedBall xs ρ, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hρ : β * L * ρ ≤ 1 / 2) (hx₀ : x₀ ∈ closedBall xs ρ) :
    ConvergesQQuadratically (newtonSeq f' A x₀) xs :=
  ⟨tendsto_newtonSeq_of_mul_le_half hfs hA hβ hL0 hf hL hρ hx₀, β * L,
    Eventually.of_forall (norm_newtonSeq_succ_sub_le_mul_sq hfs hA hβ hL0 hf hL hρ hx₀)⟩

/-- **The gradients converge Q-quadratically to `0`** [NW, Theorem 3.5 (iii)][NW], under the
hypotheses of `ConvexAnalysis.norm_apply_newtonSeq_succ_le`. -/
theorem newtonSeq_convergesQQuadratically_gradient (hfs : f' xs = 0) (hA : (A xs).IsInvertible)
    (hβ : ‖(A xs).inverse‖ ≤ β) (hL0 : 0 ≤ L)
    (hf : ∀ x ∈ closedBall xs ρ, HasFDerivWithinAt f' (A x) (closedBall xs ρ) x)
    (hL : ∀ x ∈ closedBall xs ρ, ∀ y ∈ closedBall xs ρ, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hρ : β * L * ρ ≤ 1 / 2) (hx₀ : x₀ ∈ closedBall xs ρ) :
    ConvergesQQuadratically (fun k ↦ f' (newtonSeq f' A x₀ k)) 0 := by
  have hlim := tendsto_newtonSeq_of_mul_le_half hfs hA hβ hL0 hf hL hρ hx₀
  have hmem k := (newtonSeq_mem_closedBall_and_isInvertible hfs hA hβ hL0 hf hL hρ hx₀ k).1
  have hxs : xs ∈ closedBall xs ρ := mem_closedBall_self (dist_nonneg.trans hx₀)
  have hc : ContinuousWithinAt f' (closedBall xs ρ) xs := (hf xs hxs).continuousWithinAt
  refine ⟨?_, 2 * L * β ^ 2, Eventually.of_forall fun k ↦ ?_⟩
  · have := hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hmem⟩)
    rwa [hfs] at this
  · simpa using norm_apply_newtonSeq_succ_le hfs hA hβ hL0 hf hL hρ hx₀ k

/-- **Local Q-quadratic convergence of Newton's method** [NW, Theorem 11.2][NW]: from every point
of a ball around a regular zero with a Lipschitz derivative, as in
`ConvexAnalysis.exists_forall_newtonSeq_quadratic`. -/
theorem exists_forall_newtonSeq_convergesQQuadratically {r : ℝ} (hr : 0 < r) (hfs : f' xs = 0)
    (hA : (A xs).IsInvertible)
    (hf : ∀ x ∈ closedBall xs r, HasFDerivWithinAt f' (A x) (closedBall xs r) x)
    (hL : ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r, ‖A x - A y‖ ≤ L * ‖x - y‖) :
    ∃ ρ > 0, ρ ≤ r ∧ ∀ x₀ ∈ closedBall xs ρ, ConvergesQQuadratically (newtonSeq f' A x₀) xs := by
  obtain ⟨ρ, hρ, hρr, C, h⟩ := exists_forall_newtonSeq_quadratic hr hfs hA hf hL
  exact ⟨ρ, hρ, hρr, fun x₀ hx₀ ↦
    ⟨(h x₀ hx₀).1, C, Eventually.of_forall fun k ↦ ((h x₀ hx₀).2 k).2.2⟩⟩

omit [CompleteSpace E] in
/-- **Local Q-superlinear convergence of Newton's method for equations** [NW, Theorem 11.2][NW],
with a derivative continuous at the zero, as in
`ConvexAnalysis.exists_forall_newtonSeq_superlinear`. -/
theorem exists_forall_newtonSeq_convergesQSuperlinearly [CompleteSpace E] {r : E → E}
    {J : E → E →L[ℝ] E} (hr : HasFDerivAt r (J xs) xs) (hrs : r xs = 0) (hJ : ContinuousAt J xs)
    (hA : (J xs).IsInvertible) :
    ∃ δ > 0, ∀ x₀ ∈ ball xs δ, ConvergesQSuperlinearly (newtonSeq r J x₀) xs := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_newtonSeq_superlinear hr hrs hJ hA
  exact ⟨δ, hδ, fun x₀ hx₀ ↦ (h x₀ hx₀).2.2⟩

end Newton

/-! ### The Newton–Kantorovich theorem and the affine covariant local theorem -/

section Kantorovich

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {F' : E → E →L[ℝ] G} {x₀ : E} {D : Set E}
  {η : ℝ}

/-- **The Newton–Kantorovich iterates converge R-linearly with factor `1/2`, and R-quadratically
if `β L η < 1/2`** [Ortega–Rheinboldt, Theorem 12.6.2][OrtegaRheinboldt1970]: under the
hypotheses of `ConvexAnalysis.newton_kantorovich`, from its error bound
`‖x' - x k‖ ≤ 2 (2 h) ^ (2 ^ k - 1) η / 2 ^ k`, `h = β L η`. -/
theorem newton_kantorovich_convergesRLinearly {β L : ℝ} (hA : (F' x₀).IsInvertible)
    (hβ : ‖(F' x₀).inverse‖ ≤ β) (hη : ‖(F' x₀).inverse (F x₀)‖ ≤ η) (hL₀ : 0 ≤ L)
    (hh : β * L * η ≤ 1 / 2) (hD : closedBall x₀ (kantorovichRadius (β * L) η) ⊆ D)
    (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ‖F' x - F' y‖ ≤ L * ‖x - y‖) :
    ∃ x', F x' = 0 ∧ ConvergesRLinearly (1 / 2) (newtonSeq F F' x₀) x' ∧
      (β * L * η < 1 / 2 → ConvergesRQuadratically (newtonSeq F F' x₀) x') := by
  obtain ⟨x', hx', -, -, -, -, -, hb, -⟩ := newton_kantorovich hA hβ hη hL₀ hh hD hF hL
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hh0 : 0 ≤ 2 * (β * L * η) := by positivity
  have hb' : ∀ k, ‖newtonSeq F F' x₀ k - x'‖ ≤ 2 * η * (2 * (β * L * η)) ^ (2 ^ k - 1) := by
    intro k
    rw [norm_sub_rev]
    refine (hb k).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ 2 * η * (2 * (β * L * η)) ^ (2 ^ k - 1) := by positivity
    nlinarith
  refine ⟨x', hx', ⟨by norm_num, 2 * η, Eventually.of_forall fun k ↦ ?_⟩, fun hlt ↦ ?_⟩
  · refine (norm_sub_rev (newtonSeq F F' x₀ k) x' ▸ hb k).trans ?_
    have e : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
    have h1 : (2 * (β * L * η)) ^ (2 ^ k - 1) ≤ 1 := pow_le_one₀ hh0 (by linarith)
    rw [div_le_iff₀ (by positivity), mul_assoc (2 * η), e, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left h1 hη0]
  · refine convergesRQuadratically_of_forall_le (K := 1) (C := 2 * η) hh0 (by linarith)
      fun j ↦ (hb' (1 + j)).trans ?_
    have hexp : 2 ^ j ≤ 2 ^ (1 + j) - 1 := by
      rw [pow_add, pow_one]
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0 (by linarith) hexp) (by positivity)

variable {xs : E} {ρ ω : ℝ}

/-- **Local Q-quadratic convergence of Newton's method in affine covariant form**
([TW, Theorem 2.1][TW]), under the hypotheses of
`ConvexAnalysis.norm_newtonSeq_succ_sub_le_of_mem_closedBall`: `ω ‖x k - x⋆‖ ≤ ω ρ < 2 / 3` turns
the bound `ω e ^ 2 / (2 (1 - ω e))` into `3 ω / 2 · e ^ 2`. -/
theorem newtonSeq_convergesQQuadratically_of_mem_closedBall (hFs : F xs = 0)
    (hA : (F' xs).IsInvertible) (hω : 0 ≤ ω) (hD : closedBall xs ρ ⊆ D)
    (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ‖(F' xs).inverse ∘L (F' x - F' y)‖ ≤ ω * ‖x - y‖)
    (hρ : ω * ρ < 2 / 3) (hx₀ : x₀ ∈ closedBall xs ρ) :
    ConvergesQQuadratically (newtonSeq F F' x₀) xs := by
  refine ⟨tendsto_newtonSeq_of_mem_closedBall hFs hA hω hD hF hL hρ hx₀, 3 * ω / 2,
    Eventually.of_forall fun k ↦ ?_⟩
  have hmem := newtonSeq_mem_closedBall_of_mem_closedBall hFs hA hω hD hF hL hρ hx₀ k
  refine (norm_newtonSeq_succ_sub_le_of_mem_closedBall hFs hA hω hD hF hL hρ hx₀ k).trans ?_
  set e := ‖newtonSeq F F' x₀ k - xs‖
  have he : e ≤ ρ := mem_closedBall_iff_norm.1 hmem
  have hωe : ω * e ≤ ω * ρ := mul_le_mul_of_nonneg_left he hω
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ ω * e ^ 2 := by positivity
  nlinarith

end Kantorovich

/-! ### Inexact Newton methods -/

section InexactNewton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {r : E → E} {J : E → E →L[ℝ] E} {xs : E}

/-- **Local Q-linear convergence of inexact Newton methods** [NW, Theorem 11.3 (i)][NW]: with the
hypotheses of `ConvexAnalysis.inexactNewton_tendsto`, every run from the ball converges
Q-linearly with factor `q`. -/
theorem inexactNewton_convergesQLinearly (hr : HasFDerivAt r (J xs) xs) (hrs : r xs = 0)
    (hJ : ContinuousAt J xs) (hA : (J xs).IsInvertible) {η q : ℝ} (hη : 0 ≤ η)
    (hq : ‖(J xs).inverse‖ * ‖J xs‖ * η < q) (hq1 : q < 1) :
    ∃ δ > 0, ∀ (x p : ℕ → E) (η' : ℕ → ℝ), x 0 ∈ ball xs δ → (∀ k, x (k + 1) = x k + p k) →
      (∀ k, η' k ≤ η) → (∀ k, ‖r (x k) + J (x k) (p k)‖ ≤ η' k * ‖r (x k)‖) →
      ConvergesQLinearly q x xs := by
  obtain ⟨δ, hδ, h⟩ := inexactNewton_tendsto hr hrs hJ hA hη hq hq1
  exact ⟨δ, hδ, fun x p η' hx₀ hx hη' hp ↦
    ⟨hq1, Eventually.of_forall fun k ↦ ((h x p η' hx₀ hx hη' hp).1 k).2.1⟩⟩

/-- **Q-superlinear convergence of inexact Newton methods for forcing terms `η k → 0`**
[NW, Theorem 11.3 (ii)][NW]: `ConvexAnalysis.inexactNewton_isLittleO`. -/
theorem inexactNewton_convergesQSuperlinearly (hr : HasFDerivAt r (J xs) xs) (hrs : r xs = 0)
    (hJ : ContinuousAt J xs) (hA : (J xs).IsInvertible) {x p : ℕ → E} {η : ℕ → ℝ}
    (hx : ∀ k, x (k + 1) = x k + p k) (hp : ∀ k, ‖r (x k) + J (x k) (p k)‖ ≤ η k * ‖r (x k)‖)
    (hlim : Tendsto x atTop (𝓝 xs)) (hη : Tendsto η atTop (𝓝 0)) :
    ConvergesQSuperlinearly x xs :=
  inexactNewton_isLittleO hr hrs hJ hA hx hp hlim hη

/-- **Q-quadratic convergence of inexact Newton methods for `η k = O(‖r (x k)‖)`**
[NW, Theorem 11.3 (iii)][NW], along convergent runs: `ConvexAnalysis.inexactNewton_quadratic`. -/
theorem inexactNewton_convergesQQuadratically {ρ L C : ℝ} (hρ : 0 < ρ)
    (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖J y - J xs‖ ≤ L * ‖y - xs‖) (hrs : r xs = 0)
    (hA : (J xs).IsInvertible) {x p : ℕ → E} {η : ℕ → ℝ} (hx : ∀ k, x (k + 1) = x k + p k)
    (hp : ∀ k, ‖r (x k) + J (x k) (p k)‖ ≤ η k * ‖r (x k)‖)
    (hη : ∀ᶠ k in atTop, η k ≤ C * ‖r (x k)‖) (hlim : Tendsto x atTop (𝓝 xs)) :
    ConvergesQQuadratically x xs :=
  ⟨hlim, inexactNewton_quadratic hρ hr hL hrs hA hx hp hη hlim⟩

/-- **Inexact Newton methods converge for every forcing bound `η < 1`**
([Dembo–Eisenstat–Steihaug][DemboEisenstatSteihaug1982]): under the hypotheses of
`ConvexAnalysis.inexactNewton_tendsto_of_lt_one`, every run from the ball converges Q-linearly with
factor `q` in the norm `‖J x⋆ ·‖` (that is, `J x⋆ (x k)` converges Q-linearly to `J x⋆ x⋆`), and
hence R-linearly with factor `q` in the norm of `E`, although in that norm it need not converge
Q-linearly with factor `q`. -/
theorem inexactNewton_convergesQLinearly_of_lt_one (hr : HasFDerivAt r (J xs) xs)
    (hrs : r xs = 0) (hJ : ContinuousAt J xs) (hA : (J xs).IsInvertible) {η q : ℝ} (hη : 0 ≤ η)
    (hq : η < q) (hq1 : q < 1) :
    ∃ δ > 0, ∀ (x p : ℕ → E) (η' : ℕ → ℝ), x 0 ∈ ball xs δ → (∀ k, x (k + 1) = x k + p k) →
      (∀ k, η' k ≤ η) → (∀ k, ‖r (x k) + J (x k) (p k)‖ ≤ η' k * ‖r (x k)‖) →
      ConvergesQLinearly q (fun k ↦ J xs (x k)) (J xs xs) ∧ ConvergesRLinearly q x xs := by
  obtain ⟨δ, hδ, h⟩ := inexactNewton_tendsto_of_lt_one hr hrs hJ hA hη hq hq1
  refine ⟨δ, hδ, fun x p η' hx₀ hx hη' hp ↦ ?_⟩
  have hQ : ConvergesQLinearly q (fun k ↦ J xs (x k)) (J xs xs) :=
    ⟨hq1, Eventually.of_forall fun k ↦ by
      simpa only [← map_sub] using ((h x p η' hx₀ hx hη' hp).1 k).1⟩
  refine ⟨hQ, hQ.convergesRLinearly.of_norm_le_mul (K := ‖(J xs).inverse‖)
    (Eventually.of_forall fun k ↦ ?_)⟩
  have := (J xs).inverse.le_opNorm (J xs (x k - xs))
  rwa [hA.inverse_apply_self, map_sub] at this

end InexactNewton

/-! ### Quasi-Newton methods -/

section QuasiNewton

/-- **Local Q-superlinear convergence of Broyden's method** [NW, Theorem 11.5][NW]:
`ConvexAnalysis.broyden_exists_superlinear`. -/
theorem broyden_exists_convergesQSuperlinearly {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : E → E} {J : E → E →L[ℝ] E} {xs : E}
    {ρ L : ℝ} (hρ : 0 < ρ) (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖J y - J xs‖ ≤ L * ‖y - xs‖) (hrs : r xs = 0)
    (hA : (J xs).IsInvertible) :
    ∃ ε > 0, ∃ δ > 0, ∀ (x : ℕ → E) (B : ℕ → E →L[ℝ] E),
      (∀ k, x (k + 1) = x k - (B k).inverse (r (x k))) →
      (∀ k, B (k + 1) = goodBroydenUpdate (B k) (x (k + 1) - x k) (r (x (k + 1)) - r (x k))) →
      ‖x 0 - xs‖ ≤ δ → ‖B 0 - J xs‖ ≤ ε → ConvergesQSuperlinearly x xs := by
  obtain ⟨ε, hε, δ, hδ, h⟩ := broyden_exists_superlinear hρ hr hL hrs hA
  exact ⟨ε, hε, δ, hδ, fun x B hx hB hx₀ hB₀ ↦ (h x B hx hB hx₀ hB₀).2.2⟩

/-- **Q-superlinear convergence of BFGS** [NW, Theorem 6.6][NW], under the hypotheses of
`ConvexAnalysis.bfgs_isLittleO_sub` (unit steps whenever they are Wolfe steps,
`∑ ‖x k - x⋆‖² < ∞`). -/
theorem bfgs_convergesQSuperlinearly {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {f' : E → E} {Hs : E → E →L[ℝ] E} {xs : E}
    {ρ L μ c₁ c₂ : ℝ} {x p : ℕ → E} {α : ℕ → ℝ} {B : ℕ → E →L[ℝ] E} (hρ : 0 < ρ)
    (hf : ∀ y ∈ ball xs ρ, HasGradientAt f (f' y) y)
    (hHs : ∀ y ∈ ball xs ρ, HasFDerivAt f' (Hs y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖Hs y - Hs xs‖ ≤ L * ‖y - xs‖) (hμ : 0 < μ)
    (hGμ : ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪Hs xs z, z⟫_ℝ) (hxs : f' xs = 0)
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ)
    (hB : ∀ k, B (k + 1) = bfgsUpdate (B k) (x (k + 1) - x k) (f' (x (k + 1)) - f' (x k)))
    (hp : ∀ k, B k (p k) = -f' (x k)) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hα : ∀ k, 0 < α k) (hW : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (p k) (α k))
    (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ < 1 / 2) (hc₂0 : 0 < c₂) (hc₂ : c₂ < 1)
    (hone : ∀ᶠ k in atTop, WolfeConditions f f' c₁ c₂ (x k) (p k) 1 → α k = 1)
    (hsum : Summable fun k ↦ ‖x k - xs‖ ^ 2) : ConvergesQSuperlinearly x xs :=
  (bfgs_isLittleO_sub hρ hf hHs hL hμ hGμ hxs hB0 hB0pd hB hp hx hα hW hc₁0 hc₁ hc₂0 hc₂ hone
    hsum).2

end QuasiNewton

/-! ### SQP -/

section SQP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H}
  {Hf : H → H →L[ℝ] H} {Hc : ι → H → H →L[ℝ] H} {xs : H} {lams : ι → ℝ} {r L : ℝ}

/-- **Local Q-quadratic convergence of the Newton–KKT iteration** [NW, Theorem 18.4][NW], under
the hypotheses of `ConvexAnalysis.sqp_quadratic`: every run from a ball around the KKT point
converges Q-quadratically in the primal–dual variables. -/
theorem sqp_convergesQQuadratically (hr : 0 < r)
    (hf : ∀ x ∈ closedBall xs r, HasFDerivAt f' (Hf x) x)
    (hc : ∀ i, ∀ x ∈ closedBall xs r, HasGradientAt (c i) (c' i x) x)
    (hc' : ∀ i, ∀ x ∈ closedBall xs r, HasFDerivAt (c' i) (Hc i x) x)
    (hLf : ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r, ‖Hf x - Hf y‖ ≤ L * ‖x - y‖)
    (hLc : ∀ i, ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r,
      ‖Hc i x - Hc i y‖ ≤ L * ‖x - y‖)
    (hstat : f' xs = ∑ i, lams i • c' i xs) (hfeas : ∀ i, c i xs = 0)
    (hK : (kktMatrix (Hf xs - ∑ i, lams i • Hc i xs) fun i ↦ c' i xs).IsInvertible) :
    ∃ ρ > 0, ρ ≤ r ∧ ∀ (x : ℕ → H) (lam : ℕ → ι → ℝ), (x 0, lam 0) ∈ closedBall (xs, lams) ρ →
      (∀ k, kktMatrix (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c' i (x k))
        (x (k + 1) - x k, lam (k + 1)) = (-f' (x k), fun i ↦ -c i (x k))) →
      ConvergesQQuadratically (fun k ↦ (x k, lam k)) (xs, lams) := by
  obtain ⟨ρ, hρ, hρr, C, -, h⟩ := sqp_quadratic hr hf hc hc' hLf hLc hstat hfeas hK
  exact ⟨ρ, hρ, hρr, fun x lam h0 hrun ↦
    ⟨(h x lam h0 hrun).1, C, Eventually.of_forall fun k ↦ ((h x lam h0 hrun).2 k).2⟩⟩

/-- **Local Q-quadratic convergence of the SQP method with inequality constraints**, under the
hypotheses of `ConvexAnalysis.IsKKTPoint.sqp_quadratic_of_strictComplementarity`: every run that
starts near `(x⋆, λ⋆)` with steps at most `δ` converges Q-quadratically in the primal–dual
variables. -/
theorem IsKKTPoint.sqp_convergesQQuadratically_of_strictComplementarity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H] {E : Set ι} {f : H → ℝ}
    {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {Hf : H → H →L[ℝ] H} {Hc : ι → H → H →L[ℝ] H}
    {xs : H} (hKKT : IsKKTPoint E f c xs lams)
    (hLICQ : LICQAt E c xs) (hsc : ∀ i ∉ E, c i xs = 0 → 0 < lams i)
    (hsosc : ∀ w ∈ criticalCone E c xs lams, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hf : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (Hf y) y)
    (hLf : (fun y ↦ Hf y - Hf xs) =O[𝓝 xs] fun y ↦ y - xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, ∀ᶠ y in 𝓝 xs, HasFDerivAt (c' i) (Hc i y) y)
    (hLc : ∀ i, (fun y ↦ Hc i y - Hc i xs) =O[𝓝 xs] fun y ↦ y - xs) :
    ∃ ρ > 0, ∃ δ > 0, ∀ (x : ℕ → H) (lam : ℕ → ι → ℝ), (x 0, lam 0) ∈ closedBall (xs, lams) ρ →
      (∀ k, ‖x (k + 1) - x k‖ ≤ δ ∧
        IsSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c i (x k))
          (fun i ↦ c' i (x k)) (x (k + 1) - x k) (lam (k + 1))) →
      ConvergesQQuadratically (fun k ↦ (x k, lam k)) (xs, lams) := by
  obtain ⟨ρ, hρ, δ, hδ, C, -, h⟩ := hKKT.sqp_quadratic_of_strictComplementarity hLICQ hsc hsosc hfg
    hf hLf hcg hc' hLc
  exact ⟨ρ, hρ, δ, hδ, fun x lam h0 hrun ↦
    ⟨(h x lam h0 hrun).1, C, .of_forall fun k ↦ ((h x lam h0 hrun).2 k).1⟩⟩

end SQP

/-! ### The damped Newton method -/

section DampedNewton

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H} {A : H → H →L[ℝ] H} {α β M L m : ℝ} {x p : ℕ → H} {t : ℕ → ℝ}

/-- **The gradients of the damped Newton method converge R-quadratically to `0`**
[BV, Section 9.5.3][BV], under the hypotheses of
`ConvexAnalysis.IsDampedNewtonRun.exists_quadratic`: from the quadratically convergent phase on,
`‖∇f (x (k₀ + j))‖ ≤ 2 m² / L · (1/2) ^ 2 ^ j`. -/
theorem IsDampedNewtonRun.convergesRQuadratically_gradient
    (hrun : IsDampedNewtonRun f f' A α β x p t)
    (hα0 : 0 < α) (hα : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hf : ∀ x, HasGradientAt f (f' x) x) (hA : ∀ x, HasFDerivAt f' (A x) x)
    (hM : ∀ x y, ‖f' x - f' y‖ ≤ M * ‖x - y‖) (hL0 : 0 < L)
    (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) {S : Set H} (hS : Convex ℝ S)
    (hSf : {y | f y ≤ f (x 0)} ⊆ S) (hm0 : 0 < m) (hm : ∀ y ∈ S, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη : L * η ≤ min 1 (3 * (1 - 2 * α)) * m ^ 2) :
    ConvergesRQuadratically (fun k ↦ f' (x k)) 0 := by
  obtain ⟨k₀, -, h⟩ := hrun.exists_quadratic hα0 hα hβ0 hβ1 hf hA hM hL0 hL hS hSf hm0 hm hη0 hη
  refine convergesRQuadratically_of_forall_le (q := 1 / 2) (K := k₀) (C := 2 * m ^ 2 / L)
    (by norm_num) (by norm_num) fun j ↦ ?_
  have h1 := (h j).2.1
  rw [sub_zero, div_mul_eq_mul_div, le_div_iff₀ hL0]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  linarith

/-- **The values of the damped Newton method converge R-quadratically** [BV, Section 9.5.3][BV]:
under the hypotheses of `ConvexAnalysis.IsDampedNewtonRun.exists_quadratic`, the gaps
`f (x k) - ⨅ f` converge R-quadratically to `0`; from the quadratically convergent phase on,
`f (x (k₀ + j)) - ⨅ f ≤ 2 m³ / L² · (1/2) ^ 2 ^ (j + 1)`. -/
theorem IsDampedNewtonRun.convergesRQuadratically_sub_iInf
    (hrun : IsDampedNewtonRun f f' A α β x p t)
    (hα0 : 0 < α) (hα : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hf : ∀ x, HasGradientAt f (f' x) x) (hA : ∀ x, HasFDerivAt f' (A x) x)
    (hM : ∀ x y, ‖f' x - f' y‖ ≤ M * ‖x - y‖) (hL0 : 0 < L)
    (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) {S : Set H} (hS : Convex ℝ S)
    (hSf : {y | f y ≤ f (x 0)} ⊆ S) (hm0 : 0 < m) (hm : ∀ y ∈ S, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη : L * η ≤ min 1 (3 * (1 - 2 * α)) * m ^ 2) :
    ConvergesRQuadratically (fun k ↦ f (x k) - ⨅ y, f y) 0 := by
  obtain ⟨k₀, -, h⟩ := hrun.exists_quadratic hα0 hα hβ0 hβ1 hf hA hM hL0 hL hS hSf hm0 hm hη0 hη
  have hSc : StrongConvexOn S m f :=
    strongConvexOn_of_hessian hS (fun y _ ↦ hf y) (fun y _ ↦ hA y) hm
  have hbdd : BddBelow (range f) := ⟨f (x 0) - ‖f' (x 0)‖ ^ 2 / (2 * m), by
    rintro _ ⟨y, rfl⟩
    exact sub_sq_div_le_of_strongConvexOn_sublevel hf hSc hSf hm0 le_rfl y⟩
  refine convergesRQuadratically_of_forall_le (q := 1 / 2) (K := k₀) (C := 2 * m ^ 3 / L ^ 2)
    (by norm_num) (by norm_num) fun j ↦ ?_
  rw [sub_zero, Real.norm_of_nonneg (sub_nonneg.2 (ciInf_le hbdd _))]
  refine (h j).2.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.pow_le_pow_right two_pos (Nat.le_succ j))

/-- **The iterates of the damped Newton method converge R-quadratically** [BV, Section 9.5.3][BV]
to a critical point `x⋆ ∈ S` (the minimizer of `f`), under the hypotheses of
`ConvexAnalysis.IsDampedNewtonRun.exists_quadratic`: the iterates stay in the sublevel set, so
`‖x k - x⋆‖ ≤ ‖∇f (x k)‖ / m` (`ConvexAnalysis.norm_sub_le_of_hessian`), and the gradients converge
R-quadratically (`ConvexAnalysis.IsDampedNewtonRun.convergesRQuadratically_gradient`). -/
theorem IsDampedNewtonRun.convergesRQuadratically
    (hrun : IsDampedNewtonRun f f' A α β x p t)
    (hα0 : 0 < α) (hα : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hf : ∀ x, HasGradientAt f (f' x) x) (hA : ∀ x, HasFDerivAt f' (A x) x)
    (hM : ∀ x y, ‖f' x - f' y‖ ≤ M * ‖x - y‖) (hL0 : 0 < L)
    (hL : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) {S : Set H} (hS : Convex ℝ S)
    (hSf : {y | f y ≤ f (x 0)} ⊆ S) (hm0 : 0 < m) (hm : ∀ y ∈ S, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη : L * η ≤ min 1 (3 * (1 - 2 * α)) * m ^ 2) {xs : H}
    (hxs : f' xs = 0) (hxsS : xs ∈ S) : ConvergesRQuadratically x xs := by
  have hsub : ∀ k, f (x k) ≤ f (x 0) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h := (dampedNewton_le_sub hf (hA _) hM hm0 (hm _ (hSf ih)) (hrun.apply_eq k) hα0
        hα.le hβ0 hβ1).2.2
      rw [← hrun.step_eq k, ← hrun.succ_eq k] at h
      have : 0 ≤ α * β * m / M ^ 2 * ‖f' (x k)‖ ^ 2 := by positivity
      linarith
  refine (hrun.convergesRQuadratically_gradient hα0 hα hβ0 hβ1 hf hA hM hL0 hL hS hSf hm0 hm hη0
    hη).of_norm_le_mul (K := 1 / m) (Eventually.of_forall fun k ↦ ?_)
  rw [sub_zero, one_div_mul_eq_div]
  exact norm_sub_le_of_hessian hm0 hxs (fun w _ ↦ hA w)
    fun w hw ↦ hm w (hS.segment_subset hxsS (hSf (hsub k)) hw)

end DampedNewton

/-! ### Conjugate gradients -/

section CG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {A : H →L[ℝ] H} {b : H} {x r p : ℕ → H}

/-- **Conjugate gradients converge R-linearly with factor `0`** on a finite-dimensional space:
the errors in the `A`-norm, `‖x k - x⋆‖_A = √⟪A (x k - x⋆), x k - x⋆⟫`, vanish from
`k = dim H` on (`ConvexAnalysis.IsCGRun.apply_eq_of_finrank_le`). The dimension-free content of
the Chebyshev bound [NW, (5.36)][NW] lives only in the explicit estimate
`ConvexAnalysis.IsCGRun.inner_sub_le_chebyshev`. -/
theorem IsCGRun.convergesRLinearly_zero (h : IsCGRun A b x r p)
    (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) {xs : H}
    (hxs : A xs = b) : ConvergesRLinearly 0 (fun k ↦ √⟪A (x k - xs), x k - xs⟫_ℝ) 0 := by
  refine ⟨one_pos, 0, eventually_atTop.2 ⟨Module.finrank ℝ H, fun k hk ↦ ?_⟩⟩
  have h1 := h.apply_eq_of_finrank_le hAs hA hk
  have h0 : x k - xs = 0 := by
    by_contra hne
    have := hA _ hne
    rw [map_sub, h1, hxs, sub_self, inner_zero_left] at this
    exact lt_irrefl _ this
  simp [h0]

end CG

/-! ### Interval Newton -/

section IntervalNewton

open Matrix

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}

/-- **The diameters of the idealized interval Newton iteration converge Q-quadratically to `0`**,
under the hypotheses of `ConvexAnalysis.intervalNewton_tendsto_diam`. -/
theorem intervalNewton_convergesQQuadratically_diam {X : ℕ → Set (ι → ℝ)} {x₀ : ℕ → ι → ℝ}
    {𝒜 : ℕ → Set (Matrix ι ι ℝ)} {β L : ℝ} (hβ0 : 0 ≤ β) (hL0 : 0 ≤ L)
    (hx : x ∈ X 0) (hfx : f x = 0) (hx₀ : ∀ k, x₀ k ∈ X k)
    (hbdd : ∀ k, Bornology.IsBounded (X k)) (h𝒜 : ∀ k, IsSlopeEnclosureAt (𝒜 k) f (x₀ k) (X k))
    (hN : ∀ k, intervalNewton f (𝒜 k) (x₀ k) ∩ X k ⊆ X (k + 1))
    (hdiam : ∀ k, Metric.diam (X (k + 1)) ≤ Metric.diam (intervalNewton f (𝒜 k) (x₀ k) ∩ X k))
    (hβ : ∀ k, ∀ A ∈ 𝒜 k, ∀ v, ‖v‖ ≤ β * ‖A *ᵥ v‖)
    (hδ : ∀ k, ∀ A ∈ 𝒜 k, ∀ B ∈ 𝒜 k, ∀ v, ‖(A - B) *ᵥ v‖ ≤ L * Metric.diam (X k) * ‖v‖)
    (hsmall : 2 * β * L * Metric.diam (X 0) < 1) :
    ConvergesQQuadratically (fun k ↦ Metric.diam (X k)) 0 := by
  refine ⟨intervalNewton_tendsto_diam hβ0 hL0 hx hfx hx₀ hbdd h𝒜 hN hdiam hβ hδ hsmall,
    2 * β * L, Eventually.of_forall fun k ↦ ?_⟩
  simp only [sub_zero, Real.norm_of_nonneg Metric.diam_nonneg]
  exact intervalNewton_diam_succ_le hβ0 hL0 hx hfx hx₀ hbdd h𝒜 hN hdiam hβ hδ k

/-- **Points of the boxes of the idealized interval Newton iteration converge R-quadratically to
the zero**: under the hypotheses of `ConvexAnalysis.intervalNewton_tendsto_diam`, every choice
`y k ∈ X k` (for instance the midpoints `x₀ k`) converges R-quadratically to `x`, since
`‖y k - x‖ ≤ diam (X k)`. -/
theorem intervalNewton_convergesRQuadratically {X : ℕ → Set (ι → ℝ)} {x₀ : ℕ → ι → ℝ}
    {𝒜 : ℕ → Set (Matrix ι ι ℝ)} {β L : ℝ} (hβ0 : 0 ≤ β) (hL0 : 0 ≤ L)
    (hx : x ∈ X 0) (hfx : f x = 0) (hx₀ : ∀ k, x₀ k ∈ X k)
    (hbdd : ∀ k, Bornology.IsBounded (X k)) (h𝒜 : ∀ k, IsSlopeEnclosureAt (𝒜 k) f (x₀ k) (X k))
    (hN : ∀ k, intervalNewton f (𝒜 k) (x₀ k) ∩ X k ⊆ X (k + 1))
    (hdiam : ∀ k, Metric.diam (X (k + 1)) ≤ Metric.diam (intervalNewton f (𝒜 k) (x₀ k) ∩ X k))
    (hβ : ∀ k, ∀ A ∈ 𝒜 k, ∀ v, ‖v‖ ≤ β * ‖A *ᵥ v‖)
    (hδ : ∀ k, ∀ A ∈ 𝒜 k, ∀ B ∈ 𝒜 k, ∀ v, ‖(A - B) *ᵥ v‖ ≤ L * Metric.diam (X k) * ‖v‖)
    (hsmall : 2 * β * L * Metric.diam (X 0) < 1) {y : ℕ → ι → ℝ} (hy : ∀ k, y k ∈ X k) :
    ConvergesRQuadratically y x := by
  refine (intervalNewton_convergesQQuadratically_diam hβ0 hL0 hx hfx hx₀ hbdd h𝒜 hN hdiam hβ hδ
    hsmall).convergesRQuadratically.of_norm_le_mul (K := 1) (Eventually.of_forall fun k ↦ ?_)
  rw [one_mul, sub_zero, Real.norm_of_nonneg Metric.diam_nonneg, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (hbdd k) (hy k)
    (mem_of_intervalNewton_inter_subset h𝒜 hN hx hfx k)

end IntervalNewton

/-! ### Steepest descent -/

section SteepestDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H}

/-- **Steepest descent with exact line searches converges Q-linearly in the values**
[NW, Theorem 3.4][NW]: under the hypotheses of
`ConvexAnalysis.steepestDescent_exact_eventually_sub_le`, for `(M - m) / (M + m) < r < 1`, the
values `f (x k)` converge Q-linearly to `f x⋆` with factor `r ^ 2`; near the nondegenerate minimizer
`f (x k) ≥ f x⋆` (`ConvexAnalysis.eventually_le_of_hasFDerivAt_gradient`). -/
theorem steepestDescent_exact_convergesQLinearly {A : H →L[ℝ] H} {xs : H} {x : ℕ → H}
    (hf : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hA : HasFDerivAt f' A xs)
    (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {m M : ℝ} (hm : 0 < m)
    (hmA : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (hAM : ∀ z, ⟪A z, z⟫_ℝ ≤ M * ‖z‖ ^ 2)
    (hxs : f' xs = 0) (hlim : Tendsto x atTop (𝓝 xs))
    (hx : ∀ᶠ k in atTop, ∀ t ∈ Icc 0 (1 / m), f (x (k + 1)) ≤ f (x k - t • f' (x k))) {r : ℝ}
    (hr : (M - m) / (M + m) < r) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ConvergesQLinearly (r ^ 2) (fun k ↦ f (x k)) (f xs) := by
  have hge : ∀ᶠ k in atTop, f xs ≤ f (x k) := by
    have := hlim.eventually (eventually_le_of_hasFDerivAt_gradient (c := 0) hf hA hxs hmA
      (by linarith))
    exact this.mono fun k hk ↦ by simpa using hk
  refine ⟨by nlinarith, ?_⟩
  filter_upwards [steepestDescent_exact_eventually_sub_le hf hA hAs hm hmA hAM hxs hlim hx hr,
    hge, (tendsto_add_atTop_nat 1).eventually hge] with k hk h0 h1
  rw [Real.norm_of_nonneg (sub_nonneg.2 h0), Real.norm_of_nonneg (sub_nonneg.2 h1)]
  exact hk

end SteepestDescent

/-! ### Descent methods under a Kurdyka–Łojasiewicz exponent -/

namespace IsDescentSeqTo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x : ℕ → H}
  {z : H} {a b c θ : ℝ}

/-- The norm of the gap is the gap, from some index on. -/
private theorem eventually_norm_gap (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z θ) :
    ∀ᶠ k in atTop, ‖(f (x k)).toReal - (f z).toReal‖ = (f (x k)).toReal - (f z).toReal := by
  obtain ⟨_, hu⟩ := hKL.nonempty
  obtain ⟨_, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact Real.norm_of_nonneg ((h.gap hr).2.1 m)

/-- **The values converge Q-linearly** for an exponent `θ ∈ [0, 1 / 2]` with constant `c` at the
cluster point, with the factor `(1 + a / (c b)²)⁻¹`; from
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow_half`. -/
theorem convergesQLinearly_apply (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z θ) (hθ : θ ≤ 1 / 2) :
    ConvergesQLinearly (1 + a / (c * b) ^ 2)⁻¹ (fun k ↦ (f (x k)).toReal) (f z).toReal := by
  have ha := h.pos_left
  have hD : 0 < c * b := mul_pos hKL.pos h.pos_right
  refine ⟨inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (by positivity)), ?_⟩
  have hn := h.eventually_norm_gap hKL
  filter_upwards [h.eventually_forall_le_pow_half (hKL.mono hθ), hn,
    (tendsto_add_atTop_nat 1).eventually hn] with k hk h0 h1
  rw [h0, h1]
  simpa using (hk 1).1

/-- **The iterates converge R-linearly** for an exponent `θ ∈ [0, 1 / 2]` with constant `c` at the
cluster point, with the factor `√(1 + a / (c b)²)⁻¹`; from
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow_half`. -/
theorem convergesRLinearly (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z θ) (hθ : θ ≤ 1 / 2) :
    ConvergesRLinearly √(1 + a / (c * b) ^ 2)⁻¹ x z := by
  have ha := h.pos_left
  have hD : 0 < c * b := mul_pos hKL.pos h.pos_right
  have hq0 : 0 < √(1 + a / (c * b) ^ 2)⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · rw [Real.sqrt_lt' one_pos, one_pow]
    exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (by positivity))
  · obtain ⟨N, hN⟩ := (h.eventually_forall_le_pow_half (hKL.mono hθ)).exists
    refine ⟨2 * (1 / √a + c * b / a) * √((f (x N)).toReal - (f z).toReal) /
      √(1 + a / (c * b) ^ 2)⁻¹ ^ N, ?_⟩
    filter_upwards [eventually_ge_atTop N] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine (hN j).2.trans_eq ?_
    rw [pow_add]
    field_simp

/-- **The values converge with Q-order `1 / (2 θ) > 1`** for an exponent `θ ∈ (0, 1 / 2)` at the
cluster point; from `ConvexAnalysis.IsDescentSeqTo.eventually_succ_le_mul_rpow`. -/
theorem convergesWithQOrder_apply (h : IsDescentSeqTo f a b x z) (hKL : HasKLExponentAt f z θ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    ConvergesWithQOrder (1 / (2 * θ)) (fun k ↦ (f (x k)).toReal) (f z).toReal := by
  obtain ⟨c, hKL⟩ := hKL
  have ha := h.pos_left
  refine ⟨(h.convergesQLinearly_apply hKL hθ1.le).tendsto,
    ((c * b) ^ 2 / a) ^ (1 / (2 * θ)), ?_⟩
  have hn := h.eventually_norm_gap hKL
  filter_upwards [h.eventually_succ_le_mul_rpow hKL hθ0 (by linarith), hn,
    (tendsto_add_atTop_nat 1).eventually hn] with k hk h0 h1
  rw [h1, h0, ← Real.mul_rpow (by positivity) (h0 ▸ norm_nonneg _)]
  exact hk

/-- **The iterates converge with Q-order `1 / (2 θ) > 1`** for an exponent `θ ∈ (0, 1 / 2)` at the
cluster point; from `ConvexAnalysis.IsDescentSeqTo.eventually_norm_sub_succ_le_mul_rpow`. With
`ConvexAnalysis.ConvergesWithQOrder.convergesQSuperlinearly` they converge Q-superlinearly. -/
theorem convergesWithQOrder (h : IsDescentSeqTo f a b x z) (hKL : HasKLExponentAt f z θ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) : ConvergesWithQOrder (1 / (2 * θ)) x z :=
  let ⟨_, hKL⟩ := hKL
  ⟨(h.convergesRLinearly hKL hθ1.le).tendsto, _,
    h.eventually_norm_sub_succ_le_mul_rpow hKL hθ0 hθ1⟩

end IsDescentSeqTo

end ConvexAnalysis
