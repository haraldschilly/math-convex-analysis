/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.NonlinearEquations
public import ConvexAnalysis.QuasiNewton

/-!
# Broyden's method

Broyden's method for a system of nonlinear equations `r x = 0` [NW, Section 11.1][NW]
([Broyden][Broyden1965]): the update (11.28) of the Jacobian approximation, the secant
equation, its least-change property (Lemma 11.4) in the operator norm and, uniquely, in the
Frobenius norm, and the local superlinear convergence of the method with unit steps
(Theorem 11.5, [Broyden–Dennis–Moré][BroydenDennisMore1973]).

## Main definitions

* `ConvexAnalysis.goodBroydenUpdate B s y`: **Broyden's ("good") update**
  `B⁺ = B + (y - B s) sᵀ / ‖s‖²` [NW, (11.28)][NW], for `B : E →L[ℝ] F` between real inner
  product spaces.
* `ConvexAnalysis.frobeniusNorm T`: the **Frobenius (Hilbert–Schmidt) norm**
  `(∑ i, ‖T (b i)‖²)^(1/2)` of `T : E →L[ℝ] F` for a finite-dimensional `E`, defined with
  Mathlib's `stdOrthonormalBasis` and independent of the orthonormal basis
  (`ConvexAnalysis.frobeniusNorm_sq_eq_sum`).
* `ConvexAnalysis.broydenSeq r x₀ B₀`: the pairs `(x k, B k)` of Broyden's method with unit
  steps [NW, (11.24), (11.28)][NW].

## Main statements

* `ConvexAnalysis.goodBroydenUpdate_apply_self`: **the secant equation** `B⁺ s = y`
  [NW, (11.27)][NW].
* `ConvexAnalysis.norm_goodBroydenUpdate_sub_le`: **Broyden's update makes the least change**
  in the operator norm [NW, Lemma 11.4][NW];
  `ConvexAnalysis.exists_ne_goodBroydenUpdate_of_norm_sub_eq`: the minimizer is not unique in
  the operator norm.
* `ConvexAnalysis.frobeniusNorm_goodBroydenUpdate_sub_lt`: **Broyden's update is the unique
  least-change secant update in the Frobenius norm**
  [Dennis–Schnabel, Chapter 8][DennisSchnabel1996].
* `ConvexAnalysis.frobeniusNorm_sq_eq_comp_add`: the Pythagorean identity
  `‖T‖_F² = ‖T (I - s sᵀ / ‖s‖²)‖_F² + ‖T s‖² / ‖s‖²` behind bounded deterioration;
  `ConvexAnalysis.opNorm_le_frobeniusNorm`, `ConvexAnalysis.frobeniusNorm_le_sqrt_finrank_mul`:
  comparison with the operator norm.
* `ConvexAnalysis.broyden_superlinear`: **local superlinear convergence of Broyden's method** with
  explicit constants (`10 β ε ≤ 1`, `2 |L| δ ≤ ε`, `δ < ρ`): from `‖x 0 - x⋆‖ ≤ δ` and
  `‖B 0 - J x⋆‖_F ≤ ε` the method is well defined, halves the error at each step and converges
  superlinearly; `ConvexAnalysis.broyden_exists_superlinear`: **[NW, Theorem 11.5][NW]** in its
  form with the operator norm (11.32).
* `ConvexAnalysis.broyden_superlinear_of_modulus`,
  `ConvexAnalysis.broyden_exists_superlinear_of_summable`: the same for a modulus of continuity
  `‖J y - J x⋆‖ ≤ ω ‖y - x⋆‖` of the Jacobian at `x⋆` with the **Dini condition**
  `∑ j, ω (2⁻ʲ ρ) < ∞` (for instance Hölder continuity at `x⋆`).

## Implementation notes

* Matrices are continuous linear maps, rank-one matrices `u sᵀ` Mathlib's
  `InnerProductSpace.rankOne ℝ u s`. The update and Lemma 11.4 hold in any real inner product
  spaces; NW's Euclidean norm `‖·‖₂` of matrices is the operator norm. NW state minimality only;
  in the operator norm the minimizer is not unique (on `ℝ²` with `B = 0`, `s = y = e₀`, both the
  projection `e₀ e₀ᵀ` and the identity are at distance `1`), in the Frobenius norm it is.
* The Frobenius norm is defined here for linear maps on a finite-dimensional inner product space
  rather than for matrices (Mathlib's `Matrix.frobeniusNormedAddCommGroup`), since the iteration
  lives on `E`. Only the facts the convergence proof needs are proved (nonnegativity, triangle
  inequality, homogeneity, definiteness, rank-one norms, the comparison with the operator norm and
  the Pythagorean identity); there is no normed group instance.
* Theorem 11.5 is proved by bounded deterioration of the Frobenius errors `‖B k - J x⋆‖_F`, whose
  squared decrements `‖(B k - J x⋆) s k‖² / ‖s k‖²` are summable, and the Dennis–Moré condition
  (`ConvexAnalysis.isLittleO_sub_of_dennisMore`, `QuasiNewton.lean`), as in
  [Broyden–Dennis–Moré][BroydenDennisMore1973] and [Dennis–Schnabel, Chapter 8][DennisSchnabel1996].
  The key is the Pythagorean identity: with `B⁺ - A = (B - A) P + (y - A s) sᵀ / ‖s‖²` and the
  projection `P = I - s sᵀ / ‖s‖²` (`ConvexAnalysis.goodBroydenUpdate_sub`),
  `‖(B - A) P‖_F² = ‖B - A‖_F² - ‖(B - A) s‖² / ‖s‖²`
  (`ConvexAnalysis.frobeniusNorm_sq_eq_comp_add`), and the second term has Frobenius norm
  `‖y - A s‖ / ‖s‖`. `E` is finite-dimensional, which the Frobenius norm needs.
* NW state Theorem 11.5 under "the assumptions of Theorem 11.2" and give no proof, referring to
  Dennis–Schnabel and [Kelley][Kelley1995] (whose Chapter 7, not 6 as NW write, treats Broyden's
  method); these proofs assume a Lipschitz continuous Jacobian. Here `J` is the derivative of `r`
  on a ball around `x⋆` with a modulus of continuity `ω` at `x⋆` satisfying a Dini condition; the
  bounded deterioration then sums `ω (‖x k - x⋆‖) ≤ ω (2⁻ᵏ δ)`. In one dimension continuous
  differentiability suffices (the secant method, `B k = J (ξ k) → J x⋆`); for `n ≥ 2` with a
  continuous Jacobian only, no result is known to us.
* Left out: Broyden's second ("bad") update, line search and trust-region globalizations of
  Broyden's method, the `n`-step quadratic convergence of Gay, and tensor methods.
* Mathlib has no Broyden method, secant update, bounded deterioration theorem or Frobenius norm of
  operators; an open Mathlib PR (#41477) proposes the Hilbert–Schmidt inner product and norm, which
  would provide the Frobenius norm of operators. Searched on 2026-12-03 for "Broyden", "secant
  method", "bounded deterioration", "Frobenius norm", "quasi-Newton". optlib has no Broyden method.
  ReasBook has the Broyden class of quasi-Newton updates for minimization ([Sun–Yuan, Chapter
  5][SunYuan2006]); a text search of its version branches (2026-12-26) found no Broyden method for
  nonlinear equations.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006,
  Section 11.1.
* [C. G. Broyden, *A class of methods for solving nonlinear simultaneous equations*][Broyden1965],
  Math. Comp. 19 (1965), 577–593.
* [C. G. Broyden, J. E. Dennis, J. J. Moré, *On the local and superlinear convergence of
  quasi-Newton methods*][BroydenDennisMore1973], IMA J. Appl. Math. 12 (1973), 223–245.
* [J. E. Dennis, R. B. Schnabel, *Numerical Methods for Unconstrained Optimization and Nonlinear
  Equations*][DennisSchnabel1996], SIAM, 1996, Chapter 8.
* [C. T. Kelley, *Iterative Methods for Linear and Nonlinear Equations*][Kelley1995], SIAM, 1995,
  Chapter 7.

## Tags

Broyden's method, secant method, quasi-Newton method, secant equation, least-change update,
Frobenius norm, bounded deterioration, Dennis–Moré condition, Dini condition, superlinear
convergence
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics Finset
open scoped InnerProductSpace
open InnerProductSpace (rankOne)

namespace ConvexAnalysis

/-! ### Broyden's update -/

section Update

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- **Broyden's update** of a Jacobian approximation `B` with the step `s` and the change `y` of
the residuals [NW, (11.28)][NW]: `B⁺ = B + (y - B s) sᵀ / ‖s‖²`, written with Mathlib's rank-one
operators `rankOne ℝ u s = u ⟪s, ·⟫`. This is Broyden's first ("good") update; for `s = 0` it is
`B` (Lean's `0⁻¹ = 0`). -/
noncomputable def goodBroydenUpdate (B : E →L[ℝ] F) (s : E) (y : F) : E →L[ℝ] F :=
  B + (‖s‖ ^ 2)⁻¹ • rankOne ℝ (y - B s) s

variable {B B' : E →L[ℝ] F} {s z : E} {y : F}

/-- Broyden's update applied to `z`: `B⁺ z = B z + (⟪s, z⟫ / ‖s‖²) (y - B s)`. -/
theorem goodBroydenUpdate_apply (B : E →L[ℝ] F) (s : E) (y : F) (z : E) :
    goodBroydenUpdate B s y z = B z + (⟪s, z⟫_ℝ / ‖s‖ ^ 2) • (y - B s) := by
  simp [goodBroydenUpdate, div_eq_inv_mul, mul_smul, smul_sub]

/-- **The secant equation** `B⁺ s = y` [NW, (11.27)][NW] for `s ≠ 0`. -/
theorem goodBroydenUpdate_apply_self (hs : s ≠ 0) : goodBroydenUpdate B s y s = y := by
  rw [goodBroydenUpdate_apply, real_inner_self_eq_norm_sq,
    div_self (by positivity : ‖s‖ ^ 2 ≠ 0), one_smul]
  abel

/-- Broyden's update does not change `B` on the orthogonal complement of `s`. -/
theorem goodBroydenUpdate_apply_of_inner_eq_zero (h : ⟪s, z⟫_ℝ = 0) :
    goodBroydenUpdate B s y z = B z := by
  simp [goodBroydenUpdate_apply, h]

/-- Broyden's update with `s = 0` is `B`. -/
@[simp] theorem goodBroydenUpdate_zero (B : E →L[ℝ] F) (y : F) :
    goodBroydenUpdate B 0 y = B := by
  ext z
  simp [goodBroydenUpdate_apply]

/-- The change made by Broyden's update: `B⁺ - B = (y - B s) sᵀ / ‖s‖²`, of operator norm
`‖y - B s‖ / ‖s‖`. -/
theorem norm_goodBroydenUpdate_sub_self (B : E →L[ℝ] F) (s : E) (y : F) :
    ‖goodBroydenUpdate B s y - B‖ = ‖y - B s‖ / ‖s‖ := by
  rw [goodBroydenUpdate, add_sub_cancel_left, norm_smul, InnerProductSpace.norm_rankOne,
    norm_inv, norm_pow, norm_norm]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have : 0 < ‖s‖ := norm_pos_iff.2 hs
    field_simp

/-- **Broyden's update makes the least change** [NW, Lemma 11.4][NW]: among all `B'` with
`B' s = y`, `B⁺` minimizes `‖B' - B‖` in the operator norm (NW's Euclidean norm `‖·‖₂`). Any
real inner product spaces. The minimizer is not unique in the operator norm
(`ConvexAnalysis.exists_ne_goodBroydenUpdate_of_norm_sub_eq`); it is in the Frobenius norm
(`ConvexAnalysis.frobeniusNorm_goodBroydenUpdate_sub_lt`). -/
theorem norm_goodBroydenUpdate_sub_le (hB' : B' s = y) :
    ‖goodBroydenUpdate B s y - B‖ ≤ ‖B' - B‖ := by
  rw [norm_goodBroydenUpdate_sub_self]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have : 0 < ‖s‖ := norm_pos_iff.2 hs
    rw [div_le_iff₀ this, ← hB', ← sub_apply]
    exact (B' - B).le_opNorm s

/-- The error of Broyden's update with respect to any `A`:
`B⁺ - A = (B - A) (I - s sᵀ / ‖s‖²) + (y - A s) sᵀ / ‖s‖²`. -/
theorem goodBroydenUpdate_sub (A B : E →L[ℝ] F) (s : E) (y : F) :
    goodBroydenUpdate B s y - A = (B - A) ∘L (1 - (‖s‖ ^ 2)⁻¹ • rankOne ℝ s s) +
      (‖s‖ ^ 2)⁻¹ • rankOne ℝ (y - A s) s := by
  ext z
  simp only [goodBroydenUpdate, add_apply, sub_apply,
    smul_apply, InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sub, map_smul, smul_sub]
  abel

end Update

/-- **The least-change minimizer is not unique in the operator norm**: on `ℝ²`, with `B = 0` and
`s = y = e₀`, Broyden's update is the projection `e₀ e₀ᵀ`, and the identity also satisfies the
secant equation, differs from it and has the same distance `1` from `B`. -/
theorem exists_ne_goodBroydenUpdate_of_norm_sub_eq :
    ∃ (B B' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (s y : EuclideanSpace ℝ (Fin 2)), B' s = y ∧ B' ≠ goodBroydenUpdate B s y ∧
      ‖B' - B‖ = ‖goodBroydenUpdate B s y - B‖ := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨0, 1, e₀, e₀, rfl, fun h ↦ ?_, ?_⟩
  · have := congrArg (fun T ↦ T e₁) h
    simp only [one_apply_eq_self, goodBroydenUpdate_apply,
      zero_apply, sub_zero, zero_add] at this
    have h1 : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
    rw [h1, zero_div, zero_smul] at this
    have h2 : e₁ 1 = 1 := by simp [e₁]
    rw [this] at h2
    simp at h2
  · rw [norm_goodBroydenUpdate_sub_self]
    simp [e₀]

/-! ### The Frobenius norm -/

section Frobenius

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **Frobenius (Hilbert–Schmidt) norm** `‖T‖_F = √(∑ ‖T bᵢ‖²)` of an operator on a
finite-dimensional real inner product space, for an orthonormal basis `b` (`stdOrthonormalBasis`
in the definition; any orthonormal basis gives the same value,
`ConvexAnalysis.frobeniusNorm_sq_eq_sum`). For matrices it is the Frobenius norm of
Dennis–Schnabel, the norm in which the convergence proof of Broyden's method measures the
Jacobian errors. -/
noncomputable def frobeniusNorm (T : E →L[ℝ] F) : ℝ :=
  ‖(WithLp.toLp 2 fun i ↦ T (stdOrthonormalBasis ℝ E i) :
    PiLp 2 fun _ : Fin (Module.finrank ℝ E) ↦ F)‖

variable {S T : E →L[ℝ] F}

/-- The Frobenius norm is nonnegative. -/
theorem frobeniusNorm_nonneg (T : E →L[ℝ] F) : 0 ≤ frobeniusNorm T := norm_nonneg _

omit [FiniteDimensional ℝ E] in
/-- The sum `∑ ‖T bᵢ‖²` does not depend on the orthonormal basis. -/
theorem sum_norm_apply_sq_eq {ι ι' : Type*} [Fintype ι] [Fintype ι'] (b : OrthonormalBasis ι ℝ E)
    (c : OrthonormalBasis ι' ℝ E) (T : E →L[ℝ] F) :
    ∑ i, ‖T (b i)‖ ^ 2 = ∑ j, ‖T (c j)‖ ^ 2 := by
  have hb : ∀ i, T (b i) = ∑ j, ⟪c j, b i⟫_ℝ • T (c j) := fun i ↦ by
    conv_lhs => rw [← c.sum_repr' (b i)]
    simp [map_sum, map_smul]
  have hc : ∀ j, ∑ i, ⟪c j, b i⟫_ℝ • T (b i) = T (c j) := fun j ↦ by
    conv_rhs => rw [← b.sum_repr' (c j)]
    simp [map_sum, map_smul, real_inner_comm]
  calc ∑ i, ‖T (b i)‖ ^ 2 = ∑ i, ∑ j, ⟪c j, b i⟫_ℝ * ⟪T (c j), T (b i)⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← real_inner_self_eq_norm_sq]
        nth_rw 1 [hb i]
        rw [sum_inner]
        simp [real_inner_smul_left]
    _ = ∑ j, ∑ i, ⟪c j, b i⟫_ℝ * ⟪T (c j), T (b i)⟫_ℝ := Finset.sum_comm
    _ = ∑ j, ‖T (c j)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h := congrArg (fun v ↦ ⟪T (c j), v⟫_ℝ) (hc j)
        simp only [inner_sum, real_inner_smul_right] at h
        rw [← real_inner_self_eq_norm_sq, ← h]

/-- `‖T‖_F² = ∑ ‖T bᵢ‖²` for every orthonormal basis `b`. -/
theorem frobeniusNorm_sq_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : E →L[ℝ] F) : frobeniusNorm T ^ 2 = ∑ i, ‖T (b i)‖ ^ 2 := by
  rw [frobeniusNorm, PiLp.norm_sq_eq_of_L2]
  exact sum_norm_apply_sq_eq _ _ T

/-- The triangle inequality for the Frobenius norm. -/
theorem frobeniusNorm_add_le (S T : E →L[ℝ] F) :
    frobeniusNorm (S + T) ≤ frobeniusNorm S + frobeniusNorm T := by
  unfold frobeniusNorm
  exact norm_add_le (WithLp.toLp 2 fun i ↦ S (stdOrthonormalBasis ℝ E i) :
    PiLp 2 fun _ : Fin (Module.finrank ℝ E) ↦ F)
    (WithLp.toLp 2 fun i ↦ T (stdOrthonormalBasis ℝ E i))

/-- The Frobenius norm is homogeneous. -/
theorem frobeniusNorm_smul (c : ℝ) (T : E →L[ℝ] F) :
    frobeniusNorm (c • T) = |c| * frobeniusNorm T := by
  unfold frobeniusNorm
  simp only [smul_apply]
  rw [show (WithLp.toLp 2 fun i ↦ c • T (stdOrthonormalBasis ℝ E i) :
      PiLp 2 fun _ : Fin (Module.finrank ℝ E) ↦ F) =
      c • (WithLp.toLp 2 fun i ↦ T (stdOrthonormalBasis ℝ E i)) from rfl, norm_smul,
    Real.norm_eq_abs]

/-- The operator norm is at most the Frobenius norm: `‖T z‖ ≤ ‖T‖_F ‖z‖`. -/
theorem norm_apply_le_frobeniusNorm (T : E →L[ℝ] F) (z : E) :
    ‖T z‖ ≤ frobeniusNorm T * ‖z‖ := by
  set b := stdOrthonormalBasis ℝ E
  have hz : T z = ∑ i, ⟪b i, z⟫_ℝ • T (b i) := by
    conv_lhs => rw [← b.sum_repr' z]
    simp [map_sum, map_smul]
  have h1 : ‖T z‖ ≤ ∑ i, |⟪b i, z⟫_ℝ| * ‖T (b i)‖ := by
    rw [hz]
    refine (norm_sum_le Finset.univ fun i ↦ ⟪b i, z⟫_ℝ • T (b i)).trans (le_of_eq ?_)
    simp [norm_smul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |⟪b i, z⟫_ℝ|)
    fun i ↦ ‖T (b i)‖
  simp only [sq_abs] at h2
  rw [b.sum_sq_inner_right, ← frobeniusNorm_sq_eq_sum b] at h2
  have h3 : 0 ≤ ∑ i, |⟪b i, z⟫_ℝ| * ‖T (b i)‖ := by positivity
  have h4 : (∑ i, |⟪b i, z⟫_ℝ| * ‖T (b i)‖) ≤ frobeniusNorm T * ‖z‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by have := frobeniusNorm_nonneg T; positivity) |>.2
    nlinarith
  exact h1.trans h4

/-- The operator norm is at most the Frobenius norm. -/
theorem opNorm_le_frobeniusNorm (T : E →L[ℝ] F) : ‖T‖ ≤ frobeniusNorm T :=
  T.opNorm_le_bound (frobeniusNorm_nonneg T) (norm_apply_le_frobeniusNorm T)

/-- The Frobenius norm is at most `√n` times the operator norm, `n = dim E`. -/
theorem frobeniusNorm_le_sqrt_finrank_mul (T : E →L[ℝ] F) :
    frobeniusNorm T ≤ √(Module.finrank ℝ E) * ‖T‖ := by
  set b := stdOrthonormalBasis ℝ E
  have h : frobeniusNorm T ^ 2 ≤ (√(Module.finrank ℝ E) * ‖T‖) ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum b, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i, ‖T (b i)‖ ^ 2 ≤ ∑ _i : Fin (Module.finrank ℝ E), ‖T‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          simpa [b.norm_eq_one i] using T.le_opNorm (b i)
      _ = _ := by simp
  exact abs_le_of_sq_le_sq' h (by positivity) |>.2

/-- `‖T‖_F = 0` iff `T = 0`. -/
theorem frobeniusNorm_eq_zero_iff : frobeniusNorm T = 0 ↔ T = 0 := by
  constructor
  · intro h
    refine norm_le_zero_iff.1 ((opNorm_le_frobeniusNorm T).trans h.le)
  · rintro rfl
    simp [frobeniusNorm, ← Pi.zero_def]

/-- The Frobenius norm of a rank-one operator: `‖u sᵀ‖_F = ‖u‖ ‖s‖`. -/
theorem frobeniusNorm_rankOne (u : F) (s : E) :
    frobeniusNorm (rankOne ℝ u s) = ‖u‖ * ‖s‖ := by
  set b := stdOrthonormalBasis ℝ E
  have h : frobeniusNorm (rankOne ℝ u s) ^ 2 = (‖u‖ * ‖s‖) ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum b]
    simp only [InnerProductSpace.rankOne_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_mul, b.sum_sq_inner_left]
    ring
  have := frobeniusNorm_nonneg (rankOne ℝ u s)
  nlinarith [sq_nonneg (frobeniusNorm (rankOne ℝ u s) - ‖u‖ * ‖s‖),
    sq_nonneg (frobeniusNorm (rankOne ℝ u s) + ‖u‖ * ‖s‖), norm_nonneg u, norm_nonneg s,
    mul_nonneg (norm_nonneg u) (norm_nonneg s)]

/-- **Pythagoras for the Frobenius norm**: with `P = I - s sᵀ / ‖s‖²` the orthogonal projection
onto the complement of `s`, `‖T‖_F² = ‖T P‖_F² + ‖T s‖² / ‖s‖²`. -/
theorem frobeniusNorm_sq_eq_comp_add (T : E →L[ℝ] F) (s : E) :
    frobeniusNorm T ^ 2 =
      frobeniusNorm (T ∘L (1 - (‖s‖ ^ 2)⁻¹ • rankOne ℝ s s)) ^ 2 + ‖T s‖ ^ 2 / ‖s‖ ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · have : T ∘L (1 : E →L[ℝ] E) = T := by
      ext z
      simp
    simp [this]
  set b := stdOrthonormalBasis ℝ E
  set c := (‖s‖ ^ 2)⁻¹
  have hs2 : 0 < ‖s‖ ^ 2 := by positivity
  set P := (1 : E →L[ℝ] E) - c • rankOne ℝ s s
  have hP : ∀ z, P z = z - (c * ⟪s, z⟫_ℝ) • s := fun z ↦ by
    simp [P, mul_smul]
  have hPs : P s = 0 := by
    rw [hP, real_inner_self_eq_norm_sq, inv_mul_cancel₀ hs2.ne', one_smul, sub_self]
  have hTb : ∀ i, T (b i) = T (P (b i)) + (c * ⟪s, b i⟫_ℝ) • T s := fun i ↦ by
    rw [hP, map_sub, map_smul]
    abel
  have hsum : ∑ i, ⟪s, b i⟫_ℝ • b i = s := by
    conv_rhs => rw [← b.sum_repr' s]
    simp [real_inner_comm]
  have hcross : ∑ i, (c * ⟪s, b i⟫_ℝ) * ⟪T (P (b i)), T s⟫_ℝ = 0 := by
    have : ∑ i, (c * ⟪s, b i⟫_ℝ) * ⟪T (P (b i)), T s⟫_ℝ =
        ⟪T (P (∑ i, (c * ⟪s, b i⟫_ℝ) • b i)), T s⟫_ℝ := by
      simp [map_sum, map_smul, sum_inner, real_inner_smul_left]
    rw [this]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hsum, map_smul, hPs]
    simp
  have hsq : ∑ i, (c * ⟪s, b i⟫_ℝ) ^ 2 = c := by
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, b.sum_sq_inner_left]
    simp only [c]
    field_simp
  rw [frobeniusNorm_sq_eq_sum b, frobeniusNorm_sq_eq_sum b]
  simp only [ContinuousLinearMap.comp_apply]
  calc ∑ i, ‖T (b i)‖ ^ 2 = ∑ i, (‖T (P (b i))‖ ^ 2 +
        2 * ((c * ⟪s, b i⟫_ℝ) * ⟪T (P (b i)), T s⟫_ℝ) + (c * ⟪s, b i⟫_ℝ) ^ 2 * ‖T s‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hTb i, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs]
    _ = ∑ i, ‖T (P (b i))‖ ^ 2 + 2 * ∑ i, (c * ⟪s, b i⟫_ℝ) * ⟪T (P (b i)), T s⟫_ℝ +
        (∑ i, (c * ⟪s, b i⟫_ℝ) ^ 2) * ‖T s‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        rw [hcross, hsq]
        ring

/-- Composing with the projection `I - s sᵀ / ‖s‖²` does not increase the Frobenius norm. -/
theorem frobeniusNorm_comp_le (T : E →L[ℝ] F) (s : E) :
    frobeniusNorm (T ∘L (1 - (‖s‖ ^ 2)⁻¹ • rankOne ℝ s s)) ≤ frobeniusNorm T := by
  have h := frobeniusNorm_sq_eq_comp_add T s
  have : 0 ≤ ‖T s‖ ^ 2 / ‖s‖ ^ 2 := by positivity
  exact abs_le_of_sq_le_sq' (by linarith) (frobeniusNorm_nonneg T) |>.2

variable {B B' : E →L[ℝ] F} {s : E} {y : F}

/-- The Frobenius norm of the change made by Broyden's update: `‖B⁺ - B‖_F = ‖y - B s‖ / ‖s‖`. -/
theorem frobeniusNorm_goodBroydenUpdate_sub_self (B : E →L[ℝ] F) (s : E) (y : F) :
    frobeniusNorm (goodBroydenUpdate B s y - B) = ‖y - B s‖ / ‖s‖ := by
  rw [goodBroydenUpdate, add_sub_cancel_left, frobeniusNorm_smul, frobeniusNorm_rankOne,
    abs_inv, abs_of_nonneg (by positivity)]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have : 0 < ‖s‖ := norm_pos_iff.2 hs
    field_simp

/-- **Broyden's update is the unique least-change secant update in the Frobenius norm**
([Dennis–Schnabel, Chapter 8][DennisSchnabel1996]; [NW, Lemma 11.4][NW] states the
minimality in the operator norm): every `B' ≠ B⁺` with `B' s = y` is strictly farther from `B`,
`‖B⁺ - B‖_F < ‖B' - B‖_F`. -/
theorem frobeniusNorm_goodBroydenUpdate_sub_lt (hB' : B' s = y)
    (hne : B' ≠ goodBroydenUpdate B s y) :
    frobeniusNorm (goodBroydenUpdate B s y - B) < frobeniusNorm (B' - B) := by
  set D := B' - B
  have hDP : D ∘L (1 - (‖s‖ ^ 2)⁻¹ • rankOne ℝ s s) = B' - goodBroydenUpdate B s y := by
    ext z
    simp only [D, goodBroydenUpdate, ContinuousLinearMap.comp_apply, sub_apply,
      add_apply, one_apply_eq_self,
      smul_apply, InnerProductSpace.rankOne_apply, map_sub, map_smul, ← hB', smul_sub]
    abel
  have hpos : 0 < frobeniusNorm (D ∘L (1 - (‖s‖ ^ 2)⁻¹ • rankOne ℝ s s)) := by
    rw [hDP]
    exact (frobeniusNorm_nonneg _).lt_of_ne
      (fun h ↦ hne (sub_eq_zero.1 (frobeniusNorm_eq_zero_iff.1 h.symm)))
  have h := frobeniusNorm_sq_eq_comp_add D s
  have h2 : frobeniusNorm (goodBroydenUpdate B s y - B) ^ 2 = ‖D s‖ ^ 2 / ‖s‖ ^ 2 := by
    rw [frobeniusNorm_goodBroydenUpdate_sub_self, div_pow, ← hB']
    rfl
  have h3 : frobeniusNorm (goodBroydenUpdate B s y - B) ^ 2 < frobeniusNorm D ^ 2 := by
    rw [h2, h]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (frobeniusNorm_nonneg _) h3

/-- **Broyden's update is a least-change secant update in the Frobenius norm**: for every `B'`
with `B' s = y`, `‖B⁺ - B‖_F ≤ ‖B' - B‖_F`. -/
theorem frobeniusNorm_goodBroydenUpdate_sub_le (hB' : B' s = y) :
    frobeniusNorm (goodBroydenUpdate B s y - B) ≤ frobeniusNorm (B' - B) := by
  rcases eq_or_ne B' (goodBroydenUpdate B s y) with h | h
  · rw [h]
  · exact (frobeniusNorm_goodBroydenUpdate_sub_lt hB' h).le

end Frobenius

/-! ### Local superlinear convergence -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r : E → E} {J : E → E →L[ℝ] E} {xs : E} {ρ L β ε : ℝ}

/-- **One step of Broyden's method near `x⋆`** (the bounded deterioration of
[Broyden–Dennis–Moré][BroydenDennisMore1973] and the quantity of Dennis–Moré), for a modulus
`ω` of `J` at `x⋆`: at `x` with `ω ‖x - x⋆‖ ≤ ε` and `‖B - J x⋆‖_F ≤ 2 ε`, `10 β ε ≤ 1`, the
matrix `B` is invertible, the step `x' = x - B⁻¹ r x` halves the error, the Frobenius error of
`B' = B⁺` grows by at most `ω ‖x - x⋆‖`, and `‖(B - J x⋆) s‖² / ‖s‖²` (`s = x' - x`) is bounded
by the decrease of the Frobenius error, `4 ε (‖B - J x⋆‖_F - ‖B' - J x⋆‖_F + ω ‖x - x⋆‖)`. -/
private theorem broyden_step {ω : ℝ → ℝ} (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hω : ∀ y ∈ ball xs ρ, ‖J y - J xs‖ ≤ ω ‖y - xs‖) (hωm : MonotoneOn ω (Ici 0))
    (hrs : r xs = 0) (hA : (J xs).IsInvertible) (hβ : ‖(J xs).inverse‖ ≤ β)
    (hβε : 10 * β * ε ≤ 1) {B B' : E →L[ℝ] E} {x x' : E} (hx : x ∈ ball xs ρ)
    (hωx : ω ‖x - xs‖ ≤ ε) (hB : frobeniusNorm (B - J xs) ≤ 2 * ε)
    (hx' : x' = x - B.inverse (r x)) (hB' : B' = goodBroydenUpdate B (x' - x) (r x' - r x)) :
    B.IsInvertible ∧ ‖x' - xs‖ ≤ ‖x - xs‖ / 2 ∧
      frobeniusNorm (B' - J xs) ≤ frobeniusNorm (B - J xs) + ω ‖x - xs‖ ∧
      ‖(B - J xs) (x' - x)‖ ^ 2 / ‖x' - x‖ ^ 2 ≤
        4 * ε * (frobeniusNorm (B - J xs) - frobeniusNorm (B' - J xs) + ω ‖x - xs‖) := by
  set A := J xs
  set e := x - xs
  set w := ω ‖e‖
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hω x hx)
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hε0 : 0 ≤ ε := by have := frobeniusNorm_nonneg (B - A); linarith
  have hρ : 0 < ρ := lt_of_le_of_lt dist_nonneg hx
  have hBop : ‖B - A‖ ≤ 2 * ε := (opNorm_le_frobeniusNorm _).trans hB
  have hθ : β * ‖B - A‖ ≤ 1 / 5 := by
    have := mul_le_mul_of_nonneg_left hBop hβ0
    linarith
  obtain ⟨hBi, hBn⟩ := isInvertible_and_norm_inverse_le hA hβ hθ (by norm_num)
  have hBn' : ‖B.inverse‖ ≤ 5 / 4 * β := hBn.trans (le_of_eq (by ring))
  -- the step
  have hs : B (x' - x) = -r x := by
    rw [hx', sub_sub_cancel_left, map_neg, hBi.self_apply_inverse]
  have h1 := norm_add_sub_le_of_isInvertible (xs := xs) hBi (r x) x (x' - x)
  rw [add_sub_cancel, hs, add_neg_cancel, norm_zero, zero_add] at h1
  have hsec := norm_sub_sub_apply_le_of_monotoneOn hr hω hωm (mem_ball_self hρ) hx
  rw [hrs, sub_zero, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at hsec
  have hsec' : ‖r x - A e‖ ≤ w * ‖e‖ := hsec
  have hlin : ‖r x - B e‖ ≤ (3 * ε) * ‖e‖ := by
    have e' : r x - B e = (r x - A e) - (B - A) e := by
      rw [sub_apply]
      abel
    rw [e']
    refine (norm_sub_le _ _).trans ?_
    have h2 := (B - A).le_opNorm e
    have h3 := mul_le_mul_of_nonneg_right hBop (norm_nonneg e)
    have h4 := mul_le_mul_of_nonneg_right hωx (norm_nonneg e)
    nlinarith
  have hstep : ‖x' - xs‖ ≤ ‖e‖ / 2 := by
    refine h1.trans ?_
    calc ‖B.inverse‖ * ‖r x - B e‖ ≤ 5 / 4 * β * ((3 * ε) * ‖e‖) :=
          mul_le_mul hBn' hlin (norm_nonneg _) (by positivity)
      _ = 15 / 4 * (β * ε) * ‖e‖ := by ring
      _ ≤ ‖e‖ / 2 := by nlinarith [norm_nonneg e]
  have hx'b : x' ∈ ball xs ρ := by
    rw [mem_ball, dist_eq_norm]
    have := mem_ball_iff_norm.1 hx
    have := norm_nonneg e
    linarith
  refine ⟨hBi, hstep, ?_⟩
  -- the update
  set s := x' - x
  set y := r x' - r x
  have hsec2 := norm_sub_sub_apply_le_of_monotoneOn hr hω hωm hx hx'b
  rw [max_eq_left (by linarith [norm_nonneg e])] at hsec2
  have hsec2' : ‖y - A s‖ ≤ w * ‖s‖ := hsec2
  have hdec := goodBroydenUpdate_sub A B s y
  rw [← hB'] at hdec
  set d := frobeniusNorm ((B - A) ∘L (1 - (‖s‖ ^ 2)⁻¹ • rankOne ℝ s s))
  have hterm : frobeniusNorm ((‖s‖ ^ 2)⁻¹ • rankOne ℝ (y - A s) s) ≤ w := by
    rw [frobeniusNorm_smul, frobeniusNorm_rankOne, abs_of_nonneg (by positivity)]
    rcases eq_or_ne s 0 with hs0 | hs0
    · rw [hs0]
      simpa using hw0
    · have hsn : 0 < ‖s‖ ^ 2 := by positivity
      rw [inv_mul_le_iff₀ hsn]
      calc ‖y - A s‖ * ‖s‖ ≤ w * ‖s‖ * ‖s‖ :=
            mul_le_mul_of_nonneg_right hsec2' (norm_nonneg _)
        _ = ‖s‖ ^ 2 * w := by ring
  have hb : frobeniusNorm (B' - A) ≤ d + w := by
    rw [hdec]
    exact (frobeniusNorm_add_le _ _).trans (add_le_add le_rfl hterm)
  refine ⟨hb.trans (add_le_add (frobeniusNorm_comp_le _ _) le_rfl), ?_⟩
  -- the Dennis–Moré quantity
  have hpy := frobeniusNorm_sq_eq_comp_add (B - A) s
  have hd0 : 0 ≤ d := frobeniusNorm_nonneg _
  have hda : d ≤ frobeniusNorm (B - A) := frobeniusNorm_comp_le _ _
  set a := frobeniusNorm (B - A)
  set b := frobeniusNorm (B' - A)
  set t := ‖(B - A) s‖ ^ 2 / ‖s‖ ^ 2
  have ht : t = (a - d) * (a + d) := by rw [show t = a ^ 2 - d ^ 2 by linarith]; ring
  rw [ht]
  have h5 : a + d ≤ 4 * ε := by linarith
  have h6 : 0 ≤ a - d := by linarith
  have h7 : a - d ≤ a - b + w := by linarith
  calc (a - d) * (a + d) ≤ (a - d) * (4 * ε) := mul_le_mul_of_nonneg_left h5 h6
    _ ≤ (a - b + w) * (4 * ε) := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = 4 * ε * (a - b + w) := by ring

/-- **Local superlinear convergence of Broyden's method for a Dini modulus of continuity of the
Jacobian at `x⋆`**, with explicit constants (after [Broyden–Dennis–Moré][BroydenDennisMore1973]):
let `r x⋆ = 0`, let `r` have the derivative `J y` at every `y ∈ ball x⋆ ρ` with
`‖J y - J x⋆‖ ≤ ω ‖y - x⋆‖` there, `ω` monotone on `[0, ∞)`, let `J x⋆` be invertible with
`‖J x⋆⁻¹‖ ≤ β`, and let `10 β ε ≤ 1`, `δ < ρ` and `∑_{j < n} ω (2⁻ʲ δ) ≤ ε` for all `n`. Then
Broyden's method (11.24), (11.28) with unit steps, `x (k + 1) = x k - B k⁻¹ r (x k)` and
`B (k + 1) = B⁺` from the step and the change of `r`, started at `‖x 0 - x⋆‖ ≤ δ` with
`‖B 0 - J x⋆‖_F ≤ ε`, is well defined (every `B k` is invertible), halves the error at each
step, keeps `‖B k - J x⋆‖_F ≤ 2 ε`, converges to `x⋆`, and converges superlinearly,
`x (k + 1) - x⋆ = o(‖x k - x⋆‖)`. The proof is the bounded deterioration of the Frobenius errors,
`‖B (k + 1) - J x⋆‖_F ≤ ‖B k - J x⋆‖_F + ω ‖x k - x⋆‖`, whose squared decrements
`‖(B k - J x⋆) s k‖² / ‖s k‖²` are summable; this is the Dennis–Moré condition
(`ConvexAnalysis.isLittleO_sub_of_dennisMore`). The Lipschitz case is
`ConvexAnalysis.broyden_superlinear`. -/
theorem broyden_superlinear_of_modulus {ω : ℝ → ℝ} (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hω : ∀ y ∈ ball xs ρ, ‖J y - J xs‖ ≤ ω ‖y - xs‖) (hωm : MonotoneOn ω (Ici 0))
    (hrs : r xs = 0) (hA : (J xs).IsInvertible) (hβ : ‖(J xs).inverse‖ ≤ β)
    (hβε : 10 * β * ε ≤ 1) {δ : ℝ} (hδρ : δ < ρ)
    (hωS : ∀ n, ∑ j ∈ range n, ω ((1 / 2) ^ j * δ) ≤ ε) {x : ℕ → E} {B : ℕ → E →L[ℝ] E}
    (hx : ∀ k, x (k + 1) = x k - (B k).inverse (r (x k)))
    (hB : ∀ k, B (k + 1) = goodBroydenUpdate (B k) (x (k + 1) - x k) (r (x (k + 1)) - r (x k)))
    (hx₀ : ‖x 0 - xs‖ ≤ δ) (hB₀ : frobeniusNorm (B 0 - J xs) ≤ ε) :
    (∀ k, (B k).IsInvertible ∧ ‖x (k + 1) - xs‖ ≤ ‖x k - xs‖ / 2 ∧
      frobeniusNorm (B k - J xs) ≤ 2 * ε) ∧
    Tendsto x atTop (𝓝 xs) ∧ (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs := by
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hε0 : 0 ≤ ε := (frobeniusNorm_nonneg _).trans hB₀
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hx₀
  have hρ : 0 < ρ := hδ0.trans_lt hδρ
  have hω0 : 0 ≤ ω 0 := by simpa using hω xs (mem_ball_self hρ)
  set A := J xs
  set e : ℕ → ℝ := fun k ↦ ‖x k - xs‖
  set a : ℕ → ℝ := fun k ↦ frobeniusNorm (B k - A)
  set g : ℕ → ℝ := fun j ↦ ω ((1 / 2) ^ j * δ)
  have he0 : ∀ k, 0 ≤ e k := fun k ↦ norm_nonneg _
  have hg0 : ∀ j, 0 ≤ g j := fun j ↦
    hω0.trans (hωm (mem_Ici.2 le_rfl) (mem_Ici.2 (by positivity)) (by positivity))
  have hgε : ∀ k, g k ≤ ε := fun k ↦
    (Finset.single_le_sum (fun j _ ↦ hg0 j) (Finset.self_mem_range_succ k)).trans (hωS (k + 1))
  -- the invariant `e k ≤ 2⁻ᵏ δ` and `a k ≤ ε + ∑_{j<k} ω (2⁻ʲ δ)`
  have hinv : ∀ k, e k ≤ (1 / 2) ^ k * δ ∧ a k ≤ ε + ∑ j ∈ range k, g j ∧
      ∑ j ∈ range k, ω (e j) ≤ ∑ j ∈ range k, g j := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hx₀, by simpa using hB₀, by simp⟩
    | succ k ih =>
      have hek : e k ≤ δ := ih.1.trans (mul_le_of_le_one_left hδ0 (by
        exact pow_le_one₀ (by norm_num) (by norm_num)))
      have hxk : x k ∈ ball xs ρ := mem_ball_iff_norm.2 (hek.trans_lt hδρ)
      have hωk : ω (e k) ≤ g k := hωm (he0 k) (mem_Ici.2 (by positivity)) ih.1
      have hak : a k ≤ 2 * ε := by linarith [ih.2.1, hωS k]
      obtain ⟨-, h2, h3, -⟩ := broyden_step hr hω hωm hrs hA hβ hβε hxk
        (hωk.trans (hgε k)) hak (hx k) (hB k)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine ⟨?_, by linarith [ih.2.1], by linarith [ih.2.2]⟩
      rw [pow_succ]
      nlinarith [ih.1]
  have hbd : ∀ k, e k ≤ δ ∧ a k ≤ 2 * ε := fun k ↦
    ⟨(hinv k).1.trans (mul_le_of_le_one_left hδ0 (pow_le_one₀ (by norm_num) (by norm_num))),
      by linarith [(hinv k).2.1, hωS k]⟩
  have hst' := fun k ↦ broyden_step hr hω hωm hrs hA hβ hβε
    (mem_ball_iff_norm.2 ((hbd k).1.trans_lt hδρ))
    ((hωm (he0 k) (mem_Ici.2 (by positivity)) (hinv k).1).trans (hgε k)) (hbd k).2 (hx k) (hB k)
  refine ⟨fun k ↦ ⟨(hst' k).1, (hst' k).2.1, (hbd k).2⟩, ?_⟩
  -- convergence
  have hlim : Tendsto x atTop (𝓝 xs) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hinv k).1) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const δ
  refine ⟨hlim, ?_⟩
  -- the Dennis–Moré condition
  set s : ℕ → E := fun k ↦ x (k + 1) - x k
  set t : ℕ → ℝ := fun k ↦ ‖(B k - A) (s k)‖ ^ 2 / ‖s k‖ ^ 2
  have ht0 : ∀ k, 0 ≤ t k := fun k ↦ by positivity
  have hpart : ∀ n, ∑ k ∈ range n, t k ≤
      4 * ε * (a 0 - a n + ∑ k ∈ range n, ω (e k)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have := (hst' n).2.2.2
      nlinarith
  have hsum : Summable t := by
    refine summable_of_sum_range_le (c := 4 * ε * (ε + ε)) ht0 fun n ↦ (hpart n).trans ?_
    have ha : 0 ≤ a n := frobeniusNorm_nonneg _
    exact mul_le_mul_of_nonneg_left (show a 0 - a n + ∑ k ∈ range n, ω (e k) ≤ ε + ε by
      linarith [hB₀, (hinv n).2.2, hωS n]) (by positivity)
  have htt := hsum.tendsto_atTop_zero
  have hDM : (fun k ↦ (B k - A) (s k)) =o[atTop] s := by
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [htt.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c ^ 2))] with k hk
    rcases eq_or_ne (s k) 0 with h0 | h0
    · simp [h0]
    · have hsn : 0 < ‖s k‖ ^ 2 := by positivity
      have h1 : ‖(B k - A) (s k)‖ ^ 2 ≤ (c * ‖s k‖) ^ 2 := by
        rw [mul_pow]
        exact (div_le_iff₀ hsn).1 hk
      exact abs_le_of_sq_le_sq' h1 (by positivity) |>.2
  have hG : HasFDerivAt r A xs := hr xs (mem_ball_self hρ)
  have hAμ : ∀ v, (β + 1)⁻¹ * ‖v‖ ≤ ‖A v‖ := fun v ↦ by
    rw [inv_mul_le_iff₀ (by positivity)]
    have := A.inverse.le_opNorm (A v)
    rw [hA.inverse_apply_self] at this
    nlinarith [norm_nonneg (A v), mul_le_mul_of_nonneg_right hβ (norm_nonneg (A v))]
  refine isLittleO_sub_of_dennisMore (p := s) hG hrs (fun k ↦ by simp [s]) (fun k ↦ ?_) hlim
    (by positivity) hAμ hDM
  simp only [s]
  rw [hx k, sub_sub_cancel_left, map_neg, (hst' k).1.self_apply_inverse]

/-- **Local superlinear convergence of Broyden's method** [NW, Theorem 11.5][NW], with explicit
constants (after [Broyden–Dennis–Moré][BroydenDennisMore1973]): let `r x⋆ = 0`,
let `r` have the derivative `J y` at every `y ∈ ball x⋆ ρ` with `‖J y - J x⋆‖ ≤ L ‖y - x⋆‖`
there, let `J x⋆` be invertible with `‖J x⋆⁻¹‖ ≤ β`, and let `10 β ε ≤ 1`, `2 |L| δ ≤ ε`,
`δ < ρ`. Then Broyden's method (11.24), (11.28) with unit steps, started at `‖x 0 - x⋆‖ ≤ δ`
with `‖B 0 - J x⋆‖_F ≤ ε`, is well defined (every `B k` is invertible), halves the error at each
step, keeps `‖B k - J x⋆‖_F ≤ 2 ε`, converges to `x⋆`, and converges superlinearly,
`x (k + 1) - x⋆ = o(‖x k - x⋆‖)`. The case `ω t = |L| t` of
`ConvexAnalysis.broyden_superlinear_of_modulus`. -/
theorem broyden_superlinear (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖J y - J xs‖ ≤ L * ‖y - xs‖) (hrs : r xs = 0)
    (hA : (J xs).IsInvertible) (hβ : ‖(J xs).inverse‖ ≤ β) (hβε : 10 * β * ε ≤ 1) {δ : ℝ}
    (hδρ : δ < ρ) (hLδ : 2 * |L| * δ ≤ ε) {x : ℕ → E} {B : ℕ → E →L[ℝ] E}
    (hx : ∀ k, x (k + 1) = x k - (B k).inverse (r (x k)))
    (hB : ∀ k, B (k + 1) = goodBroydenUpdate (B k) (x (k + 1) - x k) (r (x (k + 1)) - r (x k)))
    (hx₀ : ‖x 0 - xs‖ ≤ δ) (hB₀ : frobeniusNorm (B 0 - J xs) ≤ ε) :
    (∀ k, (B k).IsInvertible ∧ ‖x (k + 1) - xs‖ ≤ ‖x k - xs‖ / 2 ∧
      frobeniusNorm (B k - J xs) ≤ 2 * ε) ∧
    Tendsto x atTop (𝓝 xs) ∧ (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hx₀
  refine broyden_superlinear_of_modulus (ω := fun t ↦ |L| * t) hr
    (fun y hy ↦ (hL y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)))
    (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h (abs_nonneg L)) hrs hA hβ hβε hδρ
    (fun n ↦ ?_) hx hB hx₀ hB₀
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right (sum_geometric_two_le n) hδ0
  have := mul_le_mul_of_nonneg_left this (abs_nonneg L)
  linarith

/-- **Local superlinear convergence of Broyden's method under a Dini condition**: let
`r x⋆ = 0`, let `r` have the derivative `J y` at every `y ∈ ball x⋆ ρ` (`ρ > 0`) with
`‖J y - J x⋆‖ ≤ ω ‖y - x⋆‖` there, `ω` monotone on `[0, ∞)` with `∑ j, ω (2⁻ʲ ρ) < ∞` (for
instance `ω t = L tᵖ`, `p > 0`), and let `J x⋆` be invertible. There are `ε, δ > 0` such that
Broyden's method (11.24), (11.28) from `‖x 0 - x⋆‖ ≤ δ` and `‖B 0 - J x⋆‖ ≤ ε` (operator norm,
(11.32)) is well defined and converges superlinearly to `x⋆`. -/
theorem broyden_exists_superlinear_of_summable {ω : ℝ → ℝ} (hρ : 0 < ρ)
    (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hω : ∀ y ∈ ball xs ρ, ‖J y - J xs‖ ≤ ω ‖y - xs‖) (hωm : MonotoneOn ω (Ici 0))
    (hωs : Summable fun j ↦ ω ((1 / 2) ^ j * ρ)) (hrs : r xs = 0) (hA : (J xs).IsInvertible) :
    ∃ ε > 0, ∃ δ > 0, ∀ (x : ℕ → E) (B : ℕ → E →L[ℝ] E),
      (∀ k, x (k + 1) = x k - (B k).inverse (r (x k))) →
      (∀ k, B (k + 1) = goodBroydenUpdate (B k) (x (k + 1) - x k) (r (x (k + 1)) - r (x k))) →
      ‖x 0 - xs‖ ≤ δ → ‖B 0 - J xs‖ ≤ ε →
      (∀ k, (B k).IsInvertible) ∧ Tendsto x atTop (𝓝 xs) ∧
        (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs := by
  set β := ‖(J xs).inverse‖
  have hβ0 : 0 ≤ β := norm_nonneg _
  set εF := 1 / (10 * (β + 1))
  have hεF : 0 < εF := by positivity
  set n := √(Module.finrank ℝ E)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hω0 : 0 ≤ ω 0 := by simpa using hω xs (mem_ball_self hρ)
  set g : ℕ → ℝ := fun j ↦ ω ((1 / 2) ^ j * ρ)
  have hg0 : ∀ j, 0 ≤ g j := fun j ↦
    hω0.trans (hωm (mem_Ici.2 le_rfl) (mem_Ici.2 (by positivity)) (by positivity))
  -- a tail of the Dini sum below `εF`
  obtain ⟨m, hm⟩ := ((tendsto_sum_nat_add g).eventually (ge_mem_nhds hεF)).exists
  set δ := (1 / 2) ^ (m + 1) * ρ
  have hδ : 0 < δ := by positivity
  have hδρ : δ < ρ := by
    have : (1 / 2 : ℝ) ^ (m + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    nlinarith
  refine ⟨εF / (n + 1), by positivity, δ, hδ, fun x B hx hB hx₀ hB₀ ↦ ?_⟩
  have hβε : 10 * β * εF ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hS : ∀ k, ∑ j ∈ range k, ω ((1 / 2) ^ j * δ) ≤ εF := fun k ↦ by
    have hs' : Summable fun j ↦ g (j + m) := (summable_nat_add_iff m).2 hωs
    refine le_trans ?_ ((hs'.sum_le_tsum (range k) fun j _ ↦ hg0 _).trans hm)
    refine Finset.sum_le_sum fun j _ ↦
      hωm (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) ?_
    rw [show (1 / 2 : ℝ) ^ j * δ = (1 / 2) * ((1 / 2) ^ (j + m) * ρ) by
      simp only [δ]; ring]
    have : 0 ≤ (1 / 2 : ℝ) ^ (j + m) * ρ := by positivity
    linarith
  have hBF : frobeniusNorm (B 0 - J xs) ≤ εF := by
    refine (frobeniusNorm_le_sqrt_finrank_mul _).trans ?_
    calc n * ‖B 0 - J xs‖ ≤ n * (εF / (n + 1)) := mul_le_mul_of_nonneg_left hB₀ hn
      _ ≤ εF := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  obtain ⟨h1, h2, h3⟩ := broyden_superlinear_of_modulus hr hω hωm hrs hA le_rfl hβε hδρ hS hx hB
    hx₀ hBF
  exact ⟨fun k ↦ (h1 k).1, h2, h3⟩

/-- **Local superlinear convergence of Broyden's method** [NW, Theorem 11.5][NW]: let `r x⋆ = 0`,
let `r` have the derivative `J y` at every `y ∈ ball x⋆ ρ` (`ρ > 0`) with
`‖J y - J x⋆‖ ≤ L ‖y - x⋆‖` there, and let `J x⋆` be invertible. There are `ε, δ > 0` such that
Broyden's method (11.24), (11.28) from `‖x 0 - x⋆‖ ≤ δ` and `‖B 0 - J x⋆‖ ≤ ε` (operator norm,
(11.32)) is well defined and converges superlinearly to `x⋆`. NW assume the hypotheses of
Theorem 11.2 and give no proof; the proofs they cite (Dennis–Schnabel, Kelley) assume a Lipschitz
Jacobian, and the Lipschitz condition at `x⋆` used here suffices; a Dini modulus is enough
(`ConvexAnalysis.broyden_exists_superlinear_of_summable`). Constants:
`ConvexAnalysis.broyden_superlinear`. -/
theorem broyden_exists_superlinear (hρ : 0 < ρ) (hr : ∀ y ∈ ball xs ρ, HasFDerivAt r (J y) y)
    (hL : ∀ y ∈ ball xs ρ, ‖J y - J xs‖ ≤ L * ‖y - xs‖) (hrs : r xs = 0)
    (hA : (J xs).IsInvertible) :
    ∃ ε > 0, ∃ δ > 0, ∀ (x : ℕ → E) (B : ℕ → E →L[ℝ] E),
      (∀ k, x (k + 1) = x k - (B k).inverse (r (x k))) →
      (∀ k, B (k + 1) = goodBroydenUpdate (B k) (x (k + 1) - x k) (r (x (k + 1)) - r (x k))) →
      ‖x 0 - xs‖ ≤ δ → ‖B 0 - J xs‖ ≤ ε →
      (∀ k, (B k).IsInvertible) ∧ Tendsto x atTop (𝓝 xs) ∧
        (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs :=
  broyden_exists_superlinear_of_summable (ω := fun t ↦ |L| * t) hρ hr
    (fun y hy ↦ (hL y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)))
    (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h (abs_nonneg L))
    ((summable_geometric_two.mul_right ρ).mul_left |L|) hrs hA

end Convergence

/-- **Broyden's method** [NW, (11.24), (11.28)][NW] with unit steps: the pairs `(x k, B k)` from
`(x₀, B₀)`, with `x (k + 1) = x k - B k⁻¹ r (x k)` (`ContinuousLinearMap.inverse`, `0` where
`B k` is not invertible) and `B (k + 1)` Broyden's update with `s k = x (k + 1) - x k` and
`y k = r (x (k + 1)) - r (x k)`. -/
noncomputable def broydenSeq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : E → E) (x₀ : E) (B₀ : E →L[ℝ] E) : ℕ → E × (E →L[ℝ] E)
  | 0 => (x₀, B₀)
  | k + 1 =>
    let x' := (broydenSeq r x₀ B₀ k).1 - (broydenSeq r x₀ B₀ k).2.inverse
      (r (broydenSeq r x₀ B₀ k).1)
    (x', goodBroydenUpdate (broydenSeq r x₀ B₀ k).2 (x' - (broydenSeq r x₀ B₀ k).1)
      (r x' - r (broydenSeq r x₀ B₀ k).1))

section Seq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : E → E} {x₀ : E}
  {B₀ : E →L[ℝ] E}

/-- The iterates of `ConvexAnalysis.broydenSeq` satisfy (11.24). -/
theorem broydenSeq_succ_fst (k : ℕ) :
    (broydenSeq r x₀ B₀ (k + 1)).1 =
      (broydenSeq r x₀ B₀ k).1 - (broydenSeq r x₀ B₀ k).2.inverse (r (broydenSeq r x₀ B₀ k).1) :=
  rfl

/-- The matrices of `ConvexAnalysis.broydenSeq` satisfy (11.28). -/
theorem broydenSeq_succ_snd (k : ℕ) :
    (broydenSeq r x₀ B₀ (k + 1)).2 = goodBroydenUpdate (broydenSeq r x₀ B₀ k).2
      ((broydenSeq r x₀ B₀ (k + 1)).1 - (broydenSeq r x₀ B₀ k).1)
      (r (broydenSeq r x₀ B₀ (k + 1)).1 - r (broydenSeq r x₀ B₀ k).1) :=
  rfl

end Seq

end ConvexAnalysis
