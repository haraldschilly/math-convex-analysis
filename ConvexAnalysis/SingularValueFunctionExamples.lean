/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.SingularValueFunction
public import ConvexAnalysis.SpectralFunctionExamples

/-!
# Examples of functions of the singular values

Conjugates, proximal operators and projections for functions of the singular values of real `m × n`
matrices, from the results of `SingularValueFunction.lean`: separable functions, the nuclear norm,
the spectral norm, and the nearest matrix of a given rank.

## Main definitions

* `ConvexAnalysis.nuclearNorm`: the sum of the singular values.
* `ConvexAnalysis.entryRestriction Ω`: the linear map that keeps the entries of a matrix in `Ω`.

## Main statements

* `ConvexAnalysis.prox_sum_singularValueVector`,
  `ConvexAnalysis.fenchelConjugate_sum_singularValueVector`: for `F X = ∑ i, φ (σ i X)` with even
  `φ`, the proximal operator is `U diag(prox_φ (v j)) Vᵀ` and the conjugate is `∑ i, φ* (σ i Y)`.
* `ConvexAnalysis.prox_const_mul_nuclearNorm`: **singular value thresholding**, the proximal
  operator of the nuclear norm.
* `ConvexAnalysis.nuclearNorm_add_le`, `ConvexAnalysis.nuclearNorm_smul`,
  `ConvexAnalysis.nuclearNorm_eq_zero_iff`: the nuclear norm is a norm;
  `ConvexAnalysis.convexOn_nuclearNorm`, `ConvexAnalysis.continuous_nuclearNorm`: it is convex and
  continuous;
  `ConvexAnalysis.nuclearNorm_symmetricMatrices`: its value for symmetric matrices;
  `ConvexAnalysis.fenchelConjugate_nuclearNorm`: its conjugate is the indicator function of the
  matrices with singular values at most `1`.
* `ConvexAnalysis.ista_rate_nuclearNorm`, `ConvexAnalysis.ista_rate_matrixCompletion`: the rate of
  the proximal gradient method for `‖A Z - b‖² / 2 + μ ‖Z‖_*`, and for **matrix completion**;
  `ConvexAnalysis.proxGradStep_mul_nuclearNorm`: one step.
* `ConvexAnalysis.singularValueVector_le_iff`: the largest singular value is the operator norm for
  Euclidean norms.
* `ConvexAnalysis.prox_convexIndicator_singularValueVector_le`,
  `ConvexAnalysis.prox_const_mul_iSup_singularValueVector`: the projection onto a ball of the
  spectral norm, and the proximal operator of this norm, from that of the maximum norm
  `ConvexAnalysis.prox_const_mul_iSup_abs`.
* `ConvexAnalysis.norm_sub_mul_diagonal_mul_transpose_le_of_rank_le`: the **Eckart–Young theorem**
  for the Frobenius norm.

## Implementation notes

**Compact decompositions.** The results on separable functions and on the spectral norm take
`X = U diag(v) Vᵀ` with any number of orthonormal columns, so a singular value decomposition with
`rank X` columns can be used. This works since an even proper convex `φ` has `prox_φ 0 = 0`, so that
zeros can be added to `v`.

**The spectral norm.** The operator norm is not used as an instance: in the scope
`Matrix.Norms.Frobenius` the norm of a matrix is the Frobenius norm, see `SpectralFunction.lean`.
The largest singular value is written `⨆ i, singularValueVector X i`, which is `0` if there is none.
Beck gives its proximal operator through the projection onto the `ℓ₁` ball; here it is a cut at a
level `μ`, which is an argument of the theorem; `ConvexAnalysis.exists_nonneg_sum_max_abs_sub_eq`
shows that it exists.

**Mathlib** has neither the nuclear norm nor these results (searched on 2026-12-26).

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Section 7.3.
* [J.-F. Cai, E. J. Candès, Z. Shen, *A singular value thresholding algorithm for matrix
  completion*][CaiCandesShen2010], SIAM J. Optim. 20 (2010).
* [L. Mirsky, *Symmetric gauge functions and unitarily invariant norms*][Mirsky1960], Quart. J.
  Math. 11 (1960).

## Tags

nuclear norm, trace norm, spectral norm, singular value thresholding, soft thresholding,
Eckart–Young theorem, low rank approximation
-/

@[expose] public section

open Set Matrix WithLp
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace ConvexAnalysis

variable {m n ι κ : Type*} [Fintype m] [Fintype n] [Fintype ι] [Fintype κ]

/-! ### Even convex functions on the line -/

section Even

variable {φ : ℝ → EReal}

/-- An even convex function on `ℝ` has the minimizer `0`. -/
theorem ConvexFun.apply_zero_le_of_even (hc : ConvexFun φ) (hφ : ∀ t, φ (-t) = φ t) (t : ℝ) :
    φ 0 ≤ φ t := by
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
  have := hc.apply_smul_add_smul_le (x := t) (y := -t) (a := 1 / 2) (b := 1 / 2) hr.le
    ((hφ t).trans_le hr.le) (by norm_num) (by norm_num) (by norm_num)
  convert this using 2
  · simp
  · ring

/-- The proximal operator of an even proper convex function on `ℝ` maps `0` to `0`. -/
theorem ConvexFun.prox_zero_of_even (hc : ConvexFun φ) (hp : IsProper φ)
    (hφ : ∀ t, φ (-t) = φ t) : prox φ 0 = 0 := by
  refine HasSubgradientAt.prox_eq ?_
  obtain ⟨h1, t, ht⟩ := hp
  refine ⟨lt_of_le_of_lt (hc.apply_zero_le_of_even hφ t) ht, h1 0, fun y ↦ ?_⟩
  simpa using hc.apply_zero_le_of_even hφ y

end Even

variable [DecidableEq n]

/-! ### Separable functions of the singular values -/

section Separable

variable [DecidableEq κ] {φ : ℝ → EReal} {X : Matrix m n ℝ} {U : Matrix m κ ℝ} {V : Matrix n κ ℝ}
  {v : κ → ℝ}

omit [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq κ] in
private theorem comp_extend {α β : Type*} {k : ℕ} (e : κ ↪ Fin k) (φ : α → β) (v : κ → α) (a : α) :
    (fun i ↦ φ (Function.extend e v (fun _ ↦ a) i)) =
      Function.extend e (fun j ↦ φ (v j)) fun _ ↦ φ a := by
  funext i
  by_cases h : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := h
    simp [e.injective.extend_apply]
  · simp [Function.extend_apply' _ _ _ h]

/-- **The value of a separable function of the singular values**: for even `φ` with `φ 0 = 0` and
`X = U diag(v) Vᵀ` with orthonormal columns, `∑ i, φ (σ i X) = ∑ j, φ (v j)`. The number of columns
of `U` and `V` is arbitrary. -/
theorem sum_apply_singularValueVector_eq (hφ : ∀ t, φ (-t) = φ t) (h0 : φ 0 = 0) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hX : X = U * diagonal v * Vᵀ) :
    ∑ i, φ (singularValueVector X i) = ∑ j, φ (v j) := by
  obtain ⟨e, U₁, V₁, hU₁, hV₁, h⟩ := exists_mul_diagonal_mul_transpose_eq_extend hU hV
  rw [(isAbsPermSymmetric_sum hφ).comp_singularValueVector_eq hU₁ hV₁ (hX.trans (h v))]
  refine (Fintype.sum_of_injective e e.injective _ _ (fun i hi ↦ ?_) fun j ↦ ?_).symm
  · change φ (Function.extend e v 0 i) = 0
    rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, h0]
  · change _ = φ (Function.extend e v 0 (e j))
    rw [e.injective.extend_apply]

/-- **The conjugate of a separable function of the singular values**: the conjugate of
`X ↦ ∑ i, φ (σ i X)` is `Y ↦ ∑ i, φ* (σ i Y)`, for even proper `φ`. -/
theorem fenchelConjugate_sum_singularValueVector (hp : IsProper φ) (hφ : ∀ t, φ (-t) = φ t)
    (Y : Matrix m n ℝ) :
    fenchelConjugate (fun X : Matrix m n ℝ ↦ ∑ i, φ (singularValueVector X i)) Y =
      ∑ i, fenchelConjugate φ (singularValueVector Y i) := by
  rw [(isAbsPermSymmetric_sum hφ).fenchelConjugate_comp_singularValueVector,
    fenchelConjugate_sum_apply_euclideanSpace fun _ ↦ hp]

/-- `X ↦ ∑ i, φ (σ i X)` is convex for even convex `φ`. -/
theorem convexFun_sum_singularValueVector (hc : ConvexFun φ) (hbot : ∀ x, ⊥ < φ x)
    (hφ : ∀ t, φ (-t) = φ t) :
    ConvexFun fun X : Matrix m n ℝ ↦ ∑ i, φ (singularValueVector X i) :=
  (isAbsPermSymmetric_sum hφ).convexFun_comp_singularValueVector_iff.2
    (convexFun_sum_apply_euclideanSpace (fun _ ↦ hc) fun _ ↦ hbot)

/-- `X ↦ ∑ i, φ (σ i X)` is lower semicontinuous for even lower semicontinuous `φ`. -/
theorem lowerSemicontinuous_sum_singularValueVector (hl : LowerSemicontinuous φ)
    (hφ : ∀ t, φ (-t) = φ t) :
    LowerSemicontinuous fun X : Matrix m n ℝ ↦ ∑ i, φ (singularValueVector X i) :=
  (isAbsPermSymmetric_sum hφ).lowerSemicontinuous_comp_singularValueVector_iff.2
    (lowerSemicontinuous_sum_apply_euclideanSpace fun _ ↦ hl)

/-- **The proximal operator of a separable function of the singular values**: for
`F Z = ∑ i, φ (σ i Z)` with an even proper lower semicontinuous convex `φ`, and `X = U diag(v) Vᵀ`
with orthonormal columns, it is `U diag(prox_φ (v j)) Vᵀ`. The number of columns of `U` and `V` is
arbitrary, so that it can be the rank of `X`. -/
theorem prox_sum_singularValueVector (hc : ConvexFun φ) (hl : LowerSemicontinuous φ)
    (hp : IsProper φ) (hφ : ∀ t, φ (-t) = φ t) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal v * Vᵀ) :
    prox (fun Z : Matrix m n ℝ ↦ ∑ i, φ (singularValueVector Z i)) X =
      U * diagonal (fun j ↦ prox φ (v j)) * Vᵀ := by
  obtain ⟨e, U₁, V₁, hU₁, hV₁, h⟩ := exists_mul_diagonal_mul_transpose_eq_extend hU hV
  rw [(isAbsPermSymmetric_sum hφ).prox_comp_singularValueVector
    (convexFun_sum_apply_euclideanSpace (fun _ ↦ hc) fun _ ↦ hp.1)
    (isProper_sum_apply_euclideanSpace fun _ ↦ hp) hU₁ hV₁ (hX.trans (h v)),
    prox_sum_apply_euclideanSpace (fun _ ↦ hc) (fun _ ↦ hl) fun _ ↦ hp, h]
  congr 3
  refine (comp_extend e (prox φ) v 0).trans ?_
  rw [hc.prox_zero_of_even hp hφ]
  rfl

end Separable

private theorem sum_convexIndicator_apply (C : Set ℝ) (Y : Matrix m n ℝ) :
    ∑ i, convexIndicator C (singularValueVector Y i) =
      convexIndicator {Z : Matrix m n ℝ | ∀ i, singularValueVector Z i ∈ C} Y := by
  by_cases h : ∀ i, singularValueVector Y i ∈ C
  · rw [convexIndicator_of_mem h]
    exact Finset.sum_eq_zero fun i _ ↦ convexIndicator_of_mem (h i)
  · rw [convexIndicator_of_notMem h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [← top_le_iff, ← convexIndicator_of_notMem hi]
    exact Finset.single_le_sum (f := fun i ↦ convexIndicator C (singularValueVector Y i))
      (fun j _ ↦ convexIndicator_nonneg _ _) (Finset.mem_univ i)

/-! ### The nuclear norm -/

section NuclearNorm

/-- The **nuclear norm** `‖X‖_* = ∑ i, σ i X`, the sum of the singular values. -/
noncomputable def nuclearNorm (X : Matrix m n ℝ) : ℝ := ∑ i, singularValueVector X i

/-- The nuclear norm with absolute values, the form of a separable function. -/
theorem nuclearNorm_eq_sum_abs_singularValueVector (X : Matrix m n ℝ) :
    nuclearNorm X = ∑ i, |singularValueVector X i| :=
  Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (singularValueVector_nonneg X i)).symm

private theorem coe_mul_nuclearNorm (τ : ℝ) : (fun Z : Matrix m n ℝ ↦
    ((τ * nuclearNorm Z : ℝ) : EReal)) =
      fun Z ↦ ∑ i, (fun t : ℝ ↦ ((τ * |t| : ℝ) : EReal)) (singularValueVector Z i) := by
  funext Z
  rw [nuclearNorm_eq_sum_abs_singularValueVector, Finset.mul_sum, EReal.coe_finsetSum]

private theorem convexFun_mul_abs {τ : ℝ} (hτ : 0 ≤ τ) :
    ConvexFun fun t : ℝ ↦ ((τ * |t| : ℝ) : EReal) :=
  convexFun_coe_iff.2 ((convexOn_norm convex_univ).smul hτ)

/-- The nuclear norm of `U diag(v) Vᵀ` is `∑ j, |v j|`, for matrices `U`, `V` with orthonormal
columns. For a symmetric matrix it is the sum of the absolute values of the eigenvalues. -/
theorem nuclearNorm_eq_sum_abs [DecidableEq κ] {X : Matrix m n ℝ} {U : Matrix m κ ℝ}
    {V : Matrix n κ ℝ} {v : κ → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal v * Vᵀ) : nuclearNorm X = ∑ j, |v j| := by
  have h := sum_apply_singularValueVector_eq (φ := fun t : ℝ ↦ ((|t| : ℝ) : EReal))
    (fun t ↦ by rw [abs_neg]) (by simp) hU hV hX
  rw [← EReal.coe_finsetSum, ← EReal.coe_finsetSum, EReal.coe_eq_coe_iff] at h
  rw [nuclearNorm_eq_sum_abs_singularValueVector, h]

/-- The nuclear norm of a symmetric matrix is the sum of the absolute values of its eigenvalues. -/
theorem nuclearNorm_symmetricMatrices (X : symmetricMatrices n) :
    nuclearNorm (X : Matrix n n ℝ) = ∑ i, |eigenvalueVector X i| := by
  obtain ⟨U, hU, hX⟩ := exists_eq_mul_diagonal_eigenvalueVector X
  have hU' := (mem_orthogonalGroup_iff' _ _).1 hU
  exact nuclearNorm_eq_sum_abs hU' hU' hX

/-- The nuclear norm is a seminorm. -/
theorem exists_seminorm_nuclearNorm :
    ∃ Ψ : Seminorm ℝ (Matrix m n ℝ), ∀ X, Ψ X = nuclearNorm X := by
  let Φ : Seminorm ℝ (EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) :=
    Seminorm.of (fun x ↦ ∑ i, |x i|) (fun x y ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ abs_add_le _ _) fun a x ↦ by
      simp [abs_mul, Finset.mul_sum]
  obtain ⟨Ψ, hΨ⟩ := exists_seminorm_singularValueVector (m := m) (n := n) Φ
    ⟨fun σ x ↦ congrArg _ (Equiv.sum_comp σ fun i ↦ |x i|), fun x ↦ by
      change ((∑ i, |(|x i|)| : ℝ) : EReal) = ((∑ i, |x i| : ℝ) : EReal)
      simp only [abs_abs]⟩
  exact ⟨Ψ, fun X ↦ (hΨ X).trans (nuclearNorm_eq_sum_abs_singularValueVector X).symm⟩

/-- **The triangle inequality for the nuclear norm.** -/
theorem nuclearNorm_add_le (X Y : Matrix m n ℝ) :
    nuclearNorm (X + Y) ≤ nuclearNorm X + nuclearNorm Y := by
  obtain ⟨Ψ, hΨ⟩ := exists_seminorm_nuclearNorm (m := m) (n := n)
  rw [← hΨ, ← hΨ, ← hΨ]
  exact map_add_le_add Ψ X Y

/-- The nuclear norm is absolutely homogeneous. -/
theorem nuclearNorm_smul (c : ℝ) (X : Matrix m n ℝ) :
    nuclearNorm (c • X) = |c| * nuclearNorm X := by
  obtain ⟨Ψ, hΨ⟩ := exists_seminorm_nuclearNorm (m := m) (n := n)
  rw [← hΨ, ← hΨ, map_smul_eq_mul, Real.norm_eq_abs]

/-- The nuclear norm vanishes only at `0`. -/
theorem nuclearNorm_eq_zero_iff {X : Matrix m n ℝ} : nuclearNorm X = 0 ↔ X = 0 := by
  constructor
  · intro h
    rw [nuclearNorm, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ singularValueVector_nonneg X i] at h
    rw [← norm_eq_zero, ← norm_singularValueVector, norm_eq_zero]
    ext i
    exact h i (Finset.mem_univ i)
  · rintro rfl
    simpa using nuclearNorm_smul (m := m) (n := n) 0 0

/-- The nuclear norm is nonnegative. -/
theorem nuclearNorm_nonneg (X : Matrix m n ℝ) : 0 ≤ nuclearNorm X :=
  Finset.sum_nonneg fun i _ ↦ singularValueVector_nonneg X i

/-- **The nuclear norm is convex.** -/
theorem convexOn_nuclearNorm : ConvexOn ℝ univ (nuclearNorm (m := m) (n := n)) := by
  obtain ⟨Ψ, hΨ⟩ := exists_seminorm_nuclearNorm (m := m) (n := n)
  exact funext hΨ ▸ Ψ.convexOn

/-- The nuclear norm is continuous. -/
@[fun_prop]
theorem continuous_nuclearNorm : Continuous (nuclearNorm (m := m) (n := n)) :=
  continuous_finsetSum _ fun i _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_singularValueVector

/-- **Singular value thresholding** [CaiCandesShen2010, Theorem 2.1][CaiCandesShen2010]: for
`τ ≥ 0` and `X = U diag(v) Vᵀ` with orthonormal columns, the proximal operator of `τ ‖·‖_*` at `X`
is `U diag(soft_τ (v j)) Vᵀ`; part of [Beck, Example 7.30][Beck]. The number of columns of `U` and
`V` is arbitrary: the decomposition with as many columns as the rank of `X` suffices. -/
theorem prox_const_mul_nuclearNorm [DecidableEq κ] {τ : ℝ} (hτ : 0 ≤ τ) {X : Matrix m n ℝ}
    {U : Matrix m κ ℝ} {V : Matrix n κ ℝ} {v : κ → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal v * Vᵀ) :
    prox (fun Z : Matrix m n ℝ ↦ ((τ * nuclearNorm Z : ℝ) : EReal)) X =
      U * diagonal (fun j ↦ softThreshold τ (v j)) * Vᵀ := by
  rw [coe_mul_nuclearNorm, prox_sum_singularValueVector (convexFun_mul_abs hτ)
    (Continuous.lowerSemicontinuous_coe (by fun_prop)) (isProper_coe _)
    (fun t ↦ by rw [abs_neg]) hU hV hX]
  simp only [prox_const_mul_abs hτ]

/-- **The proximal gradient step for `f + μ ‖·‖_*`** with step size `γ`: a gradient step followed by
singular value thresholding at the level `γ μ`. -/
theorem proxGradStep_mul_nuclearNorm [DecidableEq κ] {γ μ : ℝ} (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (f' : Matrix m n ℝ → Matrix m n ℝ) {X : Matrix m n ℝ} {U : Matrix m κ ℝ} {V : Matrix n κ ℝ}
    {v : κ → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X - γ • f' X = U * diagonal v * Vᵀ) :
    proxGradStep f' (fun Z ↦ ((μ * nuclearNorm Z : ℝ) : EReal)) γ X =
      U * diagonal (fun j ↦ softThreshold (γ * μ) (v j)) * Vᵀ := by
  simp only [proxGradStep, ← EReal.coe_mul, ← mul_assoc]
  exact prox_const_mul_nuclearNorm (mul_nonneg hγ hμ) hU hV hX

/-- **The proximal gradient method for least squares with the nuclear norm**, a
special case of [Beck, Theorem 10.21][Beck]: for `F Z = ‖A Z - b‖² / 2 + μ ‖Z‖_*` with a linear map
`A` on matrices and the step size `γ`, `γ ‖A‖² ≤ 1`, the values satisfy
`F (x (N + 1)) - F Y ≤ ‖x 0 - Y‖² / (2 γ (N + 1))`. The theorem
`ConvexAnalysis.proxGradStep_mul_nuclearNorm` computes the steps. -/
theorem ista_rate_nuclearNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : Matrix m n ℝ →L[ℝ] H) (b : H) {γ μ : ℝ} (hμ : 0 ≤ μ) (hγ : 0 < γ)
    (hγA : γ * ‖A‖ ^ 2 ≤ 1) {x : ℕ → Matrix m n ℝ}
    (hx : ∀ k, x (k + 1) = proxGradStep (fun Z ↦ A.adjoint (A Z - b))
      (fun Z ↦ ((μ * nuclearNorm Z : ℝ) : EReal)) γ (x k)) (Y : Matrix m n ℝ) (N : ℕ) :
    ‖A (x (N + 1)) - b‖ ^ 2 / 2 + μ * nuclearNorm (x (N + 1)) -
        (‖A Y - b‖ ^ 2 / 2 + μ * nuclearNorm Y) ≤ ‖x 0 - Y‖ ^ 2 / (2 * γ * (N + 1)) :=
  ista_rate_coe (convexOn_norm_sub_sq_div_two A b) (hasGradientAt_norm_sub_sq_div_two A b)
    (norm_adjoint_apply_sub_sub_le A b) (convexOn_nuclearNorm.smul hμ)
    (continuous_nuclearNorm.const_mul μ).lowerSemicontinuous hγ hγA hx Y N

/-- **The nuclear norm is dual to the largest singular value**: `tr (Xᵀ Y) ≤ c ‖X‖_*` if all
singular values of `Y` are at most `c`. -/
theorem trace_transpose_mul_le_mul_nuclearNorm {Y : Matrix m n ℝ} {c : ℝ}
    (hY : ∀ i, singularValueVector Y i ≤ c) (X : Matrix m n ℝ) :
    trace (Xᵀ * Y) ≤ c * nuclearNorm X := by
  refine (trace_transpose_mul_le_sum_singularValues X Y).trans ?_
  rw [nuclearNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hY i) (singularValueVector_nonneg X i)

/-- **The conjugate of the nuclear norm** is the indicator function of the matrices whose singular
values are at most `1`, part of [Beck, Example 7.27][Beck]. -/
theorem fenchelConjugate_nuclearNorm :
    fenchelConjugate (fun X : Matrix m n ℝ ↦ ((nuclearNorm X : ℝ) : EReal)) =
      convexIndicator {Y | ∀ i, singularValueVector Y i ≤ 1} := by
  funext Y
  have e := coe_mul_nuclearNorm (m := m) (n := n) 1
  simp only [one_mul] at e
  rw [e, fenchelConjugate_sum_singularValueVector (isProper_coe _) (fun t ↦ by rw [abs_neg])]
  have h1 : fenchelConjugate (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) =
      convexIndicator (Metric.closedBall 0 1) := fenchelConjugate_norm
  rw [h1, sum_convexIndicator_apply]
  congr 1
  ext Z
  refine forall_congr' fun i ↦ ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (singularValueVector_nonneg Z i)]

end NuclearNorm

/-! ### Matrix completion -/

section MatrixCompletion

open Classical in
/-- The linear map that keeps the entries of a matrix at the positions in `Ω` and replaces the
others by `0`. -/
noncomputable def entryRestriction (Ω : Set (m × n)) : Matrix m n ℝ →L[ℝ] Matrix m n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ of fun i j ↦ if (i, j) ∈ Ω then X i j else 0
      map_add' := fun X Y ↦ by ext i j; by_cases h : (i, j) ∈ Ω <;> simp [h]
      map_smul' := fun c X ↦ by ext i j; by_cases h : (i, j) ∈ Ω <;> simp [h] }

variable (Ω : Set (m × n))

omit [DecidableEq n] in
open Classical in
/-- The entries of `entryRestriction Ω X`. -/
theorem entryRestriction_apply (X : Matrix m n ℝ) (i : m) (j : n) :
    entryRestriction Ω X i j = if (i, j) ∈ Ω then X i j else 0 := rfl

omit [DecidableEq n] in
/-- Restricting twice is restricting once. -/
@[simp]
theorem entryRestriction_entryRestriction (X : Matrix m n ℝ) :
    entryRestriction Ω (entryRestriction Ω X) = entryRestriction Ω X := by
  ext i j
  by_cases h : (i, j) ∈ Ω <;> simp [entryRestriction_apply, h]

omit [DecidableEq n] in
/-- `entryRestriction Ω` is self-adjoint. -/
@[simp]
theorem adjoint_entryRestriction : (entryRestriction Ω).adjoint = entryRestriction Ω := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun X Y ↦ ?_).symm
  simp only [inner_eq_trace, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (i, j) ∈ Ω <;> simp [entryRestriction_apply, h]

omit [DecidableEq n] in
/-- `entryRestriction Ω` has operator norm at most `1` for the Frobenius norm. -/
theorem norm_entryRestriction_le_one : ‖entryRestriction Ω‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ ?_
  -- `‖P X‖² = ⟪P X, X⟫ ≤ ‖P X‖ ‖X‖` for the self-adjoint idempotent map `P`
  rw [one_mul]
  have h : ‖entryRestriction Ω X‖ ^ 2 ≤ ‖entryRestriction Ω X‖ * ‖X‖ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 2 [← adjoint_entryRestriction]
    rw [ContinuousLinearMap.adjoint_inner_right, entryRestriction_entryRestriction]
    exact real_inner_le_norm _ _
  rcases (norm_nonneg (entryRestriction Ω X)).eq_or_lt' with h0 | h0
  · rw [h0]
    exact norm_nonneg X
  · rw [sq] at h
    exact le_of_mul_le_mul_left h h0

/-- **Matrix completion** by the proximal gradient method, a special case of
[Beck, Theorem 10.21][Beck]: the entries of `B` at the positions in `Ω` are known, and
`F Z = ‖(Z - B)_Ω‖² / 2 + μ ‖Z‖_*` is minimized. Each step adds `γ (B - x k)_Ω` and applies singular
value thresholding at the level `γ μ` (`ConvexAnalysis.proxGradStep_mul_nuclearNorm`). For
`0 < γ ≤ 1` the values satisfy `F (x (N + 1)) - F Y ≤ ‖x 0 - Y‖² / (2 γ (N + 1))`. The algorithm of
[CaiCandesShen2010] is a different one. -/
theorem ista_rate_matrixCompletion (B : Matrix m n ℝ) {γ μ : ℝ} (hμ : 0 ≤ μ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) {x : ℕ → Matrix m n ℝ}
    (hx : ∀ k, x (k + 1) = proxGradStep (fun Z ↦ entryRestriction Ω (Z - B))
      (fun Z ↦ ((μ * nuclearNorm Z : ℝ) : EReal)) γ (x k)) (Y : Matrix m n ℝ) (N : ℕ) :
    ‖entryRestriction Ω (x (N + 1) - B)‖ ^ 2 / 2 + μ * nuclearNorm (x (N + 1)) -
        (‖entryRestriction Ω (Y - B)‖ ^ 2 / 2 + μ * nuclearNorm Y) ≤
      ‖x 0 - Y‖ ^ 2 / (2 * γ * (N + 1)) := by
  have hA : γ * ‖entryRestriction Ω‖ ^ 2 ≤ 1 :=
    (mul_le_of_le_one_right hγ.le
      (pow_le_one₀ (norm_nonneg _) (norm_entryRestriction_le_one Ω))).trans hγ1
  have h := ista_rate_nuclearNorm (entryRestriction Ω) (entryRestriction Ω B) hμ hγ hA (x := x)
    (by simpa only [adjoint_entryRestriction, ← map_sub, entryRestriction_entryRestriction]
      using hx) Y N
  simpa only [← map_sub] using h

end MatrixCompletion

/-! ### The spectral norm -/

section SpectralNorm

omit [DecidableEq n] [Fintype n] in
/-- Multiplication by a matrix with orthonormal columns preserves the Euclidean norm. -/
theorem norm_toLp_mulVec_of_transpose_mul_self [DecidableEq ι] {U : Matrix m ι ℝ}
    (hU : Uᵀ * U = 1) (z : ι → ℝ) :
    ‖(toLp 2 (U *ᵥ z) : EuclideanSpace ℝ m)‖ = ‖(toLp 2 z : EuclideanSpace ℝ ι)‖ := by
  have h : (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z := by
    rw [dotProduct_mulVec, vecMul_mulVec, hU, vecMul_one]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simpa [dotProduct, pow_two] using h

/-- **The largest singular value is the operator norm**: `σ i X ≤ c` for all `i` iff
`‖X x‖ ≤ c ‖x‖` for all vectors `x`, with Euclidean norms and `c ≥ 0`. -/
theorem singularValueVector_le_iff {X : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    (∀ i, singularValueVector X i ≤ c) ↔
      ∀ x : EuclideanSpace ℝ n, ‖toEuclideanLin X x‖ ≤ c * ‖x‖ := by
  obtain ⟨U, V, hU, hV, hX⟩ := exists_eq_mul_diagonal_singularValueVector X
  have hx : ∀ x : EuclideanSpace ℝ n, ‖toEuclideanLin X x‖ =
      ‖(toLp 2 fun i ↦ singularValueVector X i * (Vᵀ *ᵥ x) i : EuclideanSpace ℝ _)‖ := fun x ↦ by
    rw [← norm_toLp_mulVec_of_transpose_mul_self hU, toLpLin_apply]
    congr 2
    conv_lhs => rw [hX]
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    congr 1
    funext i
    rw [mulVec_diagonal]
  constructor
  · intro h x
    have hB := (transpose_mul_self_eq_one_iff_orthonormal.1 hV).sum_inner_products_le
      (s := Finset.univ) x
    have hB' : ∑ i, (Vᵀ *ᵥ x) i ^ 2 ≤ ‖x‖ ^ 2 := by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_) hB
      rw [Real.norm_eq_abs, sq_abs]
      simp [PiLp.inner_apply, mulVec, dotProduct, mul_comm]
    rw [hx]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow]
    calc ∑ i, (singularValueVector X i * (Vᵀ *ᵥ x) i) ^ 2 ≤ ∑ i, c ^ 2 * (Vᵀ *ᵥ x) i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (singularValueVector_nonneg X i) (h i) 2) (sq_nonneg _)
      _ ≤ c ^ 2 * ‖x‖ ^ 2 := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hB' (sq_nonneg c)
  · intro h i
    have h1 := h (toLp 2 fun p ↦ V p i)
    rw [(transpose_mul_self_eq_one_iff_orthonormal.1 hV).1 i, mul_one, hx] at h1
    have h2 : (toLp 2 fun j ↦ singularValueVector X j * (Vᵀ *ᵥ fun p ↦ V p i) j :
        EuclideanSpace ℝ _) = EuclideanSpace.single i (singularValueVector X i) := by
      ext j
      have : (Vᵀ *ᵥ fun p ↦ V p i) j = (1 : Matrix _ _ ℝ) j i := by
        rw [← hV]
        rfl
      change singularValueVector X j * (Vᵀ *ᵥ fun p ↦ V p i) j = _
      rw [this, Matrix.one_apply]
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    change ‖(toLp 2 fun j ↦ singularValueVector X j * (Vᵀ *ᵥ fun p ↦ V p i) j :
      EuclideanSpace ℝ _)‖ ≤ c at h1
    rw [h2, PiLp.norm_single, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1

/-- **The projection onto the matrices of spectral norm at most `c`**, part of
[Beck, Example 7.31][Beck], cuts the singular values off:
for `X = U diag(v) Vᵀ` with orthonormal columns it is `U diag(max (-c) (min (v j) c)) Vᵀ`. -/
theorem prox_convexIndicator_singularValueVector_le [DecidableEq κ] {c : ℝ} (hc : 0 ≤ c)
    {X : Matrix m n ℝ} {U : Matrix m κ ℝ} {V : Matrix n κ ℝ} {v : κ → ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hX : X = U * diagonal v * Vᵀ) :
    prox (convexIndicator {Z : Matrix m n ℝ | ∀ i, singularValueVector Z i ≤ c}) X =
      U * diagonal (fun j ↦ max (-c) (min (v j) c)) * Vᵀ := by
  have hcc : -c ≤ c := by linarith
  have e : convexIndicator {Z : Matrix m n ℝ | ∀ i, singularValueVector Z i ≤ c} =
      fun Z ↦ ∑ i, convexIndicator (Icc (-c) c) (singularValueVector Z i) := by
    funext Z
    rw [sum_convexIndicator_apply]
    congr 1
    ext Z
    exact forall_congr' fun i ↦
      ⟨fun h ↦ ⟨(neg_nonpos.2 hc).trans (singularValueVector_nonneg Z i), h⟩, fun h ↦ h.2⟩
  rw [e, prox_sum_singularValueVector (convexFun_convexIndicator_iff.2 (convex_Icc _ _))
    (lowerSemicontinuous_convexIndicator_iff.2 isClosed_Icc)
    (isProper_convexIndicator_iff.2 (nonempty_Icc.2 hcc)) (fun t ↦ ?_) hU hV hX]
  · simp only [prox_convexIndicator_Icc hcc]
  · have : -t ∈ Icc (-c) c ↔ t ∈ Icc (-c) c := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h : t ∈ Icc (-c) c
    · rw [convexIndicator_of_mem h, convexIndicator_of_mem (this.2 h)]
    · rw [convexIndicator_of_notMem h, convexIndicator_of_notMem (mt this.1 h)]

omit [Fintype ι] in
/-- For every `α ≥ 0` there is a level `μ ≥ 0` as `ConvexAnalysis.prox_const_mul_iSup_abs` and
`ConvexAnalysis.prox_const_mul_iSup_singularValueVector` need it. -/
theorem exists_nonneg_sum_max_abs_sub_eq [Fintype ι] (x : ι → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ μ, 0 ≤ μ ∧ (∑ i, max (|x i| - μ) 0 = α ∨ μ = 0 ∧ ∑ i, |x i| ≤ α) := by
  rcases le_or_gt (∑ i, |x i|) α with h | h
  · exact ⟨0, le_rfl, Or.inr ⟨rfl, h⟩⟩
  · have : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
      exact h.not_ge hα
    obtain ⟨μ, hμ⟩ := exists_sum_max_sub_eq (fun i ↦ |x i|) hα
    refine ⟨μ, ?_, Or.inl hμ⟩
    by_contra! h0
    refine h.not_ge (hμ ▸ Finset.sum_le_sum fun i _ ↦ ?_)
    exact le_trans (by linarith) (le_max_left _ _)

/-- **The proximal operator of `α` times the maximum norm** of vectors, a variant of
[Beck, Example 6.48][Beck]: it cuts the coordinates off at the level `μ ≥ 0` with
`∑ i, max (|x i| - μ) 0 = α`, or at `μ = 0` if `∑ i, |x i| ≤ α`. Both imply `α ≥ 0`, and for every
`α ≥ 0` there is such a `μ`, `ConvexAnalysis.exists_nonneg_sum_max_abs_sub_eq`. -/
theorem prox_const_mul_iSup_abs {α μ : ℝ} (hμ : 0 ≤ μ) {x : EuclideanSpace ℝ ι}
    (h : ∑ i, max (|x i| - μ) 0 = α ∨ μ = 0 ∧ ∑ i, |x i| ≤ α) :
    prox (fun y : EuclideanSpace ℝ ι ↦ ((α * ⨆ i, |y i| : ℝ) : EReal)) x =
      toLp 2 fun i ↦ max (-μ) (min (x i) μ) := by
  have hd : ∀ t : ℝ, |t - max (-μ) (min t μ)| = max (|t| - μ) 0 ∧
      (t - max (-μ) (min t μ)) * max (-μ) (min t μ) = μ * max (|t| - μ) 0 := fun t ↦ by
    rcases le_total t (-μ) with h1 | h1
    · have h2 : |t| = -t := abs_of_nonpos (by linarith)
      rw [min_eq_left (by linarith), max_eq_left h1, h2, max_eq_left (by linarith),
        abs_of_nonpos (by linarith)]
      constructor <;> ring
    · rcases le_total t μ with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1, sub_self,
          max_eq_right (sub_nonpos.2 (abs_le.2 ⟨h1, h2⟩))]
        simp
      · rw [min_eq_right h2, max_eq_right (by linarith), abs_of_nonneg (a := t) (by linarith),
          max_eq_left (by linarith), abs_of_nonneg (by linarith)]
        exact ⟨rfl, mul_comm _ _⟩
  have hs : ∑ i, max (|x i| - μ) 0 ≤ α := by
    rcases h with h | ⟨rfl, h⟩
    · exact h.le
    · simpa using h
  have hα : 0 ≤ α := (Finset.sum_nonneg fun i _ ↦ le_max_right _ _).trans hs
  have hs' : μ * ∑ i, max (|x i| - μ) 0 = μ * α := by
    rcases h with h | ⟨rfl, -⟩
    · rw [h]
    · simp
  refine HasSubgradientAt.prox_eq ?_
  rw [hasSubgradientAt_coe_iff]
  intro y
  set p : EuclideanSpace ℝ ι := toLp 2 fun i ↦ max (-μ) (min (x i) μ)
  have hp : ⨆ i, |p i| ≤ μ := Real.iSup_le (fun i ↦ abs_le.2
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩) hμ
  have h1 : ⟪p, x - p⟫_ℝ = μ * α := by
    rw [← hs', Finset.mul_sum, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (hd (x i)).2
  have h2 : ⟪y, x - p⟫_ℝ ≤ α * ⨆ i, |y i| := by
    have hb : BddAbove (range fun i ↦ |y i|) := (finite_range _).bddAbove
    have h0 : 0 ≤ ⨆ i, |y i| := Real.iSup_nonneg fun i ↦ abs_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs h0)
    rw [Finset.sum_mul, PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← (hd (x i)).1]
    refine (le_abs_self _).trans ?_
    rw [Real.inner_apply, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_ciSup hb i) (abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left hp hα
  rw [inner_sub_left, h1]
  linarith

/-- **The proximal operator of `α` times the spectral norm**, the largest singular value,
part of [Beck, Example 7.30][Beck]: for `X = U diag(v) Vᵀ` with orthonormal columns it cuts the
entries of `v` off at a level `μ`, given as in `ConvexAnalysis.prox_const_mul_iSup_abs`; for every
`α ≥ 0` there is one, `ConvexAnalysis.exists_nonneg_sum_max_abs_sub_eq`. -/
theorem prox_const_mul_iSup_singularValueVector [DecidableEq κ] {α μ : ℝ} (hμ : 0 ≤ μ)
    {X : Matrix m n ℝ} {U : Matrix m κ ℝ} {V : Matrix n κ ℝ} {v : κ → ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hX : X = U * diagonal v * Vᵀ)
    (h : ∑ j, max (|v j| - μ) 0 = α ∨ μ = 0 ∧ ∑ j, |v j| ≤ α) :
    prox (fun Z : Matrix m n ℝ ↦ ((α * ⨆ i, singularValueVector Z i : ℝ) : EReal)) X =
      U * diagonal (fun j ↦ max (-μ) (min (v j) μ)) * Vᵀ := by
  have hα : 0 ≤ α := by
    rcases h with h | ⟨-, h⟩
    · exact h ▸ Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    · exact (Finset.sum_nonneg fun i _ ↦ abs_nonneg _).trans h
  -- fill up with zeros, which changes neither the sums nor the result
  obtain ⟨j, U₁, V₁, hU₁, hV₁, hUV⟩ := exists_mul_diagonal_mul_transpose_eq_extend hU hV
  have hsum : ∀ g : ℝ → ℝ, g 0 = 0 → ∑ i, g (Function.extend j v 0 i) = ∑ j, g (v j) :=
    fun g hg ↦ (Fintype.sum_of_injective j j.injective _ _ (fun i hi ↦ by
      rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, hg]) fun i ↦ by
      rw [j.injective.extend_apply]).symm
  have h' : ∑ i, max (|Function.extend j v 0 i| - μ) 0 = α ∨
      μ = 0 ∧ ∑ i, |Function.extend j v 0 i| ≤ α := by
    rwa [hsum (fun t ↦ max (|t| - μ) 0) (by simpa using hμ), hsum (fun t ↦ |t|) abs_zero]
  set f := fun y : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) ↦
    ((α * ⨆ i, |y i| : ℝ) : EReal)
  have e : (fun Z : Matrix m n ℝ ↦ ((α * ⨆ i, singularValueVector Z i : ℝ) : EReal)) =
      fun Z ↦ f (singularValueVector Z) := by
    funext Z
    simp only [f, abs_of_nonneg (singularValueVector_nonneg Z _)]
  have hs : IsAbsPermSymmetric f := by
    refine ⟨fun σ x ↦ ?_, fun x ↦ ?_⟩
    · simp only [f]
      rw [← σ.iSup_comp (g := fun i ↦ |x i|)]
    · simp only [f, abs_abs]
  have hconv : ConvexOn ℝ univ fun y : EuclideanSpace ℝ
      (Fin (min (Fintype.card m) (Fintype.card n))) ↦ α * ⨆ i, |y i| := by
    refine ConvexOn.smul hα ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    refine Real.iSup_le (fun i ↦ ?_) (add_nonneg
      (mul_nonneg ha (Real.iSup_nonneg fun i ↦ abs_nonneg _))
      (mul_nonneg hb (Real.iSup_nonneg fun i ↦ abs_nonneg _)))
    have hx := le_ciSup (f := fun i ↦ |x i|) (finite_range _).bddAbove i
    have hy := le_ciSup (f := fun i ↦ |y i|) (finite_range _).bddAbove i
    calc |(a • x + b • y) i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  rw [e, hs.prox_comp_singularValueVector (convexFun_coe_iff.2 hconv)
    (isProper_coe _) hU₁ hV₁ (hX.trans (hUV v)), prox_const_mul_iSup_abs hμ h', hUV]
  congr 3
  refine (comp_extend j (fun t ↦ max (-μ) (min t μ)) v 0).trans ?_
  simp only [min_eq_left hμ, max_eq_right (neg_nonpos.2 hμ)]
  rfl

end SpectralNorm

/-! ### Approximation by matrices of lower rank -/

section LowRank

/-- The singular values from the rank on are zero. -/
theorem singularValueVector_eq_zero_iff {X : Matrix m n ℝ}
    {i : Fin (min (Fintype.card m) (Fintype.card n))} :
    singularValueVector X i = 0 ↔ X.rank ≤ i := by
  rw [singularValueVector_apply, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    rank_eq_finrank_range_toLin X (EuclideanSpace.basisFun m ℝ).toBasis
      (EuclideanSpace.basisFun n ℝ).toBasis, toEuclideanLin_eq_toLin_orthonormal]

omit [Fintype m] [DecidableEq n] in
/-- The truncated matrix `U diag(v₁, …, v_r, 0, …, 0) Vᵀ` has rank at most `r`. -/
theorem rank_mul_diagonal_mul_transpose_le {k : ℕ} (U : Matrix m (Fin k) ℝ) (V : Matrix n (Fin k) ℝ)
    (v : Fin k → ℝ) (r : ℕ) :
    (U * diagonal (fun i ↦ if i.1 < r then v i else 0) * Vᵀ).rank ≤ r := by
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  rw [rank_diagonal, Fintype.card_subtype]
  calc _ ≤ (Finset.univ.filter fun i : Fin k ↦ i.1 < r).card :=
        Finset.card_le_card fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          by_contra h'
          simp [h'] at h
    _ ≤ (Finset.range r).card := Finset.card_le_card_of_injOn (fun i ↦ i.1)
        (fun i hi ↦ by simpa using hi) (Fin.val_injective.injOn)
    _ = r := Finset.card_range r

/-- **The Eckart–Young theorem** for the Frobenius norm: if `X = U diag(σ X) Vᵀ` is a singular value
decomposition, then the matrix `U diag(σ₁, …, σ_r, 0, …, 0) Vᵀ` is nearest to `X` among all matrices
of rank at most `r`; `ConvexAnalysis.rank_mul_diagonal_mul_transpose_le` shows that it is one of
them. Here it follows from the nonexpansiveness of the singular values [Mirsky1960]. -/
theorem norm_sub_mul_diagonal_mul_transpose_le_of_rank_le {X Y : Matrix m n ℝ} {r : ℕ}
    (hY : Y.rank ≤ r) {U : Matrix m (Fin (min (Fintype.card m) (Fintype.card n))) ℝ}
    {V : Matrix n (Fin (min (Fintype.card m) (Fintype.card n))) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hX : X = U * diagonal (singularValueVector X) * Vᵀ) :
    ‖X - U * diagonal (fun i ↦ if i.1 < r then singularValueVector X i else 0) * Vᵀ‖ ≤
      ‖X - Y‖ := by
  refine le_trans ?_ (norm_singularValueVector_sub_le X Y)
  set w : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) :=
    toLp 2 fun i ↦ if i.1 < r then singularValueVector X i else 0
  have e : X - U * diagonal w * Vᵀ = diagonalIsometry U V hU hV (singularValueVector X - w) := by
    rw [map_sub, diagonalIsometry_apply, diagonalIsometry_apply, ← hX]
  change ‖X - U * diagonal w * Vᵀ‖ ≤ _
  rw [e, LinearIsometry.norm_map]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [PiLp.sub_apply, PiLp.sub_apply]
  change (singularValueVector X i - if i.1 < r then singularValueVector X i else 0) ^ 2 ≤ _
  split_ifs with h
  · rw [sub_self, zero_pow two_ne_zero]
    positivity
  · rw [singularValueVector_eq_zero_iff.2 (hY.trans (not_lt.1 h))]

end LowRank

end ConvexAnalysis
