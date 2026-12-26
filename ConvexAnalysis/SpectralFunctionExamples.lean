/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.LegendreExamples
public import ConvexAnalysis.Lasso
public import ConvexAnalysis.Polar
public import ConvexAnalysis.ProxCalculus
public import ConvexAnalysis.Simplex
public import ConvexAnalysis.SpectralFunction
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Examples of spectral functions of symmetric matrices

Conjugates and proximal operators of some functions of the eigenvalues, from the results of
`SpectralFunction.lean` and the corresponding results on vectors. Throughout, `X = U diag(v) Uᵀ` is
any diagonalization of the symmetric matrix `X` with an orthogonal `U`; most of the formulas are
entries of the tables in [Beck, Chapter 7][Beck].

## Main definitions

* `ConvexAnalysis.logDetBarrier`: `-log det X` on the positive definite matrices, `⊤` elsewhere.
* `ConvexAnalysis.spectahedron n`: the positive semidefinite matrices with trace `1`.
* `ConvexAnalysis.euclideanSimplex ι`: the probability simplex in `EuclideanSpace ℝ ι`.

## Main statements

* `ConvexAnalysis.prox_sum_eigenvalueVector`,
  `ConvexAnalysis.fenchelConjugate_sum_eigenvalueVector`: for `F X = ∑ i, φ (λ i X)`, the proximal
  operator is `U diag(prox_φ (v i)) Uᵀ` and the conjugate is `∑ i, φ* (λ i Y)`.
* `ConvexAnalysis.convexFun_logDetBarrier`: `-log det` is convex;
  `ConvexAnalysis.fenchelConjugate_logDetBarrier_of_posDef`,
  `ConvexAnalysis.fenchelConjugate_logDetBarrier_of_not_posDef`: its conjugate is
  `-n - log det (-Y)` for positive definite `-Y` and `⊤` otherwise;
  `ConvexAnalysis.prox_const_mul_logDetBarrier`: the proximal operator of `-α log det`.
* `ConvexAnalysis.fenchelConjugate_sum_entropyReal_eigenvalueVector`: the conjugate of the negative
  entropy of the eigenvalues.
* `ConvexAnalysis.fenchelConjugate_iSup_eigenvalueVector`: the conjugate of the **largest
  eigenvalue** is the indicator function of the spectahedron;
  `ConvexAnalysis.prox_const_mul_iSup_eigenvalueVector`: its proximal operator cuts the eigenvalues
  off at a level.
* `ConvexAnalysis.prox_const_mul_sum_abs_eigenvalueVector`: the proximal operator of the trace norm
  is soft thresholding of the eigenvalues.
* `ConvexAnalysis.prox_convexIndicator_posSemidef`: **the projection onto the cone of positive
  semidefinite matrices** is `U diag(max (v i) 0) Uᵀ`;
  `ConvexAnalysis.prox_convexIndicator_posSemidef_eq_iff`: a criterion without a diagonalization.
* `ConvexAnalysis.prox_convexIndicator_spectahedron`: the projection onto the spectahedron, from the
  projection onto the simplex `ConvexAnalysis.prox_convexIndicator_euclideanSimplex`.
* `ConvexAnalysis.trace_mul_lt_sum_eigenvalues_diagonal`: Fan's inequality is strict for
  `diag(1, 0)` and `diag(0, 1)`.

## Implementation notes

The projection onto the simplex and the proximal operator of the largest eigenvalue need a level `μ`
with `∑ i, max (v i - μ) 0 = α`. It is an argument of the theorems, and
`ConvexAnalysis.exists_sum_max_sub_eq` shows that it exists. For the largest eigenvalue, Beck's
formula `λ - α P_Δ(λ / α)` is written as `min (v i) μ`, which is the same number.

**Multiples.** A multiple of a real-valued function is written `((α * g Z : ℝ) : EReal)`, one of a
function with the value `⊤`, here `logDetBarrier`, is written `(α : EReal) * f Z`.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapters 6 and 7.

## Tags

log-determinant, matrix entropy, largest eigenvalue, trace norm, positive semidefinite cone,
spectahedron, projection onto the simplex
-/

@[expose] public section

open Set Matrix WithLp
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace ConvexAnalysis

variable {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq n]

/-! ### Separable spectral functions -/

section Separable

variable {φ : ℝ → EReal} {X : symmetricMatrices n} {U : Matrix n n ℝ} {v : n → ℝ}

/-- **The conjugate of a separable spectral function**: the conjugate of `X ↦ ∑ i, φ (λ i X)` is
`Y ↦ ∑ i, φ* (λ i Y)`, for proper `φ : ℝ → EReal`. -/
theorem fenchelConjugate_sum_eigenvalueVector (hp : IsProper φ) (Y : symmetricMatrices n) :
    fenchelConjugate (fun X : symmetricMatrices n ↦ ∑ i, φ (eigenvalueVector X i)) Y =
      ∑ i, fenchelConjugate φ (eigenvalueVector Y i) := by
  rw [(isPermSymmetric_sum φ).fenchelConjugate_comp_eigenvalueVector,
    fenchelConjugate_sum_apply_euclideanSpace fun _ ↦ hp]

/-- `X ↦ ∑ i, φ (λ i X)` is convex if `φ` is. -/
theorem convexFun_sum_eigenvalueVector (hc : ConvexFun φ) (hbot : ∀ x, ⊥ < φ x) :
    ConvexFun fun X : symmetricMatrices n ↦ ∑ i, φ (eigenvalueVector X i) :=
  (isPermSymmetric_sum φ).convexFun_comp_eigenvalueVector_iff.2
    (convexFun_sum_apply_euclideanSpace (fun _ ↦ hc) fun _ ↦ hbot)

/-- `X ↦ ∑ i, φ (λ i X)` is lower semicontinuous if `φ` is. -/
theorem lowerSemicontinuous_sum_eigenvalueVector (hl : LowerSemicontinuous φ) :
    LowerSemicontinuous fun X : symmetricMatrices n ↦ ∑ i, φ (eigenvalueVector X i) :=
  (isPermSymmetric_sum φ).lowerSemicontinuous_comp_eigenvalueVector_iff.2
    (lowerSemicontinuous_sum_apply_euclideanSpace fun _ ↦ hl)

/-- **The proximal operator of a separable spectral function**: for `F Z = ∑ i, φ (λ i Z)` with a
proper lower semicontinuous convex `φ`, and `X = U diag(v) Uᵀ`, it is `U diag(prox_φ (v i)) Uᵀ`. -/
theorem prox_sum_eigenvalueVector (hc : ConvexFun φ) (hl : LowerSemicontinuous φ)
    (hp : IsProper φ) (hU : U ∈ orthogonalGroup n ℝ)
    (hX : (X : Matrix n n ℝ) = U * diagonal v * Uᵀ) :
    ((prox (fun Z : symmetricMatrices n ↦ ∑ i, φ (eigenvalueVector Z i)) X :
      symmetricMatrices n) : Matrix n n ℝ) = U * diagonal (fun i ↦ prox φ (v i)) * Uᵀ := by
  rw [(isPermSymmetric_sum φ).prox_comp_eigenvalueVector
    (convexFun_sum_apply_euclideanSpace (fun _ ↦ hc) fun _ ↦ hp.1)
    (isProper_sum_apply_euclideanSpace fun _ ↦ hp) hU hX,
    prox_sum_apply_euclideanSpace (fun _ ↦ hc) (fun _ ↦ hl) fun _ ↦ hp]
  rfl

end Separable

/-! ### Fan -/

/-- **Fan's inequality can be strict for simultaneously diagonal matrices**: for `diag(1, 0)` and
`diag(0, 1)` the trace of the product is `0`, and the sum over the ordered eigenvalues is `1`. So a
common diagonalization gives equality only if it has the eigenvalues in the same order. -/
theorem trace_mul_lt_sum_eigenvalues_diagonal
    (hX : (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian)
    (hY : (diagonal ![0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian) :
    trace ((diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![0, 1]) <
      ∑ i, hX.eigenvalues i * hY.eigenvalues i := by
  have e : hX.eigenvalues = hY.eigenvalues := by
    rw [hX.eigenvalues_eq_eigenvalues_iff hY, charpoly_diagonal, charpoly_diagonal,
      Fin.prod_univ_two, Fin.prod_univ_two, mul_comm]
    simp
  have h := norm_eigenvalueVector (⟨_, hX⟩ : symmetricMatrices (Fin 2))
  have h2 : ‖(⟨_, hX⟩ : symmetricMatrices (Fin 2))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_symmetricMatrices]
    simp [Matrix.trace, Fin.sum_univ_two]
  rw [← h, EuclideanSpace.real_norm_sq_eq] at h2
  simp only [eigenvalueVector_apply] at h2
  rw [← e]
  simp only [← pow_two, h2]
  simp [Matrix.trace, Fin.sum_univ_two]

/-! ### log det -/

section LogDet

/-- `-log det X` on the positive definite matrices, `⊤` elsewhere. -/
noncomputable def logDetBarrier (X : symmetricMatrices n) : EReal :=
  open Classical in if (X : Matrix n n ℝ).PosDef then
    ((-Real.log (X : Matrix n n ℝ).det : ℝ) : EReal) else ⊤

/-- The value of `logDetBarrier` at a positive definite matrix. -/
theorem logDetBarrier_of_posDef {X : symmetricMatrices n} (hX : (X : Matrix n n ℝ).PosDef) :
    logDetBarrier X = ((-Real.log (X : Matrix n n ℝ).det : ℝ) : EReal) := ite_eq_left hX

/-- `logDetBarrier` is `⊤` outside the positive definite matrices. -/
theorem logDetBarrier_of_not_posDef {X : symmetricMatrices n}
    (hX : ¬(X : Matrix n n ℝ).PosDef) : logDetBarrier X = ⊤ := ite_eq_right hX

omit [Fintype n] [DecidableEq n] in
private theorem mul_burgReal {α x : ℝ} (hx : 0 < x) :
    (α : EReal) * burgReal x = ((α * -Real.log x : ℝ) : EReal) := by
  rw [burgReal_of_pos hx, EReal.coe_mul]

/-- A positive multiple of `-log det` as a sum over the eigenvalues. -/
theorem mul_logDetBarrier_eq_sum {α : ℝ} (hα : 0 < α) (X : symmetricMatrices n) :
    (α : EReal) * logDetBarrier X = ∑ i, (α : EReal) * burgReal (eigenvalueVector X i) := by
  have hX : (X : Matrix n n ℝ).IsHermitian := X.2
  by_cases h : (X : Matrix n n ℝ).PosDef
  · have hpos : ∀ i, 0 < eigenvalueVector X i := h.eigenvalues_pos
    simp only [mul_burgReal (hpos _)]
    rw [logDetBarrier_of_posDef h, ← EReal.coe_mul, ← EReal.coe_finsetSum, ← Finset.mul_sum,
      Finset.sum_neg_distrib, hX.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id]
    rw [Real.log_prod fun i _ ↦ (h.eigenvalues_pos i).ne']
    rfl
  · obtain ⟨i, hi⟩ : ∃ i, eigenvalueVector X i ≤ 0 := by
      by_contra! hc
      exact h (hX.posDef_iff_eigenvalues_pos.2 hc)
    rw [logDetBarrier_of_not_posDef h, EReal.coe_mul_top_of_pos hα]
    refine (top_le_iff.1 ?_).symm
    by_contra hlt
    have hbot : ∀ (_ : n) (x : ℝ), ⊥ < (α : EReal) * burgReal x := fun _ ↦
      (isLegendre_burgReal.isProper.const_mul hα).1
    have := (mem_effectiveDomain_sum_apply_iff (ι := n) hbot (x := eigenvalueVector X)).1
      (lt_top_iff_ne_top.2 fun e ↦ hlt e.ge) i
    rw [mem_effectiveDomain, burgReal_of_nonpos hi, EReal.coe_mul_top_of_pos hα] at this
    exact lt_irrefl _ this

/-- `-log det X = ∑ i, -log (λ i X)`, with the value `⊤` if an eigenvalue is not positive. -/
theorem logDetBarrier_eq_sum (X : symmetricMatrices n) :
    logDetBarrier X = ∑ i, burgReal (eigenvalueVector X i) := by
  simpa using mul_logDetBarrier_eq_sum one_pos X

/-- **`-log det` is convex.** -/
theorem convexFun_logDetBarrier : ConvexFun (logDetBarrier (n := n)) := by
  simpa only [funext logDetBarrier_eq_sum] using
    convexFun_sum_eigenvalueVector (n := n) isLegendre_burgReal.convexFun
      isLegendre_burgReal.isProper.1

/-- `-log det` is lower semicontinuous, with the value `⊤` outside the positive definite matrices.
-/
theorem lowerSemicontinuous_logDetBarrier :
    LowerSemicontinuous (logDetBarrier (n := n)) := by
  simpa only [funext logDetBarrier_eq_sum] using
    lowerSemicontinuous_sum_eigenvalueVector (n := n) isLegendre_burgReal.lowerSemicontinuous

/-- **The conjugate of `-log det`** at `Y` with `-Y` positive definite is `-n - log det (-Y)`
([Beck, Example 7.16][Beck]). -/
theorem fenchelConjugate_logDetBarrier_of_posDef {Y : symmetricMatrices n}
    (hY : (-(Y : Matrix n n ℝ)).PosDef) :
    fenchelConjugate logDetBarrier Y =
      ((-Fintype.card n - Real.log (-(Y : Matrix n n ℝ)).det : ℝ) : EReal) := by
  have hYh : (Y : Matrix n n ℝ).IsHermitian := Y.2
  obtain ⟨σ, hσ⟩ := exists_perm_eigenvalueVector_neg Y
  have hneg : ∀ i, eigenvalueVector Y i < 0 := fun i ↦ by
    have h1 := hσ (σ⁻¹ i)
    have h2 : 0 < eigenvalueVector (-Y) (σ⁻¹ i) := hY.eigenvalues_pos _
    rw [h1] at h2
    simpa using h2
  rw [funext logDetBarrier_eq_sum, (isPermSymmetric_sum _).fenchelConjugate_comp_eigenvalueVector]
  beta_reduce
  rw [fenchelConjugate_sum_burgReal_of_neg hneg, EReal.coe_eq_coe_iff, Finset.sum_sub_distrib,
    ← Real.log_prod fun i _ ↦ (neg_pos.2 (hneg i)).ne']
  congr 2
  · simp
  · rw [det_neg, hYh.det_eq_prod_eigenvalues, Finset.prod_neg]
    rfl

/-- The conjugate of `-log det` is `⊤` at `Y` if `-Y` is not positive definite. -/
theorem fenchelConjugate_logDetBarrier_of_not_posDef {Y : symmetricMatrices n}
    (hY : ¬(-(Y : Matrix n n ℝ)).PosDef) : fenchelConjugate logDetBarrier Y = ⊤ := by
  by_contra h
  refine hY ?_
  rw [funext logDetBarrier_eq_sum,
    (isPermSymmetric_sum _).fenchelConjugate_comp_eigenvalueVector] at h
  have hneg := mem_effectiveDomain_fenchelConjugate_sum_burgReal_iff.1 (lt_top_iff_ne_top.2 h)
  have hYh : (-(Y : Matrix n n ℝ)).IsHermitian := (-Y).2
  obtain ⟨σ, hσ⟩ := exists_perm_eigenvalueVector_neg Y
  refine hYh.posDef_iff_eigenvalues_pos.2 fun i ↦ ?_
  have : hYh.eigenvalues i = - eigenvalueVector Y (σ i) := hσ i
  rw [this]
  exact neg_pos.2 (hneg _)

omit [Fintype n] [DecidableEq n] in
/-- The proximal operator of `-α log` on `ℝ`, `α > 0`: `x ↦ (x + √(x² + 4 α)) / 2`, a special case
of [Beck, Example 6.9][Beck]. -/
theorem prox_const_mul_burgReal {α : ℝ} (hα : 0 < α) (x : ℝ) :
    prox (fun y ↦ (α : EReal) * burgReal y) x = (x + √(x ^ 2 + 4 * α)) / 2 := by
  set p := (x + √(x ^ 2 + 4 * α)) / 2 with hp
  have hs : √(x ^ 2 + 4 * α) ^ 2 = x ^ 2 + 4 * α := Real.sq_sqrt (by positivity)
  have hlt : |x| < √(x ^ 2 + 4 * α) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  have hp0 : 0 < p := by
    have := neg_abs_le x
    rw [hp]
    linarith
  have hxp : x - p = -α / p := by
    rw [eq_div_iff hp0.ne', hp]
    nlinarith
  refine HasSubgradientAt.prox_eq ?_
  rw [hasSubgradientAt_iff_of_eq_coe (f := fun y ↦ (α : EReal) * burgReal y) (mul_burgReal hp0)]
  intro y
  rcases le_or_gt y 0 with hy | hy
  · rw [burgReal_of_nonpos hy, EReal.coe_mul_top_of_pos hα]
    exact le_top
  · rw [mul_burgReal hy, EReal.coe_le_coe_iff, Real.inner_apply, hxp]
    have h := Real.log_le_sub_one_of_pos (div_pos hy hp0)
    rw [Real.log_div hy.ne' hp0.ne'] at h
    have e : (y - p) * (-α / p) = -(α * (y / p - 1)) := by
      field_simp
    rw [e]
    nlinarith

/-- **The proximal operator of `-α log det`**, `α > 0`, part of [Beck, Example 7.19][Beck]: the
eigenvalues `v i` become `(v i + √(v i ² + 4 α)) / 2`. -/
theorem prox_const_mul_logDetBarrier {α : ℝ} (hα : 0 < α) {X : symmetricMatrices n}
    {U : Matrix n n ℝ} {v : n → ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hX : (X : Matrix n n ℝ) = U * diagonal v * Uᵀ) :
    ((prox (fun Z : symmetricMatrices n ↦ (α : EReal) * logDetBarrier Z) X :
      symmetricMatrices n) : Matrix n n ℝ) =
        U * diagonal (fun i ↦ (v i + √(v i ^ 2 + 4 * α)) / 2) * Uᵀ := by
  rw [funext (mul_logDetBarrier_eq_sum hα), prox_sum_eigenvalueVector
    (isLegendre_burgReal.convexFun.const_mul hα.le)
    (lowerSemicontinuous_const_mul isLegendre_burgReal.lowerSemicontinuous hα.le)
    (isLegendre_burgReal.isProper.const_mul hα) hU hX]
  simp only [prox_const_mul_burgReal hα]

end LogDet

/-! ### Entropy -/

/-- The conjugate of the **negative entropy of the eigenvalues** `∑ i, λ i log (λ i)` on the
positive semidefinite matrices is `Y ↦ ∑ i, exp (λ i (Y) - 1)`, part of [Beck, Example 7.16][Beck].
-/
theorem fenchelConjugate_sum_entropyReal_eigenvalueVector (Y : symmetricMatrices n) :
    fenchelConjugate (fun X : symmetricMatrices n ↦ ∑ i, entropyReal (eigenvalueVector X i)) Y =
      ((∑ i, Real.exp (eigenvalueVector Y i - 1) : ℝ) : EReal) := by
  rw [(isPermSymmetric_sum _).fenchelConjugate_comp_eigenvalueVector,
    fenchelConjugate_sum_entropyReal]

/-! ### Trace norm and the cone -/

section Prox

variable {X : symmetricMatrices n} {U : Matrix n n ℝ} {v : n → ℝ}

/-- **The proximal operator of the trace norm** `τ ∑ i, |λ i|`, `τ ≥ 0`, of symmetric matrices is
soft thresholding of the eigenvalues, part of [Beck, Example 7.19][Beck]. -/
theorem prox_const_mul_sum_abs_eigenvalueVector {τ : ℝ} (hτ : 0 ≤ τ)
    (hU : U ∈ orthogonalGroup n ℝ) (hX : (X : Matrix n n ℝ) = U * diagonal v * Uᵀ) :
    ((prox (fun Z : symmetricMatrices n ↦ ((τ * ∑ i, |eigenvalueVector Z i| : ℝ) : EReal)) X :
      symmetricMatrices n) : Matrix n n ℝ) =
        U * diagonal (fun i ↦ softThreshold τ (v i)) * Uᵀ := by
  have hs : IsPermSymmetric fun x : EuclideanSpace ℝ n ↦ ((τ * ∑ i, |x i| : ℝ) : EReal) :=
    fun σ x ↦ by
      beta_reduce
      rw [← Equiv.sum_comp σ fun i ↦ |x i|]
  rw [hs.prox_comp_eigenvalueVector (convexFun_coe_iff.2 (convexOn_mul_sum_abs hτ))
    (isProper_coe _) hU hX,
    prox_mul_sum_abs hτ]

/-- The positive semidefinite matrices are the symmetric matrices with nonnegative eigenvalues. -/
theorem setOf_posSemidef_eq : {Z : symmetricMatrices n | (Z : Matrix n n ℝ).PosSemidef} =
    {Z | eigenvalueVector Z ∈ {x : EuclideanSpace ℝ n | ∀ i, 0 ≤ x i}} := by
  ext Z
  exact Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg (A := (Z : Matrix n n ℝ)) Z.2

/-- **The projection onto the positive semidefinite matrices**, part of [Beck, Example 7.20][Beck]:
negative eigenvalues are replaced by `0`. -/
theorem prox_convexIndicator_posSemidef (hU : U ∈ orthogonalGroup n ℝ)
    (hX : (X : Matrix n n ℝ) = U * diagonal v * Uᵀ) :
    ((prox (convexIndicator {Z : symmetricMatrices n | (Z : Matrix n n ℝ).PosSemidef}) X :
      symmetricMatrices n) : Matrix n n ℝ) = U * diagonal (fun i ↦ max (v i) 0) * Uᵀ := by
  rw [setOf_posSemidef_eq, prox_convexIndicator_setOf_eigenvalueVector_mem
    (C := {x : EuclideanSpace ℝ n | ∀ i, 0 ≤ x i}) (fun σ x hx i ↦ hx (σ i)) ?_
    ⟨0, fun i ↦ le_rfl⟩ hU hX, prox_convexIndicator_nonnegOrthant]
  intro x hx y hy a b ha hb _ i
  have h1 := hx i
  have h2 := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  positivity

omit [DecidableEq n] in
/-- The trace of the product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ trace (A * B) := by
  classical
  obtain ⟨U, hU, hX⟩ := exists_eq_mul_diagonal_eigenvalueVector ⟨B, hB.1⟩
  have h : (Uᵀ * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
  have e : trace (A * B) = ∑ i, (Uᵀ * A * U) i i * hB.1.eigenvalues i := by
    change B = _ at hX
    conv_lhs => rw [hX]
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ mul_diagonal _ _ _ _
  rw [e]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg h.diag_nonneg (hB.eigenvalues_nonneg i)

/-- **The projection onto the positive semidefinite matrices without a diagonalization**, a special
case of [BC, Proposition 6.28][BC]: `P` is the projection of `X` iff `P` and `P - X` are positive
semidefinite and `tr (P (P - X)) = 0`. -/
theorem prox_convexIndicator_posSemidef_eq_iff {P : symmetricMatrices n} :
    prox (convexIndicator {Z : symmetricMatrices n | (Z : Matrix n n ℝ).PosSemidef}) X = P ↔
      (P : Matrix n n ℝ).PosSemidef ∧ ((P : Matrix n n ℝ) - X).PosSemidef ∧
        trace ((P : Matrix n n ℝ) * ((P : Matrix n n ℝ) - (X : Matrix n n ℝ))) = 0 := by
  have hin : ∀ Y : symmetricMatrices n,
      ⟪Y, X - P⟫_ℝ = -trace ((Y : Matrix n n ℝ) * ((P : Matrix n n ℝ) - (X : Matrix n n ℝ))) := by
    intro Y
    rw [inner_symmetricMatrices, Submodule.coe_sub, ← trace_neg, ← Matrix.mul_neg, neg_sub]
  constructor
  · rintro rfl
    obtain ⟨U, hU, hX⟩ := exists_eq_mul_diagonal_eigenvalueVector X
    have hU' := (mem_orthogonalGroup_iff' _ _).1 hU
    have hpsd : ∀ w : n → ℝ, (∀ i, 0 ≤ w i) → (U * diagonal w * Uᵀ).PosSemidef := fun w hw ↦
      (PosSemidef.diagonal hw).mul_mul_conjTranspose_same U
    rw [prox_convexIndicator_posSemidef hU hX]
    have e : U * diagonal (fun i ↦ max (eigenvalueVector X i) 0) * Uᵀ - X =
        U * diagonal (fun i ↦ max (eigenvalueVector X i) 0 - eigenvalueVector X i) * Uᵀ := by
      conv_lhs => rw [hX]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    refine ⟨hpsd _ fun i ↦ le_max_right _ _, e ▸ hpsd _ fun i ↦ sub_nonneg.2 (le_max_left _ _), ?_⟩
    have h0 : ∀ i, max (eigenvalueVector X i) 0 *
        (max (eigenvalueVector X i) 0 - eigenvalueVector X i) = 0 := fun i ↦ by
      rcases le_total (eigenvalueVector X i) 0 with h | h
      · rw [max_eq_right h, zero_mul]
      · rw [max_eq_left h, sub_self, mul_zero]
    rw [e, show ∀ A B : Matrix n n ℝ, U * A * Uᵀ * (U * B * Uᵀ) = U * (A * (Uᵀ * U) * B) * Uᵀ by
      simp only [Matrix.mul_assoc, implies_true], hU', Matrix.mul_one, diagonal_mul_diagonal]
    simp [h0]
  · rintro ⟨h1, h2, h3⟩
    refine prox_convexIndicator_eq_of_inner_le h1 fun Y hY ↦ ?_
    rw [inner_sub_left, hin, hin, h3]
    simpa using trace_mul_nonneg_of_posSemidef hY h2

end Prox

/-! ### Simplex -/

section Simplex

/-- The probability simplex as a subset of `EuclideanSpace ℝ ι`. -/
def euclideanSimplex (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x | ofLp x ∈ probabilitySimplex ι}

/-- The simplex is convex. -/
theorem convex_euclideanSimplex : Convex ℝ (euclideanSimplex ι) :=
  convex_probabilitySimplex.linear_preimage (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

/-- The simplex is closed. -/
theorem isClosed_euclideanSimplex : IsClosed (euclideanSimplex ι) :=
  isClosed_probabilitySimplex.preimage (PiLp.continuous_ofLp 2 _)

/-- The simplex on a nonempty type is nonempty. -/
theorem euclideanSimplex_nonempty [Nonempty ι] : (euclideanSimplex ι).Nonempty := by
  obtain ⟨p, hp⟩ := probabilitySimplex_nonempty (ι := ι)
  exact ⟨toLp 2 p, hp⟩

/-- The simplex is invariant under permutations. -/
theorem perm_mem_euclideanSimplex (σ : Equiv.Perm ι) (x : EuclideanSpace ℝ ι)
    (hx : x ∈ euclideanSimplex ι) : toLp 2 (fun i ↦ x (σ i)) ∈ euclideanSimplex ι :=
  ⟨fun i ↦ hx.1 (σ i), (Equiv.sum_comp σ fun i ↦ x i).trans hx.2⟩

/-- **The projection onto the probability simplex** [Beck, Corollary 6.29][Beck]: if `μ` satisfies
`∑ i, max (x i - μ) 0 = 1`, then `P x = (max (x i - μ) 0)_i`. Such a `μ` exists by
`exists_sum_max_sub_eq`. -/
theorem prox_convexIndicator_euclideanSimplex {x : EuclideanSpace ℝ ι} {μ : ℝ}
    (hμ : ∑ i, max (x i - μ) 0 = 1) :
    prox (convexIndicator (euclideanSimplex ι)) x = toLp 2 fun i ↦ max (x i - μ) 0 := by
  refine prox_convexIndicator_eq_of_inner_le ⟨fun i ↦ le_max_right _ _, hμ⟩ fun y hy ↦ ?_
  have h0 : ∑ i, (y i - max (x i - μ) 0) * μ = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hμ, hy.2, sub_self, zero_mul]
  rw [PiLp.inner_apply, ← h0]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hyi : 0 ≤ y i := hy.1 i
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  rcases le_total (x i - μ) 0 with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

/-- For every `α ≥ 0` there is a level `μ` with `∑ i, max (x i - μ) 0 = α`. -/
theorem exists_sum_max_sub_eq [Nonempty ι] (x : ι → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ μ, ∑ i, max (x i - μ) 0 = α := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j, hj⟩ := Finite.exists_max x
  have hcont : Continuous fun μ ↦ ∑ i, max (x i - μ) 0 := by fun_prop
  have h1 : (fun μ ↦ ∑ i, max (x i - μ) 0) (x j) ≤ α := by
    have : ∑ i, max (x i - x j) 0 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ max_eq_right (sub_nonpos.2 (hj i))
    simpa [this] using hα
  have h2 : α ≤ (fun μ ↦ ∑ i, max (x i - μ) 0) (x i₀ - α) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ max (x i - (x i₀ - α)) 0)
      (fun i _ ↦ le_max_right _ _) (Finset.mem_univ i₀))
    simp
  obtain ⟨μ, hμ⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨_, h1⟩ ⟨_, h2⟩
  exact ⟨μ, hμ⟩

/-- The support function of the probability simplex is the largest coordinate. -/
theorem supportFunction_euclideanSimplex [Nonempty ι] (u : EuclideanSpace ℝ ι) :
    supportFunction (euclideanSimplex ι) u = ((⨆ i, u i : ℝ) : EReal) := by
  classical
  have hb : BddAbove (range fun i ↦ u i) := (finite_range _).bddAbove
  refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 ?_) ?_
  · rw [PiLp.inner_apply]
    calc ∑ i, ⟪x i, u i⟫_ℝ ≤ ∑ i, x i * ⨆ i, u i := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.inner_apply]
          exact mul_le_mul_of_nonneg_left (le_ciSup hb i) (hx.1 i)
      _ = ⨆ i, u i := by rw [← Finset.sum_mul, hx.2, one_mul]
  · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ u i)
    rw [← hj]
    have := inner_le_supportFunction (C := euclideanSimplex ι) (x := EuclideanSpace.single j 1)
      (single_mem_probabilitySimplex j) u
    simpa [EuclideanSpace.inner_single_left] using this

/-- **The proximal operator of `α` times the largest coordinate**, a variant of
[Beck, Example 6.49][Beck]: it replaces `x i` by `min (x i) μ`, where `∑ i, max (x i - μ) 0 = α`.
This equation implies `α ≥ 0`. -/
theorem prox_const_mul_iSup_euclideanSpace {α μ : ℝ} {x : EuclideanSpace ℝ ι}
    (hμ : ∑ i, max (x i - μ) 0 = α) :
    prox (fun y : EuclideanSpace ℝ ι ↦ ((α * ⨆ i, y i : ℝ) : EReal)) x =
      toLp 2 fun i ↦ min (x i) μ := by
  refine HasSubgradientAt.prox_eq ?_
  rw [hasSubgradientAt_coe_iff]
  intro y
  set p : EuclideanSpace ℝ ι := toLp 2 fun i ↦ min (x i) μ
  have hd : ∀ t : ℝ, t - min t μ = max (t - μ) 0 ∧ min t μ * (t - min t μ) = μ * max (t - μ) 0 :=
    fun t ↦ by
      rcases le_total t μ with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h)]
        simp
      · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
        exact ⟨rfl, rfl⟩
  have h1 : ⟪p, x - p⟫_ℝ = α * μ := by
    rw [← hμ, mul_comm, Finset.mul_sum, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_comm _ _).trans (hd (x i)).2
  have h2 : ⟪y, x - p⟫_ℝ ≤ α * ⨆ i, y i := by
    rw [← hμ, Finset.sum_mul, PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← (hd (x i)).1]
    exact mul_le_mul_of_nonneg_left (le_ciSup (finite_range fun i ↦ y i).bddAbove i)
      ((le_max_right _ _).trans_eq (hd (x i)).1.symm)
  have h3 : α * ⨆ i, p i ≤ α * μ := by
    have hα : 0 ≤ α := hμ ▸ Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    rcases isEmpty_or_nonempty ι with h | h
    · simp [← hμ]
    · exact mul_le_mul_of_nonneg_left (ciSup_le fun i ↦ min_le_right _ _) hα
  rw [inner_sub_left, h1]
  linarith

end Simplex

/-! ### The spectahedron and the largest eigenvalue -/

section Spectahedron

/-- The **spectahedron**: the positive semidefinite matrices with trace `1`. -/
def spectahedron (n : Type*) [Fintype n] : Set (symmetricMatrices n) :=
  {Z | (Z : Matrix n n ℝ).PosSemidef ∧ trace (Z : Matrix n n ℝ) = 1}

/-- The spectahedron consists of the matrices whose eigenvalue vector is in the simplex. -/
theorem spectahedron_eq :
    spectahedron n = {Z | eigenvalueVector Z ∈ euclideanSimplex n} := by
  ext Z
  have hZ : (Z : Matrix n n ℝ).IsHermitian := Z.2
  refine and_congr hZ.posSemidef_iff_eigenvalues_nonneg ?_
  rw [hZ.trace_eq_sum_eigenvalues]
  rfl

variable {X : symmetricMatrices n} {U : Matrix n n ℝ} {v : n → ℝ}

/-- **The projection onto the spectahedron**, part of [Beck, Example 7.20][Beck]: the eigenvalues
`v` are projected onto the simplex, `v i ↦ max (v i - μ) 0` with `∑ i, max (v i - μ) 0 = 1`. -/
theorem prox_convexIndicator_spectahedron (hU : U ∈ orthogonalGroup n ℝ)
    (hX : (X : Matrix n n ℝ) = U * diagonal v * Uᵀ) {μ : ℝ} (hμ : ∑ i, max (v i - μ) 0 = 1) :
    ((prox (convexIndicator (spectahedron n)) X : symmetricMatrices n) : Matrix n n ℝ) =
      U * diagonal (fun i ↦ max (v i - μ) 0) * Uᵀ := by
  have hne : (euclideanSimplex n).Nonempty :=
    ⟨toLp 2 fun i ↦ max (v i - μ) 0, fun i ↦ le_max_right _ _, hμ⟩
  rw [spectahedron_eq, prox_convexIndicator_setOf_eigenvalueVector_mem perm_mem_euclideanSimplex
    convex_euclideanSimplex hne hU hX,
    prox_convexIndicator_euclideanSimplex hμ]

omit [Fintype n] [DecidableEq n] in
private theorem isPermSymmetric_iSup :
    IsPermSymmetric fun x : EuclideanSpace ℝ n ↦ ((⨆ i, x i : ℝ) : EReal) := fun σ x ↦ by
  beta_reduce
  rw [← Equiv.iSup_comp (g := fun i ↦ x i) σ]

/-- **The conjugate of the largest eigenvalue is the indicator function of the spectahedron**, part
of [Beck, Example 7.16][Beck]. -/
theorem fenchelConjugate_iSup_eigenvalueVector [Nonempty n] :
    fenchelConjugate (fun X : symmetricMatrices n ↦ ((⨆ i, eigenvalueVector X i : ℝ) : EReal)) =
      convexIndicator (spectahedron n) := by
  rw [isPermSymmetric_iSup.fenchelConjugate_comp_eigenvalueVector, spectahedron_eq,
    ← funext supportFunction_euclideanSimplex, fenchelConjugate_supportFunction
      convex_euclideanSimplex isClosed_euclideanSimplex]
  rfl

/-- **The proximal operator of `α` times the largest eigenvalue**, part of
[Beck, Example 7.19][Beck]: the eigenvalues are cut off at the level `μ` with
`∑ i, max (v i - μ) 0 = α`, which implies `α ≥ 0`. -/
theorem prox_const_mul_iSup_eigenvalueVector {α μ : ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hX : (X : Matrix n n ℝ) = U * diagonal v * Uᵀ) (hμ : ∑ i, max (v i - μ) 0 = α) :
    ((prox (fun Z : symmetricMatrices n ↦ ((α * ⨆ i, eigenvalueVector Z i : ℝ) : EReal)) X :
      symmetricMatrices n) : Matrix n n ℝ) = U * diagonal (fun i ↦ min (v i) μ) * Uᵀ := by
  have hα : 0 ≤ α := hμ ▸ Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hs : IsPermSymmetric fun x : EuclideanSpace ℝ n ↦ ((α * ⨆ i, x i : ℝ) : EReal) := by
    intro σ x
    beta_reduce
    rw [← Equiv.iSup_comp (g := fun i ↦ x i) σ]
  have hc : ConvexOn ℝ univ fun x : EuclideanSpace ℝ n ↦ α * ⨆ i, x i := by
    refine ConvexOn.smul hα ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    rcases isEmpty_or_nonempty n with h | h
    · simp
    · exact ciSup_le fun i ↦ add_le_add
        (mul_le_mul_of_nonneg_left (le_ciSup (finite_range fun i ↦ x i).bddAbove i) ha)
        (mul_le_mul_of_nonneg_left (le_ciSup (finite_range fun i ↦ y i).bddAbove i) hb)
  rw [hs.prox_comp_eigenvalueVector (convexFun_coe_iff.2 hc) (isProper_coe _) hU hX,
    prox_const_mul_iSup_euclideanSpace hμ]

end Spectahedron

end ConvexAnalysis
